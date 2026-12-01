//! A source recording over canonical inputs on a tree of stage commitments.
//! Sections run on one driver. Two sections loading an ancestor see the same
//! wires, while fresh gates and routine occurrences have one global identity.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::{any::TypeId, marker::PhantomData};

use ragu_core::{Coeff, Error, Result, drivers::DriverTypes, gadgets::Gadget, maybe::Empty};
use ragu_primitives::GadgetExt;
use udon::field::Field;

use super::{
    LastPagedCircuit, ONE, Pageable, Plan, VIRTUAL,
    record::{Operation, Prober, Recorder, Recording},
    refuse,
    regular::{Declaration, StageId},
    replay::{Program, Step},
};
use crate::{
    polynomials::Rank,
    staging::{MultiStage, Stage, StageBuilder, StageExt},
};

struct Input {
    role: StageId,
    path: Vec<TypeId>,
    wires: Vec<u32>,
    values: usize,
}

/// An ordered source with a single namespace for gates, rows, calls and stage
/// slots. The public outputs of each section are ports in Write order.
pub struct Source<F: Field, R: Rank> {
    dr: Prober<F>,
    inputs: BTreeMap<TypeId, Input>,
    first: usize,
    marker: PhantomData<R>,
}

/// End of an emitted interval in the source's root operation stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Interval {
    /// Exclusive atom end.
    pub end: u32,
    /// Last committed input on the section's stage path.
    pub terminal: StageId,
}

impl<F: Field, R: Rank> Source<F, R> {
    /// Reserve each logical input once, in parent-first declaration order.
    ///
    /// # Errors
    /// Rejects repeated roles or types and children without a declared parent.
    pub fn new(stages: &[Declaration]) -> Result<Self> {
        let mut dr = Prober::new();
        let mut gate = || {
            let (a, _, _, d) = dr.gate(|| Ok((Coeff::Zero, Coeff::Zero, Coeff::Zero)))?;
            Ok([a, dr.assign_extra(d, || Ok(Coeff::Zero))?])
        };
        gate()?;
        let mut inputs = BTreeMap::<TypeId, Input>::new();
        let mut roles = BTreeSet::new();
        for s in stages {
            let mut path = if s.parent == TypeId::of::<()>() {
                Vec::new()
            } else {
                inputs
                    .get(&s.parent)
                    .ok_or_else(|| Error::Initialization("unknown source input parent".into()))?
                    .path
                    .clone()
            };
            path.push(s.stage);
            let mut wires = Vec::new();
            for _ in 0..s.values.div_ceil(2) {
                wires.extend(gate()?);
            }
            if !roles.insert(s.id)
                || inputs
                    .insert(
                        s.stage,
                        Input {
                            role: s.id,
                            path,
                            wires,
                            values: s.values,
                        },
                    )
                    .is_some()
            {
                return refuse("duplicate source input role or type".into());
            }
        }
        Ok(Self {
            first: dr.recording.num_gates,
            dr,
            inputs,
            marker: PhantomData,
        })
    }

    /// Synthesize the next interval on the shared inputs. Compare its actual
    /// public ports, virtual expressions and rows with a recording of the
    /// staged circuit registered at this cut. Only stages included in its
    /// claim may supply wires, including at a routine boundary.
    ///
    /// # Errors
    /// Rejects missing stage claims, changed wire or public mappings, and
    /// inputs used outside their declared capacity.
    pub fn section<S: Pageable<F, R>>(
        &mut self,
        circuit: &MultiStage<F, R, S>,
        loaded: &[StageId],
        replay: bool,
        pin: Option<Interval>,
    ) -> Result<(Interval, Option<Compiled<F>>)>
    where
        S::Last: 'static,
    {
        let terminal = self
            .inputs
            .get(&TypeId::of::<S::Last>())
            .ok_or_else(|| Error::Initialization("undeclared source terminal".into()))?;
        let mut wires = Vec::new();
        let mut live = BTreeMap::new();
        let mut roles = BTreeSet::new();
        for ty in &terminal.path {
            let input = &self.inputs[ty];
            if loaded.contains(&input.role) {
                roles.insert(input.role);
                for (slot, &wire) in input.wires.iter().take(input.values).enumerate() {
                    let n = wires.len() + slot;
                    live.insert(
                        (4 * (1 + n / 2) + if n.is_multiple_of(2) { 0 } else { 3 }) as u32,
                        wire,
                    );
                }
            }
            wires.extend_from_slice(&input.wires);
        }
        if roles.len() != loaded.len() {
            return refuse("claim loads a duplicate or unrelated stage".into());
        }
        let start = self.dr.recording.num_gates;
        let virtual_start = self.dr.recording.virtuals.len();
        let row_start = self.dr.recording.raw.len();
        let op_start = self.dr.recording.operations.len();
        let add_start = self.dr.recording.adds;
        let output_start = self.dr.recording.raw_outputs.len();
        let builder = StageBuilder::over_reserved(&mut self.dr, &wires)?;
        let output = circuit.inner().witness(builder, Empty)?.into_output();
        output.map(&mut Recorder(&mut self.dr))?;
        let op_end = self.dr.recording.operations.len();
        let body_gates = self.dr.recording.num_gates - start;
        let body_rows = self.dr.recording.raw.len() - row_start;
        let body_adds = self.dr.recording.adds - add_start;
        let mut fields = Vec::new();
        output.write(&mut self.dr, &mut fields)?;
        let source = &self.dr.recording;
        let page = Recording::encoded(circuit)?;
        let first = S::Last::skip_gates() + S::Last::num_gates();
        let rename = |w: u32| -> Result<u32> {
            if w == ONE {
                return Ok(w);
            }
            if w & VIRTUAL != 0 {
                return Ok(VIRTUAL | ((w ^ VIRTUAL) + virtual_start as u32));
            }
            let gate = (w / 4) as usize;
            if gate >= first {
                return Ok(4 * (start + gate - first) as u32 + w % 4);
            }
            live.get(&w).copied().ok_or_else(|| {
                Error::Initialization("source reads a slot absent from the registered claim".into())
            })
        };
        let equal = |a: &[(u32, F)], b: &[(u32, F)]| -> Result<()> {
            if a.len() != b.len() {
                return refuse("changed source expression width".into());
            }
            for (&(global, x), &(local, y)) in a.iter().zip(b) {
                if global != rename(local)? || x != y {
                    return refuse("changed source expression".into());
                }
            }
            Ok(())
        };
        let virtuals = &source.virtuals[virtual_start..];
        let rows = &source.raw[row_start..];
        if page.num_gates.checked_sub(first) != Some(source.num_gates - start)
            || virtuals.len() != page.virtuals.len()
            || rows.len() != page.raw.len()
            || fields.len() != page.raw_outputs.len()
        {
            return refuse("registered interval differs from the composed source".into());
        }
        for (a, b) in virtuals.iter().zip(&page.virtuals) {
            equal(a, b)?;
        }
        for ((_, a), (_, b)) in rows.iter().zip(&page.raw) {
            equal(a, b)?;
        }
        for (field, wire) in fields.iter().zip(page.raw_outputs) {
            if *field.wire() != rename(wire)? {
                return refuse("changed source public port".into());
            }
        }
        let end = source.atoms.len() - self.first;
        let interval = Interval {
            end: u32::try_from(end).map_err(|_| {
                Error::Initialization("source atom count exceeds the recipe format".into())
            })?,
            terminal: terminal.role,
        };
        if let Some(expected) = pin
            && expected != interval
        {
            return refuse(alloc::format!(
                "fold cut {interval:?} differs from pinned {expected:?}"
            ));
        }
        let compiled = if replay {
            let program = compile(
                source,
                &source.operations[op_start..op_end],
                live.into_iter()
                    .map(|(local, global)| (global, local))
                    .collect(),
                first,
                &source.raw_outputs[output_start..],
            )?;
            Some(Compiled(Arc::new(Plan {
                limit: R::blind_gate(),
                held: vec![(first..first + body_gates).map(|n| n as u32).collect()],
                slots: vec![],
                programs: vec![program],
                adds: body_adds,
                constraints: body_rows,
            })))
        } else {
            None
        };
        Ok((interval, compiled))
    }
}

/// Executable interval over the source's committed inputs. A witness walk of
/// the source supplies the gate assignments in occurrence order.
#[derive(Clone, Debug)]
pub struct Compiled<F: Field>(Arc<Plan<F>>);

impl<F: Field> Compiled<F> {
    /// The ordinary staged circuit for this interval.
    pub fn page<R: Rank, S: Pageable<F, R>>(
        &self,
        source: Arc<MultiStage<F, R, S>>,
    ) -> MultiStage<F, R, LastPagedCircuit<F, R, S, S::Last>> {
        MultiStage::new(LastPagedCircuit {
            circuit: source,
            plan: self.0.clone(),
            _last: PhantomData,
        })
    }

    /// Re-record the emitted circuit, including output scaffolding, and check
    /// its gates, rows and invocation interfaces against the source interval.
    ///
    /// # Errors
    /// Rejects a changed relation or a page over its gate or row budget.
    pub fn checked<R: Rank, S: Pageable<F, R>>(
        &self,
        source: Arc<MultiStage<F, R, S>>,
    ) -> Result<MultiStage<F, R, LastPagedCircuit<F, R, S, S::Last>>> {
        let first = S::Last::skip_gates() + S::Last::num_gates();
        let origins = (1..first)
            .flat_map(|g| [4 * g, 4 * g + 3])
            .map(|w| (w as u32, w as u32))
            .collect();
        let page = self.page(source.clone());
        super::check::relocated::<F, R, _, _>(&*source, &page, first, first, &origins)?;
        Ok(page)
    }
}

fn compile<F: Field>(
    source: &Recording<F>,
    operations: &[Operation],
    mut names: BTreeMap<u32, u32>,
    first: usize,
    outputs: &[u32],
) -> Result<Program<F>> {
    names.insert(ONE, ONE);
    let mut program = Program::new(0);
    let mut own = first as u32;
    let get = |names: &BTreeMap<u32, u32>, w: u32| {
        names.get(&w).copied().ok_or_else(|| {
            Error::Initialization("cut needs a wire outside its stage path or interval".into())
        })
    };
    for op in operations {
        match *op {
            Operation::Gate(g) => {
                for lane in 0..4 {
                    names.insert(4 * g as u32 + lane, 4 * own + lane);
                }
                own += 1;
                if let Some(Step::Gates(n)) = program.steps.last_mut() {
                    *n += 1;
                } else {
                    program.steps.push(Step::Gates(1));
                }
            }
            Operation::Call(i) => {
                let invocation = &source.invocations[i];
                let inputs = invocation
                    .inputs
                    .clone()
                    .map(|n| get(&names, source.virtuals[n][0].0))
                    .collect::<Result<Vec<_>>>()?;
                let start =
                    program.routine(Arc::new(super::pager::body(source, invocation)), inputs);
                for (i, name) in invocation.outputs.clone().enumerate() {
                    names.insert(VIRTUAL | name as u32, start + i as u32);
                }
            }
            Operation::Add(i) | Operation::Row(i) => {
                let terms = if matches!(op, Operation::Add(_)) {
                    &source.virtuals[i]
                } else {
                    &source.raw[i].1
                };
                let terms = super::pager::coeffs(
                    terms
                        .iter()
                        .map(|&(w, c)| Ok((get(&names, w)?, c)))
                        .collect::<Result<_>>()?,
                );
                if matches!(op, Operation::Add(_)) {
                    let name = program.add(terms);
                    names.insert(VIRTUAL | i as u32, name);
                } else {
                    program.enforce_zero(terms);
                }
            }
        }
    }
    for &w in outputs {
        program.outputs.push(vec![(get(&names, w)?, Coeff::One)]);
    }
    Ok(program)
}
