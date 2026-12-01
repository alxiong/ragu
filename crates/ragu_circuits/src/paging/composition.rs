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
    previous_end: u32,
    valid: bool,
    // Source row occurrences after the preceding cut. Terms use global
    // committed input identities, including their coefficients.
    pending: Vec<Vec<(u32, F)>>,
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
            previous_end: 0,
            valid: true,
            pending: Vec::new(),
            marker: PhantomData,
        })
    }

    /// Close the source after its last page.
    ///
    /// # Errors
    /// Rejects a cut that left source occurrences without an owner.
    pub fn finish(self) -> Result<()> {
        if !self.valid {
            return refuse("composed source contains a failed section".into());
        }
        if !self.pending.is_empty() {
            return refuse("last fold page leaves source rows without an owner".into());
        }
        Ok(())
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
        // Synthesis can fail after appending gates and calls. Only a complete
        // recording may be extended or accepted as the end of the relation.
        if !core::mem::replace(&mut self.valid, false) {
            return refuse("cannot extend a failed source recording".into());
        }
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
        let selected = pin.unwrap_or(interval);
        if selected.terminal != interval.terminal
            || selected.end > interval.end
            || selected.end <= self.previous_end
        {
            return refuse(alloc::format!(
                "invalid source cut {selected:?} at {interval:?}"
            ));
        }
        let deferred = (interval.end - selected.end) as usize;
        let mut skip = BTreeSet::new();
        let mut next = Vec::new();
        if deferred != 0 {
            // Public Write can emit arithmetic. It follows the body and may
            // not be split off from its port by an input-only boundary move.
            if !replay
                || source.raw.len() != row_start + body_rows
                || source.num_gates != start + body_gates
            {
                return refuse(
                    "source cut crosses a public encoder or a custom paged block".into(),
                );
            }
            for op in source.operations[op_start..op_end].iter().rev() {
                match *op {
                    Operation::Add(_) => continue,
                    Operation::Row(row) => {
                        let terms = source.expand(source.raw[row].1.clone());
                        if terms
                            .iter()
                            .any(|&(w, _)| w != ONE && w as usize / 4 >= self.first)
                        {
                            return refuse(
                                "boundary row needs a carry for a fresh source wire".into(),
                            );
                        }
                        skip.insert(row);
                        next.push(terms);
                        if next.len() == deferred {
                            break;
                        }
                    }
                    _ => break,
                }
            }
            if next.len() != deferred {
                return refuse("cut crosses a gate or atomic invocation".into());
            }
            next.reverse();
        }
        let compiled = if replay {
            let names: BTreeMap<_, _> = live
                .into_iter()
                .map(|(local, global)| (global, local))
                .collect();
            let prefix = self
                .pending
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|&(global, c)| {
                            if global == ONE {
                                Ok((ONE, c))
                            } else {
                                names.get(&global).map(|&w| (w, c)).ok_or_else(|| {
                                    Error::Initialization(
                            "next page cannot load the committed input of a boundary row".into())
                                })
                            }
                        })
                        .collect::<Result<Vec<_>>>()
                })
                .collect::<Result<Vec<_>>>()?;
            let program = compile(
                source,
                &source.operations[op_start..op_end],
                names,
                first,
                &source.raw_outputs[output_start..],
                &prefix,
                &skip,
            )?;
            Some(Compiled {
                plan: Arc::new(Plan {
                    limit: R::blind_gate(),
                    held: vec![(first..first + body_gates).map(|n| n as u32).collect()],
                    slots: vec![],
                    programs: vec![program],
                    adds: body_adds,
                    constraints: body_rows,
                }),
                prefix,
                deferred,
            })
        } else {
            if !self.pending.is_empty() {
                return refuse("custom paged block cannot receive a boundary row".into());
            }
            None
        };
        self.pending = next;
        self.previous_end = selected.end;
        self.valid = true;
        Ok((selected, compiled))
    }
}

/// Executable interval over the source's committed inputs. A witness walk of
/// the source supplies the gate assignments in occurrence order.
#[derive(Clone, Debug)]
pub struct Compiled<F: Field> {
    plan: Arc<Plan<F>>,
    prefix: Vec<Vec<(u32, F)>>,
    deferred: usize,
}

impl<F: Field> Compiled<F> {
    /// The ordinary staged circuit for this interval.
    pub fn page<R: Rank, S: Pageable<F, R>>(
        &self,
        source: Arc<MultiStage<F, R, S>>,
    ) -> MultiStage<F, R, LastPagedCircuit<F, R, S, S::Last>> {
        MultiStage::new(LastPagedCircuit {
            circuit: source,
            plan: self.plan.clone(),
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
        super::check::interval::<F, R, _, _>(
            &*source,
            &page,
            first,
            first,
            &origins,
            &self.prefix,
            self.plan.constraints - self.deferred..self.plan.constraints,
        )?;
        Ok(page)
    }
}

fn compile<F: Field>(
    source: &Recording<F>,
    operations: &[Operation],
    mut names: BTreeMap<u32, u32>,
    first: usize,
    outputs: &[u32],
    prefix: &[Vec<(u32, F)>],
    skip: &BTreeSet<usize>,
) -> Result<Program<F>> {
    names.insert(ONE, ONE);
    let mut program = Program::new(0);
    for row in prefix {
        program.enforce_zero(super::pager::coeffs(row.clone()));
    }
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
            Operation::Row(i) if skip.contains(&i) => {}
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
