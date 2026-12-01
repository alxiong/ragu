//! A source recording over canonical inputs on a tree of stage commitments.
//! Sections run on one driver. Two sections loading an ancestor see the same
//! wires, while fresh gates and routine occurrences have one global identity.

use alloc::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::{any::TypeId, marker::PhantomData, ops::Range};

use ragu_core::{Coeff, Error, Result, drivers::DriverTypes, gadgets::Gadget, maybe::Empty};
use ragu_primitives::GadgetExt;
use udon::field::Field;

use super::{
    ONE, Pageable, VIRTUAL,
    page::SectionPage,
    record::{Operation, Prober, Recorder, Recording},
    refuse,
    regular::{Declaration, StageId},
    replay::{Program, Step},
};
use crate::{
    polynomials::Rank,
    staging::{MultiStage, Stage, StageBuilder, StageExt},
};

mod packing;
pub use packing::{PackedPage, PageAssignment, PortLayout};

pub use super::page::capture_section;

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
    sections: VecDeque<Section>,
    valid: bool,
    // Whole root operations left for the next interval. Their gates have
    // witness assignments from the provider that executed this section.
    pending: Range<usize>,
    pending_gates: Range<usize>,
    marker: PhantomData<R>,
}

struct Section {
    interval: Interval,
    operations: Range<usize>,
    encoded_end: usize,
    encoded_rows: usize,
    encoded_gates: usize,
    loaded: Vec<StageId>,
    gates: Range<usize>,
    body_rows: usize,
    body_adds: usize,
    plain_encoder: bool,
    outputs: Range<usize>,
    fields: Vec<u32>,
    live: BTreeMap<u32, u32>,
    first: usize,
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
            sections: VecDeque::new(),
            valid: true,
            pending: 0..0,
            pending_gates: 0..0,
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
        if !self.sections.is_empty() {
            return refuse("unemitted fold source sections".into());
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
        circuit: &Arc<MultiStage<F, R, S>>,
        loaded: &[StageId],
        replay: bool,
        pin: Option<Interval>,
    ) -> Result<(Interval, Option<Compiled<F>>)>
    where
        S::Last: 'static,
    {
        self.record(circuit, loaded)?;
        self.emit(circuit, replay, pin)
    }

    /// Append a logical operation to the fold. All operations share the same
    /// driver and canonical stage cells. Recording chooses no page ends.
    ///
    /// # Errors
    /// Rejects undeclared reads and differences from the logical operation.
    pub fn record<S: Pageable<F, R>>(
        &mut self,
        circuit: &MultiStage<F, R, S>,
        loaded: &[StageId],
    ) -> Result<()>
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
        self.sections.push_back(Section {
            interval,
            operations: op_start..op_end,
            encoded_end: source.operations.len(),
            encoded_rows: source.raw.len() - row_start,
            encoded_gates: source.num_gates - start,
            loaded: loaded.to_vec(),
            gates: start..start + body_gates,
            body_rows,
            body_adds,
            plain_encoder: source.raw.len() == row_start + body_rows
                && source.num_gates == start + body_gates,
            outputs: output_start..source.raw_outputs.len(),
            fields: fields.iter().map(|f| *f.wire()).collect(),
            live,
            first,
        });
        self.valid = true;
        Ok(())
    }

    /// Emit the next physical interval from an already recorded fold.
    ///
    /// # Errors
    /// Rejects invalid cuts, unavailable inputs and a physical relation
    /// whose constraints or public outputs differ from the source.
    pub fn emit<S: Pageable<F, R>>(
        &mut self,
        circuit: &Arc<MultiStage<F, R, S>>,
        replay: bool,
        pin: Option<Interval>,
    ) -> Result<(Interval, Option<Compiled<F>>)>
    where
        S::Last: 'static,
    {
        if !core::mem::replace(&mut self.valid, false) {
            return refuse("cannot emit a failed fold recording".into());
        }
        let Section {
            interval,
            operations,
            gates,
            body_rows,
            body_adds,
            plain_encoder,
            outputs,
            fields,
            live,
            first,
            ..
        } = self
            .sections
            .pop_front()
            .ok_or_else(|| Error::Initialization("no recorded fold section".into()))?;
        let source = &self.dr.recording;
        let (op_start, op_end) = (operations.start, operations.end);
        let start = gates.start;
        let body_gates = gates.len();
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
        let operations = &source.operations[op_start..op_end];
        // A root call is one atom regardless of its body. Adds describe linear
        // expressions and are reconstructed wherever an interval reads them.
        let split = if deferred == 0 {
            op_end
        } else {
            if !replay || !plain_encoder {
                return refuse(
                    "cut crosses the source port encoder or a custom paged block".into(),
                );
            }
            operations
                .iter()
                .enumerate()
                .rev()
                .filter(|(_, op)| !matches!(op, Operation::Add(_)))
                .nth(deferred - 1)
                .map(|(offset, _)| op_start + offset)
                .ok_or_else(|| {
                    Error::Initialization("cut ends before this witness provider".into())
                })?
        };
        let assigned_gates = source.operations[op_start..split]
            .iter()
            .map(|op| match op {
                Operation::Gate(_) => 1,
                Operation::Call(i) => source.invocations[*i].gates.len(),
                _ => 0,
            })
            .sum::<usize>();
        let outgoing = start + assigned_gates..start + body_gates;
        let compiled = if replay {
            let names = live
                .iter()
                .map(|(&local, &global)| (global, local))
                .collect();
            let program = compile(
                source,
                source.operations[self.pending.clone()]
                    .iter()
                    .chain(&source.operations[op_start..split]),
                names,
                first,
                &source.raw_outputs[outputs],
            )?;
            let compiled = Compiled {
                program: Arc::new(program),
                source_gates: body_gates,
                source_adds: body_adds,
                source_rows: body_rows,
                incoming: self.pending_gates.clone(),
                outgoing: outgoing.clone(),
            };
            let page = compiled.page(circuit.clone());
            super::check::composed::<F, R, _>(
                source,
                &source.atoms
                    [self.first + self.previous_end as usize..self.first + selected.end as usize],
                (&fields, &[]),
                &page,
                first,
                &live,
            )?;
            Some(compiled)
        } else {
            if !self.pending.is_empty() {
                return refuse("custom paged block cannot receive source atoms".into());
            }
            None
        };
        self.pending = split..op_end;
        self.pending_gates = outgoing;
        self.previous_end = selected.end;
        self.valid = true;
        Ok((selected, compiled))
    }
}

/// Gate assignments awaiting the page that owns their source atoms. These
/// values are private advice. The accepting relation replays each original gate.
#[derive(Clone, Debug)]
pub struct Deferred<F> {
    pub(super) gates: Range<usize>,
    pub(super) values: Vec<[F; 4]>,
}

impl<F> Default for Deferred<F> {
    fn default() -> Self {
        Self {
            gates: 0..0,
            values: Vec::new(),
        }
    }
}

impl<F> Deferred<F> {
    /// Whether every assignment has reached its owning page.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
}

/// An interval validated by re-recording its physical staged page.
#[derive(Clone, Debug)]
pub struct Compiled<F: Field> {
    pub(super) program: Arc<Program<F>>,
    pub(super) source_gates: usize,
    pub(super) source_adds: usize,
    pub(super) source_rows: usize,
    pub(super) incoming: Range<usize>,
    pub(super) outgoing: Range<usize>,
}

impl<F: Field> Compiled<F> {
    /// Whether a previous provider must run before this page can be traced.
    pub fn needs_assignments(&self) -> bool {
        !self.incoming.is_empty()
    }

    /// Whether this page shares a witness provider's gate assignments with
    /// its neighbor. Such pages have to trace in source order.
    pub fn shares_assignments(&self) -> bool {
        self.needs_assignments() || !self.outgoing.is_empty()
    }

    /// Construct the staged relation for the validated source.
    pub fn page<R: Rank, S: Pageable<F, R>>(
        &self,
        source: Arc<MultiStage<F, R, S>>,
    ) -> MultiStage<F, R, SectionPage<F, R, S>> {
        MultiStage::new(SectionPage {
            source,
            compiled: self.clone(),
        })
    }
}

fn compile<'a, F: Field>(
    source: &Recording<F>,
    operations: impl Iterator<Item = &'a Operation>,
    mut names: BTreeMap<u32, u32>,
    first: usize,
    outputs: &[u32],
) -> Result<Program<F>> {
    names.insert(ONE, ONE);
    let mut program = Program::new(0);
    let mut own = first as u32;
    // At a boundary an expression may have been made in another interval.
    // Rebuild it only from source wires available here. Fresh gates without
    // a checked transport cannot be read just because their witness is known.
    let get = |program: &mut Program<F>, names: &mut BTreeMap<u32, u32>, w: u32| -> Result<u32> {
        if let Some(&local) = names.get(&w) {
            return Ok(local);
        }
        let terms = source
            .expand(vec![(w, F::ONE)])
            .into_iter()
            .map(|(wire, coeff)| {
                names
                    .get(&wire)
                    .copied()
                    .map(|local| (local, coeff))
                    .ok_or_else(|| {
                        Error::Initialization(
                            "cut needs a committed copy of a source wire outside its interval"
                                .into(),
                        )
                    })
            })
            .collect::<Result<Vec<_>>>()?;
        let local = program.add(super::pager::coeffs(terms));
        names.insert(w, local);
        Ok(local)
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
                    .map(|n| get(&mut program, &mut names, source.virtuals[n][0].0))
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
                        .map(|&(w, c)| Ok((get(&mut program, &mut names, w)?, c)))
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
        let local = get(&mut program, &mut names, w)?;
        program.outputs.push(vec![(local, Coeff::One)]);
    }
    Ok(program)
}
