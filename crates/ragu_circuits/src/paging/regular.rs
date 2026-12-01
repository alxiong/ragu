//! Pinned, source-order pages on a tree of committed stages.
//!
//! The recipe uses protocol stage roles as names. Registration checks them
//! against the typed stage declarations. Page circuits and the lists of
//! commitments for their claims come from the same checked paths.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    sync::Arc,
    vec,
    vec::Vec,
};
use core::{any::TypeId, marker::PhantomData};

use ragu_core::{Error, Result};
use udon::field::Field;

use super::{
    Captured, Checked, LastPagedCircuit, ONE, Pageable, PagedCircuit, Pages, Plan, VIRTUAL, refuse,
};
use crate::{
    polynomials::Rank,
    staging::{MultiStage, Stage},
};

/// Version of the recipe interpreter. A profile pins this with its tables.
pub const VERSION: u16 = 1;

/// Protocol commitment identity within this side of the fold.
pub type StageId = u16;

/// The parent is declared before its children. Siblings may occupy the same
/// gate offsets in distinct polynomials.
#[derive(Clone, Copy, Debug)]
pub struct StageSpec {
    /// The role of this stage polynomial.
    pub id: StageId,
    /// The preceding stage on any path to this stage.
    pub parent: Option<StageId>,
    /// The number of field values, excluding the odd slot's gate padding.
    pub values: u32,
}

/// Consecutive slots of a source stage, identified by its index in the
/// monolith's stage chain and its first logical slot.
#[derive(Clone, Copy, Debug)]
pub struct InputRun {
    /// Stage in the source circuit.
    pub source: u16,
    /// First source slot.
    pub first: u32,
    /// Number of consecutive values.
    pub count: u32,
    /// Committed stage receiving the values.
    pub stage: StageId,
    /// First destination slot.
    pub slot: u32,
}

/// The public instance supplied to this page's claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// The source circuit's ordered public instance.
    Source,
    /// The zero suffix and final ONE.
    Suffix,
}

/// One consecutive interval of root operations.
#[derive(Clone, Copy, Debug)]
pub struct PageSpec {
    /// Final non-page stage on the path this page loads.
    pub terminal: StageId,
    /// Exclusive end in the source atom stream.
    pub end: u32,
    /// Public target selected by the claim.
    pub target: Target,
}

/// Override the common-ancestor host of a canonical carry. Carries are
/// numbered in source occurrence order, including routine input reads.
#[derive(Clone, Copy, Debug)]
pub struct Route {
    /// Canonical carry index.
    pub carry: u32,
    /// Ancestor of every page using the carry, including its producer.
    pub stage: StageId,
}

/// Transcript facts supplied by the protocol after checking the actual
/// write or bridge link. Positions count completed messages and squeezes in
/// one event stream. A stage can have several authenticated routes.
#[derive(Default)]
pub struct BindingSchedule<'a> {
    /// Required source annotations as (name, squeeze index, component count).
    pub requirements: &'a [(&'static str, usize, usize)],
    /// (Stage role, position of its authenticated commitment).
    pub absorbs: &'a [(StageId, usize)],
    /// Event position of each named squeeze, in protocol order.
    pub squeezes: &'a [usize],
}

/// Compact tables stored in a profile. Registration interprets exactly one cut.
pub struct SidePlan<'a> {
    /// Recipe format version.
    pub version: u16,
    /// Stage declarations in parent-first order.
    pub stages: &'a [StageSpec],
    /// Logical input homes.
    pub inputs: &'a [InputRun],
    /// Consecutive page ends.
    pub pages: &'a [PageSpec],
    /// Exceptional carry hosts.
    pub routes: &'a [Route],
}

/// The protocol's typed stage for a commitment role, supplied independently
/// of the recipe that chooses hosts and page boundaries.
pub struct Declaration {
    pub(super) id: StageId,
    pub(super) stage: TypeId,
    pub(super) parent: TypeId,
    pub(super) values: usize,
    pub(super) first_gate: usize,
}

impl Declaration {
    /// Use the same concrete stage that constructs the commitment and mask.
    pub fn of<F: Field, R: Rank, S: Stage<F, R> + 'static>(id: StageId) -> Self
    where
        S::Parent: 'static,
    {
        Self {
            id,
            stage: TypeId::of::<S>(),
            parent: TypeId::of::<S::Parent>(),
            values: S::values(),
            first_gate: S::skip_gates(),
        }
    }
}

/// Check a recipe that keeps each protocol input in its own typed stage.
/// The stage type fixes capacity and input order. Only parent and commitment
/// roles need to be stored for this placement.
///
/// # Errors
/// Rejects missing or duplicated stages, the wrong ancestry, or an oversized
/// reservation, including ancestors skipped by a page.
pub fn check_canonical_stages<R: Rank>(
    parents: &[(StageId, Option<StageId>)],
    declarations: &[Declaration],
) -> Result<()> {
    if parents.len() != declarations.len() {
        return refuse("canonical input bank count differs from the recipe".into());
    }
    let specs = parents
        .iter()
        .zip(declarations)
        .map(|(&(id, parent), d)| {
            if id != d.id {
                return refuse("canonical input order differs from the recipe".into());
            }
            let values = u32::try_from(d.values)
                .map_err(|_| invalid("input bank exceeds recipe capacity"))?;
            Ok(StageSpec { id, parent, values })
        })
        .collect::<Result<Vec<_>>>()?;
    banks::<R>(&specs, declarations)?;
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Cell(StageId, usize);

struct Bank {
    ty: TypeId,
    path: Vec<StageId>,
    first_gate: usize,
    values: usize,
    occupied: BTreeMap<usize, u32>,
}

impl Bank {
    fn wire(&self, slot: usize) -> u32 {
        4 * (self.first_gate + slot / 2) as u32 + if slot.is_multiple_of(2) { 0 } else { 3 }
    }
}

fn invalid(reason: &'static str) -> Error {
    Error::Initialization(reason.into())
}

fn banks<R: Rank>(
    specs: &[StageSpec],
    declarations: &[Declaration],
) -> Result<BTreeMap<StageId, Bank>> {
    let by_id: BTreeMap<_, _> = declarations.iter().map(|d| (d.id, d)).collect();
    if by_id.len() != declarations.len() {
        return refuse("duplicate protocol commitment role".into());
    }
    let mut banks = BTreeMap::<StageId, Bank>::new();
    for spec in specs {
        let decl = by_id
            .get(&spec.id)
            .ok_or_else(|| invalid("undeclared commitment role"))?;
        let (mut path, parent_type, first_gate) = if let Some(parent) = spec.parent {
            let parent = banks
                .get(&parent)
                .ok_or_else(|| invalid("stage parent must precede child"))?;
            (
                parent.path.clone(),
                parent.ty,
                parent.first_gate + parent.values.div_ceil(2),
            )
        } else {
            (vec![], TypeId::of::<()>(), 1)
        };
        if parent_type != decl.parent
            || first_gate != decl.first_gate
            || spec.values as usize != decl.values
            || first_gate
                .checked_add(decl.values.div_ceil(2))
                .is_none_or(|end| end > R::blind_gate() || end >= VIRTUAL as usize / 4)
        {
            return refuse(format!(
                "stage {} disagrees with its typed layout or exceeds rank",
                spec.id
            ));
        }
        path.push(spec.id);
        if banks
            .insert(
                spec.id,
                Bank {
                    ty: decl.stage,
                    path,
                    first_gate,
                    values: decl.values,
                    occupied: BTreeMap::new(),
                },
            )
            .is_some()
        {
            return refuse(format!("duplicate stage role {}", spec.id));
        }
    }
    Ok(banks)
}

/// The unique origin of a stage value the honest prover must provide.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Origin {
    /// A logical protocol input, by source stage and slot.
    Input(usize, usize),
    /// A canonical copy, identified by its unique definition.
    Carry(usize),
}

/// The checked stage roles to load and the target to evaluate for a page.
pub struct PageBinding {
    stages: Vec<StageId>,
    target: Target,
}

impl PageBinding {
    /// The commitments in root-to-terminal order.
    pub fn stages(&self) -> &[StageId] {
        &self.stages
    }
    /// The instance expected by the page's actual output wrapper.
    pub fn target(&self) -> Target {
        self.target
    }
}

/// The page circuit and its claim binding. Construction checks the emitted
/// rows on the supplied typed stage path.
pub struct BoundPage<'a, C> {
    /// Circuit to register.
    pub circuit: C,
    /// Stage and public target roles for its recursive and terminal claims.
    pub binding: &'a PageBinding,
}

struct Projection {
    binding: PageBinding,
    terminal: TypeId,
    physical_first: usize,
    /// Physical reserved wires to logical names for re-recording this page.
    origins: BTreeMap<u32, u32>,
}

/// Find source-order ends for a proposed sequence of terminal stages. Used
/// offline. Registration always expands the pinned ends directly.
///
/// Start with the longest prefix fitting the available gates and rows after
/// reserving ancestors, the public encoder and the registry tag. Rebuild
/// the actual carries for the cut. If the glue does not fit, try moving
/// one boundary to a nearby root atom. Routine interiors are never candidates.
///
/// # Errors
/// Reports invalid stage roles, oversized atoms and cuts the chosen family
/// cannot express. Each typed page must still pass its registration check.
#[cfg(any(test, feature = "test-utils"))]
pub fn first_fit<F: Field, R: Rank, S: Pageable<F, R>>(
    circuit: impl Into<Arc<MultiStage<F, R, S>>>,
    declarations: &[Declaration],
    stages: &[StageSpec],
    inputs: &[InputRun],
    terminals: &[StageId],
    routes: &[Route],
    schedule: &BindingSchedule<'_>,
) -> Result<Vec<PageSpec>> {
    use super::record::{Atom, Recording};
    let circuit = circuit.into();
    let hosts = banks::<R>(stages, declarations)?;
    let body = Recording::raw_of(&*circuit)?;
    let encoded = Recording::whole_of(&*circuit)?;
    let output_gates = encoded
        .num_gates
        .checked_sub(body.num_gates)
        .ok_or_else(|| invalid("public encoder changed the source gate count"))?;
    let output_rows = encoded
        .raw
        .len()
        .checked_sub(body.raw.len())
        .ok_or_else(|| invalid("public encoder changed the source row count"))?;
    let first = super::Stages::of::<F, R, S>().own_start();
    let atoms = body
        .atoms
        .get(first..)
        .ok_or_else(|| invalid("missing source inputs"))?;
    let count = terminals.len();
    if count == 0 || (count > 1 && count > atoms.len()) {
        return refuse("cannot assign a source interval to each terminal".into());
    }

    // Cumulative costs include invocation-internal gates and input-only rows.
    let mut costs = vec![(0usize, 0usize)];
    let (mut gates, mut rows) = (0, 0);
    for atom in atoms {
        match *atom {
            Atom::Gate(_) => gates += 1,
            Atom::Row(_) => rows += 1,
            Atom::Call(i) => {
                gates += body.invocations[i].gates.len();
                rows += body.invocations[i].constraints.len();
            }
        }
        costs.push((gates, rows));
    }
    let mut rooms = Vec::with_capacity(count);
    for (i, terminal) in terminals.iter().enumerate() {
        let host = hosts
            .get(terminal)
            .ok_or_else(|| invalid("unknown census terminal"))?;
        let last = i + 1 == count;
        let reserved =
            host.first_gate + host.values.div_ceil(2) + if last { output_gates } else { 0 };
        let scaffold = if last { output_rows } else { 2 };
        let gate_room = R::blind_gate()
            .checked_sub(reserved)
            .ok_or_else(|| invalid("terminal and output exceed gate budget"))?;
        let row_room = (R::num_coeffs() - 1)
            .checked_sub(scaffold)
            .ok_or_else(|| invalid("public output exceeds row budget"))?;
        rooms.push((gate_room, row_room));
    }
    let fits = |i: usize, start: usize, end: usize| {
        costs[end].0 - costs[start].0 <= rooms[i].0 && costs[end].1 - costs[start].1 <= rooms[i].1
    };
    let mut pages = Vec::with_capacity(count);
    let mut start = 0;
    for (i, &terminal) in terminals.iter().enumerate() {
        let last = i + 1 == count;
        let limit = atoms.len() - (count - i - 1);
        let mut end = start;
        while end < limit && fits(i, start, end + 1) {
            end += 1;
        }
        if (end == start && count > 1) || (last && end != limit) {
            return refuse(format!(
                "atom {end} does not fit on page {i} ending at stage {terminal}"
            ));
        }
        pages.push(PageSpec {
            terminal,
            end: u32::try_from(end).map_err(|_| invalid("source exceeds recipe format"))?,
            target: if last { Target::Source } else { Target::Suffix },
        });
        start = end;
    }
    let validate = |pages: &[PageSpec]| {
        SidePlan {
            version: VERSION,
            stages,
            inputs,
            pages,
            routes,
        }
        .expand_bound(circuit.clone(), declarations, schedule)
        .map(|_| ())
    };
    let Err(first_error) = validate(&pages) else {
        return Ok(pages);
    };
    for i in 0..count - 1 {
        let start = if i == 0 { 0 } else { pages[i - 1].end };
        let end = pages[i].end;
        let next = pages[i + 1].end;
        for delta in [-1, 1, -2, 2, -4, 4, -8, 8] {
            if let Some(edge) = end.checked_add_signed(delta)
                && edge > start
                && edge < next
                && fits(i, start as usize, edge as usize)
                && fits(i + 1, edge as usize, next as usize)
            {
                pages[i].end = edge;
                if validate(&pages).is_ok() {
                    return Ok(pages);
                }
            }
        }
        pages[i].end = end;
    }
    Err(first_error)
}

/// Expanded recipe. Source canonical inputs have one home, and each copy
/// has one writer in a stage shared by its producer and all consumers.
pub struct RegularPages<F: Field, R: Rank, S: Pageable<F, R>> {
    logical: Checked<F, R, S>,
    physical: Arc<Plan<F>>,
    projections: Vec<Projection>,
    banks: BTreeMap<StageId, Bank>,
    carry_homes: Vec<Cell>,
    input_homes: Vec<(usize, usize, Cell)>,
}

impl SidePlan<'_> {
    /// Interpret one recipe against the recorded source. The returned accessors
    /// check each typed page before handing it to the registry.
    ///
    /// # Errors
    ///
    /// Rejects invalid stages, intervals, source input aliases, inaccessible
    /// reads, missing writers, exhausted hosts and invalid public targets.
    pub fn expand<F: Field, R: Rank, S: Pageable<F, R>>(
        &self,
        circuit: impl Into<Arc<MultiStage<F, R, S>>>,
        declarations: &[Declaration],
    ) -> Result<RegularPages<F, R, S>> {
        self.expand_bound(circuit, declarations, &BindingSchedule::default())
    }

    /// Expand the layout and discharge every declared prefix obligation from
    /// the actual input homes and checked copy definitions.
    ///
    /// # Errors
    /// Also rejects missing or unexpected annotations, incomplete component
    /// lists and a stage authenticated at or after the required squeeze.
    pub fn expand_bound<F: Field, R: Rank, S: Pageable<F, R>>(
        &self,
        circuit: impl Into<Arc<MultiStage<F, R, S>>>,
        declarations: &[Declaration],
        schedule: &BindingSchedule<'_>,
    ) -> Result<RegularPages<F, R, S>> {
        if self.version != VERSION || self.pages.is_empty() {
            return refuse("unsupported or empty regular recipe".into());
        }
        let mut banks = banks::<R>(self.stages, declarations)?;
        for (index, spec) in self.pages.iter().enumerate() {
            if !banks.contains_key(&spec.terminal)
                || (spec.target == Target::Source) != (index + 1 == self.pages.len())
            {
                return refuse(format!("invalid stage or public target on page {index}"));
            }
        }
        let ends: Vec<_> = self.pages.iter().map(|page| page.end as usize).collect();
        let logical = Pages::pinned(circuit.into(), &ends, VIRTUAL as usize / 4 - 1)?;
        let pages = logical.pages();
        let mut physical = (*pages.plan).clone();
        let layout = &pages.layout;

        let mut homes = BTreeMap::new();
        let mut input_homes = Vec::new();
        let capacities = S::Last::value_counts();
        for run in self.inputs {
            let source = run.source as usize;
            let span = pages
                .stages
                .spans
                .get(source)
                .ok_or_else(|| invalid("unknown source stage"))?;
            let bank = banks
                .get_mut(&run.stage)
                .ok_or_else(|| invalid("unknown input host"))?;
            if run
                .first
                .checked_add(run.count)
                .is_none_or(|end| end as usize > capacities[source])
                || run
                    .slot
                    .checked_add(run.count)
                    .is_none_or(|end| end as usize > bank.values)
            {
                return refuse("input run exceeds the source or destination stage".into());
            }
            for offset in 0..run.count as usize {
                let i = run.first as usize + offset;
                let wire =
                    4 * (span.start + i / 2) as u32 + if i.is_multiple_of(2) { 0 } else { 3 };
                let cell = Cell(run.stage, run.slot as usize + offset);
                if homes.insert(wire, cell).is_some()
                    || bank.occupied.insert(cell.1, wire).is_some()
                {
                    return refuse("overlapping input runs".into());
                }
                input_homes.push((source, i, cell));
            }
        }

        // Include the defining row as a use. A host must be visible to the
        // writer even if every consumer is on the other branch.
        let mut readers = vec![BTreeSet::new(); physical.slots.len()];
        for (index, program) in physical.programs.iter_mut().enumerate() {
            program.map_wires(|wire| {
                let gate = (wire / 4) as usize;
                if layout.carry.contains(&gate) {
                    let slot = 2 * (gate - layout.carry.start) + usize::from(wire % 4 == 3);
                    readers
                        .get_mut(slot)
                        .ok_or_else(|| invalid("read of undefined carry"))?
                        .insert(index);
                }
                Ok(wire)
            })?;
        }
        let mut overrides = BTreeMap::new();
        for route in self.routes {
            if route.carry as usize >= readers.len()
                || overrides
                    .insert(route.carry as usize, route.stage)
                    .is_some()
            {
                return refuse("unknown or repeated carry override".into());
            }
        }
        let mut next = BTreeMap::new();
        let mut carry_homes = Vec::new();
        for (slot, readers) in readers.iter().enumerate() {
            let mut paths = readers
                .iter()
                .map(|&p| banks[&self.pages[p].terminal].path.as_slice());
            let mut common = paths
                .next()
                .ok_or_else(|| invalid("unused carry definition"))?;
            for path in paths {
                common = &common[..common.iter().zip(path).take_while(|(a, b)| a == b).count()];
            }
            let &id = overrides
                .get(&slot)
                .or_else(|| common.last())
                .filter(|id| common.contains(id))
                .ok_or_else(|| invalid("no common carry host for the producer and readers"))?;
            let bank = banks.get_mut(&id).expect("common stage");
            let free = next.entry(id).or_insert(0usize);
            while bank.occupied.contains_key(free) {
                *free += 1;
            }
            if *free >= bank.values {
                return refuse(format!("stage {id} has no slot for carry {slot}"));
            }
            let wire = 4 * (layout.carry.start + slot / 2) as u32
                + if slot.is_multiple_of(2) { 0 } else { 3 };
            let cell = Cell(id, *free);
            bank.occupied.insert(*free, wire);
            homes.insert(wire, cell);
            carry_homes.push(cell);
            *free += 1;
        }

        let mut projections = Vec::with_capacity(self.pages.len());
        for (spec, program) in self.pages.iter().zip(&mut physical.programs) {
            let terminal = &banks[&spec.terminal];
            let physical_first = terminal.first_gate + terminal.values.div_ceil(2);
            if physical_first + program.gates() > R::blind_gate() {
                return refuse(format!(
                    "page ending at atom {} exceeds its gate budget",
                    spec.end
                ));
            }
            let path = &terminal.path;
            program.map_wires(|wire| {
                if wire == ONE || wire & VIRTUAL != 0 {
                    return Ok(wire);
                }
                let gate = (wire / 4) as usize;
                if gate >= layout.carry.end {
                    return Ok(4 * (physical_first + gate - layout.carry.end) as u32 + wire % 4);
                }
                let cell = homes
                    .get(&wire)
                    .filter(|cell| path.contains(&cell.0))
                    .ok_or_else(|| invalid("page reads an unplaced input or a sibling stage"))?;
                Ok(banks[&cell.0].wire(cell.1))
            })?;
            let origins = path
                .iter()
                .flat_map(|id| {
                    let bank = &banks[id];
                    bank.occupied
                        .iter()
                        .map(|(&slot, &wire)| (bank.wire(slot), wire))
                })
                .collect();
            projections.push(Projection {
                binding: PageBinding {
                    stages: path.clone(),
                    target: spec.target,
                },
                terminal: terminal.ty,
                physical_first,
                origins,
            });
        }
        let pages = RegularPages {
            logical,
            physical: Arc::new(physical),
            projections,
            banks,
            carry_homes,
            input_homes,
        };
        pages.check_bindings(schedule)?;
        Ok(pages)
    }
}

impl<F: Field, R: Rank, S: Pageable<F, R>> RegularPages<F, R, S> {
    fn check_bindings(&self, schedule: &BindingSchedule<'_>) -> Result<()> {
        use super::record::Recording;
        let pages = self.logical.pages();
        let mut source = Recording::raw_of(&*pages.circuit)?;
        if source.deadlines.is_empty() && schedule.requirements.is_empty() {
            return Ok(());
        }
        if schedule.squeezes.windows(2).any(|w| w[0] >= w[1]) {
            return refuse("squeeze events out of order".into());
        }
        let mut absorbed = BTreeMap::<StageId, usize>::new();
        for &(role, position) in schedule.absorbs {
            if !self.banks.contains_key(&role) || schedule.squeezes.contains(&position) {
                return refuse("unknown stage or overlapping absorb and squeeze".into());
            }
            let first = absorbed.entry(role).or_insert(position);
            *first = (*first).min(position);
        }
        let mut input_at = BTreeMap::new();
        for &(stage, slot, cell) in &self.input_homes {
            let wire = 4 * (pages.stages.spans[stage].start + slot / 2) as u32
                + if slot.is_multiple_of(2) { 0 } else { 3 };
            if let Some(&position) = absorbed.get(&cell.0) {
                input_at.insert(wire, position);
            }
        }
        let mut copy_at = BTreeMap::new();
        for (form, home) in self.physical.slots.iter().zip(&self.carry_homes) {
            if let Some(&position) = absorbed.get(&home.0) {
                copy_at.insert(super::pager::normalized(form).2, position);
            }
        }
        let owners = self
            .physical
            .held
            .iter()
            .enumerate()
            .flat_map(|(page, gates)| gates.iter().map(move |&gate| (gate, page)))
            .collect::<BTreeMap<_, _>>();
        for &(name, round, count) in schedule.requirements {
            let at = *schedule
                .squeezes
                .get(round)
                .ok_or_else(|| invalid("unknown squeeze"))?;
            let wires = source
                .deadlines
                .remove(&(name, round))
                .filter(|wires| count != 0 && wires.len() == count)
                .ok_or_else(|| {
                    Error::Initialization(format!("missing or incomplete annotation {name}").into())
                })?;
            for (component, wire) in wires.into_iter().enumerate() {
                let mut groups = BTreeMap::<usize, Vec<(u32, F)>>::new();
                let mut ready = true;
                for (w, c) in source.expand(vec![(wire, F::ONE)]) {
                    if let Some(&owner) = owners.get(&(w / 4)) {
                        groups.entry(owner).or_default().push((w, c));
                    } else if w != ONE {
                        ready &= input_at.get(&w).is_some_and(|&p| p < at);
                    }
                }
                if !ready
                    || groups.values().any(|terms| {
                        !copy_at
                            .get(&super::pager::normalized(terms).2)
                            .is_some_and(|&p| p < at)
                    })
                {
                    return refuse(format!(
                        "{name}[{component}] is not bound before squeeze {round}"
                    ));
                }
            }
        }
        if !source.deadlines.is_empty() {
            return refuse("source contains an unchecked binding annotation".into());
        }
        Ok(())
    }

    /// The assignments of fresh source gates and canonical carry expressions.
    ///
    /// # Errors
    /// Propagates source witness or capture errors.
    pub fn capture(&self, witness: S::Witness<'_>) -> Result<Captured<F>> {
        self.logical.pages().capture(witness)
    }

    /// Fill a particular stage from authenticated source stage values (in
    /// source stage order) and the carries computed during source execution.
    /// Unobserved capacity is filled with zero.
    ///
    /// # Errors
    /// Reports missing input or carry values and unknown stages.
    pub fn stage_values(&self, stage: StageId, inputs: &[&[F]], carries: &[F]) -> Result<Vec<F>> {
        self.fill_stage(stage, |origin| match origin {
            Origin::Input(source, i) => inputs
                .get(source)
                .and_then(|values| values.get(i))
                .copied()
                .ok_or_else(|| invalid("missing source input")),
            Origin::Carry(i) => carries
                .get(i)
                .copied()
                .ok_or_else(|| invalid("missing carry value")),
        })
    }

    fn origins(&self, stage: StageId) -> impl Iterator<Item = (usize, Origin)> + '_ {
        self.input_homes
            .iter()
            .filter(move |(_, _, cell)| cell.0 == stage)
            .map(|&(source, i, cell)| (cell.1, Origin::Input(source, i)))
            .chain(
                self.carry_homes
                    .iter()
                    .enumerate()
                    .filter(move |(_, cell)| cell.0 == stage)
                    .map(|(i, cell)| (cell.1, Origin::Carry(i))),
            )
    }

    /// Build one stage when its message is due, asking the provider only for
    /// that stage's occupied slots. Spare capacity contains zero.
    ///
    /// # Errors
    /// Rejects unknown stages and propagates unavailable provider inputs.
    pub fn fill_stage(
        &self,
        stage: StageId,
        mut provide: impl FnMut(Origin) -> Result<F>,
    ) -> Result<Vec<F>> {
        let bank = self
            .banks
            .get(&stage)
            .ok_or_else(|| invalid("unknown stage"))?;
        let mut values = vec![F::ZERO; bank.values];
        for (slot, origin) in self.origins(stage) {
            values[slot] = provide(origin)?;
        }
        Ok(values)
    }

    /// Check the dependencies of every value to be filled by the stage
    /// provider against its scheduled squeeze.
    ///
    /// # Errors
    /// Rejects a stage that needs a value unavailable at its message.
    pub fn available_before(
        &self,
        stage: StageId,
        round: usize,
        availability: &super::availability::Availability<Origin>,
    ) -> Result<()> {
        if !self.banks.contains_key(&stage) {
            return refuse("unknown witness stage".into());
        }
        self.origins(stage)
            .try_for_each(|(_, origin)| availability.before(&origin, round))
    }

    fn projection<L: Stage<F, R> + 'static>(
        &self,
        index: usize,
        target: Target,
    ) -> Result<&Projection> {
        self.projections
            .get(index)
            .filter(|p| p.terminal == TypeId::of::<L>() && p.binding.target == target)
            .ok_or_else(|| invalid("registered page terminal or target differs from the recipe"))
    }

    /// Construct and check a page with the zero-suffix target.
    ///
    /// # Errors
    /// Rejects a mismatched page, stage declaration, relation or rank budget.
    pub fn page<L: Stage<F, R> + 'static>(
        &self,
        index: usize,
    ) -> Result<BoundPage<'_, MultiStage<F, R, PagedCircuit<F, R, S, L>>>> {
        let projection = self.projection::<L>(index, Target::Suffix)?;
        let circuit = MultiStage::new(PagedCircuit {
            plan: self.physical.clone(),
            index,
            _marker: PhantomData,
        });
        super::check::relocated::<F, R, _, _>(
            &self.logical.page(index),
            &circuit,
            self.logical.pages().layout.carry.end,
            projection.physical_first,
            &projection.origins,
        )?;
        Ok(BoundPage {
            circuit,
            binding: &projection.binding,
        })
    }

    /// Construct and check the page carrying the source's actual output wrapper.
    ///
    /// # Errors
    /// Rejects a mismatched terminal, relation, ordered output or rank budget.
    pub fn last<L: Stage<F, R> + 'static>(
        &self,
    ) -> Result<BoundPage<'_, MultiStage<F, R, LastPagedCircuit<F, R, S, L>>>> {
        let index = self.projections.len() - 1;
        let projection = self.projection::<L>(index, Target::Source)?;
        let circuit = MultiStage::new(LastPagedCircuit {
            plan: self.physical.clone(),
            circuit: self.logical.pages().circuit.clone(),
            _last: PhantomData,
        });
        super::check::relocated::<F, R, _, _>(
            &self.logical.last(),
            &circuit,
            self.logical.pages().layout.carry.end,
            projection.physical_first,
            &projection.origins,
        )?;
        Ok(BoundPage {
            circuit,
            binding: &projection.binding,
        })
    }
}
