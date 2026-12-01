//! Physical pages of a composed relation. Source gadgets contribute gates,
//! public ports and authenticated stage reads independently of page ownership.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::ops::Range;

use ragu_core::{
    Coeff, Error, Result,
    drivers::{Driver, DriverValue},
    gadgets::{Bound, Gadget, Kind, WireStream},
    maybe::Maybe,
};
use ragu_primitives::{
    Element,
    allocator::{Allocator, Standard},
    io::{Buffer, Write},
};
use udon::field::Field;

use super::{Source, compile};
use crate::{
    Circuit, WithAux,
    paging::{check, refuse, regular::StageId, replay::Program},
    polynomials::Rank,
};

/// Logical columns of an operation, in its actual public Write order. Sharing
/// an ID obliges a fused page to equate both values. The phase identifies
/// witness data available together in the honest prover.
pub struct PortLayout {
    /// Logical public column identities.
    pub columns: Vec<u32>,
    /// Witness phase.
    pub phase: u8,
}

/// Selected source interval and the statement its physical claim consumes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PageAssignment {
    /// Consecutive source gadgets whose occurrences this page enforces.
    pub sections: Range<usize>,
    /// Exclusive atom end in the full source.
    pub end: u32,
    /// Physical gates including the reserved stages and system gate.
    pub gates: usize,
    /// Constraint rows charged to the page, including public fields and equalities.
    pub rows: usize,
    /// Source port schema exposed by the page.
    pub public: usize,
    /// Terminal commitment whose path the physical page reserves.
    pub terminal: StageId,
    /// Commitments actually added to this page's claim.
    pub loaded: Vec<StageId>,
}

impl PageAssignment {
    fn check_budget<R: Rank>(&self) -> Result<()> {
        if self.gates > R::blind_gate() {
            return Err(Error::GateBoundExceeded {
                limit: R::blind_gate(),
            });
        }
        if self.rows >= R::num_coeffs() {
            return Err(Error::ConstraintBoundExceeded {
                limit: R::num_coeffs() - 1,
            });
        }
        Ok(())
    }
}

/// Encoded public columns of a generated page, ordered by its statement.
#[derive(Gadget)]
pub struct Columns<'dr, D: Driver<'dr>> {
    #[ragu(gadget)]
    wires: WireStream<'dr, D>,
    #[ragu(value)]
    values: DriverValue<D, Vec<D::F>>,
}

impl<F: Field> Write<F> for Kind![F; @Columns<'_, _>] {
    fn write_gadget<'dr, D: Driver<'dr, F = F>, B: Buffer<'dr, D>>(
        this: &Columns<'dr, D>,
        dr: &mut D,
        buf: &mut B,
    ) -> Result<()> {
        for (index, wire) in this.wires.as_slice().iter().enumerate() {
            buf.write(
                dr,
                &Element::promote(
                    wire.clone(),
                    this.values.as_ref().map(|values| values[index]),
                ),
            )?;
        }
        Ok(())
    }
}

/// A checked circuit holding only the selected source occurrences, shared
/// public-column equalities and the actual target. There is no source
/// circuit inside this registry object.
#[derive(Clone, Debug)]
pub struct PackedPage<F: Field> {
    program: Arc<Program<F>>,
    reserved: usize,
    gates: usize,
    #[cfg(feature = "test-utils")]
    root_ranges: Vec<Range<usize>>,
}

#[cfg(feature = "test-utils")]
impl<F: Field> PackedPage<F> {
    /// Positions in the physical root segment of the selected logical gadget.
    pub fn root_range(&self, member: usize) -> Range<usize> {
        self.root_ranges[member].clone()
    }
}

impl<F: Field> Circuit<F> for PackedPage<F> {
    type Instance<'a> = &'a [F];
    type Witness<'a> = (&'a [[F; 4]], &'a [F]);
    type Output = Kind![F; Columns<'_, _>];
    type Aux<'a> = ();

    fn instance<'dr, 's: 'dr, D: Driver<'dr, F = F>>(
        &self,
        dr: &mut D,
        values: DriverValue<D, &'s [F]>,
    ) -> Result<Bound<'dr, D, Self::Output>>
    where
        Self: 'dr,
    {
        let values = D::try_just(|| {
            let values = values.take();
            if values.len() != self.program.outputs.len() {
                return refuse("incorrect fold instance length".into());
            }
            Ok(values.to_vec())
        })?;
        let mut allocator = Standard::new();
        let wires = (0..self.program.outputs.len())
            .map(|i| allocator.alloc(dr, || Ok(Coeff::Arbitrary(values.as_ref().take()[i]))))
            .collect::<Result<_>>()?;
        Ok(Columns { wires, values })
    }

    fn witness<'dr, 's: 'dr, D: Driver<'dr, F = F>>(
        &self,
        dr: &mut D,
        witness: DriverValue<D, Self::Witness<'s>>,
    ) -> Result<WithAux<Bound<'dr, D, Self::Output>, DriverValue<D, ()>>>
    where
        Self: 'dr,
    {
        let mut allocator = Standard::new();
        let reserved = (0..self.reserved)
            .map(|_| allocator.alloc(dr, || Ok(Coeff::Zero)))
            .collect::<Result<Vec<_>>>()?;
        let gates = D::try_just(|| {
            let (gates, values) = witness.as_ref().take();
            if gates.len() != self.gates || values.len() != self.program.outputs.len() {
                return refuse("incorrect fold page witness length".into());
            }
            Ok(*gates)
        })?;
        let wires = self
            .program
            .replay(dr, &reserved, &gates)?
            .into_iter()
            .collect();
        let values = witness.map(|(_, values)| values.to_vec());
        Ok(WithAux::new(Columns { wires, values }, D::unit()))
    }
}

impl<F: Field, R: Rank> Source<F, R> {
    // A candidate must name a single valid public target and a path that
    // authenticates every read. Count every repeated output equality here
    // so that a gate-feasible merge cannot overflow the row budget.
    fn assignment(&self, ports: &[PortLayout], sections: Range<usize>) -> Option<PageAssignment> {
        let first = sections.start;
        let schemas = &ports[sections.clone()];
        if schemas.iter().any(|p| p.phase != ports[first].phase) {
            return None;
        }
        let public = sections.clone().max_by_key(|&i| ports[i].columns.len())?;
        let columns: BTreeSet<_> = ports[public].columns.iter().collect();
        if schemas
            .iter()
            .any(|p| p.columns.iter().any(|id| !columns.contains(id)))
        {
            return None;
        }
        let reads: BTreeSet<_> = sections
            .clone()
            .flat_map(|i| self.sections[i].loaded.iter().copied())
            .collect();
        let (terminal, path) = self
            .inputs
            .values()
            .filter_map(|bank| {
                let path: Vec<_> = bank.path.iter().map(|ty| &self.inputs[ty]).collect();
                reads
                    .iter()
                    .all(|id| path.iter().any(|b| b.role == *id))
                    .then_some((bank.role, path))
            })
            .min_by_key(|(role, path)| {
                (path.iter().map(|b| b.wires.len()).sum::<usize>(), *role)
            })?;
        let gates = 1
            + path.iter().map(|b| b.wires.len() / 2).sum::<usize>()
            + sections
                .clone()
                .map(|i| self.sections[i].encoded_gates)
                .sum::<usize>();
        let rows = 1 + sections
            .clone()
            .map(|i| self.sections[i].encoded_rows + ports[i].columns.len())
            .sum::<usize>();
        let loaded = path
            .iter()
            .filter(|b| reads.contains(&b.role))
            .map(|b| b.role)
            .collect();
        Some(PageAssignment {
            end: self.sections[sections.end - 1].interval.end,
            gates,
            rows,
            sections,
            public,
            terminal,
            loaded,
        })
    }

    /// Choose a minimum-page partition of the complete source at gadget
    /// boundaries. For each interval try every legal terminal, charge its
    /// reserved ancestors, and unify its public columns. Re-record every
    /// emitted page independently before returning it for registration.
    ///
    /// # Errors
    /// Rejects unauthenticated reads, incompatible public schemas, an
    /// unplaceable source gadget or any difference in the emitted relation.
    pub fn pack(&self, ports: &[PortLayout]) -> Result<Vec<(PageAssignment, PackedPage<F>)>> {
        self.check_ports(ports)?;
        let n = self.sections.len();
        let mut distance = vec![usize::MAX; n + 1];
        let mut previous = vec![None; n + 1];
        distance[0] = 0;
        for start in 0..n {
            if distance[start] == usize::MAX {
                continue;
            }
            let mut gates = 0;
            for end in start + 1..=n {
                gates += self.sections[end - 1].encoded_gates;
                if gates >= R::blind_gate() {
                    break;
                }
                if distance[start] + 1 < distance[end]
                    && let Some(choice) = self.assignment(ports, start..end)
                    && choice.check_budget::<R>().is_ok()
                {
                    distance[end] = distance[start] + 1;
                    previous[end] = Some(choice);
                }
            }
        }
        let mut choices = Vec::new();
        let mut end = n;
        while end > 0 {
            let choice = previous[end].take().ok_or_else(|| {
                Error::Initialization("no legal page partition of the composed fold".into())
            })?;
            end = choice.sections.start;
            choices.push(choice);
        }
        choices.reverse();
        choices
            .into_iter()
            .map(|choice| {
                let page = self.physical_page(ports, &choice)?;
                Ok((choice, page))
            })
            .collect()
    }

    fn check_ports(&self, ports: &[PortLayout]) -> Result<()> {
        let n = self.sections.len();
        if !self.valid || self.previous_end != 0 || ports.len() != n || n == 0 {
            return refuse("packing requires one complete unconsumed fold".into());
        }
        for (section, schema) in self.sections.iter().zip(ports) {
            if schema.columns.len() != section.fields.len()
                || schema.columns.iter().collect::<BTreeSet<_>>().len() != schema.columns.len()
            {
                return refuse("ambiguous fold public columns".into());
            }
        }
        Ok(())
    }

    /// Expand a census cut directly, with the supplied public owner of each
    /// interval. Registration rechecks budgets, stage reads and the complete
    /// emitted relation. The cut must cover the source exactly once.
    ///
    /// # Errors
    /// Fails for an illegal interval or a public owner that cannot expose
    /// every column required by the participating operations.
    pub fn pack_at(
        &self,
        ports: &[PortLayout],
        cuts: &[(usize, usize)],
    ) -> Result<Vec<(PageAssignment, PackedPage<F>)>> {
        self.check_ports(ports)?;
        let mut start = 0;
        let mut pages = Vec::new();
        for &(end, public) in cuts {
            if !(start < end && end <= ports.len() && (start..end).contains(&public)) {
                return refuse("invalid physical page ends or public owner".into());
            }
            let mut choice = self.assignment(ports, start..end).ok_or_else(|| {
                Error::Initialization(
                    "pinned fold page has incompatible stages or public columns".into(),
                )
            })?;
            choice.check_budget::<R>()?;
            if ports[choice.public].columns != ports[public].columns {
                return refuse("pinned page owner has the wrong public target".into());
            }
            choice.public = public;
            let page = self.physical_page(ports, &choice)?;
            pages.push((choice, page));
            start = end;
        }
        if start != ports.len() {
            return refuse("physical cut leaves source operations without a page".into());
        }
        Ok(pages)
    }

    fn physical_page(
        &self,
        ports: &[PortLayout],
        choice: &PageAssignment,
    ) -> Result<PackedPage<F>> {
        let recording = &self.dr.recording;
        let terminal = self
            .inputs
            .values()
            .find(|b| b.role == choice.terminal)
            .expect("selected declared terminal");
        let mut live = BTreeMap::new();
        let mut reserved = 0;
        for ty in &terminal.path {
            let bank = &self.inputs[ty];
            if choice.loaded.contains(&bank.role) {
                for (slot, &global) in bank.wires.iter().take(bank.values).enumerate() {
                    let n = reserved + slot;
                    live.insert(
                        (4 * (1 + n / 2) + if n.is_multiple_of(2) { 0 } else { 3 }) as u32,
                        global,
                    );
                }
            }
            reserved += bank.wires.len();
        }
        let host = &self.sections[choice.public].fields;
        let public: BTreeMap<_, _> = ports[choice.public].columns.iter().zip(host).collect();
        let mut equalities = Vec::new();
        for i in choice.sections.clone().filter(|&i| i != choice.public) {
            for (column, &wire) in ports[i].columns.iter().zip(&self.sections[i].fields) {
                equalities.push((wire, *public[column]));
            }
        }
        let mut outputs = host.clone();
        outputs.extend(equalities.iter().flat_map(|&(a, b)| [a, b]));
        let first = 1 + reserved / 2;
        let op_start = self.sections[choice.sections.start].operations.start;
        let tail = &self.sections[choice.sections.end - 1];
        let mut program = compile(
            recording,
            recording.operations[op_start..tail.encoded_end].iter(),
            live.iter()
                .map(|(&local, &global)| (global, local))
                .collect(),
            first,
            &outputs,
        )?;
        let glue = program.outputs.split_off(host.len());
        for pair in glue.chunks_exact(2) {
            program.enforce_zero(vec![
                (pair[0][0].0, Coeff::One),
                (pair[1][0].0, Coeff::NegativeOne),
            ]);
        }
        let gates = choice
            .sections
            .clone()
            .map(|i| self.sections[i].encoded_gates)
            .sum();
        let page = PackedPage {
            program: Arc::new(program),
            #[cfg(feature = "test-utils")]
            root_ranges: {
                let mut start = first;
                choice
                    .sections
                    .clone()
                    .map(|i| {
                        let section = &self.sections[i];
                        let gates = recording.operations
                            [section.operations.start..section.encoded_end]
                            .iter()
                            .filter(|op| matches!(op, crate::paging::record::Operation::Gate(_)))
                            .count();
                        let range = start..start + gates;
                        start = range.end;
                        range
                    })
                    .collect()
            },
            reserved,
            gates,
        };
        let first_atom = choice
            .sections
            .start
            .checked_sub(1)
            .map_or(0, |i| self.sections[i].interval.end as usize);
        check::composed::<F, R, _>(
            recording,
            &recording.atoms[self.first + first_atom..self.first + tail.interval.end as usize],
            (host, &equalities),
            &page,
            first,
            &live,
        )?;
        Ok(page)
    }
}
