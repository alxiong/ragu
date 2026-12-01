//! Use a protocol-approved, late stage to carry values between arbitrary
//! pages. Registration checks every relocated row and public output against
//! the ordinary checked cut, including the definitions of the carry slots.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
    vec::Vec,
};
use core::marker::PhantomData;

use ragu_core::Result;
use udon::field::Field;

use super::{
    LastPagedCircuit, ONE, Pageable, PagedCircuit, Pages, Plan, Planned, Stages, VIRTUAL, check,
    record::Recording, refuse,
};
use crate::{
    Blind, CircuitExt, Trace, WithAux,
    polynomials::{Rank, sparse},
    registry::RegistryBuilder,
    staging::{MultiStage, Stage, stage_rx},
};

/// A typed path from a stage to one of its ancestors, including itself.
/// Each step follows the associated parent, so a same-sized sibling cannot
/// supply the stage polynomial of a shorter page.
pub struct Ancestor<F, R, From, To>(PhantomData<(F, R, From, To)>);

impl<F, R, S> Ancestor<F, R, S, S> {
    /// Start at the source terminal.
    pub const fn here() -> Self {
        Self(PhantomData)
    }
}

impl<F: Field, R: Rank, From, To: Stage<F, R>> Ancestor<F, R, From, To> {
    /// Follow the current stage's declared parent.
    pub const fn parent(self) -> Ancestor<F, R, From, To::Parent> {
        Ancestor(PhantomData)
    }
}

/// Replay data for a cut whose carries live inside an existing stage.
#[derive(Clone, Debug)]
pub struct Hosted<F: Field> {
    physical: Arc<Plan<F>>,
    first: usize,
    capacity: usize,
    source_pages: Vec<usize>,
    prefix_pages: usize,
    report: super::PagingReport,
}

impl<F: Field> Hosted<F> {
    fn page<R: Rank, S: Pageable<F, R>, L: Stage<F, R>>(
        &self,
        index: usize,
    ) -> MultiStage<F, R, PagedCircuit<F, R, S, L>> {
        MultiStage::new(PagedCircuit {
            plan: self.physical.clone(),
            index,
            _marker: PhantomData,
        })
    }
    fn last<R: Rank, S: Pageable<F, R>>(
        &self,
        pages: &Pages<F, R, S>,
    ) -> MultiStage<F, R, LastPagedCircuit<F, R, S, S::Last>> {
        MultiStage::new(LastPagedCircuit {
            plan: self.physical.clone(),
            circuit: pages.circuit.clone(),
            _last: PhantomData,
        })
    }
    /// Gate range reserved for the host polynomial.
    pub fn carry_gates(&self) -> core::ops::Range<usize> {
        self.first..self.first + self.capacity.div_ceil(2)
    }
    /// The late stage polynomial for the captured carry values.
    pub fn carry_rx<R: Rank>(
        &self,
        blind: Blind<F>,
        values: &[F],
    ) -> Result<sparse::Polynomial<F, R>> {
        stage_rx(blind, self.first, self.capacity, values)
    }
    /// Trace a registry page using its corresponding captured source gates.
    pub fn trace_page<R: Rank, S: Pageable<F, R>, Prefix: Stage<F, R>>(
        &self,
        index: usize,
        values: &[Vec<[F; 4]>],
    ) -> Result<Trace<F>> {
        let at = self.source_pages[index];
        let values = &values[at][..];
        if index < self.prefix_pages {
            Ok(self.page::<R, S, Prefix>(at).trace(values)?.into_output())
        } else {
            Ok(self.page::<R, S, S::Last>(at).trace(values)?.into_output())
        }
    }

    /// Measured pages in physical registry order.
    pub fn report(&self) -> &super::PagingReport {
        &self.report
    }
    /// Trace the final page, including the source's public encoding.
    pub fn trace_last<'s, R: Rank, S: Pageable<F, R>>(
        &self,
        pages: &Pages<F, R, S>,
        witness: S::Witness<'s>,
    ) -> Result<WithAux<Trace<F>, S::Aux<'s>>> {
        self.last(pages).trace(witness)
    }
}

impl<F: Field, R: Rank, S: Pageable<F, R>> Pages<F, R, S> {
    /// Cut a source and put the generated carries in a nominated protocol
    /// stage. The caller must commit this stage after all carried values are
    /// available. All other messages retain their original addresses.
    ///
    /// # Errors
    /// Rejects a host read by a source equation, output or deadline, a host
    /// without enough room, or a physical page that fails re-recording.
    pub fn register_with_host<'p, H: Stage<F, R>>(
        source: MultiStage<F, R, S>,
        count: usize,
        host: Ancestor<F, R, S::Last, H>,
        registry: RegistryBuilder<'p, F, R>,
    ) -> Result<(RegistryBuilder<'p, F, R>, Planned<F>, Hosted<F>)>
    where
        S: 'p,
        S::Last: 'p,
    {
        Self::register_with_prefix::<H, S::Last>(source, count, 0, Ancestor::here(), host, registry)
    }

    /// Choose intermediate pages which can end at an ancestor of the full
    /// source. The first `prefix_pages` registry slots carry these pages,
    /// in original order within each terminal group. Verify every physical
    /// program against its corresponding logical page before registration.
    pub fn register_with_prefix<'p, H: Stage<F, R>, Prefix: Stage<F, R> + 'p>(
        source: MultiStage<F, R, S>,
        count: usize,
        prefix_pages: usize,
        _prefix: Ancestor<F, R, S::Last, Prefix>,
        _host: Ancestor<F, R, Prefix, H>,
        mut registry: RegistryBuilder<'p, F, R>,
    ) -> Result<(RegistryBuilder<'p, F, R>, Planned<F>, Hosted<F>)>
    where
        S: 'p,
        S::Last: 'p,
    {
        use crate::staging::StageExt;
        let source = Arc::new(source);
        let stages = Stages::of::<F, R, S>();
        let first = H::skip_gates();
        let capacity = H::values();
        let range = first..first + H::num_gates();
        if !stages
            .spans
            .iter()
            .zip(S::Last::value_counts())
            .any(|(span, n)| *span == range && n == capacity)
        {
            return refuse("carry host does not match a source reservation".into());
        }
        if !stages.spans.starts_with(&Prefix::gate_ranges())
            || !S::Last::value_counts().starts_with(&Prefix::value_counts())
        {
            return refuse("page terminal is not a prefix of the source reservations".into());
        }
        let prefix_end = Prefix::skip_gates() + Prefix::num_gates();
        if prefix_pages > 0 && range.end > prefix_end {
            return refuse("the shorter page cannot load its carry host".into());
        }
        let checked = Self::free_at(
            source,
            count,
            R::blind_gate() + stages.carry_gates().len(),
            Some((prefix_end, prefix_pages)),
        )?
        .check()?;
        let pages = checked.pages();
        if pages.report().slots > capacity {
            return refuse(alloc::format!(
                "late stage holds {capacity} of {} required carry values",
                pages.report().slots
            ));
        }
        let record = Recording::raw_of(&*pages.circuit)?;
        for wires in record.deadlines.values() {
            for &wire in wires {
                if record
                    .expand(alloc::vec![(wire, F::ONE)])
                    .iter()
                    .any(|&(w, _)| range.contains(&((w / 4) as usize)))
                {
                    return refuse("a transcript deadline reads the proposed carry host".into());
                }
            }
        }
        let logical = pages.layout().carry.clone();
        // The checker below replays the entire program, including routine
        // arguments. The report only proposes which pages might fit.
        let short: BTreeSet<_> = super::pager::prefix_candidates(pages.report(), prefix_end)
            .into_iter()
            .take(prefix_pages)
            .collect();
        if short.len() != prefix_pages {
            return refuse(alloc::format!(
                "only {} of {prefix_pages} requested pages can end at the earlier stage",
                short.len()
            ));
        }
        let source_pages: Vec<_> = short
            .iter()
            .copied()
            .chain((0..count - 1).filter(|i| !short.contains(i)))
            .collect();
        let mut physical = (*pages.plan).clone();
        let mut origins = BTreeMap::new();
        for (i, program) in physical.programs.iter_mut().enumerate() {
            let physical_first = if short.contains(&i) {
                prefix_end
            } else {
                logical.start
            };
            program.map_wires(|wire| {
                if wire == ONE || wire & VIRTUAL != 0 {
                    return Ok(wire);
                }
                let gate = (wire / 4) as usize;
                if range.contains(&gate) {
                    return refuse(
                        "a source input or public output reads the proposed carry host".into(),
                    );
                }
                if gate >= logical.end {
                    return Ok(wire - 4 * (logical.end - physical_first) as u32);
                }
                if gate >= physical_first && gate < logical.start {
                    return refuse("an earlier terminal omits a source input".into());
                }
                let to = if logical.contains(&gate) {
                    wire - 4 * (logical.start - first) as u32
                } else {
                    wire
                };
                if origins.insert(to, wire).is_some_and(|prior| prior != wire) {
                    return refuse("carry placement aliases a protocol input".into());
                }
                Ok(to)
            })?;
        }
        let mut report = pages.report().clone();
        report.pages = source_pages
            .iter()
            .chain(core::iter::once(&(count - 1)))
            .map(|&i| {
                let mut page = pages.report().pages[i].clone();
                page.reserved_gates = if short.contains(&i) {
                    prefix_end
                } else {
                    logical.start
                };
                page
            })
            .collect();
        let hosted = Hosted {
            report,
            physical: Arc::new(physical),
            first,
            capacity,
            source_pages,
            prefix_pages,
        };
        for (index, &at) in hosted.source_pages.iter().enumerate() {
            if index < prefix_pages {
                let circuit = hosted.page::<R, S, Prefix>(at);
                check::relocated::<F, R, _, _>(
                    &checked.page(at),
                    &circuit,
                    logical.end,
                    prefix_end,
                    &origins,
                )?;
                registry = registry.register_internal_circuit(circuit)?;
            } else {
                let circuit = hosted.page::<R, S, S::Last>(at);
                check::relocated::<F, R, _, _>(
                    &checked.page(at),
                    &circuit,
                    logical.end,
                    logical.start,
                    &origins,
                )?;
                registry = registry.register_internal_circuit(circuit)?;
            }
        }
        let last = hosted.last(pages);
        check::relocated::<F, R, _, _>(
            &checked.last(),
            &last,
            logical.end,
            logical.start,
            &origins,
        )?;
        registry = registry.register_internal_circuit(last)?;
        Ok((registry, pages.plan(), hosted))
    }
}
