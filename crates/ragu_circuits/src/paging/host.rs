//! Use a protocol-approved, late stage to carry values between arbitrary
//! pages. Registration checks every relocated row and public output against
//! the ordinary checked cut, including the definitions of the carry slots.

use alloc::{collections::BTreeMap, sync::Arc};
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

/// Replay data for a cut whose carries live inside an existing stage.
#[derive(Clone, Debug)]
pub struct Hosted<F: Field> {
    physical: Arc<Plan<F>>,
    first: usize,
    capacity: usize,
}

impl<F: Field> Hosted<F> {
    fn page<R: Rank, S: Pageable<F, R>>(
        &self,
        index: usize,
    ) -> MultiStage<F, R, PagedCircuit<F, R, S, S::Last>> {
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
    /// The late stage polynomial for the captured carry values.
    pub fn carry_rx<R: Rank>(
        &self,
        blind: Blind<F>,
        values: &[F],
    ) -> Result<sparse::Polynomial<F, R>> {
        stage_rx(blind, self.first, self.capacity, values)
    }
    /// Trace one intermediate page of the registered projection.
    pub fn trace_page<R: Rank, S: Pageable<F, R>>(
        &self,
        index: usize,
        values: &[[F; 4]],
    ) -> Result<Trace<F>> {
        Ok(self.page::<R, S>(index).trace(values)?.into_output())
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
        let checked =
            Self::free_at(source, count, R::blind_gate() + stages.carry_gates().len())?.check()?;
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
        let physical_first = logical.start;
        let mut physical = (*pages.plan).clone();
        let mut origins = BTreeMap::new();
        for program in &mut physical.programs {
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
                    return Ok(wire - 4 * logical.len() as u32);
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
        let hosted = Hosted {
            physical: Arc::new(physical),
            first,
            capacity,
        };
        for i in 0..count - 1 {
            let circuit = hosted.page::<R, S>(i);
            check::relocated::<F, R, _, _>(
                &checked.page(i),
                &circuit,
                logical.end,
                physical_first,
                &origins,
            )?;
            registry = registry.register_internal_circuit(circuit)?;
        }
        let last = hosted.last(pages);
        check::relocated::<F, R, _, _>(
            &checked.last(),
            &last,
            logical.end,
            physical_first,
            &origins,
        )?;
        registry = registry.register_internal_circuit(last)?;
        Ok((registry, pages.plan(), hosted))
    }
}
