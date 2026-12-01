//! Native circuit binding each child's exported points to its walked commitments.
//!
//! The child's binders compute its full challenge-stage commitment, including
//! the sign and accepted beta lift. The parent loads the point from that
//! child's unified instance and compares it with the same child's walked slot.
//!
//! The endoscaling steps fold the same stage point into $P_n$, and the
//! nested batch opens the child's challenge stage polynomial against it, so
//! the polynomial the child's nested claims consume is the one this circuit
//! checked (see [`challenges`]).
//!
//! The same stage holds each child's $P_n$ as walked. The child's own
//! `bind_endoscalar` pinned its walk's last interstitial to the
//! [`nested_p_commitment`] slot of its unified instance, and this circuit
//! enforces the walked copy equal to that slot, read from the [`preamble`]:
//! the parent opens the child's $p_n$ against the very point the child's
//! steps computed, which is what makes the child's nested batch binding.
//!
//! The bridge points must equal the slots that the child's hash circuits
//! absorbed before squeezing its challenges. Likewise, the walked $A_n$,
//! $B_n$ and `registry_xy` must equal the commitments its own
//! `bind_endoscalar` exported, so the parent folds and opens the same
//! polynomials the child's walk certified.
//!
//! ## Staging
//!
//! Ends at the [`preamble`], under its own final mask; the binding stage is
//! loaded unenforced, its curve membership being `bind_endoscalar`'s, and
//! the preamble's contracts `compute_v`'s.
//!
//! ## Instance
//!
//! Uses [`unified::Output`] via [`unified::InternalOutputKind`]; reads no
//! slot and covers none.
//!
//! [`challenges`]: crate::internal::nested::stages::challenges
//! [`nested_p_commitment`]: unified::Output::nested_p_commitment
//! [`points::BindingStage`]: super::super::stages::points::BindingStage
//! [`preamble`]: super::super::stages::preamble

use core::marker::PhantomData;

use ragu_circuits::{
    WithAux,
    polynomials::Rank,
    staging::{MultiStage, MultiStageCircuit, StageBuilder},
};
use ragu_core::{
    Cycle, Result,
    drivers::{Driver, DriverValue},
    gadgets::Bound,
    maybe::Maybe,
};
use ragu_primitives::{GadgetExt, allocator::Standard};

use super::super::{
    stages::{points::BindingStage, preamble as native_preamble},
    unified::{self, OutputBuilder},
};
use crate::{internal::nested, profile::ProfiledCycle};

/// Native circuit binding both children's transcript and persistent commitments.
///
/// See the [module-level documentation] for details.
///
/// [module-level documentation]: self
pub struct Circuit<'params, C: Cycle, R, const HEADER_SIZE: usize> {
    _marker: PhantomData<(&'params C::Params, R)>,
}

impl<'params, C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize>
    Circuit<'params, C, R, HEADER_SIZE>
{
    /// Creates a new multi-stage circuit.
    pub fn new(_: &'params C::Params) -> MultiStage<C::CircuitField, R, Self> {
        MultiStage::new(Circuit {
            _marker: PhantomData,
        })
    }
}

/// Check both child instances against the point at the corresponding
/// polynomial position in the nested batch. The left and right stage
/// reservations are distinct even when both proofs carry identical values.
pub(crate) fn check<C: ProfiledCycle, R: Rank, const H: usize>(
    circuit: &MultiStage<C::CircuitField, R, Circuit<'_, C, R, H>>,
) -> Result<()> {
    check_layout::<C, R, H, _, native_preamble::Stage<C, R, H>>(circuit)
}

pub(in crate::internal::native) fn check_layout<C: ProfiledCycle, R: Rank, const H: usize, S, Pre>(
    circuit: &MultiStage<C::CircuitField, R, S>,
) -> Result<()>
where
    S: MultiStageCircuit<C::CircuitField, R>,
    Pre: ragu_circuits::staging::Stage<
            C::CircuitField,
            R,
            OutputKind = <native_preamble::Stage<C, R, H> as ragu_circuits::staging::Stage<
                C::CircuitField,
                R,
            >>::OutputKind,
        > + Default,
{
    use alloc::vec::Vec;

    use nested::RxIndex;
    use ragu_circuits::staging::{stage_wire_indices, wires_of};

    use super::super::stages::points::{self, input_source};
    use crate::internal::Side;

    let exports = stage_wire_indices::<_, R, Pre>(|pre| {
        let mut wires = Vec::new();
        for child in [pre.left, pre.right] {
            let u = child.unified;
            for point in [
                &u.bridge_preamble_commitment,
                &u.bridge_hash_commitment,
                &u.bridge_s_prime_commitment,
                &u.bridge_inner_error_commitment,
                &u.bridge_outer_error_commitment,
                &u.bridge_ab_commitment,
                &u.bridge_query_commitment,
                &u.bridge_f_commitment,
                &u.bridge_eval_commitment,
                &u.nested_challenges_commitment,
                &u.nested_a_commitment,
                &u.nested_b_commitment,
                &u.nested_registry_xy_commitment,
                &u.nested_p_commitment,
            ] {
                wires.extend(wires_of(point)?);
            }
        }
        Ok(wires)
    })?;
    let walked = stage_wire_indices::<_, R, BindingStage<C::NestedCurve, C::Profile>>(|bank| {
        let mut wires = Vec::new();
        let rxs = RxIndex::num::<C::Profile>();
        for side in [Side::Left, Side::Right] {
            let offset = match side {
                Side::Left => 0,
                Side::Right => points::num_child_points::<C::Profile>(),
            };
            for pos in RxIndex::BRIDGES
                .into_iter()
                .chain([RxIndex::ChallengeStage])
                .map(|id| id.position::<C::Profile>())
                .chain(rxs..rxs + 4)
            {
                let point = bank
                    .input(input_source::<C::Profile>(offset + pos))
                    .ok_or_else(|| {
                        ragu_core::Error::Initialization("child export absent from the walk".into())
                    })?;
                wires.extend(wires_of(point)?);
            }
        }
        Ok(wires)
    })?;
    if exports.len() != walked.len() {
        return Err(ragu_core::Error::Initialization(
            "child export representation differs from the walk".into(),
        ));
    }
    ragu_circuits::paging::check_stage_copies(
        circuit,
        &exports.into_iter().zip(walked).collect::<Vec<_>>(),
    )
}

/// Witness for the beta binding circuit.
pub struct Witness<'a, C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize> {
    /// The unified instance, for the instance and accumulated coverage.
    pub unified: unified::Instance<C>,
    /// The binding stage: the children's walked commitments that must
    /// match their unified instances.
    pub binding: &'a super::super::stages::points::BindingWitness<C::NestedCurve, C::Profile>,
    /// Witness for the preamble stage containing both children's exported bindings.
    pub preamble_witness: &'a native_preamble::Witness<'a, C, R, HEADER_SIZE>,
}

impl<C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize> MultiStageCircuit<C::CircuitField, R>
    for Circuit<'_, C, R, HEADER_SIZE>
{
    type Last = native_preamble::Stage<C, R, HEADER_SIZE>;

    type Instance<'source> = &'source unified::Instance<C>;
    type Witness<'source> = Witness<'source, C, R, HEADER_SIZE>;
    type Output = unified::InternalOutputKind<C>;
    type Aux<'source> = unified::Instance<C>;

    fn instance<'dr, 'source: 'dr, D: Driver<'dr, F = C::CircuitField>>(
        &self,
        _: &mut D,
        _: DriverValue<D, Self::Instance<'source>>,
    ) -> Result<Bound<'dr, D, Self::Output>>
    where
        Self: 'dr,
    {
        unreachable!("instance for internal circuits is not invoked")
    }

    fn witness<'a, 'dr, 'source: 'dr, D: Driver<'dr, F = C::CircuitField>>(
        &self,
        builder: StageBuilder<'a, 'dr, D, R, (), Self::Last>,
        witness: DriverValue<D, Self::Witness<'source>>,
    ) -> Result<WithAux<Bound<'dr, D, Self::Output>, DriverValue<D, Self::Aux<'source>>>>
    where
        Self: 'dr,
    {
        let (binding, builder) = builder.add_stage::<BindingStage<C::NestedCurve, C::Profile>>()?;
        let (preamble, builder) =
            builder.add_stage::<native_preamble::Stage<C, R, HEADER_SIZE>>()?;
        let dr = builder.finish();

        let binding = binding.unenforced(dr, witness.as_ref().map(|w| w.binding))?;
        let preamble = preamble.unenforced(dr, witness.as_ref().map(|w| w.preamble_witness))?;

        let allocator = &mut Standard::new();
        let unified_output = OutputBuilder::new(witness.map(|w| w.unified));

        bind_children(dr, &preamble, &binding)?;
        let (output, aux) = unified_output.finish(dr, allocator)?;
        Ok(WithAux::new(output, aux))
    }
}

/// Match the commitments seen by the parent walk to each child's public fields.
pub(in crate::internal::native) fn bind_children<'dr, D, C, const H: usize>(
    dr: &mut D,
    preamble: &super::super::stages::preamble::Output<'dr, D, C, H>,
    binding: &super::super::stages::points::Binding<'dr, D, C::NestedCurve, C::Profile>,
) -> Result<()>
where
    C: ProfiledCycle,
    D: Driver<'dr, F = C::CircuitField>,
{
    for (child, bound) in [
        (&preamble.left, &binding.left),
        (&preamble.right, &binding.right),
    ] {
        // Same order as nested::RxIndex::BRIDGES. These are the points
        // the child's hash circuits absorbed, before its challenges, and
        // its bridge hash, which they expose.
        let absorbed: [_; nested::RxIndex::BRIDGES.len()] = [
            &child.unified.bridge_preamble_commitment,
            &child.unified.bridge_hash_commitment,
            &child.unified.bridge_s_prime_commitment,
            &child.unified.bridge_inner_error_commitment,
            &child.unified.bridge_outer_error_commitment,
            &child.unified.bridge_ab_commitment,
            &child.unified.bridge_query_commitment,
            &child.unified.bridge_f_commitment,
            &child.unified.bridge_eval_commitment,
        ];
        for (walked, absorbed) in bound.bridges.iter().zip(absorbed) {
            walked.enforce_equal(dr, absorbed)?;
        }

        bound
            .challenges
            .enforce_equal(dr, &child.unified.nested_challenges_commitment)?;

        // The child's P_n as walked is the one its own bind_endoscalar
        // pinned to its instance.
        bound
            .p
            .enforce_equal(dr, &child.unified.nested_p_commitment)?;
        bound
            .a
            .enforce_equal(dr, &child.unified.nested_a_commitment)?;
        bound
            .b
            .enforce_equal(dr, &child.unified.nested_b_commitment)?;
        bound
            .registry_xy
            .enforce_equal(dr, &child.unified.nested_registry_xy_commitment)?;
    }

    Ok(())
}
