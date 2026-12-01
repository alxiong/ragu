//! Trace the internal circuits.
//!
//! This traces the native and nested internal circuits over the stage
//! witnesses the earlier phases saved, assembles their rx polynomials, and
//! sets them on the [`ProofBuilder`] together with the profile's extension.

use ragu_circuits::{polynomials::Rank, staging::MultiStage};
use ragu_core::{Error, Result};
use ragu_primitives::Uendo;
use rand::CryptoRng;

use super::_10_p::{NativeInputs, NativeWalk};
use crate::{
    Application,
    header::NUM_ONLINE_FP_POLYS,
    internal::{native, native::total_circuit_counts, nested},
    profile::{Profile, ProfiledCycle, Source, online::circuit::Challenges},
    proof::ProofBuilder,
};

impl<'params, C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize, B: crate::SelectableBackend>
    Application<'params, C, R, HEADER_SIZE, B>
{
    /// Traces this step's native internal circuits, assembles their Rx
    /// polynomials, and stores them in the proof builder.
    ///
    /// Builds the shared native instance from the accumulated proof data and
    /// supplies the saved stage witnesses to the circuits for the transcript,
    /// folding, batch evaluation, and nested challenge and commitment binding.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn compute_native_internal_circuits<RNG: CryptoRng>(
        &self,
        rng: &mut RNG,
        preamble_witness: &native::stages::preamble::Witness<'_, C, R, HEADER_SIZE>,
        native_outer_error_witness: &native::stages::outer_error::Witness<
            C,
            native::RevdotParameters<C::Profile>,
        >,
        native_inner_error_witness: &native::stages::inner_error::Witness<
            C,
            native::RevdotParameters<C::Profile>,
        >,
        query_witness: &native::stages::query::Witness<C>,
        eval_witness: &native::stages::eval::Witness<C>,
        native_points: &NativeInputs<C>,
        native_walk: Option<&NativeWalk<C>>,
        source: Option<&Source<'params, C, R, B>>,
        builder: &mut ProofBuilder<'_, C, R, B>,
    ) -> Result<()> {
        let unified = native::unified::Instance {
            bridge_preamble_commitment: builder.bridge_preamble_commitment(),
            bridge_hash_commitment: builder.bridge_hash_commitment(),
            w: builder.w(),
            bridge_s_prime_commitment: builder.bridge_s_prime_commitment(),
            y: builder.y(),
            z: builder.z(),
            bridge_inner_error_commitment: builder.bridge_inner_error_commitment(),
            mu: builder.mu(),
            bridge_outer_error_commitment: builder.bridge_outer_error_commitment(),
            mu_prime: builder.mu_prime(),
            c: builder.native_c(),
            bridge_ab_commitment: builder.bridge_ab_commitment()?,
            x: builder.x(),
            bridge_query_commitment: builder.bridge_query_commitment(),
            alpha: builder.alpha(),
            bridge_f_commitment: builder.bridge_f_commitment(),
            u: builder.u(),
            bridge_eval_commitment: builder.bridge_eval_commitment(),
            pre_beta: builder.pre_beta(),
            v: builder.v(),
            nested_challenges_commitment: builder.nested_challenges_commitment(),
            nested_p_commitment: builder.nested_p_commitment(),
            nested_a_commitment: builder.nested_a_commitment(),
            nested_b_commitment: builder.nested_b_commitment(),
            nested_registry_xy_commitment: builder.nested_registry_xy_commitment(),
            coverage: Default::default(),
        };

        // Every circuit is traced through the pager, which traces it whole
        // or, for a profile that pages it, once for each of its pages.
        let mut pages = builder.take_native_pages(&self.native_plans);
        // The online batch's helper, traced first: compute-v takes its fold.
        let challenges = Challenges {
            w: builder.w(),
            y: builder.y(),
            x: builder.x(),
            alpha: builder.alpha(),
            u: builder.u(),
            beta: builder.pre_beta(),
        };
        let online_fold = builder.native_online_mut().trace(
            challenges.clone(),
            &self.native_registry,
            |circuit| {
                native::InternalCircuitIndex::ExtensionCircuit(circuit)
                    .circuit_index::<C::Profile>()
            },
            rng,
        )?;

        if C::Profile::FOLD_PAGES.is_some() {
            let relation = MultiStage::new(native::fold::Relation::<
                C,
                R,
                HEADER_SIZE,
                crate::profile::paging::CarrySlots<C::Profile, 0>,
            >::new(
                self.params,
                total_circuit_counts::<C::Profile>(self.num_application_steps).1,
            ));
            let (mut rxs, carry, public) = self.native_plans.prove_monolith::<_, _, ()>(
                relation,
                &self.native_registry,
                || native::fold::Witness {
                    unified: unified.duplicate(),
                    online_fold: online_fold.clone(),
                    inputs: native::fold::inputs::Inputs {
                        preamble: preamble_witness,
                        outer: native_outer_error_witness,
                        inner: native_inner_error_witness,
                        query: query_witness,
                        eval: eval_witness,
                        points: native_points,
                    },
                },
                &mut *rng,
            )?;
            public.assert_complete();
            let tail = rxs.split_off(C::Profile::NATIVE_FOLD_ENDS.len());
            builder.set_native_fold_rxs(rxs);
            builder.set_native_endoscaling_step_rxs(tail);
            builder.set_native_points_walk_rx(carry);
        } else {
            let unified = pages.scalar(
                native::circuits::hashes_1::Circuit::<
                    C,
                    R,
                    HEADER_SIZE,
                    native::RevdotParameters<C::Profile>,
                >::new(
                    self.params,
                    total_circuit_counts::<C::Profile>(self.num_application_steps).1,
                ),
                &self.native_registry,
                || native::circuits::hashes_1::Witness {
                    unified: unified.duplicate(),
                    preamble_witness,
                    outer_error_witness: native_outer_error_witness,
                },
                &mut *rng,
            )?;

            let unified = pages.scalar(
                native::circuits::hashes_2::Circuit::<
                    C,
                    R,
                    HEADER_SIZE,
                    native::RevdotParameters<C::Profile>,
                >::new(self.params),
                &self.native_registry,
                || native::circuits::hashes_2::Witness {
                    unified: unified.duplicate(),
                    outer_error_witness: native_outer_error_witness,
                },
                &mut *rng,
            )?;

            let unified = pages.scalar(
                native::circuits::collapse::Circuit::<
                    C,
                    R,
                    HEADER_SIZE,
                    native::RevdotParameters<C::Profile>,
                >::new(),
                &self.native_registry,
                || native::circuits::collapse::Witness {
                    binding: &native_points.binding,
                    preamble_witness,
                    unified: unified.duplicate(),
                    outer_error_witness: native_outer_error_witness,
                    inner_error_witness: native_inner_error_witness,
                },
                &mut *rng,
            )?;

            let unified = pages.scalar(
                native::circuits::compute_v::Circuit::<C, R, HEADER_SIZE>::new(),
                &self.native_registry,
                || native::circuits::compute_v::Witness {
                    online_fold: online_fold.clone(),
                    binding: &native_points.binding,
                    unified: unified.duplicate(),
                    preamble_witness,
                    query_witness,
                    eval_witness,
                },
                &mut *rng,
            )?;

            // Native circuits binding the nested challenge stage's claimed commitment.
            let mut unified = unified;
            for k in 0..native::NUM_BINDERS {
                let updated = crate::with_binder!(k, C, R, HEADER_SIZE, self.params, |circuit| {
                    pages.scalar(
                        circuit,
                        &self.native_registry,
                        || native::circuits::bind_challenges::Witness {
                            unified: unified.duplicate(),
                            preamble_witness,
                            query_witness,
                            eval_witness,
                        },
                        &mut *rng,
                    )?
                });
                unified = updated;
            }

            // Native circuit binding the children's nested beta commitments.
            let unified = pages.scalar(
                native::circuits::bind_beta::Circuit::<C, R, HEADER_SIZE>::new(self.params),
                &self.native_registry,
                || native::circuits::bind_beta::Witness {
                    unified: unified.duplicate(),
                    binding: &native_points.binding,
                    preamble_witness,
                },
                &mut *rng,
            )?;

            // The native walk's inputs: the bits the endoscaling steps walked
            // with are pre_beta's, and the points lie on the curve.
            let unified = pages.scalar(
                native::circuits::bind_endoscalar::Circuit::<C, R>::new(),
                &self.native_registry,
                || native::circuits::bind_endoscalar::Witness {
                    unified: unified.duplicate(),
                    inputs: native_points,
                    walk: native_walk.expect("constituent walk witness"),
                },
                &mut *rng,
            )?;

            // Cross-circuit coverage validation (prover-time development assertion,
            // not a verifier check): all internal recursion circuits together must
            // cover every slot exactly once. Overlap is caught eagerly by finish();
            // missing slots are caught here.
            unified.assert_complete();
            builder.set_native_fold_rxs(pages.take_scalars());
        }

        // The profile's extension: its prover fills every circuit's and
        // stage's polynomial over the context the application holds, and the
        // online batch completes them with its helper's and stages'.
        let extension = crate::profile::native_extension::<C::Profile>();
        let openings = builder.online_openings();
        let online_openings: [[C::CircuitField; 2]; 3 * NUM_ONLINE_FP_POLYS] =
            core::array::from_fn(|slot| [openings[slot].x, openings[slot].y]);
        let online = builder.native_online().witness(challenges);
        let rxs = C::Profile::native_extension_rxs_with_online::<C::Base, R, HEADER_SIZE, B, RNG>(
            &self.context,
            source,
            &online_openings,
            &self.native_registry,
            online.as_ref(),
            self.native_plans.extension(),
            rng,
        )?;
        let mut rxs = builder.native_online_mut().extension_rxs(rxs)?;
        pages.finish(&mut rxs)?;
        if rxs.circuits.len() != extension.circuits.len() || rxs.stages.len() != extension.stages {
            return Err(Error::Initialization(
                "the profile's prover did not fill its native extension".into(),
            ));
        }
        builder.set_native_extension_circuit_rxs(rxs.circuits);
        builder.set_native_extension_stage_rxs(rxs.stages);

        Ok(())
    }

    /// Traces this step's nested internal instance circuits, assembles their
    /// Rx polynomials, and stores them in the proof builder.
    ///
    /// Traces the collapse and compute-v circuits with the saved nested
    /// stage witnesses. Their shared instance accumulates coverage, which
    /// must be complete after both circuits. The endoscaling traces
    /// are produced earlier by [`Self::compute_p`].
    pub(super) fn compute_nested_internal_circuits<RNG: CryptoRng>(
        &self,
        rng: &mut RNG,
        nested_endoscalar: Uendo,
        nested_points: Option<&nested::PointsWitness<C::HostCurve, C::Profile>>,
        nested_preamble_witness: &nested::stages::preamble::Witness<C::HostCurve, C::Profile>,
        nested_s_prime_witness: &nested::stages::s_prime::Witness<C::HostCurve, C::Profile>,
        nested_inner_error_witness: &nested::stages::inner_error::Witness<C::HostCurve, C::Profile>,
        nested_outer_error_witness: &nested::stages::outer_error::Witness<C::HostCurve, C::Profile>,
        nested_ab_witness: &nested::stages::ab::Witness<C::HostCurve, C::Profile>,
        nested_query_witness: &nested::stages::query::Witness<C::HostCurve, C::Profile>,
        nested_f_witness: &nested::stages::f::Witness<C::HostCurve>,
        nested_eval_witness: &nested::stages::eval::Witness<C::HostCurve, C::Profile>,
        nested_challenges_witness: &nested::stages::challenges::Witness<C::ScalarField>,
        source: Option<&Source<'params, C, R, B>>,
        builder: &mut ProofBuilder<'_, C, R, B>,
    ) -> Result<()> {
        let instance = nested::unified::Instance {
            c: builder.nested_c(),
            v: builder.nested_v()?,
            x: nested::challenge::<C>(builder.x())?,
            y: nested::challenge::<C>(builder.y())?,
            u: nested::challenge::<C>(builder.u())?,
            exported: nested::unified::Export::ALL.map(|role| {
                use nested::unified::Export::*;
                match role {
                    Preamble => builder.native_preamble_commitment(),
                    InnerError => builder.native_inner_error_commitment(),
                    OuterError => builder.native_outer_error_commitment(),
                    Query => builder.native_query_commitment(),
                    Eval => builder.native_eval_commitment(),
                    A => builder.native_a_commitment(),
                    B => builder.native_b_commitment(),
                    RegistryXY => builder.native_registry_xy_commitment(),
                    P => builder.native_p_commitment(),
                    PointsBinding => builder.native_points_binding_commitment(),
                    PointsPreamble => builder.native_points_preamble_commitment(),
                    PointsRegistryWx => builder.native_points_registry_wx_commitment(),
                    PointsAb => builder.native_points_ab_commitment(),
                    PointsF => builder.native_points_f_commitment(),
                    Online0 => builder.online_commitments()[0],
                    Online1 => builder.online_commitments()[1],
                }
            }),
            coverage: Default::default(),
        };
        // The online batch's helper, traced first: compute-v takes its fold.
        let challenges = Challenges {
            w: nested::challenge::<C>(builder.w())?,
            y: nested::challenge::<C>(builder.y())?,
            x: nested::challenge::<C>(builder.x())?,
            alpha: nested::challenge::<C>(builder.alpha())?,
            u: nested::challenge::<C>(builder.u())?,
            beta: nested::challenge::<C>(builder.pre_beta())?,
        };
        let online_fold = builder.nested_online_mut().trace(
            challenges.clone(),
            &self.nested_registry,
            |circuit| {
                nested::InternalCircuitIndex::ExtensionCircuit(circuit)
                    .circuit_index::<C::Profile>()
            },
            rng,
        )?;
        // As on the native side: each circuit whole, or once for each of
        // its pages.
        let mut pages = builder.take_nested_pages(&self.nested_plans);
        let witness = |instance| nested::circuits::common::Witness {
            instance,
            online_fold: online_fold.clone(),
            endoscalar: nested_endoscalar,
            bridge_hash: builder.online_commitments()[NUM_ONLINE_FP_POLYS - 1],
            points: nested_points,
            preamble: nested_preamble_witness,
            s_prime: nested_s_prime_witness,
            inner_error: nested_inner_error_witness,
            outer_error: nested_outer_error_witness,
            ab: nested_ab_witness,
            query: nested_query_witness,
            f: nested_f_witness,
            eval: nested_eval_witness,
            challenges: nested_challenges_witness,
        };

        if C::Profile::FOLD_PAGES.is_some() {
            let relation = MultiStage::new(nested::fold::Relation::<
                C::HostCurve,
                R,
                C::Profile,
                crate::profile::paging::CarrySlots<C::Profile, 1>,
            >::new());
            let (mut rxs, carry, public) = self.nested_plans.prove_monolith::<_,_,nested::stages::preamble::Stage<C::HostCurve,R,C::Profile>>(
                relation,
                &self.nested_registry,
                || witness(instance.clone()),
                &mut *rng,
            )?;
            public.assert_complete();
            let exports = rxs.split_off(crate::profile::Shape::of::<C::Profile>().nested_steps);
            builder.set_nested_fold_rxs(exports);
            builder.set_nested_endoscaling_step_rxs(rxs);
            builder.set_nested_points_rx(carry);
        } else {
            let instance = pages.scalar(
                MultiStage::new(nested::circuits::collapse::Circuit::<
                    C::HostCurve,
                    R,
                    C::Profile,
                >::new()),
                &self.nested_registry,
                || witness(instance.clone()),
                &mut *rng,
            )?;

            let instance = pages.scalar(
                MultiStage::new(nested::circuits::compute_v::Circuit::<
                    C::HostCurve,
                    R,
                    C::Profile,
                >::new()),
                &self.nested_registry,
                || witness(instance.clone()),
                &mut *rng,
            )?;

            // As for the native instance: every slot covered exactly once.
            instance.assert_complete();
            builder.set_nested_fold_rxs(pages.take_scalars());
        }

        // The profile's extension, as on the native side.
        let extension = crate::profile::nested_extension::<C::Profile>();
        let online = builder.nested_online().witness(challenges);
        let rxs = C::Profile::nested_extension_rxs_with_online::<C::Base, R, HEADER_SIZE, B, RNG>(
            &self.context,
            source,
            &builder.online_commitments(),
            &self.nested_registry,
            online.as_ref(),
            builder.native_online().commitments(),
            self.nested_plans.extension(),
            rng,
        )?;
        let mut rxs = builder.nested_online_mut().extension_rxs(rxs)?;
        pages.finish(&mut rxs)?;
        if rxs.circuits.len() != extension.circuits.len() || rxs.stages.len() != extension.stages {
            return Err(Error::Initialization(
                "the profile's prover did not fill its nested extension".into(),
            ));
        }
        builder.set_nested_extension_circuit_rxs(rxs.circuits);
        builder.set_nested_extension_stage_rxs(rxs.stages);

        Ok(())
    }
}
