//! Native fold relation over the circuit field. The order here defines
//! the source operation stream. The arithmetic gadgets share canonical
//! stage inputs and expose the public fields checked by the fold claims.

use super::{NUM_BINDERS, NumSteps, RevdotParameters, circuits, stages};
use crate::{
    internal::{deadlines::stage, transcript},
    profile::{ProfiledCycle, paging::Fold},
};
use ragu_circuits::polynomials::Rank;
use ragu_core::Result;
use ragu_primitives::vec::Len;

use super::RxIndex;
use crate::profile::paging;
pub(crate) fn record<'a, 'params, C: ProfiledCycle, R: Rank, const H: usize>(
    pages: &'a mut paging::Registrar<'params, C::CircuitField, R>,
    params: &'params C::Params,
    log2_circuits: u32,
    selection: paging::Selection,
) -> Result<Fold<'a, 'params, C::CircuitField, R>> {
    macro_rules! input {
        ($stage:ty, $role:ident) => {
            ragu_circuits::paging::regular::Declaration::of::<_, R, $stage>(paging::stage_id(
                RxIndex::$role.position::<C::Profile>(),
            )?)
        };
    }
    pages.source::<C>(
        &[
            input!(stages::points::BindingStage<C::NestedCurve,C::Profile>, PointsBinding),
            input!(stages::preamble::Stage<C,R,H>, Preamble),
            input!(stages::outer_error::Stage<C,R,H, RevdotParameters<C::Profile>>, OuterError),
            input!(stages::inner_error::Stage<C,R,H, RevdotParameters<C::Profile>>, InnerError),
            input!(stages::query::Stage<C,R,H>, Query),
            input!(stages::eval::Stage<C,R,H>, Eval),
            input!(stages::points::PreambleStage<C::NestedCurve,C::Profile>, PointsPreamble),
            input!(stages::points::RegistryWxStage<C::NestedCurve,C::Profile>, PointsRegistryWx),
            input!(stages::points::AbStage<C::NestedCurve,C::Profile>, PointsAb),
            input!(stages::points::FStage<C::NestedCurve,C::Profile>, PointsF),
            input!(stages::points::WalkStage<C::NestedCurve,C::Profile>, PointsWalk),
        ],
        Some((H, log2_circuits)),
        selection,
    )?;
    let mut fold = Fold::new(pages);
    synthesize::<C, R, H>(&mut fold, params, log2_circuits)?;
    Ok(fold)
}

fn synthesize<'params, C: ProfiledCycle, R: Rank, const H: usize>(
    fold: &mut Fold<'_, 'params, C::CircuitField, R>,
    params: &'params C::Params,
    log2_circuits: u32,
) -> Result<()> {
    fold.append(circuits::hashes_1::Circuit::<
        C,
        R,
        H,
        RevdotParameters<C::Profile>,
    >::new(params, log2_circuits))?;
    fold.append(circuits::hashes_2::Circuit::<
        C,
        R,
        H,
        RevdotParameters<C::Profile>,
    >::new(params))?;

    let circuit = circuits::collapse::Circuit::<C, R, H, RevdotParameters<C::Profile>>::new();
    let [left, right] = crate::internal::deadlines::child_exports::<C, R, H, _>(&circuit)?;
    ragu_circuits::paging::check_deadlines(
        &circuit,
        &[
            left,
            right,
            stage::<_, R, stages::preamble::Stage<C, R, H>, transcript::Y>("native.preamble")?,
            stage::<
                _,
                R,
                stages::inner_error::Stage<C, R, H, RevdotParameters<C::Profile>>,
                transcript::Mu,
            >("native.inner_error")?,
            stage::<
                _,
                R,
                stages::outer_error::Stage<C, R, H, RevdotParameters<C::Profile>>,
                transcript::MuPrime,
            >("native.outer_error")?,
        ],
    )?;
    fold.append(circuit)?;

    let circuit = circuits::compute_v::Circuit::<C, R, H>::new();
    ragu_circuits::paging::check_deadlines(
        &circuit,
        &[
            stage::<_, R, stages::query::Stage<C, R, H>, transcript::Alpha>("native.query")?,
            stage::<_, R, stages::eval::Stage<C, R, H>, transcript::PreBeta>("native.eval")?,
        ],
    )?;
    fold.append(circuit)?;
    for k in 0..NUM_BINDERS {
        crate::with_binder!(k, C, R, H, params, |gadget| fold.append(gadget))?;
    }
    let child_bindings = circuits::bind_beta::Circuit::<C, R, H>::new(params);
    circuits::bind_beta::check(&child_bindings)?;
    fold.append(child_bindings)?;

    let circuit = circuits::bind_endoscalar::Circuit::<C, R>::new();
    ragu_circuits::paging::check_deadlines(
        &circuit,
        &[
            stage::<_, R, stages::points::BindingStage<C::NestedCurve, C::Profile>, transcript::W>(
                "native.points_binding",
            )?,
            stage::<_, R, stages::points::PreambleStage<C::NestedCurve, C::Profile>, transcript::W>(
                "native.points_preamble",
            )?,
            stage::<
                _,
                R,
                stages::points::RegistryWxStage<C::NestedCurve, C::Profile>,
                transcript::Y,
            >("native.points_registry_wx")?,
            stage::<_, R, stages::points::AbStage<C::NestedCurve, C::Profile>, transcript::X>(
                "native.points_ab",
            )?,
            stage::<_, R, stages::points::FStage<C::NestedCurve, C::Profile>, transcript::U>(
                "native.points_f",
            )?,
        ],
    )?;
    fold.append(circuit)?;
    for step in 0..NumSteps::<C::Profile>::len() {
        fold.append(circuits::endoscaling_step::Circuit::<C, R>::new(step))?;
    }
    Ok(())
}
