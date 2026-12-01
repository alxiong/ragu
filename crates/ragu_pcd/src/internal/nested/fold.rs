//! Nested fold relation over the scalar field. The walk, quotient fold
//! and evaluation use the same committed stage cells throughout.

use super::{EndoscalingStep, NumSteps, RxIndex, binding, circuits};
use crate::profile::{ProfiledCycle, paging::Fold};
use core::any::TypeId;
use ragu_circuits::{polynomials::Rank, staging::MultiStage};
use ragu_core::Result;
use ragu_primitives::vec::Len;

use super::{PointsStage, stages};
use crate::profile::paging;
pub(crate) fn record<'a, 'params, C: ProfiledCycle, R: Rank>(
    pages: &'a mut paging::Registrar<'params, C::ScalarField, R>,
    selection: paging::Selection,
) -> Result<Fold<'a, 'params, C::ScalarField, R>> {
    macro_rules! input {
        ($stage:ty, $role:ident) => {
            (
                (core::any::TypeId::of::<$stage>(), RxIndex::$role),
                ragu_circuits::paging::regular::Declaration::of::<C::ScalarField, R, $stage>(
                    paging::stage_id(RxIndex::$role.position::<C::Profile>())?,
                ),
            )
        };
    }
    let (roles, stages): (alloc::vec::Vec<_>, alloc::vec::Vec<_>) = [
        input!(
            crate::internal::endoscalar::EndoscalarStage,
            EndoscalarStage
        ),
        input!(stages::bridge_hash::Stage<C::HostCurve>, BridgeHash),
        input!(PointsStage<C::HostCurve,C::Profile>, PointsStage),
        input!(stages::preamble::Stage<C::HostCurve,R,C::Profile>, BridgePreamble),
        input!(stages::s_prime::Stage<C::HostCurve,R,C::Profile>, BridgeSPrime),
        input!(stages::inner_error::Stage<C::HostCurve,R,C::Profile>, BridgeInnerError),
        input!(stages::outer_error::Stage<C::HostCurve,R,C::Profile>, BridgeOuterError),
        input!(stages::ab::Stage<C::HostCurve,R,C::Profile>, BridgeAB),
        input!(stages::query::Stage<C::HostCurve,R,C::Profile>, BridgeQuery),
        input!(stages::f::Stage<C::HostCurve,R,C::Profile>, BridgeF),
        input!(stages::eval::Stage<C::HostCurve,R,C::Profile>, BridgeEval),
        input!(stages::challenges::Stage<C::HostCurve,R,C::Profile>, ChallengeStage),
    ]
    .into_iter()
    .unzip();
    pages.source::<C>(&stages, None, selection)?;
    let mut fold = Fold::new(pages);
    synthesize::<C, R>(&mut fold, &roles)?;
    Ok(fold)
}

fn synthesize<C: ProfiledCycle, R: Rank>(
    fold: &mut Fold<'_, '_, C::ScalarField, R>,
    roles: &[(TypeId, RxIndex)],
) -> Result<()> {
    for step in 0..NumSteps::<C::Profile>::len() {
        fold.append(MultiStage::new(EndoscalingStep::<
            C::HostCurve,
            R,
            C::Profile,
        >::new(step)))?;
    }
    let collapse =
        MultiStage::new(circuits::collapse::Circuit::<C::HostCurve, R, C::Profile>::new());
    binding::check(&collapse, roles)?;
    fold.append(collapse)?;
    fold.append(MultiStage::new(circuits::compute_v::Circuit::<
        C::HostCurve,
        R,
        C::Profile,
    >::new()))
}
