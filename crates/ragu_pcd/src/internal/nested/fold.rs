//! Nested fold relation over the scalar field. The walk, quotient fold
//! and evaluation use the same committed stage cells throughout.

use super::{EndoscalingStep, NumSteps, RxIndex, binding, circuits};
use crate::profile::{ProfiledCycle, paging::Fold};
use core::any::TypeId;
use ragu_circuits::{polynomials::Rank, staging::MultiStage};
use ragu_core::Result;
use ragu_primitives::vec::Len;

pub(super) fn synthesize<C: ProfiledCycle, R: Rank>(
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
