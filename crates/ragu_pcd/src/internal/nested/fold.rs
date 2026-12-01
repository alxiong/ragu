//! Nested fold relation over the scalar field. The walk, quotient fold
//! and evaluation use the same committed stage cells throughout.

use alloc::vec::Vec;
use core::{any::TypeId, marker::PhantomData};

use ragu_circuits::{
    WithAux,
    paging::Pageable,
    polynomials::Rank,
    staging::{MultiStage, MultiStageCircuit, StageBuilder},
};
use ragu_core::{
    Result,
    drivers::{Driver, DriverValue},
    gadgets::{Bound, Kind},
    maybe::Maybe,
};
use ragu_primitives::{NonzeroBank, Point, allocator::Standard, consistent::Consistent, vec::Len};
use udon::curve::EndomorphismAffine as Affine;

use super::{
    EndoscalingStep, NumSteps, PointsStage, RxIndex, binding, circuits, circuits::common, stages,
    unified,
};
use crate::profile::{Profile, ProfiledCycle, paging, paging::Fold};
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

/// The ordered commitment sequence of the native batch, following its initial
/// F commitment. Each point belongs to the protocol message that supplies it.
pub(super) fn batch_points<'a, 'dr, D, C, P>(
    stages: &'a common::Loaded<'dr, D, C, P>,
) -> Vec<&'a Point<'dr, D, C>>
where
    D: Driver<'dr, F = C::Base>,
    C: Affine,
    P: Profile,
{
    use crate::internal::native::RxIndex;
    let common::Loaded {
        preamble,
        s_prime,
        inner_error,
        ab,
        query,
        f,
        ..
    } = stages;
    // The held copies, in the order `compute_p` accumulates the points.
    let mut held: Vec<&Point<'dr, D, C>> =
        Vec::with_capacity(super::NumPoints::<P>::len().saturating_sub(1));
    for child in [&preamble.left, &preamble.right] {
        held.extend(RxIndex::all::<P>().into_iter().map(|id| &child[id]));
        held.extend([
            &child.stashed_ab_a,
            &child.stashed_ab_b,
            &child.stashed_registry_xy,
            &child.stashed_p,
        ]);
    }
    held.extend([
        &s_prime.registry_wx0,
        &s_prime.registry_wx1,
        &s_prime.native_application,
        &preamble.application_stage,
        &inner_error.registry_wy,
        &ab.a,
        &ab.b,
        &query.registry_xy,
        &s_prime.randomizer_a,
        &s_prime.randomizer_b,
        &f.native_mask,
    ]);
    // The online slots, in slot order: the children's exported polynomials
    // as the left and right slots, then the step's own.
    for child in [&preamble.left, &preamble.right] {
        held.extend(child.stashed_online_commitments.iter());
    }
    held.extend(preamble.online_commitments.iter());
    held.extend(
        preamble
            .online_points
            .iter()
            .chain(s_prime.online_points.iter())
            .chain(ab.online_points.iter())
            .chain(query.online_points.iter()),
    );

    held
}

pub(super) fn bind_inputs<'dr, D, C, P>(
    dr: &mut D,
    stages: &common::Loaded<'dr, D, C, P>,
) -> Result<()>
where
    D: Driver<'dr, F = C::Base>,
    C: Affine,
    P: Profile,
{
    use crate::internal::{deadlines::before, transcript};
    before::<transcript::W>().bind(dr, |b| b.value("nested.preamble", &stages.preamble))?;
    before::<transcript::Y>().bind(dr, |b| b.value("nested.s_prime", &stages.s_prime))?;
    before::<transcript::Mu>().bind(dr, |b| b.value("nested.inner_error", &stages.inner_error))?;
    before::<transcript::MuPrime>()
        .bind(dr, |b| b.value("nested.outer_error", &stages.outer_error))?;
    before::<transcript::X>().bind(dr, |b| b.value("nested.ab", &stages.ab))?;
    before::<transcript::Alpha>().bind(dr, |b| b.value("nested.query", &stages.query))?;
    before::<transcript::U>().bind(dr, |b| b.value("nested.f", &stages.f))?;
    before::<transcript::PreBeta>().bind(dr, |b| b.value("nested.eval", &stages.eval))?;

    Ok(())
}

/// The full nested fold, over one set of protocol inputs and one public
/// instance. Only the recorded arithmetic and its data dependencies determine
/// where a physical page can end.
pub(crate) struct Relation<C, R, P, Carry>(PhantomData<(C, R, P, Carry)>);

impl<C, R, P, Carry> Relation<C, R, P, Carry> {
    pub(crate) fn new() -> Self {
        Self(PhantomData)
    }
}

pub(crate) fn check<C: Affine, R: Rank, P: Profile, Carry: Len>(
    source: &MultiStage<C::Base, R, Relation<C, R, P, Carry>>,
) -> Result<()> {
    let roles = [
        (
            TypeId::of::<stages::preamble::Stage<C, R, P>>(),
            RxIndex::BridgePreamble,
        ),
        (
            TypeId::of::<stages::s_prime::Stage<C, R, P>>(),
            RxIndex::BridgeSPrime,
        ),
        (
            TypeId::of::<stages::inner_error::Stage<C, R, P>>(),
            RxIndex::BridgeInnerError,
        ),
        (
            TypeId::of::<stages::outer_error::Stage<C, R, P>>(),
            RxIndex::BridgeOuterError,
        ),
        (
            TypeId::of::<stages::ab::Stage<C, R, P>>(),
            RxIndex::BridgeAB,
        ),
        (
            TypeId::of::<stages::query::Stage<C, R, P>>(),
            RxIndex::BridgeQuery,
        ),
        (TypeId::of::<stages::f::Stage<C, R, P>>(), RxIndex::BridgeF),
        (
            TypeId::of::<stages::eval::Stage<C, R, P>>(),
            RxIndex::BridgeEval,
        ),
    ];
    let extra = paging::Target::NestedEvaluations.extra::<P>(0);
    binding::check_relation::<C, R, P, _>(
        source,
        &roles,
        5 + 2 * unified::Export::ALL.len() + extra,
        false,
    )?;
    paging::check_source_public(source, true, extra)
}

impl<C: Affine, R: Rank, P: Profile, Carry: Len> Pageable<C::Base, R> for Relation<C, R, P, Carry> {
    type Carry = Carry;
}

impl<C: Affine, R: Rank, P: Profile, Carry: Len> MultiStageCircuit<C::Base, R>
    for Relation<C, R, P, Carry>
{
    type Last = stages::challenges::Stage<C, R, P>;
    type Witness<'s> = common::Witness<'s, C, P>;
    type Instance<'s> = &'s unified::Instance<C>;
    type Output = Kind![C::Base; circuits::compute_v::Output<'_, _, C, P>];
    type Aux<'s> = unified::Instance<C>;

    fn instance<'dr, 's: 'dr, D: Driver<'dr, F = C::Base>>(
        &self,
        _: &mut D,
        _: DriverValue<D, Self::Instance<'s>>,
    ) -> Result<Bound<'dr, D, Self::Output>>
    where
        Self: 'dr,
    {
        unreachable!("internal fold targets are assembled by the recursive verifier")
    }

    fn witness<'a, 'dr, 's: 'dr, D: Driver<'dr, F = C::Base>>(
        &self,
        builder: StageBuilder<'a, 'dr, D, R, (), Self::Last>,
        witness: DriverValue<D, Self::Witness<'s>>,
    ) -> Result<WithAux<Bound<'dr, D, Self::Output>, DriverValue<D, Self::Aux<'s>>>> {
        let (dr, inputs) = common::load_all(builder, &witness)?;
        bind_inputs(dr, &inputs)?;
        inputs.endoscalar.enforce_consistent(dr)?;

        let initial = &inputs.f.native_f;
        initial.enforce_consistent(dr)?;
        let walked = NonzeroBank::scope(dr, |dr, bank| {
            let mut acc = initial.clone();
            for point in batch_points(&inputs) {
                point.enforce_consistent(dr)?;
                let scaled = inputs.endoscalar.group_scale(dr, &acc)?;
                acc = scaled.add_incomplete(dr, point, bank)?;
            }
            Ok(acc)
        })?;

        let mut allocator = Standard::new();
        let online = witness.as_ref().map(|w| w.online_fold.clone());
        let mut public = unified::OutputBuilder::new(witness.map(|w| w.instance));
        circuits::collapse::enforce_claims(dr, &inputs, &walked, &mut allocator, &mut public)?;
        circuits::compute_v::evaluate::<_, C, R, P>(dr, &inputs, &mut allocator, public, online)
    }
}
