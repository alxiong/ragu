//! Logical protocol inputs of the native fold. The source has one wire for
//! each coordinate. The placement of a source slot is a separate page-plan
//! decision. Existing round witness encoders define the protocol wire order.

use core::marker::PhantomData;

use ragu_circuits::{
    polynomials::Rank,
    staging::{Stage, StageBuilder},
};
use ragu_core::{
    Result,
    drivers::{Driver, DriverValue},
    gadgets::{Bound, Gadget},
    maybe::Maybe,
};
use udon::field::Field;

use crate::{
    internal::native::{
        RevdotParameters,
        stages::{eval, inner_error, outer_error, points, preamble, query},
    },
    profile::ProfiledCycle,
};

pub(crate) struct Inputs<'a, C: ProfiledCycle, R: Rank, const H: usize> {
    pub preamble: &'a preamble::Witness<'a, C, R, H>,
    pub inner: &'a inner_error::Witness<C, RevdotParameters<C::Profile>>,
    pub outer: &'a outer_error::Witness<C, RevdotParameters<C::Profile>>,
    pub query: &'a query::Witness<C>,
    pub eval: &'a eval::Witness<C>,
    pub points: &'a points::Inputs<C::NestedCurve, C::Profile>,
}

#[derive(Gadget)]
pub(crate) struct Values<'dr, D: Driver<'dr>, C: ProfiledCycle<CircuitField = D::F>, const H: usize>
{
    #[ragu(gadget)]
    pub preamble: preamble::Output<'dr, D, C, H>,
    #[ragu(gadget)]
    pub outer: outer_error::Output<'dr, D, RevdotParameters<C::Profile>, C::CircuitPoseidon>,
    #[ragu(gadget)]
    pub inner: inner_error::Output<'dr, D, RevdotParameters<C::Profile>>,
    #[ragu(gadget)]
    pub query: query::Output<'dr, D, C::Profile>,
    #[ragu(gadget)]
    pub eval: eval::Output<'dr, D, C>,
    #[ragu(gadget)]
    pub binding: points::Binding<'dr, D, C::NestedCurve, C::Profile>,
    #[ragu(gadget)]
    pub children: points::Preamble<'dr, D, C::NestedCurve, C::Profile>,
    #[ragu(gadget)]
    pub registry: points::RegistryWx<'dr, D, C::NestedCurve, C::Profile>,
    #[ragu(gadget)]
    pub ab: points::Ab<'dr, D, C::NestedCurve, C::Profile>,
    #[ragu(gadget)]
    pub f: points::F<'dr, D, C::NestedCurve, C::Profile>,
}

/// Place an existing protocol message after a chosen parent. Its encoding and
/// width are identical for the prover, mask and circuit reservation.
#[derive(Default)]
pub(crate) struct After<Parent, S>(PhantomData<(Parent, S)>);

impl<F: Field, R: Rank, Parent: Stage<F, R>, S: Stage<F, R> + Default> Stage<F, R>
    for After<Parent, S>
{
    type Parent = Parent;
    type Witness<'s> = S::Witness<'s>;
    type OutputKind = S::OutputKind;
    fn values() -> usize {
        S::values()
    }
    fn witness<'dr, 's: 'dr, D: Driver<'dr, F = F>>(
        &self,
        dr: &mut D,
        w: DriverValue<D, Self::Witness<'s>>,
    ) -> Result<Bound<'dr, D, Self::OutputKind>>
    where
        Self: 'dr,
    {
        S::default().witness(dr, w)
    }
}

/// Construct the commitment and open its coordinates at the same physical
/// address selected for this protocol message.
impl<Parent, S> After<Parent, S> {
    pub(crate) fn commit<'a, P: crate::profile::Profile, F: Field, R: Rank>(
        blind: impl Into<ragu_circuits::Blind<F>>,
        witness: S::Witness<'a>,
    ) -> Result<ragu_circuits::polynomials::sparse::Polynomial<F, R>>
    where
        Parent: Stage<F, R> + Default,
        S: Stage<F, R> + Default,
    {
        use ragu_circuits::staging::StageExt;
        if P::FOLD_PAGES.is_some() {
            Self::rx(blind, witness)
        } else {
            S::rx(blind, witness)
        }
    }
    pub(crate) fn indices<P: crate::profile::Profile, F: Field, R: Rank>(
        select: impl for<'a> FnOnce(
            Bound<'a, ragu_circuits::staging::Indexed<F>, S::OutputKind>,
        ) -> Result<alloc::vec::Vec<usize>>,
    ) -> Result<alloc::vec::Vec<usize>>
    where
        Parent: Stage<F, R> + Default,
        S: Stage<F, R> + Default,
    {
        use ragu_circuits::staging::stage_wire_indices;
        if P::FOLD_PAGES.is_some() {
            stage_wire_indices::<F, R, Self>(select)
        } else {
            stage_wire_indices::<F, R, S>(select)
        }
    }
    pub(crate) fn degrees<P: crate::profile::Profile, F: Field, R: Rank>(
        select: impl for<'a> FnOnce(
            Bound<'a, ragu_circuits::staging::Indexed<F>, S::OutputKind>,
        ) -> Result<alloc::vec::Vec<usize>>,
    ) -> Result<alloc::vec::Vec<usize>>
    where
        Parent: Stage<F, R> + Default,
        S: Stage<F, R> + Default,
    {
        Ok(Self::indices::<P, F, R>(select)?
            .into_iter()
            .map(ragu_circuits::staging::wire_degree::<R>)
            .collect())
    }
}
type PointPrefix<C> =
    points::FStage<<C as ragu_core::Cycle>::NestedCurve, <C as ProfiledCycle>::Profile>;
pub(crate) type Preamble<C, R, const H: usize> = After<PointPrefix<C>, preamble::Stage<C, R, H>>;
pub(crate) type Outer<C, R, const H: usize> = After<
    Preamble<C, R, H>,
    outer_error::Stage<C, R, H, RevdotParameters<<C as ProfiledCycle>::Profile>>,
>;
pub(crate) type Inner<C, R, const H: usize> = After<
    Outer<C, R, H>,
    inner_error::Stage<C, R, H, RevdotParameters<<C as ProfiledCycle>::Profile>>,
>;
pub(crate) type Query<C, R, const H: usize> = After<Inner<C, R, H>, query::Stage<C, R, H>>;
pub(crate) type Eval<C, R, const H: usize> = After<Query<C, R, H>, eval::Stage<C, R, H>>;

pub(super) fn load<
    'a,
    'dr,
    's: 'dr,
    D: Driver<'dr, F = C::CircuitField>,
    C: ProfiledCycle,
    R: Rank,
    const H: usize,
>(
    builder: StageBuilder<'a, 'dr, D, R, (), Eval<C, R, H>>,
    witness: DriverValue<D, Inputs<'s, C, R, H>>,
) -> Result<(&'a mut D, Values<'dr, D, C, H>)> {
    let (binding, builder) =
        builder.add_stage::<points::BindingStage<C::NestedCurve, C::Profile>>()?;
    let (children, builder) =
        builder.add_stage::<points::PreambleStage<C::NestedCurve, C::Profile>>()?;
    let (registry, builder) =
        builder.add_stage::<points::RegistryWxStage<C::NestedCurve, C::Profile>>()?;
    let (ab, builder) = builder.add_stage::<points::AbStage<C::NestedCurve, C::Profile>>()?;
    let (f, builder) = builder.add_stage::<PointPrefix<C>>()?;
    let (preamble, builder) = builder.add_stage::<Preamble<C, R, H>>()?;
    let (outer, builder) = builder.add_stage::<Outer<C, R, H>>()?;
    let (inner, builder) = builder.add_stage::<Inner<C, R, H>>()?;
    let (query, builder) = builder.add_stage::<Query<C, R, H>>()?;
    let (eval, builder) = builder.add_stage::<Eval<C, R, H>>()?;
    let dr = builder.finish();
    let values = Values {
        binding: binding.unenforced(dr, witness.as_ref().map(|w| &w.points.binding))?,
        children: children.unenforced(dr, witness.as_ref().map(|w| &w.points.preamble))?,
        registry: registry.unenforced(dr, witness.as_ref().map(|w| &w.points.registry_wx))?,
        ab: ab.unenforced(dr, witness.as_ref().map(|w| &w.points.ab))?,
        f: f.unenforced(dr, witness.as_ref().map(|w| &w.points.f))?,
        preamble: preamble.unenforced(dr, witness.as_ref().map(|w| w.preamble))?,
        outer: outer.unenforced(dr, witness.as_ref().map(|w| w.outer))?,
        inner: inner.unenforced(dr, witness.as_ref().map(|w| w.inner))?,
        query: query.unenforced(dr, witness.as_ref().map(|w| w.query))?,
        eval: eval.unenforced(dr, witness.as_ref().map(|w| w.eval))?,
    };
    Ok((dr, values))
}
