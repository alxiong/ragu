//! Declarations on the actual source gadget. Traversal observes the wires
//! without allocating gates or evaluating the gadget's witness.

use core::marker::PhantomData;

use ragu_core::{
    Result,
    convert::WireMap,
    drivers::{
        Driver,
        emulator::{Emulator, Wireless},
    },
    gadgets::Gadget,
};

use super::transcript::Marker;

pub(super) struct Before<C>(PhantomData<C>);

pub(super) fn before<C: Marker>() -> Before<C> {
    Before(PhantomData)
}

pub(super) struct Sink<'a, 'dr, C, D> {
    dr: &'a mut D,
    marker: PhantomData<(&'dr (), C)>,
}

impl<C: Marker> Before<C> {
    pub(super) fn bind<'dr, D: Driver<'dr>>(
        &self,
        dr: &mut D,
        declaration: impl FnOnce(&mut Sink<'_, 'dr, C, D>) -> Result<()>,
    ) -> Result<()> {
        if D::RECORD_PUBLIC_FIELDS {
            declaration(&mut Sink {
                dr,
                marker: PhantomData,
            })?;
        }
        Ok(())
    }
}

struct Components<'a, 'dr, C, D> {
    sink: Sink<'a, 'dr, C, D>,
    name: &'static str,
}

impl<'dr, C: Marker, D: Driver<'dr>> WireMap<D::F> for Components<'_, 'dr, C, D> {
    type Src = D;
    type Dst = Emulator<Wireless<D::MaybeKind, D::F>>;
    fn convert_wire(&mut self, wire: &D::Wire) -> Result<()> {
        self.sink.dr.bind_before(self.name, C::ROUND as usize, wire);
        Ok(())
    }
}

impl<'dr, C: Marker, D: Driver<'dr>> Sink<'_, 'dr, C, D> {
    pub(super) fn each<'a, G: Gadget<'dr, D> + 'a>(
        &mut self,
        name: &'static str,
        values: impl IntoIterator<Item = &'a G>,
    ) -> Result<()> {
        values
            .into_iter()
            .try_for_each(|value| self.value(name, value))
    }

    pub(super) fn value<G: Gadget<'dr, D>>(&mut self, name: &'static str, value: &G) -> Result<()> {
        value.map(&mut Components {
            name,
            sink: Sink::<C, D> {
                dr: self.dr,
                marker: PhantomData,
            },
        })?;
        Ok(())
    }
}

/// The canonical home is determined from the stage that produces the
/// polynomial and the complete wire traversal used to populate it.
pub(super) fn stage<F, R, S, C>(name: &'static str) -> Result<ragu_circuits::paging::Deadline>
where
    F: udon::field::Field,
    R: ragu_circuits::polynomials::Rank,
    S: ragu_circuits::staging::Stage<F, R> + Default,
    C: Marker,
{
    Ok(ragu_circuits::paging::Deadline {
        name,
        round: C::ROUND as usize,
        slots: ragu_circuits::staging::stage_wire_indices::<F, R, S>(|stage| {
            ragu_circuits::staging::wires_of(&stage)
        })?,
    })
}

/// The two child traces determine their ordered instances before W. The
/// parent's preamble commits its encoding before Y and both child claims use
/// that encoding at Y. This rule applies only outside bootstrap. Check the
/// emitted final claim guard before granting the two child input facts.
pub(super) fn child_exports<
    C: crate::profile::ProfiledCycle,
    R: ragu_circuits::polynomials::Rank,
    const H: usize,
    S,
>(
    circuit: &ragu_circuits::staging::MultiStage<C::CircuitField, R, S>,
) -> Result<[ragu_circuits::paging::Deadline; 2]>
where
    S: ragu_circuits::staging::MultiStageCircuit<C::CircuitField, R>,
{
    use ragu_circuits::{
        paging::{Deadline, check_guarded_claim},
        staging::{stage_wire_indices, wires_of},
    };

    use super::{native::stages::preamble::Stage, transcript::W};
    check_guarded_claim(circuit, "c")?;
    Ok([
        Deadline {
            name: "child.left",
            round: W::ROUND as usize,
            slots: stage_wire_indices::<_, R, Stage<C, R, H>>(|p| wires_of(&p.left))?,
        },
        Deadline {
            name: "child.right",
            round: W::ROUND as usize,
            slots: stage_wire_indices::<_, R, Stage<C, R, H>>(|p| wires_of(&p.right))?,
        },
    ])
}

/// Outside the header-derived bootstrap case, the public c is the final
/// reduction of the child claims. Recording observes all three operands so
/// setup can find this multiplication and all three binding rows.
pub(super) fn enforce_fold_claim<'dr, D: Driver<'dr>>(
    dr: &mut D,
    allocator: &mut impl ragu_primitives::allocator::Allocator<'dr, D>,
    bootstrap: &ragu_primitives::Boolean<'dr, D>,
    claim: &ragu_primitives::Element<'dr, D>,
    computed: &ragu_primitives::Element<'dr, D>,
) -> Result<()> {
    dr.guarded_equality(bootstrap.wire(), claim.wire(), computed.wire());
    bootstrap
        .not(dr)
        .conditional_enforce_equal(dr, allocator, claim, computed)
}
