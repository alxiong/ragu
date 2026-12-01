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
