//! Prefix bindings for native commitments carried in the nested fold.
//!
//! Registration checks the exported point's two public coordinates against
//! the actual fields of the nested stage. The prover and both verifiers
//! select the native commitment through the ordered export schema.

use alloc::{format, vec::Vec};
use core::{any::TypeId, marker::PhantomData};

use ragu_circuits::{
    paging::check_stage_bindings,
    polynomials::Rank,
    staging::{MultiStage, stage_wire_indices, wires_of},
};
use ragu_core::{Error, Result};
use udon::curve::EndomorphismAffine as Affine;

use super::{PointsStage, RxIndex, circuits::collapse, stages, unified::Export};
use crate::{
    internal::transcript::{Alpha, Marker, Mu, MuPrime, PreBeta, Round, U, W, X, Y},
    profile::Profile,
};

/// Field locations identified by traversing the actual typed stage gadgets.
/// The walk's final interstitial is an export without an absorbed bridge.
fn field<C: Affine, R: Rank, P: Profile>(role: Export) -> Result<(TypeId, Vec<usize>)> {
    macro_rules! point {
        ($stage:ident, $field:ident $([$index:expr])?) => {{
            (TypeId::of::<stages::$stage::Stage<C,R,P>>(), stage_wire_indices::<_, R, stages::$stage::Stage<C, R, P>>(
                |s| wires_of(&s.$field $([$index])?),
            )?)
        }};
    }
    Ok(match role {
        Export::Preamble => point!(s_prime, native_preamble),
        Export::InnerError => point!(inner_error, native_inner_error),
        Export::OuterError => point!(outer_error, native_outer_error),
        Export::Query => point!(query, native_query),
        Export::Eval => point!(eval, native_eval),
        Export::A => point!(ab, a),
        Export::B => point!(ab, b),
        Export::RegistryXY => point!(query, registry_xy),
        Export::P => (
            TypeId::of::<PointsStage<C, P>>(),
            stage_wire_indices::<_, R, PointsStage<C, P>>(|s| {
                wires_of(
                    s.interstitials
                        .last()
                        .expect("walk has a final interstitial"),
                )
            })?,
        ),
        Export::PointsBinding => point!(preamble, native_points_binding),
        Export::PointsPreamble => point!(preamble, native_points_preamble),
        Export::PointsRegistryWx => point!(s_prime, native_points_registry_wx),
        Export::PointsAb => point!(ab, native_points_ab),
        Export::PointsF => point!(f, native_points_f),
        Export::Online0 => point!(preamble, online_commitments[0]),
        Export::Online1 => point!(preamble, online_commitments[1]),
    })
}

struct Bindings(Vec<(Export, RxIndex)>);

impl Bindings {
    fn before<C: Marker>(&self) -> Before<'_, C> {
        Before(self, PhantomData)
    }
}

struct Before<'a, C>(&'a Bindings, PhantomData<C>);

impl<C: Marker> Before<'_, C> {
    fn bind(&self, declarations: impl FnOnce(&Self) -> Result<()>) -> Result<()> {
        declarations(self)
    }

    fn value(&self, role: Export) -> Result<()> {
        let bridge = self
            .0
            .0
            .iter()
            .find(|(export, _)| *export == role)
            .map(|entry| entry.1);
        // Each round completes the bridge write before its squeeze. A
        // public receive, such as BridgeHash, has no entry in this schedule.
        if !Round::ALL
            .into_iter()
            .take_while(|&round| round <= C::ROUND)
            .filter_map(Round::bridge)
            .any(|id| Some(id) == bridge)
        {
            return Err(Error::Initialization(
                format!(
                    "{role:?} through {bridge:?} misses the {:?} squeeze",
                    C::ROUND
                )
                .into(),
            ));
        }
        Ok(())
    }

    fn each<const N: usize>(&self, roles: [Export; N]) -> Result<()> {
        roles.into_iter().try_for_each(|role| self.value(role))
    }
}

/// Inputs to the opaque polynomial providers in the fuse rounds. Challenge
/// dependencies are independent of the stage whose bridge carries the result.
/// P is produced by the walk after the accepted PreBeta and is never absorbed.
fn check_availability(links: &[(Export, RxIndex)]) -> Result<()> {
    use ragu_circuits::paging::availability::{Availability, Need};
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    enum Object {
        Native(Export),
        Bridge(Round),
    }
    use Object::{Bridge, Native};
    let mut graph = Availability::default();
    for role in Export::ALL {
        let challenge = match role {
            Export::PointsBinding | Export::PointsPreamble | Export::Online0 | Export::Online1 => {
                None
            }
            Export::Preamble | Export::PointsRegistryWx => Some(Round::W),
            Export::InnerError => Some(Round::Z),
            Export::OuterError => Some(Round::Mu),
            Export::A | Export::B | Export::PointsAb => Some(Round::MuPrime),
            Export::Query | Export::RegistryXY => Some(Round::X),
            Export::PointsF => Some(Round::Alpha),
            Export::Eval => Some(Round::U),
            Export::P => Some(Round::PreBeta),
        };
        graph.provide(Native(role), challenge.map(|r| Need::Squeeze(r as usize)))?;
    }
    for round in Round::ALL {
        let Some(id) = round.bridge() else { continue };
        // The nested payload is produced by the corresponding round's scalar
        // and polynomial providers, in addition to its native point fields.
        let last_coin = match round {
            Round::W => None,
            Round::Y => Some(Round::W),
            Round::Mu => Some(Round::Z),
            Round::MuPrime => Some(Round::Mu),
            Round::X => Some(Round::MuPrime),
            Round::Alpha => Some(Round::X),
            Round::U => Some(Round::Alpha),
            Round::PreBeta => Some(Round::U),
            Round::Z => unreachable!("no message between Y and Z"),
        };
        graph.provide(
            Bridge(round),
            links
                .iter()
                .filter(|(_, bridge)| *bridge == id)
                .map(|&(role, _)| Need::Value(Native(role)))
                .chain(last_coin.map(|r| Need::Squeeze(r as usize))),
        )?;
        graph.before(&Bridge(round), round as usize)?;
    }
    Ok(())
}

/// Check the emitted relation first. Only successful coordinate links can
/// supply evidence for a prefix obligation.
pub(super) fn check<C: Affine, R: Rank, P: Profile>(
    circuit: &MultiStage<C::Base, R, collapse::Circuit<C, R, P>>,
    roles: &[(TypeId, RxIndex)],
) -> Result<()> {
    check_relation::<C, R, P, _>(circuit, roles, 5 + 2 * Export::ALL.len(), true)
}

/// A monolithic walk computes its final export directly on the source wire.
/// All absorbed bridge coordinates still need an on-time committed home.
pub(super) fn check_relation<
    C: Affine,
    R: Rank,
    P: Profile,
    S: ragu_circuits::staging::MultiStageCircuit<C::Base, R>,
>(
    circuit: &MultiStage<C::Base, R, S>,
    roles: &[(TypeId, RxIndex)],
    width: usize,
    staged_walk: bool,
) -> Result<()> {
    ragu_circuits::paging::check_guarded_claim(circuit, "c")?;
    let mut pairs = Vec::new();
    let mut links = Vec::new();
    for (index, role) in Export::ALL.into_iter().enumerate() {
        if !staged_walk && role == Export::P {
            continue;
        }
        let (stage, coords) = field::<C, R, P>(role)?;
        let (_, bridge) = roles.iter().find(|(ty, _)| *ty == stage).ok_or_else(|| {
            Error::Initialization("bridge field has no registered commitment identity".into())
        })?;
        let [x, y] = coords.as_slice() else {
            return Err(Error::Initialization(
                "expected both bridge point coordinates".into(),
            ));
        };
        let start = 5 + 2 * index;
        pairs.extend([(start, *x), (start + 1, *y)]);
        links.push((role, *bridge));
    }
    use crate::internal::deadlines::stage;
    ragu_circuits::paging::check_deadlines(
        circuit,
        &[
            stage::<_, R, stages::preamble::Stage<C, R, P>, W>("nested.preamble")?,
            stage::<_, R, stages::s_prime::Stage<C, R, P>, Y>("nested.s_prime")?,
            stage::<_, R, stages::inner_error::Stage<C, R, P>, Mu>("nested.inner_error")?,
            stage::<_, R, stages::outer_error::Stage<C, R, P>, MuPrime>("nested.outer_error")?,
            stage::<_, R, stages::ab::Stage<C, R, P>, X>("nested.ab")?,
            stage::<_, R, stages::query::Stage<C, R, P>, Alpha>("nested.query")?,
            stage::<_, R, stages::f::Stage<C, R, P>, U>("nested.f")?,
            stage::<_, R, stages::eval::Stage<C, R, P>, PreBeta>("nested.eval")?,
        ],
    )?;
    check_stage_bindings(circuit, width, &pairs)?;
    check_availability(&links)?;
    let fold = Bindings(links);
    use Export::{
        A, B, Eval, InnerError, Online0, Online1, OuterError, PointsAb, PointsBinding, PointsF,
        PointsPreamble, PointsRegistryWx, Preamble, Query, RegistryXY,
    };
    fold.before::<W>()
        .bind(|b| b.each([PointsBinding, PointsPreamble, Online0, Online1]))?;
    fold.before::<Y>()
        .bind(|b| b.each([Preamble, PointsRegistryWx]))?;
    fold.before::<Mu>().bind(|b| b.value(InnerError))?;
    fold.before::<MuPrime>().bind(|b| b.value(OuterError))?;
    fold.before::<X>().bind(|b| b.each([A, B, PointsAb]))?;
    fold.before::<Alpha>()
        .bind(|b| b.each([Query, RegistryXY]))?;
    fold.before::<U>().bind(|b| b.value(PointsF))?;
    fold.before::<PreBeta>().bind(|b| b.value(Eval))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_inner_error_message_cannot_contain_the_outer_witness() {
        assert!(check_availability(&[(Export::OuterError, RxIndex::BridgeInnerError)]).is_err());
        assert!(
            check_availability(&[
                (Export::InnerError, RxIndex::BridgeInnerError),
                (Export::OuterError, RxIndex::BridgeOuterError)
            ])
            .is_ok()
        );
    }

    #[test]
    fn preambles_have_different_deadlines() {
        let links = Bindings(alloc::vec![
            (Export::PointsPreamble, RxIndex::BridgePreamble),
            (Export::Preamble, RxIndex::BridgeSPrime),
            (Export::InnerError, RxIndex::BridgeOuterError),
            (Export::Eval, RxIndex::BridgeHash),
        ]);
        assert!(links.before::<W>().value(Export::PointsPreamble).is_ok());
        assert!(links.before::<W>().value(Export::Preamble).is_err());
        assert!(links.before::<Y>().value(Export::Preamble).is_ok());
        assert!(links.before::<Mu>().value(Export::InnerError).is_err());
        assert!(links.before::<PreBeta>().value(Export::Eval).is_err());
        assert!(links.before::<PreBeta>().value(Export::PointsF).is_err());
    }
}
