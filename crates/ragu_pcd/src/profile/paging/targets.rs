//! Exercise the recursive claim builder and its target selector at setup with
//! distinguishable child polynomials and instance evaluations. Both sides use
//! these same builders in the recursive and terminal deciders.

use alloc::vec::Vec;
use core::marker::PhantomData;

use ragu_core::{Error, Result, drivers::emulator::Emulator, maybe::Maybe, pasta::Fp};
use ragu_primitives::Element;

use super::{Circuit, Target, native, nested};
use crate::{internal::revdot, profile::Profile};

struct Children<T>(PhantomData<T>);

impl<T: Copy> revdot::Source for Children<T> {
    type RxComponent = T;
    type Rx = (usize, T);
    type AppCircuitId = ();
    fn rx(&self, component: T) -> impl Iterator<Item = Self::Rx> {
        [(0, component), (1, component)].into_iter()
    }
    fn applications(&self) -> impl Iterator<Item = ((), [Self::Rx; 2])> {
        core::iter::empty()
    }
}

struct Claims<I, T>(Vec<(I, Vec<(usize, T)>)>);

macro_rules! processor {
    ($scope:ident $(, $app:ty)?) => {
        impl<P: Profile> $scope::claims::Processor<P, (usize,$scope::RxComponent) $(,$app)?>
            for Claims<ragu_circuits::registry::CircuitIndex, $scope::RxComponent> {
            fn raw_claim(&mut self, _: (usize,$scope::RxComponent), _: (usize,$scope::RxComponent)) {}
            $(fn circuit_claim(&mut self, _: $app, _: impl Iterator<Item=(usize,$scope::RxComponent)>) {})?
            fn internal_circuit_claim(&mut self, id: $scope::InternalCircuitIndex, polys: impl Iterator<Item=(usize,$scope::RxComponent)>) {
                self.0.push((id.circuit_index::<P>(), polys.collect()));
            }
            fn mask_claim(&mut self,_: $scope::InternalCircuitIndex,_: impl Iterator<Item=(usize,$scope::RxComponent)>) -> Result<()> {Ok(())}
        }
    }
}
processor!(native, ());
processor!(nested);

fn label(target: Target, child: usize) -> Fp {
    match target {
        // Unit pages intentionally have the same constant target on both sides.
        Target::Unit => Fp::from(1),
        _ => Fp::from(10 + 2 * target as u64 + child as u64),
    }
}

fn verify<P: Profile, I: PartialEq, T: PartialEq>(
    pages: &[Circuit],
    claims: &Claims<I, T>,
    mut values: impl Iterator<Item = Fp>,
    indices: impl Fn(Circuit) -> (I, Vec<T>),
) -> Result<()> {
    let mut claims = claims.0.iter();
    for &page in pages {
        let (id, expected) = indices(page);
        for proof in 0..2 {
            let valid = claims.next().is_some_and(|(actual, polys)| {
                *actual == id
                    && polys
                        .iter()
                        .map(|(child, rx)| (*child, rx))
                        .eq(expected.iter().map(|rx| (proof, rx)))
            });
            if !valid || values.next() != Some(label(page.page_target::<P>(), proof)) {
                return Err(Error::Initialization(
                    alloc::format!("wrong claim or child instance for {page:?}, child {proof}")
                        .into(),
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn native<P: Profile>(pages: &[Circuit]) -> Result<()> {
    use native::{
        claims::{TwoProofKySource, build, ky_prefix},
        stages::outer_error::ChildKyOutputs,
    };
    let mut claims = Claims(Vec::new());
    build::<P, _, _>(&Children(PhantomData), &mut claims)?;
    let mut dr = Emulator::execute();
    let mut element = |target, child| Element::constant(&mut dr, label(target, child));
    let [left, right] = [0, 1].map(|i| ChildKyOutputs {
        unified: element(Target::Unified, i),
        unified_bridge: element(Target::Header, i),
        compute_v_bridge: element(Target::NativeEvaluations, i),
    });
    let [l, r] = [0, 1].map(|i| element(Target::WalkBinding, i));
    let one = Element::one();
    let extra = Some(one.clone());
    let source = TwoProofKySource::new(
        &mut dr,
        one.clone(),
        one.clone(),
        one,
        &left,
        &right,
        extra.clone(),
        extra.clone(),
        extra.clone(),
        extra.clone(),
        l,
        r,
        extra.clone(),
        extra,
    );
    let values = ky_prefix::<P, _>(&source)
        .skip(3)
        .map(|e| *e.value().take());
    if pages.len() != Circuit::native_targets::<P>().count() {
        return Err(Error::Initialization(
            "incomplete native fold registration".into(),
        ));
    }
    let placements = super::placements::<P>(false);
    verify::<P, _, _>(pages, &claims, values, |page| {
        let carry = placements
            .iter()
            .find(|p| p.circuit == page)
            .map(|p| native::RxIndex::ExtensionStage(p.carry));
        let expected = core::iter::once(native::claims::own(page))
            .chain(native::claims::physical_reads::<P>(page))
            .chain(carry)
            .map(native::RxComponent::Rx)
            .collect();
        (page.own::<P>(), expected)
    })
}

pub(super) fn nested<P: Profile>(pages: &[Circuit]) -> Result<()> {
    use nested::claims::{TwoProofKySource, build, ky_prefix};
    let mut claims = Claims(Vec::new());
    build::<P, _, _>(&Children(PhantomData), &mut claims)?;
    let mut dr = Emulator::execute();
    let [lu, ru, lc, rc] = [
        (Target::Unified, 0),
        (Target::Unified, 1),
        (Target::NestedEvaluations, 0),
        (Target::NestedEvaluations, 1),
    ]
    .map(|(target, child)| Element::constant(&mut dr, label(target, child)));
    let one = Element::one();
    let extra = Some(one.clone());
    let source = TwoProofKySource::new(
        &mut dr,
        one.clone(),
        one,
        lu,
        ru,
        lc,
        rc,
        extra.clone(),
        extra.clone(),
        extra.clone(),
        extra,
    );
    let values = ky_prefix::<P, _>(&source)
        .skip(2)
        .map(|e| *e.value().take());
    if pages.len() != Circuit::nested_targets::<P>().count() {
        return Err(Error::Initialization(
            "incomplete nested fold registration".into(),
        ));
    }
    let placements = super::placements::<P>(true);
    verify::<P, _, _>(pages, &claims, values, |page| {
        let (own, stages) = nested::claims::pageable(page);
        let carry = placements
            .iter()
            .find(|p| p.circuit == page)
            .map(|p| nested::RxIndex::ExtensionStage(p.carry));
        let expected = core::iter::once(own)
            .chain(stages)
            .chain(carry)
            .map(nested::RxComponent::Rx)
            .collect();
        (page.own::<P>(), expected)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn swapping_child_targets_fails_with_unchanged_claims() {
        let claims = Claims(alloc::vec![
            (4, alloc::vec![(0, 3)]),
            (4, alloc::vec![(1, 3)])
        ]);
        let correct = [0, 1].map(|child| label(Target::Header, child));
        assert!(
            verify::<crate::profile::Standard, _, _>(
                &[Circuit::Hashes1],
                &claims,
                correct.into_iter(),
                |_| (4, alloc::vec![3, 7])
            )
            .is_err()
        );
        assert!(
            verify::<crate::profile::Standard, _, _>(
                &[Circuit::Hashes1],
                &claims,
                correct.into_iter(),
                |_| (4, alloc::vec![3])
            )
            .is_ok()
        );
        assert!(
            verify::<crate::profile::Standard, _, _>(
                &[Circuit::Hashes1],
                &claims,
                correct.into_iter().rev(),
                |_| (4, alloc::vec![3])
            )
            .is_err()
        );
    }
}
