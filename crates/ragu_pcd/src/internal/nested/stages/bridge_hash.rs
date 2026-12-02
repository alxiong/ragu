//! Bridge-hash stage for nested fuse operations: the step's own second
//! online commitment, `O1`, alone in a stage whose commitment is its digest.
//!
//! The stage sits between the endoscalar stage, whose size the endoscalar
//! encoding fixes, and the points stage, so its gates do not move when the
//! walk or the preamble grows. Its witness emits one gate,
//! $(x, 0, 0, y)$ ([`Stage::gates`]). The honest prover constructs the stage
//! polynomial with a zero alpha, so the point's two coordinates are its only
//! nonzero coefficients, giving the commitment
//! $H^{bridge}(O_1) = x \cdot G_i + y \cdot G_j$ for two fixed generators.
//! The stage uses the ordinary mask, which does not by itself require
//! this zero-alpha encoding.
//! The nested collapse circuit holds the point to the step's own `O1` in
//! the preamble, which $w$ absorbs. The unified instance carries the
//! bridge-hash commitment without absorbing it into the transcript, the
//! parent binds it to the stage it folds, and the step's application
//! instance carries it too (see [`digest`]). The native preamble holds a
//! copy of the point; `BridgeSPrime` fixes that copy before the step's $y$,
//! and the native collapse circuit equates it to the unified point.
//!
//! Binding to `O1` does not make the digest unique or fixed before $w$.
//! Only the honest prover's encoding is recomputed by [`digest`]; anchor
//! applications must recompute advancement natively and accept only
//! canonical-chain anchors.
//!
//! [`Stage::gates`]: ragu_circuits::staging::Stage::gates

use core::marker::PhantomData;

use ragu_circuits::{
    polynomials::Rank,
    staging::{StageExt, count_gates},
};
use ragu_core::{
    Result,
    drivers::{Driver, DriverValue},
    gadgets::{Bound, Gadget, Kind},
};
use ragu_primitives::{Point, allocator::Standard, io::Write};
use udon::{curve::EndomorphismAffine as Affine, field::Field};

use crate::internal::endoscalar::EndoscalarStage;

/// Prover-internal output gadget for this bridge stage.
#[derive(Gadget, Write)]
pub struct Output<'dr, D: Driver<'dr>, C: Affine<Base = D::F>> {
    /// The step's own second online commitment.
    #[ragu(gadget)]
    pub o1: Point<'dr, D, C>,
}

#[derive(Default)]
pub struct Stage<C: Affine> {
    _marker: PhantomData<C>,
}

impl<C: Affine, R: Rank> ragu_circuits::staging::Stage<C::Base, R> for Stage<C> {
    type Parent = EndoscalarStage;
    type Witness<'source> = C;
    type OutputKind = Kind![C::Base; Output<'_, _, C>];

    fn values() -> usize {
        2
    }

    fn gates() -> Option<usize> {
        Some(count_gates::<C::Base, R, Self>())
    }

    fn witness<'dr, 'source: 'dr, D: Driver<'dr, F = C::Base>>(
        &self,
        dr: &mut D,
        witness: DriverValue<D, Self::Witness<'source>>,
    ) -> Result<Bound<'dr, D, Self::OutputKind>>
    where
        Self: 'dr,
    {
        // The coordinates, paired into one gate: (x, 0, 0, y). The nested
        // collapse circuit holds the point to the preamble's `O1`.
        Ok(Output {
            o1: Point::alloc_unchecked(dr, &mut Standard::new(), witness)?,
        })
    }
}

/// The stage polynomial of `o1` with a zero alpha, whose commitment is
/// [`digest`].
///
/// # Errors
///
/// Fails only if the stage does not fit the rank.
pub fn rx<C: Affine, R: Rank>(
    o1: C,
) -> Result<ragu_circuits::polynomials::sparse::Polynomial<C::Base, R>> {
    <Stage<C> as StageExt<C::Base, R>>::rx(C::Base::ZERO, o1)
}

/// $H^{bridge}(o_1)$, the commitment of the stage holding `o1`, under the
/// nested generators: what a step's application instance carries as
/// `h_O1`, and what an application computes outside the circuit, for
/// instance to recompute an anchor that hashes a polynomial commitment.
///
/// It depends on the rank, which fixes where the stage's wires sit, and
/// on the nested generators; backend `B` computes the commitment.
///
/// # Errors
///
/// Fails only if the stage does not fit the rank.
pub fn digest<B, C, N, R, G>(o1: C, generators: &G) -> Result<N>
where
    B: ragu_backend::Backend,
    C: Affine,
    N: udon::curve::Affine<Scalar = C::Base>,
    R: Rank,
    G: ragu_core::FixedGenerators<N>,
{
    Ok(B::sparse_commit_to_affine(&rx::<C, R>(o1)?, generators))
}

#[cfg(test)]
mod tests {
    use alloc::{vec, vec::Vec};

    use ragu_backend::ReferenceBackend;
    use ragu_circuits::polynomials::WalletRank;
    use ragu_core::{
        Cycle, FixedGenerators,
        pasta::{EpAffine, EqAffine, Fp, Fq, Pasta},
    };
    use udon::curve::{Affine, Projective};

    use super::*;

    /// The stage holds the point in one gate, $x$ at its $a$ wire and $y$
    /// at its $d$ wire, and nothing else, so its digest is
    /// $x \cdot G_i + y \cdot G_j$ at the degrees of those two wires.
    #[test]
    fn stage_polynomial_and_digest_are_pinned() -> Result<()> {
        type R = WalletRank;
        let n = R::n();
        let skip = <Stage<EqAffine> as ragu_circuits::staging::Stage<Fq, R>>::skip_gates();
        let (x_degree, y_degree) = (2 * n - 1 - skip, 4 * n - 1 - skip);

        let o1 = (EqAffine::generator() * Fp::from(5)).to_affine();
        let (x, y) = o1.coordinates().expect("not the identity");
        let mut expected = vec![Fq::ZERO; 4 * n];
        expected[x_degree] = x;
        expected[y_degree] = y;
        assert_eq!(
            rx::<EqAffine, R>(o1)?.iter_coeffs().collect::<Vec<_>>(),
            expected
        );

        let generators = Pasta::nested_generators(crate::pasta::baked());
        let g = generators.g();
        let manual: EpAffine = (g[x_degree] * x + g[y_degree] * y).to_affine();
        assert_eq!(
            digest::<ReferenceBackend, EqAffine, EpAffine, R, _>(o1, generators)?,
            manual
        );
        Ok(())
    }
}
