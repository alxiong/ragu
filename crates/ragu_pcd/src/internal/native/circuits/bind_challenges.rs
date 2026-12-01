//! Native circuits recomputing the full commitment to the nested challenge stage.
//!
//! Each page endoscales a consecutive run of generators and checks its
//! running sum. Eval holds the three prefix sums selected by the profile.
//! The last page takes the sign from the child headers and adds the accepted
//! `pre_beta` term. The native unified instance exposes the resulting
//! point. The parent compares it to the stage commitment in its walk.
//!
//! ## Staging
//!
//! Chained through [`eval`] for its partials. The last binding circuit reads
//! [`preamble`] for base-case detection; the binding stage at the root and
//! [`query`] are reserved but unused.
//!
//! ## Instance
//!
//! Uses [`unified::Output`] via [`unified::InternalOutputKind`]. The circuits
//! read challenges; the last covers [`nested_challenges_commitment`].
//!
//! [`nested_challenges_commitment`]: unified::Output::nested_challenges_commitment
//!
//! [`challenges`]: crate::internal::nested::stages::challenges
//! [`eval`]: super::super::stages::eval
//! [`preamble`]: super::super::stages::preamble
//! [`query`]: super::super::stages::query

use core::marker::PhantomData;

use ragu_circuits::{
    WithAux,
    polynomials::Rank,
    staging::{MultiStage, MultiStageCircuit, StageBuilder},
};
use ragu_core::{
    Cycle, FixedGenerators, Result,
    drivers::{Driver, DriverValue},
    gadgets::Bound,
    maybe::Maybe,
};
use ragu_primitives::{
    Element, Endoscalar, EndoscalarChallenge, GadgetExt, NonzeroBank, Point,
    allocator::{Allocator, Standard},
};

use super::super::{
    stages::{
        eval as native_eval, points::BindingStage, preamble as native_preamble,
        query as native_query,
    },
    unified::{self, OutputBuilder},
};
use crate::{
    internal::nested,
    profile::{Profile, ProfiledCycle},
};

/// One page per partial in the Eval stage, followed by the final sum.
pub const NUM_BINDERS: usize = 4;

/// The challenges the binders cover in challenge-stage order.
pub const NUM_BOUND: usize = nested::stages::challenges::NUM;

/// Reads the challenge at challenge-stage position `i` from the unified
/// instance, as the element the binder decomposes.
///
/// The stage's positions name the slots, so each challenge is read from its
/// own slot whatever order the stage holds them in.
///
/// # Panics
///
/// Panics if `i` is not the position of one of the [`NUM_BOUND`] challenges
/// bound here.
pub(in crate::internal::native) fn read_challenge<
    'dr,
    D: Driver<'dr>,
    A: Allocator<'dr, D>,
    C: Cycle<CircuitField = D::F>,
>(
    unified: &mut OutputBuilder<'dr, D, A, C>,
    dr: &mut D,
    allocator: &mut A,
    i: usize,
) -> Result<Element<'dr, D>> {
    use nested::stages::challenges::{ALPHA, MU, MU_PRIME, U, W, X, Y, Z};

    Ok(match i {
        W => unified.w.get_or_read(dr, allocator)?.into_inner(),
        Y => unified.y.get_or_read(dr, allocator)?.into_inner(),
        Z => unified.z.get_or_read(dr, allocator)?.into_inner(),
        MU => unified.mu.get_or_read(dr, allocator)?.into_inner(),
        MU_PRIME => unified.mu_prime.get_or_read(dr, allocator)?.into_inner(),
        X => unified.x.get_or_read(dr, allocator)?.into_inner(),
        ALPHA => unified.alpha.get_or_read(dr, allocator)?.into_inner(),
        U => unified.u.get_or_read(dr, allocator)?.into_inner(),
        _ => panic!("challenge-stage position {i} holds no bound challenge"),
    })
}

/// Circuit `K` of the nested challenge binding.
///
/// See the [module-level documentation] for details.
///
/// [module-level documentation]: self
pub struct Circuit<'params, C: Cycle, R, const HEADER_SIZE: usize, const K: usize> {
    params: &'params C::Params,
    _marker: PhantomData<R>,
}

impl<'params, C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize, const K: usize>
    Circuit<'params, C, R, HEADER_SIZE, K>
{
    /// Creates a new multi-stage circuit.
    ///
    /// `params` provides the nested-curve generators the challenge stage is
    /// committed with.
    pub fn new(params: &'params C::Params) -> MultiStage<C::CircuitField, R, Self> {
        const { assert!(K < NUM_BINDERS) };
        MultiStage::new(Circuit {
            params,
            _marker: PhantomData,
        })
    }
}

/// Witness for a binding circuit.
pub struct Witness<'a, C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize> {
    /// The unified instance containing the challenges and accumulated
    /// coverage.
    pub unified: unified::Instance<C>,
    /// Witness for the preamble stage, used by the last binding circuit to
    /// derive the base-case condition from the child headers.
    pub preamble_witness: &'a native_preamble::Witness<'a, C, R, HEADER_SIZE>,
    /// Witness for the query stage (reserved, unused).
    pub query_witness: &'a native_query::Witness<C>,
    /// Witness for the eval stage (provides the binding partials).
    pub eval_witness: &'a native_eval::Witness<C>,
}

impl<C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize, const K: usize>
    MultiStageCircuit<C::CircuitField, R> for Circuit<'_, C, R, HEADER_SIZE, K>
{
    type Last = native_eval::Stage<C, R, HEADER_SIZE>;

    type Instance<'source> = &'source unified::Instance<C>;
    type Witness<'source> = Witness<'source, C, R, HEADER_SIZE>;
    type Output = unified::InternalOutputKind<C>;
    type Aux<'source> = unified::Instance<C>;

    fn instance<'dr, 'source: 'dr, D: Driver<'dr, F = C::CircuitField>>(
        &self,
        _: &mut D,
        _: DriverValue<D, Self::Instance<'source>>,
    ) -> Result<Bound<'dr, D, Self::Output>>
    where
        Self: 'dr,
    {
        unreachable!("instance for internal circuits is not invoked")
    }

    fn witness<'a, 'dr, 'source: 'dr, D: Driver<'dr, F = C::CircuitField>>(
        &self,
        builder: StageBuilder<'a, 'dr, D, R, (), Self::Last>,
        witness: DriverValue<D, Self::Witness<'source>>,
    ) -> Result<WithAux<Bound<'dr, D, Self::Output>, DriverValue<D, Self::Aux<'source>>>>
    where
        Self: 'dr,
    {
        let builder = builder.skip_stage::<BindingStage<C::NestedCurve, C::Profile>>()?;
        let (preamble, builder) =
            builder.add_stage::<native_preamble::Stage<C, R, HEADER_SIZE>>()?;
        let (query, builder) = builder.add_stage::<native_query::Stage<C, R, HEADER_SIZE>>()?;
        let (eval, builder) = builder.add_stage::<native_eval::Stage<C, R, HEADER_SIZE>>()?;
        let dr = builder.finish();

        let preamble = preamble.unenforced(dr, witness.as_ref().map(|w| w.preamble_witness))?;
        let _ = query.unenforced(dr, witness.as_ref().map(|w| w.query_witness))?;
        let eval = eval.unenforced(dr, witness.as_ref().map(|w| w.eval_witness))?;

        let allocator = &mut Standard::new();
        let mut unified_output = OutputBuilder::new(witness.map(|w| w.unified));
        let generators = C::nested_generators(self.params);

        // Continue the running sum from the previous circuit's partial, or
        // start it.
        let mut acc: Option<Point<'dr, D, C::NestedCurve>> =
            (K > 0).then(|| eval.partials[K - 1].clone());

        let cuts = C::Profile::CHALLENGE_PREFIXES;
        let start = K.checked_sub(1).map_or(0, |i| usize::from(cuts[i]));
        let end = cuts.get(K).map_or(NUM_BOUND, |&i| usize::from(i));
        for i in start..end {
            let challenge = read_challenge(&mut unified_output, dr, allocator, i)?;
            let challenge = EndoscalarChallenge::from_element(dr, challenge)?;
            let bits = Endoscalar::extract(challenge);

            let generator = generators.g()[native_eval::generator_index::<C, R>(i)];
            let generator = Point::constant(dr, generator)?;
            let term = bits.group_scale(dr, &generator)?;

            acc = Some(match acc {
                None => term,
                Some(sum) => {
                    NonzeroBank::scope(dr, |dr, bank| sum.add_incomplete(dr, &term, bank))?
                }
            });
        }

        let acc = acc.expect("the checked interval contains a challenge");

        // The last circuit adds the base-case sign's term, plus or minus the
        // generator of the challenge stage's sign value, and provides the sum
        // as the instance's slot; the others check it against the eval
        // stage's next partial.
        if K + 1 == NUM_BINDERS {
            let is_base_case = preamble.is_base_case(dr, allocator)?;
            let generator = generators.g()
                [native_eval::generator_index::<C, R>(nested::stages::challenges::SIGN_INDEX)];
            let generator = Point::constant(dr, generator)?;
            let negate = is_base_case.not(dr);
            let term = generator.conditional_negate(dr, &negate)?;
            let acc = NonzeroBank::scope(dr, |dr, bank| acc.add_incomplete(dr, &term, bank))?;
            let pre_beta = unified_output
                .pre_beta
                .get_or_read(dr, allocator)?
                .into_inner();
            let bits = Endoscalar::extract(EndoscalarChallenge::from_element(dr, pre_beta)?);
            let base = generators.g()
                [native_eval::generator_index::<C, R>(nested::stages::challenges::BETA_INDEX)];
            let base = Point::constant(dr, base)?;
            let beta_term = bits.group_scale(dr, &base)?;
            let commitment =
                NonzeroBank::scope(dr, |dr, bank| acc.add_incomplete(dr, &beta_term, bank))?;
            unified_output
                .nested_challenges_commitment
                .provide(commitment);
        } else {
            acc.enforce_equal(dr, &eval.partials[K])?;
        }

        let (output, aux) = unified_output.finish(dr, allocator)?;
        Ok(WithAux::new(output, aux))
    }
}

/// Invokes `$body` with `$circuit` bound to the binding circuit numbered by
/// the runtime index `$k`.
#[macro_export]
macro_rules! with_binder {
    ($k:expr, $C:ty, $R:ty, $H:expr, $params:expr, |$circuit:ident| $body:expr) => {{
        use $crate::internal::native::circuits::bind_challenges::Circuit;
        match $k {
            0 => {
                let $circuit = Circuit::<$C, $R, $H, 0>::new($params);
                $body
            }
            1 => {
                let $circuit = Circuit::<$C, $R, $H, 1>::new($params);
                $body
            }
            2 => {
                let $circuit = Circuit::<$C, $R, $H, 2>::new($params);
                $body
            }
            3 => {
                let $circuit = Circuit::<$C, $R, $H, 3>::new($params);
                $body
            }
            _ => panic!("no binding circuit {}", $k),
        }
    }};
}
