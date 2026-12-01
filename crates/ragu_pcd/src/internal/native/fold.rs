//! Native fold relation over the circuit field. The order here defines
//! the source operation stream. The arithmetic gadgets share canonical
//! stage inputs and expose the public fields checked by the fold claims.

use ragu_circuits::polynomials::Rank;
use ragu_core::Result;
use ragu_primitives::vec::Len;

use super::{NUM_BINDERS, NumSteps, RevdotParameters, RxIndex, circuits, stages};
use crate::{
    internal::{deadlines::stage, transcript},
    profile::{ProfiledCycle, paging, paging::Fold},
};
pub(crate) fn record<'a, 'params, C: ProfiledCycle, R: Rank, const H: usize>(
    pages: &'a mut paging::Registrar<'params, C::CircuitField, R>,
    params: &'params C::Params,
    log2_circuits: u32,
    selection: paging::Selection,
) -> Result<Fold<'a, 'params, C::CircuitField, R>> {
    macro_rules! input {
        ($stage:ty, $role:ident) => {
            ragu_circuits::paging::regular::Declaration::of::<_, R, $stage>(paging::stage_id(
                RxIndex::$role.position::<C::Profile>(),
            )?)
        };
    }
    pages.source::<C>(
        &[
            input!(stages::points::BindingStage<C::NestedCurve,C::Profile>, PointsBinding),
            input!(stages::preamble::Stage<C,R,H>, Preamble),
            input!(stages::outer_error::Stage<C,R,H, RevdotParameters<C::Profile>>, OuterError),
            input!(stages::inner_error::Stage<C,R,H, RevdotParameters<C::Profile>>, InnerError),
            input!(stages::query::Stage<C,R,H>, Query),
            input!(stages::eval::Stage<C,R,H>, Eval),
            input!(stages::points::PreambleStage<C::NestedCurve,C::Profile>, PointsPreamble),
            input!(stages::points::RegistryWxStage<C::NestedCurve,C::Profile>, PointsRegistryWx),
            input!(stages::points::AbStage<C::NestedCurve,C::Profile>, PointsAb),
            input!(stages::points::FStage<C::NestedCurve,C::Profile>, PointsF),
            input!(stages::points::WalkStage<C::NestedCurve,C::Profile>, PointsWalk),
        ],
        Some((H, log2_circuits)),
        selection,
    )?;
    let mut fold = Fold::new(pages);
    synthesize::<C, R, H>(&mut fold, params, log2_circuits)?;
    Ok(fold)
}

fn synthesize<'params, C: ProfiledCycle, R: Rank, const H: usize>(
    fold: &mut Fold<'_, 'params, C::CircuitField, R>,
    params: &'params C::Params,
    log2_circuits: u32,
) -> Result<()> {
    fold.append(circuits::hashes_1::Circuit::<
        C,
        R,
        H,
        RevdotParameters<C::Profile>,
    >::new(params, log2_circuits))?;
    fold.append(circuits::hashes_2::Circuit::<
        C,
        R,
        H,
        RevdotParameters<C::Profile>,
    >::new(params))?;

    let circuit = circuits::collapse::Circuit::<C, R, H, RevdotParameters<C::Profile>>::new();
    let [left, right] = crate::internal::deadlines::child_exports::<C, R, H, _>(&circuit)?;
    ragu_circuits::paging::check_deadlines(
        &circuit,
        &[
            left,
            right,
            stage::<_, R, stages::preamble::Stage<C, R, H>, transcript::Y>("native.preamble")?,
            stage::<
                _,
                R,
                stages::inner_error::Stage<C, R, H, RevdotParameters<C::Profile>>,
                transcript::Mu,
            >("native.inner_error")?,
            stage::<
                _,
                R,
                stages::outer_error::Stage<C, R, H, RevdotParameters<C::Profile>>,
                transcript::MuPrime,
            >("native.outer_error")?,
        ],
    )?;
    fold.append(circuit)?;

    let circuit = circuits::compute_v::Circuit::<C, R, H>::new();
    ragu_circuits::paging::check_deadlines(
        &circuit,
        &[
            stage::<_, R, stages::query::Stage<C, R, H>, transcript::Alpha>("native.query")?,
            stage::<_, R, stages::eval::Stage<C, R, H>, transcript::PreBeta>("native.eval")?,
        ],
    )?;
    fold.append(circuit)?;
    for k in 0..NUM_BINDERS {
        crate::with_binder!(k, C, R, H, params, |gadget| fold.append(gadget))?;
    }
    let child_bindings = circuits::bind_beta::Circuit::<C, R, H>::new(params);
    circuits::bind_beta::check(&child_bindings)?;
    fold.append(child_bindings)?;

    let circuit = circuits::bind_endoscalar::Circuit::<C, R>::new();
    ragu_circuits::paging::check_deadlines(
        &circuit,
        &[
            stage::<_, R, stages::points::BindingStage<C::NestedCurve, C::Profile>, transcript::W>(
                "native.points_binding",
            )?,
            stage::<_, R, stages::points::PreambleStage<C::NestedCurve, C::Profile>, transcript::W>(
                "native.points_preamble",
            )?,
            stage::<
                _,
                R,
                stages::points::RegistryWxStage<C::NestedCurve, C::Profile>,
                transcript::Y,
            >("native.points_registry_wx")?,
            stage::<_, R, stages::points::AbStage<C::NestedCurve, C::Profile>, transcript::X>(
                "native.points_ab",
            )?,
            stage::<_, R, stages::points::FStage<C::NestedCurve, C::Profile>, transcript::U>(
                "native.points_f",
            )?,
        ],
    )?;
    fold.append(circuit)?;
    for step in 0..NumSteps::<C::Profile>::len() {
        fold.append(circuits::endoscaling_step::Circuit::<C, R>::new(step))?;
    }
    Ok(())
}

pub(crate) mod inputs;

use core::marker::PhantomData;

use ragu_circuits::{
    WithAux,
    paging::Pageable,
    staging::{MultiStageCircuit, StageBuilder},
};
use ragu_core::{
    FixedGenerators,
    drivers::{Driver, DriverValue},
    gadgets::{Bound, Gadget, Kind},
    maybe::Maybe,
};
use ragu_primitives::{
    Element, Endoscalar, EndoscalarChallenge, GadgetExt, HoistedEndoscalar, NonzeroBank, Point,
    WithSuffix,
    allocator::Standard,
    consistent::Consistent,
    io::Write,
    vec::{CollectFixed, ConstLen, FixedVec},
};

use super::{online, unified};
use crate::{
    internal::{deadlines::before, nested},
    profile::{
        Profile,
        online::stages::{Native, Nested, PolynomialsLen, Present},
    },
};

pub(crate) struct Witness<'a, C: ProfiledCycle, R: Rank, const H: usize> {
    pub inputs: inputs::Inputs<'a, C, R, H>,
    pub unified: unified::Instance<C>,
    pub online_fold: FixedVec<C::CircuitField, Present<C::Profile, Native, 2>>,
}

/// Ordered public exports, including the commitments and openings read by the
/// parent and the terminal verifier.
#[derive(Gadget, Write)]
pub(crate) struct Exports<
    'dr,
    D: Driver<'dr>,
    C: ProfiledCycle<CircuitField = D::F>,
    const H: usize,
> {
    #[ragu(gadget)]
    pub evaluation: circuits::compute_v::Output<'dr, D, C>,
    #[ragu(gadget)]
    pub header: FixedVec<Element<'dr, D>, ConstLen<H>>,
    #[ragu(gadget)]
    pub circuit_id: Element<'dr, D>,
    #[ragu(gadget)]
    pub step_binding: FixedVec<Element<'dr, D>, online::StepBindingLen<C::Profile>>,
    #[ragu(gadget)]
    pub points: FixedVec<Point<'dr, D, C::NestedCurve>, PolynomialsLen<C::Profile, Nested>>,
}

pub(crate) struct Relation<'params, C: ProfiledCycle, R, const H: usize, Carry> {
    params: &'params C::Params,
    log2_circuits: u32,
    marker: PhantomData<(R, Carry)>,
}

impl<'params, C: ProfiledCycle, R, const H: usize, Carry> Relation<'params, C, R, H, Carry> {
    pub(crate) fn new(params: &'params C::Params, log2_circuits: u32) -> Self {
        Self {
            params,
            log2_circuits,
            marker: PhantomData,
        }
    }
}

pub(crate) fn check<C: ProfiledCycle, R: Rank, const H: usize, Carry: Len>(
    source: &ragu_circuits::staging::MultiStage<C::CircuitField, R, Relation<'_, C, R, H, Carry>>,
) -> Result<()> {
    use ragu_circuits::{
        paging::{Deadline, check_deadlines, check_guarded_claim},
        staging::{stage_wire_indices, wires_of},
    };
    use transcript::{Alpha, Marker, Mu, MuPrime, PreBeta, U, W, X, Y};
    check_guarded_claim(source, "c")?;
    let mut obligations = alloc::vec![
        Deadline {
            name: "child.left",
            round: W::ROUND as usize,
            slots: stage_wire_indices::<_, R, inputs::Preamble<C, R, H>>(|p| wires_of(&p.left))?
        },
        Deadline {
            name: "child.right",
            round: W::ROUND as usize,
            slots: stage_wire_indices::<_, R, inputs::Preamble<C, R, H>>(|p| wires_of(&p.right))?
        },
        stage::<_, R, stages::points::BindingStage<C::NestedCurve, C::Profile>, W>(
            "native.points_binding"
        )?,
        stage::<_, R, stages::points::PreambleStage<C::NestedCurve, C::Profile>, W>(
            "native.points_preamble"
        )?,
        stage::<_, R, inputs::Preamble<C, R, H>, Y>("native.preamble")?,
        stage::<_, R, stages::points::RegistryWxStage<C::NestedCurve, C::Profile>, Y>(
            "native.points_registry_wx"
        )?,
        stage::<_, R, inputs::Inner<C, R, H>, Mu>("native.inner_error")?,
        stage::<_, R, inputs::Outer<C, R, H>, MuPrime>("native.outer_error")?,
        stage::<_, R, stages::points::AbStage<C::NestedCurve, C::Profile>, X>("native.points_ab")?,
        stage::<_, R, inputs::Query<C, R, H>, Alpha>("native.query")?,
        stage::<_, R, stages::points::FStage<C::NestedCurve, C::Profile>, U>("native.points_f")?,
        Deadline {
            name: "native.evaluations",
            round: PreBeta::ROUND as usize,
            slots: stage_wire_indices::<_, R, inputs::Eval<C, R, H>>(|e| wires_of(&e.evaluations))?
        }
    ];
    let slots = stage_wire_indices::<_, R, inputs::Eval<C, R, H>>(|e| wires_of(&e.online_stage))?;
    if !slots.is_empty() {
        obligations.push(Deadline {
            name: "native.eval_online",
            round: PreBeta::ROUND as usize,
            slots,
        });
    }
    check_deadlines(source, &obligations)?;
    let extra = [
        paging::Target::Header,
        paging::Target::NativeEvaluations,
        paging::Target::WalkBinding,
    ]
    .into_iter()
    .map(|t| t.extra::<C::Profile>(H))
    .sum();
    paging::check_source_public(source, false, extra)
}

impl<C: ProfiledCycle, R: Rank, const H: usize, Carry: Len> Pageable<C::CircuitField, R>
    for Relation<'_, C, R, H, Carry>
{
    type Carry = Carry;
}

impl<C: ProfiledCycle, R: Rank, const H: usize, Carry: Len> MultiStageCircuit<C::CircuitField, R>
    for Relation<'_, C, R, H, Carry>
{
    type Last = inputs::Eval<C, R, H>;
    type Witness<'a> = Witness<'a, C, R, H>;
    type Instance<'a> = &'a unified::Instance<C>;
    type Output = Kind![C::CircuitField; WithSuffix<'_,_,Exports<'_,_,C,H>>];
    type Aux<'a> = unified::Instance<C>;
    fn instance<'dr, 's: 'dr, D: Driver<'dr, F = C::CircuitField>>(
        &self,
        _: &mut D,
        _: DriverValue<D, Self::Instance<'s>>,
    ) -> Result<Bound<'dr, D, Self::Output>>
    where
        Self: 'dr,
    {
        unreachable!("internal fold targets are assembled by the recursive verifier")
    }
    fn witness<'a, 'dr, 's: 'dr, D: Driver<'dr, F = C::CircuitField>>(
        &self,
        builder: StageBuilder<'a, 'dr, D, R, (), Self::Last>,
        witness: DriverValue<D, Self::Witness<'s>>,
    ) -> Result<WithAux<Bound<'dr, D, Self::Output>, DriverValue<D, Self::Aux<'s>>>>
    where
        Self: 'dr,
    {
        let online = witness.as_ref().map(|w| w.online_fold.clone());
        let public = witness.as_ref().map(|w| w.unified.duplicate());
        let (dr, i) = inputs::load(builder, witness.map(|w| w.inputs))?;
        let allocator = &mut Standard::new();
        let mut public = unified::OutputBuilder::new(public);
        let mut fs = transcript::FoldTranscript::new(dr, C::circuit_poseidon(self.params))?;
        macro_rules! absorb {
            () => {
                fs.absorb(dr, |dr, bridge| {
                    public.receive_bridge(dr, allocator, bridge)
                })?
            };
        }
        macro_rules! squeeze {
            ($name:ident,$slot:ident) => {
                public.$slot.provide(fs.challenge::<transcript::$name>(dr)?)
            };
        }

        before::<transcript::W>().bind(dr, |b| {
            b.value("child.left", &i.preamble.left)?;
            b.value("child.right", &i.preamble.right)?;
            b.value("native.points_binding", &i.binding)?;
            b.value("native.points_preamble", &i.children)
        })?;
        absorb!();
        squeeze!(W, w);
        public.bridge_hash_commitment.receive(dr, allocator)?;
        before::<transcript::Y>().bind(dr, |b| {
            b.value("native.preamble", &i.preamble)?;
            b.value("native.points_registry_wx", &i.registry)
        })?;
        absorb!();
        squeeze!(Y, y);
        squeeze!(Z, z);
        before::<transcript::Mu>().bind(dr, |b| {
            b.each(
                "native.inner_error",
                i.inner.error_terms.iter().flat_map(|group| group.iter()),
            )?;
            b.value("native.inner_error", &i.inner.randomizer_c)
        })?;
        absorb!();
        squeeze!(Mu, mu);
        before::<transcript::MuPrime>().bind(dr, |b| b.value("native.outer_error", &i.outer))?;
        absorb!();
        squeeze!(MuPrime, mu_prime);
        before::<transcript::X>().bind(dr, |b| b.value("native.points_ab", &i.ab))?;
        absorb!();
        squeeze!(X, x);
        before::<transcript::Alpha>().bind(dr, |b| b.value("native.query", &i.query))?;
        absorb!();
        squeeze!(Alpha, alpha);
        before::<transcript::U>().bind(dr, |b| b.value("native.points_f", &i.f))?;
        absorb!();
        squeeze!(U, u);
        before::<transcript::PreBeta>().bind(dr, |b| {
            b.value("native.evaluations", &i.eval.evaluations)?;
            b.value("native.eval_online", &i.eval.online_stage)
        })?;
        absorb!();
        squeeze!(PreBeta, pre_beta);

        i.preamble.enforce_consistent(dr)?;
        i.outer.enforce_consistent(dr)?;
        i.inner.enforce_consistent(dr)?;
        i.preamble
            .own
            .circuit_id
            .enforce_root_of_unity(dr, self.log2_circuits)?;
        let y = public.y.get_or_read(dr, allocator)?;
        for (child, staged) in [
            (&i.preamble.left, &i.outer.left),
            (&i.preamble.right, &i.outer.right),
        ] {
            let (plain, extended) = child.unified_ky_values(dr, &y)?;
            plain.enforce_equal(dr, &staged.unified)?;
            extended.enforce_equal(dr, &staged.unified_bridge)?;
        }
        circuits::collapse::enforce_claims::<D, C, H, RevdotParameters<C::Profile>>(
            dr,
            allocator,
            &mut public,
            Some(&i.binding),
            &i.preamble,
            &i.outer,
            &i.inner,
        )?;
        circuits::bind_beta::bind_children(dr, &i.preamble, &i.binding)?;

        let online_fold = FixedVec::try_from_fn(|n| {
            Element::alloc(dr, allocator, online.as_ref().map(|v| v[n]))
        })?;
        let beta = circuits::compute_v::evaluate::<D, C, R, H>(
            dr,
            allocator,
            &mut public,
            &i.preamble,
            &i.query,
            &i.eval.evaluations,
            &online_fold,
        )?;
        let generators = C::nested_generators(self.params);
        let generator = |dr: &mut D, index| {
            Point::<_, C::NestedCurve>::constant(
                dr,
                generators.g()[stages::eval::generator_index::<C, R>(index)],
            )
        };
        let commitment = NonzeroBank::scope(dr, |dr, bank| {
            let mut sum = None;
            for index in 0..circuits::bind_challenges::NUM_BOUND {
                let scalar =
                    circuits::bind_challenges::read_challenge(&mut public, dr, allocator, index)?;
                let scalar = Endoscalar::extract(EndoscalarChallenge::from_element(dr, scalar)?);
                let base = generator(dr, index)?;
                let term = scalar.group_scale(dr, &base)?;
                sum = Some(match sum {
                    None => term,
                    Some(sum) => Point::add_incomplete(&sum, dr, &term, bank)?,
                });
            }
            let sign = i.preamble.is_base_case(dr, allocator)?.not(dr);
            let sign_term = generator(dr, nested::stages::challenges::SIGN_INDEX)?
                .conditional_negate(dr, &sign)?;
            let sum = sum
                .expect("the transcript has challenges")
                .add_incomplete(dr, &sign_term, bank)?;
            let base = generator(dr, nested::stages::challenges::BETA_INDEX)?;
            let beta_term = beta.group_scale(dr, &base)?;
            sum.add_incomplete(dr, &beta_term, bank)
        })?;
        public.nested_challenges_commitment.provide(commitment);

        i.binding.enforce_consistent(dr)?;
        i.children.enforce_consistent(dr)?;
        i.registry.enforce_consistent(dr)?;
        i.ab.enforce_consistent(dr)?;
        i.f.enforce_consistent(dr)?;
        let batch = stages::points::WalkInputs {
            binding: &i.binding,
            preamble: &i.children,
            registry_wx: &i.registry,
            ab: &i.ab,
            f: &i.f,
        };
        let beta = HoistedEndoscalar::hoist(dr, beta)?;
        let walked = NonzeroBank::scope(dr, |dr, bank| {
            let mut acc = batch.initial().clone();
            for index in 0..stages::points::NumInputs::<C::Profile>::len() {
                let scaled = beta.group_scale(dr, &acc)?;
                acc = scaled.add_incomplete(dr, batch.input(index), bank)?;
            }
            Ok(acc)
        })?;
        public.nested_p_commitment.provide(walked);
        public.nested_a_commitment.provide(i.ab.a.clone());
        public.nested_b_commitment.provide(i.ab.b.clone());
        public
            .nested_registry_xy_commitment
            .provide(i.f.registry_xy.clone());
        let (unified, instance) = public.finish_no_suffix(dr, allocator)?;
        let points = i
            .children
            .online_points
            .iter()
            .chain(i.registry.online_points.iter())
            .chain(i.ab.online_points.iter())
            .chain(i.f.online_points.iter())
            .cloned()
            .collect_fixed()?;
        let mut coordinates = alloc::vec::Vec::new();
        if let Some(input) = i.binding.online_input.first() {
            input.write(dr, &mut coordinates)?;
        }
        let evaluation = circuits::compute_v::Output {
            unified,
            online_fold,
            online_stages: FixedVec::from_fn(|n| match n {
                0 | 1 => coordinates[n].clone(),
                2 | 3 => i.query.online_stage[n - 2].clone(),
                _ => i.eval.online_stage[n - 4].clone(),
            }),
            online_auxiliaries: i.query.online_auxiliaries,
            inherited_coordinates: FixedVec::from_fn(|n| {
                [
                    &i.preamble.left.unified.x,
                    &i.preamble.left.unified.y,
                    &i.preamble.right.unified.x,
                    &i.preamble.right.unified.y,
                ][n]
                    .clone()
            }),
            inherited_points: FixedVec::from_fn(|n| {
                [&i.preamble.left, &i.preamble.right][n].online_points
                    [C::Profile::NESTED_MESH.expect("mesh present").outgoing]
                    .clone()
            }),
        };
        let exports = Exports {
            evaluation,
            step_binding: online::step_binding_wires::<_, C::Profile>(&i.preamble.own.online),
            header: i.preamble.own.output_header,
            circuit_id: i.preamble.own.circuit_id,
            points,
        };
        Ok(WithAux::new(
            WithSuffix::new(exports, Element::zero(dr)),
            instance,
        ))
    }
}
