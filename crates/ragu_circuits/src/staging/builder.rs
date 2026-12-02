//! Multi-stage circuit witness generation with staged wire allocation.
//!
//! The staging system separates witness generation into explicit **stage
//! polynomials** ($a(X)$, $b(X)$, ...) that can be committed independently,
//! and an implicit **final trace** ($r'(X)$) that consumes their outputs.
//! Together these form the full trace polynomial:
//!
//! $$
//! r(X) = r'(X) + a(X) + b(X) + \cdots
//! $$
//!
//!
//! Staged polynomials enable the prover to commit to portions of the witness
//! before computing the full circuit.
//!
//! ## Two-Phase Builder Pattern
//!
//! The [`StageBuilder`] uses a two-phase protocol:
//!
//! 1. **Wire reservation** — Call [`configure_stage`](StageBuilder::configure_stage)
//!    (or [`add_stage`](StageBuilder::add_stage) for stages implementing
//!    [`Default`]) for each stage polynomial. This reserves non-overlapping
//!    wire positions without computing values yet, ensuring all provers agree
//!    on wire layout.
//!
//! 2. **Witness generation** — Call [`finish`](StageBuilder::finish) to get the
//!    driver, then populate each stage via [`StageGuard::enforced`] or
//!    [`StageGuard::unenforced`]. The remaining code computes $r'(X)$.
//!
//! After phase 1, the trace polynomial has a fixed structure:
//!
//! $$
//! r(X) = \underbrace{a(X)}\_{\text{wires 0--99}} + \underbrace{b(X)}\_{\text{wires 100--101}} + \underbrace{r'(X)}\_{\text{wires 102+}}
//! $$
//!
//! ## Example
//!
//! See the `compute_v` module in `ragu_pcd` crate for a real-world multi-stage
//! circuit, or the [staging chapter] in the book.
//!
//! See the parent module's [stage output contracts] section for what
//! [`Stage::witness`] does and does not guarantee about the wires inside the
//! gadget it returns, and how [`StageGuard::enforced`]/[`unenforced`] differ in
//! how they treat those wires.
//!
//! [staging chapter]: https://tachyon.z.cash/ragu/implementation/staging
//! [stage output contracts]: super#stage-output-contracts
//! [`unenforced`]: StageGuard::unenforced

use alloc::vec::Vec;
use core::marker::PhantomData;

use ragu_core::{
    Coeff, Result,
    convert::WireMap,
    drivers::{
        Driver, DriverValue,
        emulator::{Emulator, Wireless},
    },
    gadgets::{Bound, Gadget},
    maybe::Empty,
};
use ragu_primitives::{
    allocator::{Allocator, Standard},
    consistent::Consistent,
};
use udon::field::Field;

use super::{Stage, StageExt};
use crate::{
    paging::{DERIVED, Shadow},
    polynomials::Rank,
};

/// Builder object for executing a multi-stage circuit witness.
pub struct StageBuilder<
    'a,
    'dr,
    D: Driver<'dr>,
    R: Rank,
    Current: Stage<D::F, R>,
    Target: Stage<D::F, R>,
> {
    driver: &'a mut D,
    on_finish: fn(&mut D),
    _marker: PhantomData<(&'dr (), R, Current, Target)>,
}

impl<'a, 'dr, D: Driver<'dr>, R: Rank, Target: Stage<D::F, R>>
    StageBuilder<'a, 'dr, D, R, (), Target>
{
    /// Creates a new [`StageBuilder`] with the given [`Driver`].
    pub(crate) fn new(driver: &'a mut D, on_finish: fn(&mut D)) -> Self {
        StageBuilder {
            driver,
            on_finish,
            _marker: PhantomData,
        }
    }

    /// Reserves the gates of the circuit's whole chain, its last stage and
    /// every stage before it, as [`skip_stage`](Self::skip_stage) does for
    /// each in turn, and returns the wires of those gates: the $a$, $b$,
    /// $c$ and $d$ wires of each, from the first gate after the SYSTEM
    /// gate.
    ///
    /// This is for a [page](crate::paging), which reads the stages of its
    /// chain by gate rather than as each stage's gadget. No stage is
    /// loaded, so no stage's output contract is emitted, and the wires
    /// include a stage's padding: it is not for a circuit to call, and it
    /// is the crate's alone.
    ///
    /// # Errors
    ///
    /// Propagates any error from allocating the gates.
    pub(crate) fn reserve_chain(
        self,
    ) -> Result<(
        Vec<[D::Wire; 4]>,
        StageBuilder<'a, 'dr, D, R, Target, Target>,
    )> {
        // Every stage takes whole gates, each a gate and its extra wire, so
        // reserving the chain's gates reserves what each stage does.
        let gates = Target::skip_gates() + Target::num_gates() - 1;
        let mut wires = Vec::with_capacity(gates);
        for _ in 0..gates {
            let (a, b, c, extra) = self
                .driver
                .gate(|| Ok((Coeff::Zero, Coeff::Zero, Coeff::Zero)))?;
            let d = self.driver.assign_extra(extra, || Ok(Coeff::Zero))?;
            wires.push([a, b, c, d]);
        }
        Ok((
            wires,
            StageBuilder {
                driver: self.driver,
                on_finish: self.on_finish,
                _marker: PhantomData,
            },
        ))
    }
}

/// Injects pre-allocated stage wires into a gadget, without enforcing
/// constraints.
struct StageWireInjector<'a, 'dr, D: Driver<'dr>> {
    stage_wires: core::slice::Iter<'a, D::Wire>,
    _marker: PhantomData<&'dr ()>,
}

/// Collects the wires of a gadget walked on [`Shadow`], in traversal order.
struct ShadowWires<F>(Vec<u32>, PhantomData<F>);

impl<F: Field> WireMap<F> for ShadowWires<F> {
    type Src = Shadow<F, Empty>;
    type Dst = Shadow<F, Empty>;

    fn convert_wire(&mut self, wire: &u32) -> Result<u32> {
        self.0.push(*wire);
        Ok(*wire)
    }
}

impl<'dr, D: Driver<'dr>> WireMap<D::F> for StageWireInjector<'_, 'dr, D> {
    type Src = Emulator<Wireless<D::MaybeKind, D::F>>;
    type Dst = D;

    fn convert_wire(&mut self, _: &()) -> Result<D::Wire> {
        self.stage_wires
            .next()
            .cloned()
            .ok_or_else(|| ragu_core::Error::InvalidWitness("not enough stage wires".into()))
    }
}

/// A guard type returned by [`add_stage`](StageBuilder::add_stage) that holds
/// pre-allocated stage wires.
///
/// The stage wires are allocated at the correct positions, but the actual
/// witness generation is deferred until one of the consuming methods is called:
///
/// - [`enforced`](Self::enforced) - run the stage witness body and re-emit
///   covered wire contracts
/// - [`unenforced`](Self::unenforced) - run the stage witness body without
///   re-emitting wire contracts
///
/// To skip a stage without producing a gadget, use [`StageBuilder::skip_stage`]
/// instead of [`add_stage`](StageBuilder::add_stage).
#[must_use = "StageGuard must be consumed via `enforced` or `unenforced`"]
pub struct StageGuard<'dr, D: Driver<'dr>, R: Rank, S: Stage<D::F, R>> {
    stage: S,
    stage_wires: Vec<D::Wire>,
    _marker: PhantomData<(&'dr (), R, S)>,
}

impl<'dr, D: Driver<'dr>, R: Rank, S: Stage<D::F, R> + 'dr> StageGuard<'dr, D, R, S> {
    /// Injects pre-allocated stage wires into the gadget produced by
    /// [`Stage::witness`], then enforces the wire contracts covered by
    /// [`Consistent`] in the consuming circuit.
    ///
    /// See the parent module's [stage output contracts](super#stage-output-contracts)
    /// section for what this guarantee does and does not cover.
    ///
    /// # Errors
    ///
    /// Returns a witness-generation error if the stage witness body cannot
    /// produce its output, a structural error if the output gadget contains more
    /// wires than were reserved, or a local-check error if `Consistent`
    /// enforcement fails under a checking driver.
    pub fn enforced<'source: 'dr>(
        self,
        dr: &mut D,
        witness: DriverValue<D, S::Witness<'source>>,
    ) -> Result<Bound<'dr, D, S::OutputKind>>
    where
        Bound<'dr, D, S::OutputKind>: Consistent<'dr, D>,
    {
        let output = self.unenforced_inner(witness)?;
        output.enforce_consistent(dr)?;
        Ok(output)
    }

    /// Internal helper that injects stage wires without re-emitting wire
    /// contracts.
    fn unenforced_inner<'source: 'dr>(
        self,
        witness: DriverValue<D, S::Witness<'source>>,
    ) -> Result<Bound<'dr, D, S::OutputKind>> {
        let mut emulator: Emulator<Wireless<D::MaybeKind, D::F>> = Emulator::wireless();
        let computed_gadget = self.stage.witness(&mut emulator, witness)?;

        let mut injector = StageWireInjector::<D> {
            stage_wires: self.stage_wires.iter(),
            _marker: PhantomData,
        };

        computed_gadget.map(&mut injector)
    }

    /// Injects pre-allocated stage wires into the gadget produced by
    /// [`Stage::witness`] without re-emitting output wire contracts in this
    /// circuit.
    ///
    /// # Preconditions
    ///
    /// Callers must use this only when the output wire contracts are enforced
    /// elsewhere or are not needed by later circuit code. See the parent
    /// module's [stage output contracts](super#stage-output-contracts) section.
    ///
    /// # Errors
    ///
    /// Returns a witness-generation error if the stage witness body cannot
    /// produce its output, or a structural error if the output gadget contains
    /// more wires than were reserved.
    pub fn unenforced<'source: 'dr>(
        self,
        _dr: &mut D,
        witness: DriverValue<D, S::Witness<'source>>,
    ) -> Result<Bound<'dr, D, S::OutputKind>> {
        self.unenforced_inner(witness)
    }
}

impl<'a, 'dr, D: Driver<'dr>, R: Rank, Current: Stage<D::F, R>, Target: Stage<D::F, R>>
    StageBuilder<'a, 'dr, D, R, Current, Target>
{
    /// Adds the next stage to the builder, allocating stage wire positions.
    ///
    /// This method allocates the stage wires at the correct positions but does
    /// not run the stage witness body. Call [`StageGuard::unenforced`] or
    /// [`StageGuard::enforced`] on the returned guard to provide the witness
    /// and obtain the output gadget.
    ///
    /// # Errors
    ///
    /// Returns a capacity error if the stage output uses more wires than its
    /// configured value count, or, for a stage that commits its own gates, a
    /// witness error if the witness emits other gates than it counts or
    /// outputs a wire that none of them holds.
    pub fn configure_stage<Next: Stage<D::F, R, Parent = Current> + 'dr>(
        self,
        stage: Next,
    ) -> Result<(
        StageGuard<'dr, D, R, Next>,
        StageBuilder<'a, 'dr, D, R, Next, Target>,
    )> {
        if let Some(gates) = Next::gates() {
            // Walk the witness, without one, for the gates it emits and the
            // gate and column each output wire sits at, then hand each
            // output wire the reserved wire at its place.
            let mut shadow = Shadow::<D::F, Empty>::new();
            let output = stage.witness(&mut shadow, Empty)?;
            let mut placed = ShadowWires(Vec::new(), PhantomData);
            output.map(&mut placed)?;
            if shadow.gates - 1 != gates {
                return Err(ragu_core::Error::InvalidWitness(
                    "a stage's witness emits other gates than it counts".into(),
                ));
            }

            let mut reserved = Vec::with_capacity(gates);
            for _ in 0..gates {
                let (a, b, c, extra) = self
                    .driver
                    .gate(|| Ok((Coeff::Zero, Coeff::Zero, Coeff::Zero)))?;
                let d = self.driver.assign_extra(extra, || Ok(Coeff::Zero))?;
                reserved.push([a, b, c, d]);
            }
            // The walk's gate 0 is the SYSTEM gate, which the stage does not
            // hold, and a wire flagged `DERIVED` is a linear combination.
            let stage_wires = placed
                .0
                .into_iter()
                .map(|wire| {
                    let gate = (wire & DERIVED == 0)
                        .then_some((wire / 4) as usize)
                        .and_then(|gate| gate.checked_sub(1))
                        .and_then(|gate| reserved.get(gate));
                    gate.map(|gate| gate[(wire % 4) as usize].clone())
                        .ok_or_else(|| {
                            ragu_core::Error::InvalidWitness(
                                "a stage outputs a wire that none of its gates holds".into(),
                            )
                        })
                })
                .collect::<Result<_>>()?;

            return Ok((
                StageGuard {
                    stage,
                    stage_wires,
                    _marker: PhantomData,
                },
                StageBuilder {
                    driver: self.driver,
                    on_finish: self.on_finish,
                    _marker: PhantomData,
                },
            ));
        }

        // Invoke wireless emulator with dummy witness to get gadget structure.
        // The emulator never actually reads witness input.
        let mut emulator = Emulator::counter();
        let mut num_wires = stage.witness(&mut emulator, Empty)?.num_wires()?;

        // Check bounds
        if num_wires > Next::values() {
            return Err(ragu_core::Error::GateBoundExceeded {
                limit: Next::num_gates(),
            });
        }

        // Collect stage wires
        let allocator = &mut Standard::new();
        let mut wires = Vec::with_capacity(num_wires);
        for _ in 0..num_wires {
            wires.push(allocator.alloc(self.driver, || Ok(Coeff::Zero))?);
        }

        // Padding
        while (num_wires / 2) < Next::num_gates() {
            allocator.alloc(self.driver, || Ok(Coeff::Zero))?;
            num_wires += 1;
        }

        Ok((
            StageGuard {
                stage,
                stage_wires: wires,
                _marker: PhantomData,
            },
            StageBuilder {
                driver: self.driver,
                on_finish: self.on_finish,
                _marker: PhantomData,
            },
        ))
    }

    /// Adds the next stage to the builder using [`Self::configure_stage`],
    /// assuming the stage implements [`Default`].
    pub fn add_stage<Next>(
        self,
    ) -> Result<(
        StageGuard<'dr, D, R, Next>,
        StageBuilder<'a, 'dr, D, R, Next, Target>,
    )>
    where
        Next: Stage<D::F, R, Parent = Current> + Default + 'dr,
    {
        self.configure_stage(Next::default())
    }

    /// Skips the next stage without producing a gadget.
    ///
    /// This allocates the stage wire positions but does not return a guard,
    /// so it's used when you need to reserve the wire positions for a stage
    /// but don't need to run its witness body or produce its output gadget.
    pub fn skip_stage<Next: Stage<D::F, R, Parent = Current> + Default + 'dr>(
        self,
    ) -> Result<StageBuilder<'a, 'dr, D, R, Next, Target>> {
        let (_, builder) = self.add_stage::<Next>()?;
        Ok(builder)
    }
}

impl<'a, 'dr, D: Driver<'dr>, R: Rank, Finished: Stage<D::F, R>>
    StageBuilder<'a, 'dr, D, R, Finished, Finished>
{
    /// Obtains the underlying driver after finishing the last stage.
    ///
    /// If the builder was constructed with an `on_finish` hook, the hook
    /// is called on the driver before it is returned.
    pub fn finish(self) -> &'a mut D {
        (self.on_finish)(self.driver);
        self.driver
    }
}

#[cfg(test)]
mod tests {
    use alloc::{vec, vec::Vec};

    use ragu_core::{
        Coeff, Result,
        drivers::{Driver, DriverValue},
        gadgets::{Bound, Kind},
        maybe::Maybe,
        pasta::Fp,
    };
    use ragu_primitives::{
        Element,
        allocator::Standard,
        vec::{ConstLen, FixedVec},
    };
    use rand::Rng;
    use udon::field::Field;

    use super::StageBuilder;
    use crate::{
        Blind, CircuitExt, WithAux, floor_planner, into_wiring_object,
        polynomials::{Rank, TestRank, sparse},
        staging::{MultiStage, MultiStageCircuit, Stage, StageExt, count_gates},
    };

    type R = TestRank;

    /// Four values: two whole gates.
    #[derive(Default)]
    struct First;

    impl Stage<Fp, R> for First {
        type Parent = ();
        type Witness<'source> = [Fp; 4];
        type OutputKind = Kind![Fp; FixedVec<Element<'_, _>, ConstLen<4>>];

        fn values() -> usize {
            4
        }

        fn witness<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            dr: &mut D,
            witness: DriverValue<D, [Fp; 4]>,
        ) -> Result<Bound<'dr, D, Self::OutputKind>>
        where
            Self: 'dr,
        {
            FixedVec::try_from_fn(|i| {
                Element::alloc(dr, &mut (), witness.as_ref().map(|values| values[i]))
            })
        }
    }

    /// Three values after [`First`]: two gates, the second half filled.
    #[derive(Default)]
    struct Second;

    impl Stage<Fp, R> for Second {
        type Parent = First;
        type Witness<'source> = [Fp; 3];
        type OutputKind = Kind![Fp; FixedVec<Element<'_, _>, ConstLen<3>>];

        fn values() -> usize {
            3
        }

        fn witness<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            dr: &mut D,
            witness: DriverValue<D, [Fp; 3]>,
        ) -> Result<Bound<'dr, D, Self::OutputKind>>
        where
            Self: 'dr,
        {
            FixedVec::try_from_fn(|i| {
                Element::alloc(dr, &mut (), witness.as_ref().map(|values| values[i]))
            })
        }
    }

    /// The product of a value of each stage, with the stages loaded as
    /// gadgets or their gates reserved and read by wire.
    struct Product {
        reserved: bool,
    }

    impl MultiStageCircuit<Fp, R> for Product {
        type Last = Second;
        type Instance<'source> = Fp;
        type Witness<'source> = ([Fp; 4], [Fp; 3]);
        type Output = Kind![Fp; Element<'_, _>];
        type Aux<'source> = ();

        fn instance<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            dr: &mut D,
            instance: DriverValue<D, Fp>,
        ) -> Result<Bound<'dr, D, Self::Output>> {
            Element::alloc(dr, &mut Standard::new(), instance)
        }

        fn witness<'a, 'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            builder: StageBuilder<'a, 'dr, D, R, (), Self::Last>,
            witness: DriverValue<D, ([Fp; 4], [Fp; 3])>,
        ) -> Result<WithAux<Bound<'dr, D, Self::Output>, DriverValue<D, ()>>>
        where
            Self: 'dr,
        {
            let first = witness.as_ref().map(|witness| witness.0);
            let second = witness.as_ref().map(|witness| witness.1);
            let (dr, left, right) = if self.reserved {
                let (wires, builder) = builder.reserve_chain()?;
                let dr = builder.finish();
                // The second value of the first stage is the $d$ wire of
                // gate 1, and the third of the second the $a$ wire of
                // gate 4.
                (
                    dr,
                    Element::promote(wires[0][3].clone(), first.map(|values| values[1])),
                    Element::promote(wires[3][0].clone(), second.map(|values| values[2])),
                )
            } else {
                let (first_stage, builder) = builder.add_stage::<First>()?;
                let (second_stage, builder) = builder.add_stage::<Second>()?;
                let dr = builder.finish();
                let first = first_stage.unenforced(dr, first)?;
                let second = second_stage.unenforced(dr, second)?;
                (dr, first[1].clone(), second[2].clone())
            };
            let product = left.mul(dr, &right)?;
            Ok(WithAux::new(product, D::unit()))
        }
    }

    /// Commits the two gates its witness emits, after [`First`]:
    /// $(w_0, 0, 0, w_3)$, whose $d$ is assigned after the second gate,
    /// and $(w_1, w_2, w_1 w_2, 0)$. Its output names them out of order,
    /// and one wire twice.
    #[derive(Default)]
    struct Emitted;

    /// The values [`Emitted`] outputs from its witness, in its order.
    fn emitted([w0, w1, w2, w3]: [Fp; 4]) -> [Fp; 5] {
        [w1 * w2, w3, w0, w2, w0]
    }

    impl Stage<Fp, R> for Emitted {
        type Parent = First;
        type Witness<'source> = [Fp; 4];
        type OutputKind = Kind![Fp; FixedVec<Element<'_, _>, ConstLen<5>>];

        fn values() -> usize {
            5
        }

        fn gates() -> Option<usize> {
            Some(count_gates::<Fp, R, Self>())
        }

        fn witness<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            dr: &mut D,
            witness: DriverValue<D, [Fp; 4]>,
        ) -> Result<Bound<'dr, D, Self::OutputKind>>
        where
            Self: 'dr,
        {
            let [w0, w1, w2, w3] = core::array::from_fn(|i| witness.as_ref().map(|w| w[i]));
            let product = D::just(|| *w1.snag() * *w2.snag());
            let value = |w: &DriverValue<D, Fp>| Coeff::Arbitrary(*w.snag());
            let (a0, _, _, extra) = dr.gate(|| Ok((value(&w0), Coeff::Zero, Coeff::Zero)))?;
            let (_, b1, c1, _) = dr.gate(|| Ok((value(&w1), value(&w2), value(&product))))?;
            let d0 = dr.assign_extra(extra, || Ok(value(&w3)))?;
            FixedVec::try_from(vec![
                Element::promote(c1, product),
                Element::promote(d0, w3),
                Element::promote(a0.clone(), w0.clone()),
                Element::promote(b1, w2),
                Element::promote(a0, w0),
            ])
        }
    }

    /// Skips [`First`], loads [`Emitted`] and outputs the product of its
    /// outputs: a circuit whose gates read each output at its place.
    struct Reads;

    impl MultiStageCircuit<Fp, R> for Reads {
        type Last = Emitted;
        type Instance<'source> = Fp;
        type Witness<'source> = [Fp; 4];
        type Output = Kind![Fp; Element<'_, _>];
        type Aux<'source> = ();

        fn instance<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            dr: &mut D,
            instance: DriverValue<D, Fp>,
        ) -> Result<Bound<'dr, D, Self::Output>> {
            Element::alloc(dr, &mut Standard::new(), instance)
        }

        fn witness<'a, 'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            builder: StageBuilder<'a, 'dr, D, R, (), Self::Last>,
            witness: DriverValue<D, [Fp; 4]>,
        ) -> Result<WithAux<Bound<'dr, D, Self::Output>, DriverValue<D, ()>>>
        where
            Self: 'dr,
        {
            let builder = builder.skip_stage::<First>()?;
            let (emitted, builder) = builder.add_stage::<Emitted>()?;
            let dr = builder.finish();
            let outputs = emitted.unenforced(dr, witness)?;
            let mut product = outputs[0].clone();
            for output in outputs.iter().skip(1) {
                product = product.mul(dr, output)?;
            }
            Ok(WithAux::new(product, D::unit()))
        }
    }

    /// Whether the circuit's claim holds on its own polynomial `own` plus
    /// `loaded`, the polynomials of the stages it loads.
    fn claim_holds(
        own: &sparse::Polynomial<Fp, R>,
        loaded: &sparse::Polynomial<Fp, R>,
        instance: Fp,
    ) -> Result<bool> {
        let mut rng = rand::rng();
        let y = Fp::random(|bytes| rng.fill_bytes(bytes));
        let z = Fp::random(|bytes| rng.fill_bytes(bytes));
        let circuit = MultiStage::new(Reads);
        let expected = circuit.ky(instance, y)?;
        let object = into_wiring_object::<_, _, R>(circuit)?;
        let plan = floor_planner::floor_plan(object.segment_records());
        let mut a = own.clone();
        a.add_assign(loaded);
        let mut b = a.clone();
        b.dilate(z);
        b.add_assign(&object.sy(y, &plan));
        b.add_assign(&R::tz(z));
        Ok(expected == a.revdot(&b))
    }

    #[test]
    fn a_stage_commits_the_gates_its_witness_emits() -> Result<()> {
        let n = R::n();
        let witness = [3u64, 5, 7, 11].map(Fp::from);
        let [w0, w1, w2, w3] = witness;
        let instance = emitted(witness).into_iter().product();

        // Two gates after the SYSTEM gate and First's two.
        assert_eq!(<Emitted as StageExt<Fp, R>>::num_gates(), 2);
        assert_eq!(<Emitted as Stage<Fp, R>>::skip_gates(), 3);
        let (a0, d0) = (2 * n - 1 - 3, 4 * n - 1 - 3);
        let (a1, b1, c1) = (2 * n - 1 - 4, 2 * n + 4, 4);

        // The stage's polynomial holds the gates, and nothing else.
        let stage = <Emitted as StageExt<Fp, R>>::rx(Fp::ZERO, witness)?;
        let mut expected = vec![Fp::ZERO; 4 * n];
        for (degree, value) in [(a0, w0), (d0, w3), (a1, w1), (b1, w2), (c1, w1 * w2)] {
            expected[degree] = value;
        }
        let stage_coeffs: Vec<Fp> = stage.iter_coeffs().collect();
        assert_eq!(stage_coeffs, expected);

        // The circuit's own polynomial is zero at the stage's gates and
        // holds its first gate right after them: the first product.
        let circuit = MultiStage::new(Reads);
        let trace = circuit.trace(witness)?.into_output();
        let object = into_wiring_object::<_, _, R>(MultiStage::new(Reads))?;
        let plan = floor_planner::floor_plan(object.segment_records());
        let own = trace.assemble::<R>(&plan, Fp::ZERO)?;
        let own_coeffs: Vec<Fp> = own.iter_coeffs().collect();
        for degree in [a0, d0, a1, b1, c1] {
            assert_eq!(own_coeffs[degree], Fp::ZERO);
        }
        assert_eq!(own_coeffs[2 * n - 1 - 5], w1 * w2);
        assert_eq!(own_coeffs[2 * n + 5], w3);

        // The circuit reads each output where the stage holds it.
        let mut rng = rand::rng();
        let own = trace.assemble::<R>(&plan, Blind::random(&mut rng))?;
        let stage = <Emitted as StageExt<Fp, R>>::rx(Blind::random(&mut rng), witness)?;
        assert!(claim_holds(&own, &stage, instance)?);
        assert!(!claim_holds(&own, &stage, instance + Fp::ONE)?);

        // Its a and d wires have the reservation indices a stage that packs
        // its values gives them; its b and c wires have none.
        let index = |pick: usize| {
            crate::staging::stage_wire_indices::<Fp, R, Emitted>(|out| {
                crate::staging::wires_of(&out[pick])
            })
        };
        assert_eq!(index(2)?, [4]);
        assert_eq!(index(1)?, [5]);
        assert!(index(0).is_err());
        assert!(index(3).is_err());

        // And holds the stage's gates to their equations: a * b = c, and
        // c * d = 0.
        let unit = |degree: usize| {
            let mut coeffs = vec![Fp::ZERO; degree + 1];
            coeffs[degree] = Fp::ONE;
            sparse::Polynomial::<Fp, R>::from_coeffs(coeffs)
        };
        for degree in [c1, 4 * n - 1 - 4] {
            let mut tampered = stage.clone();
            tampered.add_assign(&unit(degree));
            assert!(!claim_holds(&own, &tampered, instance)?, "{degree}");
        }
        Ok(())
    }

    /// [`Emitted`]'s witness with a count it does not emit.
    #[derive(Default)]
    struct Miscounted;

    impl Stage<Fp, R> for Miscounted {
        type Parent = ();
        type Witness<'source> = [Fp; 4];
        type OutputKind = Kind![Fp; FixedVec<Element<'_, _>, ConstLen<5>>];

        fn values() -> usize {
            5
        }

        fn gates() -> Option<usize> {
            Some(3)
        }

        fn witness<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            dr: &mut D,
            witness: DriverValue<D, [Fp; 4]>,
        ) -> Result<Bound<'dr, D, Self::OutputKind>>
        where
            Self: 'dr,
        {
            Emitted.witness(dr, witness)
        }
    }

    /// Outputs a wire that none of the gates it emits holds.
    #[derive(Default)]
    struct Unplaced;

    impl Stage<Fp, R> for Unplaced {
        type Parent = ();
        type Witness<'source> = Fp;
        type OutputKind = Kind![Fp; Element<'_, _>];

        fn values() -> usize {
            1
        }

        fn gates() -> Option<usize> {
            Some(count_gates::<Fp, R, Self>())
        }

        fn witness<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            dr: &mut D,
            witness: DriverValue<D, Fp>,
        ) -> Result<Bound<'dr, D, Self::OutputKind>>
        where
            Self: 'dr,
        {
            let element = Element::alloc(dr, &mut (), witness)?;
            Ok(element.add(dr, &Element::one()))
        }
    }

    /// Loads stage `S` alone, on the wiring driver.
    struct Loads<S>(core::marker::PhantomData<S>);

    impl<S> MultiStageCircuit<Fp, R> for Loads<S>
    where
        S: Stage<Fp, R, Parent = ()> + Default + Send + Sync + 'static,
    {
        type Last = S;
        type Instance<'source> = ();
        type Witness<'source> = ();
        type Output = ();
        type Aux<'source> = ();

        fn instance<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            _: &mut D,
            _: DriverValue<D, ()>,
        ) -> Result<Bound<'dr, D, ()>> {
            Ok(())
        }

        fn witness<'a, 'dr, 'source: 'dr, D: Driver<'dr, F = Fp>>(
            &self,
            builder: StageBuilder<'a, 'dr, D, R, (), S>,
            _: DriverValue<D, ()>,
        ) -> Result<WithAux<Bound<'dr, D, ()>, DriverValue<D, ()>>>
        where
            Self: 'dr,
        {
            let builder = builder.skip_stage::<S>()?;
            builder.finish();
            Ok(WithAux::new((), D::unit()))
        }
    }

    #[test]
    fn a_stage_that_emits_its_gates_is_held_to_them() {
        fn loads<S>() -> bool
        where
            Loads<S>: MultiStageCircuit<Fp, R>,
        {
            into_wiring_object::<_, _, R>(MultiStage::new(Loads::<S>(core::marker::PhantomData)))
                .is_ok()
        }

        // A count other than the gates the witness emits.
        assert!(<Miscounted as StageExt<Fp, R>>::rx(Fp::ZERO, [Fp::ONE; 4]).is_err());
        assert!(!loads::<Miscounted>());

        // An output wire that no gate holds.
        assert!(!loads::<Unplaced>());
    }

    #[test]
    fn reserving_a_chain_is_loading_each_of_its_stages() -> Result<()> {
        let registered = |reserved: bool| -> Result<_> {
            let object = into_wiring_object::<Fp, _, R>(MultiStage::new(Product { reserved }))?;
            let plan = floor_planner::floor_plan(object.segment_records());
            Ok(object.monomials(&plan))
        };
        assert_eq!(registered(true)?, registered(false)?);
        Ok(())
    }
}
