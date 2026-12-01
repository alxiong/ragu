//! Register each requested width at its recursive shape, then carry a header
//! through a parent and both terminal verification paths.

use ragu_circuits::polynomials::WalletRank;
use ragu_core::{
    Result,
    drivers::{Driver, DriverValue},
    gadgets::{Bound, Kind},
    maybe::Maybe,
    pasta::{Fp, Pasta},
};
use ragu_pcd::{
    ApplicationBuilder,
    header::{Header, Padding, Suffix},
    step::{Encoded, Index, Oracles, Step},
};
use ragu_primitives::{
    Element,
    allocator::{Allocator, Standard},
    vec::{ConstLen, FixedVec},
};
use rand::{SeedableRng, rngs::StdRng};

struct Payload<const N: usize>;
impl<const N: usize> Header<Fp> for Payload<N> {
    const SUFFIX: Suffix = Suffix::new(0);
    type OnlinePolyCommit = (Padding, Padding);
    type Data = [Fp; N];
    type Output = Kind![Fp; FixedVec<Element<'_,_>,ConstLen<N>>];
    fn encode<'dr, D: Driver<'dr, F = Fp>, A: Allocator<'dr, D>>(
        dr: &mut D,
        allocator: &mut A,
        data: DriverValue<D, Self::Data>,
    ) -> Result<Bound<'dr, D, Self::Output>> {
        FixedVec::try_from_fn(|i| {
            Element::alloc(dr, allocator, data.as_ref().map(|values| values[i]))
        })
    }
}
impl<const N: usize> Step<Pasta> for Payload<N> {
    const INDEX: Index = Index::new(0);
    type Witness<'source> = [Fp; N];
    type Aux<'source> = ();
    type Left = ();
    type Right = ();
    type Output = Self;
    fn witness<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>, const H: usize>(
        &self,
        dr: &mut D,
        _: &mut Oracles<'_, 'dr, D, Pasta, Self>,
        data: DriverValue<D, [Fp; N]>,
        _: DriverValue<D, ()>,
        _: DriverValue<D, ()>,
    ) -> Result<(
        (
            Encoded<'dr, D, (), H>,
            Encoded<'dr, D, (), H>,
            Encoded<'dr, D, Self, H>,
        ),
        DriverValue<D, [Fp; N]>,
        DriverValue<D, ()>,
    )>
    where
        Self: 'dr,
    {
        let output = Self::encode(
            dr,
            &mut Standard::new(),
            data.as_ref().map(|values| *values),
        )?;
        Ok((
            (
                Encoded::from_gadget(()),
                Encoded::from_gadget(()),
                Encoded::from_gadget(output),
            ),
            data,
            D::unit(),
        ))
    }
}

fn run<const H: usize, const N: usize>() -> Result<()> {
    let start = std::time::Instant::now();
    let app = ApplicationBuilder::<Pasta, WalletRank, H>::new()
        .register(Payload::<N>)?
        .finalize(ragu_pcd::pasta::baked())?;
    let (native, nested) = app.fold_intervals();
    println!(
        "width {H}, cold application setup {:?}, native {native:?}, nested {nested:?}",
        start.elapsed()
    );
    let mut rng = StdRng::seed_from_u64(41);
    let data = core::array::from_fn(|i| Fp::from(1 + i as u64));
    let (leaf, ()) = app.seed(&mut rng, Payload::<N>, data)?;
    let parent = app.rerandomize(leaf, &mut rng)?;
    assert_eq!(parent.data(), &data);
    assert!(app.verify_uncompressed(&parent, &mut rng)?);
    assert!(app.verify_compressed(&app.compress(&parent, &mut rng)?)?);
    Ok(())
}

#[test]
fn four_wire_header() -> Result<()> {
    run::<4, 2>()
}

#[test]
fn eleven_payload_elements_in_fifty_wires() -> Result<()> {
    run::<50, 11>()
}
