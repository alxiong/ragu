//! Register each requested width at its recursive shape, then carry a header
//! through a parent and both terminal verification paths.

use ragu_circuits::polynomials::{AggregatorRank, Rank, WalletRank};
use ragu_core::{
    Result,
    drivers::{Driver, DriverValue},
    gadgets::{Bound, Kind},
    maybe::Maybe,
    pasta::{Fp, Pasta},
};
use ragu_pcd::{
    ApplicationBuilder, SelectableBackend,
    header::{Header, Padding, Suffix},
    ipa::IpaCycle,
    profile::{Aggregator, Decompression, Profile, Profiled, ProfiledCycle, Standard as Wallet},
    step::{Encoded, Index, Oracles, Step},
};
use ragu_primitives::{
    Element,
    allocator::{Allocator, Standard},
    vec::{ConstLen, FixedVec},
};
use rand::{SeedableRng, rngs::StdRng};

struct Payload<const N: usize, const SLOT: usize = 0>;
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
impl<C: ProfiledCycle<CircuitField = Fp>, const N: usize, const SLOT: usize> Step<C>
    for Payload<N, SLOT>
{
    const INDEX: Index = Index::new(SLOT);
    type Witness<'source> = [Fp; N];
    type Aux<'source> = ();
    type Left = ();
    type Right = ();
    type Output = Payload<N>;
    fn witness<'dr, 'source: 'dr, D: Driver<'dr, F = Fp>, const H: usize>(
        &self,
        dr: &mut D,
        _: &mut Oracles<'_, 'dr, D, C, Self>,
        data: DriverValue<D, [Fp; N]>,
        _: DriverValue<D, ()>,
        _: DriverValue<D, ()>,
    ) -> Result<(
        (
            Encoded<'dr, D, (), H>,
            Encoded<'dr, D, (), H>,
            Encoded<'dr, D, Self::Output, H>,
        ),
        DriverValue<D, [Fp; N]>,
        DriverValue<D, ()>,
    )>
    where
        Self: 'dr,
    {
        let output = Payload::<N>::encode(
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

fn report_pages(
    profile: &str,
    sides: [Vec<&ragu_circuits::paging::composition::PageAssignment>; 2],
    counts: [usize; 2],
) {
    for ((side, pages), expected) in ["native", "nested"].into_iter().zip(sides).zip(counts) {
        assert_eq!(pages.len(), expected);
        let costs: Vec<_> = pages.iter().map(|p| (p.gates, p.rows)).collect();
        println!("{profile} {side} (gates,rows) {costs:?}");
    }
}

fn run<const H: usize, const N: usize>() -> Result<()> {
    let start = std::time::Instant::now();
    let app = ApplicationBuilder::<Pasta, WalletRank, H>::new()
        .register(Payload::<N>)?
        .register(Payload::<N, 1>)?
        .register(Payload::<N, 2>)?
        .finalize(ragu_pcd::pasta::baked_aggregator())?;
    let (native, nested) = app.fold_intervals();
    report_pages(
        "Standard",
        app.fold_page_assignments(),
        [native.len(), nested.len()],
    );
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
    let compressed = app.compress(&parent, &mut rng)?;
    assert!(app.verify_compressed(&compressed)?);
    let wallet_bytes = compressed
        .proof()
        .to_bytes()
        .expect("encode Standard proof")
        .len();
    println!(
        "Standard width {H}: {} native and {} nested Fuse pages, {wallet_bytes} compressed bytes",
        native.len(),
        nested.len()
    );

    let census = |pages| {
        ragu_pcd::profile::paging::fold_census_with_sources::<
            Profiled<Pasta, Aggregator<H>>,
            AggregatorRank,
            H,
        >(
            ragu_pcd::pasta::baked_aggregator(),
            app.native_registry(),
            app.nested_registry(),
            pages,
        )
    };
    let (candidate_native, candidate_nested) = census(None)?;
    let load = std::time::Instant::now();
    census(Some((&candidate_native, &candidate_nested)))?;
    println!(
        "aggregator width {H} fold registration {:?}",
        load.elapsed()
    );
    let context = Decompression::new(app, &mut rng)?;
    let aggregator = ApplicationBuilder::<Profiled<Pasta, Aggregator<H>>, AggregatorRank, H>::new()
        .register(Payload::<N>)?
        .register(Payload::<N, 1>)?
        .register(Payload::<N, 2>)?
        .finalize_with(ragu_pcd::pasta::baked_aggregator(), context)?;
    let (native, nested) = aggregator.fold_intervals();
    report_pages(
        "Aggregator",
        aggregator.fold_page_assignments(),
        [native.len(), nested.len()],
    );
    assert_eq!(native, candidate_native);
    assert_eq!(nested, candidate_nested);
    println!("aggregator width {H}, native {native:?}, nested {nested:?}");
    let node = aggregator.decompress(&mut rng, &compressed)?;
    assert_eq!(node.data(), &data);
    assert!(aggregator.verify_uncompressed(&node, &mut rng)?);
    let proof = aggregator.compress(&node, &mut rng)?;
    assert!(aggregator.verify_compressed(&proof)?);
    let bytes = proof
        .proof()
        .to_bytes()
        .expect("encode Aggregator proof")
        .len();
    println!(
        "Aggregator width {H}: {} native and {} nested Fuse pages, {bytes} compressed bytes",
        native.len(),
        nested.len()
    );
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

#[test]
#[ignore = "measure the end-to-end width-19 benchmark"]
fn benchmark_width_19() -> Result<()> {
    run::<19, 2>()
}

/// An adjacent cut with seven complete point scalings per walk page. Using
/// its own profile makes the recursive shape solver include its extra pages
/// in both batches, stage reservations and quotient degrees.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Walk<const N: usize>;
type Seven = Walk<7>;
impl<const N: usize> Profile for Walk<N> {
    const NAME: &'static str = match N {
        7 => "fold-census-seven",
        9 => "fold-census-nine",
        _ => "fold-census-long-walk",
    };
    const NATIVE_EXTENSION: usize = 0;
    const NESTED_EXTENSION: usize = 0;
    // Seven replays the previous source-sized custom recipe. Longer walks
    // use the production scalar partition.
    const NATIVE_FOLD_ENDS: &'static [u8] = if N == 7 {
        &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    } else {
        Wallet::NATIVE_FOLD_ENDS
    };
    const NESTED_FOLD_ENDS: &'static [u8] = if N == 7 {
        &[1, 2]
    } else {
        Wallet::NESTED_FOLD_ENDS
    };
    // Move one full generator multiplication through the old third/fourth
    // binder boundary. The child still exports the same full point.
    const CHALLENGE_PREFIXES: [u8; 3] = [2, 4, 7];
    const NATIVE_ENDOSCALINGS_PER_STEP: usize = N;
    const NESTED_ENDOSCALINGS_PER_STEP: usize = N;
    fn fold_recipe<Base: ragu_core::Cycle, R: Rank>(
        native: Option<(usize, u32)>,
    ) -> Option<ragu_pcd::profile::paging::recipe::Recipe> {
        use ragu_pcd::profile::paging::{
            Target::*,
            recipe::{Entry, Parent, ROOT, Recipe, VERSION, pages, tree},
        };
        if N != 7 || native.is_some() || R::RANK != WalletRank::RANK {
            return None;
        }
        const STAGES: &[Parent] = &tree(
            0,
            [
                (15, ROOT),
                (18, 15),
                (16, 18),
                (17, 16),
                (19, 17),
                (20, 19),
                (21, 20),
                (22, 21),
                (23, 22),
                (24, 23),
                (25, 24),
                (26, 25),
            ],
        );
        const PAGES: &[Entry] = &pages([
            (9182, 16, Unit),
            (18364, 16, Unit),
            (27546, 16, Unit),
            (36728, 16, Unit),
            (45910, 16, Unit),
            (55092, 16, Unit),
            (64274, 16, Unit),
            (73456, 16, Unit),
            (82638, 16, Unit),
            (91820, 16, Unit),
            (101002, 16, Unit),
            (110184, 16, Unit),
            (116744, 16, Unit),
            (120153, 26, Unified),
            (122016, 26, NestedEvaluations),
        ]);
        Some(Recipe::from_tables(VERSION, STAGES, PAGES))
    }
    type Context<'params, Base, R, B>
        = ()
    where
        Base: IpaCycle + ProfiledCycle<Profile = Wallet>,
        R: Rank,
        B: SelectableBackend;
}

#[test]
#[ignore = "offline cut census at two recursive shapes"]
fn compare_walk_cuts() -> Result<()> {
    fn register<C: ProfiledCycle<Params = ragu_core::pasta::PastaParams>, const H: usize>()
    -> Result<(usize, usize)> {
        let now = std::time::Instant::now();
        let (native, nested) =
            ragu_pcd::profile::paging::fold_census::<C, WalletRank, H>(ragu_pcd::pasta::baked())?;
        let recorded = now.elapsed();
        let load = std::time::Instant::now();
        ragu_pcd::profile::paging::check_fold_cut::<C, WalletRank, H>(
            ragu_pcd::pasta::baked(),
            &native,
            &nested,
        )?;
        println!(
            "{} width {H} candidate recording {recorded:?}, fold registration {:?}\n{}",
            C::Profile::NAME,
            load.elapsed(),
            ragu_pcd::profile::paging::format_fold_recipe::<C::Profile>(&native, &nested)?
        );
        let mut changed = native.clone();
        changed[0].terminal = u16::MAX;
        assert!(
            ragu_pcd::profile::paging::check_fold_cut::<C, WalletRank, H>(
                ragu_pcd::pasta::baked(),
                &changed,
                &nested
            )
            .is_err()
        );
        Ok((native.len(), nested.len()))
    }
    macro_rules! compare {
        ($h:literal) => {{
            let first = register::<Pasta, $h>()?;
            let neighbor = register::<Profiled<Pasta, Seven>, $h>()?;
            assert!(first.0 + first.1 < neighbor.0 + neighbor.1);
        }};
    }
    compare!(4);
    compare!(50);
    type Neighbor = Profiled<Pasta, Seven>;
    let app = ApplicationBuilder::<Neighbor, WalletRank, 4>::new()
        .register(Payload::<2>)?
        .finalize(ragu_pcd::pasta::baked())?;
    let mut rng = StdRng::seed_from_u64(73);
    let (leaf, ()) = app.seed(&mut rng, Payload::<2>, [Fp::from(1), Fp::from(2)])?;
    let parent = app.rerandomize(leaf, &mut rng)?;
    assert!(app.verify_uncompressed(&parent, &mut rng)?);
    assert!(app.verify_compressed(&app.compress(&parent, &mut rng)?)?);
    Ok(())
}

/// Count physical circuits inserted into a clean registry on each side. This
/// profile supplies the recursive dimensions for this search.
#[test]
#[ignore = "offline whole-fold page search"]
fn packed_fold_registry() -> Result<()> {
    fn measure<C: ProfiledCycle<Params = ragu_core::pasta::PastaParams>>(
        params: &C::Params,
    ) -> Result<()> {
        let (native, nested) =
            ragu_pcd::profile::paging::pack_fold::<C, WalletRank, 19>(params, 3)?;
        let groups = |pages: &[ragu_circuits::paging::composition::PageAssignment]| {
            pages
                .iter()
                .filter(|page| page.sections.len() > 1)
                .map(|page| page.sections.clone())
                .collect::<Vec<_>>()
        };
        println!(
            "{} physical native {}, nested {}, merged native {:?}, nested {:?}",
            C::Profile::NAME,
            native.len(),
            nested.len(),
            groups(&native),
            groups(&nested)
        );
        for side in [&native, &nested] {
            assert_eq!(side[0].sections.start, 0);
            assert!(
                side.windows(2)
                    .all(|w| w[0].sections.end == w[1].sections.start)
            );
        }
        assert!(native.iter().any(|page| page.sections.len() > 1));
        Ok(())
    }
    measure::<Pasta>(ragu_pcd::pasta::baked())?;
    measure::<Profiled<Pasta, Aggregator<19>>>(ragu_pcd::pasta::baked_aggregator())
}

#[test]
#[ignore = "check the widest supported decompression header"]
fn widest_fold_registry() -> Result<()> {
    let params = ragu_pcd::pasta::baked();
    let (native, _) = ragu_pcd::profile::paging::pack_fold::<Pasta, WalletRank, 195>(params, 3)?;
    println!(
        "width 195 native {:?}",
        native
            .iter()
            .map(|p| p.sections.clone())
            .collect::<Vec<_>>()
    );
    ragu_pcd::profile::paging::fold_census::<Pasta, WalletRank, 195>(params)?;
    Ok(())
}

#[test]
#[ignore = "price the next walk length at its own recursive dimensions"]
fn nine_walk_budget() -> Result<()> {
    // The points fork has the same reservations at both header widths.
    // Test the next longer interval at its own recursive walk dimensions.
    type Nine = Profiled<Pasta, Walk<9>>;
    let native = ragu_pcd::profile::paging::native_walk_census::<Nine, WalletRank>()?;
    let nested = ragu_pcd::profile::paging::nested_walk_census::<Nine, WalletRank>()?;
    let (ng, nr) = (native[0].gates, native[0].constraints);
    let (sg, sr) = (nested[0].gates, nested[0].constraints);
    println!("nine endoscalings: native {ng} gates and {nr} rows, nested {sg} gates and {sr} rows");
    assert!(ng.max(sg) > WalletRank::blind_gate() || nr.max(sr) >= WalletRank::num_coeffs());
    Ok(())
}

/// Measure the ten-scaling candidate at its recursive shape. The own-gate
/// count is what remains even if every ancestor reservation could be removed.
#[test]
#[ignore = "measure the arithmetic floor for ten complete walk updates"]
fn ten_walk_budget() -> Result<()> {
    type Ten = Profiled<Pasta, Walk<10>>;
    let limit = WalletRank::blind_gate();
    for steps in [
        ragu_pcd::profile::paging::native_walk_census::<Ten, WalletRank>()?,
        ragu_pcd::profile::paging::nested_walk_census::<Ten, WalletRank>()?,
    ] {
        // The first two steps are full. The last step can be shorter.
        let first = &steps[0];
        assert_eq!(first.own, steps[1].own);
        let reserved: usize = first.stages.iter().map(|span| span.len()).sum();
        assert_eq!(first.gates, 1 + reserved + first.own);
        println!(
            "{}: {} own + {reserved} stage + 1 system = {} gates, {} rows, limit {limit}",
            first.name, first.own, first.gates, first.constraints
        );
    }
    Ok(())
}
