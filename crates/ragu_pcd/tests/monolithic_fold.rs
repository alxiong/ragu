//! Cuts of a single fold source at the same recursive dimensions.
use ragu_circuits::polynomials::WalletRank;
use ragu_core::{Result, pasta::Pasta};

/// Both cuts start from the same logical inputs and the same source shape.
#[test]
fn two_cuts_of_the_monolithic_fold() -> Result<()> {
    for counts in [[16, 15], [17, 16]] {
        let reports = ragu_pcd::profile::paging::monolithic_fold_census::<
            Pasta,
            WalletRank,
            19,
            512,
        >(ragu_pcd::pasta::baked(), 3, counts)?;
        let nested = &reports[1].pages;
        let short =
            <ragu_pcd::profile::Standard as ragu_pcd::profile::Profile>::NESTED_PREFIX_PAGES;
        let full = nested.last().unwrap().reserved_gates;
        assert!(
            nested[..short]
                .iter()
                .all(|page| page.reserved_gates < full)
        );
        assert!(
            nested[short..]
                .iter()
                .all(|page| page.reserved_gates == full)
        );
        for (report, count) in reports.iter().zip(counts) {
            assert_eq!(report.pages.len(), count);
            assert!(report.slots > 0);
            println!(
                "{} gates, {count} registered pages, {} carries",
                report.num_gates, report.slots
            );
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Monolithic;
impl ragu_pcd::profile::Profile for Monolithic {
    type Context<'params, Base, R, B>
        = ()
    where
        Base: ragu_pcd::ipa::IpaCycle
            + ragu_pcd::profile::ProfiledCycle<Profile = ragu_pcd::profile::Standard>,
        R: ragu_circuits::polynomials::Rank,
        B: ragu_pcd::SelectableBackend;
    const NAME: &'static str = "monolithic-wallet";
    const NATIVE_EXTENSION: usize = 0;
    const NESTED_EXTENSION: usize = 0;
    const FOLD_PAGES: Option<[usize; 2]> = Some([16, 15]);
}

#[test]
fn recursive_monolithic_proof() -> Result<()> {
    use ragu_core::{Cycle, pasta::Fp};
    use ragu_pcd::{ApplicationBuilder, profile::Profiled};
    use ragu_testing::pcd::nontrivial::WitnessLeaf;
    use rand::{SeedableRng, rngs::StdRng};
    type C = Profiled<Pasta, Monolithic>;
    let params = ragu_pcd::pasta::baked();
    let leaf = || WitnessLeaf::<C> {
        poseidon_params: C::circuit_poseidon(params),
    };
    let app = ApplicationBuilder::<C, WalletRank, 4>::new()
        .register(leaf())?
        .finalize(params)?;
    assert_eq!(
        app.monolithic_fold_reports()
            .unwrap()
            .map(|r| r.pages.len()),
        [16, 15]
    );
    let mut rng = StdRng::seed_from_u64(83);
    let (seed, _) = app.seed(&mut rng, leaf(), Fp::from(13))?;
    assert!(app.verify_uncompressed(&seed, &mut rng)?);
    let parent = app.rerandomize(seed, &mut rng)?;
    assert!(app.verify_uncompressed(&parent, &mut rng)?);
    assert!(app.verify_compressed(&app.compress(&parent, &mut rng)?)?);
    Ok(())
}

#[test]
#[ignore = "search both wallet and aggregator cuts at width 19"]
fn monolithic_cost() -> Result<()> {
    use ragu_pcd::profile::{Aggregator, Profiled, ProfiledCycle};
    fn size<C: ProfiledCycle>(params: &C::Params, counts: [usize; 2]) -> Result<()> {
        for (side, report) in
            ["native", "nested"]
                .into_iter()
                .zip(ragu_pcd::profile::paging::size_monolithic_fold::<
                    C,
                    WalletRank,
                    19,
                >(params, 3, counts, true)?)
        {
            println!(
                "{side} proposed {:?}, fewest {:?}",
                report.pages.as_ref().map(|(_, p)| (p.pages.len(), p.slots)),
                report.fewest
            );
            assert!(report.fewest.is_some());
        }
        Ok(())
    }
    use ragu_pcd::profile::Profile;
    size::<Pasta>(
        ragu_pcd::pasta::baked(),
        ragu_pcd::profile::Standard::FOLD_PAGES.unwrap(),
    )?;
    size::<Profiled<Pasta, Aggregator<19>>>(
        ragu_pcd::pasta::baked_aggregator(),
        Aggregator::<19>::FOLD_PAGES.unwrap(),
    )
}
