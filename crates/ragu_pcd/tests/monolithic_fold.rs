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
