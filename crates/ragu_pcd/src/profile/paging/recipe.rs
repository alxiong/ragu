//! Source-order recipes for the wallet rank and Pasta fold. The input banks
//! and their parent links are the typed stage declarations at registration.
//! Each page encodes an exclusive atom end (four bytes), a terminal commitment
//! (two) and a public target (one). Both sides use the canonical input slots
//! directly, without carry or host-override entries.

use core::any::TypeId;

use ragu_circuits::{
    paging::composition::Interval,
    polynomials::{Rank, WalletRank},
};
use ragu_core::{Error, Result, pasta::Pasta};

use super::{Target, native};
use crate::profile::{ProfiledCycle, Standard};

type Entry = (u32, u16, Target);

use Target::{Header, NativeEvaluations, NestedEvaluations, Unified, Unit, WalkBinding};

const NATIVE_4: &[Entry] = &[
    (429, 21, Header),
    (549, 21, Unified),
    (1756, 20, Unified),
    (4378, 23, NativeEvaluations),
    (4517, 23, Unified),
    (4671, 23, Unified),
    (4825, 23, Unified),
    (5018, 23, Unified),
    (5192, 19, Unified),
    (6518, 29, WalkBinding),
    (17011, 29, Unit),
    (27504, 29, Unit),
    (37997, 29, Unit),
    (48490, 29, Unit),
    (58983, 29, Unit),
    (69476, 29, Unit),
    (79969, 29, Unit),
    (90462, 29, Unit),
    (94400, 29, Unit),
];

const NATIVE_50: &[Entry] = &[
    (705, 21, Header),
    (825, 21, Unified),
    (2630, 20, Unified),
    (5252, 23, NativeEvaluations),
    (5391, 23, Unified),
    (5545, 23, Unified),
    (5699, 23, Unified),
    (5892, 23, Unified),
    (6066, 19, Unified),
    (7392, 29, WalkBinding),
    (17885, 29, Unit),
    (28378, 29, Unit),
    (38871, 29, Unit),
    (49364, 29, Unit),
    (59857, 29, Unit),
    (70350, 29, Unit),
    (80843, 29, Unit),
    (91336, 29, Unit),
    (95274, 29, Unit),
];

const NESTED: &[Entry] = &[
    (10493, 14, Unit),
    (20986, 14, Unit),
    (31479, 14, Unit),
    (41972, 14, Unit),
    (52465, 14, Unit),
    (62958, 14, Unit),
    (73451, 14, Unit),
    (83944, 14, Unit),
    (94437, 14, Unit),
    (104930, 14, Unit),
    (111490, 14, Unit),
    (114831, 24, Unified),
    (116604, 24, NestedEvaluations),
];

// Capacity and slot order are fixed by the protocol types. Every input run
// covers its complete canonical bank, so its identity and range are implicit.
type Parent = (u16, Option<u16>);
const NATIVE_TREE: &[Parent] = &[
    (24, None),
    (19, Some(24)),
    (21, Some(19)),
    (20, Some(21)),
    (22, Some(19)),
    (23, Some(22)),
    (25, Some(24)),
    (26, Some(25)),
    (27, Some(26)),
    (28, Some(27)),
    (29, Some(28)),
];
const NESTED_TREE: &[Parent] = &[
    (13, None),
    (16, Some(13)),
    (14, Some(16)),
    (15, Some(14)),
    (17, Some(15)),
    (18, Some(17)),
    (19, Some(18)),
    (20, Some(19)),
    (21, Some(20)),
    (22, Some(21)),
    (23, Some(22)),
    (24, Some(23)),
];
const _: () = assert!(ragu_circuits::paging::regular::VERSION == 1);

pub(super) struct Recipe {
    entries: &'static [Entry],
    pub(super) tree: &'static [Parent],
    domain_atoms: i64,
}

impl Recipe {
    pub(super) fn select<C: ProfiledCycle, R: Rank>(shape: Option<(usize, u32)>) -> Option<Self> {
        if TypeId::of::<C>() != TypeId::of::<Pasta>() || R::RANK != WalletRank::RANK {
            return None;
        }
        let (entries, domain_atoms) = match shape {
            None => (NESTED, 0),
            Some((width, domain)) => {
                let entries = match width {
                    4 => NATIVE_4,
                    50 => NATIVE_50,
                    _ => return None,
                };
                // Hashes1 checks the circuit ID with a gate and two rows per
                // squaring. Every later absolute end includes this prefix.
                let reference = native::total_circuit_counts::<Standard>(1).1;
                (entries, 3 * (i64::from(domain) - i64::from(reference)))
            }
        };
        Some(Self {
            entries,
            tree: if shape.is_some() {
                NATIVE_TREE
            } else {
                NESTED_TREE
            },
            domain_atoms,
        })
    }

    pub(super) fn page(&self, index: usize, target: Target) -> Result<Interval> {
        let &(end, terminal, expected) = self
            .entries
            .get(index)
            .ok_or_else(|| Error::Initialization("fold has more pages than its recipe".into()))?;
        if target != expected {
            return Err(Error::Initialization(
                "fold page has the wrong public target".into(),
            ));
        }
        let end = u32::try_from(i64::from(end) + self.domain_atoms)
            .map_err(|_| Error::Initialization("fold page end exceeds the recipe format".into()))?;
        Ok(Interval { end, terminal })
    }

    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }
}
