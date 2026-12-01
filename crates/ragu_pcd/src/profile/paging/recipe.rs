//! Source-order recipes for the Standard and Aggregator Pasta folds. The input banks
//! and their parent links are the typed stage declarations at registration.
//! Each page encodes an exclusive atom end (four bytes), a terminal commitment
//! (two) and a public target (one). Both sides use the canonical input slots
//! directly, without carry or host-override entries.

use alloc::vec::Vec;
use core::any::TypeId;

use ragu_circuits::{
    paging::composition::Interval,
    polynomials::{Rank, WalletRank},
};
use ragu_core::{Cycle, Error, Result, pasta::Pasta};

use super::{Target, native};
use crate::profile::{Aggregator, Profile, ProfiledCycle, Standard};

// Pack the values at compile time. The census reports these bytes, independent
// of the host ABI and the padding Rust would give the source tuples.
/// Encoded page end, terminal stage role and public target.
pub type Entry = [u8; 7];
/// Encoded stage role and parent role.
pub type Parent = [u8; 4];
/// Parent role for a root stage in the packed table.
pub const ROOT: u16 = u16::MAX;
/// Version of the packed fold recipe.
pub const VERSION: u16 = 1;
const _: () = assert!(VERSION == ragu_circuits::paging::regular::VERSION);

/// Pack the source atom end, terminal and public target of each page.
pub const fn pages<const N: usize>(rows: [(u32, u16, Target); N]) -> [Entry; N] {
    let mut entries = [[0; 7]; N];
    let mut i = 0;
    while i < N {
        let (end, terminal, target) = rows[i];
        let [a, b, c, d] = end.to_le_bytes();
        let [e, f] = terminal.to_le_bytes();
        entries[i] = [a, b, c, d, e, f, target as u8];
        i += 1;
    }
    entries
}

/// Pack stage roles and parents, in parent-first order. The optional offset
/// translates the roles when the profile has more circuit slots.
///
/// # Panics
/// A translated role must fit in the two-byte encoding.
pub const fn tree<const N: usize>(offset: u16, rows: [(u16, u16); N]) -> [Parent; N] {
    let mut entries = [[0; 4]; N];
    let mut i = 0;
    while i < N {
        let (id, parent) = rows[i];
        let [a, b] = (id + offset).to_le_bytes();
        let [c, d] = if parent == ROOT {
            ROOT
        } else {
            parent + offset
        }
        .to_le_bytes();
        entries[i] = [a, b, c, d];
        i += 1;
    }
    entries
}

use Target::{Header, NativeEvaluations, NestedEvaluations, Unified, Unit, WalkBinding};

const NATIVE_4: &[Entry] = &pages([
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
]);

const NATIVE_50: &[Entry] = &pages([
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
]);

const NESTED: &[Entry] = &pages([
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
]);

const AGG_NATIVE_4: &[Entry] = &pages([
    (441, 49, Header),
    (561, 49, Unified),
    (4882, 48, Unified),
    (13073, 51, NativeEvaluations),
    (13212, 51, Unified),
    (13366, 51, Unified),
    (13520, 51, Unified),
    (13713, 51, Unified),
    (13887, 47, Unified),
    (17513, 57, WalkBinding),
    (28006, 57, Unit),
    (38499, 57, Unit),
    (48992, 57, Unit),
    (59485, 57, Unit),
    (69978, 57, Unit),
    (80471, 57, Unit),
    (90964, 57, Unit),
    (101457, 57, Unit),
    (111950, 57, Unit),
    (122443, 57, Unit),
    (132936, 57, Unit),
    (143429, 57, Unit),
    (153922, 57, Unit),
    (164415, 57, Unit),
    (174908, 57, Unit),
    (185401, 57, Unit),
    (195894, 57, Unit),
    (206387, 57, Unit),
    (216880, 57, Unit),
    (227373, 57, Unit),
    (237866, 57, Unit),
    (248359, 57, Unit),
    (258852, 57, Unit),
    (269345, 57, Unit),
    (279838, 57, Unit),
    (290331, 57, Unit),
    (300824, 57, Unit),
    (311317, 57, Unit),
    (321810, 57, Unit),
    (332303, 57, Unit),
    (342796, 57, Unit),
    (353289, 57, Unit),
    (363782, 57, Unit),
    (374275, 57, Unit),
    (384768, 57, Unit),
    (395261, 57, Unit),
    (405754, 57, Unit),
]);

const AGG_NATIVE_50: &[Entry] = &pages([
    (717, 49, Header),
    (837, 49, Unified),
    (6308, 48, Unified),
    (14499, 51, NativeEvaluations),
    (14638, 51, Unified),
    (14792, 51, Unified),
    (14946, 51, Unified),
    (15139, 51, Unified),
    (15313, 47, Unified),
    (18939, 57, WalkBinding),
    (29432, 57, Unit),
    (39925, 57, Unit),
    (50418, 57, Unit),
    (60911, 57, Unit),
    (71404, 57, Unit),
    (81897, 57, Unit),
    (92390, 57, Unit),
    (102883, 57, Unit),
    (113376, 57, Unit),
    (123869, 57, Unit),
    (134362, 57, Unit),
    (144855, 57, Unit),
    (155348, 57, Unit),
    (165841, 57, Unit),
    (176334, 57, Unit),
    (186827, 57, Unit),
    (197320, 57, Unit),
    (207813, 57, Unit),
    (218306, 57, Unit),
    (228799, 57, Unit),
    (239292, 57, Unit),
    (249785, 57, Unit),
    (260278, 57, Unit),
    (270771, 57, Unit),
    (281264, 57, Unit),
    (291757, 57, Unit),
    (302250, 57, Unit),
    (312743, 57, Unit),
    (323236, 57, Unit),
    (333729, 57, Unit),
    (344222, 57, Unit),
    (354715, 57, Unit),
    (365208, 57, Unit),
    (375701, 57, Unit),
    (386194, 57, Unit),
    (396687, 57, Unit),
    (407180, 57, Unit),
]);

const AGG_NESTED: &[Entry] = &pages([
    (10493, 43, Unit),
    (20986, 43, Unit),
    (31479, 43, Unit),
    (41972, 43, Unit),
    (52465, 43, Unit),
    (62958, 43, Unit),
    (73451, 43, Unit),
    (83944, 43, Unit),
    (94437, 43, Unit),
    (104930, 43, Unit),
    (115423, 43, Unit),
    (125916, 43, Unit),
    (136409, 43, Unit),
    (146902, 43, Unit),
    (157395, 43, Unit),
    (167888, 43, Unit),
    (178381, 43, Unit),
    (188874, 43, Unit),
    (199367, 43, Unit),
    (209860, 43, Unit),
    (220353, 43, Unit),
    (230846, 43, Unit),
    (241339, 43, Unit),
    (251832, 43, Unit),
    (262325, 43, Unit),
    (272818, 43, Unit),
    (283311, 43, Unit),
    (293804, 43, Unit),
    (304297, 43, Unit),
    (314790, 43, Unit),
    (325283, 43, Unit),
    (335776, 43, Unit),
    (346269, 43, Unit),
    (356762, 43, Unit),
    (367255, 43, Unit),
    (377748, 43, Unit),
    (388241, 43, Unit),
    (398734, 43, Unit),
    (409227, 43, Unit),
    (417098, 43, Unit),
    (425660, 53, Unified),
    (432172, 53, NestedEvaluations),
]);

// Capacity and slot order are fixed by the protocol types. Every input run
// covers its complete canonical bank, so its identity and range are implicit.
const NATIVE_PARENTS: [(u16, u16); 11] = [
    (24, ROOT),
    (19, 24),
    (21, 19),
    (20, 21),
    (22, 19),
    (23, 22),
    (25, 24),
    (26, 25),
    (27, 26),
    (28, 27),
    (29, 28),
];
const NESTED_PARENTS: [(u16, u16); 12] = [
    (13, ROOT),
    (16, 13),
    (14, 16),
    (15, 14),
    (17, 15),
    (18, 17),
    (19, 18),
    (20, 19),
    (21, 20),
    (22, 21),
    (23, 22),
    (24, 23),
];

const NATIVE_TREE: &[Parent] = &tree(0, NATIVE_PARENTS);

const AGG_NATIVE_TREE: &[Parent] = &tree(28, NATIVE_PARENTS);

const NESTED_TREE: &[Parent] = &tree(0, NESTED_PARENTS);

const AGG_NESTED_TREE: &[Parent] = &tree(29, NESTED_PARENTS);

/// Where to obtain the page ends for one registry build. An offline recording
/// must be able to regenerate a stale table without first accepting that table.
pub(crate) enum Selection {
    Profile,
    #[cfg(feature = "test-utils")]
    Record,
    #[cfg(feature = "test-utils")]
    Candidate(Vec<Interval>),
}

pub(super) enum Layout {
    Source,
    Packed(Recipe),
    #[cfg(feature = "test-utils")]
    Candidate(Vec<Interval>),
}

impl Layout {
    pub(super) fn select<C: ProfiledCycle, R: Rank>(
        selection: Selection,
        shape: Option<(usize, u32)>,
    ) -> Self {
        match selection {
            Selection::Profile => {
                C::Profile::fold_recipe::<C::Base, R>(shape).map_or(Self::Source, Self::Packed)
            }
            #[cfg(feature = "test-utils")]
            Selection::Record => Self::Source,
            #[cfg(feature = "test-utils")]
            Selection::Candidate(cuts) => Self::Candidate(cuts),
        }
    }

    pub(super) fn page(&self, index: usize, target: Target) -> Result<Option<Interval>> {
        match self {
            Self::Source => Ok(None),
            Self::Packed(recipe) => recipe.page(index, target).map(Some),
            #[cfg(feature = "test-utils")]
            Self::Candidate(cuts) => cuts
                .get(index)
                .copied()
                .map(Some)
                .ok_or_else(|| Error::Initialization("candidate omits a fold page".into())),
        }
    }

    pub(super) fn len(&self) -> Option<usize> {
        match self {
            Self::Source => None,
            Self::Packed(recipe) => Some(recipe.entries.len()),
            #[cfg(feature = "test-utils")]
            Self::Candidate(cuts) => Some(cuts.len()),
        }
    }
}

/// Pinned regular fold layout for one side of a concrete profile. Stage
/// capacities and canonical inputs are checked against the registered types.
pub struct Recipe {
    pub(super) version: u16,
    entries: &'static [Entry],
    tree: &'static [Parent],
    domain_atoms: i64,
}

impl Recipe {
    /// Use an offline census's packed stage and page tables. The loader checks
    /// the version, parent links, exclusive ends, budgets and public targets.
    pub const fn from_tables(
        version: u16,
        tree: &'static [Parent],
        entries: &'static [Entry],
    ) -> Self {
        Self {
            version,
            tree,
            entries,
            domain_atoms: 0,
        }
    }

    pub(crate) fn built_in<C: Cycle, R: Rank, P: Profile>(
        shape: Option<(usize, u32)>,
    ) -> Option<Self> {
        if TypeId::of::<C>() != TypeId::of::<Pasta>() || R::RANK != WalletRank::RANK {
            return None;
        }
        let profile = TypeId::of::<P>();
        let standard = profile == TypeId::of::<Standard>();
        let agg4 = profile == TypeId::of::<Aggregator<4>>();
        let agg50 = profile == TypeId::of::<Aggregator<50>>();
        let (entries, tree, domain_atoms) = match shape {
            None if standard => (NESTED, NESTED_TREE, 0),
            None if agg4 || agg50 => (AGG_NESTED, AGG_NESTED_TREE, 0),
            Some((width, domain)) => {
                let entries = match width {
                    4 if standard => NATIVE_4,
                    50 if standard => NATIVE_50,
                    4 if agg4 => AGG_NATIVE_4,
                    50 if agg50 => AGG_NATIVE_50,
                    _ => return None,
                };
                // Hashes1 uses one gate and two rows per circuit-ID squaring.
                let reference = native::total_circuit_counts::<P>(1).1;
                let offset = 3 * (i64::from(domain) - i64::from(reference));
                let parents = if standard {
                    NATIVE_TREE
                } else {
                    AGG_NATIVE_TREE
                };
                (entries, parents, offset)
            }
            _ => return None,
        };
        Some(Self {
            version: VERSION,
            entries,
            tree,
            domain_atoms,
        })
    }

    pub(super) fn parents(&self) -> Vec<(u16, Option<u16>)> {
        self.tree
            .iter()
            .map(|&[a, b, c, d]| {
                let parent = u16::from_le_bytes([c, d]);
                (
                    u16::from_le_bytes([a, b]),
                    (parent != ROOT).then_some(parent),
                )
            })
            .collect()
    }

    pub(super) fn page(&self, index: usize, target: Target) -> Result<Interval> {
        let &[a, b, c, d, e, f, expected] = self
            .entries
            .get(index)
            .ok_or_else(|| Error::Initialization("fold has more pages than its recipe".into()))?;
        if target as u8 != expected {
            return Err(Error::Initialization(
                "fold page has the wrong public target".into(),
            ));
        }
        let end = u32::try_from(i64::from(u32::from_le_bytes([a, b, c, d])) + self.domain_atoms)
            .map_err(|_| Error::Initialization("fold page end exceeds the recipe format".into()))?;
        Ok(Interval {
            end,
            terminal: u16::from_le_bytes([e, f]),
        })
    }
}
