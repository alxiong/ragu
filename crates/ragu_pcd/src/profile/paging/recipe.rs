//! Encoding and replay for explicitly pinned custom fold recipes.

use alloc::vec::Vec;

use ragu_circuits::{paging::composition::Interval, polynomials::Rank};
use ragu_core::{Error, Result};

use super::Target;
use crate::profile::{Profile, ProfiledCycle};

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
        }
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
        let end = u32::from_le_bytes([a, b, c, d]);
        Ok(Interval {
            end,
            terminal: u16::from_le_bytes([e, f]),
        })
    }
}
