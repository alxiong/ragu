//! The glue between a profile's [`PageCounts`] and the fuse.
//!
//! A profile that pages an internal circuit gets, after everything its
//! extension declares and the online batch adds: an extension circuit for
//! each page before the last, each loading one more extension stage, the
//! circuit's carry stage, and that stage's final mask over the pages. The
//! last page takes the circuit's own slot, with the circuit's instance. So
//! the pages' polynomials, commitments and claims are the extension's,
//! which the fuse already carries for any profile; what is left for the
//! fuse is to go through this module where it registers, claims and proves
//! its circuits:
//!
//! - registration ([`Registrar`]): a circuit whole, or its last page in
//!   its slot and the other pages, the carry stage's mask and the pages'
//!   mask in the extension's;
//! - claims: a page loads its circuit's stages beside the carry stage, the
//!   circuit's claim is its last page's, and one mask covers every page's
//!   own polynomial, the circuit's own among them, which is its last
//!   page's;
//! - proving ([`Prover`]): a trace per page, and the carry stage's values
//!   off them.
//!
//! A [`PageCount`] says how many pages an unpaged circuit is cut into, each
//! loading every stage the circuit reserves, and how many values its carry
//! stage holds. Both are the profile's to state: each page is a polynomial
//! of the proof, which the circuits being paged fold and open with the
//! rest, so a count the pager chose where a circuit is registered would
//! change the circuits it had already cut. The numbers come from a census
//! pass (`native_census` and `nested_census`, with the `test-utils`
//! feature), which is run offline when a circuit or the pager changes: it
//! cuts each circuit with fewer pages until it no longer cuts, and reports
//! the fewest that do and the values they carry.
//!
//! Standard and Aggregator record one native and one nested fold. The
//! profile supplies the proof dimensions and carry capacity. Registration
//! chooses routine-preserving cuts over the entire program and checks each
//! physical page against the source. Nested intermediate pages that only
//! read through the bridge preamble may end there. The prover replays the
//! selected programs and the recursive claims load their corresponding stages.
//!
//! A profile may also prove a circuit of its own extension in pages
//! ([`ExtensionPages`]), as the aggregator does each side of its
//! decompression. Nothing is appended for it: the profile's [`Extension`]
//! declares the pages, the circuit's stages and its carry stage among its
//! own entries, each page loading every stage and then the carry stage, so
//! the claims and the masks are the extension's as it declares them. The
//! [`Registrar`] takes the checked pages once for a registry build and
//! registers each at its extension circuit, and the profile's prover
//! traces them by the pages the build kept ([`Plans`]).

use alloc::{boxed::Box, format, string::String, vec, vec::Vec};
use core::ops::Range;

use ragu_circuits::{
    Blind, CircuitExt, MaskObject,
    paging::{
        Carry, Checked, Pageable, Pages, Planned,
        composition::{Compiled, Deferred, Interval, PackedPage, PortLayout, Source},
        regular::{Declaration, StageId},
    },
    polynomials::{Rank, sparse},
    registry::{CircuitIndex, Registry, RegistryBuilder},
    staging::{MultiStage, MultiStageCircuit, Stage},
};
use ragu_core::{
    Error, Result,
    gadgets::{GadgetKind, Kind},
};
use ragu_primitives::{WithSuffix, vec::Len};
use rand::CryptoRng;
use udon::field::Field;

/// Compact recipe types and constructors used by [`Profile::fold_recipe`].
pub mod recipe;
pub(crate) use recipe::Selection;
mod targets;

use super::{Extension, ExtensionRxs, PageCount, PageCounts, Profile, Registration, online};
use crate::internal::{native, nested};

pub(crate) fn stage_id(position: usize) -> Result<StageId> {
    StageId::try_from(position)
        .map_err(|_| Error::Initialization("stage index exceeds the regular recipe format".into()))
}

pub(crate) struct CarrySlots<P: Profile, const SIDE: usize>(core::marker::PhantomData<P>);
impl<P: Profile, const SIDE: usize> Len for CarrySlots<P, SIDE> {
    fn len() -> usize {
        P::FOLD_CARRY[SIDE]
    }
}

/// One of the fuse's internal circuits: which one it is, and what its
/// profile pins for it, as constants of the circuit's type.
///
/// Whether a circuit is paged is then known where the circuit is compiled:
/// a profile that does not page a circuit compiles nothing of the pager
/// for it. And a circuit says which circuit it is, so no caller states it
/// beside the circuit.
pub trait Pinned {
    /// What the circuit's profile pins for it.
    const COUNT: PageCount;

    /// Whether the profile cuts the circuit into more than one page.
    const PAGED: bool = Self::COUNT.num_pages() > 1;

    /// Which of the fuse's internal circuits this one is.
    fn which(&self) -> Circuit;
}

mod pinned {
    use core::marker::PhantomData;

    use ragu_circuits::{paging::Pageable, polynomials::Rank};
    use ragu_primitives::vec::Len;
    use udon::curve::EndomorphismAffine as Affine;

    use super::{Circuit, Pinned};
    use crate::{
        internal::{native::circuits, nested, revdot},
        profile::{PageCount, Profile, ProfiledCycle},
    };

    /// Each internal circuit: its field, its profile, the count the
    /// profile pins for it, which circuit it is, and a name for the length
    /// of its carry stage. The length cannot be a type over the circuit's
    /// own, since a circuit may borrow and a length may not.
    macro_rules! pinned {
        ($(
            impl[$($generics:tt)*] $circuit:ty, over $field:ty, in $profile:ty:
                $count:ident as $carry:ident, |$this:ident| $which:expr;
        )+) => {$(
            /// The values the circuit's carry stage holds under profile
            /// `P`: what its [`PageCount`] states.
            pub struct $carry<P>(PhantomData<fn() -> P>);

            impl<P: Profile> Len for $carry<P> {
                fn len() -> usize {
                    P::PAGE_COUNTS.$count.carry()
                }
            }

            impl<$($generics)*> Pageable<$field, R> for $circuit {
                type Carry = $carry<$profile>;
            }

            impl<$($generics)*> Pinned for $circuit {
                const COUNT: PageCount = <$profile as Profile>::PAGE_COUNTS.$count;

                fn which(&self) -> Circuit {
                    let $this = self;
                    $which
                }
            }
        )+};
    }

    /// A step's or a binder's index, which is small.
    fn index(index: usize) -> u32 {
        u32::try_from(index).expect("an internal circuit's index fits a u32")
    }

    pinned! {
        impl[C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize, FP: revdot::Parameters]
            circuits::hashes_1::Circuit<'_, C, R, HEADER_SIZE, FP>,
            over C::CircuitField, in C::Profile: hashes_1 as Hashes1, |_this| Circuit::Hashes1;
        impl[C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize, FP: revdot::Parameters]
            circuits::hashes_2::Circuit<'_, C, R, HEADER_SIZE, FP>,
            over C::CircuitField, in C::Profile: hashes_2 as Hashes2, |_this| Circuit::Hashes2;
        impl[C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize, FP: revdot::Parameters]
            circuits::collapse::Circuit<C, R, HEADER_SIZE, FP>,
            over C::CircuitField, in C::Profile: collapse as Collapse, |_this| Circuit::Collapse;
        impl[C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize]
            circuits::compute_v::Circuit<C, R, HEADER_SIZE>,
            over C::CircuitField, in C::Profile: compute_v as ComputeV, |_this| Circuit::ComputeV;
        impl[C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize, const K: usize]
            circuits::bind_challenges::Circuit<'_, C, R, HEADER_SIZE, K>,
            over C::CircuitField, in C::Profile: bind_challenges as BindChallenges,
            |_this| Circuit::BindChallenges(index(K));
        impl[C: ProfiledCycle, R: Rank, const HEADER_SIZE: usize]
            circuits::bind_beta::Circuit<'_, C, R, HEADER_SIZE>,
            over C::CircuitField, in C::Profile: bind_beta as BindBeta, |_this| Circuit::BindBeta;
        impl[C: ProfiledCycle, R: Rank]
            circuits::bind_endoscalar::Circuit<C, R>,
            over C::CircuitField, in C::Profile: bind_endoscalar as BindEndoscalar,
            |_this| Circuit::BindEndoscalar;
        impl[C: ProfiledCycle, R: Rank]
            circuits::endoscaling_step::Circuit<C, R>,
            over C::CircuitField, in C::Profile: endoscaling_step as EndoscalingStep,
            |this| Circuit::EndoscalingStep(index(this.step()));
        impl[C: Affine, R: Rank, P: Profile]
            nested::circuits::collapse::Circuit<C, R, P>,
            over C::Base, in P: nested_collapse as NestedCollapse, |_this| Circuit::NestedCollapse;
        impl[C: Affine, R: Rank, P: Profile]
            nested::circuits::compute_v::Circuit<C, R, P>,
            over C::Base, in P: nested_compute_v as NestedComputeV, |_this| Circuit::NestedComputeV;
        impl[C: Affine, R: Rank, P: Profile]
            nested::EndoscalingStep<C, R, P>,
            over C::Base, in P: nested_endoscaling_step as NestedEndoscalingStep,
            |this| Circuit::NestedEndoscalingStep(index(this.step()));
    }
}

/// An internal circuit a profile can page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Circuit {
    /// The native `hashes_1` circuit.
    Hashes1,
    /// The native `hashes_2` circuit.
    Hashes2,
    /// The native `collapse` circuit.
    Collapse,
    /// The native `compute_v` circuit.
    ComputeV,
    /// A native `bind_challenges` circuit.
    BindChallenges(u32),
    /// The native `bind_beta` circuit.
    BindBeta,
    /// The native `bind_endoscalar` circuit.
    BindEndoscalar,
    /// The nested `collapse` circuit.
    NestedCollapse,
    /// The nested `compute_v` circuit.
    NestedComputeV,
    /// A step of the native walk.
    EndoscalingStep(u32),
    /// A step of the nested walk.
    NestedEndoscalingStep(u32),
}

/// Public statement selected for one fold circuit in both generations of
/// recursion and by the terminal decider.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Target {
    /// The side's ordered unified instance.
    Unified,
    /// Unified fields extended with the application header and circuit ID.
    Header,
    /// Unified fields extended with native online evaluations.
    NativeEvaluations,
    /// Unified fields extended with nested online evaluations.
    NestedEvaluations,
    /// Unified fields extended with the walk's online commitment coordinates.
    WalkBinding,
    /// The side's empty statement, with its prescribed native suffix.
    Unit,
}

impl Target {
    pub(crate) fn extra<P: Profile>(self, header: usize) -> usize {
        use online::stages::{
            MeshPresent, Native, Nested, PhaseCoordinatesLen, PolynomialsLen, Present,
        };
        match self {
            Self::Unified | Self::Unit => 0,
            Self::Header => header + 1 + native::online::StepBindingLen::<P>::len(),
            Self::NativeEvaluations => {
                Present::<P, Native, 2>::len()
                    + Present::<P, Nested, 6>::len()
                    + PhaseCoordinatesLen::<P, Nested, 3>::len()
                    + MeshPresent::<P, Native, 4>::len()
                    + 2 * MeshPresent::<P, Nested, 2>::len()
            }
            Self::NestedEvaluations => {
                Present::<P, Nested, 5>::len()
                    + 2 * Present::<P, Native, 3>::len()
                    + 2 * PolynomialsLen::<P, Native>::len()
                    + MeshPresent::<P, Nested, 4>::len()
            }
            Self::WalkBinding => 2 * PolynomialsLen::<P, Nested>::len(),
        }
    }
}

impl Circuit {
    pub(crate) const NATIVE_SCALARS: [Self; 10] = [
        Self::Hashes1,
        Self::Hashes2,
        Self::Collapse,
        Self::ComputeV,
        Self::BindChallenges(0),
        Self::BindChallenges(1),
        Self::BindChallenges(2),
        Self::BindChallenges(3),
        Self::BindBeta,
        Self::BindEndoscalar,
    ];
    const NESTED_SCALARS: [Self; 2] = [Self::NestedCollapse, Self::NestedComputeV];

    pub(crate) fn sources<P: Profile>(self) -> &'static [Self] {
        let (ops, ends): (&[Self], &[u8]) = match self {
            Self::EndoscalingStep(_) | Self::NestedEndoscalingStep(_) => return &[],
            Self::NestedCollapse | Self::NestedComputeV => {
                (&Self::NESTED_SCALARS, P::NESTED_FOLD_ENDS)
            }
            _ => (&Self::NATIVE_SCALARS, P::NATIVE_FOLD_ENDS),
        };
        let index = ops
            .iter()
            .position(|op| *op == self)
            .expect("scalar source");
        let page = ends.partition_point(|&end| usize::from(end) <= index);
        let start = page.checked_sub(1).map_or(0, |i| usize::from(ends[i]));
        &ops[start..usize::from(ends[page])]
    }

    /// Target of the physical interval that contains this operation.
    pub(crate) fn page_target<P: Profile>(self) -> Target {
        if P::FOLD_PAGES.is_some() {
            return match self {
                Self::EndoscalingStep(n) if n as usize + 1 == native::NumSteps::<P>::len() => {
                    Target::NativeEvaluations
                }
                Self::NestedComputeV => Target::NestedEvaluations,
                _ => Target::Unit,
            };
        }
        self.sources::<P>()
            .iter()
            .copied()
            .map(Self::target)
            .max_by_key(|target| (target.extra::<P>(1), *target as u8))
            .unwrap_or_else(|| self.target())
    }

    /// Public encodings consumed and produced by transcript replay, in order.
    fn transcript(self) -> &'static [(usize, &'static str, usize)] {
        use crate::internal::transcript::Round::*;
        match self {
            Self::Hashes1 => {
                const {
                    &[
                        (W.absorb_event(), "bridge_preamble_commitment", 2),
                        (W.squeeze_event(), "w", 1),
                        (Y.absorb_event(), "bridge_s_prime_commitment", 2),
                        (Y.squeeze_event(), "y", 1),
                        (Z.squeeze_event(), "z", 1),
                        (Mu.absorb_event(), "bridge_inner_error_commitment", 2),
                    ]
                }
            }
            Self::Hashes2 => {
                const {
                    &[
                        (Mu.squeeze_event(), "mu", 1),
                        (MuPrime.absorb_event(), "bridge_outer_error_commitment", 2),
                        (MuPrime.squeeze_event(), "mu_prime", 1),
                        (X.absorb_event(), "bridge_ab_commitment", 2),
                        (X.squeeze_event(), "x", 1),
                        (Alpha.absorb_event(), "bridge_query_commitment", 2),
                        (Alpha.squeeze_event(), "alpha", 1),
                        (U.absorb_event(), "bridge_f_commitment", 2),
                        (U.squeeze_event(), "u", 1),
                        (PreBeta.absorb_event(), "bridge_eval_commitment", 2),
                        (PreBeta.squeeze_event(), "pre_beta", 1),
                    ]
                }
            }
            _ => &[],
        }
    }

    pub(crate) fn target(self) -> Target {
        match self {
            Self::Hashes1 => Target::Header,
            Self::ComputeV => Target::NativeEvaluations,
            Self::NestedComputeV => Target::NestedEvaluations,
            Self::BindEndoscalar => Target::WalkBinding,
            Self::EndoscalingStep(_) | Self::NestedEndoscalingStep(_) => Target::Unit,
            Self::Hashes2
            | Self::Collapse
            | Self::BindChallenges(_)
            | Self::BindBeta
            | Self::NestedCollapse => Target::Unified,
        }
    }

    /// Source order of the circuit claims in the selected registry.
    pub(crate) fn native_targets<P: Profile>() -> impl Iterator<Item = Target> {
        use native::InternalCircuitIndex::*;
        native::InternalCircuitIndex::all::<P>()
            .into_iter()
            .filter_map(|id| {
                Some(
                    match id {
                        Hashes1Circuit => Self::Hashes1,
                        Hashes2Circuit => Self::Hashes2,
                        CollapseCircuit => Self::Collapse,
                        ComputeVCircuit => Self::ComputeV,
                        BindChallengesCircuit(k) => Self::BindChallenges(k),
                        BindBetaCircuit => Self::BindBeta,
                        BindEndoscalarCircuit => Self::BindEndoscalar,
                        EndoscalingStep(k) => Self::EndoscalingStep(k),
                        _ => return None,
                    }
                    .page_target::<P>(),
                )
            })
    }

    pub(crate) fn nested_targets<P: Profile>() -> impl Iterator<Item = Target> {
        use nested::InternalCircuitIndex::*;
        nested::InternalCircuitIndex::all::<P>()
            .into_iter()
            .filter_map(|id| {
                Some(
                    match id {
                        Collapse => Self::NestedCollapse,
                        ComputeV => Self::NestedComputeV,
                        EndoscalingStep(k) => Self::NestedEndoscalingStep(k),
                        _ => return None,
                    }
                    .page_target::<P>(),
                )
            })
    }

    /// One side's circuits that profile `P` pages, each with its cut, in
    /// the order of their slots: the walk's steps after the others.
    fn paged<P: Profile>(nested: bool) -> Vec<(Self, PageCount)> {
        let pages = &P::PAGE_COUNTS;
        let (circuits, step, steps): (Vec<Self>, fn(u32) -> Self, _) = if nested {
            (
                vec![Self::NestedCollapse, Self::NestedComputeV],
                Self::NestedEndoscalingStep,
                nested::NumSteps::<P>::len(),
            )
        } else {
            (
                [Self::Hashes1, Self::Hashes2, Self::Collapse, Self::ComputeV]
                    .into_iter()
                    .chain((0..native::NUM_BINDERS as u32).map(Self::BindChallenges))
                    .chain([Self::BindBeta, Self::BindEndoscalar])
                    .collect(),
                Self::EndoscalingStep,
                native::NumSteps::<P>::len(),
            )
        };
        let steps = if step(0).count(pages).num_pages() > 1 {
            steps
        } else {
            0
        };
        circuits
            .into_iter()
            .chain((0..steps as u32).map(step))
            .map(|circuit| (circuit, circuit.count(pages)))
            .filter(|&(_, count)| count.num_pages() > 1)
            .collect()
    }

    /// The registry index of the circuit's own slot in profile `P`.
    fn own<P: Profile>(self) -> CircuitIndex {
        use native::InternalCircuitIndex as Native;
        use nested::InternalCircuitIndex as Nested;
        match self {
            Self::Hashes1 => Native::Hashes1Circuit.circuit_index::<P>(),
            Self::Hashes2 => Native::Hashes2Circuit.circuit_index::<P>(),
            Self::Collapse => Native::CollapseCircuit.circuit_index::<P>(),
            Self::ComputeV => Native::ComputeVCircuit.circuit_index::<P>(),
            Self::BindChallenges(k) => Native::BindChallengesCircuit(k).circuit_index::<P>(),
            Self::BindBeta => Native::BindBetaCircuit.circuit_index::<P>(),
            Self::BindEndoscalar => Native::BindEndoscalarCircuit.circuit_index::<P>(),
            Self::EndoscalingStep(step) => Native::EndoscalingStep(step).circuit_index::<P>(),
            Self::NestedCollapse => Nested::Collapse.circuit_index::<P>(),
            Self::NestedComputeV => Nested::ComputeV.circuit_index::<P>(),
            Self::NestedEndoscalingStep(step) => Nested::EndoscalingStep(step).circuit_index::<P>(),
        }
    }

    /// How `pages` cuts the circuit.
    const fn count(self, pages: &PageCounts) -> PageCount {
        match self {
            Self::Hashes1 => pages.hashes_1,
            Self::Hashes2 => pages.hashes_2,
            Self::Collapse => pages.collapse,
            Self::ComputeV => pages.compute_v,
            Self::BindChallenges(_) => pages.bind_challenges,
            Self::BindBeta => pages.bind_beta,
            Self::BindEndoscalar => pages.bind_endoscalar,
            Self::NestedCollapse => pages.nested_collapse,
            Self::NestedComputeV => pages.nested_compute_v,
            Self::EndoscalingStep(_) => pages.endoscaling_step,
            Self::NestedEndoscalingStep(_) => pages.nested_endoscaling_step,
        }
    }
}

/// The polynomials paging adds for a circuit cut by `cut`: one for each
/// page before the last, and the carry stage's.
pub(crate) const fn added(count: PageCount) -> usize {
    if count.num_pages() > 1 {
        count.num_pages()
    } else {
        0
    }
}

/// The polynomials paging adds to one side's extension, the walk's steps
/// aside: for each paged circuit, one for each page before the last and
/// the carry stage's. A paged step adds [`added`] to each of the walk's
/// steps, which the profile's [`Shape`](super::Shape) counts with them.
pub(crate) const fn rxs(pages: &PageCounts, nested: bool) -> usize {
    if nested {
        added(pages.nested_collapse) + added(pages.nested_compute_v)
    } else {
        added(pages.hashes_1)
            + added(pages.hashes_2)
            + added(pages.collapse)
            + added(pages.compute_v)
            + native::NUM_BINDERS * added(pages.bind_challenges)
            + added(pages.bind_beta)
            + added(pages.bind_endoscalar)
    }
}

/// Where a paged circuit's entries sit in its side's extension.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Placement {
    /// The circuit.
    pub circuit: Circuit,
    /// What its profile pins for it.
    pub count: PageCount,
    /// The extension circuits that are its pages before the last, in
    /// order.
    pub circuits: Range<u32>,
    /// The extension stage that is its carry stage.
    pub carry: u32,
    /// The extension mask over every page's own gates, which holds each
    /// page's polynomial off the stages and off the carry stage.
    pub mask: u32,
}

impl Placement {
    /// The last page.
    pub(crate) fn last(&self) -> usize {
        self.count.num_pages() - 1
    }

    /// The page extension circuit `circuit` is, if one of this circuit's.
    pub(crate) fn page(&self, circuit: u32) -> Option<usize> {
        self.circuits
            .contains(&circuit)
            .then(|| (circuit - self.circuits.start) as usize)
    }

    /// Whether extension mask `mask` is the circuit's pages' mask, which
    /// covers its last page, whose polynomial is the circuit's own.
    pub(crate) fn masks_last(&self, mask: u32) -> bool {
        self.mask == mask
    }
}

/// The extension before fuse paging, and the number of circuits the profile
/// may page, captured before the online helper is appended.
fn base<P: Profile, S: online::stages::Side>() -> (Extension, usize) {
    let mut extension = online::stages::declared::<P, S>();
    let user_circuits = extension.circuits.len();
    online::stages::extend::<P, S>(&mut extension);
    (extension, user_circuits)
}

/// Where each paged circuit's entries sit over `base`: the pages after its
/// circuits, the carry stages after its stages, and the pages' mask after
/// its final masks, each in the circuits' order.
fn placements_over<P: Profile>(base: &Extension, nested: bool) -> Vec<Placement> {
    let paged = Circuit::paged::<P>(nested);
    let mut circuit = base.circuits.len() as u32;
    let mut carry = base.stages as u32;
    let mut mask = (base.stages + paged.len() + base.final_masks.len()) as u32;
    paged
        .iter()
        .map(|&(which, count)| {
            let circuits = circuit..circuit + count.num_pages() as u32 - 1;
            circuit = circuits.end;
            let placement = Placement {
                circuit: which,
                count,
                circuits,
                carry,
                mask,
            };
            carry += 1;
            mask += 1;
            placement
        })
        .collect()
}

/// Where each of one side's paged circuits' entries sit, in the circuits'
/// order; nothing for a profile that pages none.
pub(crate) fn placements<P: Profile>(nested: bool) -> Vec<Placement> {
    super::extended::<P>(nested).placements.clone()
}

/// Appends paging's entries to one side's extension. A circuit's pages'
/// mask is declared as a final mask over the extension circuits that are
/// its pages before the last; the last page's polynomial is the circuit's
/// own, which the claims add to the mask's.
pub(crate) fn extend<P: Profile>(extension: &mut Extension, nested: bool) -> Vec<Placement> {
    let placements = placements_over::<P>(extension, nested);
    for placement in &placements {
        extension
            .circuits
            .extend((0..placement.last()).map(|_| vec![placement.carry]));
        extension.stages += 1;
    }
    for placement in &placements {
        extension
            .final_masks
            .push(placement.circuits.clone().collect());
    }
    placements
}

fn refuse<T>(circuit: impl core::fmt::Debug, what: String) -> Result<T> {
    Err(Error::Initialization(
        format!("the profile's paging of {circuit:?} {what}").into(),
    ))
}

/// Refuses a circuit whose pages do not have the room, by name.
fn room<T>(which: impl core::fmt::Debug + Copy, cut: Result<T>) -> Result<T> {
    match cut {
        Err(Error::GateBoundExceeded { limit }) => refuse(
            which,
            format!(
                "leaves its pages less room than the circuit takes, in polynomials of {limit} \
                 gates"
            ),
        ),
        cut => cut,
    }
}

/// Cuts `circuit` into `pages` pages, in polynomials of rank `R`. The carry
/// stage's size is the circuit's own ([`Pageable`]), which is its count's
/// in its profile.
fn split<F: Field, R: Rank, S: Pageable<F, R>>(
    which: impl core::fmt::Debug + Copy,
    circuit: impl Into<alloc::sync::Arc<MultiStage<F, R, S>>>,
    pages: usize,
) -> Result<Pages<F, R, S>> {
    room(which, Pages::cut(circuit, pages))
}

/// As [`split`], in polynomials of `limit` gates.
#[cfg(feature = "test-utils")]
fn split_within<F: Field, R: Rank, S: Pageable<F, R>>(
    which: impl core::fmt::Debug + Copy,
    circuit: impl Into<alloc::sync::Arc<MultiStage<F, R, S>>>,
    pages: usize,
    limit: usize,
) -> Result<Pages<F, R, S>> {
    room(which, Pages::cut_within(circuit, pages, limit))
}

/// Cuts `circuits`, which their profile pages, at once
/// ([`Registrar::warm`]). A circuit that does not cut is left out.
fn warm<F: Field, R: Rank, S>(circuits: Vec<MultiStage<F, R, S>>) -> Vec<(Circuit, Planned<F>)>
where
    S: Pageable<F, R> + Pinned,
    MultiStage<F, R, S>: Send,
{
    use maybe_rayon::prelude::*;

    circuits
        .into_par_iter()
        .filter_map(|circuit| {
            let which = circuit.inner().which();
            let paged = split(which, circuit, S::COUNT.num_pages()).ok()?;
            Some((which, paged.plan()))
        })
        .collect()
}

/// Refuses pages that are not what the circuit's profile pins: as many,
/// over a carry stage of the size pinned.
///
/// The registry has a slot for each page the profile declares, and
/// registers and proves that many. How many pages a plan has is the
/// pager's to say, and whatever kept the plan, so it is held to the pin
/// here: with a page more, the pages would check, and one of them would
/// not be registered.
fn held_to_pin<F: Field, R: Rank, S: Pageable<F, R> + Pinned>(
    which: Circuit,
    paged: &Pages<F, R, S>,
) -> Result<()> {
    let (pages, carry) = (paged.num_pages(), paged.stages().carry);
    if pages != S::COUNT.num_pages() || carry != S::COUNT.carry() {
        return refuse(
            which,
            format!(
                "is in {pages} pages over a carry stage of {carry} values, where its profile \
                 pins {} and {}",
                S::COUNT.num_pages(),
                S::COUNT.carry()
            ),
        );
    }
    Ok(())
}

/// Where paged circuit `which`, of type `S`, is among `placements`, held
/// to the count its type pins.
fn placed<S: Pinned>(placements: &[Placement], which: Circuit) -> Result<usize> {
    match placements
        .iter()
        .position(|placement| placement.circuit == which)
    {
        Some(position) if placements[position].count == S::COUNT => Ok(position),
        _ => refuse(
            which,
            "is not the circuit its profile pins the pages of".into(),
        ),
    }
}

type Register<'params, F, R> = Box<
    dyn FnOnce(RegistryBuilder<'params, F, R>) -> Result<RegistryBuilder<'params, F, R>> + 'params,
>;

/// What a paged circuit leaves to register after its last page.
struct Pending<'params, F: Field, R: Rank> {
    /// The pages before the last.
    pages: Vec<Option<Register<'params, F, R>>>,
    /// The carry stage's mask, with the stage's gates in the pages'
    /// polynomials.
    carry: (Option<MaskObject<R>>, Range<usize>),
    /// The mask of the pages' own polynomials, the carry stage's final
    /// mask, with the gate it leaves them from.
    mask: Option<(MaskObject<R>, usize)>,
}

/// An extension mask, as the registrar finds it.
pub(crate) enum Slotted<'params, F: Field, R: Rank> {
    /// One of paging's, registered.
    Paged(RegistryBuilder<'params, F, R>, Registration),
    /// The mask at this index of the extension before paging's entries,
    /// left to register.
    Other(RegistryBuilder<'params, F, R>, usize),
}

/// A logical fold over one field. Each appended gadget runs on the same
/// recorder and stage cells. Only after the complete relation has been
/// recorded can its pages enter the proof registry.
pub(crate) struct Fold<'a, 'params, F: Field, R: Rank> {
    registrar: &'a mut Registrar<'params, F, R>,
    emitters: Vec<EmitPage<'params, F, R>>,
}

type EmitPage<'params, F, R> = Box<
    dyn FnOnce(
            &mut Registrar<'params, F, R>,
            RegistryBuilder<'params, F, R>,
        ) -> Result<RegistryBuilder<'params, F, R>>
        + 'params,
>;

impl<'a, 'params, F: Field, R: Rank> Fold<'a, 'params, F, R> {
    pub(crate) fn new(registrar: &'a mut Registrar<'params, F, R>) -> Self {
        Self {
            registrar,
            emitters: Vec::new(),
        }
    }

    pub(crate) fn append<S>(&mut self, gadget: MultiStage<F, R, S>) -> Result<()>
    where
        S: Pageable<F, R> + Pinned + 'params,
        S::Last: 'static,
    {
        let which = gadget.inner().which();
        let target = which.target();
        let schema = if target == Target::Unit {
            &[][..]
        } else {
            &self.registrar.schema
        };
        for field in ragu_circuits::paging::check_public_transcript(
            &gadget,
            schema,
            (self.registrar.extra)(target, self.registrar.header_size),
            !self.registrar.nested,
            which.transcript(),
        )? {
            if !self.registrar.owners.insert(field) {
                return refuse(which, format!("public field {field} has two owners"));
            }
        }
        self.registrar.registered.push(which);
        let source = self
            .registrar
            .source
            .as_mut()
            .ok_or_else(|| Error::Initialization("fold has no stage declarations".into()))?;
        source.record(&gadget, &(self.registrar.loaded)(which)?)?;
        if !self.registrar.packed_fold {
            self.emitters.push(Box::new(move |registrar, registry| {
                registrar.emit(registry, gadget)
            }));
        }
        Ok(())
    }

    /// Register only newly generated pages in an empty registry. Measure the
    /// physical entries added and keep their source ownership for the census.
    #[cfg(feature = "test-utils")]
    pub(crate) fn measure(self) -> Result<Vec<ragu_circuits::paging::composition::PageAssignment>> {
        let registrar = self.registrar;
        for (field, _) in &registrar.schema {
            if !registrar.owners.contains(field) {
                return Err(Error::Initialization(
                    format!("unowned fold field {field}").into(),
                ));
            }
        }
        let ports = registrar.ports()?;
        let source = registrar
            .source
            .take()
            .ok_or_else(|| Error::Initialization("missing complete fold".into()))?;
        let mut registry = RegistryBuilder::<F, R>::new();
        let mut assignments = Vec::new();
        for (assignment, page) in source.pack(&ports)? {
            registry = registry.register_internal_circuit(page)?;
            assignments.push(assignment);
        }
        if registry.num_internal_circuits() != assignments.len() {
            return Err(Error::Initialization(
                "physical registry differs from fold census".into(),
            ));
        }
        Ok(assignments)
    }

    pub(crate) fn register<P: Profile>(
        self,
        mut registry: RegistryBuilder<'params, F, R>,
    ) -> Result<RegistryBuilder<'params, F, R>> {
        if !P::PACKED_FOLD {
            return self
                .emitters
                .into_iter()
                .try_fold(registry, |registry, emit| emit(self.registrar, registry));
        }
        let registrar = self.registrar;
        let ports = registrar.ports()?;
        let operations = core::mem::take(&mut registrar.registered);
        let source = registrar
            .source
            .take()
            .ok_or_else(|| Error::Initialization("missing complete fold source".into()))?;
        let mut cuts = Vec::new();
        let mut first = 0;
        for (i, &op) in operations.iter().enumerate() {
            let members = op.sources::<P>();
            if !members.is_empty() && members.last() != Some(&op) {
                continue;
            }
            let owner = (first..=i)
                .find(|&j| operations[j].target() == op.page_target::<P>())
                .ok_or_else(|| {
                    Error::Initialization("missing physical page public owner".into())
                })?;
            cuts.push((i + 1, owner));
            first = i + 1;
        }
        let expected = registry.num_internal_circuits() + cuts.len();
        for (assignment, page) in source.pack_at(&ports, &cuts)? {
            #[cfg(feature = "test-utils")]
            let measured = assignment.clone();
            let members = operations[assignment.sections].to_vec();
            let owner = *members.last().expect("nonempty interval");
            let terminal = if registrar.nested {
                let role = if matches!(owner, Circuit::NestedEndoscalingStep(_)) {
                    nested::RxIndex::PointsStage
                } else {
                    nested::RxIndex::ChallengeStage
                };
                stage_id(role.position::<P>())?
            } else {
                let role = native::claims::terminal::<P>(owner);
                stage_id(role.position::<P>())?
            };
            let mut actual = assignment.loaded;
            let mut expected_reads = Vec::new();
            for &member in &members {
                for role in (registrar.loaded)(member)? {
                    if !expected_reads.contains(&role) {
                        expected_reads.push(role);
                    }
                }
            }
            actual.sort_unstable();
            expected_reads.sort_unstable();
            if actual != expected_reads || terminal != assignment.terminal {
                return refuse(
                    owner,
                    "physical stage loads or terminal differ from the page claim".into(),
                );
            }
            let interval = Interval {
                end: assignment.end,
                terminal: assignment.terminal,
            };
            let i = registrar.plans.intervals.len();
            if registrar
                .recipe
                .page(i, owner.page_target::<P>())?
                .is_some_and(|pin| pin != interval)
            {
                return refuse(
                    owner,
                    "candidate differs from selected physical interval".into(),
                );
            }
            registrar.plans.intervals.push(interval);
            registrar.registered.push(owner);
            registry = registry.register_internal_circuit(page.clone())?;
            registrar.plans.generated.push(Physical {
                #[cfg(feature = "test-utils")]
                measured,
                members,
                public: operations[assignment.public],
                page,
            });
        }
        if registry.num_internal_circuits() != expected {
            return Err(Error::Initialization(
                "physical fold count differs from registry".into(),
            ));
        }
        Ok(registry)
    }
}

/// Registers one side's internal circuits, whole or in pages.
///
/// A paged circuit's last page is registered where the circuit would be;
/// its other pages and its masks are kept until the registry reaches the
/// extension slots they take, which come after every circuit.
pub struct Registrar<'params, F: Field, R: Rank> {
    source: Option<Source<F, R>>,
    packed_fold: bool,
    recipe: recipe::Layout,
    registered: Vec<Circuit>,
    check_targets: fn(&[Circuit]) -> Result<()>,
    loaded: fn(Circuit) -> Result<Vec<StageId>>,
    placements: Vec<Placement>,
    schema: Vec<(&'static str, usize)>,
    owners: alloc::collections::BTreeSet<&'static str>,
    nested: bool,
    header_size: usize,
    extra: fn(Target, usize) -> usize,
    /// The stages and final masks of the extension before paging's entries.
    base: (usize, usize),
    /// Ordered stage IDs used by the claims for each profile-owned circuit.
    user_stages: Vec<Vec<u32>>,
    pending: Vec<Option<Pending<'params, F, R>>>,
    /// The pages of the circuits cut ahead of their registration
    /// ([`warm`](Self::warm)), until each is registered.
    warmed: Vec<Option<Planned<F>>>,
    /// The pages each paged circuit was cut into, once it is registered.
    plans: Plans<F>,
    /// The profile's extension circuits in pages, each page until it is
    /// registered.
    extension: Vec<ExtensionPages<'params, F, R>>,
}

/// The pages one side's paged circuits were cut into where they were
/// registered: what a prover of the same application pages them by, so
/// that a proof cuts nothing again. A circuit it does not hold is cut
/// where it is proven.
#[derive(Clone, Debug)]
pub struct Plans<F: Field> {
    /// Checked intervals in the shared source, in registration order.
    pub(crate) intervals: Vec<Interval>,
    compiled: Vec<(Circuit, Compiled<F>)>,
    generated: Vec<Physical<F>>,
    monolithic: Option<Planned<F>>,
    host: Option<ragu_circuits::paging::Hosted<F>>,
    /// The fuse's circuits', by paged circuit.
    fuse: Vec<Option<Planned<F>>>,
    /// The pages of the extension's paged circuits, in the order the
    /// profile gave them ([`Profile::native_extension_pages`]).
    extension: Vec<Planned<F>>,
}

#[derive(Clone, Debug)]
struct Physical<F: Field> {
    #[cfg(feature = "test-utils")]
    measured: ragu_circuits::paging::composition::PageAssignment,
    members: Vec<Circuit>,
    public: Circuit,
    page: PackedPage<F>,
}

impl<F: Field> Default for Plans<F> {
    fn default() -> Self {
        Plans {
            intervals: Vec::new(),
            compiled: Vec::new(),
            generated: Vec::new(),
            monolithic: None,
            host: None,
            fuse: Vec::new(),
            extension: Vec::new(),
        }
    }
}

impl<F: Field> Plans<F> {
    /// Replay the program through the very plan used to register its pages.
    pub(crate) fn prove_monolith<'a, R: Rank, S: Pageable<F, R>, Prefix: Stage<F, R>>(
        &self,
        source: MultiStage<F, R, S>,
        registry: &Registry<'_, F, R>,
        witness: impl Fn() -> S::Witness<'a>,
        rng: &mut impl CryptoRng,
    ) -> Result<(
        Vec<sparse::Polynomial<F, R>>,
        sparse::Polynomial<F, R>,
        S::Aux<'a>,
    )> {
        let plan = self
            .monolithic
            .as_ref()
            .ok_or_else(|| Error::Initialization("missing registered monolithic fold".into()))?;
        let pages = Pages::planned(source, plan);
        let captured = pages.capture(witness())?;
        let blind = Blind::random(rng);
        let carry = match &self.host {
            Some(host) => host.carry_rx(blind, &captured.carry)?,
            None => pages.carry_rx(blind, &captured.carry)?,
        };
        let mut polys = Vec::with_capacity(pages.layout().num_pages());
        for (index, values) in captured.pages.iter().enumerate() {
            let trace = match &self.host {
                Some(host) => host.trace_page::<R, S, Prefix>(index, &captured.pages)?,
                None => pages.trace_page(index, values)?,
            };
            polys.push(registry.assemble(&trace, CircuitIndex::new(index), &mut *rng)?);
        }
        let (trace, aux) = match &self.host {
            Some(host) => host.trace_last(&pages, witness())?,
            None => pages.trace_last(witness())?,
        }
        .into_parts();
        polys.push(registry.assemble(&trace, CircuitIndex::new(polys.len()), &mut *rng)?);
        Ok((polys, carry, aux))
    }

    #[cfg(feature = "test-utils")]
    pub(crate) fn monolithic_report(&self) -> Option<&ragu_circuits::paging::PagingReport> {
        self.host
            .as_ref()
            .map(|h| h.report())
            .or_else(|| self.monolithic.as_ref().map(Planned::report))
    }
    #[cfg(feature = "test-utils")]
    pub(crate) fn assignments(&self) -> Vec<&ragu_circuits::paging::composition::PageAssignment> {
        self.generated.iter().map(|page| &page.measured).collect()
    }
    #[cfg(test)]
    pub(crate) fn root_range(&self, operation: Circuit) -> core::ops::Range<usize> {
        self.generated
            .iter()
            .find_map(|page| {
                page.members
                    .iter()
                    .position(|&op| op == operation)
                    .map(|i| page.page.root_range(i))
            })
            .expect("operation in generated fold")
    }

    pub(crate) fn trace<'source, R: Rank, S: Pageable<F, R> + Pinned>(
        &self,
        circuit: MultiStage<F, R, S>,
        witness: S::Witness<'source>,
    ) -> Result<ragu_circuits::WithAux<ragu_circuits::Trace<F>, S::Aux<'source>>> {
        let mut deferred = Deferred::default();
        let trace = self.trace_sequential(circuit, witness, &mut deferred)?;
        if !deferred.is_empty() {
            return Err(Error::Initialization(
                "independent walk left unconsumed gate assignments".into(),
            ));
        }
        Ok(trace)
    }

    pub(crate) fn sequential_walk(&self) -> bool {
        self.compiled.iter().any(|(which, plan)| {
            matches!(
                which,
                Circuit::EndoscalingStep(_) | Circuit::NestedEndoscalingStep(_)
            ) && plan.shares_assignments()
        })
    }

    fn trace_sequential<'source, R: Rank, S: Pageable<F, R> + Pinned>(
        &self,
        circuit: MultiStage<F, R, S>,
        witness: S::Witness<'source>,
        deferred: &mut Deferred<F>,
    ) -> Result<ragu_circuits::WithAux<ragu_circuits::Trace<F>, S::Aux<'source>>> {
        let which = circuit.inner().which();
        if let Some(page) = self
            .generated
            .iter()
            .find(|p| p.members.as_slice() == [which])
        {
            let (gates, public, aux) =
                ragu_circuits::paging::composition::capture_section(&circuit, witness)?;
            let trace = page.page.trace((&gates, &public))?.into_output();
            return Ok(ragu_circuits::WithAux::new(trace, aux));
        }

        if let Some((_, compiled)) = self.compiled.iter().find(|(id, _)| *id == which) {
            let (trace, (aux, next)) = compiled
                .page(alloc::sync::Arc::new(circuit))
                .trace((witness, core::mem::take(deferred)))?
                .into_parts();
            *deferred = next;
            Ok(ragu_circuits::WithAux::new(trace, aux))
        } else {
            circuit.trace(witness)
        }
    }

    /// The pages of the extension's paged circuits, in the order the
    /// profile gave them.
    pub(crate) fn extension(&self) -> &[Planned<F>] {
        &self.extension
    }
}

/// One of a profile's extension circuits in pages, for one registry build:
/// cut, held to the unpaged circuit, and each page left to register at the
/// extension circuit its profile declares for it.
///
/// It is made of [`Checked`] pages alone, so a registry takes no page of an
/// extension circuit that the check did not hold to the circuit. How many
/// pages there are and what their carry stage holds is the cut's to say,
/// and the registry build holds both to the profile's declaration: it
/// takes the pages only at extension circuits of the profile's own that
/// load one set of stages (`Registrar::declare`), registers each page once
/// with the stages it loads, the carry stage last, and refuses to finish
/// with a page left (`Registrar::finish`), so every page's claim is one of
/// the proof's.
///
/// Each page is registered as the check held it, and no slot wraps one. A
/// page before the last ends its output with a zero of its own. The last
/// carries the unpaged circuit's output, so the circuit ends that output
/// with the constant zero every extension circuit's ends with (see
/// [`CircuitSlot::register`](super::CircuitSlot::register)), as the fuse's
/// circuits end theirs, and the check holds the last page to it with the
/// rest of the output. A circuit that ends its output with anything else
/// is refused where its pages are taken ([`new`](Self::new)).
///
/// The profile's [`Extension`] declares the rest, as it does for any
/// circuit of its own: each page a circuit that loads the unpaged
/// circuit's stages and then its carry stage, and the carry stage's final
/// mask over the pages. The registration is checked against that
/// declaration as any staged circuit's is
/// (`Extension::check_registered`).
pub struct ExtensionPages<'params, F: Field, R: Rank> {
    /// The extension circuits that are the pages, in order.
    circuits: Range<u32>,
    /// The pages left to register.
    pages: Vec<Option<Register<'params, F, R>>>,
    /// The gates of each stage a page loads, the carry stage's last.
    stages: Vec<Range<usize>>,
    planned: Planned<F>,
}

impl<'params, F: Field, R: Rank> ExtensionPages<'params, F, R> {
    /// The pages of `checked`, at the extension circuits from `first` on,
    /// the last page's last.
    ///
    /// The unpaged circuit's public output is `O` and then a suffix, which
    /// the circuit must write as the constant zero: the last page is
    /// registered with the output the check held it to, and nothing here
    /// appends to it. The bound on the output holds the suffix's place and
    /// not its value, so a circuit that writes anything else there is
    /// refused: with a wire in that row its last page could satisfy an
    /// application instance (see
    /// [`CircuitSlot::register`](super::CircuitSlot::register)).
    ///
    /// # Errors
    ///
    /// Fails if the circuit does not end its public output with a constant
    /// zero, or if the pages' circuit indices overflow.
    pub fn new<S, O>(first: u32, checked: &Checked<F, R, S>) -> Result<Self>
    where
        S: Pageable<F, R> + MultiStageCircuit<F, R, Output = Kind![F; @WithSuffix<'_, _, O>]>,
        O: GadgetKind<F>,
        MultiStage<F, R, S>: 'params,
    {
        if !checked.ends_in_zero() {
            return refuse(
                format_args!("extension circuit {first}"),
                "does not end its public output with the constant zero an extension circuit's \
                 ends with"
                    .into(),
            );
        }
        let paged = checked.pages();
        let pages = paged.num_pages();
        let end = u32::try_from(pages)
            .ok()
            .and_then(|pages| first.checked_add(pages))
            .ok_or_else(|| Error::Initialization("extension page indices overflow".into()))?;
        let last = pages - 1;
        let registers = (0..pages)
            .map(|page| {
                // Each page is registered as it was checked. A page before
                // the last ends its output with a zero of its own; the last
                // carries the circuit's output, which the circuit ends with
                // the zero every extension circuit's ends with.
                let index = page;
                let register: Register<'params, F, R> = if page < last {
                    let page = checked.page(page);
                    Box::new(move |registry| {
                        room(
                            format_args!("extension page {index}"),
                            registry.register_internal_circuit(page),
                        )
                    })
                } else {
                    let page = checked.last();
                    Box::new(move |registry| {
                        room(
                            format_args!("extension page {index}"),
                            registry.register_internal_circuit(page),
                        )
                    })
                };
                Some(register)
            })
            .collect();
        Ok(ExtensionPages {
            circuits: first..end,
            pages: registers,
            stages: <Carry<F, R, S> as Stage<F, R>>::gate_ranges(),
            planned: paged.plan(),
        })
    }

    /// The page extension circuit `circuit` is, if one of these.
    fn page(&self, circuit: u32) -> Option<usize> {
        self.circuits
            .contains(&circuit)
            .then(|| (circuit - self.circuits.start) as usize)
    }
}

impl<'params, F: Field, R: Rank> Registrar<'params, F, R> {
    pub(crate) fn register_hosted<
        S: Pageable<F, R> + 'params,
        Host: Stage<F, R>,
        Prefix: Stage<F, R> + 'params,
    >(
        &mut self,
        registry: RegistryBuilder<'params, F, R>,
        source: MultiStage<F, R, S>,
        count: usize,
        short: usize,
        prefix: ragu_circuits::paging::Ancestor<F, R, S::Last, Prefix>,
        host: ragu_circuits::paging::Ancestor<F, R, Prefix, Host>,
    ) -> Result<RegistryBuilder<'params, F, R>>
    where
        S::Last: 'params,
    {
        let (registry, logical, host) = Pages::register_with_prefix::<Host, Prefix>(
            source, count, short, prefix, host, registry,
        )?;
        self.plans.monolithic = Some(logical);
        self.plans.host = Some(host);
        Ok(registry)
    }
    pub(crate) fn register_monolith<S: Pageable<F, R> + 'params>(
        &mut self,
        mut registry: RegistryBuilder<'params, F, R>,
        source: MultiStage<F, R, S>,
        count: usize,
    ) -> Result<RegistryBuilder<'params, F, R>> {
        let side = if self.nested { "nested" } else { "native" };
        let checked = room(
            format_args!("{side} monolithic fold"),
            Pages::cut_freely(source, count),
        )?
        .check()?;
        let first = registry.num_internal_circuits();
        for page in 0..count - 1 {
            registry = room(
                format_args!("{side} fold page {page}"),
                registry.register_internal_circuit(checked.page(page)),
            )?;
        }
        registry = room(
            format_args!("{side} fold export page"),
            registry.register_internal_circuit(checked.last()),
        )?;
        if registry.num_internal_circuits() - first != count {
            return Err(Error::Initialization(
                "monolithic page count differs from registry".into(),
            ));
        }
        self.plans.monolithic = Some(checked.pages().plan());
        Ok(registry)
    }

    /// A registrar for one side of profile `P`.
    pub(crate) fn new<P: Profile>(nested: bool, header_size: usize) -> Self {
        let (mut base, user_circuits) = if nested {
            base::<P, online::stages::Nested>()
        } else {
            base::<P, online::stages::Native>()
        };
        let placements = placements_over::<P>(&base, nested);
        base.circuits.truncate(user_circuits);
        let mut schema = Vec::new();
        if nested {
            nested::unified::Coverage::default()
                .for_each_slot(|name, _, width| schema.push((name, width)));
        } else {
            native::unified::Coverage::default()
                .for_each_slot(|name, _, width| schema.push((name, width)));
        }
        Registrar {
            source: None,
            packed_fold: P::PACKED_FOLD,
            recipe: recipe::Layout::Source,
            registered: Vec::new(),
            check_targets: if nested {
                targets::nested::<P>
            } else {
                targets::native::<P>
            },
            loaded: if nested {
                |circuit| {
                    nested::claims::pageable(circuit)
                        .1
                        .into_iter()
                        .map(|s| stage_id(s.position::<P>()))
                        .collect()
                }
            } else {
                |circuit| {
                    native::claims::loaded::<P>(circuit)
                        .into_iter()
                        .map(|s| stage_id(s.position::<P>()))
                        .collect()
                }
            },
            schema,
            owners: Default::default(),
            nested,
            header_size,
            extra: Target::extra::<P>,
            pending: placements.iter().map(|_| None).collect(),
            warmed: placements.iter().map(|_| None).collect(),
            plans: Plans {
                intervals: Vec::new(),
                compiled: Vec::new(),
                generated: Vec::new(),
                monolithic: None,
                host: None,
                fuse: placements.iter().map(|_| None).collect(),
                extension: Vec::new(),
            },
            placements,
            base: (base.stages, base.final_masks.len()),
            user_stages: base.circuits,
            extension: Vec::new(),
        }
    }

    fn ports(&self) -> Result<Vec<PortLayout>> {
        let unified = self.schema.iter().map(|(_, width)| width).sum::<usize>();
        let mut ports = Vec::new();
        for &which in &self.registered {
            let target = which.target();
            let shared = if target == Target::Unit { 0 } else { unified };
            let extra = (self.extra)(target, self.header_size);
            // Distinct extension schemas have disjoint public column names.
            // Each begins with the full side-specific unified instance.
            let mut columns = (0..shared as u32).collect::<Vec<_>>();
            let base = (target as u32 + 1) << 24;
            if extra >= 1 << 24 || shared >= 1 << 24 {
                return Err(Error::Initialization(
                    "fold public schema is too wide".into(),
                ));
            }
            columns.extend((0..extra as u32).map(|i| base + i));
            if !self.nested {
                columns.push(u32::MAX);
            }
            let walk = matches!(
                which,
                Circuit::EndoscalingStep(_) | Circuit::NestedEndoscalingStep(_)
            );
            ports.push(PortLayout {
                columns,
                phase: u8::from(walk),
            });
        }
        Ok(ports)
    }

    pub(crate) fn source<C: super::ProfiledCycle>(
        &mut self,
        stages: &[Declaration],
        shape: Option<(usize, u32)>,
        selection: Selection,
    ) -> Result<()> {
        self.recipe = recipe::Layout::select::<C, R>(selection, shape);
        if let recipe::Layout::Packed(recipe) = &self.recipe {
            if recipe.version != recipe::VERSION {
                return Err(Error::Initialization(
                    "unsupported fold recipe version".into(),
                ));
            }
            ragu_circuits::paging::regular::check_canonical_stages::<R>(&recipe.parents(), stages)?;
        }
        self.source = Some(Source::new(stages)?);
        Ok(())
    }

    /// Takes the profile's extension circuits in pages
    /// ([`Profile::native_extension_pages`]), to register each page at its
    /// extension circuit ([`page`](Self::page)).
    ///
    /// # Errors
    ///
    /// Fails if groups overlap, reach beyond the profile's own circuits,
    /// or load different stage polynomials on different pages of one group.
    pub(crate) fn declare(&mut self, extension: Vec<ExtensionPages<'params, F, R>>) -> Result<()> {
        for (index, pages) in extension.iter().enumerate() {
            let range = &pages.circuits;
            let Some(stages) = self
                .user_stages
                .get(range.start as usize..range.end as usize)
            else {
                return refuse(
                    format_args!("extension circuit {}", range.start),
                    "takes a circuit outside the profile's own extension".into(),
                );
            };
            // Equal gate ranges can belong to different commitments. Each
            // page must read the very same stage polynomials as its peers.
            if stages.windows(2).any(|pair| pair[0] != pair[1]) {
                return refuse(
                    format_args!("extension circuit {}", range.start),
                    "loads different stage IDs across its pages".into(),
                );
            }
            let overlaps = |other: &ExtensionPages<'params, F, R>| {
                pages.circuits.start < other.circuits.end
                    && other.circuits.start < pages.circuits.end
            };
            if extension[..index].iter().any(overlaps) {
                return refuse(
                    format_args!("extension circuit {}", pages.circuits.start),
                    "takes an extension circuit another paged circuit takes".into(),
                );
            }
        }
        self.plans.extension = extension
            .iter()
            .map(|pages| pages.planned.clone())
            .collect();
        self.extension = extension;
        Ok(())
    }

    /// Close the ownership ledger once all fold circuits have registered.
    pub(crate) fn finish_fold(mut self) -> Result<Plans<F>> {
        if self.plans.monolithic.is_some() {
            return self.finish();
        }
        if let Some(source) = self.source.take() {
            source.finish()?;
        }
        (self.check_targets)(&self.registered)?;
        if self
            .recipe
            .len()
            .is_some_and(|count| count != self.plans.intervals.len())
        {
            return Err(Error::Initialization(
                "fold has fewer pages than its recipe".into(),
            ));
        }
        for (field, _) in &self.schema {
            if !self.owners.contains(field) {
                return Err(Error::Initialization(
                    format!("unowned public field {field}").into(),
                ));
            }
        }
        self.finish()
    }

    /// The pages every paged circuit was cut into, once every circuit is
    /// registered.
    ///
    /// # Errors
    ///
    /// Fails if a page of an extension circuit was not registered: its
    /// profile's extension declares fewer circuits than the pages take.
    pub(crate) fn finish(self) -> Result<Plans<F>> {
        for pages in &self.extension {
            if let Some(page) = pages.pages.iter().position(Option::is_some) {
                return refuse(
                    format_args!("extension circuit {}", pages.circuits.start),
                    format!("leaves its page {page} unregistered"),
                );
            }
        }
        Ok(self.plans)
    }

    /// Cuts `circuits` ahead of their registration, at once, and keeps
    /// their pages for [`emit`](Self::emit) to register. It is for
    /// circuits that are many of a kind, as a walk's steps are, and does
    /// nothing for a circuit its profile does not page. A circuit that
    /// does not cut is refused where it is registered.
    pub(crate) fn warm<S>(&mut self, circuits: Vec<MultiStage<F, R, S>>)
    where
        S: Pageable<F, R> + Pinned,
        MultiStage<F, R, S>: Send,
    {
        if const { S::PAGED } {
            for (which, planned) in warm::<F, R, S>(circuits) {
                if let Ok(position) = placed::<S>(&self.placements, which) {
                    self.warmed[position] = Some(planned);
                }
            }
        }
    }

    /// Registers internal circuit `circuit`: whole, or its last page.
    /// Whether it is paged is a constant of its type ([`Pinned`]), so the
    /// paged branch is compiled only for a circuit its profile pages.
    ///
    /// # Errors
    ///
    /// Fails if the circuit does not cut into the pages its profile
    /// declares, or if a page cannot be registered.
    fn emit<S>(
        &mut self,
        registry: RegistryBuilder<'params, F, R>,
        circuit: MultiStage<F, R, S>,
    ) -> Result<RegistryBuilder<'params, F, R>>
    where
        S: Pageable<F, R> + Pinned,
        MultiStage<F, R, S>: 'params,
        S::Last: 'static,
    {
        let which = circuit.inner().which();
        let circuit = alloc::sync::Arc::new(circuit);
        let source = self
            .source
            .as_mut()
            .ok_or_else(|| Error::Initialization("cannot emit an unrecorded fold".into()))?;
        let pin = self
            .recipe
            .page(self.plans.intervals.len(), which.target())?;
        let (interval, compiled) = source.emit(&circuit, !S::PAGED, pin)?;
        self.plans.intervals.push(interval);
        if let Some(compiled) = compiled {
            // Native point walks are traced in the P round, before the scalar
            // providers that precede them in registry order.
            if which == Circuit::EndoscalingStep(0) && compiled.needs_assignments() {
                return refuse(
                    which,
                    "the native scalar witness is unavailable in the P round".into(),
                );
            }
            let page = compiled.page(circuit);
            self.plans.compiled.push((which, compiled));
            return registry.register_internal_circuit(page);
        }
        let circuit = alloc::sync::Arc::try_unwrap(circuit)
            .unwrap_or_else(|_| unreachable!("uncompiled source is uniquely held"));
        if const { S::PAGED } {
            self.paged(registry, circuit)
        } else {
            refuse(which, "fold page has no checked replay program".into())
        }
    }

    /// Registers a paged circuit: its last page, and keeps the others.
    fn paged<S>(
        &mut self,
        registry: RegistryBuilder<'params, F, R>,
        circuit: MultiStage<F, R, S>,
    ) -> Result<RegistryBuilder<'params, F, R>>
    where
        S: Pageable<F, R> + Pinned,
        MultiStage<F, R, S>: 'params,
    {
        let which = circuit.inner().which();
        let position = placed::<S>(&self.placements, which)?;
        let placement = &self.placements[position];
        let paged = match self.warmed[position].take() {
            Some(planned) => Pages::planned(circuit, &planned),
            None => split(which, circuit, S::COUNT.num_pages())?,
        };
        // The pages are held to the profile's pin and to the circuit they
        // were cut from before any is registered, so nothing that chose
        // the cuts is trusted: only checked pages hand out a circuit to
        // register.
        held_to_pin(which, &paged)?;
        let checked = paged.check()?;
        let paged = checked.pages();
        self.plans.fuse[position] = Some(paged.plan());
        let layout = paged.layout();
        let mask = Some((paged.page_mask()?, layout.carry.end));
        let pages = (0..placement.last())
            .map(|page| {
                let page = checked.page(page);
                let register: Register<'params, F, R> =
                    Box::new(move |registry| registry.register_internal_circuit(page));
                Some(register)
            })
            .collect();
        let carry = (Some(paged.carry_mask()?), layout.carry.clone());
        self.pending[position] = Some(Pending { pages, carry, mask });
        registry.register_internal_circuit(checked.last())
    }

    /// Whether extension circuit `circuit` is a page: of one of the fuse's
    /// circuits, or of one of the profile's extension circuits.
    pub(crate) fn is_page(&self, circuit: u32) -> bool {
        self.placements
            .iter()
            .any(|placement| placement.page(circuit).is_some())
            || self
                .extension
                .iter()
                .any(|pages| pages.page(circuit).is_some())
    }

    fn pending(&mut self, position: usize) -> Result<&mut Pending<'params, F, R>> {
        let which = self.placements[position].circuit;
        match self.pending[position].as_mut() {
            Some(pending) => Ok(pending),
            None => refuse(which, "has a page registered before the circuit is".into()),
        }
    }

    /// Registers extension circuit `circuit`, a page: one of the fuse's
    /// circuits', over its carry stage, or one of the profile's extension
    /// circuits', over the stages its circuit loads and its carry stage.
    pub(crate) fn page(
        &mut self,
        registry: RegistryBuilder<'params, F, R>,
        circuit: u32,
    ) -> Result<(RegistryBuilder<'params, F, R>, Registration)> {
        let declared = self
            .extension
            .iter_mut()
            .find_map(|pages| Some((pages.page(circuit)?, pages)));
        if let Some((page, pages)) = declared {
            let Some(register) = pages.pages[page].take() else {
                return refuse(
                    format_args!("extension circuit {circuit}"),
                    "registers a page twice".into(),
                );
            };
            return Ok((
                register(registry)?,
                Registration::Staged(pages.stages.clone()),
            ));
        }
        let (position, page) = self
            .placements
            .iter()
            .enumerate()
            .find_map(|(position, placement)| Some((position, placement.page(circuit)?)))
            .expect("a page");
        let placement = self.placements[position].clone();
        let pending = self.pending(position)?;
        let Some(register) = pending.pages[page].take() else {
            return refuse(placement.circuit, "registers a page twice".into());
        };
        let carry = pending.carry.1.clone();
        Ok((register(registry)?, Registration::Staged(vec![carry])))
    }

    /// Registers extension mask `index` if it is one of paging's: a carry
    /// stage's stage mask, or its final mask, which holds each of the
    /// circuit's pages' own polynomials off the circuit's stages and the
    /// carry stage.
    ///
    /// # Errors
    ///
    /// Fails if the mask's circuit was not registered, or if the mask is
    /// registered twice.
    pub(crate) fn mask(
        &mut self,
        registry: RegistryBuilder<'params, F, R>,
        index: usize,
    ) -> Result<Slotted<'params, F, R>> {
        let (stages, final_masks) = self.base;
        let paged = self.placements.len();
        if index < stages {
            return Ok(Slotted::Other(registry, index));
        }
        if index < stages + paged {
            let position = self
                .placements
                .iter()
                .position(|placement| placement.carry as usize == index)
                .expect("the carry stage of one of the paged circuits");
            let which = self.placements[position].circuit;
            let (mask, carry) = &mut self.pending(position)?.carry;
            let Some(mask) = mask.take() else {
                return refuse(which, "registers its carry stage's mask twice".into());
            };
            let carry = carry.clone();
            return Ok(Slotted::Paged(
                registry.register_mask(mask),
                Registration::StageMask(carry),
            ));
        }
        if index < stages + paged + final_masks {
            return Ok(Slotted::Other(registry, index - paged));
        }

        let found = self
            .placements
            .iter()
            .position(|placement| placement.mask as usize == index);
        let Some(position) = found else {
            return Err(Error::Initialization(
                format!("the extension has no mask {index}").into(),
            ));
        };
        let which = self.placements[position].circuit;
        let Some((mask, from)) = self.pending(position)?.mask.take() else {
            return refuse(which, "registers a mask twice".into());
        };
        Ok(Slotted::Paged(
            registry.register_mask(mask),
            Registration::FinalMask(from),
        ))
    }
}

/// Traces one side's internal circuits, whole or in pages, and keeps the
/// polynomials the pages add to the extension.
pub struct Prover<F: Field, R: Rank> {
    captured: Vec<[F; 4]>,
    scalar_rxs: Vec<sparse::Polynomial<F, R>>,
    public: Vec<F>,
    next_member: usize,
    deferred: Deferred<F>,
    placements: Vec<Placement>,
    /// The pages the circuits were cut into where they were registered.
    plans: Plans<F>,
    /// The pages' polynomials before each circuit's last, by paged circuit.
    pages: Vec<Option<Vec<sparse::Polynomial<F, R>>>>,
    /// The carry stage's polynomial, by paged circuit.
    carries: Vec<Option<sparse::Polynomial<F, R>>>,
    /// The registry index of an internal circuit's own slot, and of an
    /// extension circuit, on the prover's side of its profile.
    own: fn(Circuit) -> CircuitIndex,
    extension: fn(u32) -> CircuitIndex,
}

impl<F: Field, R: Rank> Prover<F, R> {
    /// A prover for one side of profile `P`, which pages the circuits as
    /// `plans` holds them.
    pub(crate) fn new<P: Profile>(nested: bool, plans: &Plans<F>) -> Self {
        let placements = placements::<P>(nested);
        Prover {
            captured: Vec::new(),
            scalar_rxs: Vec::new(),
            public: Vec::new(),
            next_member: 0,
            deferred: Deferred::default(),
            pages: placements.iter().map(|_| None).collect(),
            carries: placements.iter().map(|_| None).collect(),
            plans: plans.clone(),
            placements,
            own: Circuit::own::<P>,
            extension: if nested {
                |circuit| {
                    nested::InternalCircuitIndex::ExtensionCircuit(circuit).circuit_index::<P>()
                }
            } else {
                |circuit| {
                    native::InternalCircuitIndex::ExtensionCircuit(circuit).circuit_index::<P>()
                }
            },
        }
    }

    pub(crate) fn take_scalars(&mut self) -> Vec<sparse::Polynomial<F, R>> {
        core::mem::take(&mut self.scalar_rxs)
    }

    /// Supply the next logical scalar operation. Only the last operation of
    /// a physical page produces a trace commitment.
    pub(crate) fn scalar<'source, S, RNG>(
        &mut self,
        circuit: MultiStage<F, R, S>,
        registry: &Registry<'_, F, R>,
        witness: impl Fn() -> S::Witness<'source>,
        rng: &mut RNG,
    ) -> Result<S::Aux<'source>>
    where
        S: Pageable<F, R> + Pinned,
        RNG: CryptoRng,
    {
        let which = circuit.inner().which();
        if let Some(group) = self
            .plans
            .generated
            .iter()
            .find(|page| page.members.contains(&which))
        {
            if group.members.get(self.next_member) != Some(&which) {
                return refuse(which, "fold witness operation is out of order".into());
            }
            let (gates, public, aux) =
                ragu_circuits::paging::composition::capture_section(&circuit, witness())?;
            self.captured.extend(gates);
            if group.public == which {
                self.public = public;
            }
            self.next_member += 1;
            if self.next_member == group.members.len() {
                let trace = group
                    .page
                    .trace((&self.captured, &self.public))?
                    .into_output();
                self.next_member = 0;
                self.captured.clear();
                self.public.clear();
                self.scalar_rxs
                    .push(registry.assemble(&trace, (self.own)(which), rng)?);
            }
            return Ok(aux);
        }
        let (rx, aux) = self.prove(circuit, registry, witness, rng)?;
        self.scalar_rxs.push(rx);
        Ok(aux)
    }

    /// Traces internal circuit `circuit` and assembles its polynomial: the
    /// circuit's own, or its last page's in its place and the other pages'
    /// at their extension circuits. `witness` is asked for once, or twice
    /// for a circuit in pages. During registration and proving, the paged
    /// branch is compiled only for a circuit its profile pages.
    ///
    /// # Errors
    ///
    /// Propagates any error from cutting, tracing or assembling.
    pub fn prove<'source, S, RNG>(
        &mut self,
        circuit: MultiStage<F, R, S>,
        registry: &Registry<'_, F, R>,
        witness: impl Fn() -> S::Witness<'source>,
        rng: &mut RNG,
    ) -> Result<(sparse::Polynomial<F, R>, S::Aux<'source>)>
    where
        S: Pageable<F, R> + Pinned,
        RNG: CryptoRng,
    {
        if const { S::PAGED } {
            self.paged(circuit, registry, witness, rng)
        } else {
            let own = (self.own)(circuit.inner().which());
            let (trace, aux) = self
                .plans
                .trace_sequential(circuit, witness(), &mut self.deferred)?
                .into_parts();
            Ok((registry.assemble(&trace, own, rng)?, aux))
        }
    }

    /// Traces a paged circuit: each page, and the carry stage's values.
    fn paged<'source, S, RNG>(
        &mut self,
        circuit: MultiStage<F, R, S>,
        registry: &Registry<'_, F, R>,
        witness: impl Fn() -> S::Witness<'source>,
        rng: &mut RNG,
    ) -> Result<(sparse::Polynomial<F, R>, S::Aux<'source>)>
    where
        S: Pageable<F, R> + Pinned,
        RNG: CryptoRng,
    {
        let which = circuit.inner().which();
        let (own, extension) = ((self.own)(which), self.extension);
        let position = placed::<S>(&self.placements, which)?;
        let placement = &self.placements[position];
        let paged = match self.plans.fuse.get(position) {
            Some(Some(planned)) => Pages::planned(circuit, planned),
            _ => split(which, circuit, S::COUNT.num_pages())?,
        };
        held_to_pin(which, &paged)?;

        // One walk of the circuit gives every page before the last the
        // values of its gates, and the carry stage its values; the last
        // page walks it once more, for the public output.
        let captured = paged.capture(witness())?;
        let mut pages = Vec::with_capacity(placement.circuits.len());
        for (page, circuit) in placement.circuits.clone().enumerate() {
            let trace = paged.trace_page(page, &captured.pages[page])?;
            pages.push(registry.assemble(&trace, extension(circuit), &mut *rng)?);
        }
        let (last, aux) = paged.trace_last(witness())?.into_parts();
        let last = registry.assemble(&last, own, &mut *rng)?;
        let carry = paged.carry_rx(Blind::random(&mut *rng), &captured.carry)?;
        self.carries[position] = Some(carry);
        self.pages[position] = Some(pages);
        Ok((last, aux))
    }

    /// Appends the pages' and the carry stages' polynomials to the
    /// extension's, in the order of their slots.
    ///
    /// # Errors
    ///
    /// Fails if a paged circuit was not proven.
    pub(crate) fn finish(self, rxs: &mut ExtensionRxs<F, R>) -> Result<()> {
        if self.next_member != 0 || !self.deferred.is_empty() {
            return Err(Error::Initialization(
                "fold ended before deferred gates reached their page".into(),
            ));
        }
        for ((placement, pages), carry) in self.placements.iter().zip(self.pages).zip(self.carries)
        {
            let (Some(pages), Some(carry)) = (pages, carry) else {
                return refuse(placement.circuit, "was not proven".into());
            };
            rxs.circuits.extend(pages);
            rxs.stages.push(carry);
        }
        Ok(())
    }
}

/// Validate the complete public output and all transcript events on one
/// recording, before any physical page assignment.
pub(crate) fn check_source_public<
    F: Field,
    R: Rank,
    S: ragu_circuits::staging::MultiStageCircuit<F, R>,
>(
    source: &MultiStage<F, R, S>,
    nested: bool,
    extra: usize,
) -> Result<()> {
    let mut schema = Vec::new();
    if nested {
        nested::unified::Coverage::default()
            .for_each_slot(|name, _, width| schema.push((name, width)));
    } else {
        native::unified::Coverage::default()
            .for_each_slot(|name, _, width| schema.push((name, width)));
    }
    let events = if nested {
        Vec::new()
    } else {
        [Circuit::Hashes1.transcript(), Circuit::Hashes2.transcript()].concat()
    };
    let owners =
        ragu_circuits::paging::check_public_transcript(source, &schema, extra, !nested, &events)?;
    if !owners
        .iter()
        .copied()
        .eq(schema.iter().map(|&(name, _)| name))
    {
        return Err(Error::Initialization(
            "incomplete monolithic fold output".into(),
        ));
    }
    Ok(())
}

/// Record and cut the two single-program folds at the given recursive input
/// shape. Each side gets a fresh registry containing only the checked pages.
/// The two page counts and carry capacity are census inputs.
#[cfg(feature = "test-utils")]
pub fn monolithic_fold_census<
    C: super::ProfiledCycle,
    R: Rank,
    const H: usize,
    const CAPACITY: usize,
>(
    params: &C::Params,
    application_steps: usize,
    counts: [usize; 2],
) -> Result<[ragu_circuits::paging::PagingReport; 2]> {
    use ragu_primitives::vec::ConstLen;
    let domain = native::total_circuit_counts::<C::Profile>(application_steps).1;
    let native = MultiStage::new(native::fold::Relation::<C, R, H, ConstLen<CAPACITY>>::new(
        params, domain,
    ));
    let nested = MultiStage::new(nested::fold::Relation::<
        C::HostCurve,
        R,
        C::Profile,
        ConstLen<CAPACITY>,
    >::new());
    native::fold::check(&native)?;
    nested::fold::check(&nested)?;
    Ok([
        measure_native_fold::<_, R, _, C::Profile>(native, counts[0])?.1,
        measure_nested_fold::<C, R, _>(nested, counts[1])?.1,
    ])
}

#[cfg(feature = "test-utils")]
type MeasuredFold = (
    ragu_circuits::paging::Layout,
    ragu_circuits::paging::PagingReport,
    [u8; 32],
);

#[cfg(feature = "test-utils")]
fn registered_fold<F: Field, R: Rank>(
    registry: RegistryBuilder<'_, F, R>,
    plan: Planned<F>,
    layout: ragu_circuits::paging::Layout,
) -> Result<MeasuredFold> {
    if registry.num_internal_circuits() != layout.num_pages() {
        return Err(Error::Initialization(
            "monolithic census registry contains unexpected circuits".into(),
        ));
    }
    let digest = layout.registry_digest(registry.finalize()?.tag());
    Ok((layout, plan.report().clone(), digest))
}

#[cfg(feature = "test-utils")]
fn measure_native_fold<F: Field, R: Rank, S: Pageable<F, R>, P: Profile>(
    source: MultiStage<F, R, S>,
    count: usize,
) -> Result<MeasuredFold> {
    let mut registrar = Registrar::new::<P>(false, 0);
    let registry = registrar.register_monolith(RegistryBuilder::new(), source, count)?;
    let plan = registrar.plans.monolithic.expect("registered fold");
    let layout = plan.layout().clone();
    registered_fold(registry, plan, layout)
}

#[cfg(feature = "test-utils")]
fn measure_nested_fold<C: super::ProfiledCycle, R: Rank, Carry: Len>(
    source: MultiStage<
        C::ScalarField,
        R,
        nested::fold::Relation<C::HostCurve, R, C::Profile, Carry>,
    >,
    count: usize,
) -> Result<MeasuredFold> {
    let (registry, plan, host) =
        Pages::register_with_prefix::<nested::PointsStage<C::HostCurve, C::Profile>, _>(
            source,
            count,
            C::Profile::NESTED_PREFIX_PAGES,
            nested::fold::preamble_path::<C::HostCurve, R, C::Profile>(),
            ragu_circuits::paging::Ancestor::here().parent(),
            RegistryBuilder::new(),
        )?;
    let mut layout = plan.layout().clone();
    layout.carry = host.carry_gates();
    layout.limit = R::blind_gate();
    let (layout, _, digest) = registered_fold(registry, plan, layout)?;
    Ok((layout, host.report().clone(), digest))
}

#[cfg(feature = "test-utils")]
fn size_fold<F: Field, R: Rank, S: Pageable<F, R>>(
    name: &'static str,
    count: PageCount,
    solve: bool,
    source: impl Fn() -> MultiStage<F, R, S>,
    measure: impl Fn(MultiStage<F, R, S>, usize) -> Result<MeasuredFold>,
) -> Result<Sizing> {
    let (gates, constraints) = ragu_circuits::paging::size(&source())?;
    let stages = ragu_circuits::paging::Stages::of::<F, R, S>();
    let cut = |n| measure(source(), n);
    let (pages, digest) = match cut(count.num_pages()) {
        Ok((layout, report, digest)) => (Ok((layout, report)), Some(digest)),
        Err(e) => (Err(format!("{e:?}")), None),
    };
    let fewest = solve
        .then(|| fewest(count.num_pages(), pages.is_ok(), |n| cut(n).is_ok()))
        .flatten();
    Ok(Sizing {
        name,
        count,
        gates,
        constraints,
        own: gates - stages.own_start(),
        stages: stages.spans,
        pages,
        digest,
        fewest,
        unbounded: None,
    })
}

#[cfg(feature = "test-utils")]
fn native_fold_size<C: super::ProfiledCycle, R: Rank, const H: usize>(
    params: &C::Params,
    steps: usize,
    count: PageCount,
    solve: bool,
) -> Result<Sizing> {
    let domain = native::total_circuit_counts::<C::Profile>(steps).1;
    let source = || {
        MultiStage::new(
            native::fold::Relation::<C, R, H, CarrySlots<C::Profile, 0>>::new(params, domain),
        )
    };
    native::fold::check(&source())?;
    size_fold(
        "native.fold",
        count,
        solve,
        source,
        measure_native_fold::<_, R, _, C::Profile>,
    )
}
#[cfg(feature = "test-utils")]
fn nested_fold_size<C: super::ProfiledCycle, R: Rank>(
    count: PageCount,
    solve: bool,
) -> Result<Sizing> {
    let source = || {
        MultiStage::new(nested::fold::Relation::<
            C::HostCurve,
            R,
            C::Profile,
            CarrySlots<C::Profile, 1>,
        >::new())
    };
    nested::fold::check(&source())?;
    size_fold(
        "nested.fold",
        count,
        solve,
        source,
        measure_nested_fold::<C, R, _>,
    )
}

/// Register candidate cuts at the profile's current child dimensions using
/// the production stage placement. Optionally search adjacent counts.
#[cfg(feature = "test-utils")]
pub fn size_monolithic_fold<C: super::ProfiledCycle, R: Rank, const H: usize>(
    params: &C::Params,
    steps: usize,
    counts: [usize; 2],
    solve: bool,
) -> Result<[Sizing; 2]> {
    let count = |i: usize| PageCount::new(counts[i]).carrying(C::Profile::FOLD_CARRY[i]);
    Ok([
        native_fold_size::<C, R, H>(params, steps, count(0), solve)?,
        nested_fold_size::<C, R>(count(1), solve)?,
    ])
}

/// Pack and register each complete fold in its own empty registry at the
/// selected profile's input dimensions. Only checked physical pages appear in
/// the result. This measures one iteration before updating recursive dimensions.
#[cfg(feature = "test-utils")]
#[allow(clippy::type_complexity)]
pub fn pack_fold<C: super::ProfiledCycle, R: Rank, const H: usize>(
    params: &C::Params,
    application_steps: usize,
) -> Result<(
    Vec<ragu_circuits::paging::composition::PageAssignment>,
    Vec<ragu_circuits::paging::composition::PageAssignment>,
)> {
    if C::Profile::FOLD_PAGES.is_some() {
        return Err(Error::Initialization(
            "constituent packing requires a constituent profile".into(),
        ));
    }
    C::Profile::check()?;
    let domain = native::total_circuit_counts::<C::Profile>(application_steps).1;
    let mut registrar = Registrar::new::<C::Profile>(false, H);
    let native =
        native::legacy_fold::record::<C, R, H>(&mut registrar, params, domain, Selection::Record)?
            .measure()?;
    let mut registrar = Registrar::new::<C::Profile>(true, 0);
    let nested =
        nested::legacy_fold::record::<C, R>(&mut registrar, Selection::Record)?.measure()?;
    Ok((native, nested))
}

/// Register the two fold sides at a candidate's own recursive shape. Used by
/// the offline wallet census to time just registration, without hashing the
/// registries or creating a bootstrap proof. The candidate has one application
/// step with no application-stage inputs or external source registries.
///
/// # Errors
/// Propagates any error in registering or checking either side.
#[cfg(feature = "test-utils")]
pub fn fold_census<C: super::ProfiledCycle, R: Rank, const H: usize>(
    params: &C::Params,
) -> Result<(Vec<Interval>, Vec<Interval>)> {
    census::<C, R, H>(params, Selection::Record, Selection::Record, None, None)
}

/// Expand a proposed pair of page tables at this candidate's own recursive
/// dimensions. Check the emitted relations, public targets and proof claims.
///
/// # Errors
/// Returns the registration diagnostic for an unrepresentable cut or shape.
#[cfg(feature = "test-utils")]
pub fn check_fold_cut<C: super::ProfiledCycle, R: Rank, const H: usize>(
    params: &C::Params,
    native: &[Interval],
    nested: &[Interval],
) -> Result<()> {
    census::<C, R, H>(
        params,
        Selection::Candidate(native.to_vec()),
        Selection::Candidate(nested.to_vec()),
        None,
        None,
    )
    .map(|_| ())
}

/// Record or load the fold of a profile whose online mesh refers to source
/// registries. Tags and domain sizes come from the same registries the proof
/// will open. Pass the recorded page ends to time one explicit load.
///
/// # Errors
/// Propagates any invalid stage, page, mesh or public binding.
#[cfg(feature = "test-utils")]
pub fn fold_census_with_sources<C: super::ProfiledCycle, R: Rank, const H: usize>(
    params: &C::Params,
    native: &Registry<'_, C::CircuitField, R>,
    nested: &Registry<'_, C::ScalarField, R>,
    pages: Option<(&[Interval], &[Interval])>,
) -> Result<(Vec<Interval>, Vec<Interval>)> {
    let (a, b) = pages.map_or((Selection::Record, Selection::Record), |(a, b)| {
        (
            Selection::Candidate(a.to_vec()),
            Selection::Candidate(b.to_vec()),
        )
    });
    census::<C, R, H>(
        params,
        a,
        b,
        Some((native.tag(), native.log2_domain())),
        Some((nested.tag(), nested.log2_domain())),
    )
}

#[cfg(feature = "test-utils")]
fn census<C: super::ProfiledCycle, R: Rank, const H: usize>(
    params: &C::Params,
    native: Selection,
    nested: Selection,
    native_source: Option<(C::CircuitField, u32)>,
    nested_source: Option<(C::ScalarField, u32)>,
) -> Result<(Vec<Interval>, Vec<Interval>)> {
    if C::Profile::FOLD_PAGES.is_some() {
        return Err(Error::Initialization(
            "an interval recipe cannot select a monolithic fold; use the monolithic fold census"
                .into(),
        ));
    }
    let (native_tag, native_domain) = native_source.unzip();
    let (nested_tag, nested_domain) = nested_source.unzip();
    let domain = native::total_circuit_counts::<C::Profile>(1).1;
    let (_, native) = native::register_all::<C, R, H>(
        RegistryBuilder::new(),
        params,
        domain,
        0,
        native_tag,
        native_domain,
        native,
    )?;
    let (_, nested) = nested::register_all::<C, R>(
        RegistryBuilder::new(),
        params,
        nested_tag,
        nested_domain,
        nested,
    )?;
    Ok((native.intervals, nested.intervals))
}

/// Format the checked ends from [`fold_census`] as the Rust tables consumed
/// by the profile. The target order comes from the registered claim schemas.
///
/// # Errors
/// Reports a mismatch between the profile's interval and target counts.
#[cfg(feature = "test-utils")]
pub fn format_fold_recipe<P: Profile>(native: &[Interval], nested: &[Interval]) -> Result<String> {
    use core::fmt::Write;
    let mut out = String::new();
    let mut table = |name: &str, intervals: &[Interval], targets: Vec<Target>| -> Result<()> {
        if intervals.len() != targets.len() {
            return Err(Error::Initialization(
                "census page and target counts differ".into(),
            ));
        }
        writeln!(out, "const {name}: &[Entry] = &pages([").expect("formatting a string");
        for (cut, target) in intervals.iter().zip(targets) {
            writeln!(out, "    ({}, {}, {target:?}),", cut.end, cut.terminal)
                .expect("formatting a string");
        }
        out.push_str("]);\n");
        Ok(())
    };
    table("NATIVE", native, Circuit::native_targets::<P>().collect())?;
    table("NESTED", nested, Circuit::nested_targets::<P>().collect())?;
    Ok(out)
}

/// How one of the fuse's internal circuits sizes up, and what its profile
/// pins for it.
#[cfg(feature = "test-utils")]
#[derive(Clone, Debug)]
pub struct Sizing {
    /// The circuit's name.
    pub name: &'static str,
    /// Its gates, the SYSTEM gate and its stages' included.
    pub gates: usize,
    /// Its constraints.
    pub constraints: usize,
    /// The gates of the stages it reserves, in the order it reserves them.
    pub stages: Vec<Range<usize>>,
    /// The gates of its own, past its stages.
    pub own: usize,
    /// What its profile pins for it.
    pub count: PageCount,
    /// The layout of its pages and how it spreads over them, checked
    /// against the circuit: the error if it does not cut or the pages'
    /// constraints are not its own.
    pub pages: core::result::Result<
        (
            ragu_circuits::paging::Layout,
            ragu_circuits::paging::PagingReport,
        ),
        String,
    >,
    /// A digest of its pages as a registry holds them
    /// ([`Pages::digest`]), where it cuts: what tells one cut of the
    /// circuit from another.
    pub digest: Option<[u8; 32]>,
    /// For a circuit that does not cut: how it would spread over the same
    /// pages in polynomials of [`SLACK`] more gates, if it then cuts, which
    /// tells what its pages are short of.
    pub unbounded: Option<ragu_circuits::paging::PagingReport>,
    /// Where the census was asked for them, the fewest pages the circuit
    /// cuts in; nothing if it does not cut in [`RAISES`] more than its
    /// count's. They are the fewest for the profile as it is: a profile that
    /// takes them has fewer polynomials, which its circuits then cut with
    /// too, and may then cut in fewer still.
    pub fewest: Option<usize>,
}

/// How many more pages a census tries for a circuit that does not cut,
/// where it is asked for the fewest.
#[cfg(feature = "test-utils")]
pub const RAISES: usize = 16;

/// Tries adjacent counts until one fits, then descends until the first failure.
#[cfg(feature = "test-utils")]
fn fewest(mut pages: usize, mut fits: bool, cuts: impl Fn(usize) -> bool) -> Option<usize> {
    let mut raises = 0;
    while !fits {
        if raises == RAISES {
            return None;
        }
        raises += 1;
        pages += 1;
        fits = cuts(pages);
    }
    while pages > 1 && cuts(pages - 1) {
        pages -= 1;
    }
    Some(pages)
}

/// The gates past a polynomial's that a census gives the pages of a circuit
/// that does not cut, to tell what they are short of.
#[cfg(feature = "test-utils")]
pub const SLACK: usize = 600;

/// Sizes one of a profile's extension circuits in pages, as [`sized`] does
/// one of the fuse's. Its pages are registered as they are checked
/// ([`ExtensionPages`]), the last with the zero the circuit ends its output
/// with, so what is sized is what a registry takes.
#[cfg(feature = "test-utils")]
pub(crate) fn sized_extension<F: Field, R: Rank, S: Pageable<F, R>>(
    name: &'static str,
    count: PageCount,
    solve: bool,
    circuit: MultiStage<F, R, S>,
) -> Result<Sizing> {
    sized(name, count, (&[], solve), circuit)
}

/// Sizes `circuit`, an unpaged circuit named `name`, and cuts it as `count`
/// pins, or as `counts` says if they name it; with `solve` finds the
/// fewest pages it cuts in ([`Sizing::fewest`]).
#[cfg(feature = "test-utils")]
fn sized<F: Field, R: Rank, S: Pageable<F, R>>(
    name: &'static str,
    count: PageCount,
    (counts, solve): (&[(&'static str, PageCount)], bool),
    circuit: MultiStage<F, R, S>,
) -> Result<Sizing> {
    let circuit = alloc::sync::Arc::new(circuit);
    let count = counts
        .iter()
        .find(|(of, _)| *of == name)
        .map_or(count, |&(_, count)| count);
    let (gates, constraints) = ragu_circuits::paging::size(&*circuit)?;
    let stages = ragu_circuits::paging::Stages::of::<F, R, S>();
    let accepted = |pages| -> Result<_> {
        let checked = split(name, circuit.clone(), pages)?.check()?;
        let paged = checked.pages();
        let digest = paged.digest()?;
        Ok(((paged.layout().clone(), paged.report().clone()), digest))
    };
    let (pages, digest) = match accepted(count.num_pages()) {
        Ok((pages, digest)) => (Ok(pages), Some(digest)),
        Err(error) => (Err(format!("{error:?}")), None),
    };
    let fewest = solve
        .then(|| fewest(count.num_pages(), pages.is_ok(), |n| accepted(n).is_ok()))
        .flatten();
    let unbounded = match pages {
        Ok(_) => None,
        Err(_) => split_within(name, circuit, count.num_pages(), R::blind_gate() + SLACK)
            .ok()
            .map(|paged| paged.report().clone()),
    };
    Ok(Sizing {
        name,
        gates,
        constraints,
        own: gates.saturating_sub(stages.own_start()),
        stages: stages.spans,
        count,
        pages,
        digest,
        unbounded,
        fewest,
    })
}

/// Sizes the native internal circuits of cycle `C`'s profile at rank `R`
/// and cuts each as the profile does, or as `cuts` says for the circuits it
/// names, and with `fewest` finds the fewest pages each cuts in
/// ([`Sizing::fewest`]). The circuits are only walked, so a profile need
/// not fit the rank.
///
/// # Errors
///
/// Propagates any error from walking a circuit.
#[cfg(feature = "test-utils")]
pub fn native_census<C: super::ProfiledCycle, R: Rank, const HEADER_SIZE: usize>(
    params: &C::Params,
    num_application_steps: usize,
    counts: &[(&'static str, PageCount)],
    fewest: bool,
) -> Result<Vec<Sizing>> {
    if let Some(pages) = C::Profile::FOLD_PAGES {
        let count = PageCount::new(pages[0]).carrying(C::Profile::FOLD_CARRY[0]);
        let count = counts
            .iter()
            .find(|(name, _)| *name == "native.fold")
            .map_or(count, |&(_, n)| n);
        if count.carry() != C::Profile::FOLD_CARRY[0] {
            return Err(Error::Initialization(
                "carry capacity differs from the source's reservation".into(),
            ));
        }
        return Ok(vec![native_fold_size::<C, R, HEADER_SIZE>(
            params,
            num_application_steps,
            count,
            fewest,
        )?]);
    }
    let counts = (counts, fewest);
    use native::circuits;

    let pages = C::Profile::PAGE_COUNTS;

    type Revdot<C> = native::RevdotParameters<<C as super::ProfiledCycle>::Profile>;
    let log2_circuits = native::total_circuit_counts::<C::Profile>(num_application_steps).1;
    let mut census = vec![
        sized(
            "native.hashes_1",
            pages.hashes_1,
            counts,
            circuits::hashes_1::Circuit::<C, R, HEADER_SIZE, Revdot<C>>::new(params, log2_circuits),
        )?,
        sized(
            "native.hashes_2",
            pages.hashes_2,
            counts,
            circuits::hashes_2::Circuit::<C, R, HEADER_SIZE, Revdot<C>>::new(params),
        )?,
        sized(
            "native.collapse",
            pages.collapse,
            counts,
            circuits::collapse::Circuit::<C, R, HEADER_SIZE, Revdot<C>>::new(),
        )?,
        sized(
            "native.compute_v",
            pages.compute_v,
            counts,
            circuits::compute_v::Circuit::<C, R, HEADER_SIZE>::new(),
        )?,
    ];
    // The binding circuits read different stages: each is sized.
    const BINDERS: [&str; native::NUM_BINDERS] = [
        "native.bind_challenges_0",
        "native.bind_challenges_1",
        "native.bind_challenges_2",
        "native.bind_challenges_3",
    ];
    for (k, name) in BINDERS.into_iter().enumerate() {
        census.push(crate::with_binder!(
            k,
            C,
            R,
            HEADER_SIZE,
            params,
            |circuit| sized(name, pages.bind_challenges, counts, circuit)?
        ));
    }
    census.push(sized(
        "native.bind_beta",
        pages.bind_beta,
        counts,
        circuits::bind_beta::Circuit::<C, R, HEADER_SIZE>::new(params),
    )?);
    census.push(sized(
        "native.bind_endoscalar",
        pages.bind_endoscalar,
        counts,
        circuits::bind_endoscalar::Circuit::<C, R>::new(),
    )?);
    census.push(sized(
        "native.endoscaling_step",
        pages.endoscaling_step,
        counts,
        circuits::endoscaling_step::Circuit::<C, R>::new(0),
    )?);
    Ok(census)
}

/// Sizes the nested internal circuits of cycle `C`'s profile at rank `R`,
/// as [`native_census`] does the native ones.
///
/// # Errors
///
/// Propagates any error from walking a circuit.
#[cfg(feature = "test-utils")]
pub fn nested_census<C: super::ProfiledCycle, R: Rank>(
    counts: &[(&'static str, PageCount)],
    fewest: bool,
) -> Result<Vec<Sizing>> {
    if let Some(pages) = C::Profile::FOLD_PAGES {
        let count = PageCount::new(pages[1]).carrying(C::Profile::FOLD_CARRY[1]);
        let count = counts
            .iter()
            .find(|(name, _)| *name == "nested.fold")
            .map_or(count, |&(_, n)| n);
        if count.carry() != C::Profile::FOLD_CARRY[1] {
            return Err(Error::Initialization(
                "carry capacity differs from the source's reservation".into(),
            ));
        }
        return Ok(vec![nested_fold_size::<C, R>(count, fewest)?]);
    }
    let counts = (counts, fewest);
    use crate::internal::nested;

    let pages = C::Profile::PAGE_COUNTS;
    Ok(vec![
        sized(
            "nested.collapse",
            pages.nested_collapse,
            counts,
            MultiStage::new(nested::circuits::collapse::Circuit::<
                C::HostCurve,
                R,
                C::Profile,
            >::new()),
        )?,
        sized(
            "nested.compute_v",
            pages.nested_compute_v,
            counts,
            MultiStage::new(nested::circuits::compute_v::Circuit::<
                C::HostCurve,
                R,
                C::Profile,
            >::new()),
        )?,
        sized(
            "nested.endoscaling_step",
            pages.nested_endoscaling_step,
            counts,
            MultiStage::new(nested::EndoscalingStep::<C::HostCurve, R, C::Profile>::new(
                0,
            )),
        )?,
    ])
}

/// Sizes and checks every native walk step in index order. The ordinary
/// census represents the walk with its first step; this catches changes to
/// the last step's gate or carry layout as well.
///
/// # Errors
///
/// Propagates any error from walking a step. A cut failure is stored in
/// [`Sizing::pages`] so the caller can report all failed steps together.
#[cfg(feature = "test-utils")]
pub fn native_walk_census<C: super::ProfiledCycle, R: Rank>() -> Result<Vec<Sizing>> {
    if C::Profile::FOLD_PAGES.is_some() {
        return Ok(Vec::new());
    }
    let count = C::Profile::PAGE_COUNTS.endoscaling_step;
    (0..native::NumSteps::<C::Profile>::len())
        .map(|step| {
            sized(
                "native.endoscaling_step",
                count,
                (&[], false),
                native::circuits::endoscaling_step::Circuit::<C, R>::new(step),
            )
        })
        .collect()
}

/// Nested counterpart of [`native_walk_census`].
///
/// # Errors
///
/// As in [`native_walk_census`].
#[cfg(feature = "test-utils")]
pub fn nested_walk_census<C: super::ProfiledCycle, R: Rank>() -> Result<Vec<Sizing>> {
    if C::Profile::FOLD_PAGES.is_some() {
        return Ok(Vec::new());
    }
    let count = C::Profile::PAGE_COUNTS.nested_endoscaling_step;
    (0..nested::NumSteps::<C::Profile>::len())
        .map(|step| {
            sized(
                "nested.endoscaling_step",
                count,
                (&[], false),
                MultiStage::new(nested::EndoscalingStep::<C::HostCurve, R, C::Profile>::new(
                    step,
                )),
            )
        })
        .collect()
}

#[cfg(all(test, feature = "unstable-fuzzing"))]
#[path = "../../tests/profile_paging.rs"]
mod tests;
