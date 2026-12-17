//! Incremental DBSP differential trait & coherence resolution.
//!
//! Maintains indexed trait-impl, supertrait, coherence-conflict, and cached-goal relations under
//! signed Z-set deltas (`+1` insert, `-1` retract, or consolidated batch edits). Adding, editing,
//! or removing an impl checks coherence only within the overlapping `(trait_id, self_head)`
//! buckets (respecting [`ImplFlags::SCOPED`] and [`Permit`] rules), propagates affected pairs
//! through `SuperTraitTable` via semi-naive DBSP fixed-point iteration, and invalidates/re-solves
//! only the exact goals indexed in `GoalDepIndex`.
//!
//! ## Scope & Model Contract
//! - **Head-indexed candidate & supertrait-support model:** `ImplTable` buckets impls by
//!   `(trait_id, self_head)` (`SelfHeadKey`), matching concrete heads, numeric wildcard queries
//!   (`AnyInt`/`AnyFloat`), and `Blanket` impls. Each row's full metadata (including
//!   `header_digest`) is its Z-set identity; callers that need full generic-argument unification
//!   or where-clause obligation solving combine this incremental index with `crate::trait_goals`
//!   and `crate::coherence::overlap`.
//! - **Supertrait graph cycles:** `SuperTraitTable` supports arbitrary directed graphs (including
//!   diamonds and prevalidated coinductive cycles): reachability and semi-naive delta propagation
//!   deduplicate visited traits and always terminate cleanly.
//! - **Consolidated delta range:** Every raw batch is widened to `i128` during consolidation and
//!   must represent a valid `i32` net delta per distinct key before integration; overflowing or
//!   negative-weight batches are rejected atomically without mutating state.

#![blaze::sans_io]

use core::cmp::Ordering;
use core::fmt;

use blaze_hash::cap::{OrderMap, OrderSet, Set};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};

pub use crate::dbsp_impls::SelfHeadKey;
use crate::dbsp_impls::update_bucket;
use crate::coherence::Permit;
use crate::eval::Answer;
use crate::facts::{ImplFlags, ImplHeader, ImplPolarity, TraitDef, TraitFlags};
use crate::guarded::{Guarded, guard};
use crate::term::{Certainty, Def, Lang, Shape};

/// Signed multiplicity weight in a DBSP Z-set.
pub type ZWeight = i32;

fn narrow_weight(value: i128) -> Result<ZWeight, TraitDbspError> {
    ZWeight::try_from(value).map_err(|cause| TraitDbspError::WeightOutOfRange { value, cause })
}

/// Unique identifier of an `impl` item.
pub type ImplId = Def;

/// Unique identifier of a `trait` item.
pub type TraitId = Def;

/// Errors returned when validating or consolidating DBSP Z-set operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraitDbspError {
    /// A transaction requested a different allocator from the one owning the solver.
    StorageAllocatorMismatch,
    /// A weight addition, negation, or multiplication overflowed `i32` (or `i128` during merge).
    WeightOverflow,
    /// A consolidated value cannot be represented by a signed 32-bit weight.
    WeightOutOfRange { value: i128, cause: core::num::TryFromIntError },
    /// An impl row used a query-only numeric wildcard shape (`AnyInt` or `AnyFloat`).
    InvalidImplHead { impl_id: ImplId, head: SelfHeadKey },
    /// Integrating a delta would drive an impl row's multiplicity below zero.
    NegativeWeight { impl_id: ImplId },
    /// Integrating a supertrait delta would drive an edge's multiplicity below zero.
    NegativeSuperTraitWeight { edge: SuperTraitEdge },
    /// Two distinct active rows tried to occupy the same [`ImplId`] simultaneously.
    ConflictingImplId { impl_id: ImplId },
}

/// Simulation fault plants for DST controls (`testing` skill, rule 43).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TraitDbspPlant {
    #[default]
    None,
    /// Planted bug: skip semi-naive DBSP fixed-point propagation across `SuperTraitTable`.
    SkipSuperTraitDelta,
}

/// Compact canonical DBSP Z-set backed by a strictly sorted `(K, weight)` vector with no
/// zero-weight entries and no duplicate keys.
#[blaze::linear]
pub struct ZSet<K> {
    entries: Vec<(K, ZWeight)>,
}

impl<K: Copy + Ord> Default for ZSet<K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Copy + Ord> ZSet<K> {
    /// Creates an empty Z-set with zero allocations.
    pub const fn new() -> Self {
        Self { entries: Vec::new() }
    }

    /// Creates a singleton Z-set (empty if `weight == 0`).
    pub fn singleton(key: K, weight: ZWeight) -> Self using alloc: Alloc<'_> {
        if weight == 0 {
            return Self::new();
        }
        let mut entries = Vec::with_capacity(1);
        entries.push((key, weight));
        Self { entries }
    }

    /// Consolidates arbitrary unsorted `(key, weight)` pairs into a canonical sorted Z-set.
    ///
    /// Widens weights to `i128` while accumulating duplicates so cancelling batches produce the
    /// exact same result in every input order.
    pub fn from_entries(
        entries: impl IntoIterator<Item = (K, ZWeight)>,
    ) -> Result<Self, TraitDbspError> using alloc: Alloc<'_> {
        Self::from_wide_unsorted(entries.into_iter().map(|(k, w)| (k, i128::from(w))))
    }

    /// Number of nonzero entries in the Z-set's support.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the Z-set has empty support.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Borrowed slice of strictly sorted `(key, weight)` pairs (all weights nonzero).
    pub fn as_slice(&self) -> &[(K, ZWeight)] {
        self.entries.as_slice()
    }

    /// Iterator over strictly sorted `(key, weight)` pairs.
    pub fn iter(&self) -> core::slice::Iter<'_, (K, ZWeight)> {
        self.entries.as_slice().iter()
    }

    /// Looks up `key`'s signed weight in `O(log n)` time (`0` if absent).
    pub fn weight(&self, key: &K) -> ZWeight {
        match self.entries.as_slice().binary_search_by_key(key, |&(k, _)| k) {
            Ok(idx) => self.as_slice().get(idx).map_or(0, |entry| entry.1),
            Err(_) => 0,
        }
    }

    /// Clones this Z-set in the active allocator.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self { entries: self.entries.clone_in() }
    }

    /// Exact Z-set addition `self + other` in `O(|self| + |other|)` linear merge time.
    pub fn add(&self, other: &Self) -> Result<Self, TraitDbspError> using alloc: Alloc<'_> {
        Self::merge_signed(self.as_slice(), other.as_slice(), 1)
    }

    /// Exact Z-set negation `-self` in `O(|self|)` time.
    pub fn negate(&self) -> Result<Self, TraitDbspError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(
            Vec::<(K, ZWeight)>::with_capacity(self.len().min(4096)),
            move |v: Vec<(K, ZWeight)>| v.drop_with(alloc),
        );
        for &(key, weight) in self.as_slice() {
            let neg = weight.checked_neg().ok_or(TraitDbspError::WeightOverflow)?;
            out.push((key, neg));
        }
        Ok(Self { entries: LinearGuard::dismiss(out) })
    }

    /// DBSP integration operator `I`: `self <- self + delta`.
    ///
    /// Atomic on overflow: if any entry overflows `i32`, `self` is left unchanged.
    /// The caller must supply the same allocator that owns `self`.
    pub fn integrate(&mut self, delta: &Self) -> Result<(), TraitDbspError> using alloc: Alloc<'_> {
        if delta.is_empty() {
            return Ok(());
        }
        let merged = self.add(delta)?;
        replace_linear(self, merged).drop_with(alloc);
        Ok(())
    }

    /// DBSP differentiation operator `D`: returns `current - previous` in linear merge time.
    pub fn differentiate(previous: &Self, current: &Self) -> Result<Self, TraitDbspError>
    using alloc: Alloc<'_> {
        Self::merge_signed(current.as_slice(), previous.as_slice(), -1)
    }

    /// DBSP `distinct` support projection: maps every entry with `weight > 0` to `weight = 1`
    /// and drops entries with `weight <= 0`.
    pub fn distinct(&self) -> Self using alloc: Alloc<'_> {
        let mut out = Vec::with_capacity(self.len().min(4096));
        for &(key, weight) in self.as_slice() {
            if weight > 0 {
                out.push((key, 1));
            }
        }
        Self { entries: out }
    }

    fn merge_signed(
        lhs: &[(K, ZWeight)],
        rhs: &[(K, ZWeight)],
        rhs_sign: i64,
    ) -> Result<Self, TraitDbspError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(
            Vec::<(K, ZWeight)>::with_capacity(lhs.len().saturating_add(rhs.len()).min(4096)),
            move |v: Vec<(K, ZWeight)>| v.drop_with(alloc),
        );
        let (mut left, mut right) = (lhs, rhs);
        while let (Some((&(lk, lw), ls)), Some((&(rk, rw), rs))) = (left.split_first(), right.split_first()) {
            match lk.cmp(&rk) {
                Ordering::Less => {
                    out.push((lk, lw));
                    left = ls;
                }
                Ordering::Greater => {
                    let sum = rhs_sign * i64::from(rw);
                    let w = narrow_weight(i128::from(sum))?;
                    if w != 0 {
                        out.push((rk, w));
                    }
                    right = rs;
                }
                Ordering::Equal => {
                    let sum = i64::from(lw) + rhs_sign * i64::from(rw);
                    let w = narrow_weight(i128::from(sum))?;
                    if w != 0 {
                        out.push((lk, w));
                    }
                    left = ls;
                    right = rs;
                }
            }
        }
        for &entry in left {
            out.push(entry);
        }
        for &(rk, rw) in right {
            let sum = rhs_sign * i64::from(rw);
            let w = narrow_weight(i128::from(sum))?;
            if w != 0 {
                out.push((rk, w));
            }
        }
        Ok(Self { entries: LinearGuard::dismiss(out) })
    }

    fn from_wide_unsorted(
        entries: impl IntoIterator<Item = (K, i128)>,
    ) -> Result<Self, TraitDbspError> using alloc: Alloc<'_> {
        let mut wide = LinearGuard::new(
            Vec::<(K, i128)>::new(),
            move |v: Vec<(K, i128)>| v.drop_with(alloc),
        );
        for (k, w) in entries {
            if w != 0 {
                wide.push((k, w));
            }
        }
        wide.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let Some((&(mut cur_key, mut acc), rest)) = wide.as_slice().split_first() else {
            return Ok(Self::new());
        };
        let mut out = LinearGuard::new(
            Vec::<(K, ZWeight)>::with_capacity(wide.len().min(4096)),
            move |v: Vec<(K, ZWeight)>| v.drop_with(alloc),
        );
        for &(key, weight) in rest {
            if key == cur_key {
                acc = acc.checked_add(weight).ok_or(TraitDbspError::WeightOverflow)?;
            } else {
                if acc != 0 {
                    let w = narrow_weight(acc)?;
                    out.push((cur_key, w));
                }
                cur_key = key;
                acc = weight;
            }
        }
        if acc != 0 {
            let w = narrow_weight(acc)?;
            out.push((cur_key, w));
        }
        Ok(Self { entries: LinearGuard::dismiss(out) })
    }
}

impl<K: PartialEq> PartialEq for ZSet<K> {
    fn eq(&self, other: &Self) -> bool {
        self.entries.as_slice() == other.entries.as_slice()
    }
}

impl<K: Eq> Eq for ZSet<K> {}

impl<K: fmt::Debug> fmt::Debug for ZSet<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.entries.as_slice().iter()).finish()
    }
}

impl<'a, K> DropWith<Alloc<'a>> for ZSet<K> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { entries } = self;
        entries.drop_with(alloc);
    }
}

/// Full relational join `A ⋈ B` over two sorted Z-sets.
pub fn zset_join<K1, K2, Out, P, F>(
    a: &ZSet<K1>,
    b: &ZSet<K2>,
    matches: P,
    project: F,
) -> Result<ZSet<Out>, TraitDbspError>
using alloc: Alloc<'_>
where
    K1: Copy + Ord,
    K2: Copy + Ord,
    Out: Copy + Ord,
    P: Fn(&K1, &K2) -> bool,
    F: Fn(K1, K2) -> Out,
{
    let mut wide = LinearGuard::new(
        Vec::<(Out, i128)>::new(),
        move |v: Vec<(Out, i128)>| v.drop_with(alloc),
    );
    append_join_product(&mut wide, a, b, &matches, &project);
    ZSet::from_wide_unsorted(wide.as_slice().iter().copied())
}

/// Exact DBSP bilinear incremental join:
/// `Δ(A ⋈ B) = (ΔA ⋈ B) + (A ⋈ ΔB) + (ΔA ⋈ ΔB)`.
pub fn bilinear_join<K1, K2, Out, P, F>(
    a: &ZSet<K1>,
    b: &ZSet<K2>,
    da: &ZSet<K1>,
    db: &ZSet<K2>,
    matches: P,
    project: F,
) -> Result<ZSet<Out>, TraitDbspError>
using alloc: Alloc<'_>
where
    K1: Copy + Ord,
    K2: Copy + Ord,
    Out: Copy + Ord,
    P: Fn(&K1, &K2) -> bool,
    F: Fn(K1, K2) -> Out,
{
    if da.is_empty() && db.is_empty() {
        return Ok(ZSet::new());
    }
    let mut wide = LinearGuard::new(
        Vec::<(Out, i128)>::new(),
        move |v: Vec<(Out, i128)>| v.drop_with(alloc),
    );
    append_join_product(&mut wide, da, b, &matches, &project);
    append_join_product(&mut wide, a, db, &matches, &project);
    append_join_product(&mut wide, da, db, &matches, &project);
    ZSet::from_wide_unsorted(wide.as_slice().iter().copied())
}

fn append_join_product<K1, K2, Out, P, F>(
    out: &mut Vec<(Out, i128)>,
    lhs: &ZSet<K1>,
    rhs: &ZSet<K2>,
    matches: &P,
    project: &F,
) using alloc: Alloc<'_>
where
    K1: Copy + Ord,
    K2: Copy + Ord,
    Out: Copy + Ord,
    P: Fn(&K1, &K2) -> bool,
    F: Fn(K1, K2) -> Out,
{
    if lhs.is_empty() || rhs.is_empty() {
        return;
    }
    for &(lk, lw) in lhs.as_slice() {
        for &(rk, rw) in rhs.as_slice() {
            if matches(&lk, &rk) {
                out.push((project(lk, rk), i128::from(lw) * i128::from(rw)));
            }
        }
    }
}

/// Trait metadata tracked by [`IncrementalTraitSolver`] for coherence and marker semantics.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TraitMeta {
    pub trait_id: TraitId,
    pub flags: TraitFlags,
    /// Inherited intrinsic soundness trait (`Copy`, `Drop`, `Destruct`, `Send`, `Sync`, `Unpin`):
    /// neither this trait nor any subtrait may be scoped with `ImplFlags::SCOPED`.
    pub intrinsic_inherited: bool,
    /// Root-only intrinsic sizedness trait (`Sized`, `MetaSized`, `PointeeSized`): this trait
    /// itself cannot be scoped, while ordinary behavioral subtraits declaring `trait T: Sized`
    /// remain scopable (matching [`crate::coherence::is_coherent_or_intrinsic`]).
    pub intrinsic_root_only: bool,
}

impl TraitMeta {
    /// Creates metadata for a non-intrinsic trait with explicit [`TraitFlags`].
    pub const fn new(trait_id: TraitId, flags: TraitFlags) -> Self {
        Self { trait_id, flags, intrinsic_inherited: false, intrinsic_root_only: false }
    }

    /// Derives [`TraitMeta`] directly from a solver [`TraitDef`].
    pub const fn from_trait_def(trait_id: TraitId, def: &TraitDef<'_>) -> Self {
        let intrinsic_inherited = matches!(
            def.lang,
            Some(Lang::Copy | Lang::Drop | Lang::Destruct | Lang::Send | Lang::Sync | Lang::Unpin)
        );
        let intrinsic_root_only = matches!(
            def.lang,
            Some(Lang::Sized | Lang::MetaSized | Lang::PointeeSized)
        );
        Self { trait_id, flags: def.flags, intrinsic_inherited, intrinsic_root_only }
    }

    const fn is_directly_coherent_as_root(self) -> bool {
        self.is_coherent_for_subtrait() || self.intrinsic_root_only
    }

    const fn is_coherent_for_subtrait(self) -> bool {
        self.flags.has(TraitFlags::COHERENT | TraitFlags::AUTO) || self.intrinsic_inherited
    }
}

/// A single impl row stored in `ImplTable`.
///
/// The full row is its Z-set identity: modifying an impl's polarity, flags, head, or header digest
/// is represented as `(-1, old_entry)` followed by `(+1, new_entry)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImplEntry {
    pub impl_id: ImplId,
    pub trait_id: TraitId,
    pub self_head: SelfHeadKey,
    pub polarity: ImplPolarity,
    pub flags: ImplFlags,
    pub header_digest: u64,
}

impl ImplEntry {
    /// Constructs an impl entry from explicit fields.
    pub const fn new(
        impl_id: ImplId,
        trait_id: TraitId,
        self_head: SelfHeadKey,
        polarity: ImplPolarity,
        flags: ImplFlags,
        header_digest: u64,
    ) -> Self {
        Self { impl_id, trait_id, self_head, polarity, flags, header_digest }
    }

    /// Constructs an impl entry from a solver [`ImplHeader`].
    pub const fn from_header(impl_id: ImplId, self_head: SelfHeadKey, header: ImplHeader<'_>) -> Self {
        Self {
            impl_id,
            trait_id: header.trait_,
            self_head,
            polarity: header.polarity,
            flags: header.flags,
            header_digest: header.digest,
        }
    }

    const fn polarity_rank(polarity: ImplPolarity) -> u8 {
        match polarity {
            ImplPolarity::Positive => 0,
            ImplPolarity::Negative => 1,
            ImplPolarity::Reservation => 2,
        }
    }

    const fn sort_key(self) -> (TraitId, SelfHeadKey, ImplId, u8, u16, u64) {
        (
            self.trait_id,
            self.self_head,
            self.impl_id,
            Self::polarity_rank(self.polarity),
            self.flags.0,
            self.header_digest,
        )
    }

    /// Whether this impl participates in ambient global trait selection.
    ///
    /// Scoped behavioral impls (`ImplFlags::SCOPED`) and reservation impls are excluded from
    /// ambient global selection (matching `trait_goals.rs` and `facts.rs`).
    const fn is_globally_selectable(self) -> bool {
        !self.flags.has(ImplFlags::SCOPED) && !matches!(self.polarity, ImplPolarity::Reservation)
    }
}

impl PartialOrd for ImplEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ImplEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        self.sort_key().cmp(&other.sort_key())
    }
}

/// A directed edge in `SuperTraitTable`: `sub_trait` declares `super_trait` (`trait Sub: Super`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SuperTraitEdge {
    pub sub_trait: TraitId,
    pub super_trait: TraitId,
}

impl SuperTraitEdge {
    pub const fn new(sub_trait: TraitId, super_trait: TraitId) -> Self {
        Self { sub_trait, super_trait }
    }
}

/// Key of a tracked trait goal in `ActiveGoalTable` and `GoalDepIndex`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GoalKey {
    pub goal_id: u64,
    pub trait_id: TraitId,
    pub self_head: SelfHeadKey,
}

impl GoalKey {
    pub const fn new(goal_id: u64, trait_id: TraitId, self_head: SelfHeadKey) -> Self {
        Self { goal_id, trait_id, self_head }
    }
}

/// Cached resolution outcome for a tracked trait goal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SolveOutcome {
    /// Proven by a unique global positive impl (or marker trait) with all transitive supertraits
    /// satisfied for the goal's self head.
    Proven { impl_id: ImplId },
    /// No matching global impl exists for the goal's `(trait_id, self_head)`.
    Unsatisfied,
    /// Explicitly disproven by a matching global negative impl (`!Trait`).
    Negative { impl_id: ImplId },
    /// The trait itself has a unique matching impl, but a required transitive supertrait is not
    /// satisfied for `self_head` (canonical minimum missing `TraitId`).
    MissingSuperTrait { impl_id: ImplId, missing_super: TraitId },
    /// Multiple non-marker or conflicting polarity candidates match (either on the trait itself
    /// or on a required transitive supertrait).
    Ambiguous,
}

impl SolveOutcome {
    /// Projects this structured outcome to the core solver's [`Answer`].
    pub const fn to_answer(self) -> Answer {
        match self {
            Self::Proven { .. } => Answer::Yes,
            Self::Ambiguous => Answer::Maybe(Certainty::Ambiguous),
            Self::Unsatisfied | Self::Negative { .. } | Self::MissingSuperTrait { .. } => Answer::No,
        }
    }
}

/// Canonical coherence conflict detected in an overlapping `(trait_id, self_head)` bucket.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoherenceConflict {
    /// Two overlapping impls of the same polarity are not permitted by `#[marker]`,
    /// `#[rustc_reservation_impl]`, or `#[blaze::scoped_impl]`.
    OverlappingImpls { trait_id: TraitId, impl_a: ImplId, impl_b: ImplId },
    /// A positive and a negative impl overlap (E0751, never permitted).
    PolarityConflict { trait_id: TraitId, impl_a: ImplId, impl_b: ImplId },
    /// A `#[blaze::scoped_impl]` targeted a coherent or intrinsic soundness trait (directly or
    /// through a transitive supertrait).
    ScopedCoherentTrait { trait_id: TraitId, impl_id: ImplId },
}

impl CoherenceConflict {
    /// Trait whose bucket owns this conflict.
    pub const fn trait_id(self) -> TraitId {
        match self {
            Self::OverlappingImpls { trait_id, .. }
            | Self::PolarityConflict { trait_id, .. }
            | Self::ScopedCoherentTrait { trait_id, .. } => trait_id,
        }
    }

    const fn overlapping(trait_id: TraitId, a: ImplId, b: ImplId) -> Self {
        let (impl_a, impl_b) = if a.0 <= b.0 { (a, b) } else { (b, a) };
        Self::OverlappingImpls { trait_id, impl_a, impl_b }
    }

    const fn polarity(trait_id: TraitId, a: ImplId, b: ImplId) -> Self {
        let (impl_a, impl_b) = if a.0 <= b.0 { (a, b) } else { (b, a) };
        Self::PolarityConflict { trait_id, impl_a, impl_b }
    }

    const fn impl_ids(self) -> (ImplId, Option<ImplId>) {
        match self {
            Self::OverlappingImpls { impl_a, impl_b, .. }
            | Self::PolarityConflict { impl_a, impl_b, .. } => (impl_a, Some(impl_b)),
            Self::ScopedCoherentTrait { impl_id, .. } => (impl_id, None),
        }
    }
}

/// One active goal whose cached [`SolveOutcome`] changed during an incremental delta.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DirtyAnswer {
    pub goal: GoalKey,
    pub before: SolveOutcome,
    pub after: SolveOutcome,
}

/// Borrowed signed impl delta (`+1` insert, `-1` retract, or batch edit) passed to
/// [`IncrementalTraitSolver::apply_impl_delta`].
#[derive(Clone, Copy, Debug)]
pub struct ImplDelta<'a> {
    entries: &'a [(ImplEntry, ZWeight)],
}

impl<'a> ImplDelta<'a> {
    /// Creates an impl delta borrowing a slice of `(ImplEntry, weight)` changes.
    pub const fn from_slice(entries: &'a [(ImplEntry, ZWeight)]) -> Self {
        Self { entries }
    }

    /// Creates an impl delta borrowing a canonical [`ZSet<ImplEntry>`].
    pub fn from_zset(zset: &'a ZSet<ImplEntry>) -> Self {
        Self { entries: zset.as_slice() }
    }

    /// Borrowed `(ImplEntry, weight)` slice.
    pub const fn as_slice(self) -> &'a [(ImplEntry, ZWeight)] {
        self.entries
    }

    pub const fn len(self) -> usize {
        self.entries.len()
    }

    pub const fn is_empty(self) -> bool {
        self.entries.is_empty()
    }
}

/// Borrowed signed supertrait delta passed to [`IncrementalTraitSolver::apply_supertrait_delta`].
#[derive(Clone, Copy, Debug)]
pub struct SuperTraitDelta<'a> {
    entries: &'a [(SuperTraitEdge, ZWeight)],
}

impl<'a> SuperTraitDelta<'a> {
    /// Creates a supertrait delta borrowing a slice of `(SuperTraitEdge, weight)` changes.
    pub const fn from_slice(entries: &'a [(SuperTraitEdge, ZWeight)]) -> Self {
        Self { entries }
    }

    /// Creates a supertrait delta borrowing a canonical [`ZSet<SuperTraitEdge>`].
    pub fn from_zset(zset: &'a ZSet<SuperTraitEdge>) -> Self {
        Self { entries: zset.as_slice() }
    }

    /// Borrowed `(SuperTraitEdge, weight)` slice.
    pub const fn as_slice(self) -> &'a [(SuperTraitEdge, ZWeight)] {
        self.entries
    }

    pub const fn len(self) -> usize {
        self.entries.len()
    }

    pub const fn is_empty(self) -> bool {
        self.entries.is_empty()
    }
}

/// Causal report returned by every incremental delta transaction.
#[blaze::linear]
pub struct DeltaReport {
    /// Exact count of cached active goals invalidated and re-evaluated by this delta.
    pub goals_recomputed: usize,
    /// Exact count of cached active goals left untouched (`active_goals - goals_recomputed`).
    pub goals_untouched: usize,
    /// Active coherence conflicts in the buckets touched by this delta, sorted canonically.
    pub coherence_conflicts: Vec<CoherenceConflict>,
    /// Active goals whose cached [`SolveOutcome`] changed (`before != after`), sorted by key.
    pub dirty_answers: Vec<DirtyAnswer>,
}

impl DeltaReport {
    const fn empty(goals_untouched: usize) -> Self {
        Self {
            goals_recomputed: 0,
            goals_untouched,
            coherence_conflicts: Vec::new(),
            dirty_answers: Vec::new(),
        }
    }
}

impl fmt::Debug for DeltaReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeltaReport")
            .field("goals_recomputed", &self.goals_recomputed)
            .field("goals_untouched", &self.goals_untouched)
            .field("coherence_conflicts", &self.coherence_conflicts.as_slice())
            .field("dirty_answers", &self.dirty_answers.as_slice())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for DeltaReport {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { coherence_conflicts, dirty_answers, .. } = self;
        coherence_conflicts.drop_with(alloc);
        dirty_answers.drop_with(alloc);
    }
}

/// Checks whether two overlapping impls of the same trait are permitted without a coherence
/// error, mirroring [`crate::coherence::permitted`].
pub const fn permit_overlap(
    a: ImplEntry,
    b: ImplEntry,
    trait_flags: TraitFlags,
    trait_is_coherent: bool,
) -> Option<Permit> {
    permit_classes(impl_class(a), impl_class(b), trait_flags, trait_is_coherent)
}

// These are the only impl fields consulted by overlap permission. Partition
// before joining so a permitted class pair never enumerates its product.
type ImplClass = (ImplPolarity, bool);

const fn impl_class(entry: ImplEntry) -> ImplClass {
    (entry.polarity, entry.flags.has(ImplFlags::SCOPED))
}

const fn permit_classes(
    a: ImplClass,
    b: ImplClass,
    trait_flags: TraitFlags,
    trait_is_coherent: bool,
) -> Option<Permit> {
    match (a.0, b.0) {
        (ImplPolarity::Reservation, _) | (_, ImplPolarity::Reservation) => Some(Permit::Reservation),
        (ImplPolarity::Positive, ImplPolarity::Negative)
        | (ImplPolarity::Negative, ImplPolarity::Positive) => None,
        (ImplPolarity::Positive, ImplPolarity::Positive)
        | (ImplPolarity::Negative, ImplPolarity::Negative) => {
            if (a.1 || b.1) && !trait_is_coherent {
                Some(Permit::ScopedImpl)
            } else if trait_flags.has(TraitFlags::MARKER) {
                Some(Permit::Marker)
            } else {
                None
            }
        }
    }
}

/// Classifies any pairwise coherence conflict between two distinct overlapping impls of one trait.
pub const fn classify_overlap_conflict(
    a: ImplEntry,
    b: ImplEntry,
    trait_flags: TraitFlags,
    trait_is_coherent: bool,
) -> Option<CoherenceConflict> {
    if permit_overlap(a, b, trait_flags, trait_is_coherent).is_some() {
        return None;
    }
    match (a.polarity, b.polarity) {
        (ImplPolarity::Positive, ImplPolarity::Negative)
        | (ImplPolarity::Negative, ImplPolarity::Positive) => {
            Some(CoherenceConflict::polarity(a.trait_id, a.impl_id, b.impl_id))
        }
        (ImplPolarity::Reservation, _) | (_, ImplPolarity::Reservation) => None,
        (ImplPolarity::Positive, ImplPolarity::Positive)
        | (ImplPolarity::Negative, ImplPolarity::Negative) => Some(CoherenceConflict::overlapping(a.trait_id, a.impl_id, b.impl_id)),
    }
}

const fn numeric_family(head: SelfHeadKey) -> Option<SelfHeadKey> {
    match head.0 {
        Shape::Int(_) | Shape::Uint(_) => Some(SelfHeadKey(Shape::AnyInt)),
        Shape::Float(_) => Some(SelfHeadKey(Shape::AnyFloat)),
        Shape::Pat | Shape::Bool | Shape::Char | Shape::Str | Shape::Never
        | Shape::Tuple(_) | Shape::Record(_, _) | Shape::Union(_) | Shape::Ref(_)
        | Shape::OutRef | Shape::Ptr(_) | Shape::Array | Shape::Slice | Shape::Adt(_)
        | Shape::Foreign(_) | Shape::FnDef(_) | Shape::FnPtr(_) | Shape::Closure(_)
        | Shape::Coroutine(_) | Shape::Dynamic(_) | Shape::AnyInt | Shape::AnyFloat
        | Shape::Blanket => None,
    }
}

const fn is_query_only_head(head: SelfHeadKey) -> bool {
    matches!(head.0, Shape::AnyInt | Shape::AnyFloat)
}

type TraitBuckets<'storage> = OrderMap<ImplClass, Guarded<'storage, TraitImplBucket<'storage>>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LocalMatch {
    None,
    Unique(ImplId),
    Negative(ImplId),
    Ambiguous,
}

#[blaze::linear]
struct TraitImplBucket<'storage> {
    by_head: OrderMap<SelfHeadKey, Guarded<'storage, OrderMap<ImplId, ImplEntry>>>,
    int_heads: OrderSet<SelfHeadKey>,
    float_heads: OrderSet<SelfHeadKey>,
}

impl<'storage> TraitImplBucket<'storage> {
    const fn new() -> Self {
        Self {
            by_head: OrderMap::new(),
            int_heads: OrderSet::new(),
            float_heads: OrderSet::new(),
        }
    }

    fn is_empty(&self) -> bool {
        self.by_head.is_empty()
    }

    fn insert(&mut self, entry: ImplEntry) using alloc: Alloc<'storage> {
        update_bucket(&mut self.by_head, entry.self_head, OrderMap::new, |bucket| {
            let _previous: Option<_> = bucket.insert(entry.impl_id, entry);
        });
        if matches!(entry.self_head.0, Shape::Int(_) | Shape::Uint(_)) {
            let _inserted: bool = self.int_heads.insert(entry.self_head);
        } else if matches!(entry.self_head.0, Shape::Float(_)) {
            let _inserted: bool = self.float_heads.insert(entry.self_head);
        }
    }

    fn remove(&mut self, head: SelfHeadKey, impl_id: ImplId) {
        if let Some(bucket) = self.by_head.get_mut(&head) {
            let _ = bucket.0.swap_remove(&impl_id);
            if bucket.0.is_empty() {
                let _ = self.by_head.swap_remove(&head);
                let _ = self.int_heads.swap_remove(&head);
                let _ = self.float_heads.swap_remove(&head);
            }
        }
    }

    fn visit_matching_head(&self, query: SelfHeadKey, mut visit: impl FnMut(ImplEntry)) {
        let mut visit_head = |head: SelfHeadKey| {
            if let Some(bucket) = self.by_head.get(&head) {
                for &entry in bucket.0.values() {
                    visit(entry);
                }
            }
        };
        if query.0 == Shape::AnyInt {
            for &head in self.int_heads.iter() {
                visit_head(head);
            }
        } else if query.0 == Shape::AnyFloat {
            for &head in self.float_heads.iter() {
                visit_head(head);
            }
        } else if query != SelfHeadKey::BLANKET {
            visit_head(query);
        }
        visit_head(SelfHeadKey::BLANKET);
    }

    fn visit_overlapping(&self, head: SelfHeadKey, mut visit: impl FnMut(ImplEntry)) {
        if head == SelfHeadKey::BLANKET {
            for bucket in self.by_head.values() {
                for &other in bucket.0.values() {
                    visit(other);
                }
            }
        } else {
            self.visit_matching_head(head, visit);
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for TraitImplBucket<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { by_head, int_heads, float_heads } = self;
        by_head.drop_with(alloc);
        int_heads.drop_with(alloc);
        float_heads.drop_with(alloc);
    }
}

/// Incremental DBSP differential trait & coherence solver.
///
/// Maintains four synchronized indexed relations:
/// - `ImplTable`: active impls indexed by `(trait_id, self_head) -> {impl_id -> ImplEntry}`
/// - `SuperTraitTable`: forward (`sub -> supers`) and reverse (`super -> subs`) supertrait graph
/// - `ActiveGoalTable`: tracked `GoalKey -> SolveOutcome` cache
/// - `GoalDepIndex`: reverse dependency index `(trait_id, self_head) -> affected goals`
///
/// Plus head-indexed coherence conflicts (`conflicts`, `impl_conflicts`, `trait_conflicts`,
/// `head_conflicts`) so adding, editing, or removing an impl touches only the overlapping buckets
/// and affected goals. Transactions must use the original storage allocator. Goal registration
/// and teardown reuse the allocator bound on the first mutation.
#[blaze::linear]
pub struct IncrementalTraitSolver<'storage> {
    // ImplTable + exact integrated Z-set weights.
    impl_weights: OrderMap<ImplEntry, ZWeight>,
    active_impls: OrderMap<ImplId, ImplEntry>,
    impl_table: OrderMap<TraitId, Guarded<'storage, TraitBuckets<'storage>>>,
    // SuperTraitTable + exact integrated Z-set weights.
    super_weights: OrderMap<SuperTraitEdge, ZWeight>,
    supers_of: OrderMap<TraitId, Guarded<'storage, OrderSet<TraitId>>>,
    subs_of: OrderMap<TraitId, Guarded<'storage, OrderSet<TraitId>>>,
    // Trait metadata (marker / coherent / intrinsic flags).
    // This guard survives the final retraction. Empty maps may still retain
    // capacity and must be grown and released with their original allocator.
    trait_meta: Option<Guarded<'storage, OrderMap<TraitId, TraitMeta>>>,
    // ActiveGoalTable & GoalDepIndex.
    active_goals: OrderMap<GoalKey, SolveOutcome>,
    goal_deps: OrderMap<(TraitId, SelfHeadKey), Guarded<'storage, OrderSet<GoalKey>>>,
    trait_goals: OrderMap<TraitId, Guarded<'storage, OrderSet<GoalKey>>>,
    // Incremental coherence conflict index.
    conflicts: OrderSet<CoherenceConflict>,
    impl_conflicts: OrderMap<ImplId, Guarded<'storage, OrderSet<CoherenceConflict>>>,
    trait_conflicts: OrderMap<TraitId, Guarded<'storage, OrderSet<CoherenceConflict>>>,
    head_conflicts: OrderMap<(TraitId, SelfHeadKey), Guarded<'storage, OrderSet<CoherenceConflict>>>,
}

impl Default for IncrementalTraitSolver<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'storage> IncrementalTraitSolver<'storage> {
    /// Creates an empty incremental trait solver with zero allocations.
    pub const fn new() -> Self {
        Self {
            impl_weights: OrderMap::new(),
            active_impls: OrderMap::new(),
            impl_table: OrderMap::new(),
            super_weights: OrderMap::new(),
            supers_of: OrderMap::new(),
            subs_of: OrderMap::new(),
            trait_meta: None,
            active_goals: OrderMap::new(),
            goal_deps: OrderMap::new(),
            trait_goals: OrderMap::new(),
            conflicts: OrderSet::new(),
            impl_conflicts: OrderMap::new(),
            trait_conflicts: OrderMap::new(),
            head_conflicts: OrderMap::new(),
        }
    }

    fn check_storage_alloc(&self, alloc: Alloc<'_>) -> Result<(), TraitDbspError> {
        if let Some(meta) = &self.trait_meta {
            if !meta.1.same(alloc) {
                return Err(TraitDbspError::StorageAllocatorMismatch);
            }
        }
        Ok(())
    }

    fn bind_storage(&mut self, alloc: Alloc<'storage>) -> &mut OrderMap<TraitId, TraitMeta> {
        &mut self.trait_meta.get_or_insert_with(|| guard(OrderMap::new(), alloc)).0
    }

    /// Signed integrated Z-set multiplicity of `entry` (`0` if inactive).
    pub fn impl_weight(&self, entry: &ImplEntry) -> ZWeight {
        self.impl_weights.get(entry).copied().unwrap_or(0)
    }

    /// Signed integrated Z-set multiplicity of a supertrait edge (`0` if inactive).
    pub fn supertrait_weight(&self, edge: &SuperTraitEdge) -> ZWeight {
        self.super_weights.get(edge).copied().unwrap_or(0)
    }

    /// Number of currently active impls in `ImplTable`.
    pub fn active_impl_count(&self) -> usize {
        self.active_impls.len()
    }

    /// Number of currently tracked goals in `ActiveGoalTable`.
    pub fn active_goal_count(&self) -> usize {
        self.active_goals.len()
    }

    /// Cached answer for a tracked goal (`None` if not registered).
    pub fn cached_answer(&self, goal: GoalKey) -> Option<SolveOutcome> {
        self.active_goals.get(&goal).copied()
    }

    /// Iterator over all currently active coherence conflicts across the solver.
    pub fn coherence_conflicts(&self) -> impl ExactSizeIterator<Item = CoherenceConflict> + '_ {
        self.conflicts.iter().copied()
    }

    /// Whether any coherence conflict currently exists.
    pub fn has_coherence_conflicts(&self) -> bool {
        !self.conflicts.is_empty()
    }

    /// Exports the current integrated `ImplTable` relation as a canonical sorted [`ZSet`].
    pub fn impl_zset(&self) -> Result<ZSet<ImplEntry>, TraitDbspError> using alloc: Alloc<'_> {
        ZSet::from_entries(self.impl_weights.iter().map(|(&k, &w)| (k, w)))
    }

    /// Exports the current integrated `SuperTraitTable` relation as a canonical sorted [`ZSet`].
    pub fn supertrait_zset(&self) -> Result<ZSet<SuperTraitEdge>, TraitDbspError>
    using alloc: Alloc<'_> {
        ZSet::from_entries(self.super_weights.iter().map(|(&k, &w)| (k, w)))
    }

    /// Registers or updates metadata for a trait (such as `TraitFlags::MARKER` or
    /// `TraitFlags::COHERENT`), incrementally refreshing coherence and affected goals only for
    /// the fields that actually changed.
    pub fn register_trait(&mut self, meta: TraitMeta) -> Result<DeltaReport, TraitDbspError>
    using alloc: Alloc<'storage> {
        self.register_trait_with_plant(meta, TraitDbspPlant::None)
    }

    /// Same as [`Self::register_trait`] with an explicit simulation fault plant.
    pub fn register_trait_with_plant(
        &mut self,
        meta: TraitMeta,
        plant: TraitDbspPlant,
    ) -> Result<DeltaReport, TraitDbspError> using alloc: Alloc<'storage> {
        self.check_storage_alloc(alloc)?;
        let prev = self.trait_meta_of(meta.trait_id);
        if prev == meta {
            return Ok(DeltaReport::empty(self.active_goals.len()));
        }
        let _previous: Option<_> = self.bind_storage(alloc).insert(meta.trait_id, meta);

        let marker_changed =
            prev.flags.has(TraitFlags::MARKER) != meta.flags.has(TraitFlags::MARKER);
        let inherited_coherence_changed =
            prev.is_coherent_for_subtrait() != meta.is_coherent_for_subtrait();
        let root_coherence_changed =
            prev.is_directly_coherent_as_root() != meta.is_directly_coherent_as_root();

        if !marker_changed && !inherited_coherence_changed && !root_coherence_changed {
            return Ok(DeltaReport::empty(self.active_goals.len()));
        }

        let mut seed_traits = LinearGuard::new(
            OrderSet::<TraitId>::new(),
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        let _inserted: bool = seed_traits.insert(meta.trait_id);

        // Selection goals depend on MARKER (propagated to subtraits because subtrait goals check
        // supertrait ambiguity/uniqueness). AUTO and COHERENT affect coherence of descendants;
        // root-only intrinsic affects coherence of this trait alone.
        let coherence_traits = if inherited_coherence_changed {
            self.propagate_subtraits(&seed_traits, plant)
        } else {
            let mut root_only = LinearGuard::new(
                OrderSet::<TraitId>::new(),
                move |v: OrderSet<TraitId>| v.drop_with(alloc),
            );
            let _inserted: bool = root_only.insert(meta.trait_id);
            LinearGuard::dismiss(root_only)
        };
        let coherence_traits = LinearGuard::new(
            coherence_traits,
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        for &tr in coherence_traits.iter() {
            self.rebuild_trait_conflicts(tr);
        }

        let selection_traits = if marker_changed {
            self.propagate_subtraits(&seed_traits, plant)
        } else {
            OrderSet::new()
        };
        let selection_traits = LinearGuard::new(
            selection_traits,
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        let empty_pairs = LinearGuard::new(
            OrderSet::<(TraitId, SelfHeadKey)>::new(),
            move |v: OrderSet<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );
        let report = self.recompute_affected_goals(
            &selection_traits,
            &empty_pairs,
            &coherence_traits,
            &coherence_traits,
            &empty_pairs,
        );
        Ok(report)
    }

    /// Registers a goal in `ActiveGoalTable` and `GoalDepIndex` (or returns its cached answer if
    /// already tracked).
    pub fn register_goal(&mut self, goal: GoalKey) -> SolveOutcome using alloc: Alloc<'storage> {
        if let Some(&cached) = self.active_goals.get(&goal) {
            return cached;
        }
        let storage = self.trait_meta.as_ref().map_or(alloc, |meta| meta.1);
        with alloc = storage {
            self.bind_storage(storage);
            let pair = (goal.trait_id, goal.self_head);
            let outcome = self.goal_deps.get(&pair)
                .and_then(|goals| goals.0.iter().next())
                .and_then(|first| self.active_goals.get(first))
                .copied()
                .unwrap_or_else(|| self.evaluate_goal_fresh(goal));
            let _previous: Option<_> = self.active_goals.insert(goal, outcome);
            update_bucket(&mut self.goal_deps, pair, OrderSet::new, |goals| goals.insert(goal));
            update_bucket(&mut self.trait_goals, goal.trait_id, OrderSet::new, |goals| goals.insert(goal));
            outcome
        }
    }

    /// Removes a goal from `ActiveGoalTable` and `GoalDepIndex`.
    pub fn unregister_goal(&mut self, goal: GoalKey) -> Option<SolveOutcome> {
        let prev = self.active_goals.swap_remove(&goal)?;
        if let Some(goals) = self.goal_deps.get_mut(&(goal.trait_id, goal.self_head)) {
            let _ = goals.0.swap_remove(&goal);
            if goals.0.is_empty() {
                let _ = self.goal_deps.swap_remove(&(goal.trait_id, goal.self_head));
            }
        }
        if let Some(goals) = self.trait_goals.get_mut(&goal.trait_id) {
            let _ = goals.0.swap_remove(&goal);
            if goals.0.is_empty() {
                let _ = self.trait_goals.swap_remove(&goal.trait_id);
            }
        }
        Some(prev)
    }

    /// Applies a signed Z-set batch of impl additions (`+1`), removals (`-1`), or replacements.
    ///
    /// Checks coherence strictly within the overlapping `(trait_id, self_head)` buckets,
    /// propagates affected `(trait_id, self_head)` keys through `SuperTraitTable` via semi-naive
    /// DBSP fixed-point iteration, and re-evaluates only the exact goals indexed in `GoalDepIndex`.
    pub fn apply_impl_delta(&mut self, delta: ImplDelta<'_>) -> Result<DeltaReport, TraitDbspError>
    using alloc: Alloc<'storage> {
        self.apply_impl_delta_with_plant(delta, TraitDbspPlant::None)
    }

    /// Same as [`Self::apply_impl_delta`] with an explicit simulation fault plant.
    pub fn apply_impl_delta_with_plant(
        &mut self,
        delta: ImplDelta<'_>,
        plant: TraitDbspPlant,
    ) -> Result<DeltaReport, TraitDbspError> using alloc: Alloc<'storage> {
        self.check_storage_alloc(alloc)?;
        let batch = ZSet::from_entries(delta.as_slice().iter().copied())?;
        let batch = LinearGuard::new(batch, move |v: ZSet<ImplEntry>| v.drop_with(alloc));
        if batch.is_empty() {
            return Ok(DeltaReport::empty(self.active_goals.len()));
        }

        // Phase 0: Validate the entire consolidated delta before mutating any state (atomic).
        let mut activating = LinearGuard::new(
            OrderSet::<ImplId>::new(),
            move |v: OrderSet<ImplId>| v.drop_with(alloc),
        );
        let mut retiring = LinearGuard::new(
            Set::<ImplId>::new(),
            move |v: Set<ImplId>| v.drop_with(alloc),
        );
        let mut duplicate: Option<ImplId> = None;
        for &(entry, weight) in batch.as_slice() {
            if is_query_only_head(entry.self_head) {
                return Err(TraitDbspError::InvalidImplHead {
                    impl_id: entry.impl_id,
                    head: entry.self_head,
                });
            }
            let old = self.impl_weight(&entry);
            let next = old.checked_add(weight).ok_or(TraitDbspError::WeightOverflow)?;
            if next < 0 {
                return Err(TraitDbspError::NegativeWeight { impl_id: entry.impl_id });
            }
            if old == 0 && next > 0 && !activating.insert(entry.impl_id) {
                // The batch is trait-major, so the first duplicate need not
                // be the least conflicting ID across new and existing rows.
                duplicate = Some(duplicate.map_or(entry.impl_id, |id| id.min(entry.impl_id)));
            }
            if old > 0 && next == 0 {
                let _inserted: bool = retiring.insert(entry.impl_id);
            }
        }
        if let Some(impl_id) = activating.iter().copied()
            .filter(|id| self.active_impls.contains_key(id) && !retiring.contains(id))
            .chain(duplicate)
            .min()
        {
            return Err(TraitDbspError::ConflictingImplId { impl_id });
        }

        self.bind_storage(alloc);
        // Phase 1: Integrate Z-set weights and separate coherence seeds from selection seeds.
        let mut inserted_entries = LinearGuard::new(
            Vec::<ImplEntry>::new(),
            move |v: Vec<ImplEntry>| v.drop_with(alloc),
        );
        let mut seed_pairs = LinearGuard::new(
            OrderSet::<(TraitId, SelfHeadKey)>::new(),
            move |v: OrderSet<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );
        let mut seed_blankets = LinearGuard::new(
            OrderSet::<TraitId>::new(),
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        let mut touched_traits = LinearGuard::new(
            OrderSet::<TraitId>::new(),
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        let mut touched_whole_traits = LinearGuard::new(
            OrderSet::<TraitId>::new(),
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        let mut touched_impl_heads = LinearGuard::new(
            OrderSet::<(TraitId, SelfHeadKey)>::new(),
            move |v: OrderSet<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );

        // Phase 1a: Apply all weight updates & retractions first so replacing an ImplId clears
        // its old bucket and old conflicts before inserting the new row.
        for &(entry, weight) in batch.as_slice() {
            let old = self.impl_weight(&entry);
            let next = old + weight;
            if next == 0 {
                let _ = self.impl_weights.swap_remove(&entry);
            } else {
                let _previous: Option<_> = self.impl_weights.insert(entry, next);
            }
            if old > 0 && next == 0 {
                self.retract_active_impl(entry);
                record_touched_impl(
                    entry,
                    &mut seed_pairs,
                    &mut seed_blankets,
                    &mut touched_traits,
                    &mut touched_whole_traits,
                    &mut touched_impl_heads,
                );
            } else if old == 0 && next > 0 {
                inserted_entries.push(entry);
                record_touched_impl(
                    entry,
                    &mut seed_pairs,
                    &mut seed_blankets,
                    &mut touched_traits,
                    &mut touched_whole_traits,
                    &mut touched_impl_heads,
                );
            }
        }

        // The consolidated batch is trait-major. Walk the supergraph at most
        // once per trait and compare each new pair when its second row arrives.
        let mut current = None;
        let mut coherent = false;
        for &entry in inserted_entries.as_slice() {
            if current != Some(entry.trait_id) {
                current = Some(entry.trait_id);
                coherent = self.is_trait_coherent(entry.trait_id);
            }
            self.check_coherence_for_impl(entry, coherent);
        }

        // Phase 3: Semi-naive DBSP fixed-point propagation over SuperTraitTable.
        let affected_blankets = self.propagate_subtraits(&seed_blankets, plant);
        let affected_blankets = LinearGuard::new(
            affected_blankets,
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        let affected_pairs = self.propagate_subtrait_pairs(&seed_pairs, &affected_blankets, plant);
        let affected_pairs = LinearGuard::new(
            affected_pairs,
            move |v: OrderSet<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );

        // Phase 4: Re-evaluate ONLY the exact affected goals in GoalDepIndex and build DeltaReport.
        let report = self.recompute_affected_goals(
            &affected_blankets,
            &affected_pairs,
            &touched_traits,
            &touched_whole_traits,
            &touched_impl_heads,
        );
        Ok(report)
    }

    /// Applies a signed Z-set delta of supertrait edges (`+1` add `Sub: Super`, `-1` remove).
    ///
    /// Propagates affected traits through `SuperTraitTable`, refreshes coherence for only those
    /// traits (since `TraitFlags::COHERENT` is inherited across supertraits), and re-evaluates
    /// only active goals on those traits.
    pub fn apply_supertrait_delta(
        &mut self,
        delta: SuperTraitDelta<'_>,
    ) -> Result<DeltaReport, TraitDbspError> using alloc: Alloc<'storage> {
        self.apply_supertrait_delta_with_plant(delta, TraitDbspPlant::None)
    }

    /// Same as [`Self::apply_supertrait_delta`] with an explicit simulation fault plant.
    pub fn apply_supertrait_delta_with_plant(
        &mut self,
        delta: SuperTraitDelta<'_>,
        plant: TraitDbspPlant,
    ) -> Result<DeltaReport, TraitDbspError> using alloc: Alloc<'storage> {
        self.check_storage_alloc(alloc)?;
        let batch = ZSet::from_entries(delta.as_slice().iter().copied())?;
        let batch = LinearGuard::new(batch, move |v: ZSet<SuperTraitEdge>| v.drop_with(alloc));
        if batch.is_empty() {
            return Ok(DeltaReport::empty(self.active_goals.len()));
        }

        for &(edge, weight) in batch.as_slice() {
            let old = self.supertrait_weight(&edge);
            let next = old.checked_add(weight).ok_or(TraitDbspError::WeightOverflow)?;
            if next < 0 {
                return Err(TraitDbspError::NegativeSuperTraitWeight { edge });
            }
        }

        let mut seed_traits = LinearGuard::new(
            OrderSet::<TraitId>::new(),
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        self.bind_storage(alloc);
        for &(edge, weight) in batch.as_slice() {
            let old = self.supertrait_weight(&edge);
            let next = old + weight;
            if next == 0 {
                let _ = self.super_weights.swap_remove(&edge);
            } else {
                let _previous: Option<_> = self.super_weights.insert(edge, next);
            }
            if old == 0 && next > 0 {
                update_bucket(&mut self.supers_of, edge.sub_trait, OrderSet::new, |supers| {
                    supers.insert(edge.super_trait)
                });
                update_bucket(&mut self.subs_of, edge.super_trait, OrderSet::new, |subs| {
                    subs.insert(edge.sub_trait)
                });
                let _inserted: bool = seed_traits.insert(edge.sub_trait);
            } else if old > 0 && next == 0 {
                let remove_sub = self.supers_of.get_mut(&edge.sub_trait).is_some_and(|supers| {
                    let _ = supers.0.swap_remove(&edge.super_trait);
                    supers.0.is_empty()
                });
                if remove_sub {
                    let _ = self.supers_of.swap_remove(&edge.sub_trait);
                }
                let remove_sup = self.subs_of.get_mut(&edge.super_trait).is_some_and(|subs| {
                    let _ = subs.0.swap_remove(&edge.sub_trait);
                    subs.0.is_empty()
                });
                if remove_sup {
                    let _ = self.subs_of.swap_remove(&edge.super_trait);
                }
                let _inserted: bool = seed_traits.insert(edge.sub_trait);
            }
        }

        if seed_traits.is_empty() {
            return Ok(DeltaReport::empty(self.active_goals.len()));
        }

        let affected_traits = self.propagate_subtraits(&seed_traits, plant);
        let affected_traits = LinearGuard::new(
            affected_traits,
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );

        for &tr in affected_traits.iter() {
            self.rebuild_trait_conflicts(tr);
        }

        let empty_pairs = LinearGuard::new(
            OrderSet::<(TraitId, SelfHeadKey)>::new(),
            move |v: OrderSet<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );
        let report = self.recompute_affected_goals(
            &affected_traits,
            &empty_pairs,
            &affected_traits,
            &affected_traits,
            &empty_pairs,
        );
        Ok(report)
    }

    fn trait_meta_of(&self, trait_id: TraitId) -> TraitMeta {
        self.trait_meta
            .as_ref()
            .and_then(|meta| meta.0.get(&trait_id))
            .copied()
            .unwrap_or_else(|| TraitMeta::new(trait_id, TraitFlags(0)))
    }

    /// Whether `trait_id` (or any transitive supertrait) is coherent or an intrinsic soundness
    /// trait that may never be scoped via `ImplFlags::SCOPED`.
    pub fn is_trait_coherent(&self, trait_id: TraitId) -> bool using alloc: Alloc<'_> {
        let root_meta = self.trait_meta_of(trait_id);
        if root_meta.is_directly_coherent_as_root() {
            return true;
        }
        if !self.supers_of.contains_key(&trait_id) {
            return false;
        }
        let mut visited = LinearGuard::new(
            OrderSet::<TraitId>::new(),
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        let mut stack = LinearGuard::new(
            Vec::<TraitId>::new(),
            move |v: Vec<TraitId>| v.drop_with(alloc),
        );
        let _inserted: bool = visited.insert(trait_id);
        stack.push(trait_id);
        while let Some(cur) = stack.pop() {
            if let Some(supers) = self.supers_of.get(&cur) {
                for &sup in supers.0.iter() {
                    if self.trait_meta_of(sup).is_coherent_for_subtrait() {
                        return true;
                    }
                    if visited.insert(sup) {
                        stack.push(sup);
                    }
                }
            }
        }
        false
    }

    fn retract_active_impl(&mut self, entry: ImplEntry) {
        self.remove_conflicts_for_impl(entry.impl_id);
        let _ = self.active_impls.swap_remove(&entry.impl_id);
        if let Some(bucket) = self.impl_table.get_mut(&entry.trait_id) {
            let class = impl_class(entry);
            if let Some(rows) = bucket.0.get_mut(&class) {
                rows.0.remove(entry.self_head, entry.impl_id);
                if rows.0.is_empty() {
                    let _ = bucket.0.swap_remove(&class);
                }
            }
            if bucket.0.is_empty() {
                let _ = self.impl_table.swap_remove(&entry.trait_id);
            }
        }
    }

    fn record_conflict(&mut self, conflict: CoherenceConflict) using alloc: Alloc<'storage> {
        let Some(key) = self.conflict_head(conflict) else {
            return;
        };
        if !self.conflicts.insert(conflict) {
            return;
        }
        let tr = conflict.trait_id();
        update_bucket(&mut self.trait_conflicts, tr, OrderSet::new, |set| set.insert(conflict));
        let (a, b) = conflict.impl_ids();
        update_bucket(&mut self.impl_conflicts, a, OrderSet::new, |set| set.insert(conflict));
        if let Some(b_id) = b {
            update_bucket(&mut self.impl_conflicts, b_id, OrderSet::new, |set| set.insert(conflict));
        }
        update_bucket(&mut self.head_conflicts, key, OrderSet::new, |set| set.insert(conflict));
    }

    // Every conflict has at most one concrete head. Keep mixed pairs there
    // only, so unrelated concrete edits needn't rescan all blanket matches.
    fn conflict_head(&self, conflict: CoherenceConflict) -> Option<(TraitId, SelfHeadKey)> {
        let (a, b) = conflict.impl_ids();
        let first = self.active_impls.get(&a)?.self_head;
        let key = match b {
            Some(id) if first == SelfHeadKey::BLANKET => self.active_impls.get(&id)?.self_head,
            Some(_) | None => first,
        };
        Some((conflict.trait_id(), key))
    }

    fn remove_conflict_from_head(&mut self, conflict: CoherenceConflict) {
        let Some(key) = self.conflict_head(conflict) else {
            return;
        };
        let Some(set) = self.head_conflicts.get_mut(&key) else {
            return;
        };
        let _ = set.0.swap_remove(&conflict);
        if set.0.is_empty() {
            let _ = self.head_conflicts.swap_remove(&key);
        }
    }

    fn remove_conflicts_for_impl(&mut self, impl_id: ImplId) {
        let Some(owned) = self.impl_conflicts.swap_remove(&impl_id) else {
            return;
        };
        for &conflict in owned.0.iter() {
            let tr = conflict.trait_id();
            let _ = self.conflicts.swap_remove(&conflict);
            let remove_trait = self.trait_conflicts.get_mut(&tr).is_some_and(|by_trait| {
                let _ = by_trait.0.swap_remove(&conflict);
                by_trait.0.is_empty()
            });
            if remove_trait {
                let _ = self.trait_conflicts.swap_remove(&tr);
            }
            let (a, b) = conflict.impl_ids();
            self.remove_conflict_from_head(conflict);
            let other = if a == impl_id { b } else { Some(a) };
            if let Some(other_id) = other {
                let remove_other = self.impl_conflicts.get_mut(&other_id).is_some_and(|other_set| {
                    let _ = other_set.0.swap_remove(&conflict);
                    other_set.0.is_empty()
                });
                if remove_other {
                    let _ = self.impl_conflicts.swap_remove(&other_id);
                }
            }
        }
    }

    fn check_coherence_for_impl(&mut self, entry: ImplEntry, coherent: bool)
    using alloc: Alloc<'storage> {
        // Both endpoints must be live before indexing a conflict by its head.
        let _previous: Option<_> = self.active_impls.insert(entry.impl_id, entry);
        let flags = self.trait_meta_of(entry.trait_id).flags;
        let mut discovered = LinearGuard::new(
            Vec::<CoherenceConflict>::new(),
            move |v: Vec<CoherenceConflict>| v.drop_with(alloc),
        );
        update_bucket(&mut self.impl_table, entry.trait_id, OrderMap::new, |classes| {
            update_bucket(classes, impl_class(entry), TraitImplBucket::new, |rows| rows.insert(entry));
            Self::collect_conflicts(classes, entry, flags, coherent, false, &mut discovered);
        });
        for &conflict in discovered.as_slice() {
            self.record_conflict(conflict);
        }
    }

    fn collect_conflicts(
        classes: &TraitBuckets<'storage>,
        entry: ImplEntry,
        flags: TraitFlags,
        coherent: bool,
        rebuilding: bool,
        out: &mut Vec<CoherenceConflict>,
    ) using alloc: Alloc<'_> {
        let class = impl_class(entry);
        if class.1 && coherent {
            out.push(CoherenceConflict::ScopedCoherentTrait {
                trait_id: entry.trait_id,
                impl_id: entry.impl_id,
            });
        }
        for (&other_class, rows) in classes.iter() {
            if permit_classes(class, other_class, flags, coherent).is_none() {
                rows.0.visit_overlapping(entry.self_head, |other| {
                    if other.impl_id != entry.impl_id && (!rebuilding || entry.impl_id < other.impl_id) {
                        if let Some(conflict) = classify_overlap_conflict(entry, other, flags, coherent) {
                            out.push(conflict);
                        }
                    }
                });
            }
        }
    }

    fn rebuild_trait_conflicts(&mut self, trait_id: TraitId) using alloc: Alloc<'storage> {
        if let Some(existing) = self.trait_conflicts.swap_remove(&trait_id) {
            for &conflict in existing.0.iter() {
                let _ = self.conflicts.swap_remove(&conflict);
                let (a, b) = conflict.impl_ids();
                self.remove_conflict_from_head(conflict);
                let remove_a = self.impl_conflicts.get_mut(&a).is_some_and(|set| {
                    let _ = set.0.swap_remove(&conflict);
                    set.0.is_empty()
                });
                if remove_a {
                    let _ = self.impl_conflicts.swap_remove(&a);
                }
                if let Some(b_id) = b {
                    let remove_b = self.impl_conflicts.get_mut(&b_id).is_some_and(|set| {
                        let _ = set.0.swap_remove(&conflict);
                        set.0.is_empty()
                    });
                    if remove_b {
                        let _ = self.impl_conflicts.swap_remove(&b_id);
                    }
                }
            }
        }
        let Some(classes) = self.impl_table.get(&trait_id) else {
            return;
        };
        let flags = self.trait_meta_of(trait_id).flags;
        let coherent = self.is_trait_coherent(trait_id);
        let mut discovered = LinearGuard::new(
            Vec::<CoherenceConflict>::new(),
            move |v: Vec<CoherenceConflict>| v.drop_with(alloc),
        );
        for rows in classes.0.values() {
            for by_id in rows.0.by_head.values() {
                for &entry in by_id.0.values() {
                    Self::collect_conflicts(&classes.0, entry, flags, coherent, true, &mut discovered);
                }
            }
        }
        for &conflict in discovered.as_slice() {
            self.record_conflict(conflict);
        }
    }

    /// Semi-naive DBSP fixed-point propagation over `SuperTraitTable` for trait-wide deltas.
    fn propagate_subtraits(
        &self,
        seed: &OrderSet<TraitId>,
        plant: TraitDbspPlant,
    ) -> OrderSet<TraitId> using alloc: Alloc<'_> {
        let mut visited = LinearGuard::new(
            OrderSet::<TraitId>::new(),
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        let mut frontier = LinearGuard::new(
            Vec::<TraitId>::new(),
            move |v: Vec<TraitId>| v.drop_with(alloc),
        );
        for &tr in seed.iter() {
            if visited.insert(tr) {
                frontier.push(tr);
            }
        }
        if plant == TraitDbspPlant::SkipSuperTraitDelta {
            return LinearGuard::dismiss(visited);
        }
        let mut next_frontier = LinearGuard::new(
            Vec::<TraitId>::new(),
            move |v: Vec<TraitId>| v.drop_with(alloc),
        );
        while !frontier.is_empty() {
            next_frontier.clear();
            for &sup in frontier.as_slice() {
                if let Some(subs) = self.subs_of.get(&sup) {
                    for &sub in subs.0.iter() {
                        if visited.insert(sub) {
                            next_frontier.push(sub);
                        }
                    }
                }
            }
            frontier.clear();
            frontier.extend_from_slice(next_frontier.as_slice());
        }
        LinearGuard::dismiss(visited)
    }

    /// Semi-naive DBSP fixed-point propagation over `SuperTraitTable` for `(trait_id, self_head)`
    /// deltas. Skips traits already covered by `affected_blankets`.
    fn propagate_subtrait_pairs(
        &self,
        seed: &OrderSet<(TraitId, SelfHeadKey)>,
        affected_blankets: &OrderSet<TraitId>,
        plant: TraitDbspPlant,
    ) -> OrderSet<(TraitId, SelfHeadKey)> using alloc: Alloc<'_> {
        let mut visited = LinearGuard::new(
            OrderSet::<(TraitId, SelfHeadKey)>::new(),
            move |v: OrderSet<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );
        let mut frontier = LinearGuard::new(
            Vec::<(TraitId, SelfHeadKey)>::new(),
            move |v: Vec<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );
        for &(tr, head) in seed.iter() {
            if !affected_blankets.contains(&tr) && visited.insert((tr, head)) {
                frontier.push((tr, head));
            }
        }
        if plant == TraitDbspPlant::SkipSuperTraitDelta {
            return LinearGuard::dismiss(visited);
        }
        let mut next_frontier = LinearGuard::new(
            Vec::<(TraitId, SelfHeadKey)>::new(),
            move |v: Vec<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );
        while !frontier.is_empty() {
            next_frontier.clear();
            for &(sup, head) in frontier.as_slice() {
                if let Some(subs) = self.subs_of.get(&sup) {
                    for &sub in subs.0.iter() {
                        if !affected_blankets.contains(&sub) && visited.insert((sub, head)) {
                            next_frontier.push((sub, head));
                        }
                    }
                }
            }
            frontier.clear();
            frontier.extend_from_slice(next_frontier.as_slice());
        }
        LinearGuard::dismiss(visited)
    }

    fn recompute_affected_goals(
        &mut self,
        affected_blankets: &OrderSet<TraitId>,
        affected_pairs: &OrderSet<(TraitId, SelfHeadKey)>,
        touched_traits: &OrderSet<TraitId>,
        touched_whole_traits: &OrderSet<TraitId>,
        touched_impl_heads: &OrderSet<(TraitId, SelfHeadKey)>,
    ) -> DeltaReport using alloc: Alloc<'storage> {
        let mut affected_goals = LinearGuard::new(
            OrderSet::<GoalKey>::new(),
            move |v: OrderSet<GoalKey>| v.drop_with(alloc),
        );
        for &tr in affected_blankets.iter() {
            if let Some(goals) = self.trait_goals.get(&tr) {
                for &goal in goals.0.iter() {
                    let _inserted: bool = affected_goals.insert(goal);
                }
            }
        }
        for &pair in affected_pairs.iter() {
            if let Some(goals) = self.goal_deps.get(&pair) {
                for &goal in goals.0.iter() {
                    let _inserted: bool = affected_goals.insert(goal);
                }
            }
        }

        let mut goals_recomputed = 0;
        let mut dirty_answers = LinearGuard::new(
            Vec::<DirtyAnswer>::new(),
            move |v: Vec<DirtyAnswer>| v.drop_with(alloc),
        );
        // Goal IDs identify subscribers. Selection depends only on the
        // (trait, head) pair, so share the graph walk within this transaction.
        let mut outcomes = LinearGuard::new(
            OrderMap::<(TraitId, SelfHeadKey), SolveOutcome>::new(),
            move |v: OrderMap<(TraitId, SelfHeadKey), SolveOutcome>| v.drop_with(alloc),
        );
        for &goal in affected_goals.iter() {
            let pair = (goal.trait_id, goal.self_head);
            let after = match outcomes.get(&pair).copied() {
                Some(answer) => answer,
                None => {
                    let answer = self.evaluate_goal_fresh(goal);
                    let _previous: Option<_> = outcomes.insert(pair, answer);
                    answer
                }
            };
            if let Some(cached) = self.active_goals.get_mut(&goal) {
                goals_recomputed += 1;
                let before = *cached;
                if before != after {
                    *cached = after;
                    dirty_answers.push(DirtyAnswer { goal, before, after });
                }
            }
        }
        let goals_untouched = self.active_goals.len().saturating_sub(goals_recomputed);
        dirty_answers.as_mut_slice().sort_unstable();

        // Collect active conflicts strictly from touched buckets (O(conflicts in touched heads)).
        let mut conflict_set = LinearGuard::new(
            OrderSet::<CoherenceConflict>::new(),
            move |v: OrderSet<CoherenceConflict>| v.drop_with(alloc),
        );
        for &tr in touched_whole_traits.iter() {
            if let Some(by_trait) = self.trait_conflicts.get(&tr) {
                for &conflict in by_trait.0.iter() {
                    let _inserted: bool = conflict_set.insert(conflict);
                }
            }
        }
        for &(tr, head) in touched_impl_heads.iter() {
            if touched_whole_traits.contains(&tr) {
                continue;
            }
            if let Some(by_head) = self.head_conflicts.get(&(tr, head)) {
                for &conflict in by_head.0.iter() {
                    let _inserted: bool = conflict_set.insert(conflict);
                }
            }
        }
        for &tr in touched_traits.iter() {
            if touched_whole_traits.contains(&tr) {
                continue;
            }
            if let Some(blankets) = self.head_conflicts.get(&(tr, SelfHeadKey::BLANKET)) {
                for &conflict in blankets.0.iter() {
                    let _inserted: bool = conflict_set.insert(conflict);
                }
            }
        }

        let mut coherence_conflicts = LinearGuard::new(
            Vec::<CoherenceConflict>::with_capacity(conflict_set.len().min(4096)),
            move |v: Vec<CoherenceConflict>| v.drop_with(alloc),
        );
        for &conflict in conflict_set.iter() {
            coherence_conflicts.push(conflict);
        }
        coherence_conflicts.as_mut_slice().sort_unstable();

        DeltaReport {
            goals_recomputed,
            goals_untouched,
            coherence_conflicts: LinearGuard::dismiss(coherence_conflicts),
            dirty_answers: LinearGuard::dismiss(dirty_answers),
        }
    }

    fn local_match(&self, trait_id: TraitId, self_head: SelfHeadKey) -> LocalMatch {
        let Some(bucket) = self.impl_table.get(&trait_id) else {
            return LocalMatch::None;
        };
        let is_marker = self.trait_meta_of(trait_id).flags.has(TraitFlags::MARKER);
        let mut pos_count: usize = 0;
        let mut min_pos: Option<ImplId> = None;
        let mut min_neg: Option<ImplId> = None;

        for (&(polarity, scoped), rows) in bucket.0.iter() {
            if !scoped && polarity != ImplPolarity::Reservation {
                rows.0.visit_matching_head(self_head, |entry| {
                    match polarity {
                        ImplPolarity::Positive => {
                            pos_count += 1;
                            min_pos = Some(min_pos.map_or(entry.impl_id, |id| id.min(entry.impl_id)));
                        }
                        ImplPolarity::Negative => {
                            min_neg = Some(min_neg.map_or(entry.impl_id, |id| id.min(entry.impl_id)));
                        }
                        ImplPolarity::Reservation => {}
                    }
                });
            }
        }

        match (min_pos, min_neg) {
            (None, None) => LocalMatch::None,
            (None, Some(id)) => LocalMatch::Negative(id),
            (Some(id), None) if pos_count == 1 || is_marker => LocalMatch::Unique(id),
            (Some(_), None | Some(_)) => LocalMatch::Ambiguous,
        }
    }

    fn evaluate_goal_fresh(&self, goal: GoalKey) -> SolveOutcome using alloc: Alloc<'_> {
        let primary_impl = match self.local_match(goal.trait_id, goal.self_head) {
            LocalMatch::None => return SolveOutcome::Unsatisfied,
            LocalMatch::Negative(impl_id) => return SolveOutcome::Negative { impl_id },
            LocalMatch::Ambiguous => return SolveOutcome::Ambiguous,
            LocalMatch::Unique(impl_id) => impl_id,
        };

        // Zero-allocation fast path when this trait declares no supertraits.
        if !self.supers_of.contains_key(&goal.trait_id) {
            return SolveOutcome::Proven { impl_id: primary_impl };
        }

        let mut visited = LinearGuard::new(
            OrderSet::<TraitId>::new(),
            move |v: OrderSet<TraitId>| v.drop_with(alloc),
        );
        let mut stack = LinearGuard::new(
            Vec::<TraitId>::new(),
            move |v: Vec<TraitId>| v.drop_with(alloc),
        );
        let _inserted: bool = visited.insert(goal.trait_id);
        stack.push(goal.trait_id);

        let mut min_missing: Option<TraitId> = None;
        let mut saw_ambiguous = false;
        while let Some(cur) = stack.pop() {
            if let Some(supers) = self.supers_of.get(&cur) {
                for &sup in supers.0.iter() {
                    if !visited.insert(sup) {
                        continue;
                    }
                    stack.push(sup);
                    match self.local_match(sup, goal.self_head) {
                        LocalMatch::Unique(_) => {}
                        LocalMatch::None | LocalMatch::Negative(_) => {
                            min_missing = Some(min_missing.map_or(sup, |id| id.min(sup)));
                        }
                        LocalMatch::Ambiguous => {
                            saw_ambiguous = true;
                        }
                    }
                }
            }
        }

        if let Some(missing_super) = min_missing {
            SolveOutcome::MissingSuperTrait { impl_id: primary_impl, missing_super }
        } else if saw_ambiguous {
            SolveOutcome::Ambiguous
        } else {
            SolveOutcome::Proven { impl_id: primary_impl }
        }
    }
}

fn record_touched_impl(
    entry: ImplEntry,
    seed_pairs: &mut OrderSet<(TraitId, SelfHeadKey)>,
    seed_blankets: &mut OrderSet<TraitId>,
    touched_traits: &mut OrderSet<TraitId>,
    touched_whole_traits: &mut OrderSet<TraitId>,
    touched_impl_heads: &mut OrderSet<(TraitId, SelfHeadKey)>,
) using alloc: Alloc<'_> {
    let _inserted: bool = touched_traits.insert(entry.trait_id);
    let _inserted: bool = touched_impl_heads.insert((entry.trait_id, entry.self_head));
    if entry.self_head == SelfHeadKey::BLANKET {
        let _inserted: bool = touched_whole_traits.insert(entry.trait_id);
    }
    // Only globally selectable impls affect trait selection goals; scoped and reservation impls
    // update coherence buckets without invalidating any global goal answers.
    if !entry.is_globally_selectable() {
        return;
    }
    if entry.self_head == SelfHeadKey::BLANKET {
        let _inserted: bool = seed_blankets.insert(entry.trait_id);
    } else {
        let _inserted: bool = seed_pairs.insert((entry.trait_id, entry.self_head));
        if let Some(family) = numeric_family(entry.self_head) {
            let _inserted: bool = seed_pairs.insert((entry.trait_id, family));
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for IncrementalTraitSolver<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let alloc = self.trait_meta.as_ref().map_or(alloc, |meta| meta.1);
        let Self {
            impl_weights,
            active_impls,
            impl_table,
            super_weights,
            supers_of,
            subs_of,
            trait_meta,
            active_goals,
            goal_deps,
            trait_goals,
            conflicts,
            impl_conflicts,
            trait_conflicts,
            head_conflicts,
        } = self;
        impl_weights.drop_with(alloc);
        active_impls.drop_with(alloc);
        impl_table.drop_with(alloc);
        super_weights.drop_with(alloc);
        supers_of.drop_with(alloc);
        subs_of.drop_with(alloc);
        drop(trait_meta);
        active_goals.drop_with(alloc);
        goal_deps.drop_with(alloc);
        trait_goals.drop_with(alloc);
        conflicts.drop_with(alloc);
        impl_conflicts.drop_with(alloc);
        trait_conflicts.drop_with(alloc);
        head_conflicts.drop_with(alloc);
    }
}

#[cfg(test)]
mod delta_tests {
    use super::{
        Def, DropWith, GoalKey, ImplDelta, ImplEntry, ImplFlags, ImplPolarity, IncrementalTraitSolver,
        SelfHeadKey, Shape, SolveOutcome, TraitDbspError, TraitFlags, TraitMeta, guard,
    };

    #[test]
    fn allocator_binding_survives_empty_relations() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut solver = guard(IncrementalTraitSolver::new(), alloc);
            let goal = GoalKey::new(1, Def(1), SelfHeadKey(Shape::Bool));
            assert_eq!(solver.0.register_goal(goal), SolveOutcome::Unsatisfied);
            assert_eq!(solver.0.unregister_goal(goal), Some(SolveOutcome::Unsatisfied));
            assert!(solver.0.trait_meta.as_ref().is_some_and(|meta| meta.1.same(alloc)));
        }
    }

    #[test]
    fn multiple_conflicting_ids_report_the_smallest_without_integrating() -> Result<(), TraitDbspError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut solver = guard(IncrementalTraitSolver::new(), alloc);
            let high = ImplEntry::new(
                Def(9), Def(1), SelfHeadKey(Shape::Bool), ImplPolarity::Positive, ImplFlags(0), 1,
            );
            let low = ImplEntry { impl_id: Def(2), trait_id: Def(3), ..high };
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(high, 1), (low, 1)]))?
                .drop_with(alloc);
            let edits = [
                (ImplEntry { header_digest: 2, ..high }, 1),
                (ImplEntry { header_digest: 3, ..high }, 1),
                (ImplEntry { header_digest: 2, ..low }, 1),
            ];
            match solver.0.apply_impl_delta(ImplDelta::from_slice(&edits)) {
                Err(error) => assert_eq!(error, TraitDbspError::ConflictingImplId { impl_id: Def(2) }),
                Ok(report) => {
                    report.drop_with(alloc);
                    panic!("duplicate IDs accepted");
                }
            }
            assert_eq!(solver.0.impl_weight(&low), 1);
            assert_eq!(solver.0.impl_weight(&high), 1);
            assert_eq!(solver.0.active_impl_count(), 2);
        }
        Ok(())
    }

    #[test]
    fn mixed_conflicts_and_subscribers_follow_reclassification_and_retraction() -> Result<(), TraitDbspError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut solver = guard(IncrementalTraitSolver::new(), alloc);
            let tr = Def(1);
            let head = SelfHeadKey(Shape::Bool);
            let blanket = ImplEntry::new(
                Def(2), tr, SelfHeadKey::BLANKET, ImplPolarity::Positive, ImplFlags(0), 1,
            );
            let exact = ImplEntry { impl_id: Def(3), self_head: head, ..blanket };
            let other = ImplEntry { impl_id: Def(4), self_head: SelfHeadKey(Shape::Char), ..blanket };
            let first = GoalKey::new(9, tr, head);
            let second = GoalKey::new(8, tr, head);
            solver.0.register_goal(first);
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(exact, 1), (blanket, 1), (other, 1)]))?
                .drop_with(alloc);
            assert_eq!(solver.0.register_goal(second), SolveOutcome::Ambiguous);
            assert_eq!(solver.0.coherence_conflicts().len(), 2);
            assert!(!solver.0.head_conflicts.contains_key(&(tr, SelfHeadKey::BLANKET)));
            let report = guard(
                solver.0.register_trait(TraitMeta::new(tr, TraitFlags(TraitFlags::MARKER)))?,
                alloc,
            );
            assert!(report.0.coherence_conflicts.is_empty());
            assert_eq!(report.0.dirty_answers.len(), 2);
            assert_eq!(report.0.dirty_answers.as_slice()[0].goal, second);
            assert_eq!(solver.0.cached_answer(first), Some(SolveOutcome::Proven { impl_id: Def(2) }));
            solver.0.register_trait(TraitMeta::new(tr, TraitFlags(0)))?.drop_with(alloc);
            let report = guard(
                solver.0.apply_impl_delta(ImplDelta::from_slice(&[(exact, -1)]))?,
                alloc,
            );
            assert!(report.0.coherence_conflicts.is_empty());
            assert_eq!(solver.0.coherence_conflicts().len(), 1);
            assert_eq!(report.0.dirty_answers.len(), 2);
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(blanket, -1), (other, -1)]))?
                .drop_with(alloc);
            assert!(solver.0.head_conflicts.is_empty());
            assert_eq!(solver.0.cached_answer(second), Some(SolveOutcome::Unsatisfied));
        }
        Ok(())
    }
}
