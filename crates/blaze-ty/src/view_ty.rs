//! First-class View Types & Partial-Borrow Algebra for Blaze (`docs/plan/design/edition.md` §3).
//!
//! # Semantics
//! A **view type** restricts a reference to a named subset of a struct's fields with per-field
//! sharing/uniqueness permissions — **without changing layout or ABI** (the callee still receives
//! the single whole-struct pointer):
//!
//! - `&self.{a, b}` — shared access to fields `a` and `b` only.
//! - `&mut self.{a}` (or `&uniq self.{a}`) — unique access to field `a` only.
//! - `&self.{config, mut cache}` — mixed view: shared access to `config` and unique access to
//!   `cache` through one pointer!
//! - `&self.{.. - a}` — complement view: all fields except `a`.
//! - `&self.{}` — empty view: borrows no fields (conflicts with nothing).
//!
//! # Soundness Rules
//! 1. **Permission lattice**: `Shared < Unique`. A `Unique` field can be narrowed (reborrowed) to
//!    `Shared`, never the reverse.
//! 2. **Disjointness**: two simultaneous views `v1` and `v2` of the same struct **do not conflict**
//!    iff for every field `f` in `v1 ∩ v2`, `v1[f] == Shared && v2[f] == Shared`.
//!    Thus `&self.{config, mut cache}` and `&self.{config, mut metrics}` can be active
//!    **simultaneously** because `config` is shared in both and `cache != metrics`.
//! 3. **Subtyping / Reborrowing**: `narrow` is a valid subview of `wide` iff every field required
//!    by `narrow` is present in `wide` with equal or stronger permission (`wide[f] >= narrow[f]`).
//! 4. **Visibility rule (`edition.md` §3)**: private methods infer their minimal view from their
//!    body and callees (fixed-point over intra-crate SCCs); `pub` methods declare their view
//!    explicitly and are checked so the body never exceeds the declared contract.
//! 5. **ABI unchanged**: every view reference has the exact representation of `&Self` / `&mut Self`
//!    (1 pointer, zero wrapper allocation).

use core::cmp::Ordering;

use blaze_int::Cast;
use blaze_own::Alloc;
use blaze_own::cap::Vec;

use crate::guarded::{GuardedVec, guard};

use crate::ids::{Def, Mutability, Region};

/// 0-based field index of a struct (aligned with `blaze-flow`'s `Proj::Field`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FieldId(pub u32);

/// Access permission granted to one field in a view.
///
/// Forms a two-point lattice `Shared < Unique`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FieldPerm {
    /// Shared (`&`) access: readable concurrently with other `Shared` views.
    Shared = 0,
    /// Unique (`&mut` / `&uniq`) access: exclusive read/write, conflicts with any other access
    /// to the same field.
    Unique = 1,
}

impl FieldPerm {
    /// Convert from `blaze_ty::Mutability`.
    #[inline]
    pub const fn from_mutability(m: Mutability) -> Self {
        match m {
            Mutability::Not => Self::Shared,
            Mutability::Mut => Self::Unique,
        }
    }

    /// Convert to `blaze_ty::Mutability`.
    #[inline]
    pub const fn to_mutability(self) -> Mutability {
        match self {
            Self::Shared => Mutability::Not,
            Self::Unique => Mutability::Mut,
        }
    }

    /// Least upper bound in the permission lattice (`Unique` dominates `Shared`).
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Shared, Self::Shared) => Self::Shared,
            (Self::Unique, Self::Shared | Self::Unique) | (Self::Shared, Self::Unique) => Self::Unique,
        }
    }

    /// Greatest lower bound in the permission lattice (`Shared` dominates `Unique`).
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unique, Self::Unique) => Self::Unique,
            (Self::Shared, Self::Shared | Self::Unique) | (Self::Unique, Self::Shared) => Self::Shared,
        }
    }

    /// Returns `true` iff having permission `self` is sufficient to satisfy a requirement of `need`.
    #[inline]
    pub const fn satisfies(self, need: Self) -> bool {
        match (self, need) {
            (Self::Unique, _) | (Self::Shared, Self::Shared) => true,
            (Self::Shared, Self::Unique) => false,
        }
    }

    /// Returns `true` iff simultaneous access with permissions `self` and `other` to the SAME field
    /// violates Rust's aliasing rules (XOR mutability).
    #[inline]
    pub const fn conflicts(self, other: Self) -> bool {
        matches!((self, other), (Self::Unique, _) | (_, Self::Unique))
    }
}

/// One field entry inside a canonical [`ViewSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ViewEntry {
    pub field: FieldId,
    pub perm: FieldPerm,
}

impl ViewEntry {
    #[inline]
    pub const fn shared(field: u32) -> Self {
        Self { field: FieldId(field), perm: FieldPerm::Shared }
    }

    #[inline]
    pub const fn unique(field: u32) -> Self {
        Self { field: FieldId(field), perm: FieldPerm::Unique }
    }
}

/// Canonical specification of which fields of a struct a view borrows and with what permission.
#[derive(Debug, PartialEq, Eq)]
pub enum ViewSpec<'a> {
    /// `&self.{}` — borrows no fields at all (disjoint from every other view).
    Empty,
    /// Sorted, deduplicated list of `(FieldId, FieldPerm)` entries (non-empty).
    Fields(GuardedVec<'a, ViewEntry>),
    /// Un-narrowed whole-struct borrow (`&Self` or `&mut Self`).
    Whole(FieldPerm),
}

/// Conflict detected when two simultaneous views violate aliasing rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewConflict {
    /// Conflicting field, or `None` when two whole-struct borrows conflict across all fields.
    pub field: Option<FieldId>,
    pub existing: FieldPerm,
    pub requested: FieldPerm,
}

/// Typed view-checking error for subview narrowing, field access, or `pub` signature verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewError {
    /// A public method omitted its required receiver contract.
    MissingPublicView,
    /// A same-receiver call refers outside the supplied method table.
    UnknownCallee { callee: usize },
    /// Attempted to access or require a field not present in the available view.
    FieldOutsideView { field: FieldId, required: FieldPerm },
    /// Attempted to uniquely borrow / mutate a field that is only `Shared` in the available view.
    MutatingSharedField { field: FieldId },
    /// Attempted to coerce a partial view into a `Whole` borrow.
    PartialCannotSatisfyWhole { required: FieldPerm },
    /// Attempted to coerce `Whole(Shared)` into `Whole(Unique)`.
    WholeSharedCannotSatisfyUnique,
    /// `pub` method body accesses fields outside its declared view contract.
    BodyExceedsDeclaredView { field: Option<FieldId>, required: FieldPerm },
}

/// ABI proof record confirming a view reference uses the unchanged single-pointer ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewAbi {
    /// Effective pointer mutability passed at the machine ABI level (`Mut` if any field is `Unique`).
    pub pointer_mutability: Mutability,
    /// Always `1`: layout and ABI are identical to `&Self` / `&mut Self` (`edition.md` §3).
    pub pointer_words: u8,
}

impl<'a> ViewSpec<'a> {
    // Public Fields payloads are mutable. A merge walk over unsorted entries can
    // skip a unique borrow and incorrectly establish disjointness.
    fn assert_canonical(&self) {
        if let Self::Fields(fs) = self {
            assert!(
                !fs.is_empty() && fs.as_slice().windows(2).all(|w| w[0].field < w[1].field),
                "noncanonical view fields"
            );
        }
    }

    /// Construct a canonical [`ViewSpec`] from an arbitrary slice of field entries.
    ///
    /// Order-independent and deduplicating: duplicate fields merge via [`FieldPerm::join`]
    /// (so `{a, mut a}` canonicalizes to `{mut a}`).
    pub fn from_entries(entries: &[ViewEntry], alloc: Alloc<'a>) -> Self {
        if entries.is_empty() {
            return Self::Empty;
        }
        let mut sorted: GuardedVec<'a, ViewEntry> = GuardedVec::with_capacity_in(entries.len(), alloc);
        for &e in entries {
            sorted.push(e);
        }
        sorted.as_mut_slice().sort_unstable_by_key(|e| (e.field, e.perm));

        sorted.dedup_by(|next, kept| {
            if next.field != kept.field {
                return false;
            }
            kept.perm = kept.perm.join(next.perm);
            true
        });
        Self::Fields(sorted)
    }

    /// Construct a complement view (`&self.{.. - excluded}`) covering all fields `0..total_fields`
    /// not listed in `excluded`, each with permission `perm`.
    pub fn from_complement(
        total_fields: u32,
        excluded: &[FieldId],
        perm: FieldPerm,
        alloc: Alloc<'a>,
    ) -> Self {
        // Each exclusion clears one bit, including duplicate or unsorted exclusions.
        let mut included = guard(with alloc = alloc {
            blaze_own::cap::BitCol::from_elem(true, blaze_int::idx(total_fields))
        }, alloc);
        for &FieldId(idx) in excluded {
            if idx < total_fields {
                included.0.set(blaze_int::idx(idx), false);
            }
        }
        let mut out = GuardedVec::with_capacity_in(included.0.count_ones(), alloc);
        for idx in included.0.ones() {
            // Every set bit is strictly below the u32 field count.
            out.push(ViewEntry { field: FieldId(Cast::<usize, u32>::truncate(idx)), perm });
        }
        if out.is_empty() { Self::Empty } else { Self::Fields(out) }
    }

    /// Clone this `ViewSpec` into `alloc`.
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> ViewSpec<'b> {
        match self {
            Self::Empty => ViewSpec::Empty,
            Self::Whole(p) => ViewSpec::Whole(*p),
            Self::Fields(fs) => {
                let mut v = GuardedVec::with_capacity_in(fs.len(), alloc);
                for &e in fs.as_slice() {
                    v.push(e);
                }
                ViewSpec::Fields(v)
            }
        }
    }

    /// Canonical field entries slice (empty for `Empty` and `Whole`).
    #[inline]
    pub fn entries(&self) -> &[ViewEntry] {
        match self {
            Self::Fields(fs) => fs.as_slice(),
            Self::Empty | Self::Whole(_) => &[],
        }
    }

    /// Returns the permission granted to `field` by this view, or `None` if excluded.
    pub fn perm_of(&self, field: FieldId) -> Option<FieldPerm> {
        match self {
            Self::Empty => None,
            Self::Whole(p) => Some(*p),
            Self::Fields(fs) => match fs.as_slice().binary_search_by_key(&field, |e| e.field) {
                Ok(i) => Some(fs[i].perm),
                Err(_) => None,
            },
        }
    }

    /// Returns `true` iff any field in this view requires unique (`&mut` / `&uniq`) access.
    pub fn has_unique(&self) -> bool {
        match self {
            Self::Empty => false,
            Self::Whole(p) => *p == FieldPerm::Unique,
            Self::Fields(fs) => fs.as_slice().iter().any(|e| e.perm == FieldPerm::Unique),
        }
    }

    /// Machine ABI of a reference carrying this view: always 1 pointer (`&Self` or `&mut Self`).
    pub fn abi(&self) -> ViewAbi {
        ViewAbi {
            pointer_mutability: if self.has_unique() { Mutability::Mut } else { Mutability::Not },
            pointer_words: 1,
        }
    }

    /// Least upper bound (`self ∪ other`): union of fields, joining permissions on overlap.
    pub fn union(&self, other: &ViewSpec<'_>, alloc: Alloc<'a>) -> Self {
        self.assert_canonical();
        other.assert_canonical();
        match (self, other) {
            (ViewSpec::Empty, x) => x.clone_in(alloc),
            (x, ViewSpec::Empty) => x.clone_in(alloc),
            (ViewSpec::Whole(a), ViewSpec::Whole(b)) => ViewSpec::Whole(a.join(*b)),
            (ViewSpec::Whole(FieldPerm::Unique), _) | (_, ViewSpec::Whole(FieldPerm::Unique)) => {
                ViewSpec::Whole(FieldPerm::Unique)
            }
            (ViewSpec::Whole(FieldPerm::Shared), ViewSpec::Fields(fs)) => {
                if fs.as_slice().iter().any(|e| e.perm == FieldPerm::Unique) {
                    ViewSpec::Whole(FieldPerm::Unique)
                } else {
                    ViewSpec::Whole(FieldPerm::Shared)
                }
            }
            (ViewSpec::Fields(fs), ViewSpec::Whole(FieldPerm::Shared)) => {
                if fs.as_slice().iter().any(|e| e.perm == FieldPerm::Unique) {
                    ViewSpec::Whole(FieldPerm::Unique)
                } else {
                    ViewSpec::Whole(FieldPerm::Shared)
                }
            }
            (ViewSpec::Fields(a), ViewSpec::Fields(b)) => {
                let mut out = GuardedVec::with_capacity_in(a.len() + b.len(), alloc);
                let (mut i, mut j) = (0usize, 0usize);
                let (sa, sb) = (a.as_slice(), b.as_slice());
                while i < sa.len() && j < sb.len() {
                    match sa[i].field.cmp(&sb[j].field) {
                        Ordering::Less => {
                            out.push(sa[i]);
                            i += 1;
                        }
                        Ordering::Greater => {
                            out.push(sb[j]);
                            j += 1;
                        }
                        Ordering::Equal => {
                            out.push(ViewEntry {
                                field: sa[i].field,
                                perm: sa[i].perm.join(sb[j].perm),
                            });
                            i += 1;
                            j += 1;
                        }
                    }
                }
                while i < sa.len() {
                    out.push(sa[i]);
                    i += 1;
                }
                while j < sb.len() {
                    out.push(sb[j]);
                    j += 1;
                }
                if out.is_empty() { Self::Empty } else { Self::Fields(out) }
            }
        }
    }

    /// Greatest lower bound (`self ∩ other`): fields present in both with `meet` of permissions.
    pub fn intersect(&self, other: &ViewSpec<'_>, alloc: Alloc<'a>) -> Self {
        self.assert_canonical();
        other.assert_canonical();
        match (self, other) {
            (ViewSpec::Empty, _) | (_, ViewSpec::Empty) => ViewSpec::Empty,
            (ViewSpec::Whole(a), ViewSpec::Whole(b)) => ViewSpec::Whole(a.meet(*b)),
            (ViewSpec::Whole(wp), ViewSpec::Fields(fs)) => {
                let mut out = GuardedVec::with_capacity_in(fs.len(), alloc);
                for &e in fs.as_slice() {
                    out.push(ViewEntry { field: e.field, perm: e.perm.meet(*wp) });
                }
                if out.is_empty() { ViewSpec::Empty } else { ViewSpec::Fields(out) }
            }
            (ViewSpec::Fields(fs), ViewSpec::Whole(wp)) => {
                let mut out = GuardedVec::with_capacity_in(fs.len(), alloc);
                for &e in fs.as_slice() {
                    out.push(ViewEntry { field: e.field, perm: e.perm.meet(*wp) });
                }
                if out.is_empty() { ViewSpec::Empty } else { ViewSpec::Fields(out) }
            }
            (ViewSpec::Fields(a), ViewSpec::Fields(b)) => {
                let mut out = GuardedVec::new_in(alloc);
                let (mut i, mut j) = (0usize, 0usize);
                let (sa, sb) = (a.as_slice(), b.as_slice());
                while i < sa.len() && j < sb.len() {
                    match sa[i].field.cmp(&sb[j].field) {
                        Ordering::Less => i += 1,
                        Ordering::Greater => j += 1,
                        Ordering::Equal => {
                            out.push(ViewEntry {
                                field: sa[i].field,
                                perm: sa[i].perm.meet(sb[j].perm),
                            });
                            i += 1;
                            j += 1;
                        }
                    }
                }
                if out.is_empty() { Self::Empty } else { Self::Fields(out) }
            }
        }
    }

    /// Remaining fields in `self` not exclusively borrowed by `taken` (when `self` is concrete
    /// `Fields` or expanded against `total_fields`).
    ///
    /// Note: if `taken` only borrows field `f` as `Shared` and `self` holds `f`, `f` remains
    /// available as `Shared` in the residual view! If `taken` borrows `f` as `Unique`, `f` is
    /// removed completely from the residual view.
    pub fn residual_after(
        &self,
        taken: &ViewSpec<'_>,
        total_fields: u32,
        alloc: Alloc<'a>,
    ) -> Self {
        self.assert_canonical();
        taken.assert_canonical();
        let mut out = GuardedVec::new_in(alloc);
        match self {
            Self::Empty => return Self::Empty,
            Self::Whole(wp) => {
                for idx in 0..total_fields {
                    let f = FieldId(idx);
                    match taken.perm_of(f) {
                        None => out.push(ViewEntry { field: f, perm: *wp }),
                        Some(FieldPerm::Shared) => {
                            out.push(ViewEntry { field: f, perm: FieldPerm::Shared })
                        }
                        Some(FieldPerm::Unique) => {}
                    }
                }
            }
            Self::Fields(fs) => {
                for &e in fs.as_slice() {
                    match taken.perm_of(e.field) {
                        None => out.push(e),
                        Some(FieldPerm::Shared) => {
                            out.push(ViewEntry { field: e.field, perm: FieldPerm::Shared })
                        }
                        Some(FieldPerm::Unique) => {}
                    }
                }
            }
        }
        if out.is_empty() { Self::Empty } else { Self::Fields(out) }
    }

    /// Check whether `self` (required/narrower view) is a sound subview of `wider` (available view).
    ///
    /// `narrow.subview_of(wide)` holds iff every field required by `narrow` is available in `wide`
    /// with permission `>=` what `narrow` demands.
    pub fn subview_of(&self, wider: &ViewSpec<'_>) -> Result<(), ViewError> {
        self.assert_canonical();
        wider.assert_canonical();
        match (self, wider) {
            (ViewSpec::Empty, _) => Ok(()),
            (ViewSpec::Whole(need), ViewSpec::Whole(have)) => {
                if have.satisfies(*need) {
                    Ok(())
                } else {
                    Err(ViewError::WholeSharedCannotSatisfyUnique)
                }
            }
            (ViewSpec::Whole(need), ViewSpec::Empty | ViewSpec::Fields(_)) => {
                Err(ViewError::PartialCannotSatisfyWhole { required: *need })
            }
            (ViewSpec::Fields(req), ViewSpec::Whole(have)) => {
                for &e in req.as_slice() {
                    if !have.satisfies(e.perm) {
                        return Err(ViewError::MutatingSharedField { field: e.field });
                    }
                }
                Ok(())
            }
            (ViewSpec::Fields(req), ViewSpec::Empty) => {
                let first = req[0];
                Err(ViewError::FieldOutsideView { field: first.field, required: first.perm })
            }
            (ViewSpec::Fields(req), ViewSpec::Fields(_)) => {
                for &e in req.as_slice() {
                    match wider.perm_of(e.field) {
                        None => {
                            return Err(ViewError::FieldOutsideView {
                                field: e.field,
                                required: e.perm,
                            });
                        }
                        Some(have) if !have.satisfies(e.perm) => {
                            return Err(ViewError::MutatingSharedField { field: e.field });
                        }
                        Some(_) => {}
                    }
                }
                Ok(())
            }
        }
    }

    /// Check whether `self` and `other` can coexist simultaneously without violating aliasing.
    ///
    /// Returns `None` if compatible (disjoint on all unique fields, shared overlaps permitted),
    /// or `Some(ViewConflict)` naming the exact conflicting field.
    pub fn conflicts_with(&self, other: &ViewSpec<'_>) -> Option<ViewConflict> {
        self.assert_canonical();
        other.assert_canonical();
        match (self, other) {
            (ViewSpec::Empty, _) | (_, ViewSpec::Empty) => None,
            (ViewSpec::Whole(a), ViewSpec::Whole(b)) => {
                if a.conflicts(*b) {
                    Some(ViewConflict { field: None, existing: *a, requested: *b })
                } else {
                    None
                }
            }
            (ViewSpec::Whole(a), ViewSpec::Fields(fs)) => {
                for &e in fs.as_slice() {
                    if a.conflicts(e.perm) {
                        return Some(ViewConflict {
                            field: Some(e.field),
                            existing: *a,
                            requested: e.perm,
                        });
                    }
                }
                None
            }
            (ViewSpec::Fields(fs), ViewSpec::Whole(b)) => {
                for &e in fs.as_slice() {
                    if e.perm.conflicts(*b) {
                        return Some(ViewConflict {
                            field: Some(e.field),
                            existing: e.perm,
                            requested: *b,
                        });
                    }
                }
                None
            }
            (ViewSpec::Fields(a), ViewSpec::Fields(b)) => {
                let (mut i, mut j) = (0usize, 0usize);
                let (sa, sb) = (a.as_slice(), b.as_slice());
                while i < sa.len() && j < sb.len() {
                    match sa[i].field.cmp(&sb[j].field) {
                        Ordering::Less => i += 1,
                        Ordering::Greater => j += 1,
                        Ordering::Equal => {
                            if sa[i].perm.conflicts(sb[j].perm) {
                                return Some(ViewConflict {
                                    field: Some(sa[i].field),
                                    existing: sa[i].perm,
                                    requested: sb[j].perm,
                                });
                            }
                            i += 1;
                            j += 1;
                        }
                    }
                }
                None
            }
        }
    }

    /// Check whether a single direct field access `(field, perm)` is legal inside this view.
    pub fn check_field_access(&self, field: FieldId, required: FieldPerm) -> Result<(), ViewError> {
        match self.perm_of(field) {
            None => Err(ViewError::FieldOutsideView { field, required }),
            Some(have) if !have.satisfies(required) => {
                Err(ViewError::MutatingSharedField { field })
            }
            Some(_) => Ok(()),
        }
    }

    /// Verify that all views in `simultaneous` are pairwise conflict-free (e.g. a multi-way
    /// simultaneous view split).
    pub fn check_simultaneous_borrows(simultaneous: &[&ViewSpec<'_>]) -> Result<(), ViewConflict> {
        for i in 0..simultaneous.len() {
            for j in (i + 1)..simultaneous.len() {
                if let Some(conflict) = simultaneous[i].conflicts_with(simultaneous[j]) {
                    return Err(conflict);
                }
            }
        }
        Ok(())
    }
}

/// Complete view reference type `&'r {fields} BaseDef`.
#[derive(Debug, PartialEq, Eq)]
pub struct ViewType<'a> {
    pub base: Def,
    pub region: Region,
    pub spec: ViewSpec<'a>,
}

impl<'a> ViewType<'a> {
    #[inline]
    pub fn new(base: Def, region: Region, spec: ViewSpec<'a>) -> Self {
        Self { base, region, spec }
    }

    /// Machine-level ABI is always identical to `&Self` / `&mut Self` (single pointer).
    #[inline]
    pub fn abi(&self) -> ViewAbi {
        self.spec.abi()
    }
}

// =================================================================================================
// Intra-Crate Body View Inference & `pub` Contract Verification (`edition.md` §3)
// =================================================================================================

/// Visibility of a method for view inference (`edition.md` §3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MethodVis {
    /// Private method: minimal view is inferred from body + callees (including recursive SCCs).
    Private,
    /// Public method: must declare its view explicitly; body must be a subview of the declaration.
    Public,
}

/// Summary of one method's receiver accesses and same-receiver calls for view inference/checking.
pub struct MethodSummary<'a> {
    pub vis: MethodVis,
    /// Declared view (`Some` required for `Public`; optional annotation for `Private`).
    pub declared: Option<ViewSpec<'a>>,
    /// Direct field reads/writes on `self` in the method body.
    pub direct_accesses: &'a [ViewEntry],
    /// Whether the body passes `self` as a whole `&Self`/`&mut Self` to an un-viewed function.
    pub whole_escape: Option<FieldPerm>,
    /// Indices of other methods in the same `impl` called on `self`.
    pub self_callees: &'a [usize],
}

/// Result of inferring and checking views across a set of methods on one struct.
pub struct InferredViews<'a> {
    /// Effective view of each method (inferred for private, declared for `pub`).
    pub views: GuardedVec<'a, ViewSpec<'a>>,
}

/// Infer minimal views for all private methods via deterministic Kleene fixed-point iteration
/// (soundly handling arbitrary and mutually recursive call graphs!), and verify every declared
/// view (especially all `pub` methods) against the body's actual accesses.
pub fn infer_and_check_methods<'a>(
    methods: &[MethodSummary<'a>],
    alloc: Alloc<'a>,
) -> Result<InferredViews<'a>, (usize, ViewError)> {
    let n = methods.len();
    for (i, m) in methods.iter().enumerate() {
        if m.vis == MethodVis::Public && m.declared.is_none() {
            return Err((i, ViewError::MissingPublicView));
        }
        for &callee in m.self_callees {
            if callee >= n {
                return Err((i, ViewError::UnknownCallee { callee }));
            }
        }
    }

    // A malformed public view can panic during union or contract checking.
    let mut current = guard(with alloc = alloc { Vec::with_capacity(n) }, alloc);
    let mut body_base = guard(with alloc = alloc { Vec::with_capacity(n) }, alloc);
    for m in methods {
        let mut base = ViewSpec::from_entries(m.direct_accesses, alloc);
        if let Some(wp) = m.whole_escape {
            base = base.union(&ViewSpec::Whole(wp), alloc);
        }
        with alloc = alloc {
            current.0.push(base.clone_in(alloc));
            body_base.0.push(base);
        }
    }

    // Kleene fixed-point over call edges (monotone on a finite height lattice -> guaranteed
    // termination in at most `n * (fields + 2)` rounds!).
    let mut changed = true;
    while changed {
        changed = false;
        for i in 0..n {
            let mut next = body_base.0[i].clone_in(alloc);
            for &callee in methods[i].self_callees {
                // An annotated private method also exposes its declared view to callers.
                let callee_view = match &methods[callee].declared {
                    Some(decl) => decl,
                    None => &current.0[callee],
                };
                next = next.union(callee_view, alloc);
            }
            if next != current.0[i] {
                current.0[i] = next;
                changed = true;
            }
        }
    }

    // Verify declared contracts (`pub` methods MUST NOT exceed their declared view!).
    let mut effective: GuardedVec<'a, ViewSpec<'a>> = GuardedVec::with_capacity_in(n, alloc);
    for (i, m) in methods.iter().enumerate() {
        if let Some(ref declared) = m.declared {
            if let Err(err) = current.0[i].subview_of(declared) {
                let mapped = match err {
                    ViewError::FieldOutsideView { field, required } => {
                        ViewError::BodyExceedsDeclaredView { field: Some(field), required }
                    }
                    ViewError::MutatingSharedField { field } => {
                        ViewError::BodyExceedsDeclaredView {
                            field: Some(field),
                            required: FieldPerm::Unique,
                        }
                    }
                    ViewError::PartialCannotSatisfyWhole { required } => {
                        ViewError::BodyExceedsDeclaredView { field: None, required }
                    }
                    ViewError::WholeSharedCannotSatisfyUnique => {
                        ViewError::BodyExceedsDeclaredView {
                            field: None,
                            required: FieldPerm::Unique,
                        }
                    }
                    ViewError::MissingPublicView | ViewError::UnknownCallee { .. }
                    | ViewError::BodyExceedsDeclaredView { .. } => err,
                };
                return Err((i, mapped));
            }
            effective.push(declared.clone_in(alloc));
        } else {
            effective.push(current.0[i].clone_in(alloc));
        }
    }

    Ok(InferredViews { views: effective })
}

// =================================================================================================
// Zero-Allocation 256-Bit Partial-Borrow View Types (`&mut S.{a, b}` / `&S.{c}`)
// =================================================================================================

/// Fixed 256-bit field bitset (`[u64; 4]`) for zero-allocation partial-borrow view types
/// (`&mut S.{a, b}`, `&S.{c}`).
///
/// Represents any subset of up to 256 struct fields (`0..256`) with `Copy`, `const fn`
/// set-algebra operations and zero heap allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldSet(pub [u64; 4]);

impl FieldSet {
    /// Maximum number of fields directly tracked in a [`FieldSet`].
    pub const MAX_FIELDS: u16 = 256;

    /// Empty field set (`S.{}` — borrows no fields).
    pub const EMPTY: Self = Self([0, 0, 0, 0]);

    /// Full field set (`&S` / `&mut S` — borrows all fields of `S`).
    pub const ALL: Self = Self([u64::MAX, u64::MAX, u64::MAX, u64::MAX]);

    /// Constructs a singleton set containing only `field` (or [`Self::EMPTY`] if `field >= 256`).
    #[inline]
    pub const fn singleton(field: u16) -> Self {
        let word = field >> 6;
        let bit = Cast::<u16, u32>::widen(field & 63);
        let mask = 1u64 << bit;
        match word {
            0 => Self([mask, 0, 0, 0]),
            1 => Self([0, mask, 0, 0]),
            2 => Self([0, 0, mask, 0]),
            3 => Self([0, 0, 0, mask]),
            _ => Self::EMPTY,
        }
    }

    /// Returns `self` with `field` added (`const`-friendly builder).
    #[inline]
    pub const fn with(self, field: u16) -> Self {
        self.union(Self::singleton(field))
    }

    /// Constructs a [`FieldSet`] containing every field id in `fields`.
    #[inline]
    pub fn from_fields(fields: &[u16]) -> Self {
        let mut set = Self::EMPTY;
        for &f in fields {
            set = set.union(Self::singleton(f));
        }
        set
    }

    /// Set union (`self ∪ other`).
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        let Self([a0, a1, a2, a3]) = self;
        let Self([b0, b1, b2, b3]) = other;
        Self([a0 | b0, a1 | b1, a2 | b2, a3 | b3])
    }

    /// Set intersection (`self ∩ other`).
    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        let Self([a0, a1, a2, a3]) = self;
        let Self([b0, b1, b2, b3]) = other;
        Self([a0 & b0, a1 & b1, a2 & b2, a3 & b3])
    }

    /// Set difference (`self \ other`).
    #[inline]
    pub const fn difference(self, other: Self) -> Self {
        let Self([a0, a1, a2, a3]) = self;
        let Self([b0, b1, b2, b3]) = other;
        Self([a0 & !b0, a1 & !b1, a2 & !b2, a3 & !b3])
    }

    /// Returns `true` iff no fields are set.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        let Self([w0, w1, w2, w3]) = *self;
        (w0 | w1 | w2 | w3) == 0
    }

    /// Returns `true` iff every field in `self` is also present in `other` (`self ⊆ other`).
    #[inline]
    pub const fn is_subset_of(&self, other: &Self) -> bool {
        let Self([a0, a1, a2, a3]) = *self;
        let Self([b0, b1, b2, b3]) = *other;
        ((a0 & !b0) | (a1 & !b1) | (a2 & !b2) | (a3 & !b3)) == 0
    }

    /// Returns `true` iff `self` and `other` share no fields (`self ∩ other == ∅`).
    #[inline]
    pub const fn is_disjoint(&self, other: &Self) -> bool {
        let Self([a0, a1, a2, a3]) = *self;
        let Self([b0, b1, b2, b3]) = *other;
        ((a0 & b0) | (a1 & b1) | (a2 & b2) | (a3 & b3)) == 0
    }

    /// Returns `true` iff `field` is present in `self`.
    #[inline]
    pub const fn contains(&self, field: u16) -> bool {
        let Self([w0, w1, w2, w3]) = *self;
        let word = field >> 6;
        let bit = Cast::<u16, u32>::widen(field & 63);
        let mask = 1u64 << bit;
        match word {
            0 => (w0 & mask) != 0,
            1 => (w1 & mask) != 0,
            2 => (w2 & mask) != 0,
            3 => (w3 & mask) != 0,
            _ => false,
        }
    }

    /// Number of fields set in `self` (`0..=256`).
    #[inline]
    pub const fn count(&self) -> u32 {
        let Self([w0, w1, w2, w3]) = *self;
        w0.count_ones() + w1.count_ones() + w2.count_ones() + w3.count_ones()
    }

    /// Returns a [`FieldSet`] with bits `0..n_fields` set (saturated at 256).
    #[inline]
    pub const fn all_of(n_fields: u16) -> Self {
        if n_fields >= 256 {
            return Self::ALL;
        }
        let mut words = [0u64; 4];
        let full_words = Cast::<u16, usize>::widen(n_fields >> 6);
        let rem_bits = Cast::<u16, u32>::widen(n_fields & 63);
        let mut i = 0;
        while i < full_words {
            words[i] = u64::MAX;
            i += 1;
        }
        if rem_bits > 0 && full_words < 4 {
            words[full_words] = (1u64 << rem_bits) - 1;
        }
        Self(words)
    }

    /// Lowest set field index (`0..256`), or `None` if empty.
    #[inline]
    pub const fn first_set(&self) -> Option<u16> {
        let Self([w0, w1, w2, w3]) = *self;
        if w0 != 0 {
            return Some(Cast::<u32, u16>::truncate(w0.trailing_zeros()));
        }
        if w1 != 0 {
            return Some(64 + Cast::<u32, u16>::truncate(w1.trailing_zeros()));
        }
        if w2 != 0 {
            return Some(128 + Cast::<u32, u16>::truncate(w2.trailing_zeros()));
        }
        if w3 != 0 {
            return Some(192 + Cast::<u32, u16>::truncate(w3.trailing_zeros()));
        }
        None
    }
}

/// Zero-allocation mixed-permission view over a struct's fields (`&S.{a, mut b}`, `&mut S.{a}`,
/// `&S.{.. - b}`, `&S.{}`).
///
/// Invariant: `writable ⊆ readable` (every mutable field is also readable).
/// - `&S` (whole shared): `readable = ALL, writable = EMPTY`
/// - `&mut S` (whole mutable): `readable = ALL, writable = ALL`
/// - `&S.{}` (empty): `readable = EMPTY, writable = EMPTY`
/// - `&S.{a, mut b}`: `readable = {a, b}, writable = {b}`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldView {
    /// Fields readable through this view (`Shared` or `Unique`).
    pub readable: FieldSet,
    /// Fields mutably accessible through this view (`Unique`; always a subset of `readable`).
    pub writable: FieldSet,
}

impl FieldView {
    /// Empty view (`&self.{}`): borrows no fields and conflicts with nothing.
    pub const EMPTY: Self = Self { readable: FieldSet::EMPTY, writable: FieldSet::EMPTY };

    /// Whole-struct shared borrow (`&S`).
    pub const WHOLE_SHARED: Self = Self { readable: FieldSet::ALL, writable: FieldSet::EMPTY };

    /// Whole-struct mutable borrow (`&mut S`).
    pub const WHOLE_MUT: Self = Self { readable: FieldSet::ALL, writable: FieldSet::ALL };

    /// Construct a canonical `FieldView` enforcing `writable ⊆ readable`.
    #[inline]
    pub const fn new(readable: FieldSet, writable: FieldSet) -> Self {
        Self { readable: readable.union(writable), writable }
    }

    /// Shared-only partial view `&S.{fields}`.
    #[inline]
    pub const fn shared(fields: FieldSet) -> Self {
        Self { readable: fields, writable: FieldSet::EMPTY }
    }

    /// All-mutable partial view `&mut S.{fields}`.
    #[inline]
    pub const fn unique(fields: FieldSet) -> Self {
        Self { readable: fields, writable: fields }
    }

    /// Complement view `&S.{.. - excluded}` or `&mut S.{.. - excluded}` over `n_fields` fields,
    /// with optional explicit mutable overrides `mut_overrides` (e.g. `&self.{.. - a, mut b}`).
    #[inline]
    pub const fn from_complement(
        n_fields: u16,
        excluded: FieldSet,
        outer_mut: bool,
        mut_overrides: FieldSet,
    ) -> Self {
        let base = FieldSet::all_of(n_fields).difference(excluded);
        let writable = if outer_mut { base } else { base.intersect(mut_overrides) };
        Self { readable: base, writable }
    }

    /// Fields that are borrowed ONLY as shared (`readable \ writable`).
    #[inline]
    pub const fn shared_only(&self) -> FieldSet {
        self.readable.difference(self.writable)
    }

    /// True if no fields are borrowed (`&self.{}`).
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.readable.is_empty() && self.writable.is_empty()
    }

    /// True if this is an un-narrowed whole-struct borrow (`&S` or `&mut S`).
    #[inline]
    pub const fn is_whole(&self) -> bool {
        let Self { readable: FieldSet([r0, r1, r2, r3]), writable: FieldSet([w0, w1, w2, w3]) } = *self;
        let all_r = (r0 & r1 & r2 & r3) == u64::MAX;
        let all_w = (w0 & w1 & w2 & w3) == u64::MAX;
        let no_w = (w0 | w1 | w2 | w3) == 0;
        all_r && (all_w || no_w)
    }

    /// True if any field has mutable/unique access (determines ABI pointer mutability).
    #[inline]
    pub const fn has_writable(&self) -> bool {
        !self.writable.is_empty()
    }

    /// True iff `self` (available view) can soundly narrow/coerce to `want` (required view):
    /// every readable field required by `want` is readable in `self`, and every writable field
    /// required by `want` is writable in `self`.
    #[inline]
    pub const fn can_narrow_to(&self, want: &Self) -> bool {
        self.writable.is_subset_of(&self.readable)
            && want.writable.is_subset_of(&want.readable)
            && want.readable.is_subset_of(&self.readable)
            && want.writable.is_subset_of(&self.writable)
    }

    /// Exact set of fields where simultaneous views `self` and `other` on the same place conflict
    /// under XOR mutability (`Empty` iff the two views can coexist).
    #[inline]
    pub const fn conflict_fields(&self, other: &Self) -> FieldSet {
        // Public struct literals can omit readable bits. Two writers still alias.
        self.writable.intersect(other.readable.union(other.writable))
            .union(other.writable.intersect(self.readable))
    }

    /// True iff `self` and `other` conflict on at least one field.
    #[inline]
    pub const fn conflicts_with(&self, other: &Self) -> bool {
        !self.conflict_fields(other).is_empty()
    }

    /// Least upper bound (`self ∪ other`) for private-method view inference.
    #[inline]
    pub const fn union(&self, other: &Self) -> Self {
        Self {
            readable: self.readable.union(other.readable),
            writable: self.writable.union(other.writable),
        }
    }

    /// Check whether a single direct field access (`field`, `is_mut`) is legal inside `self`.
    #[inline]
    pub const fn check_field_access(&self, field: u16, is_mut: bool) -> Result<(), ViewError> {
        if !self.readable.contains(field) {
            return Err(ViewError::FieldOutsideView {
                field: FieldId(Cast::<u16, u32>::widen(field)),
                required: if is_mut { FieldPerm::Unique } else { FieldPerm::Shared },
            });
        }
        if is_mut && !self.writable.contains(field) {
            return Err(ViewError::MutatingSharedField {
                field: FieldId(Cast::<u16, u32>::widen(field)),
            });
        }
        Ok(())
    }

    /// Encode into 64 deterministic little-endian bytes for head-record persistence.
    #[inline]
    pub const fn to_bytes(&self) -> [u8; 64] {
        let mut out = [0u8; 64];
        let words = [
            self.readable.0[0],
            self.readable.0[1],
            self.readable.0[2],
            self.readable.0[3],
            self.writable.0[0],
            self.writable.0[1],
            self.writable.0[2],
            self.writable.0[3],
        ];
        let mut i = 0;
        while i < 8 {
            let b = words[i].to_le_bytes();
            let base = i * 8;
            out[base] = b[0];
            out[base + 1] = b[1];
            out[base + 2] = b[2];
            out[base + 3] = b[3];
            out[base + 4] = b[4];
            out[base + 5] = b[5];
            out[base + 6] = b[6];
            out[base + 7] = b[7];
            i += 1;
        }
        out
    }

    /// Decode from 64 little-endian bytes, restoring the `writable ⊆ readable` invariant.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 64]) -> Self {
        let mut w = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            let base = i * 8;
            w[i] = u64::from_le_bytes([
                bytes[base],
                bytes[base + 1],
                bytes[base + 2],
                bytes[base + 3],
                bytes[base + 4],
                bytes[base + 5],
                bytes[base + 6],
                bytes[base + 7],
            ]);
            i += 1;
        }
        Self::new(FieldSet([w[0], w[1], w[2], w[3]]), FieldSet([w[4], w[5], w[6], w[7]]))
    }
}

/// Borrow mutability of a homogeneous partial-borrow [`PlaceViewTy`] (`&S.{...}` vs `&mut S.{...}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ViewMut {
    /// Shared borrow (`&S.{...}`): read-only, compatible with concurrent shared borrows.
    Shared,
    /// Exclusive mutable borrow (`&mut S.{...}`): read/write, conflicts with any overlapping borrow.
    Mut,
}

impl ViewMut {
    /// Converts into [`FieldPerm`].
    #[inline]
    pub const fn to_field_perm(self) -> FieldPerm {
        match self {
            Self::Shared => FieldPerm::Shared,
            Self::Mut => FieldPerm::Unique,
        }
    }

    /// Converts from [`FieldPerm`].
    #[inline]
    pub const fn from_field_perm(perm: FieldPerm) -> Self {
        match perm {
            FieldPerm::Shared => Self::Shared,
            FieldPerm::Unique => Self::Mut,
        }
    }
}

/// Partial-borrow view type on a struct place (`&mut S.{a, b}` or `&S.{c}`), carrying zero heap
/// allocations and identical single-pointer machine ABI to `&S` / `&mut S`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PlaceViewTy {
    /// Nominal struct type identifier (`Def.0` / ADT id).
    pub struct_id: u32,
    /// Shared (`&`) or exclusive (`&mut`) view permission.
    pub mutability: ViewMut,
    /// Exact subset of fields accessible through this view (`FieldSet::ALL` for whole `&S`/`&mut S`).
    pub fields: FieldSet,
}

impl PlaceViewTy {
    /// Constructs a partial-borrow view type on `struct_id`.
    #[inline]
    pub const fn new(struct_id: u32, mutability: ViewMut, fields: FieldSet) -> Self {
        Self { struct_id, mutability, fields }
    }

    /// Constructs a shared partial view `&S.{fields}`.
    #[inline]
    pub const fn shared(struct_id: u32, fields: FieldSet) -> Self {
        Self { struct_id, mutability: ViewMut::Shared, fields }
    }

    /// Constructs a mutable partial view `&mut S.{fields}`.
    #[inline]
    pub const fn unique(struct_id: u32, fields: FieldSet) -> Self {
        Self { struct_id, mutability: ViewMut::Mut, fields }
    }

    /// Whole-struct shared borrow `&S` (`FieldSet::ALL`).
    #[inline]
    pub const fn whole_shared(struct_id: u32) -> Self {
        Self { struct_id, mutability: ViewMut::Shared, fields: FieldSet::ALL }
    }

    /// Whole-struct mutable borrow `&mut S` (`FieldSet::ALL`).
    #[inline]
    pub const fn whole_mut(struct_id: u32) -> Self {
        Self { struct_id, mutability: ViewMut::Mut, fields: FieldSet::ALL }
    }

    /// Returns `true` iff two simultaneous views of the same struct conflict under XOR mutability:
    /// `(self.mutability == Mut || other.mutability == Mut) && !self.fields.is_disjoint(&other.fields)`.
    #[inline]
    pub const fn conflicts_with(&self, other: &Self) -> bool {
        self.struct_id == other.struct_id
            && (matches!(self.mutability, ViewMut::Mut)
                || matches!(other.mutability, ViewMut::Mut))
            && !self.fields.is_disjoint(&other.fields)
    }

    /// Returns `true` iff `self` can soundly narrow/reborrow to `target`:
    /// same struct, `target.fields ⊆ self.fields`, and `Mut -> Mut|Shared` / `Shared -> Shared`.
    #[inline]
    pub const fn can_narrow_to(&self, target: &Self) -> bool {
        let mut_ok = match (self.mutability, target.mutability) {
            (ViewMut::Mut, ViewMut::Mut | ViewMut::Shared) => true,
            (ViewMut::Shared, ViewMut::Shared) => true,
            (ViewMut::Shared, ViewMut::Mut) => false,
        };
        self.struct_id == target.struct_id && mut_ok && target.fields.is_subset_of(&self.fields)
    }

    /// Splits `&mut S.{a, b, c}` (or `&S.{a, b, c}`) into two disjoint views
    /// `(&mut S.{subset}, &mut S.{fields \ subset})`, returning `None` if `subset ⊈ self.fields`.
    #[inline]
    pub const fn split(&self, subset: FieldSet) -> Option<(Self, Self)> {
        if !subset.is_subset_of(&self.fields) {
            return None;
        }
        let left = Self {
            struct_id: self.struct_id,
            mutability: self.mutability,
            fields: subset,
        };
        let right = Self {
            struct_id: self.struct_id,
            mutability: self.mutability,
            fields: self.fields.difference(subset),
        };
        Some((left, right))
    }
}

// =================================================================================================
// Tests (View Type Acceptance & Refusal Fixtures)
// =================================================================================================

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::{
        Alloc, FieldId, FieldPerm, FieldSet, FieldView, MethodSummary, MethodVis, Mutability,
        PlaceViewTy, ViewAbi, ViewConflict, ViewEntry, ViewError, ViewSpec, infer_and_check_methods,
    };

    fn alloc() -> Alloc<'static> {
        heap().alloc()
    }

    #[test]
    #[should_panic(expected = "noncanonical view fields")]
    fn reordered_entries_cannot_hide_a_unique_borrow() {
        let mut view = ViewSpec::from_entries(&[ViewEntry::unique(0), ViewEntry::shared(1)], alloc());
        if let ViewSpec::Fields(entries) = &mut view {
            entries.swap(0, 1);
        }
        let read = ViewSpec::from_entries(&[ViewEntry::shared(0)], alloc());
        assert!(view.conflicts_with(&read).is_some());
    }

    #[test]
    fn incomplete_method_tables_cannot_infer_empty_borrows() {
        let mut method = MethodSummary {
            vis: MethodVis::Public, declared: None, direct_accesses: &[],
            whole_escape: None, self_callees: &[],
        };
        assert_eq!(infer_and_check_methods(core::slice::from_ref(&method), alloc()).err(),
                   Some((0, ViewError::MissingPublicView)));
        method.vis = MethodVis::Private;
        method.self_callees = &[1];
        assert_eq!(infer_and_check_methods(&[method], alloc()).err(),
                   Some((0, ViewError::UnknownCallee { callee: 1 })));
    }

    #[test]
    fn caller_must_cover_declared_private_borrows() {
        let methods = [
            MethodSummary {
                vis: MethodVis::Public, declared: Some(ViewSpec::Empty), direct_accesses: &[],
                whole_escape: None, self_callees: &[1],
            },
            MethodSummary {
                vis: MethodVis::Private, declared: Some(ViewSpec::Whole(FieldPerm::Unique)),
                direct_accesses: &[], whole_escape: None, self_callees: &[],
            },
        ];
        assert_eq!(infer_and_check_methods(&methods, alloc()).err(),
                   Some((0, ViewError::BodyExceedsDeclaredView {
                       field: None, required: FieldPerm::Unique,
                   })));
    }

    #[test]
    fn overrides_cannot_grant_excluded_or_nonexistent_fields() {
        let view = FieldView::from_complement(2, FieldSet::singleton(1), false, FieldSet::ALL);
        assert_eq!(view, FieldView::unique(FieldSet::singleton(0)));
    }

    #[test]
    fn missing_read_bits_do_not_hide_two_writers() {
        let bad = FieldView { readable: FieldSet::EMPTY, writable: FieldSet::singleton(0) };
        assert!(bad.conflicts_with(&bad));
        assert!(!FieldView::WHOLE_MUT.can_narrow_to(&bad));
        assert!(!bad.can_narrow_to(&bad));
    }

    #[test]
    fn disjoint_and_mixed_views_do_not_conflict_and_preserve_abi() {
        let a = alloc();
        // struct Engine { 0: config, 1: cache, 2: metrics, 3: lru }
        let cache_view = ViewSpec::from_entries(&[ViewEntry::shared(0), ViewEntry::unique(1)], a);
        let metrics_view = ViewSpec::from_entries(&[ViewEntry::shared(0), ViewEntry::unique(2)], a);
        let config_only = ViewSpec::from_entries(&[ViewEntry::shared(0)], a);
        let lru_mut = ViewSpec::from_entries(&[ViewEntry::unique(3)], a);

        // Disjoint unique fields + overlapping shared `config` -> ALL THREE coexist simultaneously!
        assert!(ViewSpec::check_simultaneous_borrows(&[&cache_view, &metrics_view, &lru_mut]).is_ok());
        assert!(cache_view.conflicts_with(&config_only).is_none());

        // Conflicting: unique cache vs shared cache!
        let cache_read = ViewSpec::from_entries(&[ViewEntry::shared(1)], a);
        assert_eq!(
            cache_view.conflicts_with(&cache_read),
            Some(ViewConflict {
                field: Some(FieldId(1)),
                existing: FieldPerm::Unique,
                requested: FieldPerm::Shared,
            })
        );

        // Order independence & deduplication: `{1, 0, mut 1}` == `{0, mut 1}`!
        let unordered = ViewSpec::from_entries(
            &[ViewEntry::shared(1), ViewEntry::shared(0), ViewEntry::unique(1)],
            a,
        );
        assert_eq!(unordered, cache_view);

        // Residual after taking `cache_view` from Whole(Unique):
        // field 0 stays Shared, field 1 is gone, fields 2 & 3 stay Unique!
        let residual = ViewSpec::Whole(FieldPerm::Unique).residual_after(&cache_view, 4, a);
        assert_eq!(residual.perm_of(FieldId(0)), Some(FieldPerm::Shared));
        assert_eq!(residual.perm_of(FieldId(1)), None);
        assert_eq!(residual.perm_of(FieldId(2)), Some(FieldPerm::Unique));
        assert_eq!(residual.perm_of(FieldId(3)), Some(FieldPerm::Unique));
        assert!(metrics_view.subview_of(&residual).is_ok());

        // ABI invariant: 1 pointer unchanged (`edition.md` §3).
        assert_eq!(cache_view.abi(), ViewAbi { pointer_mutability: Mutability::Mut, pointer_words: 1 });
        assert_eq!(config_only.abi(), ViewAbi { pointer_mutability: Mutability::Not, pointer_words: 1 });
    }

    #[test]
    fn subview_narrowing_complement_and_field_access_checks() {
        let a = alloc();
        let wide = ViewSpec::from_entries(&[ViewEntry::unique(0), ViewEntry::shared(1)], a);
        let narrow_ok = ViewSpec::from_entries(&[ViewEntry::shared(0)], a);
        let narrow_mut_shared = ViewSpec::from_entries(&[ViewEntry::unique(1)], a);
        let narrow_outside = ViewSpec::from_entries(&[ViewEntry::shared(2)], a);

        assert!(narrow_ok.subview_of(&wide).is_ok());
        assert_eq!(
            narrow_mut_shared.subview_of(&wide),
            Err(ViewError::MutatingSharedField { field: FieldId(1) })
        );
        assert_eq!(
            narrow_outside.subview_of(&wide),
            Err(ViewError::FieldOutsideView { field: FieldId(2), required: FieldPerm::Shared })
        );

        // Complement view `&self.{.. - 1}` over 4 fields -> `{0, 2, 3}`!
        let comp = ViewSpec::from_complement(4, &[FieldId(1)], FieldPerm::Unique, a);
        assert!(comp.check_field_access(FieldId(0), FieldPerm::Unique).is_ok());
        assert!(comp.check_field_access(FieldId(1), FieldPerm::Shared).is_err());
        assert!(comp.check_field_access(FieldId(3), FieldPerm::Unique).is_ok());
        let sparse = ViewSpec::from_complement(
            65, &[FieldId(64), FieldId(1), FieldId(64), FieldId(66)], FieldPerm::Shared, a,
        );
        assert_eq!(sparse.entries().len(), 63);
        assert_eq!(sparse.entries().last(), Some(&ViewEntry::shared(63)));
        assert_eq!(sparse.perm_of(FieldId(1)), None);
    }

    #[test]
    fn private_scc_view_inference_and_pub_contract_enforcement() {
        let counting = blaze_own::testing::Counting::new(heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        let a = erased.handle();

        // Method 0 (private): reads field 0, calls private method 1
        // Method 1 (private): mutates field 1, calls private method 0 (mutually recursive!)
        // Method 2 (pub): declared `&self.{0, mut 1}`, calls method 0 -> ACCEPTED!
        let m0 = MethodSummary {
            vis: MethodVis::Private,
            declared: None,
            direct_accesses: &[ViewEntry::shared(0)],
            whole_escape: None,
            self_callees: &[1],
        };
        let m1 = MethodSummary {
            vis: MethodVis::Private,
            declared: None,
            direct_accesses: &[ViewEntry::unique(1)],
            whole_escape: None,
            self_callees: &[0],
        };
        let m2_ok = MethodSummary {
            vis: MethodVis::Public,
            declared: Some(ViewSpec::from_entries(&[ViewEntry::shared(0), ViewEntry::unique(1)], a)),
            direct_accesses: &[],
            whole_escape: None,
            self_callees: &[0],
        };

        let Ok(inferred) = infer_and_check_methods(&[m0, m1, m2_ok], a) else {
            panic!("mutually recursive views must infer and check");
        };
        let expected = ViewSpec::from_entries(&[ViewEntry::shared(0), ViewEntry::unique(1)], a);
        assert_eq!(inferred.views[0], expected);
        assert_eq!(inferred.views[1], expected);
        assert_eq!(inferred.views[2], expected);
        drop(inferred);
        drop(expected);
        assert_eq!(counting.live(), 0);

        // Now a `pub` method declaring only `&self.{0}` that calls private method 0 (which mutates field 1) -> REFUSED!
        let m0_b = MethodSummary {
            vis: MethodVis::Private,
            declared: None,
            direct_accesses: &[ViewEntry::shared(0)],
            whole_escape: None,
            self_callees: &[1],
        };
        let m1_b = MethodSummary {
            vis: MethodVis::Private,
            declared: None,
            direct_accesses: &[ViewEntry::unique(1)],
            whole_escape: None,
            self_callees: &[0],
        };
        let m2_bad = MethodSummary {
            vis: MethodVis::Public,
            declared: Some(ViewSpec::from_entries(&[ViewEntry::shared(0)], a)),
            direct_accesses: &[],
            whole_escape: None,
            self_callees: &[0],
        };
        let err = infer_and_check_methods(&[m0_b, m1_b, m2_bad], a);
        assert_eq!(
            err.err(),
            Some((
                2,
                ViewError::BodyExceedsDeclaredView {
                    field: Some(FieldId(1)),
                    required: FieldPerm::Unique,
                }
            ))
        );
        assert_eq!(counting.live(), 0);
    }

    #[test]
    fn field_set_256_const_ops_and_place_view_ty_split_narrow_conflict() {
        // Test across all 4 u64 words (bits 0, 63, 64, 127, 128, 191, 192, 255) plus OOB 256.
        const S_A: FieldSet = FieldSet::singleton(0).union(FieldSet::singleton(64));
        const S_B: FieldSet = FieldSet::singleton(128).union(FieldSet::singleton(255));
        const S_AB: FieldSet = S_A.union(S_B);

        assert_eq!(FieldSet::EMPTY.count(), 0);
        assert!(FieldSet::EMPTY.is_empty());
        assert_eq!(FieldSet::ALL.count(), 256);
        assert_eq!(FieldSet::singleton(256), FieldSet::EMPTY);
        assert!(!FieldSet::ALL.contains(256));

        assert_eq!(S_A.count(), 2);
        assert_eq!(S_B.count(), 2);
        assert_eq!(S_AB.count(), 4);
        assert!(S_A.contains(0));
        assert!(S_A.contains(64));
        assert!(!S_A.contains(128));
        assert!(S_B.contains(128));
        assert!(S_B.contains(255));
        assert!(S_A.is_disjoint(&S_B));
        assert!(!S_AB.is_disjoint(&S_A));
        assert!(S_A.is_subset_of(&S_AB));
        assert!(S_AB.is_subset_of(&FieldSet::ALL));
        assert!(!S_AB.is_subset_of(&S_A));
        assert_eq!(S_AB.intersect(S_A), S_A);
        assert_eq!(S_AB.difference(S_A), S_B);

        // PlaceViewTy split, narrowing, and conflict rules.
        let struct_id = 42u32;
        let full_mut = PlaceViewTy::whole_mut(struct_id);
        let full_shared = PlaceViewTy::whole_shared(struct_id);
        let view_ab_mut = PlaceViewTy::unique(struct_id, S_AB);
        let view_a_mut = PlaceViewTy::unique(struct_id, S_A);
        let view_b_mut = PlaceViewTy::unique(struct_id, S_B);
        let view_a_shared = PlaceViewTy::shared(struct_id, S_A);
        let view_other_struct = PlaceViewTy::unique(99, S_A);

        // Auto-narrowing: &mut S -> &mut S.{...} and &S.{...}; &S -> &S.{...} only.
        assert!(full_mut.can_narrow_to(&view_ab_mut));
        assert!(full_mut.can_narrow_to(&view_a_shared));
        assert!(full_shared.can_narrow_to(&view_a_shared));
        assert!(!full_shared.can_narrow_to(&view_a_mut));
        assert!(view_ab_mut.can_narrow_to(&view_a_mut));
        assert!(view_ab_mut.can_narrow_to(&view_a_shared));
        assert!(!view_a_mut.can_narrow_to(&view_ab_mut));
        assert!(!view_a_mut.can_narrow_to(&view_other_struct));

        // Disjoint split of `&mut S.{0, 64, 128, 255}` into `(&mut S.{0, 64}, &mut S.{128, 255})`.
        let Some((left, right)) = view_ab_mut.split(S_A) else {
            panic!("split of valid subset must succeed");
        };
        assert_eq!(left, view_a_mut);
        assert_eq!(right, view_b_mut);
        assert!(!left.conflicts_with(&right));
        assert!(view_a_mut.split(S_B).is_none());

        // Conflicts: overlapping Mut vs Mut and Mut vs Shared conflict; Shared vs Shared does not.
        assert!(view_ab_mut.conflicts_with(&view_a_mut));
        assert!(view_ab_mut.conflicts_with(&view_a_shared));
        assert!(view_a_shared.conflicts_with(&view_ab_mut));
        assert!(!view_a_shared.conflicts_with(&view_a_shared));
        assert!(!view_a_mut.conflicts_with(&view_other_struct));
    }

    #[test]
    fn field_view_mixed_complement_narrow_conflict_and_roundtrip() {
        // Mixed view `&S.{0, mut 1}` vs `&S.{0, mut 2}` -> compatible!
        let v_a_mut_b = FieldView::new(FieldSet::from_fields(&[0, 1]), FieldSet::singleton(1));
        let v_a_mut_c = FieldView::new(FieldSet::from_fields(&[0, 2]), FieldSet::singleton(2));
        let v_a_only = FieldView::shared(FieldSet::singleton(0));
        let v_mut_a = FieldView::unique(FieldSet::singleton(0));

        assert!(!v_a_mut_b.conflicts_with(&v_a_mut_c));
        assert_eq!(v_a_mut_b.conflict_fields(&v_a_mut_c), FieldSet::EMPTY);
        assert!(v_a_mut_b.conflicts_with(&v_mut_a));
        assert_eq!(v_a_mut_b.conflict_fields(&v_mut_a), FieldSet::singleton(0));

        // Subtyping / narrowing:
        assert!(FieldView::WHOLE_MUT.can_narrow_to(&v_a_mut_b));
        assert!(!FieldView::WHOLE_SHARED.can_narrow_to(&v_a_mut_b));
        assert!(FieldView::WHOLE_SHARED.can_narrow_to(&v_a_only));
        assert!(v_a_mut_b.can_narrow_to(&v_a_only));
        assert!(v_a_mut_b.can_narrow_to(&FieldView::unique(FieldSet::singleton(1))));
        assert!(!v_a_mut_b.can_narrow_to(&v_mut_a));
        assert!(v_a_mut_b.can_narrow_to(&FieldView::EMPTY));

        // Direct field access checks:
        assert_eq!(v_a_mut_b.check_field_access(0, false), Ok(()));
        assert_eq!(v_a_mut_b.check_field_access(0, true), Err(ViewError::MutatingSharedField { field: FieldId(0) }));
        assert_eq!(v_a_mut_b.check_field_access(1, true), Ok(()));
        assert_eq!(
            v_a_mut_b.check_field_access(2, false),
            Err(ViewError::FieldOutsideView { field: FieldId(2), required: FieldPerm::Shared })
        );

        // Complement view `&self.{.. - 1, mut 2}` over 4 fields -> readable {0, 2, 3}, writable {2}.
        let comp = FieldView::from_complement(4, FieldSet::singleton(1), false, FieldSet::singleton(2));
        assert_eq!(comp.readable, FieldSet::from_fields(&[0, 2, 3]));
        assert_eq!(comp.writable, FieldSet::singleton(2));
        assert_eq!(comp.shared_only(), FieldSet::from_fields(&[0, 3]));

        // Deterministic 64-byte roundtrip:
        assert_eq!(FieldView::from_bytes(v_a_mut_b.to_bytes()), v_a_mut_b);
        assert_eq!(FieldView::from_bytes(comp.to_bytes()), comp);
        assert!(FieldView::WHOLE_SHARED.is_whole());
        assert!(FieldView::WHOLE_MUT.is_whole());
        assert!(!v_a_mut_b.is_whole());
    }
}
