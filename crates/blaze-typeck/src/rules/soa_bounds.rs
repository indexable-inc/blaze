//! Type-checker rule for `Soa<T>` shared-length equality tracking and length-refined
//! bounds-check elimination (`u32 is 0..soa.len`).
//!
//! Tracks symbolic length equivalence classes in [`SoaLenEnv`]:
//! - Every column of a `Soa<T>` (`col_a`, `col_b`, ...) shares the exact same [`SymLen`] as its
//!   parent `soa`.
//! - Derived slice bindings (`let col_a = soa.col_a()`) and checked length equalities
//!   (`assert_eq!(a.len(), b.len())`) propagate into the same equivalence class via an iterative
//!   (non-recursive) union-find table.
//! - Control-flow guards (`for i in 0..soa.len()`, `if idx < col_a.len()`) lexically narrow an
//!   index local into [`LenRefinedIdx`] (`T is 0..LEN`), automatically popped on scope exit and
//!   invalidated on index reassignment or container mutation.
//! - [`check_soa_column_index`] and [`check_trait_index_bounds`] verify `target[index_local]` via
//!   [`blaze_ty::pat_ty::proves_in_bounds`] and Flux POPL '25 Generic Associated Refinements
//!   ([`AssocRefinement`], [`TraitIndexRefinement`], [`IndexBoundProof`]), emitting
//!   [`BoundsCheckElided`] witnesses and [`AssumeBoundsHint`] payloads for LIR `Op::Assume`
//!   lowering whenever statically in bounds.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{Alloc, DropWith, blaze_int::Cast};
use blaze_ty::pat_ty::{
    AssocRefinement, AssumeBoundsHint, IdxIntTy, IndexBoundError, IndexBoundProof,
    IndexRefinementArg, IntInterval, IntPatTy, LenRefinedIdx, SoaColumnLayout, SymLen,
    TraitIndexRefinement, domain_bounds, proves_in_bounds,
};
use blaze_ty::soa_ty::{SoaColStorage, SoaFieldDesc, SoaLayoutError, SoaLayoutPlan};

use crate::body::{BinOp, Expr, Lit, Pat, UnOp};
use crate::columns::AdjustKind;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ExprId, FloatTy, IntTy, ItemKey, LangItem, Mutbl, Name, PatId, RecordSchema, UintTy};
use crate::machine::{Lower, Machine};
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx};
use crate::world::{AdtKind, World};

/// A container or `Soa<T>` column whose symbolic length is tracked by [`SoaLenEnv`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ContainerRef {
    /// A local binding holding a `Soa<T>`, `Vec<T>`, or slice (`soa`, `col_a`, `other_vec`).
    Local(PatId),
    /// A named column projected from a `Soa<T>` local (`soa.dom_tin`, `soa.idom`).
    SoaField { soa: PatId, field: Name },
}

/// How an index local's `0..LEN` refinement was established.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RefinementOrigin {
    /// `for i in 0..container.len()` or `if 0 <= i && i < container.len()`.
    RangeFromZero,
    /// `if i < container.len()` where `i` has an unsigned integer type (`u8..u128`, `usize`).
    UnsignedLtLenGuard,
    /// Explicit refined type annotation (`idx: u32 is 0..soa.len`) or `BrandedIdx<'id>`.
    ExplicitAnnotation,
    /// Closure-free path-dependent `for i in col.indices()` binding (`i: Idx<col>`).
    ForIndices,
    /// Flux POPL '25 Generic Associated Refinement (`TraitIndexRefinement` -> `IndexBoundProof`).
    TraitAssocRefinement,
}

/// Closure-free path-dependent index type `Idx<col>` tied directly to a container's root place
/// (`col_root`) and its symbolic length (`len_sym`).
///
/// Eliminates rank-2 `with_soa_branded(|len| ...)` closures: `for i in nodes.indices()` binds
/// `i: Idx<nodes>` directly in lexical scope while preserving the exact same zero-cost
/// bounds-check-free guarantee across all columns of `nodes`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PathDepIdx {
    /// Root container local identifier (`PatId.0`).
    pub col_root: u32,
    /// Canonical symbolic length of `col_root` when this index was bound.
    pub len_sym: SymLen,
}

impl PathDepIdx {
    /// Constructs `Idx<col_root>` bounded by `len_sym`.
    #[inline]
    pub const fn new(col_root: u32, len_sym: SymLen) -> Self {
        Self { col_root, len_sym }
    }

    /// Lowers this path-dependent index into its [`LenRefinedIdx`] (`base is 0..len_sym`).
    #[inline]
    pub const fn to_len_refined(self, base: IdxIntTy) -> LenRefinedIdx {
        LenRefinedIdx::new(base, self.len_sym)
    }

    /// Returns `true` iff this `Idx<col>` proves `0 <= idx < target_len`.
    #[inline]
    pub const fn proves_len(self, target_len: SymLen) -> bool {
        self.len_sym.0 == target_len.0
    }
}

/// Lexical loop binding produced by closure-free `for i in col.indices()`.
///
/// Binds `idx_local` to `idx: Idx<col>` inside the loop body and carries the [`ScopeMark`] to
/// restore automatically on loop exit via [`SoaLenEnv::exit_for_indices`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ForIndicesBinding {
    pub idx_local: PatId,
    pub idx: PathDepIdx,
    pub base: IdxIntTy,
    pub scope: ScopeMark,
}

/// Proof witness emitted by [`check_soa_column_index`] for LIR lowering, certifying that
/// `target[index_local]` at `expr` is statically in bounds and requires no runtime bounds check.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BoundsCheckElided {
    /// Indexing expression (`col_b[idx]`) authorized to elide its bounds check.
    pub expr: ExprId,
    /// Local variable holding the refined index.
    pub index_local: PatId,
    /// Container or `Soa<T>` column being indexed.
    pub target: ContainerRef,
    /// Canonical symbolic length shared by `index_local` and `target`.
    pub proven_len: SymLen,
    /// Canonical refined index type (`base is 0..proven_len`).
    pub refined_idx: LenRefinedIdx,
    /// How the index refinement was established.
    pub origin: RefinementOrigin,
}

/// Reason a bounds check could not be elided (or a guard failed to establish `0..LEN`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BoundsCheckRejected {
    Allocation(crate::AllocationCause),
    /// Target container or column has no tracked symbolic length in [`SoaLenEnv`].
    UnknownContainer { target: ContainerRef },
    /// Index local has no active `0..LEN` refinement in the current scope.
    UnguardedIndex { index_local: PatId, target: ContainerRef, target_len: SymLen },
    /// Index is refined for `index_len`, which is not proven equal to `target_len`.
    LengthMismatch {
        index_local: PatId,
        index_len: SymLen,
        target: ContainerRef,
        target_len: SymLen,
    },
    /// Signed index guarded only by `i < container.len()` without proving `i >= 0`.
    SignedIndexNotProvenNonNegative { index_local: PatId, base: IdxIntTy },
}

impl fmt::Display for BoundsCheckRejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            BoundsCheckRejected::Allocation(cause) => write!(f, "recording index witness failed: {cause}"),
            BoundsCheckRejected::UnknownContainer { target } => {
                write!(f, "container {target:?} has no tracked symbolic length")
            }
            BoundsCheckRejected::UnguardedIndex { index_local, target, target_len } => {
                write!(
                    f,
                    "unguarded index {index_local:?} cannot elide bounds check on {target:?} ({target_len})"
                )
            }
            BoundsCheckRejected::LengthMismatch { index_local, index_len, target, target_len } => {
                write!(
                    f,
                    "index {index_local:?} is bounded by {index_len}, which does not match {target:?}'s {target_len}"
                )
            }
            BoundsCheckRejected::SignedIndexNotProvenNonNegative { index_local, base } => {
                write!(
                    f,
                    "signed index {index_local:?} ({base:?}) requires proving `>= 0` in addition to `< len`"
                )
            }
        }
    }
}

/// Lexical scope checkpoint returned by [`SoaLenEnv::push_scope`] and restored by
/// [`SoaLenEnv::pop_scope`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ScopeMark(usize);

#[derive(Clone, Copy, Debug)]
struct NarrowEntry {
    local: PatId,
    binding: Option<(LenRefinedIdx, RefinementOrigin)>,
}

/// Flow-sensitive symbolic length and index-refinement environment for one body.
///
/// Tracks `Soa<T>` shared-length equalities (`col_a.len == col_b.len == soa.len`), narrows
/// control-flow guards into [`LenRefinedIdx`], and accumulates [`BoundsCheckElided`] witnesses
/// for LIR. Growth and teardown use the caller’s allocation grant.
#[blaze::linear]
pub struct SoaLenEnv {
    /// Iterative union-find parent table indexed by `SymLen.0`.
    parents: blaze_own::cap::Vec<u32>,
    /// Statically known inclusive minimum length per canonical `SymLen` class (`0` when unknown).
    min_lens: blaze_own::cap::Vec<u128>,
    /// Statically known exact compile-time length per canonical `SymLen` class (e.g. `[T; N]`).
    exact_lens: blaze_own::cap::Vec<Option<u128>>,
    /// Current symbolic length for each tracked container or `Soa<T>` column.
    containers: blaze_own::cap::Vec<(ContainerRef, SymLen)>,
    /// Lexical stack of index narrowings and invalidations.
    narrowings: blaze_own::cap::Vec<NarrowEntry>,
    /// Proof witnesses emitted by [`check_soa_column_index`] and Flux [`TraitIndexRefinement`]
    /// discharge for LIR lowering.
    witnesses: blaze_own::cap::Vec<BoundsCheckElided>,
    /// LIR `Op::Assume` hints consumed from discharged Flux [`IndexBoundProof`] tokens.
    assume_hints: blaze_own::cap::Vec<(ExprId, AssumeBoundsHint)>,
}

impl DropWith<Alloc<'_>> for SoaLenEnv {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.parents.drop_with(alloc);
        self.min_lens.drop_with(alloc);
        self.exact_lens.drop_with(alloc);
        self.containers.drop_with(alloc);
        self.narrowings.drop_with(alloc);
        self.witnesses.drop_with(alloc);
        self.assume_hints.drop_with(alloc);
    }
}

impl SoaLenEnv {
    pub const fn new() -> Self {
        Self {
            parents: blaze_own::cap::Vec::new(),
            min_lens: blaze_own::cap::Vec::new(),
            exact_lens: blaze_own::cap::Vec::new(),
            containers: blaze_own::cap::Vec::new(),
            narrowings: blaze_own::cap::Vec::new(),
            witnesses: blaze_own::cap::Vec::new(),
            assume_hints: blaze_own::cap::Vec::new(),
        }
    }

    /// Allocates a fresh, distinct [`SymLen`] representing a new symbolic length class.
    pub fn fresh_sym_len(&mut self) -> Result<SymLen, CheckError> using alloc: Alloc<'_> {
        let id = crate::table_index(self.parents.len())?;
        // Reserve the entire row before changing any column length.
        self.parents.try_reserve(1).map_err(table_alloc)?;
        self.min_lens.try_reserve(1).map_err(table_alloc)?;
        self.exact_lens.try_reserve(1).map_err(table_alloc)?;
        self.parents.try_push(id).map_err(|r| table_alloc(r.why))?;
        self.min_lens.try_push(0).map_err(|r| table_alloc(r.why))?;
        self.exact_lens.try_push(None).map_err(|r| table_alloc(r.why))?;
        Ok(SymLen(id))
    }

    /// Resolves `sym` to the canonical representative of its equality class (iterative, bounded).
    pub fn canonical_len(&self, sym: SymLen) -> SymLen {
        let len = self.parents.len();
        let mut cur = sym.0;
        let mut steps = 0usize;
        while steps < len {
            let idx = Cast::<u32, usize>::widen(cur);
            let Some(&parent) = self.parents.get(idx) else {
                return SymLen(cur);
            };
            if parent == cur {
                return SymLen(cur);
            }
            cur = parent;
            steps += 1;
        }
        SymLen(cur)
    }

    /// Unions two symbolic length classes (`a == b`), returning their canonical representative.
    pub fn equate_sym_lens(&mut self, a: SymLen, b: SymLen) -> SymLen {
        let ra = self.canonical_len(a);
        let rb = self.canonical_len(b);
        if ra == rb {
            return ra;
        }
        // Always attach the larger root under the smaller root for deterministic representatives
        // and strictly acyclic parent chains.
        let (root, child) = if ra.0 < rb.0 { (ra, rb) } else { (rb, ra) };
        let root_idx = Cast::<u32, usize>::widen(root.0);
        let child_idx = Cast::<u32, usize>::widen(child.0);
        if let Some(slot) = self.parents.get_mut(child_idx) {
            *slot = root.0;
        }
        let child_min = self.min_lens.get(child_idx).copied().unwrap_or(0);
        if let Some(slot) = self.min_lens.get_mut(root_idx) {
            if child_min > *slot {
                *slot = child_min;
            }
        }
        let child_exact = self.exact_lens.get(child_idx).copied().flatten();
        if let (Some(exact), Some(slot)) = (child_exact, self.exact_lens.get_mut(root_idx)) {
            if slot.is_none() {
                *slot = Some(exact);
            }
        }
        root
    }

    /// Sets or updates `container`'s bound symbolic length.
    fn bind_container_sym(&mut self, container: ContainerRef, sym: SymLen) -> Result<(), CheckError> using alloc: Alloc<'_> {
        if let Some(entry) = self.containers.iter_mut().find(|(c, _)| *c == container) {
            entry.1 = sym;
        } else {
            self.containers.try_push((container, sym)).map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    /// Registers an independent container (`Vec`, slice, array) with a fresh [`SymLen`].
    pub fn register_container(&mut self, container: ContainerRef) -> Result<SymLen, CheckError> using alloc: Alloc<'_> {
        self.containers.try_reserve(1).map_err(table_alloc)?;
        let sym = self.fresh_sym_len()?;
        self.bind_container_sym(container, sym)?;
        Ok(sym)
    }

    /// Registers a `Soa<T>` binding and all of its named columns under **one** shared [`SymLen`]
    /// (`col_a.len == col_b.len == soa.len`).
    pub fn register_soa(&mut self, soa: PatId, column_names: &[Name]) -> Result<SymLen, CheckError> using alloc: Alloc<'_> {
        let slots = column_names.len().checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
        self.containers.try_reserve(slots).map_err(table_alloc)?;
        let sym = self.fresh_sym_len()?;
        self.bind_container_sym(ContainerRef::Local(soa), sym)?;
        for &field in column_names {
            self.bind_container_sym(ContainerRef::SoaField { soa, field }, sym)?;
        }
        Ok(sym)
    }

    /// Registers a `Soa<T>` binding from a [`SoaColumnLayout`], binding `soa` and every column in
    /// `layout` to a single shared [`SymLen`].
    pub fn register_soa_layout(&mut self, soa: PatId, layout: &SoaColumnLayout<'_, '_>) -> Result<SymLen, CheckError> using alloc: Alloc<'_> {
        let slots = layout.columns().len().checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
        self.containers.try_reserve(slots).map_err(table_alloc)?;
        let sym = self.fresh_sym_len()?;
        self.bind_container_sym(ContainerRef::Local(soa), sym)?;
        for col in layout.columns() {
            self.bind_container_sym(ContainerRef::SoaField { soa, field: Name::of(col.name) }, sym)?;
        }
        Ok(sym)
    }

    /// Registers a `Soa<T>` binding backed by a comptime-reflected [`SoaLayoutPlan`], binding
    /// `soa` and every named field in `field_names` (matching `plan.places()`) to one shared
    /// [`SymLen`].
    pub fn register_soa_plan<A: Allocator>(
        &mut self,
        soa: PatId,
        plan: &SoaLayoutPlan<A>,
        field_names: &[Name],
    ) -> Result<SymLen, CheckError> using alloc: Alloc<'_> {
        let count = plan.field_count().min(field_names.len());
        self.register_soa(soa, field_names.get(..count).ok_or(CheckError::Limit(Limit::Table))?)
    }

    /// Binds a local slice variable derived from `source` (`let col_a = soa.col_a()`) to the exact
    /// same symbolic length as `source`.
    pub fn bind_column_slice(&mut self, slice_local: PatId, source: ContainerRef) -> Result<Option<SymLen>, CheckError> using alloc: Alloc<'_> {
        let Some(sym) = self.len_of(source) else { return Ok(None) };
        self.bind_container_sym(ContainerRef::Local(slice_local), sym)?;
        Ok(Some(sym))
    }

    /// Records a checked length equality between two tracked containers (`assert_eq!(a.len(), b.len())`).
    pub fn equate_lengths(&mut self, a: ContainerRef, b: ContainerRef) -> Option<SymLen> {
        let la = self.len_of(a)?;
        let lb = self.len_of(b)?;
        Some(self.equate_sym_lens(la, lb))
    }

    /// Returns the canonical [`SymLen`] of `container`, or `None` if untracked.
    pub fn len_of(&self, container: ContainerRef) -> Option<SymLen> {
        let raw = self.containers.iter().find(|(c, _)| *c == container).map(|(_, s)| *s)?;
        self.parents.get(Cast::<u32, usize>::widen(raw.0))?;
        Some(self.canonical_len(raw))
    }

    /// Returns `true` iff `a` and `b` are both tracked and proven to have equal length.
    pub fn same_length(&self, a: ContainerRef, b: ContainerRef) -> bool {
        match (self.len_of(a), self.len_of(b)) {
            (Some(la), Some(lb)) => la == lb,
            (None, _) | (Some(_), None) => false,
        }
    }

    /// Invalidates stale length proofs after a length-changing mutation (e.g. `push`, `pop`,
    /// `truncate`, `clear`, `retain`).
    ///
    /// Assigns a fresh [`SymLen`] to `container`; if `container` is `ContainerRef::Local(soa)`,
    /// every registered `SoaField { soa, .. }` is also rebound to that same fresh [`SymLen`] so
    /// sibling columns remain mutually equal while pre-mutation indices are rejected.
    pub fn invalidate_container(&mut self, container: ContainerRef) -> Result<SymLen, CheckError> using alloc: Alloc<'_> {
        let fresh = self.register_container(container)?;
        if let ContainerRef::Local(soa) = container {
            for (c, sym) in self.containers.iter_mut() {
                if matches!(*c, ContainerRef::SoaField { soa: s, .. } if s == soa) {
                    *sym = fresh;
                }
            }
        }
        Ok(fresh)
    }

    /// Opens a lexical refinement scope (e.g. entering an `if` branch or `for` loop body).
    #[inline]
    pub fn push_scope(&self) -> ScopeMark {
        ScopeMark(self.narrowings.len())
    }

    /// Closes a lexical refinement scope, discarding branch-local narrowings added since `mark`
    /// while preserving mutation invalidations (`binding == None`) for any local that was
    /// narrowed before `mark`.
    ///
    /// A reassignment inside a branch (`if b { i = v.len(); }`) persists after the branch exits,
    /// so truncating its invalidation entry would resurrect a stale outer bounds proof.
    pub fn pop_scope(&mut self, mark: ScopeMark) {
        let base = mark.0.min(self.narrowings.len());
        let mut write = base;
        for read in base..self.narrowings.len() {
            let Some(&entry) = self.narrowings.get(read) else {
                self.narrowings.clear();
                return;
            };
            if entry.binding.is_none() {
                let outer_has_binding = self.narrowings.iter().take(base)
                    .rev()
                    .find(|e| e.local == entry.local)
                    .is_some_and(|e| e.binding.is_some());
                let already_invalidated = self.narrowings.iter().take(write).skip(base)
                    .any(|e| e.local == entry.local);
                if outer_has_binding && !already_invalidated {
                    let Some(slot) = self.narrowings.get_mut(write) else {
                        self.narrowings.clear();
                        return;
                    };
                    *slot = entry;
                    write += 1;
                }
            }
        }
        self.narrowings.truncate(write);
    }

    /// Narrows `idx_local` inside `if idx_local < container.len()` into `LenRefinedIdx(base, len)`.
    ///
    /// Requires an unsigned integer `base` (`u8..u128`, `usize`), since `i < len` alone does not
    /// prove `0 <= i` for signed integers (use [`Self::narrow_range_from_zero`] for
    /// `for i in 0..container.len()` or `if 0 <= i && i < container.len()`).
    pub fn narrow_lt_len(
        &mut self,
        idx_local: PatId,
        base: IdxIntTy,
        container: ContainerRef,
    ) -> Result<LenRefinedIdx, BoundsCheckRejected> using alloc: Alloc<'_> {
        if base.is_signed() {
            return Err(BoundsCheckRejected::SignedIndexNotProvenNonNegative {
                index_local: idx_local,
                base,
            });
        }
        let Some(len) = self.len_of(container) else {
            return Err(BoundsCheckRejected::UnknownContainer { target: container });
        };
        self.record_guard(idx_local, base, len, RefinementOrigin::UnsignedLtLenGuard)
            .map_err(|cause| BoundsCheckRejected::Allocation(cause.into()))
    }

    /// Narrows `idx_local` inside `for i in 0..container.len()` (or `if 0 <= i && i < container.len()`)
    /// into `LenRefinedIdx(base, len)` for either signed or unsigned integer types.
    pub fn narrow_range_from_zero(
        &mut self,
        idx_local: PatId,
        base: IdxIntTy,
        container: ContainerRef,
    ) -> Result<LenRefinedIdx, BoundsCheckRejected> using alloc: Alloc<'_> {
        let Some(len) = self.len_of(container) else {
            return Err(BoundsCheckRejected::UnknownContainer { target: container });
        };
        self.record_guard(idx_local, base, len, RefinementOrigin::RangeFromZero)
            .map_err(|cause| BoundsCheckRejected::Allocation(cause.into()))
    }

    fn record_guard(
        &mut self, local: PatId, base: IdxIntTy, len: SymLen, origin: RefinementOrigin,
    ) -> Result<LenRefinedIdx, blaze_own::AllocFailure> using alloc: Alloc<'_> {
        let refined = LenRefinedIdx::new(base, len);
        self.narrowings.try_push(NarrowEntry { local, binding: Some((refined, origin)) }).map_err(|r| r.why)?;
        Ok(refined)
    }

    /// Binds a local already typed as a [`LenRefinedIdx`] (e.g. a function parameter
    /// `idx: u32 is 0..soa.len` or a `BrandedIdx<'id>`).
    pub fn bind_refined_idx(&mut self, idx_local: PatId, refined: LenRefinedIdx) -> Result<(), CheckError> using alloc: Alloc<'_> {
        let canonical = LenRefinedIdx::new(refined.base, self.canonical_len(refined.bound));
        self.narrowings.try_push(NarrowEntry {
            local: idx_local,
            binding: Some((canonical, RefinementOrigin::ExplicitAnnotation)),
        }).map_err(|r| table_alloc(r.why))
    }

    /// Enters a closure-free `for idx_local in col_root.indices()` loop scope, binding
    /// `idx_local: Idx<col_root>` directly in scope without any rank-2 closure.
    pub fn enter_for_indices(
        &mut self,
        idx_local: PatId,
        base: IdxIntTy,
        col_root: PatId,
    ) -> Result<ForIndicesBinding, BoundsCheckRejected> using alloc: Alloc<'_> {
        let container = ContainerRef::Local(col_root);
        let Some(len_sym) = self.len_of(container) else {
            return Err(BoundsCheckRejected::UnknownContainer { target: container });
        };
        let scope = self.push_scope();
        let idx = PathDepIdx::new(col_root.0, len_sym);
        let refined = idx.to_len_refined(base);
        self.narrowings.try_push(NarrowEntry {
            local: idx_local,
            binding: Some((refined, RefinementOrigin::ForIndices)),
        }).map_err(|r| BoundsCheckRejected::Allocation(r.why.into()))?;
        Ok(ForIndicesBinding { idx_local, idx, base, scope })
    }

    /// Exits a closure-free `for i in col.indices()` loop scope, invalidating the loop variable's
    /// path-dependent index binding.
    #[inline]
    pub fn exit_for_indices(&mut self, binding: ForIndicesBinding) {
        self.pop_scope(binding.scope);
    }

    /// Binds a local typed as a path-dependent [`PathDepIdx`] (`i: Idx<nodes>`) directly in scope
    /// (for example a function parameter taking `i: Idx<nodes>` without a rank-2 closure).
    pub fn bind_path_dep_idx(&mut self, idx_local: PatId, base: IdxIntTy, idx: PathDepIdx) -> Result<(), CheckError> using alloc: Alloc<'_> {
        let canonical_len = self.canonical_len(idx.len_sym);
        let refined = LenRefinedIdx::new(base, canonical_len);
        self.narrowings.try_push(NarrowEntry {
            local: idx_local,
            binding: Some((refined, RefinementOrigin::ForIndices)),
        }).map_err(|r| table_alloc(r.why))
    }

    /// Invalidates `idx_local`'s refinement within the current scope (e.g. after `idx = ...`).
    pub fn invalidate_idx(&mut self, idx_local: PatId) -> Result<(), CheckError> using alloc: Alloc<'_> {
        self.narrowings.try_push(NarrowEntry { local: idx_local, binding: None }).map_err(|r| table_alloc(r.why))
    }

    /// Looks up the active [`LenRefinedIdx`] and origin for `idx_local` in the current scope.
    pub fn lookup_idx(&self, idx_local: PatId) -> Option<(LenRefinedIdx, RefinementOrigin)> {
        for entry in self.narrowings.iter().rev() {
            if entry.local == idx_local {
                return entry.binding.map(|(r, origin)| {
                    (LenRefinedIdx::new(r.base, self.canonical_len(r.bound)), origin)
                });
            }
        }
        None
    }

    /// Monotonically refines the statically known inclusive minimum length of `container`'s
    /// canonical [`SymLen`] class (e.g. after proving `v.len() >= k`).
    pub fn set_min_len(&mut self, container: ContainerRef, min_len: u128) -> Option<SymLen> {
        let sym = self.len_of(container)?;
        let idx = Cast::<u32, usize>::widen(sym.0);
        if let Some(slot) = self.min_lens.get_mut(idx) {
            if min_len > *slot {
                *slot = min_len;
            }
        }
        Some(sym)
    }

    /// Records a statically known exact length for `container`'s canonical [`SymLen`] class
    /// (e.g. fixed-length array `[T; N]`), also raising `known_min_len` monotonically.
    pub fn set_exact_len(&mut self, container: ContainerRef, exact_len: u128) -> Option<SymLen> {
        let sym = self.len_of(container)?;
        let idx = Cast::<u32, usize>::widen(sym.0);
        if let Some(slot) = self.exact_lens.get_mut(idx) {
            *slot = Some(exact_len);
        }
        if let Some(slot) = self.min_lens.get_mut(idx) {
            if exact_len > *slot {
                *slot = exact_len;
            }
        }
        Some(sym)
    }

    /// Returns the statically known inclusive minimum length of `container` (`0` when unknown).
    pub fn min_len_of(&self, container: ContainerRef) -> u128 {
        self.len_of(container)
            .and_then(|sym| self.min_lens.get(Cast::<u32, usize>::widen(sym.0)).copied())
            .unwrap_or(0)
    }

    /// Returns the statically known exact length of `container`, if any.
    pub fn exact_len_of(&self, container: ContainerRef) -> Option<u128> {
        self.len_of(container)
            .and_then(|sym| self.exact_lens.get(Cast::<u32, usize>::widen(sym.0)).copied().flatten())
    }

    /// All [`BoundsCheckElided`] proof witnesses emitted so far for LIR lowering.
    #[inline]
    pub fn witnesses(&self) -> &[BoundsCheckElided] {
        &self.witnesses
    }

    /// All Flux [`AssumeBoundsHint`] payloads consumed from discharged [`IndexBoundProof`]s.
    #[inline]
    pub fn assume_hints(&self) -> &[(ExprId, AssumeBoundsHint)] {
        &self.assume_hints
    }

    /// Appends a verified [`BoundsCheckElided`] witness for LIR consumption.
    #[inline]
    pub fn record_witness(&mut self, witness: BoundsCheckElided) -> Result<(), BoundsCheckRejected> using alloc: Alloc<'_> {
        self.witnesses.try_push(witness).map_err(|r| BoundsCheckRejected::Allocation(r.why.into()))
    }

    /// Consumes a verified Flux [`IndexBoundProof`] via [`IndexBoundProof::assume_bounds_hint`],
    /// recording both its [`AssumeBoundsHint`] payload and a [`BoundsCheckElided`] witness so
    /// `Checked::bounds_elided` lowers `expr` to `Op::Assume` and no proof is discarded unread.
    pub fn record_index_proof(
        &mut self,
        expr: ExprId,
        index_local: PatId,
        target: ContainerRef,
        proof: &IndexBoundProof,
        origin: RefinementOrigin,
    ) -> Result<BoundsCheckElided, blaze_own::AllocFailure> using alloc: Alloc<'_> {
        let hint = proof.assume_bounds_hint();
        let base = IdxIntTy::from_ty(hint.index_ty).unwrap_or(IdxIntTy::USIZE);
        let proven_len = self.canonical_len(hint.sym_len);
        let refined_idx = LenRefinedIdx::new(base, proven_len);
        let witness = BoundsCheckElided {
            expr,
            index_local,
            target,
            proven_len,
            refined_idx,
            origin,
        };
        // Commit both facts together. Neither vector grows once both reserves succeed.
        self.assume_hints.try_reserve(1)?;
        self.witnesses.try_reserve(1)?;
        self.assume_hints.try_push((expr, hint)).map_err(|r| r.why)?;
        self.witnesses.try_push(witness).map_err(|r| r.why)?;
        Ok(witness)
    }
}

/// Pure read-only verification that `target[index_local]` is statically in bounds under `env`.
fn verify_soa_column_index(
    env: &SoaLenEnv,
    expr: ExprId,
    target: ContainerRef,
    index_local: PatId,
) -> Result<BoundsCheckElided, BoundsCheckRejected> {
    let Some(target_len) = env.len_of(target) else {
        return Err(BoundsCheckRejected::UnknownContainer { target });
    };
    let Some((refined_idx, origin)) = env.lookup_idx(index_local) else {
        return Err(BoundsCheckRejected::UnguardedIndex {
            index_local,
            target,
            target_len,
        });
    };
    if !proves_in_bounds(&refined_idx, target_len) {
        return Err(BoundsCheckRejected::LengthMismatch {
            index_local,
            index_len: refined_idx.bound,
            target,
            target_len,
        });
    }
    Ok(BoundsCheckElided {
        expr,
        index_local,
        target,
        proven_len: target_len,
        refined_idx,
        origin,
    })
}

/// Checks whether indexing `target[index_local]` at `expr` is statically proven in bounds under
/// `env`, emitting a [`BoundsCheckElided`] witness for LIR on success.
///
/// Propagates `Soa<T>` shared-length equalities (`col_a.len == col_b.len == soa.len`) and
/// verifies the final bound proof through [`blaze_ty::pat_ty::proves_in_bounds`].
pub fn check_soa_column_index(
    env: &mut SoaLenEnv,
    expr: ExprId,
    target: ContainerRef,
    index_local: PatId,
) -> Result<BoundsCheckElided, BoundsCheckRejected> using alloc: Alloc<'_> {
    let witness = verify_soa_column_index(env, expr, target, index_local)?;
    env.record_witness(witness)?;
    Ok(witness)
}

/// Bounds rejection or inability to record an otherwise valid proof.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum IndexProofError {
    Bounds(IndexBoundError),
    Allocation(blaze_own::AllocFailure),
}

blaze_own::enum_from!(IndexProofError {
    Bounds(IndexBoundError),
    Allocation(blaze_own::AllocFailure),
});

/// Discharges an indexing expression against a Flux POPL '25 [`TraitIndexRefinement`] contract
/// (`Slice`, fixed `Array`, `Vec`, or `Soa`) from either a [`LenRefinedIdx`] or an [`IntPatTy`],
/// consuming [`IndexBoundProof::assume_bounds_hint`] and recording the resulting
/// [`BoundsCheckElided`] witness into `env`.
pub fn check_trait_index_bounds(
    env: &mut SoaLenEnv,
    expr: ExprId,
    target: ContainerRef,
    index_local: PatId,
    contract: &TraitIndexRefinement,
    idx: IndexRefinementArg<'_, '_>,
) -> Result<BoundsCheckElided, IndexProofError> using alloc: Alloc<'_> {
    let proof = contract.discharge(idx)?;
    Ok(env.record_index_proof(expr, index_local, target, &proof, RefinementOrigin::TraitAssocRefinement)?)
}

/// Discharges a `Soa<C>` column indexing expression (`soa.col[idx]`) through
/// [`TraitIndexRefinement::discharge_soa_column`] / [`TraitIndexRefinement::discharge_soa_column_int_pat`],
/// consuming [`IndexBoundProof::assume_bounds_hint`] and recording the resulting
/// [`BoundsCheckElided`] witness into `env`.
pub fn check_soa_column_trait_bounds(
    env: &mut SoaLenEnv,
    expr: ExprId,
    soa: PatId,
    field: Name,
    index_local: PatId,
    contract: &TraitIndexRefinement,
    layout: &SoaColumnLayout<'_, '_>,
    column_name: &str,
    idx: IndexRefinementArg<'_, '_>,
) -> Result<BoundsCheckElided, IndexProofError> using alloc: Alloc<'_> {
    let proof = match idx {
        IndexRefinementArg::LenRefined(ref refined) => {
            contract.discharge_soa_column(layout, column_name, refined)?
        }
        IndexRefinementArg::IntPat(int_pat) => {
            contract.discharge_soa_column_int_pat(layout, column_name, int_pat)?
        }
    };
    Ok(env.record_index_proof(
        expr,
        index_local,
        ContainerRef::SoaField { soa, field },
        &proof,
        RefinementOrigin::TraitAssocRefinement,
    )?)
}

/// One column access `soa.<field>[index_local]` participating in a simultaneous split-column borrow.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SoaColumnAccess {
    pub expr: ExprId,
    pub field_id: u16,
    pub field_name: Name,
    pub index_local: PatId,
    pub is_mut: bool,
}

/// Proof token emitted by [`SoaSplitBorrowCheck`] for LIR lowering (`Op::Assume`), certifying that
/// both `nodes.col_a[i]` and `&mut nodes.col_b[i]` are:
///
/// 1. Statically in bounds (`0 <= i < nodes.len`) with zero runtime bounds checks, AND
/// 2. Physically disjoint in [`SoaLayoutPlan`] (safe for simultaneous borrowing without aliasing
///    either a direct column or a shared bit-packed `bool` word column).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct InBoundsProof {
    pub col_a: BoundsCheckElided,
    pub col_b: BoundsCheckElided,
    pub field_a: u16,
    pub field_b: u16,
    pub mut_a: bool,
    pub mut_b: bool,
}

/// Reason a simultaneous split-column `Soa<T>` borrow failed bounds or physical-disjointness verification.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SoaSplitBorrowError {
    Allocation(crate::AllocationCause),
    /// Bounds check could not be elided for one of the column accesses.
    Bounds(BoundsCheckRejected),
    /// Referenced `field_id` does not exist in the [`SoaLayoutPlan`].
    UnknownField { field_id: u16 },
    /// Both simultaneous accesses target the same field with at least one mutable borrow.
    SameFieldConflict { field_id: u16 },
    /// Two distinct `bool` fields share the same bit-packed `word_col`, conflicting on mutable access.
    SharedBitPackWordConflict { field_a: u16, field_b: u16, word_col: u16 },
}

impl fmt::Display for SoaSplitBorrowError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Allocation(cause) => write!(f, "recording split borrow witnesses failed: {cause}"),
            Self::Bounds(err) => write!(f, "Soa<T> split-column bounds check failed: {err}"),
            Self::UnknownField { field_id } => {
                write!(f, "Soa<T> field #{field_id} is not present in SoaLayoutPlan")
            }
            Self::SameFieldConflict { field_id } => {
                write!(f, "simultaneous conflicting borrow of Soa<T> field #{field_id}")
            }
            Self::SharedBitPackWordConflict { field_a, field_b, word_col } => write!(
                f,
                "cannot mutably borrow bit-packed bool fields #{field_a} and #{field_b} simultaneously: both share word_col #{word_col}"
            ),
        }
    }
}

impl core::error::Error for SoaSplitBorrowError {}

/// Verifier proving simultaneous `Soa<T>` column accesses (`nodes.col_a[i]` and `&mut nodes.col_b[i]`)
/// are BOTH bounds-check-free ([`InBoundsProof`] -> lowered to `Op::Assume`) AND physically
/// disjoint in [`SoaLayoutPlan`].
pub struct SoaSplitBorrowCheck;

impl SoaSplitBorrowCheck {
    fn verify_pair_disjoint<A: Allocator>(
        plan: &SoaLayoutPlan<A>,
        a: SoaColumnAccess,
        b: SoaColumnAccess,
    ) -> Result<(), SoaSplitBorrowError> {
        let Some(place_a) = plan.place_of(a.field_id) else {
            return Err(SoaSplitBorrowError::UnknownField { field_id: a.field_id });
        };
        let Some(place_b) = plan.place_of(b.field_id) else {
            return Err(SoaSplitBorrowError::UnknownField { field_id: b.field_id });
        };
        if plan.can_borrow_simultaneously(a.field_id, a.is_mut, b.field_id, b.is_mut) {
            return Ok(());
        }
        if a.field_id == b.field_id {
            return Err(SoaSplitBorrowError::SameFieldConflict { field_id: a.field_id });
        }
        if let (SoaColStorage::BitPacked(sa), SoaColStorage::BitPacked(sb)) =
            (place_a.storage, place_b.storage) {
            if sa.word_col == sb.word_col {
                return Err(SoaSplitBorrowError::SharedBitPackWordConflict {
                    field_a: a.field_id,
                    field_b: b.field_id,
                    word_col: sa.word_col,
                });
            }
        }
        Err(SoaSplitBorrowError::SameFieldConflict { field_id: a.field_id })
    }

    /// Proves that simultaneous accesses `a` and `b` on `soa` are both statically in bounds
    /// (recording their LIR `Op::Assume` witnesses atomically) AND physically disjoint in `plan`.
    pub fn check_pair<A: Allocator>(
        env: &mut SoaLenEnv,
        plan: &SoaLayoutPlan<A>,
        soa: PatId,
        a: SoaColumnAccess,
        b: SoaColumnAccess,
    ) -> Result<InBoundsProof, SoaSplitBorrowError> using alloc: Alloc<'_> {
        Self::verify_pair_disjoint(plan, a, b)?;
        let col_a = verify_soa_column_index(
            env,
            a.expr,
            ContainerRef::SoaField { soa, field: a.field_name },
            a.index_local,
        )
        .map_err(SoaSplitBorrowError::Bounds)?;
        let col_b = verify_soa_column_index(
            env,
            b.expr,
            ContainerRef::SoaField { soa, field: b.field_name },
            b.index_local,
        )
        .map_err(SoaSplitBorrowError::Bounds)?;

        env.witnesses.try_extend_from_slice(&[col_a, col_b])
            .map_err(|cause| SoaSplitBorrowError::Allocation(cause.into()))?;
        Ok(InBoundsProof {
            col_a,
            col_b,
            field_a: a.field_id,
            field_b: b.field_id,
            mut_a: a.is_mut,
            mut_b: b.is_mut,
        })
    }

    /// Verifies an arbitrary set of simultaneous column accesses on `soa` are pairwise disjoint
    /// in `plan` and all statically in bounds, emitting all LIR witnesses atomically.
    pub fn check_many<A: Allocator>(
        env: &mut SoaLenEnv,
        plan: &SoaLayoutPlan<A>,
        soa: PatId,
        accesses: &[SoaColumnAccess],
    ) -> Result<blaze_own::cap::Vec<BoundsCheckElided>, SoaSplitBorrowError> using alloc: Alloc<'_> {
        for (i, &acc_a) in accesses.iter().enumerate() {
            if plan.place_of(acc_a.field_id).is_none() {
                return Err(SoaSplitBorrowError::UnknownField { field_id: acc_a.field_id });
            }
            for &acc_b in accesses.get(i + 1..).unwrap_or(&[]) {
                Self::verify_pair_disjoint(plan, acc_a, acc_b)?;
            }
        }
        let mut staged = crate::scratch_vec::<BoundsCheckElided>(alloc);
        for &acc in accesses {
            let w = verify_soa_column_index(
                env,
                acc.expr,
                ContainerRef::SoaField { soa, field: acc.field_name },
                acc.index_local,
            )
            .map_err(SoaSplitBorrowError::Bounds)?;
            staged.try_push(w).map_err(|r| SoaSplitBorrowError::Allocation(r.why.into()))?;
        }
        env.witnesses.try_extend_from_slice(&staged)
            .map_err(|cause| SoaSplitBorrowError::Allocation(cause.into()))?;
        Ok(blaze_own::LinearGuard::dismiss(staged))
    }
}

/// Converts a `blaze_typeck` integer type into `blaze_ty::pat_ty::IdxIntTy`.
fn idx_int_from_uint(u: UintTy) -> IdxIntTy {
    match u {
        UintTy::Usize => IdxIntTy::USIZE,
        UintTy::U8 => IdxIntTy::U8,
        UintTy::U16 => IdxIntTy::U16,
        UintTy::U32 => IdxIntTy::U32,
        UintTy::U64 => IdxIntTy::U64,
        UintTy::U128 => IdxIntTy::U128,
        UintTy::Bits(w) => match UintTy::Bits(w).storage_bits(64) {
            8 => IdxIntTy::U8,
            16 => IdxIntTy::U16,
            32 => IdxIntTy::U32,
            64 => IdxIntTy::U64,
            _ => IdxIntTy::U128,
        },
    }
}

fn idx_int_from_int(i: IntTy) -> IdxIntTy {
    match i {
        IntTy::Isize => IdxIntTy::ISIZE,
        IntTy::I8 => IdxIntTy::I8,
        IntTy::I16 => IdxIntTy::I16,
        IntTy::I32 => IdxIntTy::I32,
        IntTy::I64 => IdxIntTy::I64,
        IntTy::I128 => IdxIntTy::I128,
        IntTy::Bits(w) => match IntTy::Bits(w).storage_bits(64) {
            8 => IdxIntTy::I8,
            16 => IdxIntTy::I16,
            32 => IdxIntTy::I32,
            64 => IdxIntTy::I64,
            _ => IdxIntTy::I128,
        },
    }
}

fn idx_int_to_ty_view(idx: IdxIntTy) -> TyView {
    match idx {
        IdxIntTy::Uint(u) => TyView::Uint(match u {
            blaze_ty::UintTy::Usize => UintTy::Usize,
            blaze_ty::UintTy::U8 => UintTy::U8,
            blaze_ty::UintTy::U16 => UintTy::U16,
            blaze_ty::UintTy::U32 => UintTy::U32,
            blaze_ty::UintTy::U64 => UintTy::U64,
            blaze_ty::UintTy::U128 => UintTy::U128,
        }),
        IdxIntTy::Int(i) => TyView::Int(match i {
            blaze_ty::IntTy::Isize => IntTy::Isize,
            blaze_ty::IntTy::I8 => IntTy::I8,
            blaze_ty::IntTy::I16 => IntTy::I16,
            blaze_ty::IntTy::I32 => IntTy::I32,
            blaze_ty::IntTy::I64 => IntTy::I64,
            blaze_ty::IntTy::I128 => IntTy::I128,
        }),
    }
}

/// Returns `true` if `name` is a length-mutating container method whose invocation invalidates
/// previously established symbolic length proofs for its receiver.
fn is_length_mutating_method(name: Name) -> bool {
    name == Name::of("push")
        || name == Name::of("try_push")
        || name == Name::of("pop")
        || name == Name::of("clear")
        || name == Name::of("clear_with")
        || name == Name::of("clear_and_free")
        || name == Name::of("set_len")
        || name == Name::of("split_off")
        || name == Name::of("truncate")
        || name == Name::of("retain")
        || name == Name::of("retain_mut")
        || name == Name::of("insert")
        || name == Name::of("insert_shift")
        || name == Name::of("try_insert_shift")
        || name == Name::of("insert_slice_shift")
        || name == Name::of("try_insert_slice_shift")
        || name == Name::of("remove")
        || name == Name::of("remove_swap")
        || name == Name::of("remove_shift")
        || name == Name::of("swap_remove")
        || name == Name::of("resize")
        || name == Name::of("resize_with")
        || name == Name::of("try_resize")
        || name == Name::of("append")
        || name == Name::of("extend")
        || name == Name::of("extend_from_iter")
        || name == Name::of("try_extend_from_iter")
        || name == Name::of("extend_from_slice")
        || name == Name::of("try_extend_from_slice")
        || name == Name::of("drain")
        || name == Name::of("dedup")
        || name == Name::of("dedup_with")
        || name == Name::of("dedup_by")
        || name == Name::of("dedup_by_key")
        || name == Name::of("dedup_range")
        || name == Name::of("dedup_range_by")
}

// A refused allocation must stop checking. Treating it as an unsupported layout
// would let a split borrow bypass the physical column overlap check.
fn soa_plan<'a>(
    fields: &[SoaFieldDesc],
    alloc: Alloc<'a>,
) -> Result<Option<SoaLayoutPlan<Alloc<'a>>>, CheckError> {
    match SoaLayoutPlan::compute_in(fields, alloc) {
        Ok(plan) => Ok(Some(plan)),
        Err(SoaLayoutError::AllocFailed) => Err(CheckError::Limit(Limit::SoaLayoutAllocation)),
        Err(SoaLayoutError::DuplicateFieldId { .. }
            | SoaLayoutError::InvalidAlign { .. }
            | SoaLayoutError::SizeNotMultipleOfAlign { .. }
            | SoaLayoutError::InvalidSubByteBits { .. }
            | SoaLayoutError::TooManyColumns { .. }
            | SoaLayoutError::LayoutOverflow) => Ok(None),
    }
}

/// Maximum number of compiler-planned `Soa<T>` fields materialized with static labels.
const MAX_SOA_COL_LABELS: usize = 32;

/// Static column label (`f0`..`f31`) used when materializing a [`SoaColumnLayout`] from
/// compiler-planned `Soa<T>` field ordinals (`Name` is a 64-bit hash inside `blaze-typeck`).
const fn soa_col_label(idx: usize) -> Option<&'static str> {
    match idx {
        0 => Some("f0"),
        1 => Some("f1"),
        2 => Some("f2"),
        3 => Some("f3"),
        4 => Some("f4"),
        5 => Some("f5"),
        6 => Some("f6"),
        7 => Some("f7"),
        8 => Some("f8"),
        9 => Some("f9"),
        10 => Some("f10"),
        11 => Some("f11"),
        12 => Some("f12"),
        13 => Some("f13"),
        14 => Some("f14"),
        15 => Some("f15"),
        16 => Some("f16"),
        17 => Some("f17"),
        18 => Some("f18"),
        19 => Some("f19"),
        20 => Some("f20"),
        21 => Some("f21"),
        22 => Some("f22"),
        23 => Some("f23"),
        24 => Some("f24"),
        25 => Some("f25"),
        26 => Some("f26"),
        27 => Some("f27"),
        28 => Some("f28"),
        29 => Some("f29"),
        30 => Some("f30"),
        31 => Some("f31"),
        _ => None,
    }
}

/// Decodes a `TyView::ConstValue` bit pattern into a validated `i128` endpoint within the base
/// integer domain of `(bit_width, signed)`.
fn decode_pat_bound(bits: u128, bit_width: u8, signed: bool) -> Option<i128> {
    let domain = domain_bounds(bit_width, signed).ok()?;
    if signed {
        let raw = i128::from_ne_bytes(bits.to_ne_bytes());
        if domain.contains(raw) {
            return Some(raw);
        }
        if bit_width > 0 && bit_width < 128 && bits < (1u128 << bit_width) {
            let shift = 128u32.saturating_sub(u32::from(bit_width));
            let extended = (raw << shift) >> shift;
            if domain.contains(extended) {
                return Some(extended);
            }
        }
        None
    } else {
        let val = i128::try_from(bits).ok()?;
        domain.contains(val).then_some(val)
    }
}

/// Row shape backing a compiler-planned SoA container: either a named struct (`#[blaze::soa]`
/// struct or `Soa<Struct>`) or a structural record (`Soa<{ x: f32, y: f32, active: bool }>`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SoaRowKind {
    Adt(ItemKey, TyList),
    Record(RecordSchema, TyList),
}

/// Returns `true` iff casting any non-negative integer value (`>= 0`) of type `src` to `dst`
/// is strictly value-preserving across both 32-bit and 64-bit targets (never truncates and never
/// wraps a non-negative value negative).
pub(crate) fn is_lossless_index_cast(src: IdxIntTy, dst: IdxIntTy) -> bool {
    const fn max_nonneg_src_bits(t: IdxIntTy) -> u8 {
        match t {
            IdxIntTy::Uint(blaze_ty::UintTy::U8) => 8,
            IdxIntTy::Uint(blaze_ty::UintTy::U16) => 16,
            IdxIntTy::Uint(blaze_ty::UintTy::U32) => 32,
            IdxIntTy::Uint(blaze_ty::UintTy::Usize) => 64,
            IdxIntTy::Uint(blaze_ty::UintTy::U64) => 64,
            IdxIntTy::Uint(blaze_ty::UintTy::U128) => 128,
            IdxIntTy::Int(blaze_ty::IntTy::I8) => 7,
            IdxIntTy::Int(blaze_ty::IntTy::I16) => 15,
            IdxIntTy::Int(blaze_ty::IntTy::I32) => 31,
            IdxIntTy::Int(blaze_ty::IntTy::Isize) => 63,
            IdxIntTy::Int(blaze_ty::IntTy::I64) => 63,
            IdxIntTy::Int(blaze_ty::IntTy::I128) => 127,
        }
    }
    const fn min_nonneg_dst_bits(t: IdxIntTy) -> u8 {
        match t {
            IdxIntTy::Uint(blaze_ty::UintTy::U8) => 8,
            IdxIntTy::Uint(blaze_ty::UintTy::U16) => 16,
            IdxIntTy::Uint(blaze_ty::UintTy::U32) => 32,
            IdxIntTy::Uint(blaze_ty::UintTy::Usize) => 32,
            IdxIntTy::Uint(blaze_ty::UintTy::U64) => 64,
            IdxIntTy::Uint(blaze_ty::UintTy::U128) => 128,
            IdxIntTy::Int(blaze_ty::IntTy::I8) => 7,
            IdxIntTy::Int(blaze_ty::IntTy::I16) => 15,
            IdxIntTy::Int(blaze_ty::IntTy::I32) => 31,
            IdxIntTy::Int(blaze_ty::IntTy::Isize) => 31,
            IdxIntTy::Int(blaze_ty::IntTy::I64) => 63,
            IdxIntTy::Int(blaze_ty::IntTy::I128) => 127,
        }
    }
    if src == dst {
        return true;
    }
    // `isize` has `W_ptr - 1` non-negative value bits and `usize` has `W_ptr` on every target.
    if src == IdxIntTy::ISIZE && dst == IdxIntTy::USIZE {
        return true;
    }
    max_nonneg_src_bits(src) <= min_nonneg_dst_bits(dst)
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Interns a [`LenRefinedIdx`] (`base is 0..bound`) into this type context as
    /// `TyView::Pat(base, [ConstValue { ty: u32, bits: bound }])`, matching
    /// [`LenRefinedIdx::intern_into`].
    pub(crate) fn intern_len_refined_idx(&mut self, idx: LenRefinedIdx) -> Result<Ty, Stop> {
        let base = self.mk(idx_int_to_ty_view(idx.base))?;
        let u32_ty = self.mk(TyView::Uint(crate::ids::UintTy::U32))?;
        let sym_const = self.mk(TyView::ConstValue { ty: u32_ty, bits: u128::from(idx.bound.0) })?;
        let list = self.mk_list(&[sym_const])?;
        Ok(self.mk(TyView::Pat(base, list))?)
    }

    /// Decodes a [`LenRefinedIdx`] interned as `TyView::Pat(base, [ConstValue { ty: u32, bits }])`.
    pub(crate) fn decode_len_refined_idx(&mut self, ty: Ty) -> Option<LenRefinedIdx> {
        let ty = self.ty.shallow_resolve(ty);
        let TyView::Pat(_, list) = self.view(ty) else {
            return None;
        };
        if self.ty.list_len(list) != 1 {
            return None;
        }
        let elem = self.ty.list_get(list, 0);
        let TyView::ConstValue { ty: ct_ty, bits } = self.view(elem) else {
            return None;
        };
        if !matches!(self.view(ct_ty), TyView::Uint(crate::ids::UintTy::U32)) {
            return None;
        }
        let base_int = self.idx_int_ty_of(ty)?;
        let sym = u32::try_from(bits).ok()?;
        Some(LenRefinedIdx::new(base_int, SymLen(sym)))
    }

    /// Decodes a canonical integer range pattern type (`IntPatTy`) interned as
    /// `TyView::Pat(base, [lo_0, hi_0, lo_1, hi_1, ...])` with even length `>= 2`.
    pub(crate) fn decode_int_pat_ty(&mut self, ty: Ty) -> Result<Option<IntPatTy<'a>>, CheckError> {
        let ty = self.ty.shallow_resolve(ty);
        let TyView::Pat(_, list) = self.view(ty) else {
            return Ok(None);
        };
        let n = self.ty.list_len(list);
        if n < 2 || n % 2 != 0 {
            return Ok(None);
        }
        let Some(base_int) = self.idx_int_ty_of(ty) else { return Ok(None) };
        let bit_width = base_int.bit_width();
        let signed = base_int.is_signed();
        let pair_count = Cast::<u32, usize>::widen(n / 2);
        let mut ranges = crate::scratch_vec::<IntInterval>(self.alloc);
        with alloc = self.alloc { ranges.try_reserve(pair_count.min(super::MAX_INITIAL_CAPACITY)) }
            .map_err(table_alloc)?;
        let mut i = 0u32;
        while i < n {
            let lo_elem = self.ty.list_get(list, i);
            let hi_elem = self.ty.list_get(list, i + 1);
            let TyView::ConstValue { bits: lo_bits, .. } = self.view(lo_elem) else {
                return Ok(None);
            };
            let TyView::ConstValue { bits: hi_bits, .. } = self.view(hi_elem) else {
                return Ok(None);
            };
            let Some(lo) = decode_pat_bound(lo_bits, bit_width, signed) else { return Ok(None) };
            let Some(hi) = decode_pat_bound(hi_bits, bit_width, signed) else { return Ok(None) };
            let Ok(interval) = IntInterval::new(lo, hi) else { return Ok(None) };
            with alloc = self.alloc { ranges.try_push(interval) }.map_err(|r| table_alloc(r.why))?;
            i += 2;
        }
        // Non-integer patterns cannot discharge this bounds check.
        let Ok(pat) = IntPatTy::from_ranges(base_int.to_ty(), bit_width, signed, ranges.as_slice(), self.alloc) else {
            return Ok(None);
        };
        Ok(Some(pat))
    }

    /// Extracts the exact compile-time length `N` if `ty` (peeling `&`/`&mut`) is `[T; N]`.
    fn array_exact_len_of_ty(&mut self, ty: Ty) -> Option<u128> {
        let mut cur = self.ty.shallow_resolve(ty);
        for _ in 0..8 {
            let TyView::Ref(_, inner) = self.view(cur) else { break };
            cur = self.ty.shallow_resolve(inner);
        }
        let TyView::Array(_, len_ty) = self.view(cur) else {
            return None;
        };
        let resolved_len = self.ty.shallow_resolve(len_ty);
        let TyView::ConstValue { bits, .. } = self.view(resolved_len) else { return None };
        Some(bits)
    }

    /// Lowers a primitive `blaze-typeck` [`Ty`] into a preset [`blaze_ty::Ty`] without arena
    /// allocation, defaulting composite types to [`blaze_ty::Ty::UNIT`].
    fn lower_prim_to_blaze_ty(&mut self, ty: Ty) -> blaze_ty::Ty {
        let ty = self.ty.shallow_resolve(ty);
        match self.view(ty) {
            TyView::Bool => blaze_ty::Ty::BOOL,
            TyView::Char => blaze_ty::Ty::CHAR,
            TyView::Str => blaze_ty::Ty::STR,
            TyView::Never => blaze_ty::Ty::NEVER,
            TyView::Int(i) => idx_int_from_int(i).to_ty(),
            TyView::Uint(u) => idx_int_from_uint(u).to_ty(),
            TyView::Float(f) => blaze_ty::Ty::float(match f {
                FloatTy::F16 => blaze_ty::FloatTy::F16,
                FloatTy::F32 => blaze_ty::FloatTy::F32,
                FloatTy::F64 => blaze_ty::FloatTy::F64,
                FloatTy::F128 => blaze_ty::FloatTy::F128,
            }),
            TyView::Tuple(..) | TyView::Record(..) | TyView::Union(..) | TyView::Ref(..) | TyView::OutRef(..)
            | TyView::Ptr(..) | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..) | TyView::Adt(..)
            | TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. }
            | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(..) | TyView::Alias { .. }
            | TyView::Opaque(..) | TyView::Infer(..) | TyView::Error | TyView::ConstValue { .. }
            | TyView::ConstParam(..) | TyView::ConstInfer(..) | TyView::Dynamic(..) | TyView::ExTrait(..)
            | TyView::ExProj { .. } | TyView::ExAuto(..) | TyView::Foreign(..) => blaze_ty::Ty::UNIT,
        }
    }

    /// Extracts the [`IdxIntTy`] of an integer or length-refined index type.
    pub(crate) fn idx_int_ty_of(&mut self, ty: Ty) -> Option<IdxIntTy> {
        let ty = self.ty.shallow_resolve(ty);
        let base = if let TyView::Pat(base, _) = self.view(ty) {
            self.ty.shallow_resolve(base)
        } else {
            ty
        };
        let view = self.view(base);
        // IdxIntTy has no arbitrary-width variant. Rounding a cast destination
        // up to its storage width would wrongly preserve bounds across truncation.
        if matches!(view, TyView::Uint(UintTy::Bits(_)) | TyView::Int(IntTy::Bits(_))) {
            return None;
        }
        if let TyView::Uint(u) = view {
            Some(idx_int_from_uint(u))
        } else if let TyView::Int(i) = view {
            Some(idx_int_from_int(i))
        } else {
            None
        }
    }

    /// If `ty` (peeling outer `&` / `&mut` references) is `Soa<Row>`,
    /// or a struct directly annotated with `#[blaze::soa]`, returns its [`SoaRowKind`] (named
    /// struct ADT or structural record).
    pub(crate) fn soa_row_kind(&mut self, ty: Ty) -> Result<Option<SoaRowKind>, Stop> {
        let mut cur = self.ty.shallow_resolve(ty);
        for _ in 0..8 {
            let TyView::Ref(_, inner) = self.view(cur) else { break };
            cur = self.ty.shallow_resolve(inner);
        }
        let TyView::Adt(k, args) = self.view(cur) else {
            return Ok(None);
        };
        if self.lang(LangItem::Soa)? == Some(k) {
            if self.ty.list_len(args) == 0 {
                return Ok(None);
            }
            let row_ty = self.ty.shallow_resolve(self.ty.list_get(args, 0));
            let row = self.view(row_ty);
            return if let TyView::Adt(row_k, row_args) = row {
                Ok(Some(SoaRowKind::Adt(row_k, row_args)))
            } else if let TyView::Record(schema, fields) = row {
                Ok(Some(SoaRowKind::Record(schema, fields)))
            } else {
                Ok(None)
            };
        }
        if self.reads.attrs(k)?.is_soa() {
            return Ok(Some(SoaRowKind::Adt(k, args)));
        }
        Ok(None)
    }

    /// Computes `(size, align, is_bool, needs_drop)` for a field type when building a
    /// [`SoaLayoutPlan`] inside `blaze-typeck` (explicit worklist stack, bounded depth, zero recursion).
    /// A missing layout disqualifies the entire row from layout-based elision.
    fn soa_field_layout(&mut self, root_ty: Ty) -> Result<Option<(u32, u32, bool, bool)>, Stop> {
        fn aligned(offset: u32, align: u32) -> Option<u32> {
            let rem = offset.checked_rem(align)?;
            offset.checked_add(if rem == 0 { 0 } else { align - rem })
        }

        enum Frame {
            Array { count: u32 },
            Agg { start: usize, end: usize, next: usize, child_depth: u32, offset: u32, max_align: u32, any_drop: bool },
        }

        let mut stack = crate::scratch_vec::<Frame>(self.alloc);
        let mut pending = crate::scratch_vec::<Ty>(self.alloc);
        // Depth alone does not bound repeated expansion of a shared aggregate.
        let mut remaining = usize::from(u16::MAX) + 1;
        let mut cur = (root_ty, 0u32);
        let mut resolved: Option<(u32, u32, bool, bool)> = None;

        loop {
            if let Some(val) = resolved.take() {
                let Some(top) = stack.last_mut() else {
                    return Ok(Some(val));
                };
                match top {
                    Frame::Array { count } => {
                        let count = *count;
                        stack.pop();
                        let (es, ea, _, ed) = val;
                        let Some(size) = es.checked_mul(count) else {
                            return Ok(None);
                        };
                        resolved = Some((size, ea, false, ed));
                    }
                    Frame::Agg { start, end, next, child_depth, offset, max_align, any_drop } => {
                        let (sz, al, _, dr) = val;
                        if al > *max_align {
                            *max_align = al;
                        }
                        if dr {
                            *any_drop = true;
                        }
                        if sz > 0 {
                            let Some(end_offset) = aligned(*offset, al).and_then(|off| off.checked_add(sz)) else {
                                return Ok(None);
                            };
                            *offset = end_offset;
                        }
                        if *next < *end {
                            let Some(&child_ty) = pending.get(*next) else {
                                return Ok(None);
                            };
                            *next += 1;
                            cur = (child_ty, *child_depth);
                        } else {
                            let ma = *max_align;
                            let Some(off) = aligned(*offset, ma) else {
                                return Ok(None);
                            };
                            let drop_flag = *any_drop;
                            let base = *start;
                            stack.pop();
                            pending.truncate(base);
                            resolved = Some((off, ma, false, drop_flag));
                        }
                    }
                }
                continue;
            }

            let (ty, depth) = cur;
            if depth >= 16 {
                return Ok(None);
            }
            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;

            let start = pending.len();
            let view = self.view(ty);
            match view {
                TyView::Pat(base, _) => cur = (base, depth + 1),
                TyView::Bool => resolved = Some((1, 1, true, false)),
                TyView::Char => resolved = Some((4, 4, false, false)),
                TyView::Int(IntTy::I8) | TyView::Uint(UintTy::U8) => resolved = Some((1, 1, false, false)),
                TyView::Int(IntTy::I16) | TyView::Uint(UintTy::U16) | TyView::Float(FloatTy::F16) => {
                    resolved = Some((2, 2, false, false));
                }
                TyView::Int(IntTy::I32) | TyView::Uint(UintTy::U32) | TyView::Float(FloatTy::F32) => {
                    resolved = Some((4, 4, false, false));
                }
                TyView::Int(IntTy::I64 | IntTy::Isize)
                | TyView::Uint(UintTy::U64 | UintTy::Usize)
                | TyView::Float(FloatTy::F64) => resolved = Some((8, 8, false, false)),
                TyView::Int(IntTy::I128) | TyView::Uint(UintTy::U128) | TyView::Float(FloatTy::F128) => {
                    resolved = Some((16, 16, false, false));
                }
                TyView::Int(IntTy::Bits(_)) | TyView::Uint(UintTy::Bits(_)) => return Ok(None),
                TyView::Never => resolved = Some((0, 1, false, false)),
                TyView::Ref(_, inner) | TyView::Ptr(_, inner) => {
                    // An unresolved tail may still require pointer metadata.
                    let tail = self.struct_tail(inner)?;
                    if self.ty.prop_state(tail, blaze_ty::Prop::IS_SIZED) == blaze_ty::PropState::True {
                        resolved = Some((8, 8, false, false));
                    } else if matches!(self.view(tail), TyView::Str | TyView::Slice(_) | TyView::Dynamic(_)) {
                        resolved = Some((16, 8, false, false));
                    } else {
                        return Ok(None);
                    }
                }
                TyView::FnPtr(..) => resolved = Some((8, 8, false, false)),
                TyView::Tuple(l) | TyView::Record(_, l) => {
                    if blaze_own::blaze_int::idx(self.ty.list_len(l)) > remaining {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    for i in 0..self.ty.list_len(l) {
                        with alloc = self.alloc { pending.try_push(self.ty.list_get(l, i)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::Array(elem, len_ty) => {
                    let resolved_len = self.ty.shallow_resolve(len_ty);
                    let TyView::ConstValue { bits, .. } = self.view(resolved_len) else {
                        return Ok(None);
                    };
                    let Ok(count) = u32::try_from(bits) else {
                        return Ok(None);
                    };
                    with alloc = self.alloc { stack.try_push(Frame::Array { count }) }.map_err(|r| table_alloc(r.why))?;
                    cur = (elem, depth + 1);
                }
                TyView::Adt(k, args) => {
                    if self.lang(LangItem::PhantomData)? == Some(k) {
                        resolved = Some((0, 1, false, false));
                        continue;
                    }
                    let Some(adt) = self.reads.adt(k)? else {
                        return Ok(None);
                    };
                    if adt.kind != AdtKind::Struct {
                        return Ok(None);
                    }
                    let Some(v) = adt.variants.first() else {
                        return Ok(None);
                    };
                    let fields = adt.checked_fields(v)?;
                    if fields.len() > remaining {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    for &field in fields {
                        with alloc = self.alloc { pending.try_push(self.lower(adt.types, field.ty, Lower::Args(args), Cause::Body)?) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::Str
                | TyView::Union(_)
                | TyView::OutRef(_)
                | TyView::Slice(_)
                | TyView::FnDef(..)
                | TyView::Closure(..)
                | TyView::ClosureOf { .. }
                | TyView::CoroutineOf { .. }
                | TyView::Future(..)
                | TyView::Param(_)
                | TyView::Alias { .. }
                | TyView::Opaque(..)
                | TyView::Infer(_)
                | TyView::Error
                | TyView::ConstValue { .. }
                | TyView::ConstParam(_)
                | TyView::ConstInfer(_)
                | TyView::Dynamic(_)
                | TyView::ExTrait(..)
                | TyView::ExProj { .. }
                | TyView::ExAuto(_)
                | TyView::Foreign(_) => return Ok(None),
            }
            if let Some(&first) = pending.get(start) {
                with alloc = self.alloc { stack.try_push(Frame::Agg {
                    start, end: pending.len(), next: start + 1, child_depth: depth + 1,
                    offset: 0, max_align: 1, any_drop: false,
                }) }.map_err(|r| table_alloc(r.why))?;
                cur = (first, depth + 1);
            } else if matches!(view, TyView::Tuple(_) | TyView::Record(..) | TyView::Adt(..)) {
                resolved = Some((0, 1, false, false));
            }
        }
    }

    /// Reads `reads.adt(k)` fields (arbitrary arity, including `> 12`) and computes a
    /// single-slab [`SoaLayoutPlan`] with automatic `bool` bit-packing, ZST elision, and
    /// descending-alignment ordering, returning the plan alongside each field's `(Name, Ty)`.
    pub(crate) fn soa_layout_for_adt(
        &mut self,
        k: ItemKey,
        args: TyList,
    ) -> Result<Option<(SoaLayoutPlan<Alloc<'a>>, crate::zir::Guarded<'a, blaze_own::cap::Vec<(Name, Ty)>>)>, Stop> {
        let Some(adt) = self.reads.adt(k)? else {
            return Ok(None);
        };
        if adt.kind != AdtKind::Struct {
            return Ok(None);
        }
        let Some(v) = adt.variants.first() else {
            return Ok(None);
        };
        let fields = adt.checked_fields(v)?;
        if fields.is_empty() || fields.len() > usize::from(u16::MAX) + 1 {
            return Ok(None);
        }
        let mut descs = crate::scratch_vec::<SoaFieldDesc>(self.alloc);
        let mut info = crate::scratch_vec::<(Name, Ty)>(self.alloc);
        for (idx, &field) in fields.iter().enumerate() {
            let Ok(field_id) = u16::try_from(idx) else {
                return Ok(None);
            };
            let fty = self.lower(adt.types, field.ty, Lower::Args(args), Cause::Body)?;
            let Some((size, align, is_bool, needs_drop)) = self.soa_field_layout(fty)? else {
                return Ok(None);
            };
            with alloc = self.alloc { descs.try_push(SoaFieldDesc::new(field_id, size, align, is_bool, needs_drop)) }.map_err(|r| table_alloc(r.why))?;
            with alloc = self.alloc { info.try_push((field.name, fty)) }.map_err(|r| table_alloc(r.why))?;
        }
        let Some(plan) = soa_plan(descs.as_slice(), self.alloc)? else {
            return Ok(None);
        };
        Ok(Some((plan, crate::zir::Guarded::new(blaze_own::LinearGuard::dismiss(info), self.alloc))))
    }

    /// Reads structural record fields `(schema, field_tys)` and computes a single-slab
    /// [`SoaLayoutPlan`] with automatic `bool` bit-packing, ZST elision, and descending-alignment
    /// ordering (reusing the single [`SoaLayoutPlan`] planner, Rule 30).
    pub(crate) fn soa_layout_for_record(
        &mut self,
        schema: RecordSchema,
        field_tys: TyList,
    ) -> Result<Option<(SoaLayoutPlan<Alloc<'a>>, crate::zir::Guarded<'a, blaze_own::cap::Vec<(Name, Ty)>>)>, Stop> {
        let n = self.ty.list_len(field_tys);
        if n == 0 || n > u32::from(u16::MAX) + 1 {
            return Ok(None);
        }
        let n_usize = blaze_own::blaze_int::idx(n);
        let mut names_copy = crate::scratch_vec::<Name>(self.alloc);
        {
            let Some(names) = self.record_names(schema) else {
                return Ok(None);
            };
            if names.len() != n_usize {
                return Ok(None);
            }
            for &nm in names {
                with alloc = self.alloc { names_copy.try_push(nm) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        let mut descs = crate::scratch_vec::<SoaFieldDesc>(self.alloc);
        let mut info = crate::scratch_vec::<(Name, Ty)>(self.alloc);
        for (idx, &name) in names_copy.as_slice().iter().enumerate() {
            let Ok(field_id) = u16::try_from(idx) else {
                return Ok(None);
            };
            let Ok(idx_u32) = u32::try_from(idx) else {
                return Ok(None);
            };
            let fty = self.ty.list_get(field_tys, idx_u32);
            let Some((size, align, is_bool, needs_drop)) = self.soa_field_layout(fty)? else {
                return Ok(None);
            };
            with alloc = self.alloc { descs.try_push(SoaFieldDesc::new(field_id, size, align, is_bool, needs_drop)) }.map_err(|r| table_alloc(r.why))?;
            with alloc = self.alloc { info.try_push((name, fty)) }.map_err(|r| table_alloc(r.why))?;
        }
        let Some(plan) = soa_plan(descs.as_slice(), self.alloc)? else {
            return Ok(None);
        };
        Ok(Some((plan, crate::zir::Guarded::new(blaze_own::LinearGuard::dismiss(info), self.alloc))))
    }

    /// Computes a [`SoaLayoutPlan`] for either a named struct (`#[blaze::soa]` or `Soa<Struct>`)
    /// or a structural record (`Soa<{ ... }>`).
    pub(crate) fn soa_layout_for_row(
        &mut self,
        row: SoaRowKind,
    ) -> Result<Option<(SoaLayoutPlan<Alloc<'a>>, crate::zir::Guarded<'a, blaze_own::cap::Vec<(Name, Ty)>>)>, Stop> {
        match row {
            SoaRowKind::Adt(k, args) => self.soa_layout_for_adt(k, args),
            SoaRowKind::Record(schema, fields) => self.soa_layout_for_record(schema, fields),
        }
    }

    /// Extracts the underlying local `PatId` of a place/container expression, peeling parens/refs/derefs.
    fn local_of_expr(&self, mut e: ExprId) -> Result<Option<PatId>, Stop> {
        for _ in 0..8 {
            match self.body.expr(e)? {
                Expr::Paren(inner) | Expr::Ref { operand: inner, .. } | Expr::Unary { op: UnOp::Deref, operand: inner } => {
                    e = inner;
                }
                Expr::Local(p) => return Ok(Some(p)),
                Expr::Missing
                | Expr::Lit(_)
                | Expr::Path(_)
                | Expr::Block { .. }
                | Expr::If { .. }
                | Expr::Let { .. }
                | Expr::Match { .. }
                | Expr::Loop { .. }
                | Expr::Break { .. }
                | Expr::Continue { .. }
                | Expr::Return { .. }
                | Expr::Become { .. }
                | Expr::Call { .. }
                | Expr::MethodCall { .. }
                | Expr::Field { .. }
                | Expr::TupleField { .. }
                | Expr::Unary { op: UnOp::Not | UnOp::Neg, .. }
                | Expr::Binary { .. }
                | Expr::Assign { .. }
                | Expr::AssignOp { .. }
                | Expr::Cast { .. }
                | Expr::Tuple { .. }
                | Expr::Array { .. }
                | Expr::Repeat { .. }
                | Expr::Struct { .. }
                | Expr::Record { .. }
                | Expr::Index { .. }
                | Expr::Closure { .. }
                | Expr::FormatArgs { .. }
                | Expr::Await(_)
                | Expr::Do(_)
                | Expr::Defer(_)
                | Expr::AsyncBlock { .. }
                | Expr::Underscore
                | Expr::OffsetOf { .. }
                | Expr::RawRef { .. }
                | Expr::OutRef { .. }
                | Expr::ConstBlock { .. }
                | Expr::Asm { .. } => return Ok(None),
            }
        }
        Ok(None)
    }

    /// Extracts the underlying index local `PatId` of an indexing expression, peeling parens,
    /// refs/derefs, and ONLY provably lossless value-preserving integer casts
    /// ([`is_lossless_index_cast`]). Narrowing, sign-changing, or unresolved casts stop peeling
    /// so value-changing casts (such as `i as i8 as usize`) can never inherit a bounds proof.
    fn index_local_of_expr(&mut self, mut e: ExprId) -> Result<Option<PatId>, Stop> {
        for _ in 0..8 {
            match self.body.expr(e)? {
                Expr::Paren(inner) | Expr::Ref { operand: inner, .. } | Expr::Unary { op: UnOp::Deref, operand: inner } => {
                    e = inner;
                }
                Expr::Cast { operand: inner, .. } => {
                    let Some(&src_ty) = self.expr_ty.get(inner.ix()) else {
                        return Ok(None);
                    };
                    let Some(&dst_ty) = self.expr_ty.get(e.ix()) else {
                        return Ok(None);
                    };
                    let (Some(src_int), Some(dst_int)) = (self.idx_int_ty_of(src_ty), self.idx_int_ty_of(dst_ty)) else {
                        return Ok(None);
                    };
                    if !is_lossless_index_cast(src_int, dst_int) {
                        return Ok(None);
                    }
                    e = inner;
                }
                Expr::Local(p) => return Ok(Some(p)),
                Expr::Missing
                | Expr::Lit(_)
                | Expr::Path(_)
                | Expr::Block { .. }
                | Expr::If { .. }
                | Expr::Let { .. }
                | Expr::Match { .. }
                | Expr::Loop { .. }
                | Expr::Break { .. }
                | Expr::Continue { .. }
                | Expr::Return { .. }
                | Expr::Become { .. }
                | Expr::Call { .. }
                | Expr::MethodCall { .. }
                | Expr::Field { .. }
                | Expr::TupleField { .. }
                | Expr::Unary { op: UnOp::Not | UnOp::Neg, .. }
                | Expr::Binary { .. }
                | Expr::Assign { .. }
                | Expr::AssignOp { .. }
                | Expr::Tuple { .. }
                | Expr::Array { .. }
                | Expr::Repeat { .. }
                | Expr::Struct { .. }
                | Expr::Record { .. }
                | Expr::Index { .. }
                | Expr::Closure { .. }
                | Expr::FormatArgs { .. }
                | Expr::Await(_)
                | Expr::Do(_)
                | Expr::Defer(_)
                | Expr::AsyncBlock { .. }
                | Expr::Underscore
                | Expr::OffsetOf { .. }
                | Expr::RawRef { .. }
                | Expr::OutRef { .. }
                | Expr::ConstBlock { .. }
                | Expr::Asm { .. } => return Ok(None),
            }
        }
        Ok(None)
    }

    /// Resolves `e` to a tracked [`ContainerRef`] (either a `Soa` column expression, a local slice,
    /// or a local `Soa`/`Vec`/slice).
    fn container_ref_of_expr(&self, mut e: ExprId) -> Result<Option<ContainerRef>, Stop> {
        for _ in 0..8 {
            if let Some(&(_, soa, field, _, _)) = self.soa_col_exprs.iter().rev().find(|&&(id, ..)| id == e) {
                return Ok(Some(ContainerRef::SoaField { soa, field }));
            }
            let expr = self.body.expr(e)?;
            if let Expr::Local(p) = expr {
                return Ok(Some(ContainerRef::Local(p)));
            }
            let (Expr::Paren(inner) | Expr::Ref { operand: inner, .. }
                | Expr::Unary { op: UnOp::Deref, operand: inner }) = expr else {
                return Ok(None);
            };
            e = inner;
        }
        Ok(None)
    }

    /// Resolves `e` to `(soa_pat, field_name, field_id, is_mut, owner_local)` if `e` denotes a
    /// `Soa<T>` column slice (either directly via `nodes.col()`/`col_mut()`
    /// or through a `let`-bound slice local).
    fn soa_column_of_expr(&self, mut e: ExprId) -> Result<Option<(PatId, Name, u16, bool, Option<PatId>, Option<ExprId>)>, Stop> {
        for _ in 0..8 {
            if let Some(&(call_e, soa, field, field_id, is_mut)) =
                self.soa_col_exprs.iter().rev().find(|&&(id, ..)| id == e)
            {
                return Ok(Some((soa, field, field_id, is_mut, None, Some(call_e))));
            }
            let expr = self.body.expr(e)?;
            if let Expr::Local(p) = expr {
                if let Some(&(_, soa, field, field_id, is_mut)) =
                    self.soa_slice_locals.iter().rev().find(|&&(lp, ..)| lp == p)
                {
                    return Ok(Some((soa, field, field_id, is_mut, Some(p), None)));
                }
                return Ok(None);
            }
            let (Expr::Paren(inner) | Expr::Ref { operand: inner, .. }
                | Expr::Unary { op: UnOp::Deref, operand: inner }) = expr else {
                return Ok(None);
            };
            e = inner;
        }
        Ok(None)
    }

    /// Returns `true` if `ty` (peeling `&`/`&mut`) is a slice, array, or ADT container eligible
    /// for independent symbolic length tracking in [`SoaLenEnv`].
    fn is_trackable_container_ty(&mut self, ty: Ty) -> Result<bool, Stop> {
        let mut cur = self.ty.shallow_resolve(ty);
        for _ in 0..8 {
            let TyView::Ref(_, inner) = self.view(cur) else { break };
            cur = self.ty.shallow_resolve(inner);
        }
        Ok(matches!(self.view(cur), TyView::Slice(_) | TyView::Array(..) | TyView::Adt(..)))
    }

    /// Ensures `soa_pat` is registered in `soa_len_env` and `soa_locals`, returning its row shape.
    fn ensure_soa_registered(
        &mut self,
        soa_pat: PatId,
        row: SoaRowKind,
    ) -> Result<(), Stop> {
        if !self.soa_locals.iter().any(|&(p, _)| p == soa_pat) {
            self.soa_locals.try_push((soa_pat, row)).map_err(|r| table_alloc(r.why))?;
        }
        if self.soa_len_env.len_of(ContainerRef::Local(soa_pat)).is_none() {
            if let Some((plan, fields)) = self.soa_layout_for_row(row)? {
                let mut names = crate::scratch_vec::<Name>(self.alloc);
                for &(n, _) in fields.as_slice() {
                    with alloc = self.alloc { names.try_push(n) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = self.alloc { self.soa_len_env.value_mut().register_soa_plan(soa_pat, &plan, names.as_slice()) }?;
            }
        }
        Ok(())
    }

    /// Checks a new column borrow `acc` on `soa_pat` against all currently active simultaneous
    /// borrows on the same `soa_pat` (`soa_let_borrows` and `soa_stmt_borrows`), verifying
    /// physical disjointness against [`SoaLayoutPlan`] via [`SoaSplitBorrowCheck`].
    ///
    /// Returns `Ok(true)` if disjoint (safe), or emits [`DiagCode::SoaSplitBorrowConflict`] and
    /// returns `Ok(false)` on a conflict (including `SharedBitPackWordConflict`!).
    fn check_soa_split_borrow(
        &mut self,
        soa_pat: PatId,
        acc: SoaColumnAccess,
        skip_owner: Option<PatId>,
        skip_expr: Option<ExprId>,
    ) -> Result<bool, Stop> {
        let Some(&(_, row)) = self.soa_locals.iter().rev().find(|&&(p, _)| p == soa_pat) else {
            return Ok(true);
        };
        let Some((plan, _)) = self.soa_layout_for_row(row)? else {
            return Ok(true);
        };
        let mut active = crate::scratch_vec::<SoaColumnAccess>(self.alloc);
        for &(sp, owner, existing) in self.soa_let_borrows.as_slice() {
            if sp == soa_pat && (skip_owner.is_none() || owner != skip_owner) {
                with alloc = self.alloc { active.try_push(existing) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        for &(sp, existing) in self.soa_stmt_borrows.as_slice() {
            if sp == soa_pat && skip_expr != Some(existing.expr) && existing.expr != acc.expr {
                with alloc = self.alloc { active.try_push(existing) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        for existing in active.as_slice().iter().copied() {
            if let Err(err) = SoaSplitBorrowCheck::verify_pair_disjoint(&plan, existing, acc) {
                if matches!(
                    err,
                    SoaSplitBorrowError::SameFieldConflict { .. }
                        | SoaSplitBorrowError::SharedBitPackWordConflict { .. }
                ) {
                    let ty = self.local_ty.get(soa_pat.ix()).copied().unwrap_or(self.common.err);
                    self.diag(
                        DiagCode::SoaSplitBorrowConflict,
                        At::Expr(acc.expr),
                        About::found_named(ty, acc.field_name),
                    );
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Registers a `let` or function-parameter binding in `soa_len_env` (`block.rs` `step_let`
    /// and `control.rs` `start_body`).
    pub(crate) fn register_soa_binding(
        &mut self,
        pat: PatId,
        ty: Ty,
        init: Option<ExprId>,
    ) -> Result<(), Stop> {
        if !matches!(self.body.pat(pat)?, Pat::Bind { .. }) {
            return Ok(());
        }
        let ty = self.ty.shallow_resolve(ty);

        if let Some(init_e) = init {
            // 1. `let col_a = nodes.col_a();` / `let col_b = nodes.col_b_mut();`
            if let Some((soa_pat, field_name, field_id, is_mut, _, src_call)) =
                self.soa_column_of_expr(init_e)?
            {
                let _ = with alloc = self.alloc { self.soa_len_env.value_mut().bind_column_slice(
                    pat,
                    ContainerRef::SoaField { soa: soa_pat, field: field_name },
                ) }?;
                self.soa_slice_locals.try_push((pat, soa_pat, field_name, field_id, is_mut)).map_err(|r| table_alloc(r.why))?;
                let acc = SoaColumnAccess {
                    expr: init_e,
                    field_id,
                    field_name,
                    index_local: pat,
                    is_mut,
                };
                if self.check_soa_split_borrow(soa_pat, acc, Some(pat), src_call)? {
                    self.soa_let_borrows.try_push((soa_pat, Some(pat), acc)).map_err(|r| table_alloc(r.why))?;
                }
                return Ok(());
            }

            // 2. `let r = &mut nodes.col_b_mut()[i];` / `let r = &nodes.col_a()[i];`
            let mut inner_init = init_e;
            for _ in 0..8 {
                if let Expr::Paren(p) = self.body.expr(inner_init)? {
                    inner_init = p;
                } else {
                    break;
                }
            }
            if let Expr::Ref { mutbl, operand } = self.body.expr(inner_init)? {
                if let Expr::Index { base, index } = self.body.expr(operand)? {
                    if let Some((soa_pat, field_name, field_id, col_is_mut, owner, src_call)) =
                        self.soa_column_of_expr(base)?
                    {
                        let idx_local = self.index_local_of_expr(index)?.unwrap_or(pat);
                        let acc = SoaColumnAccess {
                            expr: operand,
                            field_id,
                            field_name,
                            index_local: idx_local,
                            is_mut: col_is_mut || mutbl == Mutbl::Mut,
                        };
                        if self.check_soa_split_borrow(soa_pat, acc, owner.or(Some(pat)), src_call)? {
                            self.soa_let_borrows.try_push((soa_pat, Some(pat), acc)).map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
            }

            // 3. `let alias = tracked_container;`
            if let Some(src_pat) = self.local_of_expr(init_e)? {
                if self.soa_len_env.len_of(ContainerRef::Local(src_pat)).is_some() {
                    let _ = with alloc = self.alloc { self.soa_len_env.value_mut().bind_column_slice(pat, ContainerRef::Local(src_pat)) }?;
                    if let Some(&(_, row)) = self.soa_locals.iter().rev().find(|&&(p, _)| p == src_pat) {
                        self.soa_locals.try_push((pat, row)).map_err(|r| table_alloc(r.why))?;
                    }
                    if let Some(&(_, soa, f, fid, m)) = self.soa_slice_locals.iter().rev().find(|&&(p, ..)| p == src_pat) {
                        self.soa_slice_locals.try_push((pat, soa, f, fid, m)).map_err(|r| table_alloc(r.why))?;
                    }
                    return Ok(());
                }
            }
        }

        // 4. `Soa<Row>` / `#[blaze::soa]` struct binding.
        if let Some(row) = self.soa_row_kind(ty)? {
            self.ensure_soa_registered(pat, row)?;
            return Ok(());
        }

        // 5. Explicit `LenRefinedIdx` (`u32 is 0..soa.len` / `usize is 0..soa.len`).
        if let Some(refined) = self.decode_len_refined_idx(ty) {
            with alloc = self.alloc { self.soa_len_env.value_mut().bind_refined_idx(pat, refined) }?;
            return Ok(());
        }

        // 6. Independent slice / array / `Vec`-like container.
        if self.is_trackable_container_ty(ty)? {
            with alloc = self.alloc { self.soa_len_env.value_mut().register_container(ContainerRef::Local(pat)) }?;
            if let Some(exact_len) = self.array_exact_len_of_ty(ty) {
                self.soa_len_env.value_mut().set_exact_len(ContainerRef::Local(pat), exact_len);
            }
        }
        Ok(())
    }

    /// Synthesizes virtual `.len(&self) -> usize`, `.indices(&self)`, `.col_name(&self) -> &[ColTy]`,
    /// and `.col_name_mut(&mut self) -> &mut [ColTy]` methods on compiler-planned `Soa<T>` /
    /// `#[blaze::soa]` receivers (`rules/method.rs`).
    pub(crate) fn try_soa_virtual_method(
        &mut self,
        e: ExprId,
        receiver: ExprId,
        recv_ty: Ty,
        name: Name,
        arg_count: usize,
    ) -> Result<Option<Ty>, Stop> {
        if arg_count != 0 {
            return Ok(None);
        }
        let Some(row) = self.soa_row_kind(recv_ty)? else {
            return Ok(None);
        };
        let soa_local = self.local_of_expr(receiver)?;
        if let Some(soa_pat) = soa_local {
            self.ensure_soa_registered(soa_pat, row)?;
        }

        // Virtual `.len(&self) -> usize` on `#[blaze::soa]` structs / `Soa<T>` containers.
        if name == Name::of("len") {
            if !matches!(self.view(recv_ty), TyView::Ref(..)) {
                let ref_ty = self.mk(TyView::Ref(Mutbl::Not, recv_ty))?;
                self.adjust.push((receiver, AdjustKind::Borrow { mutbl: Mutbl::Not, two_phase: false, raw: false }, ref_ty));
            }
            return Ok(Some(self.common.usize_));
        }

        // Virtual `.indices(&self)` -> `Range<usize>` (or `LenRefinedIdx` if no `Range` lang item).
        if name == Name::of("indices") {
            let ret_ty = if let Some(range_k) = self.lang(LangItem::Range)? {
                let args = self.mk_list(&[self.common.usize_])?;
                self.mk(TyView::Adt(range_k, args))?
            } else if let Some(sym) = soa_local.and_then(|p| self.soa_len_env.len_of(ContainerRef::Local(p))) {
                self.intern_len_refined_idx(LenRefinedIdx::uint(blaze_ty::UintTy::Usize, sym))?
            } else {
                self.common.usize_
            };
            if !matches!(self.view(recv_ty), TyView::Ref(..)) {
                let ref_ty = self.mk(TyView::Ref(Mutbl::Not, recv_ty))?;
                self.adjust.push((receiver, AdjustKind::Borrow { mutbl: Mutbl::Not, two_phase: false, raw: false }, ref_ty));
            }
            return Ok(Some(ret_ty));
        }

        // Virtual `.col_name(&self) -> &[ColTy]` / `.col_name_mut(&mut self) -> &mut [ColTy]`.
        let Some((_plan, fields)) = self.soa_layout_for_row(row)? else {
            return Ok(None);
        };
        let mut matched: Option<(u16, Name, Ty, bool)> = None;
        for (idx, &(fname, fty)) in fields.as_slice().iter().enumerate() {
            if fname == name {
                let field = crate::table_index16(idx)?;
                matched = Some((field, fname, fty, false));
                break;
            }
        }
        if matched.is_none() {
            if let Some(base_name) = self.body.mut_method_base(e) {
                for (idx, &(fname, fty)) in fields.as_slice().iter().enumerate() {
                    if fname == base_name {
                        let field = crate::table_index16(idx)?;
                        matched = Some((field, fname, fty, true));
                        break;
                    }
                }
            }
        }
        let Some((field_id, field_name, elem_ty, is_mut)) = matched else {
            return Ok(None);
        };
        let mutbl = if is_mut { Mutbl::Mut } else { Mutbl::Not };
        if is_mut {
            // A shared reference anywhere in the receiver chain prevents a mutable reborrow.
            let mut ty = recv_ty;
            for _ in 0..8 {
                let TyView::Ref(permission, inner) = self.view(ty) else { break };
                if permission == Mutbl::Not {
                    return Ok(None);
                }
                ty = self.ty.shallow_resolve(inner);
            }
        }
        if !matches!(self.view(recv_ty), TyView::Ref(..)) {
            let ref_ty = self.mk(TyView::Ref(mutbl, recv_ty))?;
            self.adjust.push((receiver, AdjustKind::Borrow { mutbl, two_phase: false, raw: false }, ref_ty));
        }
        let slice_ty = self.mk(TyView::Slice(elem_ty))?;
        let ret_ty = self.mk(TyView::Ref(mutbl, slice_ty))?;

        if let Some(soa_pat) = soa_local {
            self.soa_col_exprs.try_push((e, soa_pat, field_name, field_id, is_mut)).map_err(|r| table_alloc(r.why))?;
            let acc = SoaColumnAccess {
                expr: e,
                field_id,
                field_name,
                index_local: soa_pat,
                is_mut,
            };
            if self.mode == blaze_zir::FnMode::Exec && self.check_soa_split_borrow(soa_pat, acc, None, None)? {
                self.soa_stmt_borrows.try_push((soa_pat, acc)).map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(Some(ret_ty))
    }

    /// Hook run after a method call resolves (`rules/method.rs`): invalidates `SoaLenEnv`
    /// length proofs when calling a length-mutating method (`push`/`pop`/`clear`/`truncate`/`retain`).
    pub(crate) fn on_soa_method_call(&mut self, receiver: ExprId, name: Name) -> Result<(), Stop> {
        if self.mode != blaze_zir::FnMode::Exec || !is_length_mutating_method(name) {
            return Ok(());
        }
        if let Some(root_pat) = self.local_of_expr(receiver)? {
            if self.soa_len_env.len_of(ContainerRef::Local(root_pat)).is_some() {
                with alloc = self.alloc { self.soa_len_env.value_mut().invalidate_container(ContainerRef::Local(root_pat)) }?;
            }
        }
        Ok(())
    }

    /// Parses `expr` as `container.len()`, returning its tracked [`ContainerRef`].
    fn parse_len_call(&self, mut e: ExprId) -> Result<Option<ContainerRef>, Stop> {
        for _ in 0..8 {
            let expr = self.body.expr(e)?;
            if let Expr::MethodCall { receiver, name, args, .. } = expr {
                if name == Name::of("len") && args.len == 0 {
                    return self.container_ref_of_expr(receiver);
                }
            }
            let Expr::Paren(inner) = expr else { return Ok(None) };
            e = inner;
        }
        Ok(None)
    }

    /// Parses `expr` as `idx < container.len()` or `container.len() > idx`, returning
    /// `(idx_local, container)`.
    fn parse_lt_len_cmp(&self, mut e: ExprId) -> Result<Option<(PatId, ContainerRef)>, Stop> {
        for _ in 0..8 {
            let expr = self.body.expr(e)?;
            if let Expr::Binary { op: BinOp::Lt, lhs, rhs } = expr {
                if let (Some(idx), Some(cont)) = (self.local_of_expr(lhs)?, self.parse_len_call(rhs)?) {
                    return Ok(Some((idx, cont)));
                }
                return Ok(None);
            }
            if let Expr::Binary { op: BinOp::Gt, lhs, rhs } = expr {
                if let (Some(cont), Some(idx)) = (self.parse_len_call(lhs)?, self.local_of_expr(rhs)?) {
                    return Ok(Some((idx, cont)));
                }
                return Ok(None);
            }
            let Expr::Paren(inner) = expr else { return Ok(None) };
            e = inner;
        }
        Ok(None)
    }

    /// Parses `expr` as `0 <= idx` or `idx >= 0`, returning `idx_local`.
    fn parse_ge_zero_cmp(&self, mut e: ExprId) -> Result<Option<PatId>, Stop> {
        let is_zero_lit = |this: &Self, mut x: ExprId| -> Result<bool, Stop> {
            for _ in 0..8 {
                let expr = this.body.expr(x)?;
                // A non-negative lower bound establishes idx >= 0. Negation is a unary expression.
                if matches!(expr, Expr::Lit(Lit::Int(_))) {
                    return Ok(true);
                }
                let Expr::Paren(inner) = expr else { return Ok(false) };
                x = inner;
            }
            Ok(false)
        };
        for _ in 0..8 {
            let expr = self.body.expr(e)?;
            if let Expr::Binary { op: BinOp::Le, lhs, rhs } = expr {
                if is_zero_lit(self, lhs)? {
                    return self.local_of_expr(rhs);
                }
                return Ok(None);
            }
            if let Expr::Binary { op: BinOp::Ge, lhs, rhs } = expr {
                if is_zero_lit(self, rhs)? {
                    return self.local_of_expr(lhs);
                }
                return Ok(None);
            }
            let Expr::Paren(inner) = expr else { return Ok(None) };
            e = inner;
        }
        Ok(None)
    }

    /// Narrows index locals in `soa_len_env` from an `if cond` condition (`if idx < c.len()` or
    /// `if 0 <= idx && idx < c.len()`), iteratively with bounded depth (`rules/control.rs` `expr_if`).
    pub(crate) fn narrow_if_cond_for_soa(&mut self, root_cond: ExprId) -> Result<(), Stop> {
        let mut stack = crate::scratch_vec::<(ExprId, u32)>(self.alloc);
        with alloc = self.alloc { stack.try_push((root_cond, 0)) }.map_err(|r| crate::error::table_alloc(r.why))?;
        while let Some((mut cond, depth)) = stack.pop() {
            if depth >= 8 {
                continue;
            }
            for _ in 0..8 {
                if let Expr::Paren(inner) = self.body.expr(cond)? {
                    cond = inner;
                } else {
                    break;
                }
            }
            if let Some((idx_pat, cont)) = self.parse_lt_len_cmp(cond)? {
                let idx_ty = self.local_ty.get(idx_pat.ix()).copied().unwrap_or(self.common.err);
                if let (Some(base), Some(len)) = (self.idx_int_ty_of(idx_ty), self.soa_len_env.len_of(cont)) {
                    if !base.is_signed() {
                        with alloc = self.alloc { self.soa_len_env.value_mut().record_guard(idx_pat, base, len, RefinementOrigin::UnsignedLtLenGuard) }.map_err(table_alloc)?;
                    }
                }
                continue;
            }
            if let Expr::Binary { op: BinOp::And, lhs, rhs } = self.body.expr(cond)? {
                // `0 <= idx && idx < c.len()` or `idx < c.len() && 0 <= idx`
                let mut paired = false;
                for (ge, lt) in [(lhs, rhs), (rhs, lhs)] {
                    let Some(local) = self.parse_ge_zero_cmp(ge)? else { continue };
                    let Some((index, container)) = self.parse_lt_len_cmp(lt)? else { continue };
                    if local == index {
                        let ty = self.local_ty.get(index.ix()).copied().unwrap_or(self.common.err);
                        if let (Some(base), Some(len)) = (self.idx_int_ty_of(ty), self.soa_len_env.len_of(container)) {
                            with alloc = self.alloc { self.soa_len_env.value_mut().record_guard(index, base, len, RefinementOrigin::RangeFromZero) }.map_err(table_alloc)?;
                        }
                        paired = true;
                        break;
                    }
                }
                if !paired {
                    with alloc = self.alloc { stack.try_extend_from_slice(&[(rhs, depth + 1), (lhs, depth + 1)]) }
                        .map_err(crate::error::table_alloc)?;
                }
            }
        }
        Ok(())
    }

    /// Enters a `for pat in col_root.indices()` loop scope if `loop_expr` carries a
    /// [`crate::body::ForIndicesLoop`] descriptor (`rules/control.rs` `expr_loop`).
    pub(crate) fn enter_for_indices_loop(&mut self, loop_expr: ExprId) -> Result<(), Stop> {
        let Some(fi) = self.body.for_indices_of(loop_expr) else {
            return Ok(());
        };
        if self.soa_len_env.len_of(ContainerRef::Local(fi.col_root)).is_none() {
            let col_ty = self.local_ty.get(fi.col_root.ix()).copied().unwrap_or(self.common.err);
            self.register_soa_binding(fi.col_root, col_ty, None)?;
        }
        let pat_ty = self.local_ty.get(fi.pat.ix()).copied().unwrap_or(self.common.usize_);
        let base = self.idx_int_ty_of(pat_ty).unwrap_or(IdxIntTy::USIZE);
        // Even an untracked loop gets a scope, so its exit cannot pop an outer loop.
        let scope = self.soa_len_env.push_scope();
        self.soa_loop_scopes.try_reserve(1).map_err(table_alloc)?;
        if let Some(len) = self.soa_len_env.len_of(ContainerRef::Local(fi.col_root)) {
            with alloc = self.alloc {
                self.soa_len_env.value_mut().record_guard(fi.pat, base, len, RefinementOrigin::ForIndices)
            }.map_err(table_alloc)?;
        }
        self.soa_loop_scopes.try_push(scope).map_err(|r| table_alloc(r.why))?;
        Ok(())
    }

    /// Exits a `for pat in col_root.indices()` loop scope (`rules/control.rs` `expr_loop`).
    pub(crate) fn exit_for_indices_loop(&mut self, loop_expr: ExprId) {
        if self.body.for_indices_of(loop_expr).is_some() {
            if let Some(scope) = self.soa_loop_scopes.pop() {
                self.soa_len_env.value_mut().pop_scope(scope);
            }
        }
    }

    /// Invalidates an index local's refinement on reassignment (`rules/op.rs`).
    pub(crate) fn invalidate_assigned_idx(&mut self, lhs: ExprId) -> Result<(), Stop> {
        if self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        if let Some(pat) = self.local_of_expr(lhs)? {
            with alloc = self.alloc { self.soa_len_env.value_mut().invalidate_idx(pat) }?;
        }
        Ok(())
    }

    /// Discharges `base[index]` through a Flux POPL '25 [`TraitIndexRefinement`] contract
    /// (`AssocRefinement::soa` / `array` / `slice` / `vec`), consuming
    /// [`IndexBoundProof::assume_bounds_hint`] into `soa_len_env` (`Checked::bounds_elided`).
    fn try_discharge_flux_index_refinement(
        &mut self,
        e: ExprId,
        base_ty: Ty,
        target_opt: Option<ContainerRef>,
        soa_col: Option<(PatId, Name, u16, bool)>,
        idx_local: Option<PatId>,
        arg: IndexRefinementArg<'_, '_>,
        origin: RefinementOrigin,
    ) -> Result<bool, Stop> {
        let arg = match arg {
            IndexRefinementArg::LenRefined(refined) => IndexRefinementArg::LenRefined(
                LenRefinedIdx::new(refined.base, self.soa_len_env.canonical_len(refined.bound)),
            ),
            IndexRefinementArg::IntPat(int_pat) => IndexRefinementArg::IntPat(int_pat),
        };
        let trait_key = self.lang(LangItem::Index)?.unwrap_or(ItemKey(0));
        let mut tys = blaze_ty::Tys::with_capacity_in(64, self.alloc);
        let trait_def = tys.def(crate::infer::item_key(trait_key.0));

        // 1. `Soa<C>` / `#[blaze::soa]` column indexing.
        if let Some((soa_pat, field_name, field_id, is_mut)) = soa_col {
            let col_ref = ContainerRef::SoaField { soa: soa_pat, field: field_name };
            let Some(sym_len) = self.soa_len_env.len_of(col_ref) else {
                return Ok(false);
            };
            let mut col_specs = crate::scratch_vec::<(&'static str, blaze_ty::Ty)>(self.alloc);
            let layout = if let Some(&(_, row)) = self.soa_locals.iter().rev().find(|&&(p, _)| p == soa_pat) {
                self.soa_layout_for_row(row)?
            } else {
                None
            };
            let labeled = layout.and_then(|(_, fields)| {
                let label = soa_col_label(usize::from(field_id))?;
                (fields.len() <= MAX_SOA_COL_LABELS).then_some((fields, label))
            });
            let col_label = if let Some((fields, target_label)) = labeled {
                for (i, &(_, fty)) in fields.as_slice().iter().enumerate() {
                    let Some(label) = soa_col_label(i) else {
                        break;
                    };
                    let bty = self.lower_prim_to_blaze_ty(fty);
                    with alloc = self.alloc { col_specs.try_push((label, bty)) }.map_err(|r| table_alloc(r.why))?;
                }
                target_label
            } else {
                let elem_bty = self.lower_prim_to_blaze_ty(base_ty);
                with alloc = self.alloc { col_specs.try_push(("col", elem_bty)) }.map_err(|r| table_alloc(r.why))?;
                "col"
            };
            let Ok(layout) = SoaColumnLayout::new(
                blaze_ty::Ty::UNIT,
                sym_len,
                col_specs.as_slice(),
                self.alloc,
            ) else {
                return Ok(false);
            };
            let mut assoc = AssocRefinement::soa(trait_def, &layout);
            let min_len = self.soa_len_env.min_len_of(col_ref);
            if min_len > 0 {
                assoc = assoc.with_min_len(min_len);
            }
            if let Some(exact_len) = self.soa_len_env.exact_len_of(col_ref) {
                assoc = assoc.with_exact_len(exact_len);
            }
            let contract = if is_mut {
                TraitIndexRefinement::index_mut(assoc, blaze_ty::Ty::UNIT)
            } else {
                TraitIndexRefinement::index(assoc, blaze_ty::Ty::UNIT)
            };
            let proof_res = match arg {
                IndexRefinementArg::LenRefined(ref refined) => {
                    contract.discharge_soa_column(&layout, col_label, refined)
                }
                IndexRefinementArg::IntPat(int_pat) => {
                    contract.discharge_soa_column_int_pat(&layout, col_label, int_pat)
                }
            };
            if let Ok(proof) = proof_res {
                let _witness = with alloc = self.alloc { self.soa_len_env.value_mut().record_index_proof(
                    e,
                    idx_local.unwrap_or(PatId(0)),
                    target_opt.unwrap_or(col_ref),
                    &proof,
                    origin,
                ) }.map_err(table_alloc)?;
                return Ok(true);
            }
            return Ok(false);
        }

        // 2. Fixed array `[T; N]`, slice `[T]`, or `Vec<T>` / ADT container indexing.
        let mut peeled = self.ty.shallow_resolve(base_ty);
        let mut is_mut_ref = false;
        for _ in 0..8 {
            let TyView::Ref(mutbl, inner) = self.view(peeled) else { break };
            is_mut_ref |= mutbl == Mutbl::Mut;
            peeled = self.ty.shallow_resolve(inner);
        }
        let tracked_sym = target_opt.and_then(|t| self.soa_len_env.len_of(t));
        if matches!(arg, IndexRefinementArg::LenRefined(_)) && tracked_sym.is_none() {
            return Ok(false);
        }
        let sym_len = tracked_sym.unwrap_or(SymLen(u32::MAX));

        let (mut assoc, out_bty) = match self.view(peeled) {
            TyView::Array(elem, len_ty) => {
                let elem_bty = self.lower_prim_to_blaze_ty(elem);
                let resolved_len = self.ty.shallow_resolve(len_ty);
                if let TyView::ConstValue { bits, .. } = self.view(resolved_len) {
                    let Ok(count) = u64::try_from(bits) else { return Ok(false) };
                    let arr_bty = tys.array_n(elem_bty, count);
                    (AssocRefinement::array(trait_def, arr_bty, sym_len, bits), elem_bty)
                } else {
                    (AssocRefinement::slice(trait_def, tys.slice(elem_bty), sym_len), elem_bty)
                }
            }
            TyView::Slice(elem) => {
                let elem_bty = self.lower_prim_to_blaze_ty(elem);
                (AssocRefinement::slice(trait_def, tys.slice(elem_bty), sym_len), elem_bty)
            }
            TyView::Adt(k, args) => {
                let adt_def = tys.def(crate::infer::item_key(k.0));
                let recv_bty = tys.adt(adt_def, blaze_ty::List::EMPTY);
                let out_bty = if self.ty.list_len(args) > 0 {
                    self.lower_prim_to_blaze_ty(self.ty.list_get(args, 0))
                } else {
                    blaze_ty::Ty::UNIT
                };
                (AssocRefinement::vec(trait_def, recv_bty, sym_len), out_bty)
            }
            TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..) | TyView::Str
            | TyView::Never | TyView::Tuple(..) | TyView::Record(..) | TyView::Union(..) | TyView::Ref(..)
            | TyView::OutRef(..) | TyView::Ptr(..) | TyView::Pat(..) | TyView::FnDef(..) | TyView::FnPtr(..)
            | TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. } | TyView::Future(..)
            | TyView::Param(..) | TyView::Alias { .. } | TyView::Opaque(..) | TyView::Infer(..) | TyView::Error
            | TyView::ConstValue { .. } | TyView::ConstParam(..) | TyView::ConstInfer(..) | TyView::Dynamic(..)
            | TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(..) | TyView::Foreign(..) => return Ok(false),
        };

        if let Some(target) = target_opt {
            let min_len = self.soa_len_env.min_len_of(target);
            if min_len > 0 {
                assoc = assoc.with_min_len(min_len);
            }
            if let Some(exact_len) = self.soa_len_env.exact_len_of(target) {
                assoc = assoc.with_exact_len(exact_len);
            }
        }

        let contract = if is_mut_ref {
            TraitIndexRefinement::index_mut(assoc, out_bty)
        } else {
            TraitIndexRefinement::index(assoc, out_bty)
        };
        if let Ok(proof) = contract.discharge(arg) {
            let _witness = with alloc = self.alloc { self.soa_len_env.value_mut().record_index_proof(
                e,
                idx_local.unwrap_or(PatId(0)),
                target_opt.unwrap_or(ContainerRef::Local(PatId(0))),
                &proof,
                origin,
            ) }.map_err(table_alloc)?;
            return Ok(true);
        }
        Ok(false)
    }

    /// Verifies an indexing expression `base[index]` against `soa_len_env`, Flux
    /// [`TraitIndexRefinement`] associated refinements, and `SoaSplitBorrowCheck`
    /// (`rules/field.rs` `expr_index`), recording a [`BoundsCheckElided`] witness (and
    /// consuming [`IndexBoundProof::assume_bounds_hint`]) when statically proven in bounds and
    /// emitting [`DiagCode::SoaSplitBorrowConflict`] on conflicting simultaneous column borrows
    /// (such as two bit-packed `bool`s in the same `word_col`).
    pub(crate) fn check_index_for_soa_bounds(
        &mut self,
        e: ExprId,
        base: ExprId,
        index: ExprId,
        idx_ty: Ty,
    ) -> Result<(), Stop> {
        if self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        let target_opt = self.container_ref_of_expr(base)?;
        let idx_local = self.index_local_of_expr(index)?;
        let base_ty = self.expr_ty.get(base.ix()).copied().unwrap_or(self.common.err);

        // If `base` is a `Soa` column slice, run `SoaSplitBorrowCheck` against active borrows.
        let soa_col_full = self.soa_column_of_expr(base)?;
        if let Some((soa_pat, field_name, field_id, is_mut, owner, src_call)) = soa_col_full {
            let acc = SoaColumnAccess {
                expr: e,
                field_id,
                field_name,
                index_local: idx_local.unwrap_or(soa_pat),
                is_mut,
            };
            if !self.check_soa_split_borrow(soa_pat, acc, owner, src_call)? {
                return Ok(());
            }
            // Upgrade the receiver's `soa_stmt_borrows` entry (or push this indexed access).
            let previous = src_call.and_then(|call_e| {
                self.soa_stmt_borrows.iter_mut().find(|&&mut (sp, a)| sp == soa_pat && a.expr == call_e)
            });
            if let Some(slot) = previous {
                slot.1 = acc;
            } else {
                self.soa_stmt_borrows.try_push((soa_pat, acc)).map_err(|r| table_alloc(r.why))?;
            }
        }
        let soa_col = soa_col_full.map(|(soa_pat, field_name, field_id, is_mut, _, _)| {
            (soa_pat, field_name, field_id, is_mut)
        });

        // 1. Flow-sensitive local narrowing (`for i in col.indices()`, `if i < v.len()`,
        //    `if 0 <= i && i < v.len()`, or explicit `LenRefinedIdx` local) discharged through
        //    Flux `TraitIndexRefinement` (`discharge_len_refined` / `discharge_soa_column`).
        if let Some(idx_pat) = idx_local {
            if let Some((refined, origin)) = self.soa_len_env.lookup_idx(idx_pat) {
                if self.try_discharge_flux_index_refinement(
                    e,
                    base_ty,
                    target_opt,
                    soa_col,
                    Some(idx_pat),
                    IndexRefinementArg::LenRefined(refined),
                    origin,
                )? {
                    return Ok(());
                }
            }
        }

        // 2. Direct `LenRefinedIdx` (`TyView::Pat(base, [sym_len])`) expression discharged through
        //    Flux `TraitIndexRefinement`.
        if let Some(refined) = self.decode_len_refined_idx(idx_ty) {
            if self.try_discharge_flux_index_refinement(
                e,
                base_ty,
                target_opt,
                soa_col,
                idx_local,
                IndexRefinementArg::LenRefined(refined),
                RefinementOrigin::TraitAssocRefinement,
            )? {
                return Ok(());
            }
        }

        // 3. Direct `IntPatTy` (`TyView::Pat(base, [lo_0, hi_0, ...])`) expression discharged
        //    through Flux `TraitIndexRefinement::discharge_int_pat` / `discharge_soa_column_int_pat`
        //    against fixed-array lengths (`[T; N]`) or `SoaLenEnv` `known_min_len` bounds.
        if let Some(int_pat) = self.decode_int_pat_ty(idx_ty)? {
            if self.try_discharge_flux_index_refinement(
                e,
                base_ty,
                target_opt,
                soa_col,
                idx_local,
                IndexRefinementArg::IntPat(&int_pat),
                RefinementOrigin::TraitAssocRefinement,
            )? {
                return Ok(());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_ty::{IntTy, Ty, UintTy};
    use blaze_ty::pat_ty::{IdxIntTy, LenRefinedIdx, SoaColumnLayout, SymLen};

    use super::*;

    #[test]
    fn soa_layout_allocation_refusal_stops_borrow_checking() {
        let fail = blaze_own::testing::FailAt::at(heap().alloc(), 0);
        let storage = blaze_own::Erased::new(&fail);
        let fields = [SoaFieldDesc::bool_field(0)];
        assert!(matches!(
            soa_plan(&fields, storage.handle()),
            Err(CheckError::Limit(Limit::SoaLayoutAllocation))
        ));
    }

    #[test]
    fn soa_layout_requires_complete_representable_fields() {
        use crate::fixture::{Bb, Fx};
        use crate::infer::InferCtx;
        use crate::machine::Plant;
        use crate::world::Reads;

        let h = heap();
        let alloc = h.alloc();
        let mut body = Bb::new();
        let root = body.bool();
        let mut world = Fx::new();
        let param = world.param(0);
        let row = world.strukt("Row", 1, &[("field", param)]);
        world.finish();
        let mut cx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(&world, alloc);
        let mut m = Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc)
            .expect("checker");

        let byte = m.common.u8_;
        let one = m.len_value(1).expect("length");
        let mut nested = byte;
        for _ in 0..15 {
            nested = m.mk(TyView::Array(nested, one)).expect("nested array");
        }
        assert_eq!(m.soa_field_layout(nested), Ok(Some((1, 1, false, false))));
        let args = m.mk_list(&[nested]).expect("row arguments");
        assert!(matches!(m.soa_layout_for_adt(row, args), Ok(Some(_))));
        let too_deep = m.mk(TyView::Array(nested, one)).expect("depth 16");
        let n = m.mk(TyView::ConstParam(0)).expect("const parameter");
        let unknown = m.mk(TyView::Array(byte, n)).expect("symbolic array");
        let generic = m.mk(TyView::Param(0)).expect("generic type");
        let pointer = m.mk(TyView::Ptr(Mutbl::Not, generic)).expect("unknown pointer width");
        let large = m.len_value(u64::from(u32::MAX) + 1).expect("oversized length");
        let too_many = m.mk(TyView::Array(byte, large)).expect("oversized array");
        let max = m.len_value(u64::from(u32::MAX)).expect("maximum length");
        let full = m.mk(TyView::Array(byte, max)).expect("maximum array");
        assert_eq!(m.soa_field_layout(full), Ok(Some((u32::MAX, 1, false, false))));
        let two = m.len_value(2).expect("length");
        let product = m.mk(TyView::Array(full, two)).expect("size overflow");
        let fields = m.mk_list(&[full, byte]).expect("fields");
        let sum = m.mk(TyView::Tuple(fields)).expect("aggregate overflow");
        let fields = m.mk_list(&[full, m.common.usize_]).expect("fields");
        let padding = m.mk(TyView::Tuple(fields)).expect("padding overflow");

        for field in [too_deep, unknown, pointer, too_many, product, sum, padding] {
            assert_eq!(m.soa_field_layout(field), Ok(None));
            let args = m.mk_list(&[field]).expect("row arguments");
            assert!(matches!(m.soa_layout_for_adt(row, args), Ok(None)));
        }
    }

    #[test]
    fn for_range_over_soa_elides_bounds_checks_across_all_sibling_columns() -> Result<(), CheckError> {
        let h = heap();
        let a = h.alloc();
        let mut owner = crate::zir::Guarded::new(SoaLenEnv::new(), a);
        let env = owner.value_mut();
        with alloc = a {

            let soa = PatId(1);
            let col_a_slice = PatId(2);
            let col_b_slice = PatId(3);
            let loop_i = PatId(4);

            let dom_tin = Name::of("dom_tin");
            let dom_tout = Name::of("dom_tout");
            let idom = Name::of("idom");
            let rpo_num = Name::of("rpo_num");

            let layout = match SoaColumnLayout::new(
                Ty::UNIT,
                SymLen(0),
                &[
                    ("dom_tin", Ty::uint(UintTy::U32)),
                    ("dom_tout", Ty::uint(UintTy::U32)),
                    ("idom", Ty::uint(UintTy::U32)),
                    ("rpo_num", Ty::uint(UintTy::U32)),
                ],
                a,
            ) {
                Ok(l) => l,
                Err(err) => panic!("layout must be valid: {err}"),
            };

            let soa_len = env.register_soa_layout(soa, &layout)?;
            assert_eq!(
                env.bind_column_slice(col_a_slice, ContainerRef::SoaField { soa, field: dom_tin })?,
                Some(soa_len)
            );
            assert_eq!(
                env.bind_column_slice(col_b_slice, ContainerRef::SoaField { soa, field: idom })?,
                Some(soa_len)
            );
            assert!(env.same_length(
                ContainerRef::SoaField { soa, field: dom_tin },
                ContainerRef::SoaField { soa, field: rpo_num }
            ));
            assert!(env.same_length(ContainerRef::Local(col_a_slice), ContainerRef::Local(col_b_slice)));

            // Enter `for i in 0..soa.len()` scope.
            let scope = env.push_scope();
            let refined = match env.narrow_range_from_zero(loop_i, IdxIntTy::U32, ContainerRef::Local(soa)) {
                Ok(r) => r,
                Err(err) => panic!("range narrowing must succeed: {err}"),
            };
            assert_eq!(refined, LenRefinedIdx::uint(UintTy::U32, soa_len));

            // Indexing every sibling column & derived slice elides bounds checks!
            let targets = [
                (ExprId(10), ContainerRef::SoaField { soa, field: dom_tin }),
                (ExprId(11), ContainerRef::SoaField { soa, field: dom_tout }),
                (ExprId(12), ContainerRef::Local(col_a_slice)),
                (ExprId(13), ContainerRef::Local(col_b_slice)),
            ];
            for (expr, target) in targets {
                let witness = match check_soa_column_index(env, expr, target, loop_i) {
                    Ok(w) => w,
                    Err(err) => panic!("sibling column access must elide bounds check: {err}"),
                };
                assert_eq!(witness.expr, expr);
                assert_eq!(witness.target, target);
                assert_eq!(witness.proven_len, soa_len);
                assert_eq!(witness.refined_idx, refined);
                assert_eq!(witness.origin, RefinementOrigin::RangeFromZero);
            }
            assert_eq!(env.witnesses().len(), 4);

            // Exiting the `for` loop scope removes `i`'s refinement.
            env.pop_scope(scope);
            assert_eq!(
                check_soa_column_index(env, ExprId(14), ContainerRef::Local(col_b_slice), loop_i),
                Err(BoundsCheckRejected::UnguardedIndex {
                    index_local: loop_i,
                    target: ContainerRef::Local(col_b_slice),
                    target_len: soa_len,
                })
            );
        }
        Ok(())
    }

    #[test]
    fn if_idx_lt_col_a_len_elides_bounds_check_on_col_b_and_equated_parallel_vecs() -> Result<(), CheckError> {
        let h = heap();
        let a = h.alloc();
        let mut owner = crate::zir::Guarded::new(SoaLenEnv::new(), a);
        let env = owner.value_mut();
        with alloc = a {

            let soa = PatId(10);
            let col_a = Name::of("col_a");
            let col_b = Name::of("col_b");
            let idx = PatId(11);

            let soa_len = env.register_soa(soa, &[col_a, col_b])?;

            // Guard: `if idx < soa.col_a.len()` -> elides bounds check on `soa.col_b[idx]`.
            let guard_scope = env.push_scope();
            let refined = match env.narrow_lt_len(
                idx,
                IdxIntTy::USIZE,
                ContainerRef::SoaField { soa, field: col_a },
            ) {
                Ok(r) => r,
                Err(err) => panic!("unsigned `< col_a.len()` must narrow: {err}"),
            };
            assert_eq!(refined.bound, soa_len);

            let witness = match check_soa_column_index(
                env,
                ExprId(20),
                ContainerRef::SoaField { soa, field: col_b },
                idx,
            ) {
                Ok(w) => w,
                Err(err) => panic!("sibling column col_b[idx] must be proven in bounds: {err}"),
            };
            assert_eq!(witness.origin, RefinementOrigin::UnsignedLtLenGuard);
            assert_eq!(witness.proven_len, soa_len);
            env.pop_scope(guard_scope);

            // Independent parallel Vecs equated transitively (`vec_a.len() == vec_b.len() == vec_c.len()`).
            let vec_a = ContainerRef::Local(PatId(20));
            let vec_b = ContainerRef::Local(PatId(21));
            let vec_c = ContainerRef::Local(PatId(22));
            env.register_container(vec_a)?;
            env.register_container(vec_b)?;
            env.register_container(vec_c)?;
            assert!(!env.same_length(vec_a, vec_c));

            assert!(env.equate_lengths(vec_a, vec_b).is_some());
            assert!(env.equate_lengths(vec_b, vec_c).is_some());
            assert!(env.same_length(vec_a, vec_c));

            let scope = env.push_scope();
            assert!(env.narrow_lt_len(idx, IdxIntTy::U32, vec_a).is_ok());
            let eq_witness = match check_soa_column_index(env, ExprId(21), vec_c, idx) {
                Ok(w) => w,
                Err(err) => panic!("transitively equated parallel vec must elide bounds check: {err}"),
            };
            assert_eq!(Some(eq_witness.proven_len), env.len_of(vec_a));
            env.pop_scope(scope);
        }
        Ok(())
    }

    #[test]
    fn rejects_unguarded_wrong_container_signed_and_post_mutation_indices() -> Result<(), CheckError> {
        let h = heap();
        let a = h.alloc();
        let mut owner = crate::zir::Guarded::new(SoaLenEnv::new(), a);
        let env = owner.value_mut();
        with alloc = a {

            let soa = PatId(30);
            let other_vec = ContainerRef::Local(PatId(31));
            let unknown_vec = ContainerRef::Local(PatId(32));
            let idx = PatId(33);
            let signed_idx = PatId(34);
            let col_a = Name::of("col_a");
            let col_b = Name::of("col_b");

            let soa_len = env.register_soa(soa, &[col_a, col_b])?;
            let other_len = env.register_container(other_vec)?;
            assert_ne!(soa_len, other_len);

            // 1. Unknown container is rejected.
            assert_eq!(
                check_soa_column_index(env, ExprId(30), unknown_vec, idx),
                Err(BoundsCheckRejected::UnknownContainer { target: unknown_vec })
            );

            // 2. Unguarded index is rejected.
            assert_eq!(
                check_soa_column_index(
                    env,
                    ExprId(31),
                    ContainerRef::SoaField { soa, field: col_a },
                    idx
                ),
                Err(BoundsCheckRejected::UnguardedIndex {
                    index_local: idx,
                    target: ContainerRef::SoaField { soa, field: col_a },
                    target_len: soa_len,
                })
            );

            // 3. Guarded against `soa.len()`, used on `other_vec` -> LengthMismatch!
            let scope = env.push_scope();
            assert!(env.narrow_lt_len(idx, IdxIntTy::U32, ContainerRef::Local(soa)).is_ok());
            assert_eq!(
                check_soa_column_index(env, ExprId(32), other_vec, idx),
                Err(BoundsCheckRejected::LengthMismatch {
                    index_local: idx,
                    index_len: soa_len,
                    target: other_vec,
                    target_len: other_len,
                })
            );

            // 4. Signed index with only `< len` (no `>= 0`) is rejected; `0..len` succeeds.
            assert_eq!(
                env.narrow_lt_len(signed_idx, IdxIntTy::I32, ContainerRef::Local(soa)),
                Err(BoundsCheckRejected::SignedIndexNotProvenNonNegative {
                    index_local: signed_idx,
                    base: IdxIntTy::Int(IntTy::I32),
                })
            );
            assert!(env.narrow_range_from_zero(signed_idx, IdxIntTy::I32, ContainerRef::Local(soa)).is_ok());
            assert!(check_soa_column_index(
                env,
                ExprId(33),
                ContainerRef::SoaField { soa, field: col_b },
                signed_idx
            )
            .is_ok());

            // 5. Reassigning `idx` inside an inner branch permanently invalidates its outer refinement
            //    even after `pop_scope(inner)` exits the branch (mutation persists past `if b { idx = ... }`).
            let inner = env.push_scope();
            env.invalidate_idx(idx)?;
            assert_eq!(
                check_soa_column_index(
                    env,
                    ExprId(34),
                    ContainerRef::SoaField { soa, field: col_a },
                    idx
                ),
                Err(BoundsCheckRejected::UnguardedIndex {
                    index_local: idx,
                    target: ContainerRef::SoaField { soa, field: col_a },
                    target_len: soa_len,
                })
            );
            env.pop_scope(inner);
            assert_eq!(
                check_soa_column_index(
                    env,
                    ExprId(35),
                    ContainerRef::SoaField { soa, field: col_a },
                    idx
                ),
                Err(BoundsCheckRejected::UnguardedIndex {
                    index_local: idx,
                    target: ContainerRef::SoaField { soa, field: col_a },
                    target_len: soa_len,
                })
            );
            // Re-narrow `idx` before step 6 tests container-length invalidation (`LengthMismatch`).
            assert!(env.narrow_lt_len(idx, IdxIntTy::U32, ContainerRef::Local(soa)).is_ok());

            // 6. Mutating `soa` (push/pop/truncate) assigns a fresh SymLen: stale `idx` is rejected
            //    with LengthMismatch, while `col_a` and `col_b` still share the new length!
            let new_soa_len = env.invalidate_container(ContainerRef::Local(soa))?;
            assert_ne!(new_soa_len, soa_len);
            assert!(env.same_length(
                ContainerRef::SoaField { soa, field: col_a },
                ContainerRef::SoaField { soa, field: col_b }
            ));
            assert_eq!(
                check_soa_column_index(
                    env,
                    ExprId(36),
                    ContainerRef::SoaField { soa, field: col_b },
                    idx
                ),
                Err(BoundsCheckRejected::LengthMismatch {
                    index_local: idx,
                    index_len: soa_len,
                    target: ContainerRef::SoaField { soa, field: col_b },
                    target_len: new_soa_len,
                })
            );
            env.pop_scope(scope);

            // 7. Explicit annotation (`idx: u32 is 0..new_soa_len`) works immediately.
            let param_idx = PatId(35);
            env.bind_refined_idx(param_idx, LenRefinedIdx::uint(UintTy::U32, new_soa_len))?;
            let param_witness = match check_soa_column_index(
                env,
                ExprId(37),
                ContainerRef::SoaField { soa, field: col_a },
                param_idx,
            ) {
                Ok(w) => w,
                Err(err) => panic!("explicitly refined parameter must elide bounds check: {err}"),
            };
            assert_eq!(param_witness.origin, RefinementOrigin::ExplicitAnnotation);
            assert_eq!(param_witness.proven_len, new_soa_len);
        }
        Ok(())
    }

    #[test]
    fn closure_free_for_indices_elides_bounds_checks_and_detects_bitpack_conflicts() -> Result<(), CheckError> {
        use blaze_ty::soa_ty::{SoaFieldDesc, SoaLayoutPlan};

        let h = heap();
        let a = h.alloc();
        let mut owner = crate::zir::Guarded::new(SoaLenEnv::new(), a);
        let env = owner.value_mut();
        with alloc = a {

            // Node Soa<T>: 2 direct u32 columns + 9 auto-bitpacked bool flags (split across 2 byte cols!).
            let fields = [
                SoaFieldDesc::new(0, 4, 4, false, false), // col_a: u32
                SoaFieldDesc::new(1, 4, 4, false, false), // col_b: u32
                SoaFieldDesc::bool_field(2),              // flag_0 (word_col 2, bit 0)
                SoaFieldDesc::bool_field(3),              // flag_1 (word_col 2, bit 1)
                SoaFieldDesc::bool_field(4),              // flag_2
                SoaFieldDesc::bool_field(5),              // flag_3
                SoaFieldDesc::bool_field(6),              // flag_4
                SoaFieldDesc::bool_field(7),              // flag_5
                SoaFieldDesc::bool_field(8),              // flag_6
                SoaFieldDesc::bool_field(9),              // flag_7 (word_col 2, bit 7)
                SoaFieldDesc::bool_field(10),             // flag_8 (word_col 3, bit 0)
            ];
            let Ok(plan) = SoaLayoutPlan::compute_in(&fields, a) else {
                panic!("SoaLayoutPlan must succeed");
            };
            assert_eq!(plan.bitpack_word_count(), 2);

            let nodes = PatId(100);
            let loop_i = PatId(101);
            let names = [
                Name::of("col_a"),
                Name::of("col_b"),
                Name::of("flag_0"),
                Name::of("flag_1"),
                Name::of("flag_2"),
                Name::of("flag_3"),
                Name::of("flag_4"),
                Name::of("flag_5"),
                Name::of("flag_6"),
                Name::of("flag_7"),
                Name::of("flag_8"),
            ];
            let nodes_len = env.register_soa_plan(nodes, &plan, &names)?;

            // Closure-free `for i in nodes.indices()` binds `i: Idx<nodes>` directly in scope!
            let Ok(binding) = env.enter_for_indices(loop_i, IdxIntTy::U32, nodes) else {
                panic!("for i in nodes.indices() must bind PathDepIdx");
            };
            assert_eq!(binding.idx, PathDepIdx::new(nodes.0, nodes_len));
            assert!(binding.idx.proves_len(nodes_len));

            // 1. Simultaneous `nodes.col_a[i]` (read) and `&mut nodes.col_b[i]` (write) -> InBoundsProof!
            let acc_a = SoaColumnAccess {
                expr: ExprId(100),
                field_id: 0,
                field_name: Name::of("col_a"),
                index_local: loop_i,
                is_mut: false,
            };
            let acc_b = SoaColumnAccess {
                expr: ExprId(101),
                field_id: 1,
                field_name: Name::of("col_b"),
                index_local: loop_i,
                is_mut: true,
            };
            let Ok(proof) = SoaSplitBorrowCheck::check_pair(env, &plan, nodes, acc_a, acc_b) else {
                panic!("disjoint direct columns with Idx<nodes> must produce InBoundsProof");
            };
            assert_eq!(proof.col_a.origin, RefinementOrigin::ForIndices);
            assert_eq!(proof.col_b.origin, RefinementOrigin::ForIndices);
            assert_eq!(proof.col_a.proven_len, nodes_len);
            assert_eq!(proof.col_b.proven_len, nodes_len);

            // 2. Simultaneous `&mut nodes.flag_0[i]` and `&mut nodes.flag_1[i]` (SAME bitpack word_col!) -> REJECTED!
            let acc_flag0_mut = SoaColumnAccess {
                expr: ExprId(102),
                field_id: 2,
                field_name: Name::of("flag_0"),
                index_local: loop_i,
                is_mut: true,
            };
            let acc_flag1_mut = SoaColumnAccess {
                expr: ExprId(103),
                field_id: 3,
                field_name: Name::of("flag_1"),
                index_local: loop_i,
                is_mut: true,
            };
            assert_eq!(
                SoaSplitBorrowCheck::check_pair(env, &plan, nodes, acc_flag0_mut, acc_flag1_mut),
                Err(SoaSplitBorrowError::SharedBitPackWordConflict {
                    field_a: 2,
                    field_b: 3,
                    word_col: 2,
                })
            );

            // 3. Simultaneous immutable reads of `flag_0` and `flag_1` (SAME bitpack word_col) -> ALLOWED!
            let acc_flag0_ro = SoaColumnAccess { is_mut: false, ..acc_flag0_mut };
            let acc_flag1_ro = SoaColumnAccess { is_mut: false, ..acc_flag1_mut };
            assert!(
                SoaSplitBorrowCheck::check_pair(env, &plan, nodes, acc_flag0_ro, acc_flag1_ro)
                    .is_ok()
            );

            // 4. Simultaneous `&mut nodes.flag_0[i]` (word_col 2) and `&mut nodes.flag_8[i]` (word_col 3) -> ALLOWED!
            let acc_flag8_mut = SoaColumnAccess {
                expr: ExprId(104),
                field_id: 10,
                field_name: Name::of("flag_8"),
                index_local: loop_i,
                is_mut: true,
            };
            assert!(
                SoaSplitBorrowCheck::check_pair(env, &plan, nodes, acc_flag0_mut, acc_flag8_mut)
                    .is_ok()
            );

            // 5. Multi-way `check_many`: `&nodes.col_a[i]` + `&mut nodes.col_b[i]` + `&mut nodes.flag_0[i]` + `&mut nodes.flag_8[i]`!
            let result = SoaSplitBorrowCheck::check_many(
                env,
                &plan,
                nodes,
                &[acc_a, acc_b, acc_flag0_mut, acc_flag8_mut],
            );
            let Ok(many) = result else {
                panic!("4-way disjoint split borrow with Idx<nodes> must succeed");
            };
            let many = crate::zir::Guarded::new(many, a);
            assert_eq!(many.len(), 4);

            // 6. Same-field mutable conflict is detected.
            assert_eq!(
                SoaSplitBorrowCheck::check_pair(env, &plan, nodes, acc_b, acc_b),
                Err(SoaSplitBorrowError::SameFieldConflict { field_id: 1 })
            );

            // 7. Exiting `for i in nodes.indices()` removes `i`'s refinement immediately.
            env.exit_for_indices(binding);
            assert_eq!(
                SoaSplitBorrowCheck::check_pair(env, &plan, nodes, acc_a, acc_b),
                Err(SoaSplitBorrowError::Bounds(BoundsCheckRejected::UnguardedIndex {
                    index_local: loop_i,
                    target: ContainerRef::SoaField { soa: nodes, field: Name::of("col_a") },
                    target_len: nodes_len,
                }))
            );
        }
        Ok(())
    }

    /// Helper defining `Soa<Row20>` with 20 fields (>12 old macro cap),
    /// 9 `bool`s (`b0..=b8` -> 2 bit-pack byte columns), and 2 ZSTs (`z0: ()`, `z1: MarkerZst`),
    /// plus `Index`/`len`/`push` stubs for full `blaze_typeck::check` integration tests.
    fn setup_row20_soa_world() -> (
        crate::fixture::Fx,
        crate::ids::ItemKey,
        crate::portable::PTy,
        crate::portable::PTy,
        crate::portable::PTy,
    ) {
        use crate::fixture::Fx;
        use crate::ids::{LangItem, Mutbl, UintTy as TcUintTy};
        use crate::portable::PNode;

        let mut world = Fx::new();
        // Built through `&mut Fx`: on `Fx` itself, `fx.adt(..)` would pick `World::adt` (`&self`).
        let fx = &mut world;
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(LangItem::Sized, sized);
        let u8_ = fx.ty(PNode::Uint(TcUintTy::U8));
        let u16_ = fx.ty(PNode::Uint(TcUintTy::U16));
        let u32_ = fx.u32();
        let u64_ = fx.ty(PNode::Uint(TcUintTy::U64));
        let u128_ = fx.ty(PNode::Uint(TcUintTy::U128));
        let usize_ = fx.ty(PNode::Uint(TcUintTy::Usize));
        let bool_ = fx.ty(PNode::Bool);
        let unit = fx.unit();

        let zst_k = fx.strukt("MarkerZst", 0, &[]);
        let zst_ty = fx.adt(zst_k, &[]);

        // 20-field row struct (> 12 old macro cap): 2 u128, 3 u64, 2 u32, 1 u16, 1 u8, 9 bools, 2 ZSTs.
        let row20_k = fx.strukt(
            "Row20",
            0,
            &[
                ("col_a", u32_),
                ("col_b", u64_),
                ("big_0", u128_),
                ("big_1", u128_),
                ("val_64_0", u64_),
                ("val_64_1", u64_),
                ("val_32", u32_),
                ("val_16", u16_),
                ("val_8", u8_),
                ("b0", bool_),
                ("b1", bool_),
                ("b2", bool_),
                ("b3", bool_),
                ("b4", bool_),
                ("b5", bool_),
                ("b6", bool_),
                ("b7", bool_),
                ("b8", bool_),
                ("z0", unit),
                ("z1", zst_ty),
            ],
        );
        let row20_ty = fx.adt(row20_k, &[]);

        let soa_k = fx.strukt("Soa", 1, &[]);
        fx.lang(LangItem::Soa, soa_k);
        let soa_row20 = fx.adt(soa_k, &[row20_ty]);
        let ref_mut_soa = fx.r(Mutbl::Mut, soa_row20);

        // Inherent `len(&self) -> usize` and `push(&mut self)` on `Soa<T>`.
        let p0 = fx.param(0);
        let self_soa = fx.adt(soa_k, &[p0]);
        let self_ref = fx.r(Mutbl::Not, self_soa);
        let self_mut = fx.r(Mutbl::Mut, self_soa);
        let imp = fx.imp("impl<T> Soa<T>", 1, self_soa, None, &[], Default::default());
        fx.impl_fn(imp, "len", true, &[self_ref], usize_);
        fx.impl_fn(imp, "push", true, &[self_mut], unit);

        // `slice::len(&self) -> usize` for `[u32]`.
        let slice_u32 = fx.ty(PNode::Slice(u32_));
        let ref_slice_u32 = fx.r(Mutbl::Not, slice_u32);
        let slice_imp = fx.imp("impl [u32]", 0, slice_u32, None, &[], Default::default());
        fx.impl_fn(slice_imp, "len", true, &[ref_slice_u32], usize_);

        // `Range<T>` lang item for `.indices()`.
        let range_k = fx.strukt("Range", 1, &[("start", p0), ("end", p0)]);
        fx.lang(LangItem::Range, range_k);

        (world, row20_k, ref_mut_soa, ref_slice_u32, usize_)
    }

    #[test]
    fn typeck_soa_row20_for_indices_elides_cross_column_and_round_trips_checked_record() {
        use crate::body::Expr;
        use crate::checked_record::{decode, encode};
        use crate::fixture::Bb;
        use crate::ids::Mutbl;
        use crate::infer::InferCtx;
        use crate::world::Needs;
        use crate::{Outcome, check};

        let (mut fx, _row20_k, ref_mut_soa, _ref_slice_u32, usize_) = setup_row20_soa_world();
        let unit = fx.unit();
        let owner = fx.func("update_row20", 0, &[ref_mut_soa, usize_], unit, Default::default());
        fx.finish();

        let mut b = Bb::new();
        let nodes = b.param("nodes");
        let loop_i = b.param("i");

        // Inside `for i in nodes.indices()`:
        //   let _ = nodes.indices();
        //   let a_val = nodes.col_a()[i];
        //   let b_ref = &mut nodes.col_b_mut()[i];
        //   let col_slice = nodes.col_a();
        //   let s_val = col_slice[i];
        let n1 = b.local(nodes);
        let indices_call = b.method(n1, "indices", &[]);
        let s0 = b.semi(indices_call);

        let n2 = b.local(nodes);
        let col_a_call = b.method(n2, "col_a", &[]);
        let i1 = b.local(loop_i);
        let idx_a = b.index(col_a_call, i1);
        let a_val = b.bind("a_val");
        let s1 = b.let_(a_val, None, idx_a);

        let n3 = b.local(nodes);
        let col_b_call = b.method(n3, "col_b_mut", &[]);
        let i2 = b.local(loop_i);
        let idx_b = b.index(col_b_call, i2);
        let b_mut_ref = b.borrow(Mutbl::Mut, idx_b);
        let b_ref = b.bind("b_ref");
        let s2 = b.let_(b_ref, None, b_mut_ref);

        let n4 = b.local(nodes);
        let col_a_slice_call = b.method(n4, "col_a", &[]);
        let col_slice = b.bind("col_slice");
        let s3 = b.let_(col_slice, None, col_a_slice_call);
        let cs = b.local(col_slice);
        let i3 = b.local(loop_i);
        let idx_slice = b.index(cs, i3);
        let s4 = b.semi(idx_slice);

        let loop_body = b.block(&[s0, s1, s2, s3, s4], None);
        let lp = b.e(Expr::Loop { body: loop_body });
        b.mark_for_indices(lp, loop_i, nodes);
        let s_lp = b.semi(lp);
        let root = b.block(&[s_lp], None);

        let h = blaze_own::testing::heap();
        let alloc = h.alloc();
        let mut cx = InferCtx::new_in(alloc);
        let checked = match check(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
            Err(e) => panic!("check failed: {e:?}"),
        };

        assert!(checked.diags.is_empty(), "expected 0 diags, got {:?}", checked.diags);
        assert!(checked.is_bounds_elided(idx_a), "nodes.col_a()[i] must elide bounds check");
        assert!(checked.is_bounds_elided(idx_b), "&mut nodes.col_b_mut()[i] must elide bounds check");
        assert!(checked.is_bounds_elided(idx_slice), "derived slice col_slice[i] must elide bounds check");
        assert_eq!(checked.bounds_elided.len(), 3);

        // Round-trip `Checked::bounds_elided` through `checked_record` (`bzchkd09`)!
        let bytes = encode(&checked, alloc).expect("encode clean Checked");
        let decoded = decode(&bytes, alloc).expect("decode bzchkd09 record");
        assert_eq!(decoded.bounds_elided, checked.bounds_elided);
        assert!(decoded.is_bounds_elided(idx_a));
        assert!(decoded.is_bounds_elided(idx_b));
        assert!(decoded.is_bounds_elided(idx_slice));
    }

    #[test]
    fn typeck_soa_split_borrow_rejects_same_bitpack_word_and_accepts_distinct_word() {
        use crate::diag::DiagCode;
        use crate::fixture::Bb;
        use crate::infer::InferCtx;
        use crate::world::Needs;
        use crate::{Outcome, check};

        let (mut fx, _row20_k, ref_mut_soa, _ref_slice_u32, _usize_) = setup_row20_soa_world();
        let unit = fx.unit();
        let owner_conflict = fx.func("same_word_conflict", 0, &[ref_mut_soa], unit, Default::default());
        let owner_distinct = fx.func("distinct_word_ok", 0, &[ref_mut_soa], unit, Default::default());
        let owner_shared = fx.func("same_word_shared_ok", 0, &[ref_mut_soa], unit, Default::default());
        fx.finish();

        let h = blaze_own::testing::heap();
        let alloc = h.alloc();

        // 1. REJECTED: `let a = nodes.b0_mut(); let b = nodes.b7_mut();` (both in byte word_col 0!)
        {
            let mut b = Bb::new();
            let nodes = b.param("nodes");
            let n1 = b.local(nodes);
            let b0 = b.method(n1, "b0_mut", &[]);
            let p0 = b.bind("p0");
            let s0 = b.let_(p0, None, b0);
            let n2 = b.local(nodes);
            let b7 = b.method(n2, "b7_mut", &[]);
            let p7 = b.bind("p7");
            let s1 = b.let_(p7, None, b7);
            let root = b.block(&[s0, s1], None);
            let mut cx = InferCtx::new_in(alloc);
            let checked = match check(&b.view(owner_conflict, root), &fx, &mut cx, &Needs::new_in(alloc), alloc) {
                Ok(Outcome::Done(c)) => c,
                Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
                Err(e) => panic!("check failed: {e:?}"),
            };
            assert!(
                checked.diags.iter().any(|d| d.code == DiagCode::SoaSplitBorrowConflict),
                "expected DiagCode::SoaSplitBorrowConflict for b0_mut + b7_mut in same bit-pack word, got {:?}",
                checked.diags
            );
        }

        // 2. ACCEPTED: `let a = nodes.b0_mut(); let b = nodes.b8_mut();` (word_col 0 vs word_col 1!)
        {
            let mut b = Bb::new();
            let nodes = b.param("nodes");
            let n1 = b.local(nodes);
            let b0 = b.method(n1, "b0_mut", &[]);
            let p0 = b.bind("p0");
            let s0 = b.let_(p0, None, b0);
            let n2 = b.local(nodes);
            let b8 = b.method(n2, "b8_mut", &[]);
            let p8 = b.bind("p8");
            let s1 = b.let_(p8, None, b8);
            let root = b.block(&[s0, s1], None);
            let mut cx = InferCtx::new_in(alloc);
            let checked = match check(&b.view(owner_distinct, root), &fx, &mut cx, &Needs::new_in(alloc), alloc) {
                Ok(Outcome::Done(c)) => c,
                Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
                Err(e) => panic!("check failed: {e:?}"),
            };
            assert!(
                checked.diags.is_empty(),
                "distinct bit-pack words b0_mut + b8_mut must be accepted, got {:?}",
                checked.diags
            );
        }

        // 3. ACCEPTED: `let a = nodes.b0(); let b = nodes.b7();` (concurrent immutable reads in same word!)
        {
            let mut b = Bb::new();
            let nodes = b.param("nodes");
            let n1 = b.local(nodes);
            let b0 = b.method(n1, "b0", &[]);
            let p0 = b.bind("p0");
            let s0 = b.let_(p0, None, b0);
            let n2 = b.local(nodes);
            let b7 = b.method(n2, "b7", &[]);
            let p7 = b.bind("p7");
            let s1 = b.let_(p7, None, b7);
            let root = b.block(&[s0, s1], None);
            let mut cx = InferCtx::new_in(alloc);
            let checked = match check(&b.view(owner_shared, root), &fx, &mut cx, &Needs::new_in(alloc), alloc) {
                Ok(Outcome::Done(c)) => c,
                Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
                Err(e) => panic!("check failed: {e:?}"),
            };
            assert!(
                checked.diags.is_empty(),
                "concurrent immutable reads b0 + b7 must be accepted, got {:?}",
                checked.diags
            );
        }
    }

    #[test]
    fn typeck_soa_rejects_other_vec_post_push_and_reassigned_idx_and_narrows_if_guards() {
        use crate::body::{BinOp, Expr, IntSuffix};
        use crate::fixture::Bb;
        use crate::ids::UintTy as TcUintTy;
        use crate::infer::InferCtx;
        use crate::world::Needs;
        use crate::{Outcome, check};

        let (mut fx, _row20_k, ref_mut_soa, ref_slice_u32, usize_) = setup_row20_soa_world();
        let unit = fx.unit();
        let owner = fx.func(
            "reject_stale_and_other",
            0,
            &[ref_mut_soa, ref_slice_u32, usize_, usize_],
            unit,
            Default::default(),
        );
        fx.finish();

        let mut b = Bb::new();
        let nodes = b.param("nodes");
        let other_vec = b.param("other_vec");
        let loop_i = b.param("i");
        let guarded_j = b.param_mut("j");

        // Inside `for i in nodes.indices()`:
        //   nodes.col_a()[i];        -> ELIDED
        //   other_vec[i];            -> NOT elided (different container!)
        //   nodes.push();            -> invalidates `nodes`'s SymLen
        //   nodes.col_a()[i];        -> NOT elided (stale after push!)
        let n1 = b.local(nodes);
        let c1 = b.method(n1, "col_a", &[]);
        let i1 = b.local(loop_i);
        let idx_ok = b.index(c1, i1);

        let o1 = b.local(other_vec);
        let i2 = b.local(loop_i);
        let idx_other = b.index(o1, i2);

        let n_push = b.local(nodes);
        let push_call = b.method(n_push, "push", &[]);

        let n2 = b.local(nodes);
        let c2 = b.method(n2, "col_a", &[]);
        let i3 = b.local(loop_i);
        let idx_after_push = b.index(c2, i3);

        let s_ok = b.semi(idx_ok);
        let s_other = b.semi(idx_other);
        let s_push = b.semi(push_call);
        let s_after = b.semi(idx_after_push);
        let loop_body = b.block(&[s_ok, s_other, s_push, s_after], None);
        let lp = b.e(Expr::Loop { body: loop_body });
        b.mark_for_indices(lp, loop_i, nodes);

        // `if j < other_vec.len() { other_vec[j]; j = 0usize; other_vec[j]; } else { other_vec[j]; }`
        let j_lhs = b.local(guarded_j);
        let ov_len_recv = b.local(other_vec);
        let ov_len = b.method(ov_len_recv, "len", &[]);
        let cond = b.bin(BinOp::Lt, j_lhs, ov_len);

        let ov_then_1 = b.local(other_vec);
        let j_then_1 = b.local(guarded_j);
        let idx_if_ok = b.index(ov_then_1, j_then_1);

        let j_assign_lhs = b.local(guarded_j);
        let zero = b.int(Some(IntSuffix::Uint(TcUintTy::Usize)));
        let reassign = b.e(Expr::Assign { lhs: j_assign_lhs, rhs: zero });

        let ov_then_2 = b.local(other_vec);
        let j_then_2 = b.local(guarded_j);
        let idx_after_reassign = b.index(ov_then_2, j_then_2);
        let s_if_ok = b.semi(idx_if_ok);
        let s_reassign = b.semi(reassign);
        let s_after_reassign = b.semi(idx_after_reassign);
        let then_blk = b.block(&[s_if_ok, s_reassign, s_after_reassign], None);

        let ov_else = b.local(other_vec);
        let j_else = b.local(guarded_j);
        let idx_in_else = b.index(ov_else, j_else);
        let s_in_else = b.semi(idx_in_else);
        let else_blk = b.block(&[s_in_else], None);

        let if_expr = b.if_(cond, then_blk, Some(else_blk));
        let s_lp = b.semi(lp);
        let s_if = b.semi(if_expr);
        let root = b.block(&[s_lp, s_if], None);

        let h = blaze_own::testing::heap();
        let alloc = h.alloc();
        let mut cx = InferCtx::new_in(alloc);
        let checked = match check(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
            Err(e) => panic!("check failed: {e:?}"),
        };

        assert!(checked.diags.is_empty(), "expected 0 diags, got {:?}", checked.diags);
        assert!(checked.is_bounds_elided(idx_ok), "nodes.col_a()[i] before push must elide");
        assert!(!checked.is_bounds_elided(idx_other), "other_vec[i] must NOT elide bounds check");
        assert!(!checked.is_bounds_elided(idx_after_push), "nodes.col_a()[i] after push must NOT elide");
        assert!(checked.is_bounds_elided(idx_if_ok), "other_vec[j] inside `if j < other_vec.len()` must elide");
        assert!(!checked.is_bounds_elided(idx_after_reassign), "other_vec[j] after `j = 0` must NOT elide");
        assert!(!checked.is_bounds_elided(idx_in_else), "other_vec[j] inside `else` must NOT elide");
    }

    #[test]
    fn typeck_len_refined_idx_pat_ty_accepted_in_builtin_index_and_signed_if_range_narrows() {
        use crate::body::{BinOp, IntSuffix};
        use crate::fixture::Bb;
        use crate::ids::UintTy as TcUintTy;
        use crate::infer::InferCtx;
        use crate::portable::PNode;
        use crate::world::Needs;
        use crate::{Outcome, check};

        let (mut fx, _row20_k, _ref_mut_soa, ref_slice_u32, usize_) = setup_row20_soa_world();
        let unit = fx.unit();
        let u32_ = fx.u32();
        // Build `usize is 0..len#0` (`PNode::Pat(usize, [ConstValue { ty: u32, bits: 0 }])`) in fx's table.
        let sym0 = fx.ty(PNode::ConstValue { ty: u32_, bits: 0 });
        let sym0_list = fx.t.intern_list(&[sym0]).expect("sym0 list");
        let refined_usize = fx.ty(PNode::Pat(usize_, sym0_list));

        let owner = fx.func(
            "refined_and_signed",
            0,
            &[ref_slice_u32, refined_usize, usize_],
            unit,
            Default::default(),
        );
        fx.finish();

        let mut b = Bb::new();
        let slice_p = b.param("s"); // registered first -> SymLen(0)!
        let ridx_p = b.param("ridx"); // typed `usize is 0..len#0`!
        let sidx_p = b.param("sidx");

        // 1. Direct indexing with `ridx: usize is 0..len#0` (`TyView::Pat` in `builtin_index`!)
        let s1 = b.local(slice_p);
        let r1 = b.local(ridx_p);
        let idx_pat = b.index(s1, r1);

        // 2. `if 0usize <= sidx && sidx < s.len() { s[sidx]; }` -> narrows via `narrow_range_from_zero`!
        let zero = b.int(Some(IntSuffix::Uint(TcUintTy::Usize)));
        let sidx_ge = b.local(sidx_p);
        let c_ge = b.bin(BinOp::Le, zero, sidx_ge);
        let sidx_lt = b.local(sidx_p);
        let s_len_r = b.local(slice_p);
        let s_len = b.method(s_len_r, "len", &[]);
        let c_lt = b.bin(BinOp::Lt, sidx_lt, s_len);
        let cond_both = b.bin(BinOp::And, c_ge, c_lt);
        let s_then = b.local(slice_p);
        let idx_then = b.local(sidx_p);
        let idx_range_guarded = b.index(s_then, idx_then);
        let s_range_guarded = b.semi(idx_range_guarded);
        let then_blk = b.block(&[s_range_guarded], None);
        let if_range = b.if_(cond_both, then_blk, None);

        let s2 = b.local(slice_p);
        let i_ung = b.local(sidx_p);
        let idx_unguarded = b.index(s2, i_ung);

        let s_pat = b.semi(idx_pat);
        let s_if_range = b.semi(if_range);
        let s_unguarded = b.semi(idx_unguarded);
        let root = b.block(&[s_pat, s_if_range, s_unguarded], None);

        let h = blaze_own::testing::heap();
        let alloc = h.alloc();
        let mut cx = InferCtx::new_in(alloc);
        let checked = match check(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
            Err(e) => panic!("check failed: {e:?}"),
        };

        assert!(checked.diags.is_empty(), "expected 0 diags, got {:?}", checked.diags);
        assert!(checked.is_bounds_elided(idx_pat), "LenRefinedIdx (`TyView::Pat`) must be accepted in builtin_index and elide bounds check");
        assert!(checked.is_bounds_elided(idx_range_guarded), "`if 0 <= idx && idx < s.len()` must narrow via narrow_range_from_zero and elide bounds check");
        assert!(!checked.is_bounds_elided(idx_unguarded), "unguarded index after `if` must NOT elide bounds check");
    }

    #[test]
    fn typeck_blaze_soa_attr_struct_and_record_plan_bitpack_and_bounds_elision() {
        use crate::body::BinOp;
        use crate::fixture::{Bb, Fx};
        use crate::ids::{FloatTy as TcFloatTy, RecordSchema, UintTy as TcUintTy};
        use crate::infer::InferCtx;
        use crate::portable::PNode;
        use crate::world::{Needs, TypeAttrs};
        use crate::{Outcome, check};

        let mut world = Fx::new();
        let fx = &mut world;
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(LangItem::Sized, sized);
        let f32_ = fx.ty(PNode::Float(TcFloatTy::F32));
        let bool_ = fx.ty(PNode::Bool);
        let usize_ = fx.ty(PNode::Uint(TcUintTy::Usize));
        let unit = fx.unit();

        // `#[blaze::soa] struct Particles { x: f32, y: f32, alive: bool, visible: bool }`
        // — directly annotated with `TypeAttrs::SOA` (no wrapper `Soa<T>` needed!).
        let particles_k = fx.strukt(
            "Particles",
            0,
            &[("x", f32_), ("y", f32_), ("alive", bool_), ("visible", bool_)],
        );
        fx.set_attrs(particles_k, TypeAttrs(TypeAttrs::SOA));
        let particles_ty = fx.adt(particles_k, &[]);
        let ref_mut_particles = fx.r(Mutbl::Mut, particles_ty);

        // Also test `Soa<{ active: bool, x: f32, y: f32 }>` (structural record backed by same
        // `SoaLayoutPlan` + `SoaLenEnv`!).
        let soa_wrapper = fx.strukt("Soa", 1, &[]);
        fx.lang(LangItem::Soa, soa_wrapper);
        let rec_schema = RecordSchema(9001);
        let rec_names = [Name::of("active"), Name::of("x"), Name::of("y")];
        fx.t.register_record_schema(rec_schema, &rec_names).expect("register record schema");
        let rec_tys = fx.t.intern_list(&[bool_, f32_, f32_]).expect("rec tys");
        let rec_ty = fx.ty(PNode::Record(rec_schema, rec_tys));
        let soa_rec_ty = fx.adt(soa_wrapper, &[rec_ty]);
        let ref_mut_soa_rec = fx.r(Mutbl::Mut, soa_rec_ty);

        // Case 1: Clean split borrow & bounds-check elision on BOTH `#[blaze::soa] Particles` AND
        // `Soa<{ active: bool, x: f32, y: f32 }>`:
        //   let xs = particles.x_mut();
        //   let ys = particles.y_mut();  // disjoint direct columns -> OK!
        //   if i < particles.len() {
        //       xs[i];                   // elides bounds check!
        //       ys[i];                   // elides bounds check!
        //   }
        //   let rx = rec_soa.x();
        //   let ract = rec_soa.active_mut(); // disjoint direct + bitpack -> OK!
        //   if j < rec_soa.len() {
        //       rx[j];                   // elides bounds check!
        //       ract[j];                 // elides bounds check!
        //   }
        let ok_fn = fx.func(
            "soa_attr_and_record_ok",
            0,
            &[ref_mut_particles, usize_, ref_mut_soa_rec, usize_],
            unit,
            Default::default(),
        );

        // Case 2: Simultaneous `&mut` borrow of `alive` and `visible` on `#[blaze::soa] Particles`
        // MUST be rejected with `DiagCode::SoaSplitBorrowConflict` because `SoaLayoutPlan` packs
        // both `bool` fields into the SAME `BitPackWord`!
        let bad_fn = fx.func(
            "soa_attr_bool_bitpack_conflict",
            0,
            &[ref_mut_particles],
            unit,
            Default::default(),
        );
        fx.finish();

        // Check Case 1
        let mut b = Bb::new();
        let p_param = b.param("particles");
        let i_param = b.param("i");
        let r_param = b.param("rec_soa");
        let j_param = b.param("j");

        let p_r1 = b.local(p_param);
        let xs_call = b.method(p_r1, "x_mut", &[]);
        let xs_pat = b.bind("xs");
        let s_xs = b.let_(xs_pat, None, xs_call);

        let p_r2 = b.local(p_param);
        let ys_call = b.method(p_r2, "y_mut", &[]);
        let ys_pat = b.bind("ys");
        let s_ys = b.let_(ys_pat, None, ys_call);

        let i_lt = b.local(i_param);
        let p_rlen = b.local(p_param);
        let p_len = b.method(p_rlen, "len", &[]);
        let cond_p = b.bin(BinOp::Lt, i_lt, p_len);
        let xs_l = b.local(xs_pat);
        let i_1 = b.local(i_param);
        let idx_xs = b.index(xs_l, i_1);
        let ys_l = b.local(ys_pat);
        let i_2 = b.local(i_param);
        let idx_ys = b.index(ys_l, i_2);
        let s_idx_xs = b.semi(idx_xs);
        let s_idx_ys = b.semi(idx_ys);
        let then_p = b.block(&[s_idx_xs, s_idx_ys], None);
        let if_p = b.if_(cond_p, then_p, None);
        let s_if_p = b.semi(if_p);

        let r_r1 = b.local(r_param);
        let rx_call = b.method(r_r1, "x", &[]);
        let rx_pat = b.bind("rx");
        let s_rx = b.let_(rx_pat, None, rx_call);

        let r_r2 = b.local(r_param);
        let ract_call = b.method(r_r2, "active_mut", &[]);
        let ract_pat = b.bind("ract");
        let s_ract = b.let_(ract_pat, None, ract_call);

        let j_lt = b.local(j_param);
        let r_rlen = b.local(r_param);
        let r_len = b.method(r_rlen, "len", &[]);
        let cond_r = b.bin(BinOp::Lt, j_lt, r_len);
        let rx_l = b.local(rx_pat);
        let j_1 = b.local(j_param);
        let idx_rx = b.index(rx_l, j_1);
        let ract_l = b.local(ract_pat);
        let j_2 = b.local(j_param);
        let idx_ract = b.index(ract_l, j_2);
        let s_idx_rx = b.semi(idx_rx);
        let s_idx_ract = b.semi(idx_ract);
        let then_r = b.block(&[s_idx_rx, s_idx_ract], None);
        let if_r = b.if_(cond_r, then_r, None);
        let s_if_r = b.semi(if_r);

        let root_ok = b.block(&[s_xs, s_ys, s_if_p, s_rx, s_ract, s_if_r], None);

        let h = blaze_own::testing::heap();
        let alloc = h.alloc();
        let mut cx = InferCtx::new_in(alloc);
        let checked_ok = match check(&b.view(ok_fn, root_ok), &world, &mut cx, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
            Err(e) => panic!("check ok failed: {e:?}"),
        };
        assert!(checked_ok.diags.is_empty(), "expected 0 diags, got {:?}", checked_ok.diags);
        assert!(checked_ok.is_bounds_elided(idx_xs), "#[blaze::soa] particles.x_mut()[i] must elide bounds check");
        assert!(checked_ok.is_bounds_elided(idx_ys), "#[blaze::soa] particles.y_mut()[i] must elide bounds check");
        assert!(checked_ok.is_bounds_elided(idx_rx), "Soa<Record> rec_soa.x()[j] must elide bounds check");
        assert!(checked_ok.is_bounds_elided(idx_ract), "Soa<Record> rec_soa.active_mut()[j] must elide bounds check");

        // Check Case 2: simultaneous mutable borrow of two bit-packed `bool` columns on `#[blaze::soa]`
        let mut b2 = Bb::new();
        let p2 = b2.param("particles");
        let p2_r1 = b2.local(p2);
        let alive_call = b2.method(p2_r1, "alive_mut", &[]);
        let alive_pat = b2.bind("alive");
        let s_alive = b2.let_(alive_pat, None, alive_call);
        let p2_r2 = b2.local(p2);
        let vis_call = b2.method(p2_r2, "visible_mut", &[]);
        let vis_pat = b2.bind("vis");
        let s_vis = b2.let_(vis_pat, None, vis_call);
        let root_bad = b2.block(&[s_alive, s_vis], None);

        let mut cx2 = InferCtx::new_in(alloc);
        let checked_bad = match check(&b2.view(bad_fn, root_bad), &world, &mut cx2, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
            Err(e) => panic!("check bad failed: {e:?}"),
        };
        assert!(
            checked_bad.diags.iter().any(|d| d.code == DiagCode::SoaSplitBorrowConflict),
            "expected SoaSplitBorrowConflict for simultaneous alive_mut + visible_mut on #[blaze::soa], got {:?}",
            checked_bad.diags
        );
    }

    #[test]
    fn flux_trait_index_refinement_discharges_slice_vec_array_and_soa_and_rejects_oob() -> Result<(), CheckError> {
        let h = heap();
        let a = h.alloc();
        let mut owner = crate::zir::Guarded::new(SoaLenEnv::new(), a);
        let env = owner.value_mut();
        with alloc = a {
            let mut tys = blaze_ty::Tys::with_capacity_in(64, a);

            let index_def = tys.def(crate::infer::item_key(100));
            let index_mut_def = tys.def(crate::infer::item_key(101));
            let vec_def = tys.def(crate::infer::item_key(200));
            let soa_def = tys.def(crate::infer::item_key(201));
            let vec_bty = tys.adt(vec_def, blaze_ty::List::EMPTY);
            let soa_row_bty = tys.adt(soa_def, blaze_ty::List::EMPTY);
            let u32_bty = Ty::uint(UintTy::U32);
            let u64_bty = Ty::uint(UintTy::U64);
            let i32_bty = Ty::int(IntTy::I32);
            let usize_bty = Ty::uint(UintTy::Usize);
            let slice_bty = tys.slice(u32_bty);
            let arr16_bty = tys.array_n(u32_bty, 16);

            let slice_ref = ContainerRef::Local(PatId(50));
            let arr_ref = ContainerRef::Local(PatId(51));
            let vec_ref = ContainerRef::Local(PatId(52));
            let soa_pat = PatId(53);
            let slice_len = env.register_container(slice_ref)?;
            let arr_len = env.register_container(arr_ref)?;
            let vec_len = env.register_container(vec_ref)?;
            let soa_len = env.register_soa(soa_pat, &[Name::of("pos"), Name::of("vel")])?;
            assert_eq!(env.set_exact_len(arr_ref, 16), Some(arr_len));
            assert_eq!(env.set_min_len(vec_ref, 8), Some(vec_len));
            assert_eq!(env.set_min_len(ContainerRef::Local(soa_pat), 4), Some(soa_len));

            // 1. Slice `&[u32]` with symbolic `LenRefinedIdx`.
            let slice_contract = TraitIndexRefinement::index(
                AssocRefinement::slice(index_def, slice_bty, slice_len),
                u32_bty,
            );
            let slice_idx = LenRefinedIdx::uint(UintTy::Usize, slice_len);
            let Ok(slice_w) = check_trait_index_bounds(
                env,
                ExprId(300),
                slice_ref,
                PatId(60),
                &slice_contract,
                IndexRefinementArg::LenRefined(slice_idx),
            )
            else { panic!("symbolic slice index must discharge") };
            assert_eq!(slice_w.origin, RefinementOrigin::TraitAssocRefinement);
            assert_eq!(slice_w.proven_len, slice_len);

            // 2. Fixed array `[u32; 16]` with in-bounds `IntPatTy` (`0..=15`) vs OOB (`0..=16`).
            let arr_contract = TraitIndexRefinement::index(
                AssocRefinement::array(index_def, arr16_bty, arr_len, 16),
                u32_bty,
            );
            let pat_0_15 =
                IntPatTy::from_ranges(usize_bty, 64, false, &[IntInterval { lo: 0, hi: 15 }], a)
                    .expect("0..=15");
            let pat_0_16 =
                IntPatTy::from_ranges(usize_bty, 64, false, &[IntInterval { lo: 0, hi: 16 }], a)
                    .expect("0..=16");
            let Ok(arr_w) = check_trait_index_bounds(
                env,
                ExprId(301),
                arr_ref,
                PatId(61),
                &arr_contract,
                IndexRefinementArg::IntPat(&pat_0_15),
            )
            else { panic!("0..=15 must discharge against [u32; 16]") };
            assert_eq!(arr_w.proven_len, arr_len);
            assert!(
                check_trait_index_bounds(
                    env,
                    ExprId(302),
                    arr_ref,
                    PatId(62),
                    &arr_contract,
                    IndexRefinementArg::IntPat(&pat_0_16),
                ) == Err(IndexProofError::Bounds(IndexBoundError::StaticUpperOutOfBounds { max_value: 16, known_min_len: 16 }))
            );

            // 3. `Vec<u32>` with `min_len == 8`: `0..=7` discharges; `0..=8` and `-1..=3` rejected.
            let vec_contract = TraitIndexRefinement::index_mut(
                AssocRefinement::vec(index_mut_def, vec_bty, vec_len).with_min_len(env.min_len_of(vec_ref)),
                u32_bty,
            );
            let pat_0_7 =
                IntPatTy::from_ranges(usize_bty, 64, false, &[IntInterval { lo: 0, hi: 7 }], a)
                    .expect("0..=7");
            let pat_0_8 =
                IntPatTy::from_ranges(usize_bty, 64, false, &[IntInterval { lo: 0, hi: 8 }], a)
                    .expect("0..=8");
            let pat_neg =
                IntPatTy::from_ranges(i32_bty, 32, true, &[IntInterval { lo: -1, hi: 3 }], a)
                    .expect("-1..=3");
            let Ok(vec_w) = check_trait_index_bounds(
                env,
                ExprId(303),
                vec_ref,
                PatId(63),
                &vec_contract,
                IndexRefinementArg::IntPat(&pat_0_7),
            )
            else { panic!("0..=7 must discharge against Vec with min_len 8") };
            assert_eq!(vec_w.proven_len, vec_len);
            assert!(
                check_trait_index_bounds(
                    env,
                    ExprId(304),
                    vec_ref,
                    PatId(64),
                    &vec_contract,
                    IndexRefinementArg::IntPat(&pat_0_8),
                ) == Err(IndexProofError::Bounds(IndexBoundError::StaticUpperOutOfBounds { max_value: 8, known_min_len: 8 }))
            );
            assert!(
                check_trait_index_bounds(
                    env,
                    ExprId(305),
                    vec_ref,
                    PatId(65),
                    &vec_contract,
                    IndexRefinementArg::IntPat(&pat_neg),
                ) == Err(IndexProofError::Bounds(IndexBoundError::NegativeIndex { min_value: -1 }))
            );

            // 4. `Soa<C>` columns via `check_soa_column_trait_bounds` (`discharge_soa_column` + `discharge_soa_column_int_pat`).
            let soa_layout =
                SoaColumnLayout::new(soa_row_bty, soa_len, &[("pos", u32_bty), ("vel", u64_bty)], a)
                    .expect("valid SoaColumnLayout");
            let soa_contract = TraitIndexRefinement::index_mut(
                AssocRefinement::soa(index_mut_def, &soa_layout)
                    .with_min_len(env.min_len_of(ContainerRef::Local(soa_pat))),
                soa_row_bty,
            );
            let soa_sym_idx = soa_layout.index_ty(IdxIntTy::U32);
            let pat_0_3 =
                IntPatTy::from_ranges(u32_bty, 32, false, &[IntInterval { lo: 0, hi: 3 }], a)
                    .expect("0..=3");
            let Ok(pos_w) = check_soa_column_trait_bounds(
                env,
                ExprId(306),
                soa_pat,
                Name::of("pos"),
                PatId(66),
                &soa_contract,
                &soa_layout,
                "pos",
                IndexRefinementArg::LenRefined(soa_sym_idx),
            )
            else { panic!("Soa pos symbolic index must discharge") };
            assert_eq!(pos_w.proven_len, soa_len);
            let Ok(vel_w) = check_soa_column_trait_bounds(
                env,
                ExprId(307),
                soa_pat,
                Name::of("vel"),
                PatId(67),
                &soa_contract,
                &soa_layout,
                "vel",
                IndexRefinementArg::IntPat(&pat_0_3),
            )
            else { panic!("Soa vel 0..=3 must discharge against min_len 4") };
            assert_eq!(vel_w.proven_len, soa_len);

            // Foreign SymLen & OOB IntPatTy against Soa column MUST be rejected.
            assert!(
                check_soa_column_trait_bounds(
                    env,
                    ExprId(308),
                    soa_pat,
                    Name::of("pos"),
                    PatId(68),
                    &soa_contract,
                    &soa_layout,
                    "pos",
                    IndexRefinementArg::LenRefined(slice_idx),
                ) == Err(IndexProofError::Bounds(IndexBoundError::SymbolicLenMismatch { idx_len: slice_len, receiver_len: soa_len }))
            );
            assert!(
                check_soa_column_trait_bounds(
                    env,
                    ExprId(309),
                    soa_pat,
                    Name::of("vel"),
                    PatId(69),
                    &soa_contract,
                    &soa_layout,
                    "vel",
                    IndexRefinementArg::IntPat(&pat_0_7),
                ) == Err(IndexProofError::Bounds(IndexBoundError::StaticUpperOutOfBounds { max_value: 7, known_min_len: 4 }))
            );

            // Exactly 5 discharged proofs recorded in BOTH `witnesses()` and `assume_hints()`.
            assert_eq!(env.witnesses().len(), 5);
            assert_eq!(env.assume_hints().len(), 5);
            assert_eq!(env.assume_hints().get(0).ok_or(CheckError::Limit(Limit::Table))?.0, ExprId(300));
            assert_eq!(env.assume_hints().get(0).ok_or(CheckError::Limit(Limit::Table))?.1.known_max_idx, None);
            assert_eq!(env.assume_hints().get(1).ok_or(CheckError::Limit(Limit::Table))?.0, ExprId(301));
            assert_eq!(env.assume_hints().get(1).ok_or(CheckError::Limit(Limit::Table))?.1.known_max_idx, Some(15));
            assert_eq!(env.assume_hints().get(1).ok_or(CheckError::Limit(Limit::Table))?.1.known_min_len, 16);
            assert_eq!(env.assume_hints().get(2).ok_or(CheckError::Limit(Limit::Table))?.0, ExprId(303));
            assert_eq!(env.assume_hints().get(2).ok_or(CheckError::Limit(Limit::Table))?.1.known_max_idx, Some(7));
            assert_eq!(env.assume_hints().get(2).ok_or(CheckError::Limit(Limit::Table))?.1.known_min_len, 8);
            assert_eq!(env.assume_hints().get(4).ok_or(CheckError::Limit(Limit::Table))?.0, ExprId(307));
            assert_eq!(env.assume_hints().get(4).ok_or(CheckError::Limit(Limit::Table))?.1.known_max_idx, Some(3));
            assert_eq!(env.assume_hints().get(4).ok_or(CheckError::Limit(Limit::Table))?.1.known_min_len, 4);
        }
        Ok(())
    }

    #[test]
    fn typeck_flux_int_pat_ty_and_len_refined_discharge_array_vec_slice_soa_into_bounds_elided() {
        use crate::fixture::Bb;
        use crate::ids::IntTy as TcIntTy;
        use crate::infer::InferCtx;
        use crate::portable::PNode;
        use crate::world::Needs;
        use crate::{Outcome, check};

        let (mut fx, _row20_k, ref_mut_soa, ref_slice_u32, usize_) =
            setup_row20_soa_world();
        let unit = fx.unit();
        let u32_ = fx.u32();
        let i32_ = fx.ty(PNode::Int(TcIntTy::I32));
        let p0 = fx.param(0);
        let p1 = fx.param(1);

        // Register `Index` lang item + impls for `Vec<T>` and `[u32; 16]`.
        let index_tr = fx.tr("Index", 2, Default::default(), &["Output"]);
        fx.lang(LangItem::Index, index_tr);

        let vec_k = fx.strukt("Vec", 1, &[]);
        let vec_t = crate::fixture::Fx::adt(&mut fx, vec_k, &[p0]);
        let vec_u32 = crate::fixture::Fx::adt(&mut fx, vec_k, &[u32_]);
        let vec_imp = fx.imp(
            "impl<T, I> Index<I> for Vec<T>",
            2,
            vec_t,
            Some((index_tr, &[p1])),
            &[("Output", p0)],
            Default::default(),
        );
        fx.unsized_param(vec_imp, 1);

        let len16 = fx.ty(PNode::ConstValue { ty: usize_, bits: 16 });
        let arr_u32_16 = fx.ty(PNode::Array(u32_, len16));
        let arr_imp = fx.imp(
            "impl<I> Index<I> for [u32; 16]",
            1,
            arr_u32_16,
            Some((index_tr, &[p0])),
            &[("Output", u32_)],
            Default::default(),
        );
        fx.unsized_param(arr_imp, 0);

        // Concrete `IntPatTy` pattern types: `usize is 0..=15`, `usize is 0..=16`, `i32 is -1..=3`.
        let c0 = fx.ty(PNode::ConstValue { ty: usize_, bits: 0 });
        let c15 = fx.ty(PNode::ConstValue { ty: usize_, bits: 15 });
        let c16 = fx.ty(PNode::ConstValue { ty: usize_, bits: 16 });
        let list_0_15 = fx.t.intern_list(&[c0, c15]).expect("0..=15 list");
        let list_0_16 = fx.t.intern_list(&[c0, c16]).expect("0..=16 list");
        let pat_0_15 = fx.ty(PNode::Pat(usize_, list_0_15));
        let pat_0_16 = fx.ty(PNode::Pat(usize_, list_0_16));

        let neg1_bits = u128::from_ne_bytes((-1i128).to_ne_bytes());
        let c_neg1 = fx.ty(PNode::ConstValue { ty: i32_, bits: neg1_bits });
        let c3 = fx.ty(PNode::ConstValue { ty: i32_, bits: 3 });
        let list_neg = fx.t.intern_list(&[c_neg1, c3]).expect("-1..=3 list");
        let pat_neg = fx.ty(PNode::Pat(i32_, list_neg));

        // Symbolic `LenRefinedIdx` pattern types matching params 1 (`vec`), 2 (`slice`), 3 (`soa`).
        let sym1 = fx.ty(PNode::ConstValue { ty: u32_, bits: 1 });
        let sym2 = fx.ty(PNode::ConstValue { ty: u32_, bits: 2 });
        let sym3 = fx.ty(PNode::ConstValue { ty: u32_, bits: 3 });
        let sym1_l = fx.t.intern_list(&[sym1]).expect("sym1 list");
        let sym2_l = fx.t.intern_list(&[sym2]).expect("sym2 list");
        let sym3_l = fx.t.intern_list(&[sym3]).expect("sym3 list");
        let vec_len_idx_ty = fx.ty(PNode::Pat(usize_, sym1_l));
        let slice_len_idx_ty = fx.ty(PNode::Pat(usize_, sym2_l));
        let soa_len_idx_ty = fx.ty(PNode::Pat(usize_, sym3_l));

        let owner = fx.func(
            "flux_assoc_refinement_bounds",
            0,
            &[
                arr_u32_16,       // SymLen(0), exact_len = 16
                vec_u32,          // SymLen(1)
                ref_slice_u32,    // SymLen(2)
                ref_mut_soa,      // SymLen(3)
                pat_0_15,
                pat_0_16,
                pat_neg,
                vec_len_idx_ty,
                slice_len_idx_ty,
                soa_len_idx_ty,
            ],
            unit,
            Default::default(),
        );
        fx.finish();

        let mut b = Bb::new();
        let arr_p = b.param("arr");
        let vec_p = b.param("vec");
        let slice_p = b.param("slice");
        let soa_p = b.param("soa");
        let i_0_15 = b.param("i_0_15");
        let i_0_16 = b.param("i_0_16");
        let i_neg = b.param("i_neg");
        let i_vec = b.param("i_vec");
        let i_slice = b.param("i_slice");
        let i_soa = b.param("i_soa");

        // 1. `arr[i_0_15]` -> ELIDED (`0..=15 < 16`)
        let a1 = b.local(arr_p);
        let idx1 = b.local(i_0_15);
        let e_arr_ok = b.index(a1, idx1);

        // 2. `arr[i_0_16]` -> NOT elided (`16 >= 16` OOB!)
        let a2 = b.local(arr_p);
        let idx2 = b.local(i_0_16);
        let e_arr_oob = b.index(a2, idx2);

        // 3. `arr[i_neg]` -> NOT elided (`-1 < 0` negative lower bound!)
        let a3 = b.local(arr_p);
        let idx3 = b.local(i_neg);
        let e_arr_neg = b.index(a3, idx3);

        // 4. `vec[i_vec]` -> ELIDED (`LenRefinedIdx` matches `Vec`'s `SymLen(1)`)
        let v1 = b.local(vec_p);
        let idx4 = b.local(i_vec);
        let e_vec_ok = b.index(v1, idx4);

        // 5. `vec[i_0_15]` -> NOT elided (`Vec` has `known_min_len == 0`)
        let v2 = b.local(vec_p);
        let idx5 = b.local(i_0_15);
        let e_vec_oob = b.index(v2, idx5);

        // 6. `slice[i_slice]` -> ELIDED (`LenRefinedIdx` matches slice's `SymLen(2)`)
        let s1 = b.local(slice_p);
        let idx6 = b.local(i_slice);
        let e_slice_ok = b.index(s1, idx6);

        // 7. `slice[i_vec]` -> NOT elided (`SymLen(1) != SymLen(2)`)
        let s2 = b.local(slice_p);
        let idx7 = b.local(i_vec);
        let e_slice_mismatch = b.index(s2, idx7);

        // 8. `soa.col_a()[i_soa]` -> ELIDED (`Soa<C>` column discharges via `discharge_soa_column`)
        let n1 = b.local(soa_p);
        let col_a = b.method(n1, "col_a", &[]);
        let idx8 = b.local(i_soa);
        let e_soa_ok = b.index(col_a, idx8);

        // 9. `soa.col_b()[i_vec]` -> NOT elided (`SymLen(1) != SymLen(3)`)
        let n2 = b.local(soa_p);
        let col_b = b.method(n2, "col_b", &[]);
        let idx9 = b.local(i_vec);
        let e_soa_mismatch = b.index(col_b, idx9);

        let stmts = [
            b.semi(e_arr_ok),
            b.semi(e_arr_oob),
            b.semi(e_arr_neg),
            b.semi(e_vec_ok),
            b.semi(e_vec_oob),
            b.semi(e_slice_ok),
            b.semi(e_slice_mismatch),
            b.semi(e_soa_ok),
            b.semi(e_soa_mismatch),
        ];
        let root = b.block(&stmts, None);

        let h = blaze_own::testing::heap();
        let alloc = h.alloc();
        let mut cx = InferCtx::new_in(alloc);
        let checked = match check(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
            Err(e) => panic!("check failed: {e:?}"),
        };

        assert!(checked.diags.is_empty(), "expected 0 diags, got {:?}", checked.diags);
        assert!(checked.is_bounds_elided(e_arr_ok), "[u32; 16][usize is 0..=15] must elide bounds check");
        assert!(!checked.is_bounds_elided(e_arr_oob), "[u32; 16][usize is 0..=16] OOB must NOT elide");
        assert!(!checked.is_bounds_elided(e_arr_neg), "[u32; 16][i32 is -1..=3] negative must NOT elide");
        assert!(checked.is_bounds_elided(e_vec_ok), "Vec<u32>[usize is 0..vec.len] must elide bounds check");
        assert!(!checked.is_bounds_elided(e_vec_oob), "Vec<u32>[usize is 0..=15] with min_len 0 must NOT elide");
        assert!(checked.is_bounds_elided(e_slice_ok), "&[u32][usize is 0..slice.len] must elide bounds check");
        assert!(!checked.is_bounds_elided(e_slice_mismatch), "&[u32][usize is 0..vec.len] mismatch must NOT elide");
        assert!(checked.is_bounds_elided(e_soa_ok), "Soa.col_a()[usize is 0..soa.len] must elide bounds check");
        assert!(!checked.is_bounds_elided(e_soa_mismatch), "Soa.col_b()[usize is 0..vec.len] mismatch must NOT elide");
        assert_eq!(checked.bounds_elided.len(), 4);
    }

    #[test]
    fn lossless_index_cast_rejects_narrowing_and_sign_changing_casts() {
        // Lossless non-negative value-preserving casts.
        assert!(is_lossless_index_cast(IdxIntTy::USIZE, IdxIntTy::USIZE));
        assert!(is_lossless_index_cast(IdxIntTy::U8, IdxIntTy::USIZE));
        assert!(is_lossless_index_cast(IdxIntTy::U16, IdxIntTy::USIZE));
        assert!(is_lossless_index_cast(IdxIntTy::U32, IdxIntTy::USIZE));
        assert!(is_lossless_index_cast(IdxIntTy::I8, IdxIntTy::USIZE));
        assert!(is_lossless_index_cast(IdxIntTy::I16, IdxIntTy::USIZE));
        assert!(is_lossless_index_cast(IdxIntTy::I32, IdxIntTy::USIZE));
        assert!(is_lossless_index_cast(IdxIntTy::ISIZE, IdxIntTy::USIZE));
        assert!(is_lossless_index_cast(IdxIntTy::U8, IdxIntTy::I16));
        assert!(is_lossless_index_cast(IdxIntTy::USIZE, IdxIntTy::U64));

        // Value-changing narrowing or sign-wrapping casts must be rejected.
        assert!(!is_lossless_index_cast(IdxIntTy::USIZE, IdxIntTy::I8));
        assert!(!is_lossless_index_cast(IdxIntTy::USIZE, IdxIntTy::U8));
        assert!(!is_lossless_index_cast(IdxIntTy::USIZE, IdxIntTy::U32));
        assert!(!is_lossless_index_cast(IdxIntTy::USIZE, IdxIntTy::ISIZE));
        assert!(!is_lossless_index_cast(IdxIntTy::U8, IdxIntTy::I8));
        assert!(!is_lossless_index_cast(IdxIntTy::U32, IdxIntTy::I32));
        assert!(!is_lossless_index_cast(IdxIntTy::U64, IdxIntTy::USIZE));
        assert!(!is_lossless_index_cast(IdxIntTy::U128, IdxIntTy::USIZE));
    }

    #[test]
    fn pop_scope_preserves_nested_invalidations_and_drops_branch_narrowings() -> Result<(), CheckError> {
        let h = heap();
        let a = h.alloc();
        let mut owner = crate::zir::Guarded::new(SoaLenEnv::new(), a);
        let env = owner.value_mut();
        with alloc = a {
            let cont = ContainerRef::Local(PatId(1));
            env.register_container(cont)?;
            let i = PatId(2);
            let branch_local = PatId(3);

            let outer = env.push_scope();
            assert!(env.narrow_lt_len(i, IdxIntTy::USIZE, cont).is_ok());
            assert!(env.lookup_idx(i).is_some());

            let mid = env.push_scope();
            assert!(env.narrow_lt_len(branch_local, IdxIntTy::USIZE, cont).is_ok());
            let inner = env.push_scope();
            env.invalidate_idx(i)?;
            env.invalidate_idx(branch_local)?;
            env.pop_scope(inner);
            assert!(env.lookup_idx(i).is_none());
            assert!(env.lookup_idx(branch_local).is_none());

            env.pop_scope(mid);
            // `i`'s invalidation survives exiting both nested scopes; `branch_local` is gone.
            assert!(env.lookup_idx(i).is_none());
            assert!(env.lookup_idx(branch_local).is_none());

            env.pop_scope(outer);
            assert!(env.narrowings.is_empty(), "outer pop_scope must leave no leaked tombstones");
        }
        Ok(())
    }

    #[test]
    fn typeck_bounds_elision_rejects_lossy_casts_and_branch_mutations() {
        use crate::body::IntSuffix;
        use crate::fixture::Bb;
        use crate::ids::{IntTy as TcIntTy, UintTy as TcUintTy};
        use crate::infer::InferCtx;
        use crate::portable::PNode;
        use crate::world::Needs;
        use crate::{Outcome, check};

        let (mut fx, _row20_k, _ref_mut_soa, ref_slice_u32, usize_) = setup_row20_soa_world();
        let unit = fx.unit();
        let bool_ = fx.ty(PNode::Bool);
        let u32_ = fx.u32();
        let owner = fx.func(
            "bounds_cast_and_branch_mutation",
            0,
            &[ref_slice_u32, usize_, bool_, u32_],
            unit,
            Default::default(),
        );
        fx.finish();

        let mut b = Bb::new();
        let slice_p = b.param("slice");
        let i_p = b.param_mut("i");
        let flag_p = b.param("flag");
        let u32_i_p = b.param("u32_i");

        let i8_b = b.ty(PNode::Int(TcIntTy::I8));
        let usize_b = b.ty(PNode::Uint(TcUintTy::Usize));

        // 1. Inside `for u32_i in slice.indices()`: widening cast `u32_i as usize` (`u32` -> `usize`): ELIDED.
        let s_wide = b.local(slice_p);
        let u32_l = b.local(u32_i_p);
        let u32_as_usize = b.e(Expr::Cast { operand: u32_l, ty: usize_b });
        let idx_widening_ok = b.index(s_wide, u32_as_usize);
        let s_wide_stmt = b.semi(idx_widening_ok);
        let wide_loop_body = b.block(&[s_wide_stmt], None);
        let wide_loop = b.e(Expr::Loop { body: wide_loop_body });
        b.mark_for_indices(wide_loop, u32_i_p, slice_p);

        // 2. `if i < slice.len() { slice[i as usize]; slice[i as i8 as usize]; if flag { i = 0usize; } slice[i]; }`
        let i_lt = b.local(i_p);
        let s_len_r = b.local(slice_p);
        let s_len = b.method(s_len_r, "len", &[]);
        let outer_cond = b.bin(BinOp::Lt, i_lt, s_len);

        let s_id = b.local(slice_p);
        let i_id = b.local(i_p);
        let i_as_usize = b.e(Expr::Cast { operand: i_id, ty: usize_b });
        let idx_identity_cast_ok = b.index(s_id, i_as_usize);

        let s_lossy = b.local(slice_p);
        let i_lossy = b.local(i_p);
        let i_as_i8 = b.e(Expr::Cast { operand: i_lossy, ty: i8_b });
        let i_as_i8_as_usize = b.e(Expr::Cast { operand: i_as_i8, ty: usize_b });
        let idx_lossy_cast_rejected = b.index(s_lossy, i_as_i8_as_usize);

        let inner_cond = b.local(flag_p);
        let i_lhs = b.local(i_p);
        let zero = b.int(Some(IntSuffix::Uint(TcUintTy::Usize)));
        let assign_i = b.e(Expr::Assign { lhs: i_lhs, rhs: zero });
        let s_assign = b.semi(assign_i);
        let inner_then = b.block(&[s_assign], None);
        let inner_if = b.if_(inner_cond, inner_then, None);

        let s_after = b.local(slice_p);
        let i_after = b.local(i_p);
        let idx_after_branch_mutation = b.index(s_after, i_after);

        let outer_stmts = [
            b.semi(idx_identity_cast_ok),
            b.semi(idx_lossy_cast_rejected),
            b.semi(inner_if),
            b.semi(idx_after_branch_mutation),
        ];
        let outer_then = b.block(&outer_stmts, None);
        let outer_if = b.if_(outer_cond, outer_then, None);

        let root_stmts = [b.semi(wide_loop), b.semi(outer_if)];
        let root = b.block(&root_stmts, None);

        let h = blaze_own::testing::heap();
        let alloc = h.alloc();
        let mut cx = InferCtx::new_in(alloc);
        let checked = match check(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
            Err(e) => panic!("check failed: {e:?}"),
        };

        assert!(checked.diags.is_empty(), "expected 0 diags, got {:?}", checked.diags);
        assert!(checked.is_bounds_elided(idx_widening_ok), "lossless `u32 as usize` cast must still elide");
        assert!(checked.is_bounds_elided(idx_identity_cast_ok), "lossless `usize as usize` cast must still elide");
        assert!(
            !checked.is_bounds_elided(idx_lossy_cast_rejected),
            "lossy `i as i8 as usize` cast must NOT elide bounds check"
        );
        assert!(
            !checked.is_bounds_elided(idx_after_branch_mutation),
            "branch mutation `if flag {{ i = 0; }}` must keep `i` invalidated after branch exit"
        );
    }
}
