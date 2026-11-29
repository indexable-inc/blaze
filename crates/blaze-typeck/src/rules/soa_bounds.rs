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
//! - [`check_soa_column_index`] verifies `target[index_local]` via
//!   [`blaze_ty::pat_ty::proves_in_bounds`] and emits a [`BoundsCheckElided`] proof witness for
//!   LIR lowering whenever statically in bounds.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{Alloc, Vec, blaze_int::Cast};
use blaze_ty::pat_ty::{IdxIntTy, LenRefinedIdx, SoaColumnLayout, SymLen, proves_in_bounds};
use blaze_ty::soa_ty::{SoaColStorage, SoaLayoutPlan};

use crate::ids::{ExprId, Name, PatId};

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
/// for LIR. All allocations come from the caller-supplied [`Alloc<'a>`].
#[derive(Debug)]
pub struct SoaLenEnv<'a> {
    /// Iterative union-find parent table indexed by `SymLen.0`.
    parents: Vec<u32, Alloc<'a>>,
    /// Current symbolic length for each tracked container or `Soa<T>` column.
    containers: Vec<(ContainerRef, SymLen), Alloc<'a>>,
    /// Lexical stack of index narrowings and invalidations.
    narrowings: Vec<NarrowEntry, Alloc<'a>>,
    /// Proof witnesses emitted by [`check_soa_column_index`] for LIR lowering.
    witnesses: Vec<BoundsCheckElided, Alloc<'a>>,
}

impl<'a> SoaLenEnv<'a> {
    /// Creates an empty length environment backed by `alloc`.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            parents: Vec::new_in(alloc),
            containers: Vec::new_in(alloc),
            narrowings: Vec::new_in(alloc),
            witnesses: Vec::new_in(alloc),
        }
    }

    /// Allocates a fresh, distinct [`SymLen`] representing a new symbolic length class.
    pub fn fresh_sym_len(&mut self) -> SymLen {
        let id = u32::try_from(self.parents.len()).unwrap_or(u32::MAX);
        if id < u32::MAX {
            self.parents.push(id);
        }
        SymLen(id)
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
        let child_idx = Cast::<u32, usize>::widen(child.0);
        if let Some(slot) = self.parents.get_mut(child_idx) {
            *slot = root.0;
        }
        root
    }

    /// Sets or updates `container`'s bound symbolic length.
    fn bind_container_sym(&mut self, container: ContainerRef, sym: SymLen) {
        if let Some(entry) = self.containers.iter_mut().find(|(c, _)| *c == container) {
            entry.1 = sym;
        } else {
            self.containers.push((container, sym));
        }
    }

    /// Registers an independent container (`Vec`, slice, array) with a fresh [`SymLen`].
    pub fn register_container(&mut self, container: ContainerRef) -> SymLen {
        let sym = self.fresh_sym_len();
        self.bind_container_sym(container, sym);
        sym
    }

    /// Registers a `Soa<T>` binding and all of its named columns under **one** shared [`SymLen`]
    /// (`col_a.len == col_b.len == soa.len`).
    pub fn register_soa(&mut self, soa: PatId, column_names: &[Name]) -> SymLen {
        let sym = self.fresh_sym_len();
        self.bind_container_sym(ContainerRef::Local(soa), sym);
        for &field in column_names {
            self.bind_container_sym(ContainerRef::SoaField { soa, field }, sym);
        }
        sym
    }

    /// Registers a `Soa<T>` binding from a [`SoaColumnLayout`], binding `soa` and every column in
    /// `layout` to a single shared [`SymLen`].
    pub fn register_soa_layout(&mut self, soa: PatId, layout: &SoaColumnLayout<'_, '_>) -> SymLen {
        let sym = self.fresh_sym_len();
        self.bind_container_sym(ContainerRef::Local(soa), sym);
        for col in layout.columns() {
            self.bind_container_sym(ContainerRef::SoaField { soa, field: Name::of(col.name) }, sym);
        }
        sym
    }

    /// Registers a `Soa<T>` binding backed by a comptime-reflected [`SoaLayoutPlan`], binding
    /// `soa` and every named field in `field_names` (matching `plan.places()`) to one shared
    /// [`SymLen`].
    pub fn register_soa_plan<A: Allocator>(
        &mut self,
        soa: PatId,
        plan: &SoaLayoutPlan<A>,
        field_names: &[Name],
    ) -> SymLen {
        let sym = self.fresh_sym_len();
        self.bind_container_sym(ContainerRef::Local(soa), sym);
        let count = plan.field_count().min(field_names.len());
        for &field in field_names.get(..count).unwrap_or(&[]) {
            self.bind_container_sym(ContainerRef::SoaField { soa, field }, sym);
        }
        sym
    }

    /// Binds a local slice variable derived from `source` (`let col_a = soa.col_a()`) to the exact
    /// same symbolic length as `source`.
    pub fn bind_column_slice(&mut self, slice_local: PatId, source: ContainerRef) -> Option<SymLen> {
        let sym = self.len_of(source)?;
        self.bind_container_sym(ContainerRef::Local(slice_local), sym);
        Some(sym)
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
        Some(self.canonical_len(raw))
    }

    /// Returns `true` iff `a` and `b` are both tracked and proven to have equal length.
    pub fn same_length(&self, a: ContainerRef, b: ContainerRef) -> bool {
        match (self.len_of(a), self.len_of(b)) {
            (Some(la), Some(lb)) => la == lb,
            _ => false,
        }
    }

    /// Invalidates stale length proofs after a length-changing mutation (e.g. `push`, `pop`,
    /// `truncate`, `clear`, `retain`).
    ///
    /// Assigns a fresh [`SymLen`] to `container`; if `container` is `ContainerRef::Local(soa)`,
    /// every registered `SoaField { soa, .. }` is also rebound to that same fresh [`SymLen`] so
    /// sibling columns remain mutually equal while pre-mutation indices are rejected.
    pub fn invalidate_container(&mut self, container: ContainerRef) -> SymLen {
        let fresh = self.fresh_sym_len();
        self.bind_container_sym(container, fresh);
        if let ContainerRef::Local(soa) = container {
            for (c, sym) in self.containers.iter_mut() {
                if matches!(*c, ContainerRef::SoaField { soa: s, .. } if s == soa) {
                    *sym = fresh;
                }
            }
        }
        fresh
    }

    /// Opens a lexical refinement scope (e.g. entering an `if` branch or `for` loop body).
    #[inline]
    pub fn push_scope(&self) -> ScopeMark {
        ScopeMark(self.narrowings.len())
    }

    /// Closes a lexical refinement scope, discarding all narrowings added since `mark`.
    #[inline]
    pub fn pop_scope(&mut self, mark: ScopeMark) {
        self.narrowings.truncate(mark.0);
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
    ) -> Result<LenRefinedIdx, BoundsCheckRejected> {
        if base.is_signed() {
            return Err(BoundsCheckRejected::SignedIndexNotProvenNonNegative {
                index_local: idx_local,
                base,
            });
        }
        let Some(len) = self.len_of(container) else {
            return Err(BoundsCheckRejected::UnknownContainer { target: container });
        };
        let refined = LenRefinedIdx::new(base, len);
        self.narrowings.push(NarrowEntry {
            local: idx_local,
            binding: Some((refined, RefinementOrigin::UnsignedLtLenGuard)),
        });
        Ok(refined)
    }

    /// Narrows `idx_local` inside `for i in 0..container.len()` (or `if 0 <= i && i < container.len()`)
    /// into `LenRefinedIdx(base, len)` for either signed or unsigned integer types.
    pub fn narrow_range_from_zero(
        &mut self,
        idx_local: PatId,
        base: IdxIntTy,
        container: ContainerRef,
    ) -> Result<LenRefinedIdx, BoundsCheckRejected> {
        let Some(len) = self.len_of(container) else {
            return Err(BoundsCheckRejected::UnknownContainer { target: container });
        };
        let refined = LenRefinedIdx::new(base, len);
        self.narrowings.push(NarrowEntry {
            local: idx_local,
            binding: Some((refined, RefinementOrigin::RangeFromZero)),
        });
        Ok(refined)
    }

    /// Binds a local already typed as a [`LenRefinedIdx`] (e.g. a function parameter
    /// `idx: u32 is 0..soa.len` or a `BrandedIdx<'id>`).
    pub fn bind_refined_idx(&mut self, idx_local: PatId, refined: LenRefinedIdx) {
        let canonical = LenRefinedIdx::new(refined.base, self.canonical_len(refined.bound));
        self.narrowings.push(NarrowEntry {
            local: idx_local,
            binding: Some((canonical, RefinementOrigin::ExplicitAnnotation)),
        });
    }

    /// Enters a closure-free `for idx_local in col_root.indices()` loop scope, binding
    /// `idx_local: Idx<col_root>` directly in scope without any rank-2 closure.
    pub fn enter_for_indices(
        &mut self,
        idx_local: PatId,
        base: IdxIntTy,
        col_root: PatId,
    ) -> Result<ForIndicesBinding, BoundsCheckRejected> {
        let container = ContainerRef::Local(col_root);
        let Some(len_sym) = self.len_of(container) else {
            return Err(BoundsCheckRejected::UnknownContainer { target: container });
        };
        let scope = self.push_scope();
        let idx = PathDepIdx::new(col_root.0, len_sym);
        let refined = idx.to_len_refined(base);
        self.narrowings.push(NarrowEntry {
            local: idx_local,
            binding: Some((refined, RefinementOrigin::ForIndices)),
        });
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
    pub fn bind_path_dep_idx(&mut self, idx_local: PatId, base: IdxIntTy, idx: PathDepIdx) {
        let canonical_len = self.canonical_len(idx.len_sym);
        let refined = LenRefinedIdx::new(base, canonical_len);
        self.narrowings.push(NarrowEntry {
            local: idx_local,
            binding: Some((refined, RefinementOrigin::ForIndices)),
        });
    }

    /// Invalidates `idx_local`'s refinement within the current scope (e.g. after `idx = ...`).
    pub fn invalidate_idx(&mut self, idx_local: PatId) {
        self.narrowings.push(NarrowEntry { local: idx_local, binding: None });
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

    /// All [`BoundsCheckElided`] proof witnesses emitted so far for LIR lowering.
    #[inline]
    pub fn witnesses(&self) -> &[BoundsCheckElided] {
        &self.witnesses
    }

    /// Appends a verified [`BoundsCheckElided`] witness for LIR consumption.
    #[inline]
    pub fn record_witness(&mut self, witness: BoundsCheckElided) {
        self.witnesses.push(witness);
    }
}

/// Pure read-only verification that `target[index_local]` is statically in bounds under `env`.
fn verify_soa_column_index(
    env: &SoaLenEnv<'_>,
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
    env: &mut SoaLenEnv<'_>,
    expr: ExprId,
    target: ContainerRef,
    index_local: PatId,
) -> Result<BoundsCheckElided, BoundsCheckRejected> {
    let witness = verify_soa_column_index(env, expr, target, index_local)?;
    env.record_witness(witness);
    Ok(witness)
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
            (place_a.storage, place_b.storage)
            && sa.word_col == sb.word_col
        {
            return Err(SoaSplitBorrowError::SharedBitPackWordConflict {
                field_a: a.field_id,
                field_b: b.field_id,
                word_col: sa.word_col,
            });
        }
        Err(SoaSplitBorrowError::SameFieldConflict { field_id: a.field_id })
    }

    /// Proves that simultaneous accesses `a` and `b` on `soa` are both statically in bounds
    /// (recording their LIR `Op::Assume` witnesses atomically) AND physically disjoint in `plan`.
    pub fn check_pair<A: Allocator>(
        env: &mut SoaLenEnv<'_>,
        plan: &SoaLayoutPlan<A>,
        soa: PatId,
        a: SoaColumnAccess,
        b: SoaColumnAccess,
    ) -> Result<InBoundsProof, SoaSplitBorrowError> {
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

        env.record_witness(col_a);
        env.record_witness(col_b);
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
    pub fn check_many<'a, A: Allocator>(
        env: &mut SoaLenEnv<'_>,
        plan: &SoaLayoutPlan<A>,
        soa: PatId,
        accesses: &[SoaColumnAccess],
        alloc: Alloc<'a>,
    ) -> Result<Vec<BoundsCheckElided, Alloc<'a>>, SoaSplitBorrowError> {
        for (i, &acc_a) in accesses.iter().enumerate() {
            if plan.place_of(acc_a.field_id).is_none() {
                return Err(SoaSplitBorrowError::UnknownField { field_id: acc_a.field_id });
            }
            for &acc_b in accesses.get(i + 1..).unwrap_or(&[]) {
                Self::verify_pair_disjoint(plan, acc_a, acc_b)?;
            }
        }
        let mut staged: Vec<BoundsCheckElided, Alloc<'a>> =
            Vec::with_capacity_in(accesses.len(), alloc);
        for &acc in accesses {
            let w = verify_soa_column_index(
                env,
                acc.expr,
                ContainerRef::SoaField { soa, field: acc.field_name },
                acc.index_local,
            )
            .map_err(SoaSplitBorrowError::Bounds)?;
            staged.push(w);
        }
        for &w in staged.as_slice() {
            env.record_witness(w);
        }
        Ok(staged)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_ty::{IntTy, Ty, UintTy};
    use blaze_ty::pat_ty::{IdxIntTy, LenRefinedIdx, SoaColumnLayout, SymLen};

    use super::*;

    #[test]
    fn for_range_over_soa_elides_bounds_checks_across_all_sibling_columns() {
        let h = heap();
        let a = h.alloc();
        let mut env = SoaLenEnv::new_in(a);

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

        let soa_len = env.register_soa_layout(soa, &layout);
        assert_eq!(
            env.bind_column_slice(col_a_slice, ContainerRef::SoaField { soa, field: dom_tin }),
            Some(soa_len)
        );
        assert_eq!(
            env.bind_column_slice(col_b_slice, ContainerRef::SoaField { soa, field: idom }),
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
            let witness = match check_soa_column_index(&mut env, expr, target, loop_i) {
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
            check_soa_column_index(&mut env, ExprId(14), ContainerRef::Local(col_b_slice), loop_i),
            Err(BoundsCheckRejected::UnguardedIndex {
                index_local: loop_i,
                target: ContainerRef::Local(col_b_slice),
                target_len: soa_len,
            })
        );
    }

    #[test]
    fn if_idx_lt_col_a_len_elides_bounds_check_on_col_b_and_equated_parallel_vecs() {
        let h = heap();
        let a = h.alloc();
        let mut env = SoaLenEnv::new_in(a);

        let soa = PatId(10);
        let col_a = Name::of("col_a");
        let col_b = Name::of("col_b");
        let idx = PatId(11);

        let soa_len = env.register_soa(soa, &[col_a, col_b]);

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
            &mut env,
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
        let _ = env.register_container(vec_a);
        let _ = env.register_container(vec_b);
        let _ = env.register_container(vec_c);
        assert!(!env.same_length(vec_a, vec_c));

        assert!(env.equate_lengths(vec_a, vec_b).is_some());
        assert!(env.equate_lengths(vec_b, vec_c).is_some());
        assert!(env.same_length(vec_a, vec_c));

        let scope = env.push_scope();
        assert!(env.narrow_lt_len(idx, IdxIntTy::U32, vec_a).is_ok());
        let eq_witness = match check_soa_column_index(&mut env, ExprId(21), vec_c, idx) {
            Ok(w) => w,
            Err(err) => panic!("transitively equated parallel vec must elide bounds check: {err}"),
        };
        assert_eq!(Some(eq_witness.proven_len), env.len_of(vec_a));
        env.pop_scope(scope);
    }

    #[test]
    fn rejects_unguarded_wrong_container_signed_and_post_mutation_indices() {
        let h = heap();
        let a = h.alloc();
        let mut env = SoaLenEnv::new_in(a);

        let soa = PatId(30);
        let other_vec = ContainerRef::Local(PatId(31));
        let unknown_vec = ContainerRef::Local(PatId(32));
        let idx = PatId(33);
        let signed_idx = PatId(34);
        let col_a = Name::of("col_a");
        let col_b = Name::of("col_b");

        let soa_len = env.register_soa(soa, &[col_a, col_b]);
        let other_len = env.register_container(other_vec);
        assert_ne!(soa_len, other_len);

        // 1. Unknown container is rejected.
        assert_eq!(
            check_soa_column_index(&mut env, ExprId(30), unknown_vec, idx),
            Err(BoundsCheckRejected::UnknownContainer { target: unknown_vec })
        );

        // 2. Unguarded index is rejected.
        assert_eq!(
            check_soa_column_index(
                &mut env,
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
            check_soa_column_index(&mut env, ExprId(32), other_vec, idx),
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
            &mut env,
            ExprId(33),
            ContainerRef::SoaField { soa, field: col_b },
            signed_idx
        )
        .is_ok());

        // 5. Reassigning `idx` invalidates its refinement inside an inner scope only.
        let inner = env.push_scope();
        env.invalidate_idx(idx);
        assert_eq!(
            check_soa_column_index(
                &mut env,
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
        assert!(check_soa_column_index(
            &mut env,
            ExprId(35),
            ContainerRef::SoaField { soa, field: col_a },
            idx
        )
        .is_ok());

        // 6. Mutating `soa` (push/pop/truncate) assigns a fresh SymLen: stale `idx` is rejected
        //    with LengthMismatch, while `col_a` and `col_b` still share the new length!
        let new_soa_len = env.invalidate_container(ContainerRef::Local(soa));
        assert_ne!(new_soa_len, soa_len);
        assert!(env.same_length(
            ContainerRef::SoaField { soa, field: col_a },
            ContainerRef::SoaField { soa, field: col_b }
        ));
        assert_eq!(
            check_soa_column_index(
                &mut env,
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
        env.bind_refined_idx(param_idx, LenRefinedIdx::uint(UintTy::U32, new_soa_len));
        let param_witness = match check_soa_column_index(
            &mut env,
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

    #[test]
    fn closure_free_for_indices_elides_bounds_checks_and_detects_bitpack_conflicts() {
        use blaze_ty::soa_ty::{SoaFieldDesc, SoaLayoutPlan};

        let h = heap();
        let a = h.alloc();
        let mut env = SoaLenEnv::new_in(a);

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
        let nodes_len = env.register_soa_plan(nodes, &plan, &names);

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
        let Ok(proof) = SoaSplitBorrowCheck::check_pair(&mut env, &plan, nodes, acc_a, acc_b) else {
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
            SoaSplitBorrowCheck::check_pair(&mut env, &plan, nodes, acc_flag0_mut, acc_flag1_mut),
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
            SoaSplitBorrowCheck::check_pair(&mut env, &plan, nodes, acc_flag0_ro, acc_flag1_ro)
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
            SoaSplitBorrowCheck::check_pair(&mut env, &plan, nodes, acc_flag0_mut, acc_flag8_mut)
                .is_ok()
        );

        // 5. Multi-way `check_many`: `&nodes.col_a[i]` + `&mut nodes.col_b[i]` + `&mut nodes.flag_0[i]` + `&mut nodes.flag_8[i]`!
        let Ok(many) = SoaSplitBorrowCheck::check_many(
            &mut env,
            &plan,
            nodes,
            &[acc_a, acc_b, acc_flag0_mut, acc_flag8_mut],
            a,
        ) else {
            panic!("4-way disjoint split borrow with Idx<nodes> must succeed");
        };
        assert_eq!(many.len(), 4);

        // 6. Same-field mutable conflict is detected.
        assert_eq!(
            SoaSplitBorrowCheck::check_pair(&mut env, &plan, nodes, acc_b, acc_b),
            Err(SoaSplitBorrowError::SameFieldConflict { field_id: 1 })
        );

        // 7. Exiting `for i in nodes.indices()` removes `i`'s refinement immediately.
        env.exit_for_indices(binding);
        assert_eq!(
            SoaSplitBorrowCheck::check_pair(&mut env, &plan, nodes, acc_a, acc_b),
            Err(SoaSplitBorrowError::Bounds(BoundsCheckRejected::UnguardedIndex {
                index_local: loop_i,
                target: ContainerRef::SoaField { soa: nodes, field: Name::of("col_a") },
                target_len: nodes_len,
            }))
        );
    }
}
