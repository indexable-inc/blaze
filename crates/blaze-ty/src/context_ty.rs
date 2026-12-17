//! First-Class Lexical Context Parameters (`blaze-ty::context_ty`).
//!
//! Compiler type representation and zero-TLS ABI lowering for Blaze's lexical context parameters
//! (`using cx: &Cx, alloc: Alloc` / `with(...)`):
//!
//! 1. **Canonical [`ContextClause`]**: a sorted, deduplicated set of required context capabilities
//!    on a function signature (`using cx: &Cx, alloc: Alloc` and `using alloc: Alloc, cx: &Cx`
//!    canonicalize to the exact same clause and ABI).
//! 2. **Zero-TLS [`ContextLoweringPlan`]**: maps each [`ContextParam`] deterministically to a
//!    hidden leading or trailing ABI register/stack parameter index — zero thread-local storage,
//!    zero ambient globals (Rule 75), zero runtime lookup cost.
//! 3. **Lexical [`ContextScope`]**: explicit-stack lexical environment supporting nested
//!    `with(...)` shadowing, exact type matching with `&mut T -> &T` reborrow coercion, subset
//!    satisfaction (`caller_clause ⊇ callee_clause`), ambiguity rejection, `&mut` aliasing
//!    refusal, and non-escaping scope enforcement.

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;

use blaze_int::Cast;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Erased};

use crate::cx::TyCx;
use crate::guarded::GuardedVec;
use crate::ids::{Mutability, Region, Ty};
use crate::type_set::erase_regions;
use crate::tys::{TyKind, Tys};

/// Maximum number of distinct context parameters permitted in a single `using` clause (Rule 18).
pub const MAX_CONTEXT_PARAMS: usize = 64;

/// Maximum lexical nesting depth of `with(...)` frames tracked by [`ContextScope`] (Rule 18).
pub const MAX_SCOPE_DEPTH: usize = 256;

// Clause construction and frame entry enforce these bounds before storing entries.
const _: () = assert!(MAX_CONTEXT_PARAMS <= Cast::<u32, usize>::widen(u32::MAX));
const _: () = assert!(MAX_SCOPE_DEPTH <= Cast::<u32, usize>::widen(u32::MAX));

/// Number of general-purpose ABI argument registers before spilling to stack slots (AAPCS64 `x0..x7`).
pub const ABI_REGISTER_SLOTS: u8 = 8;

/// Constructs a [`Ty`] key handle from a raw `u32` identifier for cross-crate typeck bridging
/// (e.g. `blaze_typeck::Ty`).
///
/// The returned handle is valid for canonical key comparison, ordering, and lookup inside
/// [`ContextClause`] and [`ContextScope`]; it must only be passed to [`Tys`] methods if `raw`
/// originated from that [`Tys`] arena.
#[inline]
pub const fn ty_from_raw(raw: u32) -> Ty {
    Ty(raw)
}

/// One lexical context parameter declared in a `using` clause or introduced by `with(...)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ContextParam {
    /// Optional stable name hash for disambiguating same-type bindings within one scope frame.
    pub name: Option<u64>,
    /// Canonical context capability/allocator type.
    pub ty: Ty,
    /// Access mutability (`Mutability::Not` for shared/copyable handle, `Mutability::Mut` for `&mut`).
    pub mutability: Mutability,
    /// When `true`, the context parameter is lexically scoped and cannot escape its defining frame
    /// (e.g., via return values or `'static` closures).
    pub non_escaping: bool,
}

impl ContextParam {
    /// Constructs a [`ContextParam`] with all fields explicit.
    #[inline]
    pub const fn new(
        name: Option<u64>,
        ty: Ty,
        mutability: Mutability,
        non_escaping: bool,
    ) -> Self {
        Self { name, ty, mutability, non_escaping }
    }

    /// Constructs an unnamed, non-escaping shared context parameter (`Mutability::Not`).
    #[inline]
    pub const fn shared(ty: Ty) -> Self {
        Self { name: None, ty, mutability: Mutability::Not, non_escaping: true }
    }

    /// Constructs an unnamed, non-escaping exclusive mutable context parameter (`Mutability::Mut`).
    #[inline]
    pub const fn mutable(ty: Ty) -> Self {
        Self { name: None, ty, mutability: Mutability::Mut, non_escaping: true }
    }

    /// Constructs a named, non-escaping context parameter.
    #[inline]
    pub const fn named(name: u64, ty: Ty, mutability: Mutability) -> Self {
        Self { name: Some(name), ty, mutability, non_escaping: true }
    }

    /// Returns a copy with `non_escaping` set to the given value.
    #[inline]
    pub const fn with_non_escaping(self, non_escaping: bool) -> Self {
        Self { non_escaping, ..self }
    }

    /// Returns `true` iff this context parameter requires exclusive mutable access (`&mut`).
    #[inline]
    pub const fn is_mut(self) -> bool {
        matches!(self.mutability, Mutability::Mut)
    }

    /// Checks whether this parameter's mutability can satisfy `req_mut`, returning the required
    /// coercion (`Exact` or `&mut T -> &T` reborrow).
    #[inline]
    pub const fn mutability_coercion(self, req_mut: Mutability) -> Option<ContextCoercion> {
        match (self.mutability, req_mut) {
            (Mutability::Not, Mutability::Not) | (Mutability::Mut, Mutability::Mut) => {
                Some(ContextCoercion::Exact)
            }
            (Mutability::Mut, Mutability::Not) => Some(ContextCoercion::ReborrowMutToShared),
            (Mutability::Not, Mutability::Mut) => None,
        }
    }

    /// Validates that a non-escaping context parameter does not escape its lexical scope.
    #[inline]
    pub const fn check_escape(self, escapes_scope: bool) -> Result<(), ContextError> {
        if self.non_escaping && escapes_scope {
            Err(ContextError::EscapesScope { ty: self.ty })
        } else {
            Ok(())
        }
    }
}

/// Errors produced by canonical context clauses, lexical scope resolution, and aliasing/escape checks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ContextError {
    /// Two context parameters in the same canonical clause have the same type.
    DuplicateType { ty: Ty },
    /// Multiple bindings in the innermost matching lexical frame satisfy `ty` with no unique
    /// disambiguation.
    AmbiguousBinding { ty: Ty },
    /// No active lexical binding satisfies the required context type (or mutability).
    MissingContext { required: Ty },
    /// Simultaneous overlapping borrow of a mutable (`&mut`) context binding.
    MutAliasing { ty: Ty },
    /// A non-escaping lexical context parameter attempted to escape its defining scope.
    EscapesScope { ty: Ty },
    /// Lexical `with(...)` scope nesting exceeded [`MAX_SCOPE_DEPTH`] (Rule 18).
    ScopeDepthExceeded { limit: usize },
    /// A `using` clause exceeded [`MAX_CONTEXT_PARAMS`] parameters (Rule 18).
    TooManyParams { count: usize, limit: usize },
}

impl fmt::Display for ContextError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ContextError::DuplicateType { ty } => {
                write!(f, "duplicate context parameter type (ty#{})", ty.index())
            }
            ContextError::AmbiguousBinding { ty } => {
                write!(f, "ambiguous lexical context binding for type (ty#{})", ty.index())
            }
            ContextError::MissingContext { required } => {
                write!(
                    f,
                    "missing required lexical context (ty#{}); no ambient global fallback is permitted",
                    required.index()
                )
            }
            ContextError::MutAliasing { ty } => {
                write!(
                    f,
                    "conflicting exclusive `&mut` borrow of lexical context (ty#{})",
                    ty.index()
                )
            }
            ContextError::EscapesScope { ty } => {
                write!(
                    f,
                    "non-escaping lexical context (ty#{}) cannot escape its defining scope",
                    ty.index()
                )
            }
            ContextError::ScopeDepthExceeded { limit } => {
                write!(f, "lexical `with(...)` scope nesting exceeded limit of {limit}")
            }
            ContextError::TooManyParams { count, limit } => {
                write!(f, "context clause has {count} parameters, exceeding limit of {limit}")
            }
        }
    }
}

impl core::error::Error for ContextError {}

/// Coercion applied when matching an active lexical context binding to a callee requirement.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ContextCoercion {
    /// Exact type and mutability match (`&T -> &T`, `&mut T -> &mut T`, or value `Alloc -> Alloc`).
    Exact,
    /// Implicit reborrow narrowing an active `&mut T` context binding to a required `&T`.
    ReborrowMutToShared,
}

/// Canonical, sorted, deduplicated set of required context parameters on a function signature.
///
/// Two signatures requiring the same context types in different source orders
/// (`using cx: &Cx, alloc: Alloc` vs `using alloc: Alloc, cx: &Cx`) produce identical
/// [`ContextClause`]s and identical [`ContextLoweringPlan`]s.
pub struct ContextClause<A: Allocator> {
    /// Strictly ascending by `param.ty`, with no duplicate `ty`.
    params: Vec<ContextParam>,
    storage: Erased<A>,
}

impl<A: Allocator> Drop for ContextClause<A> {
    fn drop(&mut self) {
        with alloc = self.storage.handle() {
            self.params.clear_and_free();
        }
    }
}

impl<A: Allocator + fmt::Debug> fmt::Debug for ContextClause<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ContextClause")
            .field("params", &self.params.as_slice())
            .finish()
    }
}

impl<A: Allocator> ContextClause<A> {
    /// Constructs an empty context clause (no `using` requirements).
    #[inline]
    pub const fn empty_in(alloc: A) -> Self {
        Self { params: Vec::new(), storage: Erased::new(alloc) }
    }

    /// Canonicalizes an unordered slice of [`ContextParam`]s into a sorted, duplicate-free
    /// [`ContextClause`], rejecting duplicate types and clauses above [`MAX_CONTEXT_PARAMS`].
    pub fn from_params_in(raw: &[ContextParam], alloc: A) -> Result<Self, ContextError> {
        Self::canonicalize_in(raw, alloc, core::convert::identity)
    }

    /// Canonicalizes an unordered slice of [`ContextParam`]s after erasing all regions in each
    /// parameter's type via [`erase_regions`], so `&'a Cx` and `&'b Cx` collide as duplicates.
    pub fn from_params_erased_in(
        cx: &mut TyCx<'_>,
        raw: &[ContextParam],
        scratch: Alloc<'_>,
        alloc: A,
    ) -> Result<Self, ContextError> {
        Self::canonicalize_in(raw, alloc, |ty| erase_regions(cx, ty, scratch))
    }

    fn canonicalize_in(
        raw: &[ContextParam],
        alloc: A,
        mut canonical_ty: impl FnMut(Ty) -> Ty,
    ) -> Result<Self, ContextError> {
        if raw.len() > MAX_CONTEXT_PARAMS {
            return Err(ContextError::TooManyParams {
                count: raw.len(),
                limit: MAX_CONTEXT_PARAMS,
            });
        }
        let mut clause = Self::empty_in(alloc);
        with alloc = clause.storage.handle() {
            clause.params.reserve_exact(raw.len());
            for &param in raw {
                clause.params.push(ContextParam { ty: canonical_ty(param.ty), ..param });
            }
        }
        clause.params.as_mut_slice().sort_unstable_by_key(|p| p.ty);
        for window in clause.params().windows(2) {
            if window[0].ty == window[1].ty {
                return Err(ContextError::DuplicateType { ty: window[1].ty });
            }
        }
        Ok(clause)
    }

    /// Inserts one [`ContextParam`] maintaining sorted, deduplicated canonical order.
    pub fn insert(&mut self, param: ContextParam) -> Result<(), ContextError> {
        match self.params().binary_search_by_key(&param.ty, |p| p.ty) {
            Ok(_) => Err(ContextError::DuplicateType { ty: param.ty }),
            Err(idx) => {
                if self.params.len() >= MAX_CONTEXT_PARAMS {
                    return Err(ContextError::TooManyParams {
                        count: self.params.len().saturating_add(1),
                        limit: MAX_CONTEXT_PARAMS,
                    });
                }
                with alloc = self.storage.handle() { self.params.insert_shift(idx, param); }
                Ok(())
            }
        }
    }

    /// Canonical sorted slice of context parameters.
    #[inline]
    pub fn params(&self) -> &[ContextParam] {
        self.params.as_slice()
    }

    /// Number of required context parameters.
    #[inline]
    pub fn len(&self) -> usize {
        self.params.len()
    }

    /// Returns `true` iff this clause requires no context parameters.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.params.is_empty()
    }

    /// O(log N) lookup of a context parameter by its canonical [`Ty`].
    #[inline]
    pub fn get(&self, ty: Ty) -> Option<ContextParam> {
        let idx = self.params().binary_search_by_key(&ty, |p| p.ty).ok()?;
        self.params().get(idx).copied()
    }

    /// Returns `true` iff `ty` appears in this clause.
    #[inline]
    pub fn contains(&self, ty: Ty) -> bool {
        self.params().binary_search_by_key(&ty, |p| p.ty).is_ok()
    }

    /// Subset satisfaction (`self ⊇ callee`): returns `Ok(())` iff every context parameter
    /// required by `callee` is satisfied by a parameter in `self` with compatible mutability
    /// (`&mut T` satisfies both `&mut T` and `&T`) and escape discipline (a `non_escaping` caller
    /// parameter cannot be forwarded to an escaping callee parameter).
    ///
    /// Runs in O(|self| + |callee|) with zero allocation.
    pub fn satisfies<B: Allocator>(&self, callee: &ContextClause<B>) -> Result<(), ContextError> {
        let caller_slice = self.params.as_slice();
        let callee_slice = callee.params.as_slice();
        let mut ci: usize = 0;

        for &req in callee_slice {
            while let Some(&avail) = caller_slice.get(ci) {
                if avail.ty < req.ty {
                    ci += 1;
                } else {
                    break;
                }
            }
            let Some(&avail) = caller_slice.get(ci) else {
                return Err(ContextError::MissingContext { required: req.ty });
            };
            if avail.ty != req.ty {
                return Err(ContextError::MissingContext { required: req.ty });
            }
            if avail.mutability_coercion(req.mutability).is_none() {
                return Err(ContextError::MissingContext { required: req.ty });
            }
            if avail.non_escaping && !req.non_escaping {
                return Err(ContextError::EscapesScope { ty: req.ty });
            }
            ci += 1;
        }
        Ok(())
    }

    /// Computes the canonical union (`self ∪ other`) in O(N + M), widening shared mutability to
    /// `Mutability::Mut` whenever either side requires mutable access, and preserving
    /// `non_escaping` only when both sides are non-escaping.
    pub fn union_in<B: Allocator, C: Allocator>(
        &self,
        other: &ContextClause<B>,
        alloc: C,
    ) -> Result<ContextClause<C>, ContextError> {
        let a = self.params.as_slice();
        let b = other.params.as_slice();
        let mut out = ContextClause::empty_in(alloc);
        with alloc = out.storage.handle() {
            out.params.reserve_exact(a.len().saturating_add(b.len()));
        }
        let mut i: usize = 0;
        let mut j: usize = 0;

        while let (Some(&pa), Some(&pb)) = (a.get(i), b.get(j)) {
            let merged = match pa.ty.cmp(&pb.ty) {
                Ordering::Less => {
                    i += 1;
                    pa
                }
                Ordering::Greater => {
                    j += 1;
                    pb
                }
                Ordering::Equal => {
                    i += 1;
                    j += 1;
                    if pa.name.is_some() && pb.name.is_some() && pa.name != pb.name {
                        return Err(ContextError::AmbiguousBinding { ty: pa.ty });
                    }
                    let mutability = match (pa.mutability, pb.mutability) {
                        (Mutability::Not, Mutability::Not) => Mutability::Not,
                        (Mutability::Mut, Mutability::Not)
                        | (Mutability::Not, Mutability::Mut)
                        | (Mutability::Mut, Mutability::Mut) => Mutability::Mut,
                    };
                    ContextParam {
                        name: pa.name.or(pb.name),
                        ty: pa.ty,
                        mutability,
                        non_escaping: pa.non_escaping && pb.non_escaping,
                    }
                }
            };
            if out.len() >= MAX_CONTEXT_PARAMS {
                return Err(ContextError::TooManyParams {
                    count: out.len().saturating_add(1),
                    limit: MAX_CONTEXT_PARAMS,
                });
            }
            with alloc = out.storage.handle() { out.params.push(merged); }
        }
        while let Some(&pa) = a.get(i) {
            if out.len() >= MAX_CONTEXT_PARAMS {
                return Err(ContextError::TooManyParams {
                    count: out.len().saturating_add(1),
                    limit: MAX_CONTEXT_PARAMS,
                });
            }
            with alloc = out.storage.handle() { out.params.push(pa); }
            i += 1;
        }
        while let Some(&pb) = b.get(j) {
            if out.len() >= MAX_CONTEXT_PARAMS {
                return Err(ContextError::TooManyParams {
                    count: out.len().saturating_add(1),
                    limit: MAX_CONTEXT_PARAMS,
                });
            }
            with alloc = out.storage.handle() { out.params.push(pb); }
            j += 1;
        }
        Ok(out)
    }

    /// Checks that none of the `escaped_tys` correspond to a `non_escaping` parameter in `self`.
    pub fn check_no_escape(&self, escaped_tys: &[Ty]) -> Result<(), ContextError> {
        for &ty in escaped_tys {
            if self.get(ty).is_some_and(|param| param.non_escaping) {
                return Err(ContextError::EscapesScope { ty });
            }
        }
        Ok(())
    }

    /// Builds the deterministic zero-TLS [`ContextLoweringPlan`] for this clause.
    pub fn lowering_plan_in<B: Allocator>(
        &self,
        position: LoweringPosition,
        explicit_param_count: u32,
        alloc: B,
    ) -> ContextLoweringPlan<B> {
        ContextLoweringPlan::from_clause_in(self, position, explicit_param_count, alloc)
    }
}

impl<A: Allocator, B: Allocator> PartialEq<ContextClause<B>> for ContextClause<A> {
    #[inline]
    fn eq(&self, other: &ContextClause<B>) -> bool {
        self.params.as_slice() == other.params.as_slice()
    }
}

impl<A: Allocator> Eq for ContextClause<A> {}

/// Where hidden context parameters are placed in the lowered function ABI signature.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LoweringPosition {
    /// Context parameters occupy leading ABI indices `0..ctx_count`; explicit parameters follow at
    /// `ctx_count..ctx_count + explicit_param_count` (matching `cx: &Cx` first).
    Leading,
    /// Explicit parameters stay at `0..explicit_param_count`; context parameters follow at
    /// `explicit_param_count..explicit_param_count + ctx_count`.
    Trailing,
}

/// Deterministic ABI passing location for one lowered context parameter (zero TLS).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ContextPassMode {
    /// Passed directly in general-purpose ABI argument register `reg` (`0..ABI_REGISTER_SLOTS`).
    Register(u8),
    /// Spilled deterministically to outgoing argument stack slot `slot` when ABI registers are full.
    StackSlot(u32),
}

/// One lowered hidden context parameter entry inside a [`ContextLoweringPlan`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LoweredContextSlot {
    /// Canonical context parameter being lowered.
    pub param: ContextParam,
    /// Exact 0-based parameter index in the lowered ABI function signature.
    pub abi_param_index: u32,
    /// Deterministic register or stack-slot assignment (zero TLS / zero runtime lookup).
    pub passing_mode: ContextPassMode,
}

/// Deterministic ABI lowering plan mapping every [`ContextParam`] of a [`ContextClause`] to a
/// hidden leading or trailing register/stack parameter index with **zero TLS overhead**.
pub struct ContextLoweringPlan<A: Allocator> {
    position: LoweringPosition,
    explicit_param_count: u32,
    /// Sorted strictly ascending by `slot.param.ty` (inheriting [`ContextClause`] order).
    slots: Vec<LoweredContextSlot>,
    storage: Erased<A>,
}

impl<A: Allocator> Drop for ContextLoweringPlan<A> {
    fn drop(&mut self) {
        with alloc = self.storage.handle() {
            self.slots.clear_and_free();
        }
    }
}

impl<A: Allocator + fmt::Debug> fmt::Debug for ContextLoweringPlan<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ContextLoweringPlan")
            .field("position", &self.position)
            .field("explicit_param_count", &self.explicit_param_count)
            .field("slots", &self.slots.as_slice())
            .finish()
    }
}

impl<A: Allocator> ContextLoweringPlan<A> {
    /// Computes the deterministic lowering plan for `clause` given `position` and
    /// `explicit_param_count`.
    pub fn from_clause_in<C: Allocator>(
        clause: &ContextClause<C>,
        position: LoweringPosition,
        explicit_param_count: u32,
        alloc: A,
    ) -> Self {
        let params = clause.params();
        let hidden = Cast::<usize, u32>::truncate(params.len());
        assert!(explicit_param_count <= u32::MAX - hidden, "context ABI parameter count exceeds u32");
        let mut plan = Self { position, explicit_param_count, slots: Vec::new(), storage: Erased::new(alloc) };
        with alloc = plan.storage.handle() { plan.slots.reserve_exact(params.len()); }
        let reg_limit = Cast::<u8, u32>::widen(ABI_REGISTER_SLOTS);

        for (ordinal, &param) in (0..hidden).zip(params) {
            let abi_param_index = match position {
                LoweringPosition::Leading => ordinal,
                LoweringPosition::Trailing => explicit_param_count + ordinal,
            };
            let passing_mode = if abi_param_index < reg_limit {
                let reg = Cast::<u32, u8>::truncate(abi_param_index);
                ContextPassMode::Register(reg)
            } else {
                ContextPassMode::StackSlot(abi_param_index - reg_limit)
            };
            with alloc = plan.storage.handle() {
                plan.slots.push(LoweredContextSlot { param, abi_param_index, passing_mode });
            }
        }

        plan
    }

    /// Placement of hidden context parameters (`Leading` or `Trailing`).
    #[inline]
    pub const fn position(&self) -> LoweringPosition {
        self.position
    }

    /// Number of user-written explicit parameters.
    #[inline]
    pub const fn explicit_param_count(&self) -> u32 {
        self.explicit_param_count
    }

    /// Total ABI parameter count (explicit + hidden context parameters).
    #[inline]
    pub fn total_abi_params(&self) -> u32 {
        let ctx_len = Cast::<usize, u32>::truncate(self.slots.len());
        self.explicit_param_count + ctx_len
    }

    /// Maps an explicit source parameter index (`0..explicit_param_count`) to its lowered ABI index.
    #[inline]
    pub fn explicit_param_abi_index(&self, explicit_idx: u32) -> Option<u32> {
        if explicit_idx >= self.explicit_param_count {
            return None;
        }
        match self.position {
            LoweringPosition::Leading => {
                let ctx_len = Cast::<usize, u32>::truncate(self.slots.len());
                Some(ctx_len + explicit_idx)
            }
            LoweringPosition::Trailing => Some(explicit_idx),
        }
    }

    /// Canonical lowered context slots in sorted [`Ty`] order.
    #[inline]
    pub fn slots(&self) -> &[LoweredContextSlot] {
        self.slots.as_slice()
    }

    /// O(log N) lookup of the lowered ABI slot for context type `ty`.
    #[inline]
    pub fn slot_for_ty(&self, ty: Ty) -> Option<LoweredContextSlot> {
        let idx = self.slots().binary_search_by_key(&ty, |s| s.param.ty).ok()?;
        self.slots().get(idx).copied()
    }

    /// Always `false`: Blaze context parameters lower strictly to hidden ABI arguments with zero
    /// thread-local storage.
    #[inline]
    pub const fn uses_tls(&self) -> bool {
        false
    }
}

impl<A: Allocator, B: Allocator> PartialEq<ContextLoweringPlan<B>> for ContextLoweringPlan<A> {
    #[inline]
    fn eq(&self, other: &ContextLoweringPlan<B>) -> bool {
        self.position == other.position
            && self.explicit_param_count == other.explicit_param_count
            && self.slots.as_slice() == other.slots.as_slice()
    }
}

impl<A: Allocator> Eq for ContextLoweringPlan<A> {}

/// Unique dense identifier for one active binding in a [`ContextScope`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BindingId(pub u32);

/// One lexical context binding stored on a [`ContextScope`] stack.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScopeBinding {
    /// Unique identifier within the owning [`ContextScope`].
    pub id: BindingId,
    /// Bound parameter descriptor.
    pub param: ContextParam,
    /// Lexical frame depth at which this binding was introduced (`0` = function `using` clause).
    pub depth: u32,
}

/// Result of resolving one required [`ContextParam`] against a [`ContextScope`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ResolvedBinding {
    /// Active lexical binding that satisfies the requirement.
    pub binding: ScopeBinding,
    /// Whether exact matching or `&mut T -> &T` reborrow coercion was used.
    pub coercion: ContextCoercion,
}

/// Lexical stack of active context bindings supporting `with(...)` shadowing, `&mut T -> &T`
/// reborrow coercion, subset satisfaction (`caller_clause ⊇ callee_clause`), ambiguity detection,
/// and `&mut` aliasing rejection.
pub struct ContextScope<A: Allocator> {
    /// Flat stack of bindings across all open lexical frames.
    bindings: Vec<ScopeBinding>,
    /// Start index into `bindings` for each open lexical frame (frame `0` starts at `0`).
    frame_marks: Vec<usize>,
    /// Monotonic counter issuing [`BindingId`]s.
    next_id: u32,
    storage: Erased<A>,
}

impl<A: Allocator> Drop for ContextScope<A> {
    fn drop(&mut self) {
        let alloc = self.storage.handle();
        let _frame_marks = crate::GuardedVec::take_from(&mut self.frame_marks, alloc);
        let _bindings = crate::GuardedVec::take_from(&mut self.bindings, alloc);
    }
}

impl<A: Allocator + fmt::Debug> fmt::Debug for ContextScope<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ContextScope")
            .field("bindings", &self.bindings.as_slice())
            .field("frame_marks", &self.frame_marks.as_slice())
            .field("next_id", &self.next_id)
            .finish()
    }
}

impl<A: Allocator + Copy> ContextScope<A> {
    /// Creates an empty lexical context scope with root frame `0`.
    pub fn new_in(alloc: A) -> Self {
        let mut scope = Self {
            bindings: Vec::new(),
            frame_marks: Vec::new(),
            next_id: 0,
            storage: Erased::new(alloc),
        };
        with alloc = scope.storage.handle() {
            scope.frame_marks.reserve_exact(8);
            scope.frame_marks.push(0);
        }
        scope
    }

    /// Initializes a lexical context scope whose root frame `0` holds the enclosing function's
    /// canonical `using` [`ContextClause`].
    pub fn from_clause_in<C: Allocator>(
        clause: &ContextClause<C>,
        alloc: A,
    ) -> Result<Self, ContextError> {
        let mut scope = Self::new_in(alloc);
        for &param in clause.params() {
            let _ = scope.bind(param)?;
        }
        Ok(scope)
    }
}

impl<A: Allocator> ContextScope<A> {
    /// Number of currently active lexical frames (`>= 1`; `1` means root frame only).
    #[inline]
    pub fn depth(&self) -> u32 {
        Cast::<usize, u32>::truncate(self.frame_marks.len())
    }

    /// Total number of active bindings across all open lexical frames.
    #[inline]
    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Returns `true` iff no bindings are active in any frame.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    /// Pushes a new nested `with(...)` lexical frame, returning the new 0-based frame depth.
    pub fn push_frame(&mut self) -> Result<u32, ContextError> {
        if self.frame_marks.len() >= MAX_SCOPE_DEPTH {
            return Err(ContextError::ScopeDepthExceeded { limit: MAX_SCOPE_DEPTH });
        }
        let new_depth = self.depth();
        with alloc = self.storage.handle() { self.frame_marks.push(self.bindings.len()); }
        Ok(new_depth)
    }

    /// Pops the innermost `with(...)` lexical frame, discarding all bindings introduced in it.
    ///
    /// Returns `false` if only the root frame `0` remains.
    pub fn pop_frame(&mut self) -> bool {
        if self.frame_marks.len() <= 1 {
            return false;
        }
        if let Some(mark) = self.frame_marks.pop() {
            self.bindings.truncate(mark);
            true
        } else {
            false
        }
    }

    /// Adds one context binding to the current innermost lexical frame.
    pub fn bind(&mut self, param: ContextParam) -> Result<BindingId, ContextError> {
        let id = BindingId(self.next_id);
        self.next_id = self.next_id.checked_add(1).ok_or(ContextError::TooManyParams {
            count: Cast::<u32, usize>::widen(self.next_id).saturating_add(1),
            limit: Cast::<u32, usize>::widen(u32::MAX),
        })?;
        let depth = self.depth() - 1;
        with alloc = self.storage.handle() { self.bindings.push(ScopeBinding { id, param, depth }); }
        Ok(id)
    }

    /// Convenience helper: pushes a new `with(...)` lexical frame and binds every entry in `params`.
    pub fn push_with_frame(&mut self, params: &[ContextParam]) -> Result<u32, ContextError> {
        let depth = self.push_frame()?;
        let first_id = self.next_id;
        for &param in params {
            if let Err(err) = self.bind(param) {
                self.pop_frame();
                self.next_id = first_id;
                return Err(err);
            }
        }
        Ok(depth)
    }

    /// Returns the slice of bindings in lexical frame `frame_idx`.
    fn frame_slice(&self, frame_idx: usize) -> &[ScopeBinding] {
        let start = self.frame_marks.as_slice()[frame_idx];
        let end = self.frame_marks.as_slice().get(frame_idx.saturating_add(1)).copied().unwrap_or(self.bindings.len());
        &self.bindings.as_slice()[start..end]
    }

    /// Resolves one required [`ContextParam`] strictly from the lexical stack (innermost frame
    /// outward; never falls back to ambient globals).
    ///
    /// Rules:
    /// - Innermost frame containing any binding of `req.ty` shadows outer frames.
    /// - Within that frame, a unique binding succeeds iff its mutability satisfies `req.mutability`
    ///   (`&mut T -> &T` reborrow coercion permitted) and escape discipline holds.
    /// - If multiple bindings in the same innermost matching frame match `req.ty`, `req.name` may
    ///   disambiguate iff exactly one candidate has the same name; otherwise returns
    ///   [`ContextError::AmbiguousBinding`].
    pub fn resolve(&self, req: ContextParam) -> Result<ResolvedBinding, ContextError> {
        let mut frame_idx = self.frame_marks.len();
        while frame_idx > 0 {
            frame_idx -= 1;
            let frame = self.frame_slice(frame_idx);
            let mut matched: Option<ScopeBinding> = None;
            let mut match_count: usize = 0;
            let mut name_matched: Option<ScopeBinding> = None;
            let mut name_match_count: usize = 0;

            for &binding in frame {
                if binding.param.ty == req.ty {
                    matched = Some(binding);
                    match_count += 1;
                    if req.name.is_some() && binding.param.name == req.name {
                        name_matched = Some(binding);
                        name_match_count += 1;
                    }
                }
            }

            if match_count == 0 {
                continue;
            }

            let chosen = if match_count == 1 {
                match matched {
                    Some(b) => b,
                    None => return Err(ContextError::MissingContext { required: req.ty }),
                }
            } else if name_match_count == 1 {
                match name_matched {
                    Some(b) => b,
                    None => return Err(ContextError::AmbiguousBinding { ty: req.ty }),
                }
            } else {
                return Err(ContextError::AmbiguousBinding { ty: req.ty });
            };

            let Some(coercion) = chosen.param.mutability_coercion(req.mutability) else {
                return Err(ContextError::MissingContext { required: req.ty });
            };
            if chosen.param.non_escaping && !req.non_escaping {
                return Err(ContextError::EscapesScope { ty: req.ty });
            }
            return Ok(ResolvedBinding { binding: chosen, coercion });
        }

        Err(ContextError::MissingContext { required: req.ty })
    }

    /// Arena-aware lexical resolution inspecting [`Tys::ty_kind`] so an active binding of type
    /// `&'a mut T` satisfies a requirement of type `&'b T` via [`ContextCoercion::ReborrowMutToShared`].
    pub fn resolve_in_tys(
        &self,
        tys: &Tys<'_>,
        req: ContextParam,
    ) -> Result<ResolvedBinding, ContextError> {
        let (req_base, req_region, req_mut) = unwrap_ref_in_tys(tys, req);
        if req_region.is_some() && req.is_mut() && req_mut == Mutability::Not {
            return Err(ContextError::MissingContext { required: req.ty });
        }
        let mut frame_idx = self.frame_marks.len();
        while frame_idx > 0 {
            frame_idx -= 1;
            let frame = self.frame_slice(frame_idx);
            let mut matched: Option<(ScopeBinding, Mutability)> = None;
            let mut match_count: usize = 0;
            let mut name_matched: Option<(ScopeBinding, Mutability)> = None;
            let mut name_match_count: usize = 0;

            for &binding in frame {
                let (avail_base, avail_region, avail_mut) = unwrap_ref_in_tys(tys, binding.param);
                if avail_base == req_base && avail_region.is_some() == req_region.is_some() {
                    matched = Some((binding, avail_mut));
                    match_count += 1;
                    if req.name.is_some() && binding.param.name == req.name {
                        name_matched = Some((binding, avail_mut));
                        name_match_count += 1;
                    }
                }
            }

            if match_count == 0 {
                continue;
            }

            let (chosen, chosen_mut) = if match_count == 1 {
                match matched {
                    Some(pair) => pair,
                    None => return Err(ContextError::MissingContext { required: req.ty }),
                }
            } else if name_match_count == 1 {
                match name_matched {
                    Some(pair) => pair,
                    None => return Err(ContextError::AmbiguousBinding { ty: req.ty }),
                }
            } else {
                return Err(ContextError::AmbiguousBinding { ty: req.ty });
            };

            if req_mut == Mutability::Mut && !chosen.param.is_mut() {
                return Err(ContextError::MissingContext { required: req.ty });
            }
            let coercion = match (chosen_mut, req_mut) {
                (Mutability::Not, Mutability::Not) | (Mutability::Mut, Mutability::Mut) => {
                    ContextCoercion::Exact
                }
                (Mutability::Mut, Mutability::Not) => ContextCoercion::ReborrowMutToShared,
                (Mutability::Not, Mutability::Mut) => {
                    return Err(ContextError::MissingContext { required: req.ty });
                }
            };
            // Only 'static is known to outlive an unrelated parameter. A
            // non-escaping mutable-to-shared reborrow gets a fresh lifetime.
            let (_, region, _) = unwrap_ref_in_tys(tys, chosen.param);
            if region != req_region
                && ((coercion == ContextCoercion::Exact && region != Some(Region::STATIC))
                    || !req.non_escaping
                    || req_region == Some(Region::STATIC))
            {
                return Err(ContextError::EscapesScope { ty: req.ty });
            }
            if chosen.param.non_escaping && !req.non_escaping {
                return Err(ContextError::EscapesScope { ty: req.ty });
            }
            return Ok(ResolvedBinding { binding: chosen, coercion });
        }

        Err(ContextError::MissingContext { required: req.ty })
    }

    /// Resolves every required parameter in a canonical [`ContextClause`] and verifies that no
    /// active binding is borrowed simultaneously with conflicting `&mut` aliasing.
    pub fn resolve_clause_in<'a, C: Allocator>(
        &self,
        callee: &ContextClause<C>,
        alloc: Alloc<'a>,
    ) -> Result<GuardedVec<'a, ResolvedBinding>, ContextError> {
        self.resolve_params_in(callee.params(), alloc)
    }

    /// Resolves a list of (possibly non-deduplicated) [`ContextParam`] requirements at one call
    /// site, rejecting any simultaneous overlapping `&mut` borrow of the same [`BindingId`] with
    /// [`ContextError::MutAliasing`].
    pub fn resolve_params_in<'a>(
        &self,
        reqs: &[ContextParam],
        alloc: Alloc<'a>,
    ) -> Result<GuardedVec<'a, ResolvedBinding>, ContextError> {
        let mut resolved = GuardedVec::<ResolvedBinding>::with_capacity_in(reqs.len(), alloc);
        for &req in reqs {
            let hit = self.resolve(req)?;
            // Enforce Rust's XOR-aliasing rule across all resolved bindings at this call site:
            // two simultaneous borrows of the same `BindingId` conflict iff at least one is `Mut`.
            for (prev_idx, prev) in resolved.as_slice().iter().enumerate() {
                if prev.binding.id == hit.binding.id {
                    let prev_mut = reqs.get(prev_idx).is_some_and(|p| p.is_mut());
                    if prev_mut || req.is_mut() {
                        return Err(ContextError::MutAliasing { ty: req.ty });
                    }
                }
            }
            resolved.push(hit);
        }
        Ok(resolved)
    }

    /// Checks without allocating whether the active lexical scope satisfies every requirement in
    /// `callee` (`scope ⊇ callee`).
    pub fn satisfies_clause<C: Allocator>(
        &self,
        callee: &ContextClause<C>,
    ) -> Result<(), ContextError> {
        for &req in callee.params() {
            let _ = self.resolve(req)?;
        }
        Ok(())
    }

    /// Checks whether escaping a value of type `ty` would violate a `non_escaping` active binding.
    pub fn check_escape(&self, ty: Ty) -> Result<(), ContextError> {
        let mut frame_idx = self.frame_marks.len();
        while frame_idx > 0 {
            frame_idx -= 1;
            let frame = self.frame_slice(frame_idx);
            let mut found = false;
            for &binding in frame {
                if binding.param.ty == ty {
                    found = true;
                    if binding.param.non_escaping {
                        return Err(ContextError::EscapesScope { ty });
                    }
                }
            }
            if found {
                return Ok(());
            }
        }
        Ok(())
    }

    /// Materializes the flattened effective [`ContextClause`] currently visible from this scope
    /// (innermost bindings shadow outer ones; intra-frame duplicates are rejected as ambiguous).
    pub fn effective_clause_in<B: Allocator>(
        &self,
        alloc: B,
    ) -> Result<ContextClause<B>, ContextError> {
        let mut out = ContextClause::empty_in(alloc);
        let mut frame_idx = self.frame_marks.len();
        while frame_idx > 0 {
            frame_idx -= 1;
            let frame = self.frame_slice(frame_idx);
            for (idx, &binding) in frame.iter().enumerate() {
                // Detect intra-frame duplicates (ambiguity within one lexical frame).
                for &other in &frame[idx + 1..] {
                    if other.param.ty == binding.param.ty {
                        return Err(ContextError::AmbiguousBinding { ty: binding.param.ty });
                    }
                }
                // Inner frames already inserted take precedence over outer frames (shadowing).
                if !out.contains(binding.param.ty) {
                    out.insert(binding.param)?;
                }
            }
        }
        Ok(out)
    }
}

/// Preserve reference shape and pointee authority independently of binding access.
fn unwrap_ref_in_tys(tys: &Tys<'_>, param: ContextParam) -> (Ty, Option<Region>, Mutability) {
    if let TyKind::Ref(region, inner, ref_mut) = tys.ty_kind(param.ty) {
        (inner, Some(region), ref_mut)
    } else {
        (param.ty, None, param.mutability)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ABI_REGISTER_SLOTS, ContextClause, ContextCoercion, ContextError, ContextLoweringPlan,
        ContextParam, ContextPassMode, ContextScope, LoweringPosition,
    };
    use crate::cx::TyCx;
    use crate::ids::{Def, List, Mutability, Region, Ty, UintTy};

    fn expect_ok<T, E: core::fmt::Debug>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(e) => panic!("{msg}: unexpected Err({e:?})"),
        }
    }

    #[test]
    fn arena_resolution_never_upgrades_or_moves_shared_references() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let ty = Ty::uint(UintTy::U32);
        let local = cx.tys.re_early_param(0);
        let shared = cx.tys.reference(local, ty, Mutability::Not);
        let unique = cx.tys.reference(local, ty, Mutability::Mut);
        let other = cx.tys.re_early_param(1);
        let unrelated = cx.tys.reference(other, ty, Mutability::Not);
        let static_ref = cx.tys.reference(Region::STATIC, ty, Mutability::Not);
        let mut scope = ContextScope::new_in(alloc);
        expect_ok(scope.bind(ContextParam::mutable(shared)), "mutable binding of &T");
        for req in [ContextParam::shared(ty), ContextParam::mutable(unique)] {
            assert_eq!(
                scope.resolve_in_tys(&cx.tys, req),
                Err(ContextError::MissingContext { required: req.ty })
            );
        }
        assert_eq!(
            scope.resolve_in_tys(&cx.tys, ContextParam::shared(unrelated)),
            Err(ContextError::EscapesScope { ty: unrelated })
        );
        assert_eq!(
            scope.resolve_in_tys(&cx.tys, ContextParam::shared(static_ref)),
            Err(ContextError::EscapesScope { ty: static_ref })
        );
        let mut global = ContextScope::new_in(alloc);
        expect_ok(global.bind(ContextParam::shared(static_ref)), "static reference");
        assert!(global.resolve_in_tys(&cx.tys, ContextParam::shared(shared)).is_ok());
        let mut restricted = ContextScope::new_in(alloc);
        expect_ok(restricted.bind(ContextParam::shared(unique)), "shared binding of &mut T");
        assert!(restricted.resolve_in_tys(&cx.tys, ContextParam::mutable(unique)).is_err());
    }

    #[test]
    fn conflicting_names_cannot_collapse_to_one_implicit_argument() {
        let alloc = blaze_own::testing::heap().alloc();
        let ty = Ty::uint(UintTy::U32);
        let clause = |name| expect_ok(
            ContextClause::from_params_in(&[ContextParam::named(name, ty, Mutability::Not)], alloc),
            "named parameter",
        );
        assert_eq!(clause(1).union_in(&clause(2), alloc), Err(ContextError::AmbiguousBinding { ty }));
    }

    #[test]
    fn binding_exhaustion_does_not_publish_partial_frames() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut scope = ContextScope::new_in(alloc);
        scope.next_id = u32::MAX - 1;
        let param = ContextParam::shared(Ty::uint(UintTy::U32));
        assert!(matches!(scope.push_with_frame(&[param, param]), Err(ContextError::TooManyParams { .. })));
        assert!(scope.is_empty());
        assert_eq!(scope.depth(), 1);
        assert_eq!(scope.next_id, u32::MAX - 1);
    }

    #[test]
    #[should_panic(expected = "context ABI parameter count exceeds u32")]
    fn rejects_aliased_abi_slots() {
        let alloc = blaze_own::testing::heap().alloc();
        let clause = expect_ok(
            ContextClause::from_params_in(&[ContextParam::shared(Ty::uint(UintTy::U32))], alloc),
            "context parameter",
        );
        let _ = clause.lowering_plan_in(LoweringPosition::Trailing, u32::MAX, alloc);
    }

    #[test]
    fn canonical_clause_order_independence_and_duplicate_rejection() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let cx_ty = cx.tys.adt(Def(10), List::EMPTY);
        let alloc_ty = cx.tys.adt(Def(11), List::EMPTY);
        let clock_ty = cx.tys.adt(Def(12), List::EMPTY);

        let p_cx = ContextParam::shared(cx_ty);
        let p_alloc = ContextParam::shared(alloc_ty);
        let p_clock = ContextParam::shared(clock_ty);

        let clause_a = expect_ok(
            ContextClause::from_params_in(&[p_clock, p_cx, p_alloc], alloc),
            "clause_a",
        );
        let clause_b = expect_ok(
            ContextClause::from_params_in(&[p_cx, p_alloc, p_clock], alloc),
            "clause_b",
        );
        assert_eq!(clause_a, clause_b);
        assert_eq!(clause_a.len(), 3);
        assert_eq!(clause_a.params()[0].ty, cx_ty);
        assert_eq!(clause_a.params()[1].ty, alloc_ty);
        assert_eq!(clause_a.params()[2].ty, clock_ty);

        // Duplicate type in the same clause is rejected.
        let dup = ContextClause::from_params_in(&[p_cx, ContextParam::mutable(cx_ty)], alloc);
        assert_eq!(dup, Err(ContextError::DuplicateType { ty: cx_ty }));

        // Region-erased canonicalization detects `&'static u32` vs `&'param0 u32` collision.
        let u32_ty = Ty::uint(UintTy::U32);
        let r_static = cx.tys.reference(Region::STATIC, u32_ty, Mutability::Not);
        let re0 = cx.tys.re_early_param(0);
        let r_param = cx.tys.reference(re0, u32_ty, Mutability::Not);
        let erased_dup = ContextClause::from_params_erased_in(
            &mut cx,
            &[ContextParam::shared(r_static), ContextParam::shared(r_param)],
            alloc,
            alloc,
        );
        assert!(matches!(erased_dup, Err(ContextError::DuplicateType { .. })));
    }

    #[test]
    fn lexical_shadowing_and_reborrow_coercion() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let frame_ty = cx.tys.adt(Def(20), List::EMPTY);
        let state_ty = cx.tys.adt(Def(21), List::EMPTY);

        let mut scope = ContextScope::new_in(alloc);
        let outer_frame = expect_ok(scope.bind(ContextParam::named(1, frame_ty, Mutability::Not)), "bind outer frame");
        let outer_state = expect_ok(scope.bind(ContextParam::mutable(state_ty)), "bind outer state");

        // Outer `&mut State` satisfies `&State` via `&mut T -> &T` reborrow coercion!
        let reborrowed = expect_ok(scope.resolve(ContextParam::shared(state_ty)), "reborrow state");
        assert_eq!(reborrowed.binding.id, outer_state);
        assert_eq!(reborrowed.coercion, ContextCoercion::ReborrowMutToShared);

        // Exact match for `&mut State`.
        let exact_mut = expect_ok(scope.resolve(ContextParam::mutable(state_ty)), "exact mut state");
        assert_eq!(exact_mut.binding.id, outer_state);
        assert_eq!(exact_mut.coercion, ContextCoercion::Exact);

        // Push inner `with(frame = inner_frame)` frame: shadows `frame_ty`, preserves `state_ty`.
        let inner_depth = expect_ok(scope.push_frame(), "push inner frame");
        assert_eq!(inner_depth, 1);
        let inner_frame = expect_ok(scope.bind(ContextParam::named(2, frame_ty, Mutability::Not)), "bind inner frame");

        let resolved_inner = expect_ok(scope.resolve(ContextParam::shared(frame_ty)), "resolve shadowed frame");
        assert_eq!(resolved_inner.binding.id, inner_frame);
        assert_eq!(resolved_inner.binding.depth, 1);
        assert_eq!(resolved_inner.coercion, ContextCoercion::Exact);

        // Shadowing `&mut State` with shared `&State` narrows authority: requiring `&mut State`
        // inside the inner scope must NOT silently bypass the inner shadow!
        let _inner_ro_state = expect_ok(scope.bind(ContextParam::shared(state_ty)), "bind inner ro state");
        assert_eq!(
            scope.resolve(ContextParam::mutable(state_ty)),
            Err(ContextError::MissingContext { required: state_ty })
        );
        assert!(scope.resolve(ContextParam::shared(state_ty)).is_ok());

        // Pop inner frame: outer `frame_ty` and `&mut State` are restored!
        assert!(scope.pop_frame());
        let restored_frame = expect_ok(scope.resolve(ContextParam::shared(frame_ty)), "resolve restored frame");
        assert_eq!(restored_frame.binding.id, outer_frame);
        assert_eq!(restored_frame.binding.depth, 0);
        let restored_mut = expect_ok(scope.resolve(ContextParam::mutable(state_ty)), "resolve restored mut");
        assert_eq!(restored_mut.binding.id, outer_state);
    }

    #[test]
    fn arena_ref_mut_to_shared_reborrow_coercion() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let state_adt = cx.tys.adt(Def(30), List::EMPTY);
        let re_a = cx.tys.re_early_param(0);
        let re_b = cx.tys.re_early_param(1);
        let ref_mut_state = cx.tys.reference(re_a, state_adt, Mutability::Mut);
        let ref_shared_state = cx.tys.reference(re_b, state_adt, Mutability::Not);

        let mut scope = ContextScope::new_in(alloc);
        let bid = expect_ok(scope.bind(ContextParam::mutable(ref_mut_state)), "bind &mut State");

        let hit = expect_ok(
            scope.resolve_in_tys(&cx.tys, ContextParam::shared(ref_shared_state)),
            "reborrow &'a mut State -> &'b State",
        );
        assert_eq!(hit.binding.id, bid);
        assert_eq!(hit.coercion, ContextCoercion::ReborrowMutToShared);
    }

    #[test]
    fn subset_satisfaction_and_escape_discipline() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let cx_ty = cx.tys.adt(Def(40), List::EMPTY);
        let alloc_ty = cx.tys.adt(Def(41), List::EMPTY);
        let clock_ty = cx.tys.adt(Def(42), List::EMPTY);
        let net_ty = cx.tys.adt(Def(43), List::EMPTY);

        let caller = expect_ok(
            ContextClause::from_params_in(
                &[
                    ContextParam::shared(cx_ty),
                    ContextParam::mutable(alloc_ty),
                    ContextParam::shared(clock_ty),
                ],
                alloc,
            ),
            "caller clause",
        );

        // Callee needs a subset (`cx` shared + `alloc` shared via reborrow).
        let callee_ok = expect_ok(
            ContextClause::from_params_in(
                &[ContextParam::shared(alloc_ty), ContextParam::shared(cx_ty)],
                alloc,
            ),
            "callee_ok",
        );
        assert_eq!(caller.satisfies(&callee_ok), Ok(()));

        // Callee needs `net_ty` which caller lacks -> MissingContext.
        let callee_missing = expect_ok(
            ContextClause::from_params_in(&[ContextParam::shared(net_ty)], alloc),
            "callee_missing",
        );
        assert_eq!(
            caller.satisfies(&callee_missing),
            Err(ContextError::MissingContext { required: net_ty })
        );

        // Callee needs `&mut Cx`, caller only has `&Cx` -> MissingContext.
        let callee_needs_mut = expect_ok(
            ContextClause::from_params_in(&[ContextParam::mutable(cx_ty)], alloc),
            "callee_needs_mut",
        );
        assert_eq!(
            caller.satisfies(&callee_needs_mut),
            Err(ContextError::MissingContext { required: cx_ty })
        );

        // Callee allows `cx` to escape (`non_escaping = false`), caller's `cx` is `non_escaping` -> EscapesScope.
        let callee_escapes = expect_ok(
            ContextClause::from_params_in(
                &[ContextParam::shared(cx_ty).with_non_escaping(false)],
                alloc,
            ),
            "callee_escapes",
        );
        assert_eq!(
            caller.satisfies(&callee_escapes),
            Err(ContextError::EscapesScope { ty: cx_ty })
        );
    }

    #[test]
    fn ambiguity_rejection_and_mut_aliasing_rejection() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let db_ty = cx.tys.adt(Def(50), List::EMPTY);
        let state_ty = cx.tys.adt(Def(51), List::EMPTY);

        let mut scope = ContextScope::new_in(alloc);
        let primary = expect_ok(scope.bind(ContextParam::named(101, db_ty, Mutability::Not)), "bind primary");
        let _replica = expect_ok(scope.bind(ContextParam::named(102, db_ty, Mutability::Not)), "bind replica");

        // Unnamed lookup sees two `db_ty` bindings in the same frame -> AmbiguousBinding.
        assert_eq!(
            scope.resolve(ContextParam::shared(db_ty)),
            Err(ContextError::AmbiguousBinding { ty: db_ty })
        );

        // Unique name match disambiguates cleanly.
        let disambiguated = expect_ok(
            scope.resolve(ContextParam::named(101, db_ty, Mutability::Not)),
            "disambiguate primary",
        );
        assert_eq!(disambiguated.binding.id, primary);

        // `&mut` aliasing rejection when two call requirements borrow the same mutable binding.
        let _st = expect_ok(scope.bind(ContextParam::mutable(state_ty)), "bind mut state");
        let double_mut = scope.resolve_params_in(
            &[ContextParam::mutable(state_ty), ContextParam::mutable(state_ty)],
            alloc,
        );
        assert_eq!(double_mut, Err(ContextError::MutAliasing { ty: state_ty }));

        // Mutable + shared simultaneous borrow of the same binding is also rejected.
        let mut_and_shared = scope.resolve_params_in(
            &[ContextParam::mutable(state_ty), ContextParam::shared(state_ty)],
            alloc,
        );
        assert_eq!(mut_and_shared, Err(ContextError::MutAliasing { ty: state_ty }));

        // Two shared reborrows of the same binding are valid!
        let two_shared = expect_ok(
            scope.resolve_params_in(
                &[ContextParam::shared(state_ty), ContextParam::shared(state_ty)],
                alloc,
            ),
            "two shared reborrows",
        );
        let hits = two_shared.as_slice();
        assert_eq!(hits.len(), 2);
        assert!(hits.iter().all(|hit| hit.coercion == ContextCoercion::ReborrowMutToShared));
    }

    #[test]
    fn deterministic_register_arg_lowering_plan_zero_tls() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let t0 = cx.tys.adt(Def(60), List::EMPTY);
        let t1 = cx.tys.adt(Def(61), List::EMPTY);
        let t2 = cx.tys.adt(Def(62), List::EMPTY);

        // Two clauses written in opposite source orders produce identical lowering plans.
        let clause_a = expect_ok(
            ContextClause::from_params_in(
                &[ContextParam::shared(t2), ContextParam::shared(t0), ContextParam::mutable(t1)],
                alloc,
            ),
            "clause_a",
        );
        let clause_b = expect_ok(
            ContextClause::from_params_in(
                &[ContextParam::mutable(t1), ContextParam::shared(t2), ContextParam::shared(t0)],
                alloc,
            ),
            "clause_b",
        );

        let plan_lead_a =
            ContextLoweringPlan::from_clause_in(&clause_a, LoweringPosition::Leading, 2, alloc);
        let plan_lead_b =
            ContextLoweringPlan::from_clause_in(&clause_b, LoweringPosition::Leading, 2, alloc);
        assert_eq!(plan_lead_a, plan_lead_b);
        assert!(!plan_lead_a.uses_tls());
        assert_eq!(plan_lead_a.total_abi_params(), 5);
        assert_eq!(plan_lead_a.explicit_param_abi_index(0), Some(3));
        assert_eq!(plan_lead_a.explicit_param_abi_index(1), Some(4));
        assert_eq!(plan_lead_a.explicit_param_abi_index(2), None);

        let s0 = plan_lead_a.slot_for_ty(t0);
        let s1 = plan_lead_a.slot_for_ty(t1);
        let s2 = plan_lead_a.slot_for_ty(t2);
        assert_eq!(s0.map(|s| (s.abi_param_index, s.passing_mode)), Some((0, ContextPassMode::Register(0))));
        assert_eq!(s1.map(|s| (s.abi_param_index, s.passing_mode)), Some((1, ContextPassMode::Register(1))));
        assert_eq!(s2.map(|s| (s.abi_param_index, s.passing_mode)), Some((2, ContextPassMode::Register(2))));

        // Trailing placement with 7 explicit params spills context slots past `ABI_REGISTER_SLOTS` (8)
        // deterministically to StackSlot(0), StackSlot(1).
        let plan_trail =
            ContextLoweringPlan::from_clause_in(&clause_a, LoweringPosition::Trailing, 7, alloc);
        assert_eq!(plan_trail.explicit_param_abi_index(0), Some(0));
        assert_eq!(plan_trail.explicit_param_abi_index(6), Some(6));
        assert_eq!(
            plan_trail.slot_for_ty(t0).map(|s| (s.abi_param_index, s.passing_mode)),
            Some((7, ContextPassMode::Register(ABI_REGISTER_SLOTS - 1)))
        );
        assert_eq!(
            plan_trail.slot_for_ty(t1).map(|s| (s.abi_param_index, s.passing_mode)),
            Some((8, ContextPassMode::StackSlot(0)))
        );
        assert_eq!(
            plan_trail.slot_for_ty(t2).map(|s| (s.abi_param_index, s.passing_mode)),
            Some((9, ContextPassMode::StackSlot(1)))
        );
    }
}
