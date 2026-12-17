//! Lexical Context Parameter Type-Checking & Call-Site Resolution (`blaze-typeck::rules::context`).
//!
//! Resolves every required `using` parameter at call sites strictly from the active lexical
//! [`ContextEnv`] backed by [`blaze_ty::context_ty`]:
//!
//! - **Rule 75 (nothing ambient)**: missing contexts always produce a [`ContextDiagnostic`]
//!   ([`ContextDiagKind::MissingContext`]); the checker never falls back to ambient globals or TLS.
//! - **Lexical shadowing (`with(...)`)**: [`check_with_block`] pushes a bounded lexical frame
//!   (Rule 18), checks the nested block, pops the frame unconditionally on exit, and refuses
//!   non-escaping contexts that escape the block.
//! - **Soundness**: enforces unique disambiguation in the innermost matching frame, supports
//!   `&mut T -> &T` reborrow coercion, rejects simultaneous overlapping `&mut` borrows (both
//!   between implicit `using` arguments and between explicit call arguments and implicit `using`
//!   arguments), and lowers every resolved argument to its deterministic hidden ABI parameter
//!   slot from [`ContextLoweringPlan`].

use core::fmt;

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_ty::Mutability;
use blaze_ty::context_ty::{
    BindingId, ContextClause, ContextCoercion, ContextError, ContextLoweringPlan, ContextParam,
    ContextPassMode, ContextScope, LoweringPosition, MAX_CONTEXT_PARAMS, ty_from_raw,
};

use crate::ids::{ExprId, ItemKey, Mutbl, Name};
use crate::rules::using_regions::UsingMissingWitness;
use crate::ty::Ty;

/// Converts a `blaze-typeck` [`Ty`] handle to a `blaze-ty` key handle losslessly.
#[inline]
const fn to_bt_ty(ty: Ty) -> blaze_ty::Ty {
    ty_from_raw(ty.0)
}

/// Converts a `blaze-ty` key handle back to a `blaze-typeck` [`Ty`] handle losslessly.
#[inline]
const fn from_bt_ty(ty: blaze_ty::Ty) -> Ty {
    Ty(ty.index())
}

/// Converts `blaze-typeck` [`Mutbl`] to `blaze-ty` [`Mutability`].
#[inline]
const fn to_bt_mut(mutbl: Mutbl) -> Mutability {
    match mutbl {
        Mutbl::Not => Mutability::Not,
        Mutbl::Mut => Mutability::Mut,
    }
}

/// Where an active lexical context binding in [`ContextEnv`] was introduced.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContextBindingOrigin {
    /// Incoming `using` parameter of the enclosing function signature at canonical index `param_index`.
    FnUsingParam { owner: ItemKey, param_index: u32 },
    /// Introduced by a lexical `with(...)` block expression.
    WithExpr { with_expr: ExprId, value_expr: ExprId },
}

/// One binding declared in the header of a `with(name = expr, ...)` block.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WithBinding {
    /// Optional explicit binding name (e.g., `alloc` in `with(alloc = frame)`).
    pub name: Option<Name>,
    /// Settled type of the bound context expression.
    pub ty: Ty,
    /// Access mutability (`Mutbl::Not` for shared/copyable handle, `Mutbl::Mut` for `&mut`).
    pub mutbl: Mutbl,
    /// Whether this binding is scoped / non-escaping (default `true`).
    pub non_escaping: bool,
    /// Expression providing the context value.
    pub value_expr: ExprId,
}

impl WithBinding {
    /// Constructs a named, non-escaping shared `with(name = value_expr)` binding.
    #[inline]
    pub const fn named_shared(name: Name, ty: Ty, value_expr: ExprId) -> Self {
        Self { name: Some(name), ty, mutbl: Mutbl::Not, non_escaping: true, value_expr }
    }

    /// Constructs a named, non-escaping mutable `with(name = &mut value_expr)` binding.
    #[inline]
    pub const fn named_mut(name: Name, ty: Ty, value_expr: ExprId) -> Self {
        Self { name: Some(name), ty, mutbl: Mutbl::Mut, non_escaping: true, value_expr }
    }

    /// Constructs an unnamed, non-escaping shared `with(value_expr)` binding.
    #[inline]
    pub const fn shared(ty: Ty, value_expr: ExprId) -> Self {
        Self { name: None, ty, mutbl: Mutbl::Not, non_escaping: true, value_expr }
    }

    /// Constructs an unnamed, non-escaping mutable `with(&mut value_expr)` binding.
    #[inline]
    pub const fn mutable(ty: Ty, value_expr: ExprId) -> Self {
        Self { name: None, ty, mutbl: Mutbl::Mut, non_escaping: true, value_expr }
    }

    /// Converts this binding into its canonical [`ContextParam`].
    #[inline]
    pub const fn to_context_param(self) -> ContextParam {
        ContextParam::new(
            match self.name {
                Some(n) => Some(n.0),
                None => None,
            },
            to_bt_ty(self.ty),
            to_bt_mut(self.mutbl),
            self.non_escaping,
        )
    }
}

/// One required `using` context parameter on a function signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ContextReq {
    /// Optional parameter name in the callee's `using` clause.
    pub name: Option<Name>,
    /// Required context type.
    pub ty: Ty,
    /// Required access mutability (`Mutbl::Not` or `Mutbl::Mut`).
    pub mutbl: Mutbl,
    /// Whether the callee guarantees the context does not escape (`true` for scoped contexts).
    pub non_escaping: bool,
}

impl ContextReq {
    /// Shared/copyable non-escaping requirement (`using alloc: Alloc`).
    #[inline]
    pub const fn shared(ty: Ty) -> Self {
        Self { name: None, ty, mutbl: Mutbl::Not, non_escaping: true }
    }

    /// Exclusive mutable non-escaping requirement (`using state: &mut State`).
    #[inline]
    pub const fn mutable(ty: Ty) -> Self {
        Self { name: None, ty, mutbl: Mutbl::Mut, non_escaping: true }
    }

    /// Named non-escaping requirement.
    #[inline]
    pub const fn named(name: Name, ty: Ty, mutbl: Mutbl) -> Self {
        Self { name: Some(name), ty, mutbl, non_escaping: true }
    }

    /// Returns a copy with `non_escaping` set explicitly.
    #[inline]
    pub const fn with_non_escaping(self, non_escaping: bool) -> Self {
        Self { non_escaping, ..self }
    }

    /// Returns `true` iff this requirement demands exclusive mutable access.
    #[inline]
    pub const fn is_mut(self) -> bool {
        matches!(self.mutbl, Mutbl::Mut)
    }

    /// Converts this requirement into its canonical [`ContextParam`].
    #[inline]
    pub const fn to_context_param(self) -> ContextParam {
        ContextParam::new(
            match self.name {
                Some(n) => Some(n.0),
                None => None,
            },
            to_bt_ty(self.ty),
            to_bt_mut(self.mutbl),
            self.non_escaping,
        )
    }
}

/// An explicit argument at a call site that borrows an active lexical context binding, checked
/// against implicit `using` arguments to reject `&mut` double-borrows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExplicitBorrow {
    /// Active lexical context binding borrowed by an explicit argument expression.
    pub binding_id: BindingId,
    /// Mutability of the explicit borrow (`Mutbl::Not` for `&`, `Mutbl::Mut` for `&mut`).
    pub mutbl: Mutbl,
}

/// One resolved implicit context argument threaded at a call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ResolvedContextArg {
    /// Callee's required context parameter.
    pub required: ContextReq,
    /// Active lexical binding selected from [`ContextEnv`].
    pub binding_id: BindingId,
    /// Provenance of the selected binding (enclosing `using` param or `with(...)` expr).
    pub origin: ContextBindingOrigin,
    /// 0-based lexical scope depth where the binding was declared.
    pub lexical_depth: u32,
    /// Exact match or `&mut T -> &T` reborrow coercion.
    pub coercion: ContextCoercion,
    /// Deterministic hidden ABI parameter index assigned by [`ContextLoweringPlan`].
    pub abi_param_index: u32,
    /// Deterministic register or stack passing slot (zero TLS).
    pub passing_mode: ContextPassMode,
}

/// Specific cause of a lexical context type-checking diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContextDiagKind {
    Allocation(crate::AllocationCause),
    /// Callee required a context type not present (or lacking `&mut`) in the lexical [`ContextEnv`].
    MissingContext { required: Ty, param_name: Option<Name> },
    /// Multiple bindings in the innermost matching lexical frame matched `ty` ambiguously.
    AmbiguousBinding { ty: Ty },
    /// Duplicate context type in the same `using` clause or `with(...)` header.
    DuplicateContext { ty: Ty },
    /// Simultaneous conflicting `&mut` borrow of the same context binding at a call site or `with`.
    MutAliasing { ty: Ty, binding_id: Option<BindingId> },
    /// A non-escaping lexical context value attempted to escape its defining scope.
    EscapesScope { ty: Ty },
    /// Lexical `with(...)` nesting exceeded `MAX_SCOPE_DEPTH` (Rule 18).
    ScopeDepthExceeded { limit: usize },
    /// Callee `using` clause exceeded `MAX_CONTEXT_PARAMS` (Rule 18).
    TooManyContextParams { count: usize, limit: usize },
}

impl ContextDiagKind {
    /// The same `add using` suggestion as a checked call. Anonymous
    /// requirements have no declared name to insert.
    pub fn missing_using(self) -> Option<UsingMissingWitness<Ty>> {
        let Self::MissingContext { required, param_name: Some(name) } = self else {
            return None;
        };
        Some(UsingMissingWitness { name, req_ty: required })
    }

    /// Converts a [`ContextError`] from `blaze-ty` into a structured [`ContextDiagKind`].
    #[inline]
    pub const fn from_context_error(err: ContextError, param_name: Option<Name>) -> Self {
        match err {
            ContextError::DuplicateType { ty } => Self::DuplicateContext { ty: from_bt_ty(ty) },
            ContextError::AmbiguousBinding { ty } => Self::AmbiguousBinding { ty: from_bt_ty(ty) },
            ContextError::MissingContext { required } => {
                Self::MissingContext { required: from_bt_ty(required), param_name }
            }
            ContextError::MutAliasing { ty } => {
                Self::MutAliasing { ty: from_bt_ty(ty), binding_id: None }
            }
            ContextError::EscapesScope { ty } => Self::EscapesScope { ty: from_bt_ty(ty) },
            ContextError::ScopeDepthExceeded { limit } => Self::ScopeDepthExceeded { limit },
            ContextError::TooManyParams { count, limit } => {
                Self::TooManyContextParams { count, limit }
            }
        }
    }
}

impl fmt::Display for ContextDiagKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ContextDiagKind::Allocation(cause) => fmt::Display::fmt(&cause, f),
            ContextDiagKind::MissingContext { required, .. } => {
                write!(
                    f,
                    "missing required lexical context (ty#{}); bind it in a `using` clause or `with(...)` block",
                    required.0
                )
            }
            ContextDiagKind::AmbiguousBinding { ty } => {
                write!(f, "ambiguous lexical context binding for type (ty#{})", ty.0)
            }
            ContextDiagKind::DuplicateContext { ty } => {
                write!(f, "duplicate context binding for type (ty#{})", ty.0)
            }
            ContextDiagKind::MutAliasing { ty, .. } => {
                write!(f, "conflicting `&mut` borrow of lexical context (ty#{})", ty.0)
            }
            ContextDiagKind::EscapesScope { ty } => {
                write!(
                    f,
                    "non-escaping lexical context (ty#{}) cannot escape its defining scope",
                    ty.0
                )
            }
            ContextDiagKind::ScopeDepthExceeded { limit } => {
                write!(f, "lexical `with(...)` nesting exceeded maximum depth of {limit}")
            }
            ContextDiagKind::TooManyContextParams { count, limit } => {
                write!(f, "`using` clause has {count} parameters, exceeding maximum of {limit}")
            }
        }
    }
}

/// Type-checking diagnostic emitted when a call site or `with(...)` block violates lexical context
/// parameter rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ContextDiagnostic {
    /// Call site or `with(...)` expression where the violation occurred.
    pub at: ExprId,
    /// Callee item whose `using` clause failed to resolve, when checked at a call site.
    pub callee: Option<ItemKey>,
    /// Specific context error kind.
    pub kind: ContextDiagKind,
}

impl fmt::Display for ContextDiagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.callee {
            Some(callee) => {
                write!(f, "expr#{} calling item#{}: {}", self.at.0, callee.0, self.kind)
            }
            None => write!(f, "expr#{}: {}", self.at.0, self.kind),
        }
    }
}

impl core::error::Error for ContextDiagnostic {}

/// Complete deterministic resolution result for one call site. Release with `drop_with(alloc)`.
#[derive(Debug, PartialEq, Eq)]
#[blaze::linear]
pub struct CallContextResolution {
    /// Call expression checked.
    pub call_expr: ExprId,
    /// Callee item invoked.
    pub callee: ItemKey,
    /// Resolved implicit context arguments in canonical sorted [`Ty`] order.
    pub args: Vec<ResolvedContextArg>,
    /// Total lowered ABI parameter count (explicit + hidden context args).
    pub total_abi_params: u32,
}

impl DropWith<Alloc<'_>> for CallContextResolution {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.args.drop_with(alloc);
    }
}

/// Lexical context environment maintained while type-checking a function body.
///
/// Wraps [`ContextScope`] with per-binding provenance ([`ContextBindingOrigin`]) so every
/// call-site resolution records the exact enclosing `using` parameter or `with(...)` expression
/// without ever reading ambient global state (Rule 75). Use the same grant for every bind and
/// release the environment with `drop_with(alloc)`.
#[derive(Debug)]
#[blaze::linear]
pub struct ContextEnv<'a> {
    owner: ItemKey,
    scope: ContextScope<Alloc<'a>>,
    /// Parallel provenance table indexed by `BindingId.0`.
    origins: Vec<ContextBindingOrigin>,
}

impl DropWith<Alloc<'_>> for ContextEnv<'_> {
    fn drop_with(#[blaze::consumes] self, alloc: Alloc<'_>) {
        self.origins.drop_with(alloc);
    }
}

impl<'a> ContextEnv<'a> {
    /// Creates an empty lexical context environment for function `owner`.
    pub fn new_in(owner: ItemKey, alloc: Alloc<'a>) -> Self {
        Self {
            owner,
            scope: ContextScope::new_in(alloc),
            origins: Vec::new(),
        }
    }

    /// Creates a lexical context environment seeded with `owner`'s declared `using` parameters
    /// in canonical sorted order.
    pub fn from_fn_using_in(
        owner: ItemKey,
        decl_expr: ExprId,
        using_params: &[ContextReq],
        alloc: Alloc<'a>,
    ) -> Result<Self, ContextDiagnostic> {
        if using_params.len() > MAX_CONTEXT_PARAMS {
            return Err(ContextDiagnostic {
                at: decl_expr,
                callee: Some(owner),
                kind: ContextDiagKind::TooManyContextParams { count: using_params.len(), limit: MAX_CONTEXT_PARAMS },
            });
        }
        let allocation = |cause: blaze_own::AllocFailure| ContextDiagnostic {
            at: decl_expr,
            callee: Some(owner),
            kind: ContextDiagKind::Allocation(cause.into()),
        };
        let mut raw_params = crate::scratch_vec::<ContextParam>(alloc);
        for &req in using_params {
            with alloc = alloc { raw_params.try_push(req.to_context_param()) }.map_err(|r| allocation(r.why))?;
        }
        let clause = ContextClause::from_params_in(raw_params.as_slice(), alloc).map_err(|err| {
            ContextDiagnostic {
                at: decl_expr,
                callee: Some(owner),
                kind: ContextDiagKind::from_context_error(err, None),
            }
        })?;

        let mut env = LinearGuard::new(Self::new_in(owner, alloc), |env| env.drop_with(alloc));
        for (param_index, &param) in (0u32..).zip(clause.params().iter()) {
            env.scope.bind(param).map_err(|err| ContextDiagnostic {
                at: decl_expr,
                callee: Some(owner),
                kind: ContextDiagKind::from_context_error(err, None),
            })?;
            let origin = ContextBindingOrigin::FnUsingParam { owner, param_index };
            with alloc = alloc { env.origins.try_push(origin) }.map_err(|r| allocation(r.why))?;
        }
        Ok(LinearGuard::dismiss(env))
    }

    /// Owner item currently being type-checked.
    #[inline]
    pub const fn owner(&self) -> ItemKey {
        self.owner
    }

    /// Number of active lexical frames (`1` = root function frame only).
    #[inline]
    pub fn depth(&self) -> u32 {
        self.scope.depth()
    }

    /// Underlying [`ContextScope`].
    #[inline]
    pub fn scope(&self) -> &ContextScope<Alloc<'a>> {
        &self.scope
    }

    /// Provenance of lexical binding `id`.
    #[inline]
    pub fn origin_of(&self, id: BindingId) -> Option<ContextBindingOrigin> {
        self.origins.get(blaze_own::blaze_int::idx(id.0)).copied()
    }

    /// Binds one entry in the current innermost lexical frame, returning its [`BindingId`].
    pub fn bind_in_current_frame(
        &mut self,
        with_expr: ExprId,
        binding: WithBinding,
        alloc: Alloc<'a>,
    ) -> Result<BindingId, ContextDiagnostic> {
        let allocation = |cause: blaze_own::AllocFailure| ContextDiagnostic {
            at: with_expr,
            callee: None,
            kind: ContextDiagKind::Allocation(cause.into()),
        };
        // Reserve before bind publishes the next monotonically increasing ID.
        with alloc = alloc { self.origins.try_reserve(1) }.map_err(allocation)?;
        let id = self.scope.bind(binding.to_context_param()).map_err(|err| ContextDiagnostic {
            at: with_expr,
            callee: None,
            kind: ContextDiagKind::from_context_error(err, binding.name),
        })?;
        // ContextScope issues monotonically increasing IDs, even across frame pops.
        let origin = ContextBindingOrigin::WithExpr { with_expr, value_expr: binding.value_expr };
        with alloc = alloc { self.origins.try_push(origin) }.map_err(|r| allocation(r.why))?;
        Ok(id)
    }

    /// Resolves a single [`ContextReq`] from the active lexical environment.
    pub fn resolve_one(
        &self,
        at: ExprId,
        callee: Option<ItemKey>,
        req: ContextReq,
    ) -> Result<(BindingId, ContextBindingOrigin, u32, ContextCoercion), ContextDiagnostic> {
        let resolved = self.scope.resolve(req.to_context_param()).map_err(|err| {
            ContextDiagnostic {
                at,
                callee,
                kind: ContextDiagKind::from_context_error(err, req.name),
            }
        })?;
        let origin = self.origin_of(resolved.binding.id).ok_or(ContextDiagnostic {
            at,
            callee,
            kind: ContextDiagKind::MissingContext { required: req.ty, param_name: req.name },
        })?;
        Ok((resolved.binding.id, origin, resolved.binding.depth, resolved.coercion))
    }
}

/// Type-checks a lexical `with(bindings...) { body }` expression inside `env`:
///
/// 1. Rejects duplicate identical `(ty, name)` bindings and conflicting `&mut` aliases of the
///    same `value_expr` within the `with(...)` header.
/// 2. Pushes a bounded lexical scope frame onto `env` (Rule 18).
/// 3. Executes `body` inside the extended/shadowed lexical scope.
/// 4. Unconditionally pops the frame on exit (whether `body` returns `Ok` or `Err`).
pub fn check_with_block<'a, T>(
    env: &mut ContextEnv<'a>,
    with_expr: ExprId,
    bindings: &[WithBinding],
    alloc: Alloc<'a>,
    body: impl FnOnce(&mut ContextEnv<'a>) -> Result<T, ContextDiagnostic>,
) -> Result<T, ContextDiagnostic> {
    // Validate intra-header invariants before mutating `env`.
    for (i, &b) in bindings.iter().enumerate() {
        for &other in bindings.get(i.saturating_add(1)..).unwrap_or(&[]) {
            if b.value_expr == other.value_expr
                && (matches!(b.mutbl, Mutbl::Mut) || matches!(other.mutbl, Mutbl::Mut))
            {
                return Err(ContextDiagnostic {
                    at: with_expr,
                    callee: None,
                    kind: ContextDiagKind::MutAliasing { ty: b.ty, binding_id: None },
                });
            }
            if b.ty == other.ty && b.name == other.name && b.name.is_some() {
                return Err(ContextDiagnostic {
                    at: with_expr,
                    callee: None,
                    kind: ContextDiagKind::DuplicateContext { ty: b.ty },
                });
            }
        }
    }

    let _depth = env.scope.push_frame().map_err(|err| ContextDiagnostic {
        at: with_expr,
        callee: None,
        kind: ContextDiagKind::from_context_error(err, None),
    })?;

    for &binding in bindings {
        if let Err(diag) = env.bind_in_current_frame(with_expr, binding, alloc) {
            let _ = env.scope.pop_frame();
            return Err(diag);
        }
    }

    let result = body(env);
    let _ = env.scope.pop_frame();
    result
}

/// Checks a `with(bindings...) { body }` expression that evaluates to type `Ty`, additionally
/// rejecting any return type that would let a `non_escaping` binding from `bindings` escape the
/// `with(...)` block.
pub fn check_with_block_returning<'a>(
    env: &mut ContextEnv<'a>,
    with_expr: ExprId,
    bindings: &[WithBinding],
    alloc: Alloc<'a>,
    body: impl FnOnce(&mut ContextEnv<'a>) -> Result<Ty, ContextDiagnostic>,
) -> Result<Ty, ContextDiagnostic> {
    let body_ty = check_with_block(env, with_expr, bindings, alloc, body)?;
    for &binding in bindings {
        if binding.non_escaping && binding.ty == body_ty {
            return Err(ContextDiagnostic {
                at: with_expr,
                callee: None,
                kind: ContextDiagKind::EscapesScope { ty: body_ty },
            });
        }
    }
    Ok(body_ty)
}

/// Resolves every required `using` parameter of `callee` at `call_expr` strictly from the active
/// lexical [`ContextEnv`] (Rule 75: zero ambient fallback).
///
/// Enforces:
/// - Duplicate context rejection (and `&mut` aliasing rejection when a callee lists overlapping
///   mutable requirements).
/// - Exact lexical shadowing and unique disambiguation in the innermost matching frame.
/// - `&mut T -> &T` reborrow coercion without allowing `&T -> &mut T`.
/// - Disjointness between implicit `using` arguments and `explicit_borrows` (refusing any
///   overlapping `&mut` double-borrow of the same lexical binding).
/// - Deterministic zero-TLS ABI slot assignment via [`ContextLoweringPlan`].
pub fn resolve_call_contexts<'a>(
    env: &ContextEnv<'a>,
    call_expr: ExprId,
    callee: ItemKey,
    callee_using: &[ContextReq],
    explicit_arg_count: u32,
    position: LoweringPosition,
    explicit_borrows: &[ExplicitBorrow],
    alloc: Alloc<'a>,
) -> Result<CallContextResolution, ContextDiagnostic> {
    if callee_using.len() > MAX_CONTEXT_PARAMS {
        return Err(ContextDiagnostic {
            at: call_expr,
            callee: Some(callee),
            kind: ContextDiagKind::TooManyContextParams { count: callee_using.len(), limit: MAX_CONTEXT_PARAMS },
        });
    }
    // 1. Check for duplicate requirements in `callee_using`, distinguishing `&mut` aliasing from
    //    duplicate shared types.
    for (i, &req) in callee_using.iter().enumerate() {
        for &other in callee_using.get(i.saturating_add(1)..).unwrap_or(&[]) {
            if req.ty == other.ty {
                let kind = if req.is_mut() || other.is_mut() {
                    ContextDiagKind::MutAliasing { ty: req.ty, binding_id: None }
                } else {
                    ContextDiagKind::DuplicateContext { ty: req.ty }
                };
                return Err(ContextDiagnostic { at: call_expr, callee: Some(callee), kind });
            }
        }
    }

    // 2. Canonicalize `callee_using` into a sorted, deduplicated `ContextClause` and compute its
    //    deterministic zero-TLS ABI lowering plan.
    let allocation = |cause: blaze_own::AllocFailure| ContextDiagnostic {
        at: call_expr,
        callee: Some(callee),
        kind: ContextDiagKind::Allocation(cause.into()),
    };
    let mut raw_params = crate::scratch_vec::<ContextParam>(alloc);
    for &req in callee_using {
        with alloc = alloc { raw_params.try_push(req.to_context_param()) }.map_err(|r| allocation(r.why))?;
    }
    let clause = ContextClause::from_params_in(raw_params.as_slice(), alloc).map_err(|err| {
        ContextDiagnostic {
            at: call_expr,
            callee: Some(callee),
            kind: ContextDiagKind::from_context_error(err, None),
        }
    })?;
    // The ABI planner requires the combined parameter count to fit its u32 slot IDs.
    let available = blaze_own::blaze_int::idx(u32::MAX - explicit_arg_count);
    if clause.len() > available {
        return Err(ContextDiagnostic {
            at: call_expr,
            callee: Some(callee),
            kind: ContextDiagKind::TooManyContextParams { count: clause.len(), limit: available },
        });
    }
    let plan = ContextLoweringPlan::from_clause_in(&clause, position, explicit_arg_count, alloc);

    // 3. Resolve each canonical requirement strictly from `env` and verify zero `&mut` aliasing
    //    both across implicit args and against `explicit_borrows`.
    let mut args = crate::scratch_vec::<ResolvedContextArg>(alloc);

    for slot in plan.slots() {
        let req_ty = from_bt_ty(slot.param.ty);
        let req_name = slot.param.name.map(Name);
        let req_mutbl = match slot.param.mutability {
            Mutability::Not => Mutbl::Not,
            Mutability::Mut => Mutbl::Mut,
        };
        let req = ContextReq {
            name: req_name,
            ty: req_ty,
            mutbl: req_mutbl,
            non_escaping: slot.param.non_escaping,
        };

        let (binding_id, origin, lexical_depth, coercion) =
            env.resolve_one(call_expr, Some(callee), req)?;

        // Check conflict with any earlier implicit context arg resolving to the same binding.
        for prev in args.iter() {
            if prev.binding_id == binding_id && (prev.required.is_mut() || req.is_mut()) {
                return Err(ContextDiagnostic {
                    at: call_expr,
                    callee: Some(callee),
                    kind: ContextDiagKind::MutAliasing {
                        ty: req_ty,
                        binding_id: Some(binding_id),
                    },
                });
            }
        }

        // Check conflict with any explicit call argument borrowing the same active binding.
        for &eb in explicit_borrows {
            if eb.binding_id == binding_id
                && (matches!(eb.mutbl, Mutbl::Mut) || req.is_mut())
            {
                return Err(ContextDiagnostic {
                    at: call_expr,
                    callee: Some(callee),
                    kind: ContextDiagKind::MutAliasing {
                        ty: req_ty,
                        binding_id: Some(binding_id),
                    },
                });
            }
        }

        let arg = ResolvedContextArg {
            required: req,
            binding_id,
            origin,
            lexical_depth,
            coercion,
            abi_param_index: slot.abi_param_index,
            passing_mode: slot.passing_mode,
        };
        with alloc = alloc { args.try_push(arg) }.map_err(|r| allocation(r.why))?;
    }

    Ok(CallContextResolution {
        call_expr,
        callee,
        args: LinearGuard::dismiss(args),
        total_abi_params: plan.total_abi_params(),
    })
}

#[cfg(test)]
mod tests {
    use blaze_ty::context_ty::{ContextCoercion, ContextPassMode, LoweringPosition};

    use super::{
        ContextBindingOrigin, ContextDiagKind, ContextDiagnostic, ContextEnv, ContextReq,
        ExplicitBorrow, WithBinding, check_with_block, check_with_block_returning,
        resolve_call_contexts,
    };
    use crate::ids::{ExprId, ItemKey, Mutbl, Name};
    use crate::ty::Ty;
    use blaze_own::{DropWith, LinearGuard};

    fn expect_ok<T, E: core::fmt::Debug>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(e) => panic!("{msg}: unexpected Err({e:?})"),
        }
    }

    #[test]
    fn nested_with_alloc_frame_shadowing_and_restoration() {
        let alloc = blaze_own::testing::heap().alloc();
        let owner = ItemKey(100);
        let callee_alloc_only = ItemKey(200);
        let alloc_ty = Ty(10);
        let alloc_name = Name::of("alloc");

        let mut env = LinearGuard::new(ContextEnv::new_in(owner, alloc), |env| env.drop_with(alloc));

        let outer_with = ExprId(1);
        let outer_frame_expr = ExprId(2);
        let inner_with = ExprId(3);
        let inner_frame_expr = ExprId(4);
        let call_before = ExprId(5);
        let call_inside = ExprId(6);
        let call_after = ExprId(7);

        let callee_req = [ContextReq::named(alloc_name, alloc_ty, Mutbl::Not)];

        let (before_origin, inside_origin, after_origin) = expect_ok(
            check_with_block(
                &mut env,
                outer_with,
                &[WithBinding::named_shared(alloc_name, alloc_ty, outer_frame_expr)],
                alloc,
                |env| {
                    let before = resolve_call_contexts(
                        env,
                        call_before,
                        callee_alloc_only,
                        &callee_req,
                        1,
                        LoweringPosition::Leading,
                        &[],
                        alloc,
                    ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc)))?;
                    assert_eq!(before.args.len(), 1);
                    assert_eq!(before.args[0].lexical_depth, 1);

                    let inside = check_with_block(
                        env,
                        inner_with,
                        &[WithBinding::named_shared(alloc_name, alloc_ty, inner_frame_expr)],
                        alloc,
                        |inner_env| {
                            let res = resolve_call_contexts(
                                inner_env,
                                call_inside,
                                callee_alloc_only,
                                &callee_req,
                                1,
                                LoweringPosition::Leading,
                                &[],
                                alloc,
                            ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc)))?;
                            assert_eq!(res.args[0].lexical_depth, 2);
                            Ok(res.args[0].origin)
                        },
                    )?;

                    // Outer scope restored cleanly after inner `with(alloc = inner_frame)` exits.
                    let after = resolve_call_contexts(
                        env,
                        call_after,
                        callee_alloc_only,
                        &callee_req,
                        1,
                        LoweringPosition::Leading,
                        &[],
                        alloc,
                    ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc)))?;
                    assert_eq!(after.args[0].lexical_depth, 1);
                    Ok((before.args[0].origin, inside, after.args[0].origin))
                },
            ),
            "nested with(alloc = frame) check",
        );

        assert_eq!(
            before_origin,
            ContextBindingOrigin::WithExpr { with_expr: outer_with, value_expr: outer_frame_expr }
        );
        assert_eq!(
            inside_origin,
            ContextBindingOrigin::WithExpr { with_expr: inner_with, value_expr: inner_frame_expr }
        );
        assert_eq!(after_origin, before_origin);
        assert_eq!(env.depth(), 1);
    }

    #[test]
    fn implicit_call_site_threading_across_three_call_depths() {
        let alloc = blaze_own::testing::heap().alloc();

        let fn_top = ItemKey(1);
        let fn_mid = ItemKey(2);
        let fn_helper = ItemKey(3);
        let fn_leaf = ItemKey(4);

        let cx_ty = Ty(10);
        let alloc_ty = Ty(20);
        let clock_ty = Ty(30);

        let req_cx = ContextReq::named(Name::of("cx"), cx_ty, Mutbl::Not);
        let req_alloc = ContextReq::named(Name::of("alloc"), alloc_ty, Mutbl::Not);
        let req_clock = ContextReq::named(Name::of("clock"), clock_ty, Mutbl::Not);

        // Depth 1 (`fn top`): binds `with(cx, alloc, clock)` and calls `mid(arg)` (needs all 3).
        let mut top_env = LinearGuard::new(ContextEnv::new_in(fn_top, alloc), |env| env.drop_with(alloc));
        let top_call_mid = expect_ok(
            check_with_block(
                &mut top_env,
                ExprId(10),
                &[
                    WithBinding::named_shared(Name::of("cx"), cx_ty, ExprId(11)),
                    WithBinding::named_shared(Name::of("alloc"), alloc_ty, ExprId(12)),
                    WithBinding::named_shared(Name::of("clock"), clock_ty, ExprId(13)),
                ],
                alloc,
                |env| {
                    resolve_call_contexts(
                        env,
                        ExprId(14),
                        fn_mid,
                        &[req_clock, req_cx, req_alloc],
                        1,
                        LoweringPosition::Leading,
                        &[],
                        alloc,
                    ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc)))
                },
            ),
            "depth 1: top -> mid",
        );
        assert_eq!(top_call_mid.args.len(), 3);
        assert_eq!(top_call_mid.total_abi_params, 4);
        assert_eq!(top_call_mid.args[0].abi_param_index, 0);
        assert_eq!(top_call_mid.args[0].passing_mode, ContextPassMode::Register(0));
        assert_eq!(top_call_mid.args[1].abi_param_index, 1);
        assert_eq!(top_call_mid.args[2].abi_param_index, 2);

        // Depth 2 (`fn mid using cx, alloc, clock`): calls `helper(x)` (subset: `cx`, `alloc`).
        let mid_env = expect_ok(
            ContextEnv::from_fn_using_in(fn_mid, ExprId(20), &[req_cx, req_alloc, req_clock], alloc).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc))),
            "mid env",
        );
        let mid_call_helper = expect_ok(
            resolve_call_contexts(
                &mid_env,
                ExprId(21),
                fn_helper,
                &[req_alloc, req_cx],
                1,
                LoweringPosition::Leading,
                &[],
                alloc,
            ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc))),
            "depth 2: mid -> helper",
        );
        assert_eq!(mid_call_helper.args.len(), 2);
        assert_eq!(
            mid_call_helper.args[0].origin,
            ContextBindingOrigin::FnUsingParam { owner: fn_mid, param_index: 0 }
        );
        assert_eq!(
            mid_call_helper.args[1].origin,
            ContextBindingOrigin::FnUsingParam { owner: fn_mid, param_index: 1 }
        );

        // Depth 3 (`fn helper using cx, alloc`): calls `leaf()` (subset: `alloc` only).
        let helper_env = expect_ok(
            ContextEnv::from_fn_using_in(fn_helper, ExprId(30), &[req_cx, req_alloc], alloc).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc))),
            "helper env",
        );
        let helper_call_leaf = expect_ok(
            resolve_call_contexts(
                &helper_env,
                ExprId(31),
                fn_leaf,
                &[req_alloc],
                0,
                LoweringPosition::Leading,
                &[],
                alloc,
            ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc))),
            "depth 3: helper -> leaf",
        );
        assert_eq!(helper_call_leaf.args.len(), 1);
        assert_eq!(helper_call_leaf.args[0].required.ty, alloc_ty);
        assert_eq!(
            helper_call_leaf.args[0].origin,
            ContextBindingOrigin::FnUsingParam { owner: fn_helper, param_index: 1 }
        );
        assert_eq!(helper_call_leaf.args[0].passing_mode, ContextPassMode::Register(0));
    }

    #[test]
    fn missing_context_diagnostic_enforces_no_ambient_fallback() {
        let alloc = blaze_own::testing::heap().alloc();
        let owner = ItemKey(50);
        let callee = ItemKey(51);
        let cx_ty = Ty(10);
        let clock_ty = Ty(30);
        let clock_name = Name::of("clock");

        let env = expect_ok(
            ContextEnv::from_fn_using_in(
                owner,
                ExprId(1),
                &[ContextReq::named(Name::of("cx"), cx_ty, Mutbl::Not)],
                alloc,
            ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc))),
            "env with only cx",
        );

        let err = resolve_call_contexts(
            &env,
            ExprId(99),
            callee,
            &[ContextReq::named(clock_name, clock_ty, Mutbl::Not)],
            0,
            LoweringPosition::Leading,
            &[],
            alloc,
        ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc)));
        let failure = err.err();
        assert_eq!(
            failure,
            Some(ContextDiagnostic {
                at: ExprId(99),
                callee: Some(callee),
                kind: ContextDiagKind::MissingContext {
                    required: clock_ty,
                    param_name: Some(clock_name),
                },
            })
        );
        let suggestion = failure.and_then(|d| d.kind.missing_using()).map(|missing| {
            std::format!("{}", missing.display(
                |name| { assert_eq!(name, clock_name); "clock" },
                |ty| { assert_eq!(ty, clock_ty); "Clock" },
            ))
        });
        assert_eq!(suggestion.as_deref(), Some("add using clock: Clock"));
    }

    #[test]
    fn mut_double_borrow_refusal_and_reborrow_allowance() {
        let alloc = blaze_own::testing::heap().alloc();
        let owner = ItemKey(60);
        let callee = ItemKey(61);
        let state_ty = Ty(40);
        let state_name = Name::of("state");

        let env = expect_ok(
            ContextEnv::from_fn_using_in(
                owner,
                ExprId(1),
                &[ContextReq::named(state_name, state_ty, Mutbl::Mut)],
                alloc,
            ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc))),
            "env with &mut state",
        );

        // First find the active binding id via a valid call.
        let valid_mut = expect_ok(
            resolve_call_contexts(
                &env,
                ExprId(2),
                callee,
                &[ContextReq::named(state_name, state_ty, Mutbl::Mut)],
                0,
                LoweringPosition::Leading,
                &[],
                alloc,
            ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc))),
            "single &mut borrow succeeds",
        );
        let state_binding = valid_mut.args[0].binding_id;
        assert_eq!(valid_mut.args[0].coercion, ContextCoercion::Exact);

        // Explicit `&mut state` arg + implicit `using state: &mut State` -> MutAliasing refusal!
        let explicit_and_implicit_mut = resolve_call_contexts(
            &env,
            ExprId(3),
            callee,
            &[ContextReq::named(state_name, state_ty, Mutbl::Mut)],
            1,
            LoweringPosition::Leading,
            &[ExplicitBorrow { binding_id: state_binding, mutbl: Mutbl::Mut }],
            alloc,
        ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc)));
        assert_eq!(
            explicit_and_implicit_mut.err(),
            Some(ContextDiagnostic {
                at: ExprId(3),
                callee: Some(callee),
                kind: ContextDiagKind::MutAliasing {
                    ty: state_ty,
                    binding_id: Some(state_binding),
                },
            })
        );

        // Explicit `&state` arg + implicit `using state: &mut State` -> MutAliasing refusal!
        let explicit_shared_implicit_mut = resolve_call_contexts(
            &env,
            ExprId(4),
            callee,
            &[ContextReq::named(state_name, state_ty, Mutbl::Mut)],
            1,
            LoweringPosition::Leading,
            &[ExplicitBorrow { binding_id: state_binding, mutbl: Mutbl::Not }],
            alloc,
        ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc)));
        assert_eq!(
            explicit_shared_implicit_mut.err(),
            Some(ContextDiagnostic {
                at: ExprId(4),
                callee: Some(callee),
                kind: ContextDiagKind::MutAliasing {
                    ty: state_ty,
                    binding_id: Some(state_binding),
                },
            })
        );

        // Duplicate `&mut State` in callee requirements -> MutAliasing refusal!
        let dup_mut_req = resolve_call_contexts(
            &env,
            ExprId(5),
            callee,
            &[ContextReq::mutable(state_ty), ContextReq::mutable(state_ty)],
            0,
            LoweringPosition::Leading,
            &[],
            alloc,
        ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc)));
        assert_eq!(
            dup_mut_req.err(),
            Some(ContextDiagnostic {
                at: ExprId(5),
                callee: Some(callee),
                kind: ContextDiagKind::MutAliasing { ty: state_ty, binding_id: None },
            })
        );

        // Explicit `&state` + implicit `using state: &State` reborrowed from `&mut State` -> OK!
        let shared_reborrow = expect_ok(
            resolve_call_contexts(
                &env,
                ExprId(6),
                callee,
                &[ContextReq::named(state_name, state_ty, Mutbl::Not)],
                1,
                LoweringPosition::Leading,
                &[ExplicitBorrow { binding_id: state_binding, mutbl: Mutbl::Not }],
                alloc,
            ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc))),
            "dual shared reborrow succeeds",
        );
        assert_eq!(shared_reborrow.args[0].coercion, ContextCoercion::ReborrowMutToShared);
    }

    #[test]
    fn ambiguous_same_frame_bindings_and_non_escaping_check() {
        let alloc = blaze_own::testing::heap().alloc();
        let owner = ItemKey(70);
        let callee = ItemKey(71);
        let db_ty = Ty(80);
        let frame_ty = Ty(81);

        let mut env = LinearGuard::new(ContextEnv::new_in(owner, alloc), |env| env.drop_with(alloc));

        // Two distinct bindings of `db_ty` in the same `with` frame -> ambiguous for unnamed req.
        let ambig = check_with_block(
            &mut env,
            ExprId(10),
            &[
                WithBinding::named_shared(Name::of("primary"), db_ty, ExprId(11)),
                WithBinding::named_shared(Name::of("replica"), db_ty, ExprId(12)),
            ],
            alloc,
            |env| {
                resolve_call_contexts(
                    env,
                    ExprId(13),
                    callee,
                    &[ContextReq::shared(db_ty)],
                    0,
                    LoweringPosition::Leading,
                    &[],
                    alloc,
                ).map(|v| LinearGuard::new(v, |v| v.drop_with(alloc)))
            },
        );
        assert_eq!(
            ambig.err(),
            Some(ContextDiagnostic {
                at: ExprId(13),
                callee: Some(callee),
                kind: ContextDiagKind::AmbiguousBinding { ty: db_ty },
            })
        );

        // Returning a non-escaping `with(frame = ...)` type from the block is rejected.
        let escape_err = check_with_block_returning(
            &mut env,
            ExprId(20),
            &[WithBinding::named_shared(Name::of("frame"), frame_ty, ExprId(21))],
            alloc,
            |_env| Ok(frame_ty),
        );
        assert_eq!(
            escape_err.err(),
            Some(ContextDiagnostic {
                at: ExprId(20),
                callee: None,
                kind: ContextDiagKind::EscapesScope { ty: frame_ty },
            })
        );
    }
}
