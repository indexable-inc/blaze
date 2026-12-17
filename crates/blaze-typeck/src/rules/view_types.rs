//! Type-checker rule for partial-borrow view types (`&mut S.{a, b}` and `&S.{c}`).
//!
//! Eliminates 15-field `Sink` / split-context wrapper structs (such as `CachedHitSink`) by
//! verifying partial-borrow view contracts directly in the type checker:
//!
//! 1. **Body field-access checking** ([`check_view_field_access`] / [`ViewScope::check_field_access`]):
//!    Inside a function taking `state: &mut S.{clobbers, heat}`, every read or write `state.f`
//!    must target a field `f` present in `state`'s [`FieldSet`], and any write (`ViewMut::Mut`)
//!    requires the view itself to be [`ViewMut::Mut`].
//! 2. **Call-site auto-narrowing & pairwise disjointness** ([`check_view_call_args`] /
//!    [`ViewScope::check_call`]):
//!    - Automatically narrows `&mut S` (`FieldSet::ALL`) to any `&mut S.{...}` or `&S.{...}`,
//!      and `&S` (`FieldSet::ALL`) to any `&S.{...}`, rejecting any invalid widening or
//!      `&S -> &mut S.{...}` escalation with [`ViewCheckError::InvalidNarrowing`].
//!    - Verifies every pair of arguments borrowing the same base place is non-conflicting via
//!      [`PlaceViewTy::conflicts_with`], allowing disjoint `&mut` views and overlapping `&` views
//!      simultaneously while rejecting overlapping `&mut` borrows with [`ViewCheckError::ViewConflict`].
//! 3. **Lexical scope tracking** ([`ViewScope`]):
//!    Tracks active view bindings per local place in an explicit `Alloc<'a>` with zero recursion
//!    and zero ambient state.

#![forbid(unsafe_code)]

use core::fmt;

use blaze_hash::{HashMap, HashSet};
use blaze_own::{Alloc, DropWith, Vec, cap};
use blaze_ty::view_ty::{FieldSet, FieldView, PlaceViewTy, ViewError, ViewMut};

use crate::body::{BodyView, Expr, Pat, Stmt, UnOp};
use crate::columns::{AdjustKind, Checked};
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, Mutbl, Name, PatId};
use crate::machine::Machine;
use crate::portable::PNode;
use crate::ty::{Ty, TyView, TypeCtx};
use crate::world::{Def, World};

/// Root place identifier for a local variable whose partial views are tracked at call sites.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BasePlaceId(pub u32);

impl BasePlaceId {
    /// Constructs a [`BasePlaceId`] from a body local [`PatId`].
    #[inline]
    pub const fn of_pat(pat: PatId) -> Self {
        Self(pat.0)
    }
}

/// Typed diagnostic emitted when a partial-borrow view access, narrowing, or call fails verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ViewCheckError {
    Allocation(crate::AllocationCause),
    /// Accessed field `field` is outside the view's permitted [`FieldSet`].
    FieldOutsideView { field: u16, allowed: FieldSet },
    /// Two arguments borrowing the same base place conflict on `overlap` fields.
    ViewConflict { param_a: u16, param_b: u16, overlap: FieldSet },
    /// Caller's view `have` cannot soundly narrow/reborrow into callee's expected `want`.
    InvalidNarrowing { have: PlaceViewTy, want: PlaceViewTy },
    /// Attempted mutable write/borrow of `field` through a shared view (`&S.{...}`).
    MutFromShared { field: u16 },
}

impl fmt::Display for ViewCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Allocation(cause) => write!(f, "view allocation failed: {cause:?}"),
            Self::FieldOutsideView { field, allowed } => write!(
                f,
                "field #{field} is outside partial view (view permits {} fields)",
                allowed.count()
            ),
            Self::ViewConflict { param_a, param_b, overlap } => write!(
                f,
                "conflicting partial views between parameter #{param_a} and parameter #{param_b} ({} overlapping fields)",
                overlap.count()
            ),
            Self::InvalidNarrowing { have, want } => write!(
                f,
                "cannot narrow view {:?} (struct #{}, {} fields) to {:?} (struct #{}, {} fields)",
                have.mutability,
                have.struct_id,
                have.fields.count(),
                want.mutability,
                want.struct_id,
                want.fields.count()
            ),
            Self::MutFromShared { field } => {
                write!(f, "cannot mutably access field #{field} through a shared view `&S.{{...}}`")
            }
        }
    }
}

impl core::error::Error for ViewCheckError {}

/// Checks that accessing `field` with permission `access` (`ViewMut::Shared` read or
/// `ViewMut::Mut` write/mut-borrow) is legal through `view`.
#[inline]
pub const fn check_view_field_access(
    view: &PlaceViewTy,
    field: u16,
    access: ViewMut,
) -> Result<(), ViewCheckError> {
    if !view.fields.contains(field) {
        return Err(ViewCheckError::FieldOutsideView { field, allowed: view.fields });
    }
    if matches!(access, ViewMut::Mut) && matches!(view.mutability, ViewMut::Shared) {
        return Err(ViewCheckError::MutFromShared { field });
    }
    Ok(())
}

/// One view-typed argument passed at a call site.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ViewCallArg {
    /// Zero-based parameter index in the callee signature.
    pub param_idx: u16,
    /// Root place being borrowed by this argument.
    pub base_place: BasePlaceId,
    /// View currently held on `base_place` by the caller (e.g. `PlaceViewTy::whole_mut` for `&mut S`).
    pub caller_view: PlaceViewTy,
    /// View required by the callee parameter (e.g. `&mut S.{clobbers, heat}` or `&S.{walk}`).
    pub target_view: PlaceViewTy,
}

/// Verifies every view-typed argument at a call site:
///
/// 1. Checks that each argument's `caller_view` can soundly narrow to `target_view` (including
///    auto-narrowing `&mut S` (`FieldSet::ALL`) to any `&mut S.{...}` or `&S.{...}`).
/// 2. Checks that every pair of arguments borrowing the same `base_place` is non-conflicting
///    under [`PlaceViewTy::conflicts_with`].
pub fn check_view_call_args(args: &[ViewCallArg]) -> Result<(), ViewCheckError> {
    // Pass 1: validate narrowing / auto-narrowing for every argument.
    for arg in args {
        if !arg.caller_view.can_narrow_to(&arg.target_view) {
            return Err(ViewCheckError::InvalidNarrowing {
                have: arg.caller_view,
                want: arg.target_view,
            });
        }
    }

    // Pass 2: verify pairwise non-conflict across arguments sharing a base place.
    for (i, arg_a) in args.iter().enumerate() {
        for arg_b in args.get(i + 1..).unwrap_or(&[]) {
            if arg_a.base_place == arg_b.base_place
                && arg_a.target_view.conflicts_with(&arg_b.target_view)
            {
                let overlap = arg_a.target_view.fields.intersect(arg_b.target_view.fields);
                return Err(ViewCheckError::ViewConflict {
                    param_a: arg_a.param_idx,
                    param_b: arg_b.param_idx,
                    overlap,
                });
            }
        }
    }

    Ok(())
}

/// Lexical checkpoint returned by [`ViewScope::push_scope`] and restored by [`ViewScope::pop_scope`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ViewScopeMark(usize);

#[derive(Clone, Copy, Debug)]
struct ViewBinding {
    place: BasePlaceId,
    view: PlaceViewTy,
}

/// Call-site target descriptor referencing a local bound inside a [`ViewScope`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ScopedCallArg {
    pub param_idx: u16,
    pub base_place: BasePlaceId,
    pub target_view: PlaceViewTy,
}

/// Flow- and scope-tracked partial-borrow view environment for one function body.
///
/// Tracks the active [`PlaceViewTy`] for each bound local place (parameters, split sub-views,
/// and whole `&S`/`&mut S` bindings), checking body field accesses, narrowing reborrows, and
/// multi-argument partial-borrow calls.
#[derive(Debug)]
#[blaze::linear]
pub struct ViewScope {
    bindings: cap::Vec<ViewBinding>,
}

impl DropWith<Alloc<'_>> for ViewScope {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.bindings.drop_with(alloc);
    }
}

impl ViewScope {
    /// Creates an empty view scope.
    #[inline]
    pub const fn new() -> Self {
        Self { bindings: cap::Vec::new() }
    }

    /// Opens a nested lexical scope checkpoint.
    #[inline]
    pub fn push_scope(&self) -> ViewScopeMark {
        ViewScopeMark(self.bindings.len())
    }

    /// Closes a lexical scope checkpoint, discarding bindings pushed since `mark`.
    #[inline]
    pub fn pop_scope(&mut self, mark: ViewScopeMark) {
        self.bindings.truncate(mark.0);
    }

    /// Binds `place` to partial view `view` in the current lexical scope (shadowing any outer binding).
    #[inline]
    pub fn bind_place(&mut self, place: BasePlaceId, view: PlaceViewTy) -> Result<(), ViewCheckError> using alloc: Alloc<'_> {
        self.bindings.try_push(ViewBinding { place, view }).map_err(|r| ViewCheckError::Allocation(r.why.into()))
    }

    /// Binds `place` to a whole mutable struct `&mut S` (`FieldSet::ALL`), enabling automatic
    /// narrowing to any `&mut S.{...}` or `&S.{...}` at call sites.
    #[inline]
    pub fn bind_whole_mut(&mut self, place: BasePlaceId, struct_id: u32) -> Result<(), ViewCheckError> using alloc: Alloc<'_> {
        self.bind_place(place, PlaceViewTy::whole_mut(struct_id))
    }

    /// Binds `place` to a whole shared struct `&S` (`FieldSet::ALL`), enabling automatic
    /// narrowing to any `&S.{...}` at call sites.
    #[inline]
    pub fn bind_whole_shared(&mut self, place: BasePlaceId, struct_id: u32) -> Result<(), ViewCheckError> using alloc: Alloc<'_> {
        self.bind_place(place, PlaceViewTy::whole_shared(struct_id))
    }

    /// Looks up the innermost active [`PlaceViewTy`] for `place`.
    #[inline]
    pub fn lookup(&self, place: BasePlaceId) -> Option<PlaceViewTy> {
        for entry in self.bindings.as_slice().iter().rev() {
            if entry.place == place {
                return Some(entry.view);
            }
        }
        None
    }

    /// Verifies a direct field read (`ViewMut::Shared`) or write (`ViewMut::Mut`) on `place.field`.
    pub fn check_field_access(
        &self,
        place: BasePlaceId,
        field: u16,
        access: ViewMut,
    ) -> Result<(), ViewCheckError> {
        let Some(view) = self.lookup(place) else {
            return Err(ViewCheckError::FieldOutsideView { field, allowed: FieldSet::EMPTY });
        };
        check_view_field_access(&view, field, access)
    }

    /// Verifies that `place` can be narrowed/reborrowed to `target`, returning `target` on success.
    pub fn check_narrow(
        &self,
        place: BasePlaceId,
        target: PlaceViewTy,
    ) -> Result<PlaceViewTy, ViewCheckError> {
        let have = self
            .lookup(place)
            .unwrap_or_else(|| PlaceViewTy::shared(target.struct_id, FieldSet::EMPTY));
        if !have.can_narrow_to(&target) {
            return Err(ViewCheckError::InvalidNarrowing { have, want: target });
        }
        Ok(target)
    }

    /// Splits `place`'s active view into two disjoint sub-views bound to `left_place` and
    /// `right_place` in the current scope (`left` gets `left_fields`, `right` gets the remainder).
    pub fn split_place(
        &mut self,
        place: BasePlaceId,
        left_place: BasePlaceId,
        left_fields: FieldSet,
        right_place: BasePlaceId,
    ) -> Result<(PlaceViewTy, PlaceViewTy), ViewCheckError> using alloc: Alloc<'_> {
        let Some(have) = self.lookup(place) else {
            return Err(ViewCheckError::InvalidNarrowing {
                have: PlaceViewTy::shared(0, FieldSet::EMPTY),
                want: PlaceViewTy::shared(0, left_fields),
            });
        };
        let Some((left, right)) = have.split(left_fields) else {
            return Err(ViewCheckError::InvalidNarrowing {
                have,
                want: PlaceViewTy::new(have.struct_id, have.mutability, left_fields),
            });
        };
        // Reserve both bindings before publishing either half of the split.
        self.bindings.try_extend_from_slice(&[
            ViewBinding { place: left_place, view: left },
            ViewBinding { place: right_place, view: right },
        ]).map_err(|cause| ViewCheckError::Allocation(cause.into()))?;
        Ok((left, right))
    }

    /// Checks a call site whose arguments borrow places tracked in `self`, verifying auto-narrowing
    /// and pairwise non-conflict across all arguments using `scratch` for staging.
    pub fn check_call(
        &self,
        call_args: &[ScopedCallArg],
        scratch: Alloc<'_>,
    ) -> Result<(), ViewCheckError> {
        let mut staged = crate::scratch_vec::<ViewCallArg>(scratch);
        for &arg in call_args {
            let caller_view = self
                .lookup(arg.base_place)
                .unwrap_or_else(|| PlaceViewTy::shared(arg.target_view.struct_id, FieldSet::EMPTY));
            let staged_arg = ViewCallArg {
                param_idx: arg.param_idx,
                base_place: arg.base_place,
                caller_view,
                target_view: arg.target_view,
            };
            with alloc = scratch { staged.try_push(staged_arg) }
                .map_err(|r| ViewCheckError::Allocation(r.why.into()))?;
        }
        check_view_call_args(staged.as_slice())
    }
}

// =================================================================================================
// Live Type-Checker Pass (`Machine::check_view_types`) & Private-Method View Inference
// =================================================================================================

const MUT_UNUSED: u8 = 0;
const MUT_THROUGH_RAW: u8 = 1;
const MUT_DIRECT: u8 = 2;

/// Peel `Paren` and at most one explicit `*` (`UnOp::Deref`) to reach an underlying `Expr::Local`.
fn peel_local_for_field(body: &BodyView<'_>, mut e: ExprId, on_limit: Option<&mut bool>) -> Option<PatId> {
    let mut derefed = false;
    for _ in 0..16 {
        let Some(&node) = body.exprs.get(e.ix()) else { break };
        if let Expr::Paren(inner) = node {
            e = inner;
        } else if let Expr::Unary { op: UnOp::Deref, operand } = node {
            if derefed { break; }
            derefed = true;
            e = operand;
        } else {
            let Expr::Local(pat) = node else { return None };
            return Some(pat);
        }
    }
    if let Some(escapes) = on_limit {
        *escapes = true;
    }
    None
}

/// Peel `Paren`, `&` / `&mut`, and `*` to find if a call argument is a direct reference/reborrow
/// of a local binding `PatId` (stops at `Expr::Field` so `&self.b` is NOT treated as `self`).
/// Returns `(pat, forced_shared)` where `forced_shared` is true if `&*x` / `&x` narrowed mutability.
fn peel_local_for_arg(body: &BodyView<'_>, mut e: ExprId, on_limit: Option<&mut bool>) -> Option<(PatId, bool)> {
    let mut forced_shared = false;
    for _ in 0..16 {
        let Some(&node) = body.exprs.get(e.ix()) else { break };
        if let Expr::Paren(inner) | Expr::Unary { op: UnOp::Deref, operand: inner } = node {
            e = inner;
        } else if let Expr::Ref { mutbl, operand } = node {
            forced_shared |= mutbl == Mutbl::Not;
            e = operand;
        } else {
            let Expr::Local(pat) = node else { return None };
            return Some((pat, forced_shared));
        }
    }
    if let Some(escapes) = on_limit {
        *escapes = true;
    }
    None
}

/// An outer binding names the whole value even in an `x @ pattern` binding.
fn simple_bind_pat(body: &BodyView<'_>, p: PatId) -> Option<PatId> {
    matches!(body.pats.get(p.ix()), Some(Pat::Bind { .. })).then_some(p)
}

/// A simple local alias, with the initializer consumed by the reborrow.
fn local_alias(
    body: &BodyView<'_>,
    stmt: &Stmt,
    on_limit: Option<&mut bool>,
) -> Option<(PatId, PatId, ExprId, bool)> {
    let Stmt::Let { pat, init: Some(init), .. } = *stmt else { return None };
    let lhs = simple_bind_pat(body, pat)?;
    let (src, forced_shared) = peel_local_for_arg(body, init, on_limit)?;
    Some((lhs, src, init, forced_shared))
}

/// Find the field name of `field_idx` on ADT `adt_key` (falling back to `Name::of_index`).
fn adt_field_name<W: World, C: TypeCtx>(
    machine: &mut Machine<'_, '_, '_, '_, W, C>,
    adt_key: ItemKey,
    field_idx: u16,
) -> Result<Name, Stop> {
    if let Some(adt) = machine.reads.adt(adt_key)? {
        if let Some(v) = adt.variants.first() {
            if let Some(field) = adt.checked_fields(v)?.get(usize::from(field_idx)) {
                return Ok(field.name);
            }
        }
    }
    Ok(Name::of_index(u32::from(field_idx)))
}

/// Look up the resolved callee `ItemKey` for a call or method-call expression inside `Machine`.
fn machine_callee<'a, W: World, C: TypeCtx>(
    machine: &Machine<'_, '_, '_, 'a, W, C>,
    call: ExprId,
    defs: &mut Option<HashMap<ExprId, Def, Alloc<'a>>>,
) -> Option<ItemKey> {
    if let Some((k, _)) = machine.last_callee(call) {
        return Some(k);
    }
    let Expr::Call { callee, .. } = machine.body.exprs.get(call.ix()).copied()? else { return None };
    let index = defs.get_or_insert_with(|| {
        let mut index = HashMap::new_in(machine.alloc);
        for &(at, def) in &machine.defs {
            if let At::Expr(e) = at {
                index.insert(e, def);
            }
        }
        index
    });
    let Def::Fn(k) = index.get(&callee).copied()? else { return None };
    Some(k)
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Enforce declared partial-borrow view boundaries (`&self.{a, mut b}`, `&T.{a, mut b}`,
    /// `&self.{.. - b}`, `&self.{}`) inside the current body and at view-typed call sites
    /// (`rules/fallback.rs` `end_sequence`).
    ///
    /// Fast path: skips body field/escape passes when the owner has no partial-view parameters,
    /// and skips call checking whenever neither the caller nor the callee uses partial views.
    pub(crate) fn check_view_types(&mut self) -> Result<(), Stop> {
        let param_views = match self.reads.fn_sig(self.body.owner)? {
            Some(sig) => sig.param_views,
            None => &[],
        };

        // Build active `(PatId, FieldView, Option<ItemKey>, Ty)` bindings for view-typed parameters.
        let mut bindings = HashMap::with_capacity_in(param_views.len().min(super::MAX_INITIAL_CAPACITY), self.alloc);
        for &(param_idx, view) in param_views {
            if view.is_whole() {
                continue;
            }
            let Some(&param_pat) = self.body.params.get(usize::from(param_idx)) else {
                return Err(CheckError::Malformed(Malformed::List {
                    column: "param_views", start: u32::from(param_idx), len: 1,
                }).into());
            };
            let pty = self.checked_pat_ty(param_pat)?;
            if matches!(self.body.pats.get(param_pat.ix()), Some(Pat::Wild)) {
                continue;
            }
            let Some(bind) = simple_bind_pat(&self.body, param_pat) else {
                self.diag(DiagCode::ViewInvalidNarrowing, At::Pat(param_pat), About::found(pty));
                continue;
            };
            let resolved = self.try_structurally_resolve(pty)?;
            let struct_ty = if let TyView::Ref(_, inner) = self.view(resolved) {
                self.try_structurally_resolve(inner)?
            } else {
                resolved
            };
            let adt_key = if let TyView::Adt(k, _) = self.view(struct_ty) { Some(k) } else { None };
            bindings.entry(bind).or_insert((view, adt_key, struct_ty));
        }

        // Check if any call in the body invokes a callee with view-typed parameters so callers
        // holding whole `&mut S` / `&S` are STILL checked for view narrowing and pairwise
        // overlapping view conflicts (`&S.{a}` + `&S.{mut a}` on the same base place).
        let mut any_view_callee = false;
        let mut defs = None;
        if bindings.is_empty() {
            for (ix, &node) in self.body.exprs.iter().enumerate() {
                if !matches!(node, Expr::MethodCall { .. } | Expr::Call { .. }) { continue; }
                let e = ExprId(crate::table_index(ix)?);
                let Some(k) = machine_callee(self, e, &mut defs) else { continue };
                if self.reads.fn_sig(k)?.is_some_and(|sig| !sig.param_views.is_empty()) {
                    any_view_callee = true;
                    break;
                }
            }
            if !any_view_callee {
                return Ok(());
            }
        }

        // Track simple local alias roots `(lhs_pat, root_pat)` across `let y = x;` / `let y = &*x;`
        // so pairwise call-site conflict checks see through local reborrows/aliases.
        let mut alias_roots = HashMap::new_in(self.alloc);
        for stmt in self.body.stmts {
            if let Some((lhs_pat, src_pat, _, forced_shared)) = local_alias(&self.body, stmt, None) {
                let root = alias_roots.get(&src_pat).copied().unwrap_or(src_pat);
                alias_roots.entry(lhs_pat).or_insert(root);
                if let Some(&(src_view, adt_key, struct_ty)) = bindings.get(&src_pat) {
                    let aliased_view = if forced_shared {
                        FieldView::shared(src_view.readable)
                    } else {
                        src_view
                    };
                    bindings.entry(lhs_pat).or_insert((aliased_view, adt_key, struct_ty));
                }
            }
        }

        let n = self.body.exprs.len();
        let mut consumed_local_use = crate::scratch_vec::<bool>(self.alloc);
        if !bindings.is_empty() {
            with alloc = self.alloc { consumed_local_use.try_resize(n, false) }.map_err(table_alloc)?;
        }
        let mark_chain = |body: &BodyView<'_>, start: ExprId, flags: &mut [bool]| {
            if flags.is_empty() {
                return;
            }
            let mut cur = start;
            for _ in 0..16 {
                if let Some(slot) = flags.get_mut(cur.ix()) {
                    *slot = true;
                }
                let Some(Expr::Paren(i) | Expr::Ref { operand: i, .. } | Expr::Unary { op: UnOp::Deref, operand: i })
                    = body.exprs.get(cur.ix()).copied() else { break };
                cur = i;
            }
        };

        if !bindings.is_empty() {
            // Compute mutable-place expressions using `mut_places::mutable_roots`.
            let mut mutable = crate::scratch_vec::<u8>(self.alloc);
            with alloc = self.alloc { mutable.try_resize(n, MUT_UNUSED) }.map_err(table_alloc)?;
            let mut roots = crate::scratch_vec::<ExprId>(self.alloc);
            self.mutable_roots(&mut roots)?;
            while let Some(root) = roots.pop() {
                let mut x = root;
                let mut how = MUT_DIRECT;
                loop {
                    let node = self.body.expr(x)?;
                    let Some(slot) = mutable.get_mut(x.ix()) else {
                        return Err(Stop::Error(CheckError::Malformed(Malformed::Expr(x))));
                    };
                    if *slot >= how {
                        break;
                    }
                    *slot = how;
                    if let Expr::Paren(base) | Expr::Field { base, .. } | Expr::TupleField { base, .. }
                        | Expr::Index { base, .. } = node
                    {
                        x = base;
                    } else if let Expr::Unary { op: UnOp::Deref, operand } = node {
                        let &op_ty = self
                            .expr_ty
                            .get(operand.ix())
                            .ok_or(Stop::Error(CheckError::Malformed(Malformed::Expr(operand))))?;
                        let t = self.try_structurally_resolve(op_ty)?;
                        if matches!(self.view(t), TyView::Ptr(..)) {
                            how = MUT_THROUGH_RAW;
                        }
                        x = operand;
                    } else {
                        break;
                    }
                }
            }

            // Mark alias initializers as consumed.
            for stmt in self.body.stmts {
                let Some((_, src_pat, init, _)) = local_alias(&self.body, stmt, None) else { continue };
                if bindings.contains_key(&src_pat) {
                    mark_chain(&self.body, init, &mut consumed_local_use);
                }
            }

            // Pass 1: keep the last projection per expression.
            let mut field_indices = HashMap::with_capacity_in(self.fields.len().min(super::MAX_INITIAL_CAPACITY), self.alloc);
            for &(e, _, index) in &self.fields {
                field_indices.insert(e, index);
            }
            for (ix, &node) in self.body.exprs.iter().enumerate() {
                let (base, field_name) = if let Expr::Field { base, name } = node {
                    (base, Some(name))
                } else if let Expr::TupleField { base, index } = node {
                    (base, Some(Name::of_index(index)))
                } else {
                    continue;
                };
                let Some(pat) = peel_local_for_field(&self.body, base, None) else { continue };
                let Some(&(view, adt_key, struct_ty)) = bindings.get(&pat) else {
                    continue;
                };
                let e = ExprId(crate::table_index(ix)?);
                let Some(&field_idx) = field_indices.get(&e) else { continue };
                mark_chain(&self.body, base, &mut consumed_local_use);
                let Ok(f16) = u16::try_from(field_idx) else {
                    let name = match field_name {
                        Some(nm) => nm,
                        None => Name::of_index(field_idx),
                    };
                    self.diag(DiagCode::ViewFieldOutside, At::Expr(e), About::found_named(struct_ty, name));
                    continue;
                };
                let is_mut = *mutable.get(ix).ok_or(CheckError::Malformed(Malformed::Expr(e)))? == MUT_DIRECT;
                match view.check_field_access(f16, is_mut) {
                    Ok(()) => {}
                    Err(ViewError::FieldOutsideView { .. }) => {
                        let name = match field_name {
                            Some(nm) => nm,
                            None => match adt_key {
                                Some(k) => adt_field_name(self, k, f16)?,
                                None => Name::of_index(field_idx),
                            },
                        };
                        self.diag(DiagCode::ViewFieldOutside, At::Expr(e), About::found_named(struct_ty, name));
                    }
                    Err(ViewError::MutatingSharedField { .. }) => {
                        let name = match field_name {
                            Some(nm) => nm,
                            None => match adt_key {
                                Some(k) => adt_field_name(self, k, f16)?,
                                None => Name::of_index(field_idx),
                            },
                        };
                        self.diag(DiagCode::ViewMutatingShared, At::Expr(e), About::found_named(struct_ty, name));
                    }
                    Err(ViewError::MissingPublicView
                        | ViewError::UnknownCallee { .. }
                        | ViewError::PartialCannotSatisfyWhole { .. }
                        | ViewError::WholeSharedCannotSatisfyUnique
                        | ViewError::BodyExceedsDeclaredView { .. }) => {
                        self.diag(DiagCode::ViewInvalidNarrowing, At::Expr(e), About::found(struct_ty));
                    }
                }
            }
        }

        // Pass 2: check every call / method call passing a view-bound local OR calling a
        // view-typed callee, verifying BOTH narrowing AND pairwise non-conflict on shared bases!
        for (ix, &node) in self.body.exprs.iter().enumerate() {
            let e = ExprId(crate::table_index(ix)?);
            let (recv_opt, args_list) = if let Expr::MethodCall { receiver, args, .. } = node {
                (Some(receiver), args)
            } else if let Expr::Call { args, .. } = node {
                (None, args)
            } else {
                continue;
            };
            let callee_key = machine_callee(self, e, &mut defs);
            let callee_sig = match callee_key {
                Some(k) => self.reads.fn_sig(k)?,
                None => None,
            };

            // Copy callee's param views & formal mutabilities before mutating `self`.
            let mut want_views = HashMap::new_in(self.alloc);
            let mut formal_mut = crate::scratch_vec::<bool>(self.alloc);
            if let Some(sig) = callee_sig {
                for &(idx, view) in sig.param_views {
                    want_views.entry(idx).or_insert(view);
                }
                for &inp in sig.inputs {
                    let is_mut_ref = matches!(sig.types.node(inp)?, PNode::Ref(Mutbl::Mut, _));
                    with alloc = self.alloc { formal_mut.try_push(is_mut_ref) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            if bindings.is_empty() && want_views.is_empty() {
                continue;
            }

            let arg_exprs = self.body.expr_list(args_list)?;
            let mut call_views = crate::scratch_vec::<(PatId, ExprId, FieldView, Option<ItemKey>, Ty)>(self.alloc);
            let offset = usize::from(recv_opt.is_some());
            for (i, arg_expr) in recv_opt.into_iter().chain(arg_exprs.iter().copied()).enumerate() {
                let formal = match i.checked_sub(offset) {
                    None => 0,
                    Some(source) => offset + self.source_to_param(e, source),
                };
                let param_idx = crate::table_index16(formal)?;
                let Some((pat, forced_shared)) = peel_local_for_arg(&self.body, arg_expr, None) else {
                    continue;
                };
                let root_pat = alias_roots.get(&pat).copied().unwrap_or(pat);

                let want_explicit = want_views.get(&param_idx).copied();
                let want = match want_explicit {
                    Some(v) => v,
                    None => {
                        if formal_mut.get(usize::from(param_idx)).copied().unwrap_or(false) {
                            FieldView::WHOLE_MUT
                        } else {
                            FieldView::WHOLE_SHARED
                        }
                    }
                };

                let (raw_have, adt_key, struct_ty, is_bound_view) =
                    if let Some(&(rh, ak, sty)) = bindings.get(&pat) {
                        mark_chain(&self.body, arg_expr, &mut consumed_local_use);
                        (rh, ak, sty, true)
                    } else if want_explicit.is_some() || !want_views.is_empty() {
                        let pty = self.checked_pat_ty(pat)?;
                        let resolved = self.try_structurally_resolve(pty)?;
                        let resolved_view = self.view(resolved);
                        let (mutable, ak, sty) = if let TyView::Ref(mutbl, inner) = resolved_view {
                            let inner = self.try_structurally_resolve(inner)?;
                            let ak = if let TyView::Adt(k, _) = self.view(inner) { Some(k) } else { None };
                            (mutbl == Mutbl::Mut, ak, inner)
                        } else if let TyView::Adt(k, _) = resolved_view {
                            let mutable = matches!(self.body.pats.get(pat.ix()), Some(Pat::Bind { ann, .. }) if ann.mutable);
                            (mutable, Some(k), resolved)
                        } else {
                            continue;
                        };
                        let rh = if mutable { FieldView::WHOLE_MUT } else { FieldView::WHOLE_SHARED };
                        (rh, ak, sty, false)
                    } else {
                        continue;
                    };

                let have = if forced_shared { FieldView::shared(raw_have.readable) } else { raw_have };
                if (is_bound_view || want_explicit.is_some()) && !have.can_narrow_to(&want) {
                    if want.is_whole() {
                        self.diag(DiagCode::ViewInvalidNarrowing, At::Expr(arg_expr), About::found(struct_ty));
                    } else if let Some(missing) = want.readable.difference(have.readable).first_set() {
                        let name = match adt_key {
                            Some(k) => adt_field_name(self, k, missing)?,
                            None => Name::of_index(u32::from(missing)),
                        };
                        self.diag(
                            DiagCode::ViewFieldOutside,
                            At::Expr(arg_expr),
                            About::found_named(struct_ty, name),
                        );
                    } else if let Some(non_mut) = want.writable.difference(have.writable).first_set() {
                        let name = match adt_key {
                            Some(k) => adt_field_name(self, k, non_mut)?,
                            None => Name::of_index(u32::from(non_mut)),
                        };
                        self.diag(
                            DiagCode::ViewMutatingShared,
                            At::Expr(arg_expr),
                            About::found_named(struct_ty, name),
                        );
                    } else {
                        self.diag(DiagCode::ViewInvalidNarrowing, At::Expr(arg_expr), About::found(struct_ty));
                    }
                }

                with alloc = self.alloc { call_views.try_push((root_pat, arg_expr, want, adt_key, struct_ty)) }
                    .map_err(|r| table_alloc(r.why))?;
            }

            // Pairwise aliasing conflict check across arguments sharing the same root place:
            // two views conflict iff either's `writable` set overlaps the other's `readable` set
            // (covering both `&S.{mut a} + &S.{mut a}` and `&S.{a} + &S.{mut a}`).
            let mut remaining = call_views.as_slice();
            while let Some((&(root_a, _, want_a, _, _), rest)) = remaining.split_first() {
                remaining = rest;
                for &(root_b, arg_b, want_b, adt_b, sty_b) in rest {
                    if root_a != root_b {
                        continue;
                    }
                    let overlap = want_a
                        .writable
                        .intersect(want_b.readable)
                        .union(want_b.writable.intersect(want_a.readable));
                    if let Some(conflict_field) = overlap.first_set() {
                        let name = match adt_b {
                            Some(k) => adt_field_name(self, k, conflict_field)?,
                            None => Name::of_index(u32::from(conflict_field)),
                        };
                        self.diag(
                            DiagCode::ViewConflict,
                            At::Expr(arg_b),
                            About::found_named(sty_b, name),
                        );
                    }
                }
            }
        }

        // Pass 3: catch unconsumed uses of a partial-view local (whole-struct `*self = ...`,
        // returning `self` as whole `&Self`, escaping into a tuple/closure, etc.).
        if !bindings.is_empty() {
            for (ix, &node) in self.body.exprs.iter().enumerate() {
                if consumed_local_use.get(ix) == Some(&true) {
                    continue;
                }
                let Expr::Local(pat) = node else { continue };
                let Some(&(view, _, struct_ty)) = bindings.get(&pat) else { continue };
                if !view.is_whole() {
                    let e = ExprId(crate::table_index(ix)?);
                    self.diag(DiagCode::ViewInvalidNarrowing, At::Expr(e), About::found(struct_ty));
                }
            }
        }

        Ok(())
    }
}

/// Result of analyzing one private inherent method's body for automatic `FieldView` inference.
#[derive(Debug)]
pub struct InferredMethodView<'a> {
    /// Minimal `FieldView` directly read/mutated on `self` in this body.
    pub direct: FieldView,
    /// Same-receiver calls `(callee_key, param_idx)` passing `self` directly (resolved in fixed-point).
    pub callee_uses: Vec<(ItemKey, u16), Alloc<'a>>,
    /// True if `self` escapes as a whole reference/value (return, closure capture, `*self`, etc.),
    /// forcing the conservative whole-struct view (`WHOLE_SHARED` / `WHOLE_MUT`).
    pub escapes_whole: bool,
}

/// Infer the minimal `FieldView` directly touched on `params[0]` (`self`) in a type-checked
/// private inherent method body (`body`, `checked`).
///
/// Soundness: every occurrence of `Expr::Local(self_pat)` that is NOT a direct struct field
/// access or a direct call argument recorded in `callee_uses` sets `escapes_whole = true`, so
/// inference never under-approximates borrowed fields.
pub fn infer_private_method_view<'a>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    alloc: Alloc<'a>,
) -> InferredMethodView<'a> {
    infer_private_method_view_with_bindings(body, checked, &[], alloc)
}

/// Pass `&report.bindings` from this body's `check_with_named_args` or
/// `check_with_extras` so each use of `self` contributes its formal's view.
pub fn infer_private_method_view_with_bindings<'a>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    bindings: &[crate::CallArgBinding],
    alloc: Alloc<'a>,
) -> InferredMethodView<'a> {
    let mut callee_uses: Vec<(ItemKey, u16), Alloc<'a>> = Vec::new_in(alloc);
    let Some(&param0) = body.params.first() else {
        return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
    };
    let Some(self_pat) = simple_bind_pat(body, param0) else {
        return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
    };

    // If any closure in the body captures `self_pat`, conservatively treat `self` as whole-escaped.
    if checked.captures.column::<1>().contains(&self_pat) {
        return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
    }

    // Track `self_pat` and simple local aliases (`let s = self;`).
    let mut escapes_whole = false;
    let mut self_pats = HashSet::new_in(alloc);
    self_pats.insert(self_pat);
    for stmt in body.stmts {
        let Some((lhs, src, _, _)) = local_alias(body, stmt, Some(&mut escapes_whole)) else { continue };
        if self_pats.contains(&src) {
            self_pats.insert(lhs);
        }
    }

    // Compute mutable-place expressions over `(body, checked.adjusts)`.
    let n = body.exprs.len();
    let mut mutable: Vec<u8, Alloc<'a>> = Vec::with_capacity_in(n.min(super::MAX_INITIAL_CAPACITY), alloc);
    for _ in 0..n {
        mutable.push(MUT_UNUSED);
    }
    let mut roots: Vec<ExprId, Alloc<'a>> = Vec::new_in(alloc);
    let (adj_es, adj_ks) = (checked.adjusts.column::<0>(), checked.adjusts.column::<1>());
    for (&expr, &kind) in adj_es.iter().zip(adj_ks.iter()) {
        if matches!(kind, AdjustKind::Borrow { mutbl: Mutbl::Mut, .. }) {
            roots.push(expr);
        }
    }
    let mut lhs_work: Vec<(ExprId, bool), Alloc<'a>> = Vec::new_in(alloc);
    let mut remaining_edges = n.saturating_mul(16).saturating_add(1024);
    for &node in body.exprs {
        if let Expr::Ref { mutbl: Mutbl::Mut, operand } | Expr::RawRef { mutbl: Mutbl::Mut, operand } = node {
            roots.push(operand);
        } else if let Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. } = node {
            lhs_work.push((lhs, false));
        }
    }
    // Reuse the consumed flags for the active DFS path. Completed subtrees may be shared.
    let mut consumed: Vec<bool, Alloc<'a>> = Vec::with_capacity_in(n.min(super::MAX_INITIAL_CAPACITY), alloc);
    for _ in 0..n {
        consumed.push(false);
    }
    let mut seen_lhs = HashSet::new_in(alloc);
    while let Some((l, leaving)) = lhs_work.pop() {
        let Some(active) = consumed.get_mut(l.ix()) else {
            return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
        };
        if leaving {
            *active = false;
            continue;
        }
        if *active {
            return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
        }
        if !seen_lhs.insert(l) {
            continue;
        }
        *active = true;
        lhs_work.push((l, true));
        match body.exprs.get(l.ix()).copied() {
            Some(Expr::Tuple { elems }) => {
                let Ok(es) = body.expr_list(elems) else {
                    return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
                };
                let Some(left) = remaining_edges.checked_sub(es.len()) else {
                    return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
                };
                remaining_edges = left;
                for &elem in es {
                    lhs_work.push((elem, false));
                }
            }
            Some(Expr::Paren(inner)) => lhs_work.push((inner, false)),
            Some(_) => roots.push(l),
            None => return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true },
        }
    }
    // Distinguish a cycle on this path from a suffix already marked by another root.
    let mut path = [ExprId(0); 64];
    while let Some(root) = roots.pop() {
        let mut x = root;
        let mut how = MUT_DIRECT;
        let mut depth = 0;
        loop {
            if path.get(..depth).is_some_and(|seen| seen.contains(&x)) {
                return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
            }
            let Some(slot) = path.get_mut(depth) else {
                return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
            };
            *slot = x;
            depth += 1;
            let Some(&node) = body.exprs.get(x.ix()) else {
                return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
            };
            let Some(slot) = mutable.get_mut(x.ix()) else {
                return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
            };
            if *slot >= how {
                break;
            }
            *slot = how;
            if let Expr::Paren(base) | Expr::Field { base, .. } | Expr::TupleField { base, .. }
                | Expr::Index { base, .. } = node
            {
                x = base;
            } else if let Expr::Unary { op: UnOp::Deref, operand } = node {
                if let Some(&pty) = checked.expr_ty.get(operand.ix()) {
                    if matches!(checked.types.view().node(pty), Ok(PNode::Ptr(..))) {
                        how = MUT_THROUGH_RAW;
                    }
                }
                x = operand;
            } else {
                break;
            }
        }
    }

    let mark_chain = |start: ExprId, flags: &mut [bool]| {
        let mut cur = start;
        for _ in 0..16 {
            if let Some(slot) = flags.get_mut(cur.ix()) {
                *slot = true;
            }
            let Some(Expr::Paren(i) | Expr::Ref { operand: i, .. } | Expr::Unary { op: UnOp::Deref, operand: i })
                = body.exprs.get(cur.ix()).copied() else { break };
            cur = i;
        }
    };

    for stmt in body.stmts {
        let Some((_, src, init, _)) = local_alias(body, stmt, Some(&mut escapes_whole)) else { continue };
        if self_pats.contains(&src) {
            mark_chain(init, &mut consumed);
        }
    }

    let mut readable = FieldSet::EMPTY;
    let mut writable = FieldSet::EMPTY;

    // Helper lookups into `checked.fields`, `checked.callees`, `checked.expr_defs`.
    let field_at = |e: ExprId| -> Option<u32> {
        let (es, fs) = (checked.fields.column::<0>(), checked.fields.column::<2>());
        let idx = es.binary_search(&e).ok()?;
        fs.get(idx).copied()
    };
    let callee_at = |e: ExprId| -> Option<ItemKey> {
        let (es, ks) = (checked.callees.column::<0>(), checked.callees.column::<1>());
        if let Ok(idx) = es.binary_search(&e) {
            return ks.get(idx).copied();
        }
        if let Some(Expr::Call { callee, .. }) = body.exprs.get(e.ix()).copied() {
            let (des, defs) = (checked.expr_defs.column::<0>(), checked.expr_defs.column::<1>());
            if let Ok(idx) = des.binary_search(&callee) {
                if let Some(&Def::Fn(k)) = defs.get(idx) {
                    return Some(k);
                }
            }
        }
        None
    };

    // 1. Direct field reads/writes on `self`.
    for (ix, &node) in body.exprs.iter().enumerate() {
        let (Expr::Field { base, .. } | Expr::TupleField { base, .. }) = node else { continue };
        let Some(pat) = peel_local_for_field(body, base, Some(&mut escapes_whole)) else { continue };
        if !self_pats.contains(&pat) {
            continue;
        }
        mark_chain(base, &mut consumed);
        let Ok(index) = u32::try_from(ix) else {
            return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
        };
        let e = ExprId(index);
        let Some(field_idx) = field_at(e) else {
            escapes_whole = true;
            continue;
        };
        if field_idx >= u32::from(FieldSet::MAX_FIELDS) {
            escapes_whole = true;
            continue;
        }
        let Ok(field) = u16::try_from(field_idx) else {
            escapes_whole = true;
            continue;
        };
        let bit = FieldSet::singleton(field);
        readable = readable.union(bit);
        if mutable.get(ix) == Some(&MUT_DIRECT) {
            writable = writable.union(bit);
        }
    }

    // 2. Method calls and free calls passing `self`.
    let mut seen_uses: HashSet<(ItemKey, u16), Alloc<'a>> = HashSet::new_in(alloc);
    for (ix, &node) in body.exprs.iter().enumerate() {
        let Ok(index) = u32::try_from(ix) else {
            return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
        };
        let e = ExprId(index);
        let (recv_opt, args_list) = if let Expr::MethodCall { receiver, args, .. } = node {
            (Some(receiver), args)
        } else if let Expr::Call { args, .. } = node {
            (None, args)
        } else {
            continue;
        };
        let Ok(args) = body.expr_list(args_list) else {
            escapes_whole = true;
            continue;
        };
        let offset = usize::from(recv_opt.is_some());
        let mut check_arg = |param_idx: u16, arg_expr: ExprId| {
            let Some((pat, _)) = peel_local_for_arg(body, arg_expr, Some(&mut escapes_whole)) else { return };
            if !self_pats.contains(&pat) {
                return;
            }
            mark_chain(arg_expr, &mut consumed);
            match callee_at(e) {
                Some(k) => {
                    if seen_uses.insert((k, param_idx)) {
                        callee_uses.push((k, param_idx));
                    }
                }
                None => escapes_whole = true,
            }
        };
        if let Some(r) = recv_opt {
            check_arg(0, r);
        }
        let plan = crate::CallArgBinding::lookup(bindings, e);
        for (source, &a) in args.iter().enumerate() {
            let formal = crate::ArgBindingPlan::source_to_param(plan, source);
            let Ok(param) = u16::try_from(offset + formal) else {
                return InferredMethodView { direct: FieldView::EMPTY, callee_uses, escapes_whole: true };
            };
            check_arg(param, a);
        }
    }

    // 3. Any remaining unconsumed reference to `self` escapes the whole receiver.
    for (ix, &node) in body.exprs.iter().enumerate() {
        let Expr::Local(pat) = node else { continue };
        if consumed.get(ix) != Some(&true) && self_pats.contains(&pat) {
            escapes_whole = true;
            break;
        }
    }

    InferredMethodView { direct: FieldView::new(readable, writable), callee_uses, escapes_whole }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_ty::view_ty::{FieldSet, PlaceViewTy, ViewMut};

    use super::{
        BasePlaceId, CheckError, Checked, DiagCode, DropWith, Expr, ExprId, FieldView, ItemKey,
        Malformed, Mutbl, Name, PNode, PatId, ScopedCallArg, ViewCheckError, ViewScope,
        infer_private_method_view, infer_private_method_view_with_bindings,
    };

    // ExportState fields mirroring the CachedHitSink split scenario:
    const EXPORT_STATE: u32 = 100;
    const F_CLOBBERS: u16 = 0;
    const F_HEAT: u16 = 1;
    const F_FLAGS: u16 = 2;
    const F_WALK: u16 = 3;
    const F_TLS_GETTER: u16 = 4;
    const F_CODEGEN_OPTS: u16 = 5;

    #[test]
    fn cached_hit_sink_scenario_splits_export_state_with_zero_conflict_and_auto_narrows() {
        let h = heap();
        let alloc = h.alloc();
        let mut scope = blaze_own::LinearGuard::new(ViewScope::new(), |scope| scope.drop_with(alloc));

        // Caller holds `&mut ExportState` (`FieldSet::ALL`).
        let state = BasePlaceId::of_pat(PatId(1));
        assert_eq!(with alloc = alloc { scope.bind_whole_mut(state, EXPORT_STATE) }, Ok(()));

        // Callee takes:
        //   param 0: `&mut ExportState.{clobbers, heat, flags}`
        //   param 1: `&ExportState.{walk, tls_getter}`
        //   param 2: `&ExportState.{walk, codegen_opts}` (overlapping shared `walk` is legal!)
        let mut_fields = FieldSet::from_fields(&[F_CLOBBERS, F_HEAT, F_FLAGS]);
        let ro_walk_tls = FieldSet::from_fields(&[F_WALK, F_TLS_GETTER]);
        let ro_walk_opts = FieldSet::from_fields(&[F_WALK, F_CODEGEN_OPTS]);

        let view_mut_sink = PlaceViewTy::unique(EXPORT_STATE, mut_fields);
        let view_ro_walk = PlaceViewTy::shared(EXPORT_STATE, ro_walk_tls);
        let view_ro_opts = PlaceViewTy::shared(EXPORT_STATE, ro_walk_opts);

        // Call-site check auto-narrows `&mut ExportState` to all three disjoint/shared-overlap views!
        assert_eq!(
            scope.check_call(
                &[
                    ScopedCallArg { param_idx: 0, base_place: state, target_view: view_mut_sink },
                    ScopedCallArg { param_idx: 1, base_place: state, target_view: view_ro_walk },
                    ScopedCallArg { param_idx: 2, base_place: state, target_view: view_ro_opts },
                ],
                alloc,
            ),
            Ok(())
        );

        // Inside the callee body: verify permitted reads/writes and reject out-of-view & shared writes.
        let mut callee_scope = blaze_own::LinearGuard::new(ViewScope::new(), |scope| scope.drop_with(alloc));
        let p_mut = BasePlaceId::of_pat(PatId(10));
        let p_ro = BasePlaceId::of_pat(PatId(11));
        assert_eq!(with alloc = alloc { callee_scope.bind_place(p_mut, view_mut_sink) }, Ok(()));
        assert_eq!(with alloc = alloc { callee_scope.bind_place(p_ro, view_ro_walk) }, Ok(()));

        assert_eq!(callee_scope.check_field_access(p_mut, F_CLOBBERS, ViewMut::Mut), Ok(()));
        assert_eq!(callee_scope.check_field_access(p_mut, F_HEAT, ViewMut::Mut), Ok(()));
        assert_eq!(callee_scope.check_field_access(p_mut, F_FLAGS, ViewMut::Shared), Ok(()));
        assert_eq!(callee_scope.check_field_access(p_ro, F_WALK, ViewMut::Shared), Ok(()));
        assert_eq!(callee_scope.check_field_access(p_ro, F_TLS_GETTER, ViewMut::Shared), Ok(()));

        // Out-of-view read on `p_mut.walk` is rejected!
        assert_eq!(
            callee_scope.check_field_access(p_mut, F_WALK, ViewMut::Shared),
            Err(ViewCheckError::FieldOutsideView { field: F_WALK, allowed: mut_fields })
        );
        // Out-of-view read on `p_ro.codegen_opts` is rejected!
        assert_eq!(
            callee_scope.check_field_access(p_ro, F_CODEGEN_OPTS, ViewMut::Shared),
            Err(ViewCheckError::FieldOutsideView { field: F_CODEGEN_OPTS, allowed: ro_walk_tls })
        );
        // Write through shared view `p_ro.walk` is rejected!
        assert_eq!(
            callee_scope.check_field_access(p_ro, F_WALK, ViewMut::Mut),
            Err(ViewCheckError::MutFromShared { field: F_WALK })
        );
    }

    #[test]
    fn rejects_overlapping_mut_borrows_and_invalid_narrowing() {
        let h = heap();
        let alloc = h.alloc();
        let mut scope = blaze_own::LinearGuard::new(ViewScope::new(), |scope| scope.drop_with(alloc));

        let state_a = BasePlaceId::of_pat(PatId(1));
        let state_b = BasePlaceId::of_pat(PatId(2));
        let ro_state = BasePlaceId::of_pat(PatId(3));

        assert_eq!(with alloc = alloc { scope.bind_whole_mut(state_a, EXPORT_STATE) }, Ok(()));
        assert_eq!(with alloc = alloc { scope.bind_whole_mut(state_b, EXPORT_STATE) }, Ok(()));
        assert_eq!(with alloc = alloc { scope.bind_whole_shared(ro_state, EXPORT_STATE) }, Ok(()));

        let v_clobbers_heat = PlaceViewTy::unique(
            EXPORT_STATE,
            FieldSet::from_fields(&[F_CLOBBERS, F_HEAT]),
        );
        let v_heat_flags = PlaceViewTy::unique(
            EXPORT_STATE,
            FieldSet::from_fields(&[F_HEAT, F_FLAGS]),
        );
        let v_heat_shared = PlaceViewTy::shared(EXPORT_STATE, FieldSet::singleton(F_HEAT));

        // 1. Overlapping `&mut` + `&mut` on the same base place -> ViewConflict naming `F_HEAT`!
        assert_eq!(
            scope.check_call(
                &[
                    ScopedCallArg { param_idx: 0, base_place: state_a, target_view: v_clobbers_heat },
                    ScopedCallArg { param_idx: 1, base_place: state_a, target_view: v_heat_flags },
                ],
                alloc,
            ),
            Err(ViewCheckError::ViewConflict {
                param_a: 0,
                param_b: 1,
                overlap: FieldSet::singleton(F_HEAT),
            })
        );

        // 2. Overlapping `&mut` + `&` on the same base place -> ViewConflict naming `F_HEAT`!
        assert_eq!(
            scope.check_call(
                &[
                    ScopedCallArg { param_idx: 0, base_place: state_a, target_view: v_clobbers_heat },
                    ScopedCallArg { param_idx: 1, base_place: state_a, target_view: v_heat_shared },
                ],
                alloc,
            ),
            Err(ViewCheckError::ViewConflict {
                param_a: 0,
                param_b: 1,
                overlap: FieldSet::singleton(F_HEAT),
            })
        );

        // 3. Same overlapping `&mut` views on DIFFERENT base places (`state_a` vs `state_b`) -> OK!
        assert_eq!(
            scope.check_call(
                &[
                    ScopedCallArg { param_idx: 0, base_place: state_a, target_view: v_clobbers_heat },
                    ScopedCallArg { param_idx: 1, base_place: state_b, target_view: v_heat_flags },
                ],
                alloc,
            ),
            Ok(())
        );

        // 4. Escalating `&ExportState` (`Shared`) to `&mut ExportState.{...}` -> InvalidNarrowing!
        assert_eq!(
            scope.check_call(
                &[ScopedCallArg {
                    param_idx: 0,
                    base_place: ro_state,
                    target_view: v_clobbers_heat,
                }],
                alloc,
            ),
            Err(ViewCheckError::InvalidNarrowing {
                have: PlaceViewTy::whole_shared(EXPORT_STATE),
                want: v_clobbers_heat,
            })
        );

        // 5. Partial view cannot widen to a field outside its own FieldSet.
        let mark = scope.push_scope();
        let partial = BasePlaceId::of_pat(PatId(4));
        assert_eq!(with alloc = alloc { scope.bind_place(partial, v_clobbers_heat) }, Ok(()));
        assert_eq!(
            scope.check_narrow(partial, v_heat_flags),
            Err(ViewCheckError::InvalidNarrowing {
                have: v_clobbers_heat,
                want: v_heat_flags,
            })
        );
        // Narrowing `&mut {clobbers, heat}` to `&{heat}` succeeds.
        assert_eq!(scope.check_narrow(partial, v_heat_shared), Ok(v_heat_shared));

        // 6. Splitting a partial view in scope produces two disjoint sub-bindings.
        let left_p = BasePlaceId::of_pat(PatId(5));
        let right_p = BasePlaceId::of_pat(PatId(6));
        let split_res = with alloc = alloc { scope.split_place(partial, left_p, FieldSet::singleton(F_CLOBBERS), right_p) };
        let Ok((left_v, right_v)) = split_res else {
            panic!("valid view split must succeed");
        };
        assert_eq!(left_v, PlaceViewTy::unique(EXPORT_STATE, FieldSet::singleton(F_CLOBBERS)));
        assert_eq!(right_v, PlaceViewTy::unique(EXPORT_STATE, FieldSet::singleton(F_HEAT)));
        assert_eq!(scope.check_field_access(left_p, F_CLOBBERS, ViewMut::Mut), Ok(()));
        assert_eq!(scope.check_field_access(right_p, F_HEAT, ViewMut::Mut), Ok(()));
        assert_eq!(
            scope.check_field_access(left_p, F_HEAT, ViewMut::Shared),
            Err(ViewCheckError::FieldOutsideView {
                field: F_HEAT,
                allowed: FieldSet::singleton(F_CLOBBERS),
            })
        );

        scope.pop_scope(mark);
        assert_eq!(scope.lookup(partial), None);
    }

    #[test]
    fn reordered_arguments_use_formal_views_and_inferred_receiver_edges() -> Result<(), CheckError> {
        use blaze_own::LinearGuard;
        use crate::{CallArgSpec, Needs, Outcome};

        let alloc = heap().alloc();
        let mut fx = crate::fixture::Fx::new();
        let field = fx.u32();
        let state = fx.strukt("State", 0, &[("a", field), ("b", field)]);
        let ty = fx.adt(state, &[]);
        let shared = fx.r(Mutbl::Not, ty);
        let unit = fx.unit();
        let owner = fx.func("owner", 0, &[shared, shared], unit, [].into());
        let read = fx.func("read", 0, &[shared, shared], unit, [].into());
        let views = [
            (0, FieldView::shared(FieldSet::singleton(0))),
            (1, FieldView::shared(FieldSet::singleton(1))),
        ];
        fx.set_param_views(owner, &views);
        fx.set_param_views(read, &views);
        let left = Some(Name::of("left"));
        let right = Some(Name::of("right"));
        fx.set_param_names(read, &[left, right]);
        fx.finish();

        let mut b = crate::fixture::Bb::new();
        b.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let this = b.param("self");
        let other = b.param("other");
        let callee = b.path(&["read"]);
        let first = b.local(other);
        let second = b.local(this);
        let root = b.call(callee, &[first, second]);
        let body = b.view(owner, root);
        let specs = [
            CallArgSpec { expr: first, label: right, span_start: Some(0) },
            CallArgSpec { expr: second, label: left, span_start: Some(1) },
        ];
        let mut tc = crate::InferCtx::new_in(alloc);
        let (out, report) = crate::check_with_named_args(&body, &fx, &mut tc, &Needs::new_in(alloc), &specs, alloc)?;
        let report = LinearGuard::new(report, |r| r.drop_with(alloc));
        let Outcome::Done(checked) = out else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert_eq!(report.bindings.len(), 1);
        let inferred = infer_private_method_view_with_bindings(&body, &checked, &report.bindings, alloc);
        assert!(!inferred.escapes_whole);
        assert_eq!(inferred.callee_uses.as_slice(), &[(read, 0)]);
        Ok(())
    }

    #[test]
    fn machine_enforces_view_reads_writes_coercions_and_infers_private_methods() -> Result<(), CheckError> {
        let mut fx = crate::fixture::Fx::new();
        let u32_t = fx.u32();
        let unit_t = fx.unit();
        let s_adt = fx.strukt("S", 0, &[("a", u32_t), ("b", u32_t), ("c", u32_t)]);
        let empty_args = fx.list(&[]);
        let s_ty = fx.ty(PNode::Adt(s_adt, empty_args));
        let ref_s = fx.ty(PNode::Ref(Mutbl::Not, s_ty));
        let mut_s = fx.ty(PNode::Ref(Mutbl::Mut, s_ty));

        let imp = fx.imp("impl S", 0, s_ty, None, &[], std::vec::Vec::new());
        // `fn read_a(&self.{a}) -> u32`
        let read_a = fx.impl_fn(imp, "read_a", true, &[ref_s], u32_t);
        fx.set_param_views(read_a, &[(0, FieldView::shared(FieldSet::singleton(0)))]);
        // `fn bump_b(&self.{a, mut b})` (underlying `&mut S` because `b` is mut)
        let bump_b = fx.impl_fn(imp, "bump_b", true, &[mut_s], unit_t);
        fx.set_param_views(
            bump_b,
            &[(0, FieldView::new(FieldSet::from_fields(&[0, 1]), FieldSet::singleton(1)))],
        );
        // `fn takes_whole(&self)` (no view annotation -> whole `&S`)
        let _takes_whole = fx.impl_fn(imp, "takes_whole", true, &[ref_s], unit_t);
        // `fn priv_helper(&mut self)` (private method for inference test)
        let priv_helper = fx.impl_fn(imp, "priv_helper", true, &[mut_s], u32_t);
        fx.finish();

        let run = |b: &crate::fixture::Bb, owner: ItemKey, root: ExprId| -> Result<Checked<'static>, CheckError> {
            let a = heap().alloc();
            let mut tc = crate::infer::InferCtx::new_in(a);
            match crate::check_with(
                &b.view(owner, root),
                &fx,
                &mut tc,
                &crate::world::Needs::new_in(a),
                crate::machine::Plant::None,
                a,
            )? {
                crate::Outcome::Done(c) => Ok(c),
                crate::Outcome::Need(_) => Err(CheckError::Malformed(Malformed::HoleInAnswer)),
            }
        };

        // 1. Inside `bump_b(&self.{a, mut b})`:
        //    - reading `self.a`, mutating `self.b = 1u32`, and calling `self.read_a()` (narrowing!) -> CLEAN!
        {
            let mut b = crate::fixture::Bb::new();
            let p_self = b.param("self");
            let s0_a = b.local(p_self);
            let f_a = b.e(Expr::Field { base: s0_a, name: Name::of("a") });
            let st0 = b.semi(f_a);
            let s0_b = b.local(p_self);
            let f_b = b.e(Expr::Field { base: s0_b, name: Name::of("b") });
            let lit1 = b.int(Some(crate::body::IntSuffix::Uint(crate::ids::UintTy::U32)));
            let assign = b.e(Expr::Assign { lhs: f_b, rhs: lit1 });
            let st1 = b.semi(assign);
            let s0_call = b.local(p_self);
            let mcall = b.method(s0_call, "read_a", &[]);
            let st2 = b.semi(mcall);
            let root = b.block(&[st0, st1, st2], None);
            let c = run(&b, bump_b, root)?;
            assert!(c.diags.is_empty(), "valid view reads/writes/narrowing must pass, got {:?}", c.diags);
        }

        // 2. Inside `bump_b(&self.{a, mut b})`: reading `self.c` (outside view) -> ViewFieldOutside naming `c`!
        {
            let mut b = crate::fixture::Bb::new();
            let p_self = b.param("self");
            let s0 = b.local(p_self);
            let f_c = b.e(Expr::Field { base: s0, name: Name::of("c") });
            let st0 = b.semi(f_c);
            let root = b.block(&[st0], None);
            let c = run(&b, bump_b, root)?;
            assert!(
                c.diags.iter().any(|d| d.code == DiagCode::ViewFieldOutside && d.name == Some(Name::of("c"))),
                "expected ViewFieldOutside for `c`, got {:?}",
                c.diags
            );
        }

        // 3. Inside `bump_b(&self.{a, mut b})`: mutating `self.a = 1u32` (shared in view) -> ViewMutatingShared naming `a`!
        {
            let mut b = crate::fixture::Bb::new();
            let p_self = b.param("self");
            let s0 = b.local(p_self);
            let f_a = b.e(Expr::Field { base: s0, name: Name::of("a") });
            let lit1 = b.int(Some(crate::body::IntSuffix::Uint(crate::ids::UintTy::U32)));
            let assign = b.e(Expr::Assign { lhs: f_a, rhs: lit1 });
            let st0 = b.semi(assign);
            let root = b.block(&[st0], None);
            let c = run(&b, bump_b, root)?;
            assert!(
                c.diags.iter().any(|d| d.code == DiagCode::ViewMutatingShared && d.name == Some(Name::of("a"))),
                "expected ViewMutatingShared for `a`, got {:?}",
                c.diags
            );
        }

        // 4. Inside `bump_b(&self.{a, mut b})`: calling `self.takes_whole()` -> ViewInvalidNarrowing!
        {
            let mut b = crate::fixture::Bb::new();
            let p_self = b.param("self");
            let s0 = b.local(p_self);
            let mcall = b.method(s0, "takes_whole", &[]);
            let st0 = b.semi(mcall);
            let root = b.block(&[st0], None);
            let c = run(&b, bump_b, root)?;
            assert!(
                c.diags.iter().any(|d| d.code == DiagCode::ViewInvalidNarrowing),
                "expected ViewInvalidNarrowing when calling whole-&self method, got {:?}",
                c.diags
            );
        }

        // 5. Private method inference: `fn priv_helper(&mut self) -> u32 { self.b = 1u32; self.a }`
        //    infers `readable = {0, 1}, writable = {1}, escapes_whole = false`!
        {
            let mut b = crate::fixture::Bb::new();
            let p_self = b.param("self");
            let s_b = b.local(p_self);
            let f_b = b.e(Expr::Field { base: s_b, name: Name::of("b") });
            let lit1 = b.int(Some(crate::body::IntSuffix::Uint(crate::ids::UintTy::U32)));
            let assign = b.e(Expr::Assign { lhs: f_b, rhs: lit1 });
            let st0 = b.semi(assign);
            let s_a = b.local(p_self);
            let f_a = b.e(Expr::Field { base: s_a, name: Name::of("a") });
            let root = b.block(&[st0], Some(f_a));
            let c = run(&b, priv_helper, root)?;
            assert!(c.diags.is_empty(), "priv_helper body must check clean: {:?}", c.diags);
            let h = heap();
            let inferred = infer_private_method_view(&b.view(priv_helper, root), &c, h.alloc());
            assert!(!inferred.escapes_whole);
            assert_eq!(inferred.direct.readable, FieldSet::from_fields(&[0, 1]));
            assert_eq!(inferred.direct.writable, FieldSet::singleton(1));
            assert!(inferred.callee_uses.is_empty());
        }
        Ok(())
    }
}
