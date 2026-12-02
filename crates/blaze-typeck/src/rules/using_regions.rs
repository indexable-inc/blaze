//! End-to-end `using` capability resolution, `with` lexical scoping, `region tmp = ...;`,
//! `T in r` region provenance, escape checking, and unique-region inference (`blaze-typeck`).
//!
//! Runs in `Machine::end_sequence` right after `select_all()` when every local binding's type
//! and every callee's instantiated `using` parameter types are settled.
//!
//! - Zero-cost O(1) fast path when the body uses no `using`, `with`, `region`, or `in r`.
//! - Explicit iterative work stack (zero recursion, bounded steps: Rule 18).
//! - Delegates transitive region escape proofs to [`blaze_ty::region_ty::RegionAnalysis`] via
//!   [`crate::rules::region_escape::RegionEnv`].
//! - Records resolved implicit call arguments into `Machine::call_using_args` (zero TLS,
//!   lowered directly to trailing ABI arguments in MIR/LIR/flow) and records local region
//!   ownership into `Machine::local_region_owners` (read by `front2/drop_with.rs`).

use blaze_own::{Alloc, Vec};
use blaze_ty::region_ty::{LexicalRegionId, RegionScope, RegionTyId};

use crate::body::{Expr, Pat, Stmt, StructBase};
use crate::columns::{AdjustKind, UsingPassMode};
use crate::diag::{About, At, DiagCode};
use crate::error::Stop;
use crate::ids::{ExprId, ItemKey, LangItem, Mutbl, Name, PatId, StmtId};
use crate::machine::Machine;
use crate::rules::region_escape::RegionEnv;
use crate::ty::{Goal, Ty, TyList, TyView, TypeCtx};
use crate::world::{Def, World};

/// Maximum iterative work-stack steps in one body pass (Rule 18).
const MAX_STEPS: usize = 1 << 16;
/// Maximum structural type comparison depth (Rule 18).
const MAX_TY_DEPTH: usize = 32;

#[derive(Clone, Copy, Debug)]
struct ActiveCap {
    pat: PatId,
    name: Name,
    ty: Ty,
    is_mut: bool,
    is_with: bool,
}

#[derive(Clone, Copy, Debug)]
struct ActiveRegion {
    name: Name,
    id: LexicalRegionId,
    pat: PatId,
    is_caller: bool,
}

#[derive(Clone, Copy, Debug)]
enum Action {
    EnterExpr(ExprId),
    ExitExpr(ExprId),
    EnterStmt(StmtId),
    ExitStmt(StmtId),
    BindPat {
        pat: PatId,
        from_expr: ExprId,
    },
    ExitBlock {
        expr: ExprId,
        ctx_mark: usize,
        reg_mark: usize,
        local_regions_start: usize,
    },
}

/// Structural type equality over `TypeCtx` ignoring erased lifetimes (explicit iterative worklist
/// bounded by `MAX_TY_DEPTH`, zero direct recursion per Rule 18).
fn ty_eq<C: TypeCtx>(cx: &mut C, a: Ty, b: Ty, start_depth: usize) -> bool {
    const WORKLIST_CAP: usize = 128;
    let mut stack = [(a, b, start_depth); WORKLIST_CAP];
    let mut sp = 1usize;

    while sp > 0 {
        sp -= 1;
        let Some(&(a, b, depth)) = stack.get(sp) else {
            return false;
        };
        if depth > MAX_TY_DEPTH {
            return false;
        }
        let a = cx.shallow_resolve(a);
        let b = cx.shallow_resolve(b);
        if a == b {
            continue;
        }
        let mut push_pair = |x: Ty, y: Ty, d: usize| -> bool {
            let Some(slot) = stack.get_mut(sp) else {
                return false;
            };
            *slot = (x, y, d);
            sp += 1;
            true
        };
        let push_list = |tcx: &mut C, l1: TyList, l2: TyList, d: usize, buf: &mut [(Ty, Ty, usize); WORKLIST_CAP], top: &mut usize| -> bool {
            let n = tcx.list_len(l1);
            if n != tcx.list_len(l2) {
                return false;
            }
            for i in 0..n {
                let Some(slot) = buf.get_mut(*top) else {
                    return false;
                };
                *slot = (tcx.list_get(l1, i), tcx.list_get(l2, i), d);
                *top += 1;
            }
            true
        };
        match (cx.view(a), cx.view(b)) {
            (TyView::Bool, TyView::Bool)
            | (TyView::Char, TyView::Char)
            | (TyView::Str, TyView::Str)
            | (TyView::Never, TyView::Never) => {}
            (TyView::Int(x), TyView::Int(y)) if x == y => {}
            (TyView::Uint(x), TyView::Uint(y)) if x == y => {}
            (TyView::Float(x), TyView::Float(y)) if x == y => {}
            (TyView::Param(x), TyView::Param(y)) if x == y => {}
            (TyView::Foreign(k1), TyView::Foreign(k2)) if k1 == k2 => {}
            (TyView::ConstParam(p1), TyView::ConstParam(p2)) if p1 == p2 => {}
            (TyView::Ref(m1, t1), TyView::Ref(m2, t2))
            | (TyView::Ptr(m1, t1), TyView::Ptr(m2, t2))
                if m1 == m2 =>
            {
                if !push_pair(t1, t2, depth + 1) {
                    return false;
                }
            }
            (TyView::Slice(t1), TyView::Slice(t2)) => {
                if !push_pair(t1, t2, depth + 1) {
                    return false;
                }
            }
            (TyView::Array(t1, c1), TyView::Array(t2, c2)) => {
                if !push_pair(t1, t2, depth + 1) || !push_pair(c1, c2, depth + 1) {
                    return false;
                }
            }
            (TyView::Adt(k1, l1), TyView::Adt(k2, l2))
            | (TyView::Opaque(k1, l1), TyView::Opaque(k2, l2))
            | (TyView::FnDef(k1, l1), TyView::FnDef(k2, l2))
                if k1 == k2 =>
            {
                if !push_list(cx, l1, l2, depth + 1, &mut stack, &mut sp) {
                    return false;
                }
            }
            (TyView::Tuple(l1), TyView::Tuple(l2)) | (TyView::Union(l1), TyView::Union(l2)) => {
                if !push_list(cx, l1, l2, depth + 1, &mut stack, &mut sp) {
                    return false;
                }
            }
            (TyView::Record(s1, l1), TyView::Record(s2, l2)) if s1 == s2 => {
                if !push_list(cx, l1, l2, depth + 1, &mut stack, &mut sp) {
                    return false;
                }
            }
            (TyView::FnPtr(l1, h1), TyView::FnPtr(l2, h2)) if h1 == h2 => {
                if !push_list(cx, l1, l2, depth + 1, &mut stack, &mut sp) {
                    return false;
                }
            }
            (TyView::ConstValue { ty: t1, bits: b1 }, TyView::ConstValue { ty: t2, bits: b2 })
                if b1 == b2 =>
            {
                if !push_pair(t1, t2, depth + 1) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Checks whether active capability binding `cap` can satisfy a required `using` type `req_ty`,
/// returning the exact zero-TLS passing mode (`CopyLocal`, `Borrow`, or `Reborrow`).
fn match_capability<C: TypeCtx>(
    cx: &mut C,
    cap: ActiveCap,
    req_ty: Ty,
) -> Option<UsingPassMode> {
    let req_ty = cx.shallow_resolve(req_ty);
    let cap_ty = cx.shallow_resolve(cap.ty);

    // 1. Exact type match.
    if ty_eq(cx, cap_ty, req_ty, 0) {
        return Some(match cx.view(req_ty) {
            // Reborrow `&mut T` so subsequent calls in the same scope can still use `cap`!
            TyView::Ref(Mutbl::Mut, _) => UsingPassMode::Reborrow { mutbl: Mutbl::Mut },
            _ => UsingPassMode::CopyLocal,
        });
    }

    // 2. Reference coercions / borrows from owned or `&mut` capability bindings.
    match cx.view(req_ty) {
        TyView::Ref(Mutbl::Not, inner_req) => {
            // `&mut T` -> `&T` reborrow coercion.
            if let TyView::Ref(Mutbl::Mut, inner_cap) = cx.view(cap_ty)
                && ty_eq(cx, inner_cap, inner_req, 0)
            {
                return Some(UsingPassMode::Reborrow { mutbl: Mutbl::Not });
            }
            // Owned `T` (e.g. `region tmp = Arena::new();`) -> `&T` borrow.
            if ty_eq(cx, cap_ty, inner_req, 0) {
                return Some(UsingPassMode::Borrow { mutbl: Mutbl::Not });
            }
            None
        }
        TyView::Ref(Mutbl::Mut, inner_req) => {
            // Owned `mut T` (e.g. `region mut tmp = Arena::new();`) -> `&mut T` borrow.
            if cap.is_mut && ty_eq(cx, cap_ty, inner_req, 0) {
                return Some(UsingPassMode::Borrow { mutbl: Mutbl::Mut });
            }
            None
        }
        _ => None,
    }
}

/// Target receiver provenance for a call or method call, used for:
/// 1. Receiver-owner disambiguation (`a.push(1)` binds `using alloc` directly from `a`'s owning region).
/// 2. Shorter-lived region escape rejection on mutating calls (`&mut self` cannot allocate into or
///    accept a region shorter-lived than the receiver).
#[derive(Clone, Copy, Debug, Default)]
struct CallTarget {
    receiver_owner: Option<PatId>,
    recv_is_mut: bool,
    recv_scope_rid: Option<LexicalRegionId>,
    recv_scope_depth: Option<usize>,
    recv_is_primitive: bool,
}

/// Scope depth of a lexical region: `0` for caller/function-root scope (outermost),
/// `1 + pos` for a local `region` at index `pos` in `local_region_stack`.
fn region_depth(
    rid: Option<LexicalRegionId>,
    local_region_stack: &[LexicalRegionId],
) -> usize {
    match rid {
        None => 0,
        Some(r) => local_region_stack.iter().position(|&x| x == r).map_or(0, |pos| pos + 1),
    }
}

/// Peels one reference layer (`&T` / `&mut T`) for primitive checks on a receiver type.
fn peel_ref_ty<C: TypeCtx>(cx: &mut C, ty: Ty) -> Ty {
    let t = cx.shallow_resolve(ty);
    match cx.view(t) {
        TyView::Ref(_, inner) => cx.shallow_resolve(inner),
        _ => t,
    }
}

/// Extracts `(name, is_mut)` from a simple binding pattern `Pat::Bind`.
fn bind_info(body: &crate::body::BodyView<'_>, pat: PatId) -> Option<(Name, bool)> {
    match body.pat(pat).ok()? {
        Pat::Bind { ann, name, .. } => Some((name, ann.mutable)),
        _ => None,
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Records a call or method call whose callee has trailing `using` parameters for
    /// lexical capability resolution in [`Self::check_using_and_regions`].
    pub(crate) fn record_pending_using_call(&mut self, call: ExprId, callee: ItemKey, using_tys: TyList) {
        if let Some(slot) = self.pending_using_calls.iter_mut().find(|(c, _, _)| *c == call) {
            *slot = (call, callee, using_tys);
        } else {
            self.pending_using_calls.push((call, callee, using_tys));
        }
    }

    /// Unified post-inference check for `using` capability threading, `with` lexical scopes,
    /// `region tmp = ...;`, `T in r` provenance, and region escape safety.
    pub(crate) fn check_using_and_regions(&mut self) -> Result<(), Stop> {
        let owner_sig = self.reads.fn_sig(self.body.owner)?;
        let owner_has_features = owner_sig.is_some_and(|s| {
            !s.using_params.is_empty()
                || s.explicit_empty_using
                || s.return_region.is_some()
                || !s.param_regions.is_empty()
        });

        // Fast path: 0 work and 0 allocations for ordinary Rust bodies.
        if !owner_has_features
            && self.pending_using_calls.is_empty()
            && self.body.region_stmts.is_empty()
            && self.body.with_stmts.is_empty()
            && self.body.with_blocks.is_empty()
            && self.body.pat_regions.is_empty()
            && self.body.expr_regions.is_empty()
        {
            return Ok(());
        }

        let alloc = self.alloc;
        let mut region_env = RegionEnv::new_in(alloc);
        let scalar_rty = region_env.analysis.scalar(0);
        let mut next_region_id: u32 = 1;

        let mut ctx_bindings: Vec<ActiveCap, Alloc<'a>> = Vec::new_in(alloc);
        let mut ctx_frames: Vec<usize, Alloc<'a>> = Vec::new_in(alloc);
        ctx_frames.push(0);

        let mut active_regions: Vec<ActiveRegion, Alloc<'a>> = Vec::new_in(alloc);
        let mut local_region_stack: Vec<LexicalRegionId, Alloc<'a>> = Vec::new_in(alloc);
        // Base index in `local_region_stack` for the innermost enclosing function/closure body
        // so `return` inside a closure checks only regions declared inside that closure.
        let mut return_region_base: Vec<usize, Alloc<'a>> = Vec::new_in(alloc);
        return_region_base.push(0);

        let n_pats = self.body.pats.len();
        let n_exprs = self.body.exprs.len();
        let mut pat_region_ty: Vec<RegionTyId, Alloc<'a>> = Vec::with_capacity_in(n_pats, alloc);
        pat_region_ty.resize(n_pats, scalar_rty);
        let mut pat_owner_region: Vec<Option<PatId>, Alloc<'a>> = Vec::with_capacity_in(n_pats, alloc);
        pat_owner_region.resize(n_pats, None);
        let mut pat_decl_region: Vec<Option<LexicalRegionId>, Alloc<'a>> =
            Vec::with_capacity_in(n_pats, alloc);
        pat_decl_region.resize(n_pats, None);
        // Lexical closure/async-block nesting depth where each pattern binding was declared
        // (`0` = function root body, `1+` = inside nested closure/async block).
        let mut pat_closure_depth: Vec<u16, Alloc<'a>> = Vec::with_capacity_in(n_pats, alloc);
        pat_closure_depth.resize(n_pats, 0);
        // Per enclosing closure/async block frame (index `k` = closure depth `k + 1`):
        // outer-declared region types and owner pats captured by that closure/async block.
        let mut closure_captures: Vec<Vec<(RegionTyId, Option<PatId>), Alloc<'a>>, Alloc<'a>> =
            Vec::new_in(alloc);

        let mut expr_region_ty: Vec<RegionTyId, Alloc<'a>> = Vec::with_capacity_in(n_exprs, alloc);
        expr_region_ty.resize(n_exprs, scalar_rty);
        let mut expr_owner_region: Vec<Option<PatId>, Alloc<'a>> =
            Vec::with_capacity_in(n_exprs, alloc);
        expr_owner_region.resize(n_exprs, None);

        // Seed caller regions from all function parameters (both explicit and `using`).
        for &p in self.body.params {
            if let Some((name, _)) = bind_info(&self.body, p) {
                let rid = LexicalRegionId::new(next_region_id);
                next_region_id = next_region_id.saturating_add(1);
                let _ = region_env.analysis.push_scope(RegionScope::new(rid, None, None));
                active_regions.push(ActiveRegion { name, id: rid, pat: p, is_caller: true });
            }
        }

        // Seed root capability frame from `owner_sig.using_params` and validate signature regions.
        if let Some(sig) = owner_sig {
            for u in sig.using_params {
                if let Some(&pat) = self.body.params.get(u.param_index as usize) {
                    let ty = self.ty.shallow_resolve(self.local_ty[pat.ix()]);
                    ctx_bindings.push(ActiveCap {
                        pat,
                        name: u.name,
                        ty,
                        is_mut: matches!(u.mutbl, Mutbl::Mut),
                        is_with: false,
                    });
                }
            }
            if let Some(ret_r) = sig.return_region {
                let valid = active_regions.iter().any(|r| r.name == ret_r && r.is_caller);
                if !valid {
                    self.diag(
                        DiagCode::UnknownRegion,
                        At::Expr(self.body.root),
                        About::name(ret_r),
                    );
                }
            }
            for &(p_idx, r_name) in sig.param_regions {
                if let Some(&pat) = self.body.params.get(p_idx as usize) {
                    if let Some(r) = active_regions.iter().rev().find(|r| r.name == r_name).copied() {
                        let rty = region_env.analysis.region_ref(r.id, scalar_rty, None);
                        pat_region_ty[pat.ix()] = rty;
                        pat_owner_region[pat.ix()] = Some(r.pat);
                        self.local_region_owners.push((pat, r.pat));
                    } else {
                        self.diag(DiagCode::UnknownRegion, At::Pat(pat), About::name(r_name));
                    }
                }
            }
        }

        // Explicit iterative work stack over the body.
        let mut work: Vec<Action, Alloc<'a>> = Vec::with_capacity_in(64, alloc);
        work.push(Action::EnterExpr(self.body.root));
        let mut steps: usize = 0;

        while let Some(action) = work.pop() {
            steps += 1;
            if steps > MAX_STEPS {
                break;
            }
            match action {
                Action::EnterExpr(e) => {
                    let expr = self.body.expr(e)?;
                    match expr {
                        Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
                            let ctx_mark = ctx_bindings.len();
                            ctx_frames.push(ctx_mark);
                            let reg_mark = active_regions.len();
                            let local_regions_start = local_region_stack.len();
                            work.push(Action::ExitBlock {
                                expr: e,
                                ctx_mark,
                                reg_mark,
                                local_regions_start,
                            });
                            if let Some(t) = tail {
                                work.push(Action::EnterExpr(t));
                            }
                            let slist = self.body.stmt_list(stmts)?;
                            for &s in slist.iter().rev() {
                                work.push(Action::EnterStmt(s));
                            }
                        }
                        Expr::Closure { params, body, .. } => {
                            let ctx_mark = ctx_bindings.len();
                            ctx_frames.push(ctx_mark);
                            let reg_mark = active_regions.len();
                            let local_regions_start = local_region_stack.len();
                            return_region_base.push(local_regions_start);
                            closure_captures.push(Vec::new_in(alloc));
                            let cur_closure_depth =
                                u16::try_from(closure_captures.len()).unwrap_or(u16::MAX);
                            let cur_local_reg = local_region_stack.last().copied();
                            for &p in self.body.pat_list(params)? {
                                record_pat_decl_info(
                                    &self.body,
                                    p,
                                    cur_local_reg,
                                    cur_closure_depth,
                                    &mut pat_decl_region,
                                    &mut pat_closure_depth,
                                );
                            }
                            work.push(Action::ExitBlock {
                                expr: e,
                                ctx_mark,
                                reg_mark,
                                local_regions_start,
                            });
                            work.push(Action::EnterExpr(body));
                        }
                        Expr::AsyncBlock { body, .. } => {
                            let ctx_mark = ctx_bindings.len();
                            ctx_frames.push(ctx_mark);
                            let reg_mark = active_regions.len();
                            let local_regions_start = local_region_stack.len();
                            return_region_base.push(local_regions_start);
                            closure_captures.push(Vec::new_in(alloc));
                            work.push(Action::ExitBlock {
                                expr: e,
                                ctx_mark,
                                reg_mark,
                                local_regions_start,
                            });
                            work.push(Action::EnterExpr(body));
                        }
                        _ => {
                            work.push(Action::ExitExpr(e));
                            self.push_expr_children(e, expr, &mut work)?;
                        }
                    }
                }
                Action::EnterStmt(s) => {
                    match self.body.stmt(s)? {
                        Stmt::Let { init, else_, .. } => {
                            work.push(Action::ExitStmt(s));
                            if let Some(el) = else_ {
                                work.push(Action::EnterExpr(el));
                            }
                            if let Some(ini) = init {
                                work.push(Action::EnterExpr(ini));
                            }
                        }
                        Stmt::Expr { expr, .. } => {
                            work.push(Action::EnterExpr(expr));
                        }
                        Stmt::Item => {}
                    }
                }
                Action::ExitStmt(s) => {
                    let Stmt::Let { pat, init, .. } = self.body.stmt(s)? else { continue };
                    let cur_local_reg = local_region_stack.last().copied();
                    let cur_closure_depth =
                        u16::try_from(closure_captures.len()).unwrap_or(u16::MAX);
                    record_pat_decl_info(
                        &self.body,
                        pat,
                        cur_local_reg,
                        cur_closure_depth,
                        &mut pat_decl_region,
                        &mut pat_closure_depth,
                    );

                    let (init_rty, init_owner) = match init {
                        Some(ini) => (expr_region_ty[ini.ix()], expr_owner_region[ini.ix()]),
                        None => (scalar_rty, None),
                    };

                    let is_region = self.body.is_region_stmt(s);
                    let is_with = self.body.is_with_stmt(s);

                    if is_region {
                        if let Some((name, is_mut)) = bind_info(&self.body, pat) {
                            let rid = LexicalRegionId::new(next_region_id);
                            next_region_id = next_region_id.saturating_add(1);
                            let _ = region_env.push_region(rid, None);
                            local_region_stack.push(rid);
                            active_regions.push(ActiveRegion {
                                name,
                                id: rid,
                                pat,
                                is_caller: false,
                            });
                            let ty = self.ty.shallow_resolve(self.local_ty[pat.ix()]);
                            ctx_bindings.push(ActiveCap {
                                pat,
                                name,
                                ty,
                                is_mut,
                                is_with: false,
                            });
                        }
                    } else if is_with {
                        if let Some((name, is_mut)) = bind_info(&self.body, pat) {
                            let ty = self.ty.shallow_resolve(self.local_ty[pat.ix()]);
                            ctx_bindings.push(ActiveCap {
                                pat,
                                name,
                                ty,
                                is_mut,
                                is_with: true,
                            });
                            // Preserve the underlying local region when `with alloc = &tmp` binds
                            // a local `region tmp`, so outlives/escape checks see `tmp`'s true
                            // lifetime depth instead of treating it as a caller-lived region.
                            let local_backing = init
                                .and_then(|ini| self.peel_local_expr(ini).ok().flatten())
                                .and_then(|p| {
                                    active_regions
                                        .iter()
                                        .rev()
                                        .find(|r| r.pat == p && !r.is_caller)
                                        .copied()
                                })
                                .or_else(|| {
                                    init_owner.and_then(|p| {
                                        active_regions
                                            .iter()
                                            .rev()
                                            .find(|r| r.pat == p && !r.is_caller)
                                            .copied()
                                    })
                                });
                            if let Some(backed) = local_backing {
                                active_regions.push(ActiveRegion {
                                    name,
                                    id: backed.id,
                                    pat,
                                    is_caller: false,
                                });
                            } else {
                                // Allow `T in name` to refer to a caller-lived `with name = expr` capability.
                                let rid = LexicalRegionId::new(next_region_id);
                                next_region_id = next_region_id.saturating_add(1);
                                let _ = region_env.analysis.push_scope(RegionScope::new(rid, None, None));
                                active_regions.push(ActiveRegion {
                                    name,
                                    id: rid,
                                    pat,
                                    is_caller: true,
                                });
                            }
                        }
                    }

                    // Explicit `T in r` annotations on this `let` statement.
                    let explicit_regs = self.body.pat_regions_of(pat);
                    if !explicit_regs.is_empty() {
                        let mut combined_rty = init_rty;
                        let mut first_owner: Option<PatId> = None;
                        for &(_, r_name) in explicit_regs {
                            if let Some(r) =
                                active_regions.iter().rev().find(|r| r.name == r_name).copied()
                            {
                                combined_rty =
                                    region_env.analysis.region_ref(r.id, combined_rty, None);
                                if first_owner.is_none() {
                                    first_owner = Some(r.pat);
                                }
                            } else {
                                self.diag(
                                    DiagCode::UnknownRegion,
                                    At::Pat(pat),
                                    About::name(r_name),
                                );
                            }
                        }
                        self.propagate_pat_region(
                            pat,
                            combined_rty,
                            first_owner,
                            scalar_rty,
                            &mut pat_region_ty,
                            &mut pat_owner_region,
                        );
                    } else {
                        self.propagate_pat_region(
                            pat,
                            init_rty,
                            init_owner,
                            scalar_rty,
                            &mut pat_region_ty,
                            &mut pat_owner_region,
                        );
                    }
                }
                Action::BindPat { pat, from_expr } => {
                    let cur_local_reg = local_region_stack.last().copied();
                    let cur_closure_depth =
                        u16::try_from(closure_captures.len()).unwrap_or(u16::MAX);
                    record_pat_decl_info(
                        &self.body,
                        pat,
                        cur_local_reg,
                        cur_closure_depth,
                        &mut pat_decl_region,
                        &mut pat_closure_depth,
                    );
                    let src_rty = expr_region_ty[from_expr.ix()];
                    let src_owner = expr_owner_region[from_expr.ix()];
                    self.propagate_pat_region(
                        pat,
                        src_rty,
                        src_owner,
                        scalar_rty,
                        &mut pat_region_ty,
                        &mut pat_owner_region,
                    );
                }
                Action::ExitBlock { expr, ctx_mark, reg_mark, local_regions_start } => {
                    let (tail_rty, tail_owner, tail_expr, is_closure_like) = match self.body.expr(expr)? {
                        Expr::Block { tail: Some(t), .. }
                        | Expr::ConstBlock { tail: Some(t), .. } => {
                            (expr_region_ty[t.ix()], expr_owner_region[t.ix()], Some(t), false)
                        }
                        Expr::Closure { body: t, .. } | Expr::AsyncBlock { body: t, .. } => {
                            (expr_region_ty[t.ix()], expr_owner_region[t.ix()], Some(t), true)
                        }
                        _ => (scalar_rty, None, None, false),
                    };

                    // Reject returning any value tagged with a local region declared in this block.
                    if let Some(t) = tail_expr {
                        for &rid in &local_region_stack[local_regions_start..] {
                            if region_env.analysis.escapes_scope(tail_rty, rid) == Ok(true) {
                                self.diag(
                                    DiagCode::RegionEscape,
                                    At::Expr(t),
                                    About::found(self.expr_ty[t.ix()]),
                                );
                                break;
                            }
                        }
                    }

                    // Pop local regions declared in this block in LIFO order.
                    while local_region_stack.len() > local_regions_start {
                        if let Some(rid) = local_region_stack.pop() {
                            let _ = region_env.pop_region(rid);
                        }
                    }
                    active_regions.truncate(reg_mark);
                    ctx_bindings.truncate(ctx_mark);
                    let _ = ctx_frames.pop();
                    if is_closure_like {
                        let _ = return_region_base.pop();
                        // A closure/async block's environment carries the region provenance of
                        // every outer binding (and outer local `region`) it captures, so returning
                        // or storing the closure past a captured region's scope is rejected as
                        // `RegionEscape`.
                        if let Some(caps) = closure_captures.pop()
                            && !caps.is_empty()
                        {
                            let mut kids: Vec<RegionTyId, Alloc<'a>> =
                                Vec::with_capacity_in(caps.len(), alloc);
                            let mut first_owner: Option<PatId> = None;
                            for &(crty, cown) in caps.iter() {
                                kids.push(crty);
                                if first_owner.is_none() {
                                    first_owner = cown;
                                }
                            }
                            expr_region_ty[expr.ix()] =
                                region_env.analysis.struct_ty(None, kids.as_slice());
                            expr_owner_region[expr.ix()] = first_owner;
                        } else {
                            expr_region_ty[expr.ix()] = scalar_rty;
                            expr_owner_region[expr.ix()] = None;
                        }
                    } else {
                        expr_region_ty[expr.ix()] = tail_rty;
                        expr_owner_region[expr.ix()] = tail_owner;
                    }
                }
                Action::ExitExpr(e) => {
                    let expr = self.body.expr(e)?;
                    let (mut rty, mut owner) = match expr {
                        Expr::Local(p) => {
                            let loc_rty = pat_region_ty[p.ix()];
                            let loc_owner = pat_owner_region[p.ix()];
                            // If `p` is itself an active local `region` binding, capturing `p`
                            // inside a closure ties the closure to `p`'s region lifetime.
                            let cap_rty_owner = if loc_rty != scalar_rty {
                                Some((loc_rty, loc_owner))
                            } else if let Some(ar) = active_regions
                                .iter()
                                .rev()
                                .find(|r| r.pat == p && !r.is_caller)
                                .copied()
                            {
                                Some((
                                    region_env.analysis.region_ref(ar.id, scalar_rty, None),
                                    Some(ar.pat),
                                ))
                            } else {
                                None
                            };
                            if !closure_captures.is_empty()
                                && let Some((crty, cown)) = cap_rty_owner
                            {
                                let p_depth = pat_closure_depth[p.ix()] as usize;
                                for (k, frame) in closure_captures.iter_mut().enumerate() {
                                    if k + 1 > p_depth {
                                        frame.push((crty, cown));
                                    }
                                }
                            }
                            (loc_rty, loc_owner)
                        }
                        Expr::Paren(inner) => {
                            (expr_region_ty[inner.ix()], expr_owner_region[inner.ix()])
                        }
                        Expr::Ref { operand: inner, .. } | Expr::RawRef { operand: inner, .. } => {
                            let irty = expr_region_ty[inner.ix()];
                            let iown = expr_owner_region[inner.ix()];
                            if irty == scalar_rty
                                && let Some(p) = self.peel_local_expr(inner)?
                                && let Some(ar) = active_regions
                                    .iter()
                                    .rev()
                                    .find(|r| r.pat == p && !r.is_caller)
                                    .copied()
                            {
                                (
                                    region_env.analysis.region_ref(ar.id, scalar_rty, None),
                                    Some(ar.pat),
                                )
                            } else {
                                (irty, iown)
                            }
                        }
                        Expr::Cast { operand: inner, .. }
                        | Expr::Unary { operand: inner, .. }
                        | Expr::Field { base: inner, .. }
                        | Expr::TupleField { base: inner, .. }
                        | Expr::Index { base: inner, .. } => {
                            // Reading a plain primitive scalar (`u32`, `bool`, `()`, ...) out of
                            // a region-owned aggregate copies an unowned value with no region
                            // attachment; non-primitive projections (references, ADTs, pointers,
                            // slices, etc.) preserve the base's region ownership.
                            if self.is_region_free_primitive(self.expr_ty[e.ix()]) {
                                (scalar_rty, None)
                            } else {
                                (expr_region_ty[inner.ix()], expr_owner_region[inner.ix()])
                            }
                        }
                        Expr::Tuple { elems } | Expr::Array { elems } => {
                            let list = self.body.expr_list(elems)?;
                            let mut kids: Vec<RegionTyId, Alloc<'a>> =
                                Vec::with_capacity_in(list.len(), alloc);
                            let mut first_owner = None;
                            for &k in list {
                                kids.push(expr_region_ty[k.ix()]);
                                if first_owner.is_none() {
                                    first_owner = expr_owner_region[k.ix()];
                                }
                            }
                            (region_env.analysis.tuple(kids.as_slice()), first_owner)
                        }
                        Expr::Repeat { elem, .. } => (
                            region_env.analysis.array(expr_region_ty[elem.ix()], 1),
                            expr_owner_region[elem.ix()],
                        ),
                        Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                            let finits = self.body.field_init_list(fields)?;
                            let mut kids: Vec<RegionTyId, Alloc<'a>> =
                                Vec::with_capacity_in(finits.len() + 1, alloc);
                            let mut first_owner = None;
                            for fi in finits {
                                kids.push(expr_region_ty[fi.expr.ix()]);
                                if first_owner.is_none() {
                                    first_owner = expr_owner_region[fi.expr.ix()];
                                }
                            }
                            if let StructBase::Expr(b) = base {
                                kids.push(expr_region_ty[b.ix()]);
                                if first_owner.is_none() {
                                    first_owner = expr_owner_region[b.ix()];
                                }
                            }
                            (region_env.analysis.struct_ty(None, kids.as_slice()), first_owner)
                        }
                        Expr::If { then, else_, .. } => {
                            let t_rty = expr_region_ty[then.ix()];
                            let t_own = expr_owner_region[then.ix()];
                            if let Some(el) = else_ {
                                let e_rty = expr_region_ty[el.ix()];
                                let combined = region_env.analysis.enum_ty(None, &[t_rty, e_rty]);
                                (combined, t_own.or(expr_owner_region[el.ix()]))
                            } else {
                                (t_rty, t_own)
                            }
                        }
                        Expr::Match { arms, .. } => {
                            let arm_list = self.body.arm_list(arms)?;
                            let mut kids: Vec<RegionTyId, Alloc<'a>> =
                                Vec::with_capacity_in(arm_list.len(), alloc);
                            let mut first_owner = None;
                            for arm in arm_list {
                                kids.push(expr_region_ty[arm.body.ix()]);
                                if first_owner.is_none() {
                                    first_owner = expr_owner_region[arm.body.ix()];
                                }
                            }
                            (region_env.analysis.enum_ty(None, kids.as_slice()), first_owner)
                        }
                        Expr::Call { callee, args } => {
                            let arg_list = self.body.expr_list(args)?;
                            let target = self.call_target_from_call(
                                arg_list,
                                &expr_owner_region,
                                &pat_decl_region,
                                &active_regions,
                                &local_region_stack,
                            )?;
                            self.resolve_call_capabilities(
                                e,
                                target,
                                &ctx_frames,
                                &ctx_bindings,
                                &active_regions,
                                &local_region_stack,
                                &pat_closure_depth,
                                &mut closure_captures,
                                &mut region_env,
                                scalar_rty,
                                alloc,
                            )?;
                            if target.recv_is_mut && arg_list.len() > 1 {
                                self.check_mut_call_arg_regions(
                                    &arg_list[1..],
                                    target,
                                    &expr_region_ty,
                                    &active_regions,
                                    &local_region_stack,
                                    &region_env,
                                )?;
                            }
                            let is_ctor = self
                                .defs
                                .iter()
                                .rev()
                                .find(|&&(at, _)| at == At::Expr(callee))
                                .is_some_and(|&(_, d)| matches!(d, Def::Ctor { .. }));
                            if is_ctor {
                                let mut kids: Vec<RegionTyId, Alloc<'a>> =
                                    Vec::with_capacity_in(arg_list.len(), alloc);
                                let mut first_owner = None;
                                for &a in arg_list {
                                    kids.push(expr_region_ty[a.ix()]);
                                    if first_owner.is_none() {
                                        first_owner = expr_owner_region[a.ix()];
                                    }
                                }
                                (region_env.analysis.struct_ty(None, kids.as_slice()), first_owner)
                            } else {
                                self.propagate_call_return_region(
                                    e,
                                    args,
                                    &active_regions,
                                    &mut region_env,
                                    scalar_rty,
                                )?
                            }
                        }
                        Expr::MethodCall { receiver, args, .. } => {
                            let target = self.call_target_from_receiver(
                                receiver,
                                &expr_owner_region,
                                &pat_decl_region,
                                &active_regions,
                                &local_region_stack,
                            )?;
                            self.resolve_call_capabilities(
                                e,
                                target,
                                &ctx_frames,
                                &ctx_bindings,
                                &active_regions,
                                &local_region_stack,
                                &pat_closure_depth,
                                &mut closure_captures,
                                &mut region_env,
                                scalar_rty,
                                alloc,
                            )?;
                            if target.recv_is_mut {
                                let arg_list = self.body.expr_list(args)?;
                                self.check_mut_call_arg_regions(
                                    arg_list,
                                    target,
                                    &expr_region_ty,
                                    &active_regions,
                                    &local_region_stack,
                                    &region_env,
                                )?;
                            }
                            self.propagate_call_return_region(
                                e,
                                args,
                                &active_regions,
                                &mut region_env,
                                scalar_rty,
                            )?
                        }
                        Expr::Return { value: Some(val) } | Expr::Break { value: Some(val), .. } => {
                            let val_rty = expr_region_ty[val.ix()];
                            let base = if matches!(expr, Expr::Return { .. }) {
                                return_region_base.last().copied().unwrap_or(0)
                            } else {
                                0
                            };
                            for &rid in &local_region_stack[base..] {
                                if region_env.analysis.escapes_scope(val_rty, rid) == Ok(true) {
                                    self.diag(
                                        DiagCode::RegionEscape,
                                        At::Expr(val),
                                        About::found(self.expr_ty[val.ix()]),
                                    );
                                    break;
                                }
                            }
                            (scalar_rty, None)
                        }
                        Expr::Assign { lhs, rhs } => {
                            let rhs_rty = expr_region_ty[rhs.ix()];
                            let target_scope =
                                self.assign_target_scope(lhs, &pat_decl_region)?;
                            for &rid in local_region_stack.iter() {
                                if region_env
                                    .analysis
                                    .escapes_to_target(rhs_rty, rid, target_scope)
                                    == Ok(true)
                                {
                                    self.diag(
                                        DiagCode::RegionEscape,
                                        At::Expr(e),
                                        About::found(self.expr_ty[rhs.ix()]),
                                    );
                                    break;
                                }
                            }
                            (scalar_rty, None)
                        }
                        _ => (scalar_rty, None),
                    };

                    // Apply any explicit `T in r` annotations on this expression (e.g. casts).
                    let expr_regs = self.body.expr_regions_of(e);
                    if !expr_regs.is_empty() {
                        for &(_, r_name) in expr_regs {
                            if let Some(r) =
                                active_regions.iter().rev().find(|r| r.name == r_name).copied()
                            {
                                rty = region_env.analysis.region_ref(r.id, rty, None);
                                if owner.is_none() {
                                    owner = Some(r.pat);
                                }
                            } else {
                                self.diag(DiagCode::UnknownRegion, At::Expr(e), About::name(r_name));
                            }
                        }
                    }

                    expr_region_ty[e.ix()] = rty;
                    expr_owner_region[e.ix()] = owner;
                }
            }
        }

        Ok(())
    }

    /// Whether `ty` (after resolving inference vars) is a plain scalar/unit primitive (`bool`,
    /// `char`, integer, float, `!`, `()`) that cannot hold a region-bound pointer or handle.
    fn is_region_free_primitive(&mut self, ty: Ty) -> bool {
        let Ok(resolved) = self.ty.resolve(ty) else {
            return false;
        };
        match self.ty.view(resolved) {
            TyView::Bool
            | TyView::Char
            | TyView::Int(_)
            | TyView::Uint(_)
            | TyView::Float(_)
            | TyView::Never => true,
            TyView::Tuple(l) => self.ty.list_len(l) == 0,
            _ => false,
        }
    }

    fn push_expr_children(
        &self,
        _e: ExprId,
        expr: Expr,
        work: &mut Vec<Action, Alloc<'a>>,
    ) -> Result<(), Stop> {
        match expr {
            Expr::Paren(x)
            | Expr::Loop { body: x }
            | Expr::Unary { operand: x, .. }
            | Expr::Ref { operand: x, .. }
            | Expr::RawRef { operand: x, .. }
            | Expr::Cast { operand: x, .. }
            | Expr::Field { base: x, .. }
            | Expr::TupleField { base: x, .. }
            | Expr::Await(x)
            | Expr::Do(x)
            | Expr::Defer(x)
            | Expr::Become { value: x } => {
                work.push(Action::EnterExpr(x));
            }
            Expr::Let { pat, init } => {
                work.push(Action::BindPat { pat, from_expr: init });
                work.push(Action::EnterExpr(init));
            }
            Expr::Return { value: Some(x) } | Expr::Break { value: Some(x), .. } => {
                work.push(Action::EnterExpr(x));
            }
            Expr::Binary { lhs, rhs, .. }
            | Expr::Assign { lhs, rhs }
            | Expr::AssignOp { lhs, rhs, .. } => {
                work.push(Action::EnterExpr(rhs));
                work.push(Action::EnterExpr(lhs));
            }
            Expr::Index { base, index } => {
                work.push(Action::EnterExpr(index));
                work.push(Action::EnterExpr(base));
            }
            Expr::If { cond, then, else_ } => {
                if let Some(el) = else_ {
                    work.push(Action::EnterExpr(el));
                }
                work.push(Action::EnterExpr(then));
                work.push(Action::EnterExpr(cond));
            }
            Expr::Match { scrutinee, arms } => {
                let arm_list = self.body.arm_list(arms)?;
                for arm in arm_list.iter().rev() {
                    work.push(Action::EnterExpr(arm.body));
                    if let Some(g) = arm.guard {
                        work.push(Action::EnterExpr(g));
                    }
                    work.push(Action::BindPat { pat: arm.pat, from_expr: scrutinee });
                }
                work.push(Action::EnterExpr(scrutinee));
            }
            Expr::Call { callee, args } => {
                let arg_list = self.body.expr_list(args)?;
                for &a in arg_list.iter().rev() {
                    work.push(Action::EnterExpr(a));
                }
                work.push(Action::EnterExpr(callee));
            }
            Expr::MethodCall { receiver, args, .. } => {
                let arg_list = self.body.expr_list(args)?;
                for &a in arg_list.iter().rev() {
                    work.push(Action::EnterExpr(a));
                }
                work.push(Action::EnterExpr(receiver));
            }
            Expr::Tuple { elems } | Expr::Array { elems } => {
                let list = self.body.expr_list(elems)?;
                for &el in list.iter().rev() {
                    work.push(Action::EnterExpr(el));
                }
            }
            Expr::Repeat { elem, count, .. } => {
                if let Some(c) = count {
                    work.push(Action::EnterExpr(c));
                }
                work.push(Action::EnterExpr(elem));
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                if let StructBase::Expr(b) = base {
                    work.push(Action::EnterExpr(b));
                }
                let finits = self.body.field_init_list(fields)?;
                for fi in finits.iter().rev() {
                    work.push(Action::EnterExpr(fi.expr));
                }
            }
            Expr::FormatArgs { args, .. } => {
                let list = self.body.expr_list(args)?;
                for &a in list.iter().rev() {
                    work.push(Action::EnterExpr(a));
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn receiver_is_mut(&mut self, receiver: ExprId) -> bool {
        let kinds = self.adjust.column::<1>();
        if self
            .adjust
            .rows_rev(receiver)
            .any(|i| matches!(kinds[i], AdjustKind::Borrow { mutbl: Mutbl::Mut, .. }))
        {
            return true;
        }
        let ty = self.ty.shallow_resolve(self.expr_ty[receiver.ix()]);
        matches!(self.ty.view(ty), TyView::Ref(Mutbl::Mut, _))
    }

    fn peel_place_base_pat(&self, mut e: ExprId) -> Result<Option<PatId>, Stop> {
        for _ in 0..32 {
            match self.body.expr(e)? {
                Expr::Local(p) => return Ok(Some(p)),
                Expr::Paren(inner)
                | Expr::Ref { operand: inner, .. }
                | Expr::RawRef { operand: inner, .. }
                | Expr::Field { base: inner, .. }
                | Expr::TupleField { base: inner, .. }
                | Expr::Index { base: inner, .. }
                | Expr::Unary { op: crate::body::UnOp::Deref, operand: inner } => e = inner,
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    fn build_call_target(
        &mut self,
        receiver_owner: Option<PatId>,
        recv_is_mut: bool,
        recv_base_pat: Option<PatId>,
        recv_inner_ty: Ty,
        pat_decl_region: &[Option<LexicalRegionId>],
        active_regions: &[ActiveRegion],
        local_region_stack: &[LexicalRegionId],
    ) -> CallTarget {
        let recv_is_primitive = self.is_region_free_primitive(recv_inner_ty);
        let (recv_scope_rid, recv_scope_depth) = if let Some(owner_pat) = receiver_owner {
            if let Some(ar) = active_regions.iter().rev().find(|r| r.pat == owner_pat).copied() {
                if ar.is_caller {
                    (None, Some(0))
                } else {
                    (Some(ar.id), Some(region_depth(Some(ar.id), local_region_stack)))
                }
            } else {
                (None, Some(0))
            }
        } else if let Some(base_pat) = recv_base_pat {
            let decl_rid = pat_decl_region.get(base_pat.ix()).copied().flatten();
            (decl_rid, Some(region_depth(decl_rid, local_region_stack)))
        } else {
            (None, None)
        };
        CallTarget {
            receiver_owner,
            recv_is_mut,
            recv_scope_rid,
            recv_scope_depth,
            recv_is_primitive,
        }
    }

    fn call_target_from_receiver(
        &mut self,
        receiver: ExprId,
        expr_owner_region: &[Option<PatId>],
        pat_decl_region: &[Option<LexicalRegionId>],
        active_regions: &[ActiveRegion],
        local_region_stack: &[LexicalRegionId],
    ) -> Result<CallTarget, Stop> {
        let receiver_owner = expr_owner_region[receiver.ix()];
        let recv_is_mut = self.receiver_is_mut(receiver);
        let recv_base_pat = self.peel_place_base_pat(receiver)?;
        let recv_inner_ty = peel_ref_ty(self.ty, self.expr_ty[receiver.ix()]);
        Ok(self.build_call_target(
            receiver_owner,
            recv_is_mut,
            recv_base_pat,
            recv_inner_ty,
            pat_decl_region,
            active_regions,
            local_region_stack,
        ))
    }

    fn call_target_from_call(
        &mut self,
        arg_list: &[ExprId],
        expr_owner_region: &[Option<PatId>],
        pat_decl_region: &[Option<LexicalRegionId>],
        active_regions: &[ActiveRegion],
        local_region_stack: &[LexicalRegionId],
    ) -> Result<CallTarget, Stop> {
        let Some(&first) = arg_list.first() else {
            return Ok(CallTarget::default());
        };
        let first_ty = self.ty.shallow_resolve(self.expr_ty[first.ix()]);
        let first_is_mut_ref = matches!(self.ty.view(first_ty), TyView::Ref(Mutbl::Mut, _));
        let receiver_owner = expr_owner_region[first.ix()];
        if !first_is_mut_ref && receiver_owner.is_none() {
            return Ok(CallTarget::default());
        }
        let recv_base_pat = self.peel_place_base_pat(first)?;
        let recv_inner_ty = peel_ref_ty(self.ty, first_ty);
        Ok(self.build_call_target(
            receiver_owner,
            first_is_mut_ref,
            recv_base_pat,
            recv_inner_ty,
            pat_decl_region,
            active_regions,
            local_region_stack,
        ))
    }

    /// Checks whether active capability binding `cap` can satisfy `req_ty` either directly
    /// (exact match, borrow, reborrow) or via `#[blaze::provide]` (`Provide<C>::provide(&self)`).
    fn match_capability_for_call(
        &mut self,
        cap: ActiveCap,
        req_ty: Ty,
    ) -> Result<Option<(UsingPassMode, Option<(ItemKey, TyList)>)>, Stop> {
        if let Some(pass) = match_capability(self.ty, cap, req_ty) {
            return Ok(Some((pass, None)));
        }
        let Some(provide_trait) = self.lang(LangItem::Provide)? else {
            return Ok(None);
        };
        let Some(provide_assoc) = self.reads.assoc_item(provide_trait, Name::of("provide"))? else {
            return Ok(None);
        };
        let fn_key = provide_assoc.item;
        let req_ty = self.ty.shallow_resolve(req_ty);
        let cap_ty = self.ty.shallow_resolve(cap.ty);

        // 1. If `cap` is `&T` or `&mut T` (e.g. `using a: &Arena` or `with a = &arena`),
        //    check `T: Provide<req_ty>` and pass `&*cap` as `&self`.
        if let TyView::Ref(_, inner_cap) = self.ty.view(cap_ty) {
            let inner_cap = self.ty.shallow_resolve(inner_cap);
            let args = self.mk_list(&[inner_cap, req_ty])?;
            if self.goal_holds_certain(Goal::Trait { trait_: provide_trait, args })? {
                return Ok(Some((
                    UsingPassMode::Convert { fn_key, reborrow: true },
                    Some((provide_trait, args)),
                )));
            }
        }

        // 2. Owned `T` (e.g. `region tmp = Arena::new();` or `region h = Heap::new();`), or a
        //    direct `impl Provide<C> for &T`: check `cap_ty: Provide<req_ty>` and pass `&cap`.
        let args = self.mk_list(&[cap_ty, req_ty])?;
        if self.goal_holds_certain(Goal::Trait { trait_: provide_trait, args })? {
            return Ok(Some((
                UsingPassMode::Convert { fn_key, reborrow: false },
                Some((provide_trait, args)),
            )));
        }

        Ok(None)
    }

    /// Rejects passing an explicit shorter-lived local region (e.g. `a.grow_in(&tmp)`) or a
    /// value owned by a shorter-lived local region (e.g. `a.push(node_in_tmp)`) to a mutating
    /// call on a longer-lived non-primitive receiver.
    fn check_mut_call_arg_regions(
        &mut self,
        args: &[ExprId],
        target: CallTarget,
        expr_region_ty: &[RegionTyId],
        active_regions: &[ActiveRegion],
        local_region_stack: &[LexicalRegionId],
        region_env: &RegionEnv<'a>,
    ) -> Result<(), Stop> {
        let Some(recv_depth) = target.recv_scope_depth else {
            return Ok(());
        };
        if target.recv_is_primitive {
            return Ok(());
        }
        for &arg_e in args {
            // 1. Explicit local region binding passed directly (`&tmp`, `&mut tmp`, `tmp`).
            if let Some(arg_pat) = self.peel_local_expr(arg_e)?
                && let Some(ar) = active_regions
                    .iter()
                    .rev()
                    .find(|r| r.pat == arg_pat && !r.is_caller)
                    .copied()
                && region_depth(Some(ar.id), local_region_stack) > recv_depth
            {
                self.diag(
                    DiagCode::RegionEscape,
                    At::Expr(arg_e),
                    About::found(self.expr_ty[arg_e.ix()]),
                );
                continue;
            }
            // 2. Non-primitive value carrying a region strictly shorter-lived than the receiver.
            if self.is_region_free_primitive(self.expr_ty[arg_e.ix()]) {
                continue;
            }
            let arg_rty = expr_region_ty[arg_e.ix()];
            for &rid in local_region_stack {
                if region_depth(Some(rid), local_region_stack) > recv_depth
                    && region_env.analysis.escapes_to_target(arg_rty, rid, target.recv_scope_rid)
                        == Ok(true)
                {
                    self.diag(
                        DiagCode::RegionEscape,
                        At::Expr(arg_e),
                        About::found(self.expr_ty[arg_e.ix()]),
                    );
                    break;
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_call_capabilities(
        &mut self,
        call: ExprId,
        target: CallTarget,
        ctx_frames: &[usize],
        ctx_bindings: &[ActiveCap],
        active_regions: &[ActiveRegion],
        local_region_stack: &[LexicalRegionId],
        pat_closure_depth: &[u16],
        closure_captures: &mut [Vec<(RegionTyId, Option<PatId>), Alloc<'a>>],
        region_env: &mut RegionEnv<'a>,
        scalar_rty: RegionTyId,
        alloc: Alloc<'a>,
    ) -> Result<(), Stop> {
        let Some(&(_, callee, using_tys)) =
            self.pending_using_calls.iter().find(|&&(c, _, _)| c == call)
        else {
            return Ok(());
        };
        let Some(sig) = self.reads.fn_sig(callee)? else {
            return Ok(());
        };
        if sig.using_params.is_empty() {
            return Ok(());
        }

        let mut resolved_here: Vec<(PatId, bool), Alloc<'a>> =
            Vec::with_capacity_in(sig.using_params.len(), alloc);

        for (ordinal, u) in sig.using_params.iter().enumerate() {
            let ord_u32 = u32::try_from(ordinal).unwrap_or(u32::MAX);
            if ord_u32 >= self.ty.list_len(using_tys) {
                break;
            }
            let req_ty = self.ty.shallow_resolve(self.ty.list_get(using_tys, ord_u32));
            let req_is_mut = matches!(self.ty.view(req_ty), TyView::Ref(Mutbl::Mut, _));

            let mut chosen: Option<(ActiveCap, UsingPassMode, Option<(ItemKey, TyList)>)> = None;
            let mut ambiguous = false;

            // G1: When the call's receiver is region-tagged (`a: T in r_owner`), bind any
            // compatible `using` capability directly from `r_owner`. This both disambiguates
            // coexisting regions (`r1`, `r2`) and prevents an inner shorter-lived `region tmp`
            // from hijacking mutations on an outer receiver (`a.push(...)` UAF).
            if let Some(owner_pat) = target.receiver_owner {
                let owner_cap = ctx_bindings
                    .iter()
                    .rev()
                    .find(|c| c.pat == owner_pat)
                    .copied()
                    .or_else(|| {
                        active_regions
                            .iter()
                            .rev()
                            .find(|r| r.pat == owner_pat)
                            .map(|r| ActiveCap {
                                pat: owner_pat,
                                name: r.name,
                                ty: self.ty.shallow_resolve(self.local_ty[owner_pat.ix()]),
                                is_mut: bind_info(&self.body, owner_pat).is_some_and(|(_, m)| m),
                                is_with: false,
                            })
                    });
                if let Some(cap) = owner_cap
                    && let Some((pass, provide_sel)) = self.match_capability_for_call(cap, req_ty)?
                {
                    chosen = Some((cap, pass, provide_sel));
                }
            }

            // Otherwise search lexical frames from innermost outward.
            if chosen.is_none() {
                let mut fi = ctx_frames.len();
                while fi > 0 {
                    fi -= 1;
                    let start = ctx_frames[fi];
                    let end = ctx_frames.get(fi + 1).copied().unwrap_or(ctx_bindings.len());
                    let frame = &ctx_bindings[start..end];

                    let mut matched: Option<(ActiveCap, UsingPassMode, Option<(ItemKey, TyList)>)> =
                        None;
                    let mut match_count = 0usize;
                    let mut direct_matched: Option<(ActiveCap, UsingPassMode)> = None;
                    let mut direct_count = 0usize;
                    let mut name_matched: Option<(
                        ActiveCap,
                        UsingPassMode,
                        Option<(ItemKey, TyList)>,
                    )> = None;
                    let mut name_match_count = 0usize;

                    for &cap in frame {
                        if let Some((pass, provide_sel)) =
                            self.match_capability_for_call(cap, req_ty)?
                        {
                            matched = Some((cap, pass, provide_sel));
                            match_count += 1;
                            if provide_sel.is_none() {
                                direct_matched = Some((cap, pass));
                                direct_count += 1;
                            }
                            if cap.name == u.name {
                                name_matched = Some((cap, pass, provide_sel));
                                name_match_count += 1;
                            }
                        }
                    }

                    if match_count == 0 {
                        continue;
                    }
                    if match_count == 1 {
                        chosen = matched;
                    } else if direct_count == 1 {
                        chosen = direct_matched.map(|(c, p)| (c, p, None));
                    } else if name_match_count == 1 {
                        chosen = name_matched;
                    } else {
                        ambiguous = true;
                    }
                    break;
                }
            }

            if ambiguous {
                self.diag(
                    DiagCode::AmbiguousCapability,
                    At::Expr(call),
                    About::expected_named(req_ty, u.name),
                );
                continue;
            }

            let Some((cap, pass, provide_sel)) = chosen else {
                self.diag(
                    DiagCode::MissingCapability,
                    At::Expr(call),
                    About::expected_named(req_ty, u.name),
                );
                continue;
            };

            // G1 outlives check: on a mutating call to a longer-lived non-primitive receiver,
            // reject implicitly binding a local region that dies before the receiver.
            if target.recv_is_mut
                && !target.recv_is_primitive
                && let Some(recv_depth) = target.recv_scope_depth
                && let Some(ar) = active_regions
                    .iter()
                    .rev()
                    .find(|r| r.pat == cap.pat && !r.is_caller)
                    .copied()
                && region_depth(Some(ar.id), local_region_stack) > recv_depth
            {
                self.diag(
                    DiagCode::RegionEscape,
                    At::Expr(call),
                    About::found(cap.ty),
                );
                continue;
            }

            // Reject simultaneous overlapping `&mut` borrows of the same lexical binding.
            if resolved_here
                .iter()
                .any(|&(prev_pat, prev_mut)| prev_pat == cap.pat && (prev_mut || req_is_mut))
            {
                self.diag(
                    DiagCode::AmbiguousCapability,
                    At::Expr(call),
                    About::expected_named(req_ty, u.name),
                );
                continue;
            }
            resolved_here.push((cap.pat, req_is_mut));
            if !closure_captures.is_empty()
                && let Some(ar) = active_regions
                    .iter()
                    .rev()
                    .find(|r| r.pat == cap.pat && !r.is_caller)
                    .copied()
            {
                let p_depth = pat_closure_depth.get(cap.pat.ix()).copied().unwrap_or(0) as usize;
                let cap_rty = region_env.analysis.region_ref(ar.id, scalar_rty, None);
                for (k, frame) in closure_captures.iter_mut().enumerate() {
                    if k + 1 > p_depth {
                        frame.push((cap_rty, Some(ar.pat)));
                    }
                }
            }
            if let Some((provide_trait, provide_args)) = provide_sel {
                self.projected.push((call, provide_trait, None, provide_args));
            }
            self.call_using_args.push((call, ord_u32, cap.pat, pass, req_ty));
        }
        Ok(())
    }

    fn propagate_call_return_region(
        &mut self,
        call: ExprId,
        args: crate::ids::List,
        active_regions: &[ActiveRegion],
        region_env: &mut RegionEnv<'a>,
        scalar_rty: RegionTyId,
    ) -> Result<(RegionTyId, Option<PatId>), Stop> {
        let Some(&(_, callee, _)) = self.callees.iter().rev().find(|&&(e, _, _)| e == call) else {
            return Ok((scalar_rty, None));
        };
        let Some(sig) = self.reads.fn_sig(callee)? else {
            return Ok((scalar_rty, None));
        };
        let Some(ret_r) = sig.return_region else {
            return Ok((scalar_rty, None));
        };

        // Case 1: `ret_r` matches one of the callee's `using` params -> look up the caller
        // binding we just resolved for that `using` param!
        for (ord, u) in sig.using_params.iter().enumerate() {
            if u.name == ret_r {
                let ord_u32 = u32::try_from(ord).unwrap_or(u32::MAX);
                if let Some(&(_, _, binding_pat, _, _)) = self
                    .call_using_args
                    .iter()
                    .rev()
                    .find(|&&(c, o, _, _, _)| c == call && o == ord_u32)
                {
                    if let Some(ar) =
                        active_regions.iter().rev().find(|r| r.pat == binding_pat).copied()
                    {
                        let rty = region_env.analysis.region_ref(ar.id, scalar_rty, None);
                        return Ok((rty, Some(ar.pat)));
                    }
                }
            }
        }

        // Case 2: `ret_r` matches an explicit argument passed as a local or `&local` naming an
        // active region in the caller.
        let arg_list = self.body.expr_list(args)?;
        for &arg_e in arg_list {
            if let Some(p) = self.peel_local_expr(arg_e)?
                && let Some(ar) = active_regions.iter().rev().find(|r| r.pat == p).copied()
            {
                let rty = region_env.analysis.region_ref(ar.id, scalar_rty, None);
                return Ok((rty, Some(ar.pat)));
            }
        }

        // Case 3: direct match by region name in active regions (e.g. caller region with same name).
        if let Some(ar) = active_regions.iter().rev().find(|r| r.name == ret_r).copied() {
            let rty = region_env.analysis.region_ref(ar.id, scalar_rty, None);
            return Ok((rty, Some(ar.pat)));
        }

        Ok((scalar_rty, None))
    }

    fn peel_local_expr(&self, mut e: ExprId) -> Result<Option<PatId>, Stop> {
        for _ in 0..16 {
            match self.body.expr(e)? {
                Expr::Local(p) => return Ok(Some(p)),
                Expr::Paren(inner) | Expr::Ref { operand: inner, .. } => e = inner,
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    fn assign_target_scope(
        &self,
        mut lhs: ExprId,
        pat_decl_region: &[Option<LexicalRegionId>],
    ) -> Result<Option<LexicalRegionId>, Stop> {
        let mut saw_deref = false;
        for _ in 0..32 {
            match self.body.expr(lhs)? {
                Expr::Local(p) => {
                    if saw_deref {
                        // Writing through `*r = val`: conservatively treat `*r` as living in `r`'s
                        // declaration scope (or outer `None` for a `&mut` parameter).
                        return Ok(pat_decl_region.get(p.ix()).copied().flatten());
                    }
                    return Ok(pat_decl_region.get(p.ix()).copied().flatten());
                }
                Expr::Unary { op: crate::body::UnOp::Deref, operand } => {
                    saw_deref = true;
                    lhs = operand;
                }
                Expr::Field { base, .. }
                | Expr::TupleField { base, .. }
                | Expr::Index { base, .. }
                | Expr::Paren(base) => {
                    lhs = base;
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }
    /// Propagates `(rty, owner)` into every non-primitive `Pat::Bind` reachable inside `root`
    /// (covering destructuring `let (a, b) = ...`, `match ... { Some(x) => ... }`, `if let`).
    fn propagate_pat_region(
        &mut self,
        root: PatId,
        rty: RegionTyId,
        owner: Option<PatId>,
        scalar_rty: RegionTyId,
        pat_region_ty: &mut [RegionTyId],
        pat_owner_region: &mut [Option<PatId>],
    ) {
        let mut stack = [PatId(0); 32];
        let mut sp = 1usize;
        stack[0] = root;
        let mut steps = 0usize;
        while sp > 0 && steps < 128 {
            sp -= 1;
            steps += 1;
            let p = stack[sp];
            let Ok(pat) = self.body.pat(p) else { continue };
            match pat {
                Pat::Bind { sub, .. } => {
                    let is_prim = p != root
                        && self
                            .local_ty
                            .get(p.ix())
                            .copied()
                            .is_some_and(|t| self.is_region_free_primitive(t));
                    if !is_prim {
                        if let Some(slot) = pat_region_ty.get_mut(p.ix()) {
                            *slot = rty;
                        }
                        if let Some(slot) = pat_owner_region.get_mut(p.ix()) {
                            *slot = owner;
                        }
                        if let Some(owner_pat) = owner {
                            self.local_region_owners.push((p, owner_pat));
                        }
                    } else if let Some(slot) = pat_region_ty.get_mut(p.ix()) {
                        *slot = scalar_rty;
                    }
                    if let Some(s) = sub
                        && sp < stack.len()
                    {
                        stack[sp] = s;
                        sp += 1;
                    }
                }
                Pat::Ref { inner: s, .. } => {
                    if sp < stack.len() {
                        stack[sp] = s;
                        sp += 1;
                    }
                }
                Pat::Tuple { elems, .. }
                | Pat::TupleStruct { elems, .. }
                | Pat::Slice { elems, .. }
                | Pat::Or { alts: elems } => {
                    if let Ok(list) = self.body.pat_list(elems) {
                        for &sub in list {
                            if sp < stack.len() {
                                stack[sp] = sub;
                                sp += 1;
                            }
                        }
                    }
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    if let Ok(list) = self.body.field_pat_list(fields) {
                        for fp in list {
                            if sp < stack.len() {
                                stack[sp] = fp.pat;
                                sp += 1;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

fn record_pat_decl_info(
    body: &crate::body::BodyView<'_>,
    root: PatId,
    reg: Option<LexicalRegionId>,
    closure_depth: u16,
    out_reg: &mut [Option<LexicalRegionId>],
    out_depth: &mut [u16],
) {
    let mut stack = [PatId(0); 32];
    let mut sp = 1usize;
    stack[0] = root;
    let mut steps = 0usize;
    while sp > 0 && steps < 128 {
        sp -= 1;
        steps += 1;
        let p = stack[sp];
        if let Some(slot) = out_reg.get_mut(p.ix()) {
            *slot = reg;
        }
        if let Some(slot) = out_depth.get_mut(p.ix()) {
            *slot = closure_depth;
        }
        let Ok(pat) = body.pat(p) else { continue };
        match pat {
            Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => {
                if sp < stack.len() {
                    stack[sp] = s;
                    sp += 1;
                }
            }
            Pat::Tuple { elems, .. }
            | Pat::TupleStruct { elems, .. }
            | Pat::Slice { elems, .. }
            | Pat::Or { alts: elems } => {
                if let Ok(list) = body.pat_list(elems) {
                    for &sub in list {
                        if sp < stack.len() {
                            stack[sp] = sub;
                            sp += 1;
                        }
                    }
                }
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                if let Ok(list) = body.field_pat_list(fields) {
                    for fp in list {
                        if sp < stack.len() {
                            stack[sp] = fp.pat;
                            sp += 1;
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
