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
use crate::columns::UsingPassMode;
use crate::diag::{About, At, DiagCode};
use crate::error::Stop;
use crate::ids::{ExprId, ItemKey, Mutbl, Name, PatId, StmtId};
use crate::machine::Machine;
use crate::rules::region_escape::RegionEnv;
use crate::ty::{Ty, TyList, TyView, TypeCtx};
use crate::world::World;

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
    ExitBlock {
        expr: ExprId,
        ctx_mark: usize,
        reg_mark: usize,
        local_regions_start: usize,
    },
}

/// Structural type equality over `TypeCtx` ignoring erased lifetimes (bounded by `MAX_TY_DEPTH`).
fn ty_eq<C: TypeCtx>(cx: &mut C, a: Ty, b: Ty, depth: usize) -> bool {
    if depth > MAX_TY_DEPTH {
        return false;
    }
    let a = cx.shallow_resolve(a);
    let b = cx.shallow_resolve(b);
    if a == b {
        return true;
    }
    match (cx.view(a), cx.view(b)) {
        (TyView::Bool, TyView::Bool)
        | (TyView::Char, TyView::Char)
        | (TyView::Str, TyView::Str)
        | (TyView::Never, TyView::Never) => true,
        (TyView::Int(x), TyView::Int(y)) => x == y,
        (TyView::Uint(x), TyView::Uint(y)) => x == y,
        (TyView::Float(x), TyView::Float(y)) => x == y,
        (TyView::Param(x), TyView::Param(y)) => x == y,
        (TyView::Ref(m1, t1), TyView::Ref(m2, t2))
        | (TyView::Ptr(m1, t1), TyView::Ptr(m2, t2)) => {
            m1 == m2 && ty_eq(cx, t1, t2, depth + 1)
        }
        (TyView::Slice(t1), TyView::Slice(t2)) => ty_eq(cx, t1, t2, depth + 1),
        (TyView::Array(t1, c1), TyView::Array(t2, c2)) => {
            ty_eq(cx, t1, t2, depth + 1) && ty_eq(cx, c1, c2, depth + 1)
        }
        (TyView::Adt(k1, l1), TyView::Adt(k2, l2))
        | (TyView::Opaque(k1, l1), TyView::Opaque(k2, l2))
        | (TyView::FnDef(k1, l1), TyView::FnDef(k2, l2)) => {
            k1 == k2 && list_eq(cx, l1, l2, depth + 1)
        }
        (TyView::Tuple(l1), TyView::Tuple(l2)) | (TyView::Union(l1), TyView::Union(l2)) => {
            list_eq(cx, l1, l2, depth + 1)
        }
        (TyView::Record(s1, l1), TyView::Record(s2, l2)) => {
            s1 == s2 && list_eq(cx, l1, l2, depth + 1)
        }
        (TyView::FnPtr(l1, h1), TyView::FnPtr(l2, h2)) => {
            h1 == h2 && list_eq(cx, l1, l2, depth + 1)
        }
        (TyView::Foreign(k1), TyView::Foreign(k2)) => k1 == k2,
        (TyView::ConstValue { ty: t1, bits: b1 }, TyView::ConstValue { ty: t2, bits: b2 }) => {
            b1 == b2 && ty_eq(cx, t1, t2, depth + 1)
        }
        (TyView::ConstParam(p1), TyView::ConstParam(p2)) => p1 == p2,
        _ => false,
    }
}

fn list_eq<C: TypeCtx>(cx: &mut C, l1: TyList, l2: TyList, depth: usize) -> bool {
    let n = cx.list_len(l1);
    if n != cx.list_len(l2) {
        return false;
    }
    for i in 0..n {
        if !ty_eq(cx, cx.list_get(l1, i), cx.list_get(l2, i), depth) {
            return false;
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

        let n_pats = self.body.pats.len();
        let n_exprs = self.body.exprs.len();
        let mut pat_region_ty: Vec<RegionTyId, Alloc<'a>> = Vec::with_capacity_in(n_pats, alloc);
        pat_region_ty.resize(n_pats, scalar_rty);
        let mut pat_owner_region: Vec<Option<PatId>, Alloc<'a>> = Vec::with_capacity_in(n_pats, alloc);
        pat_owner_region.resize(n_pats, None);
        let mut pat_decl_region: Vec<Option<LexicalRegionId>, Alloc<'a>> =
            Vec::with_capacity_in(n_pats, alloc);
        pat_decl_region.resize(n_pats, None);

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
                    record_pat_decl_region(&self.body, pat, cur_local_reg, &mut pat_decl_region);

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
                            // Allow `T in name` to refer to a `with name = expr` capability too!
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
                        pat_region_ty[pat.ix()] = combined_rty;
                        pat_owner_region[pat.ix()] = first_owner;
                        if let Some(owner_pat) = first_owner {
                            self.local_region_owners.push((pat, owner_pat));
                        }
                    } else {
                        pat_region_ty[pat.ix()] = init_rty;
                        pat_owner_region[pat.ix()] = init_owner;
                        if let Some(owner_pat) = init_owner {
                            self.local_region_owners.push((pat, owner_pat));
                        }
                    }
                }
                Action::ExitBlock { expr, ctx_mark, reg_mark, local_regions_start } => {
                    let (tail_rty, tail_owner, tail_expr) = match self.body.expr(expr)? {
                        Expr::Block { tail: Some(t), .. }
                        | Expr::ConstBlock { tail: Some(t), .. } => {
                            (expr_region_ty[t.ix()], expr_owner_region[t.ix()], Some(t))
                        }
                        _ => (scalar_rty, None, None),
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

                    expr_region_ty[expr.ix()] = tail_rty;
                    expr_owner_region[expr.ix()] = tail_owner;
                }
                Action::ExitExpr(e) => {
                    let expr = self.body.expr(e)?;
                    let (mut rty, mut owner) = match expr {
                        Expr::Local(p) => (pat_region_ty[p.ix()], pat_owner_region[p.ix()]),
                        Expr::Paren(inner)
                        | Expr::Ref { operand: inner, .. }
                        | Expr::RawRef { operand: inner, .. } => {
                            (expr_region_ty[inner.ix()], expr_owner_region[inner.ix()])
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
                        Expr::Call { args, .. } => {
                            self.resolve_call_capabilities(
                                e,
                                &ctx_frames,
                                &ctx_bindings,
                                alloc,
                            )?;
                            self.propagate_call_return_region(
                                e,
                                args,
                                &active_regions,
                                &mut region_env,
                                scalar_rty,
                            )?
                        }
                        Expr::MethodCall { args, .. } => {
                            self.resolve_call_capabilities(
                                e,
                                &ctx_frames,
                                &ctx_bindings,
                                alloc,
                            )?;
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
                            for &rid in local_region_stack.iter() {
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
            | Expr::Become { value: x }
            | Expr::Let { init: x, .. } => {
                work.push(Action::EnterExpr(x));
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

    fn resolve_call_capabilities(
        &mut self,
        call: ExprId,
        ctx_frames: &[usize],
        ctx_bindings: &[ActiveCap],
        alloc: Alloc<'a>,
    ) -> Result<(), Stop> {
        let Some(&( _, callee, using_tys )) =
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

            // Search lexical frames from innermost outward.
            let mut chosen: Option<(ActiveCap, UsingPassMode)> = None;
            let mut ambiguous = false;

            let mut fi = ctx_frames.len();
            while fi > 0 {
                fi -= 1;
                let start = ctx_frames[fi];
                let end = ctx_frames.get(fi + 1).copied().unwrap_or(ctx_bindings.len());
                let frame = &ctx_bindings[start..end];

                let mut matched: Option<(ActiveCap, UsingPassMode)> = None;
                let mut match_count = 0usize;
                let mut name_matched: Option<(ActiveCap, UsingPassMode)> = None;
                let mut name_match_count = 0usize;

                for &cap in frame {
                    if let Some(pass) = match_capability(self.ty, cap, req_ty) {
                        matched = Some((cap, pass));
                        match_count += 1;
                        if cap.name == u.name {
                            name_matched = Some((cap, pass));
                            name_match_count += 1;
                        }
                    }
                }

                if match_count == 0 {
                    continue;
                }
                if match_count == 1 {
                    chosen = matched;
                } else if name_match_count == 1 {
                    chosen = name_matched;
                } else {
                    ambiguous = true;
                }
                break;
            }

            if ambiguous {
                self.diag(
                    DiagCode::AmbiguousCapability,
                    At::Expr(call),
                    About::expected_named(req_ty, u.name),
                );
                continue;
            }

            let Some((cap, pass)) = chosen else {
                self.diag(
                    DiagCode::MissingCapability,
                    At::Expr(call),
                    About::expected_named(req_ty, u.name),
                );
                continue;
            };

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
}

fn record_pat_decl_region(
    body: &crate::body::BodyView<'_>,
    root: PatId,
    reg: Option<LexicalRegionId>,
    out: &mut [Option<LexicalRegionId>],
) {
    let mut stack = [PatId(0); 32];
    let mut sp = 1usize;
    stack[0] = root;
    let mut steps = 0usize;
    while sp > 0 && steps < 128 {
        sp -= 1;
        steps += 1;
        let p = stack[sp];
        if let Some(slot) = out.get_mut(p.ix()) {
            *slot = reg;
        }
        let Ok(pat) = body.pat(p) else { continue };
        match pat {
            Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => {
                if sp < stack.len() {
                    stack[sp] = s;
                    sp += 1;
                }
            }
            Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } => {
                if let Ok(list) = body.pat_list(elems) {
                    for &sub in list {
                        if sp < stack.len() {
                            stack[sp] = sub;
                            sp += 1;
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
