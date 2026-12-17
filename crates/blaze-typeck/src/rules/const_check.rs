//! Constant-context call checking (`E0015` and `#[rustc_const_unstable]` stability gating):
//! one iterative, bounded pass over the body after the end sequence, when every type, callee,
//! and path is settled, recording every dependency in the body's read list (rules 18, 21, 74).
//!
//! Follows `rustc_const_eval/src/check_consts/check.rs` (`check_callee_stability` and `E0015`):
//! - Inside a constant context (`const` item, `static` item, `const fn`, `const { ... }` block,
//!   or array repeat count `[elem; count]`), direct calls require a const declaration in Rust
//!   or a pure effect row and const-compatible capabilities in explicit-effect editions.
//! - Each inline constant can reference only locals bound within that same constant.
//! - Tuple struct and tuple variant constructors (`Def::Ctor`) ARE const and always allowed.
//! - Defining a closure (`|..| ...`) or `async { ... }` block inside a constant context is
//!   allowed and its body is NOT evaluated in a constant context (nested `const { ... }` inside
//!   a closure re-enters a constant context).
//! - Calling a `#[rustc_const_unstable(feature = F)]` function/method/intrinsic from a constant
//!   context is refused with [`DiagCode::UnstableConstFn`] unless enabled via `#![feature(F)]`,
//!   `#[rustc_allow_const_fn_unstable(F)]`, or `staged_api` internal stdlib rules.
//! - Bodies marked `#[rustc_do_not_const_check]` (`core::panicking::panic_fmt`, intrinsic
//!   fallbacks) skip const-checking, matching rustc.

use blaze_air::const_eval_seam::{ConstUsingCaps, evaluate_const_call_purity};
use blaze_ty::effect_ty::EffectRow;

use crate::body::Expr;
use crate::diag::{About, At, ConstCallOp, DiagCode};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, PatId};
use crate::machine::Machine;
use crate::ty::{Ty, TyView, TypeCtx};
use crate::world::{ConstCallStatus, Def, World};

/// Maximum reference-peeling steps when checking indirect callees (rule 18).
const MOST_PEELS: u32 = 256;

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Iterative, bounded const-check pass over the settled body (module doc).
    pub(crate) fn const_check(&mut self) -> Result<(), Stop> {
        let body = self.body;
        // Earlier effect or inference errors do not make an inline capture legal.
        let check_calls = self.errors == 0
            || body.blaze_edition.is_some_and(edition::BlazeEdition::forces_explicit_effects);
        let verify_try = !self.const_try_discharges().is_empty();
        if !verify_try && !check_calls && !body.exprs.iter().any(|x| matches!(x, Expr::ConstBlock { .. })) {
            return Ok(());
        }
        let owner_attrs = self.reads.attrs(body.owner)?;
        if !verify_try && owner_attrs.do_not_const_check() {
            return Ok(());
        }
        let check_calls = check_calls && !owner_attrs.do_not_const_check();
        let initializer = verify_try && self.owner_discharges_const_try()?;
        let owner_is_const = owner_attrs.is_const_body() || owner_attrs.is_const_initializer();
        if !verify_try && !owner_is_const
            && !body
                .exprs
                .iter()
                .any(|x| matches!(x, Expr::ConstBlock { .. } | Expr::Repeat { count: Some(_), .. }))
        {
            return Ok(());
        }

        let alloc = self.alloc;
        // A discharge must be visited in an initializer or inline const even
        // when ordinary call diagnostics are suppressed.
        let mut pending = crate::scratch_vec::<bool>(alloc);
        if verify_try {
            with alloc = alloc { pending.try_resize(body.exprs.len(), false) }.map_err(table_alloc)?;
            for record in self.const_try_discharges() {
                let e = ExprId(record.expr_index);
                let malformed = CheckError::Malformed(Malformed::Expr(e));
                let mark = pending.get_mut(e.ix()).ok_or(malformed)?;
                let site = super::const_try::detect_desugared_try_match(&body, e).ok_or(malformed)?;
                let residual = site.residual_operand(&body).ok_or(malformed)?;
                if *mark || self.has_callee(site.residual_call)
                    || [residual, site.break_body, site.residual_call].into_iter()
                        .any(|id| self.reached.get(id.ix()) != Some(&true))
                    || self.checked_expr_ty(site.break_body)? != self.common.never
                    || self.checked_expr_ty(site.residual_call)? != self.common.never
                {
                    return Err(malformed.into());
                }
                *mark = true;
            }
        }
        let mut ctor_exprs = crate::scratch_vec::<ExprId>(alloc);
        for &(at, def) in self.defs.iter() {
            if let (At::Expr(e), Def::Ctor { .. }) = (at, def) {
                with alloc = alloc { ctor_exprs.try_push(e) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        ctor_exprs.sort_unstable();
        ctor_exprs.dedup();

        // Call checking pauses in closures, but a capture must still be local to the
        // surrounding inline constant. Keep those two contexts independent.
        let mut stack = crate::scratch_vec::<(ExprId, bool, Option<ExprId>, bool)>(alloc);
        with alloc = alloc { stack.try_reserve(64) }.map_err(table_alloc)?;
        let mut kids = crate::scratch_vec::<ExprId>(alloc);
        let mut pats = crate::scratch_vec::<PatId>(alloc);
        let mut bound_in = crate::scratch_vec::<Option<ExprId>>(alloc);
        with alloc = alloc { stack.try_push((body.root, owner_is_const, None, initializer)) }.map_err(|r| table_alloc(r.why))?;

        let mut remaining = body.nodes().saturating_mul(4).saturating_add(64);
        while let Some((e, in_const, mut boundary, can_discharge)) = stack.pop() {
            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            let x = body.expr(e)?;
            let logical = self.expr_mode(e) != blaze_zir::FnMode::Exec;
            if logical && !verify_try {
                // Logical calls are erased even inside a runtime const context.
                continue;
            }
            let inline = matches!(x, Expr::ConstBlock { .. });
            if let Some(mark) = pending.get_mut(e.ix()) && *mark {
                if !can_discharge {
                    return Err(CheckError::Malformed(Malformed::Expr(e)).into());
                }
                *mark = false;
            }
            if inline {
                boundary = Some(e);
                if bound_in.is_empty() {
                    with alloc = alloc { bound_in.try_resize(body.pats.len(), None) }.map_err(table_alloc)?;
                }
            }
            if !logical && !owner_attrs.do_not_const_check()
                && let (Some(block), Expr::Local(p)) = (boundary, x)
                && *bound_in.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? != Some(block)
            {
                let ty = self.checked_expr_ty(e)?;
                self.diag(DiagCode::ConstBlockRuntimeLocal, At::Expr(e), About::found(ty));
            }
            let ctx = in_const || inline;
            if !logical && check_calls && ctx {
                if let Expr::Call { callee, .. } = x {
                    if ctor_exprs.binary_search(&callee).is_ok() {
                        // Tuple struct and tuple variant constructors are always const.
                    } else if let Some((item, _)) = self.last_callee(e) {
                        self.check_const_callee(e, item)?;
                    } else {
                        let ty = self.checked_expr_ty(callee)?;
                        if self.is_non_const_indirect_callee(ty)? {
                            self.diag(
                                DiagCode::NonConstCall,
                                At::Expr(e),
                                About::ConstCall(ConstCallOp::NonConst(None)),
                            );
                        }
                    }
                } else if matches!(x, Expr::MethodCall { .. } | Expr::Binary { .. } | Expr::Unary { .. } | Expr::AssignOp { .. }) {
                    if let Some((k, args)) = self.last_callee(e) {
                        if matches!(x, Expr::MethodCall { .. }) || !self.operator_settled_builtin(e, args)? {
                            self.check_const_callee(e, k)?;
                        }
                    }
                }
            }

            if let Expr::Repeat { elem, count, .. } = x {
                if let Some(c) = count {
                    with alloc = alloc { stack.try_push((c, true, boundary, can_discharge)) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = alloc { stack.try_push((elem, ctx, boundary, can_discharge)) }.map_err(|r| table_alloc(r.why))?;
            } else {
                kids.clear();
                if let Some(block) = boundary {
                    // Local IDs are already resolved. Visit declarations before their
                    // children, including each leaf of destructuring and arm patterns.
                    self.collect_expr_children(e, &mut kids, &mut pats, true)?;
                    while let Some(p) = pats.pop() {
                        remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
                        *bound_in.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = Some(block);
                        self.pat_children(p, &mut pats)?;
                        if pats.len() > remaining {
                            return Err(CheckError::Limit(Limit::Steps).into());
                        }
                    }
                } else {
                    body.children(x, &mut kids, alloc)?;
                }
                if kids.len() > remaining.saturating_sub(stack.len()) {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                let child_ctx = ctx && !matches!(x, Expr::Closure { .. } | Expr::AsyncBlock { .. });
                let child_try = child_ctx && (inline || can_discharge);
                for &k in kids.iter().rev() {
                    with alloc = alloc { stack.try_push((k, child_ctx, boundary, child_try)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
        }
        for record in self.const_try_discharges() {
            let e = ExprId(record.expr_index);
            if pending.get(e.ix()) != Some(&false) {
                return Err(CheckError::Malformed(Malformed::Expr(e)).into());
            }
        }
        Ok(())
    }

    /// Stability gates precede both legacy const qualification and purity checks.
    fn check_const_callee(&mut self, e: ExprId, callee: ItemKey) -> Result<(), Stop> {
        let status = self.reads.const_call(self.body.owner, callee)?;
        if let ConstCallStatus::Unstable(feature) = status {
            self.diag(
                DiagCode::UnstableConstFn,
                At::Expr(e),
                About::ConstCall(ConstCallOp::Unstable { callee, feature }),
            );
            return Ok(());
        }
        let declared = matches!(status, ConstCallStatus::Allowed);
        let about = About::ConstCall(ConstCallOp::NonConst(Some(callee)));
        if self.body.blaze_edition.is_some_and(edition::BlazeEdition::forces_explicit_effects) {
            let row = self.reads.fn_effect_row(callee)?;
            let caps = self.reads.fn_using_caps(callee)?;
            let base = row.unwrap_or(EffectRow::PURE).base();
            // Either summary can disprove purity alone. An open row can acquire
            // effects at instantiation even when its base is empty.
            if matches!(row, Some(EffectRow::Poly { .. }))
                || !evaluate_const_call_purity(
                    true,
                    declared,
                    base.ctfe_blocking_effects().bits(),
                    super::effect_row::const_using_caps(base, caps.unwrap_or(ConstUsingCaps::EMPTY)),
                ).is_allowed()
            {
                self.diag(DiagCode::ConstCallImpure, At::Expr(e), about);
                return Ok(());
            }
            // Only a tracking producer certifies an omitted summary as empty.
            if (row.is_some() || self.reads.tracks_effect_rows())
                && (caps.is_some() || self.reads.tracks_using_caps())
            {
                return Ok(());
            }
        }
        if !declared {
            self.diag(DiagCode::NonConstCall, At::Expr(e), about);
        }
        Ok(())
    }

    /// Whether an indirect callee (not resolved to a `FnDef` item) is a fn pointer or closure,
    /// peeling references with an explicit bound (rule 18).
    fn is_non_const_indirect_callee(&mut self, mut ty: Ty) -> Result<bool, Stop> {
        for _ in 0..MOST_PEELS {
            let view = self.view(ty);
            if let TyView::Ref(_, inner) | TyView::OutRef(inner) = view {
                ty = inner;
            } else {
                return Ok(matches!(view, TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. }));
            }
        }
        Err(CheckError::Limit(Limit::Table).into())
    }
}
