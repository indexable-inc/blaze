//! Constant-context call checking (`E0015` and `#[rustc_const_unstable]` stability gating):
//! one iterative, bounded pass over the body after the end sequence, when every type, callee,
//! and path is settled, recording every dependency in the body's read list (rules 18, 21, 74).
//!
//! Follows `rustc_const_eval/src/check_consts/check.rs` (`check_callee_stability` and `E0015`):
//! - Inside a constant context (`const` item, `static` item, `const fn`, `const { ... }` block,
//!   or array repeat count `[elem; count]`), calling a non-`const` function/method, function
//!   pointer, or closure is refused with [`DiagCode::NonConstCall`] (`E0015`).
//! - Tuple struct and tuple variant constructors (`Def::Ctor`) ARE const and always allowed.
//! - Defining a closure (`|..| ...`) or `async { ... }` block inside a constant context is
//!   allowed and its body is NOT evaluated in a constant context (nested `const { ... }` inside
//!   a closure re-enters a constant context).
//! - Calling a `#[rustc_const_unstable(feature = F)]` function/method/intrinsic from a constant
//!   context is refused with [`DiagCode::UnstableConstFn`] unless enabled via `#![feature(F)]`,
//!   `#[rustc_allow_const_fn_unstable(F)]`, or `staged_api` internal stdlib rules.
//! - Bodies marked `#[rustc_do_not_const_check]` (`core::panicking::panic_fmt`, intrinsic
//!   fallbacks) skip const-checking, matching rustc.

use blaze_own::{Alloc, Vec};

use crate::body::Expr;
use crate::diag::{About, At, ConstCallOp, DiagCode};
use crate::error::{CheckError, Limit, Stop};
use crate::ids::{ExprId, ItemKey};
use crate::machine::Machine;
use crate::ty::{Ty, TyList, TyView, TypeCtx};
use crate::world::{ConstCallStatus, Def, World};

/// Maximum reference-peeling steps when checking indirect callees (rule 18).
const MOST_PEELS: u32 = 256;

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Iterative, bounded const-check pass over the settled body (module doc).
    pub(crate) fn const_check(&mut self) -> Result<(), Stop> {
        if self.errors > 0 {
            return Ok(());
        }
        let body = self.body;
        let owner_attrs = self.reads.attrs(body.owner)?;
        if owner_attrs.do_not_const_check() {
            return Ok(());
        }
        let owner_is_const = owner_attrs.is_const_body();
        if !owner_is_const
            && !body
                .exprs
                .iter()
                .any(|x| matches!(x, Expr::ConstBlock { .. } | Expr::Repeat { count: Some(_), .. }))
        {
            return Ok(());
        }

        let alloc = self.alloc;
        let mut callees: Vec<(ExprId, ItemKey, TyList), Alloc<'a>> =
            Vec::with_capacity_in(self.callees.len(), alloc);
        callees.extend(self.callees.iter().copied());
        callees.sort_unstable_by_key(|c| c.0);

        let mut ctor_exprs: Vec<ExprId, Alloc<'a>> = Vec::new_in(alloc);
        for &(at, def) in self.defs.iter() {
            if let (At::Expr(e), Def::Ctor { .. }) = (at, def) {
                ctor_exprs.push(e);
            }
        }
        ctor_exprs.sort_unstable();
        ctor_exprs.dedup();

        let mut stack: Vec<(ExprId, bool), Alloc<'a>> = Vec::with_capacity_in(64, alloc);
        let mut kids: Vec<ExprId, Alloc<'a>> = Vec::new_in(alloc);
        stack.push((body.root, owner_is_const));

        let mut steps: usize = 0;
        let max_steps = 4 * body.exprs.len() + 64;
        while let Some((e, in_const)) = stack.pop() {
            steps += 1;
            if steps > max_steps {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            if self.expr_mode(e) != blaze_zir::FnMode::Exec {
                // Logical calls are erased even inside a runtime const context.
                continue;
            }
            let x = body.expr(e)?;
            let ctx = in_const || matches!(x, Expr::ConstBlock { .. });
            if ctx {
                if let Expr::Call { callee, .. } = x {
                    if ctor_exprs.binary_search(&callee).is_ok() {
                        // Tuple struct and tuple variant constructors are always const.
                    } else if let Ok(i) = callees.binary_search_by_key(&e, |c| c.0) {
                        self.check_const_callee(e, callees[i].1)?;
                    } else if let Some(ty) = self.expr_ty.get(callee.ix()).copied() {
                        if self.is_non_const_indirect_callee(ty)? {
                            self.diag(
                                DiagCode::NonConstCall,
                                At::Expr(e),
                                About::ConstCall(ConstCallOp::NonConst(None)),
                            );
                        }
                    }
                } else if matches!(x, Expr::MethodCall { .. } | Expr::Binary { .. } | Expr::Unary { .. } | Expr::AssignOp { .. }) {
                    if let Ok(i) = callees.binary_search_by_key(&e, |c| c.0) {
                        let (_, k, args) = callees[i];
                        if matches!(x, Expr::MethodCall { .. }) || !self.operator_settled_builtin(e, args)? {
                            self.check_const_callee(e, k)?;
                        }
                    }
                }
            }

            // Push child expressions in reverse order so diagnostics emit in source order.
            // Defining a closure or async block does not execute its body at compile time.
            // Only nested `const { ... }` re-enters const context.
            if let Expr::Closure { body: inner, .. } | Expr::AsyncBlock { body: inner, .. } = x {
                stack.push((inner, false));
            } else if let Expr::Repeat { elem, count, .. } = x {
                if let Some(c) = count {
                    stack.push((c, true));
                }
                stack.push((elem, ctx));
            } else {
                kids.clear();
                body.children(x, &mut kids)?;
                for &k in kids.iter().rev() {
                    stack.push((k, ctx));
                }
            }
        }
        Ok(())
    }

    /// Queries the world for `callee`'s const-call status from `self.body.owner` and reports
    /// `E0015` or `UnstableConstFn` when refused.
    fn check_const_callee(&mut self, e: ExprId, callee: ItemKey) -> Result<(), Stop> {
        match self.reads.const_call(self.body.owner, callee)? {
            ConstCallStatus::Allowed => Ok(()),
            ConstCallStatus::NotConst => {
                self.diag(
                    DiagCode::NonConstCall,
                    At::Expr(e),
                    About::ConstCall(ConstCallOp::NonConst(Some(callee))),
                );
                Ok(())
            }
            ConstCallStatus::Unstable(feature) => {
                self.diag(
                    DiagCode::UnstableConstFn,
                    At::Expr(e),
                    About::ConstCall(ConstCallOp::Unstable { callee, feature }),
                );
                Ok(())
            }
        }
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
