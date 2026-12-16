//! Rustc lints over local bindings, statement lists and resolved calls.

use crate::body::{Expr, Pat, Stmt};
use crate::error::Stop;
use crate::ids::{ExprId, List, PatId};
use crate::ty::{TyView, TypeCtx};
use crate::world::World;

use super::dispatch::{Pass, Rule, enabled};

impl<W: World, C: TypeCtx> Pass<'_, '_, '_, '_, '_, W, C> {
    pub(super) fn lint_pointer_comparison(
        &mut self,
        expr: ExprId,
        op: crate::body::BinOp,
        lhs: ExprId,
        rhs: ExprId,
        mask: u128,
    ) {
        use crate::body::BinOp;
        if !matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
            return;
        }
        let lhs = self.view(lhs);
        let rhs = self.view(rhs);
        if enabled(mask, Rule::AmbiguousWidePointerComparisons) {
            if let (TyView::Ptr(_, pointee), TyView::Ptr(..)) = (lhs, rhs) {
                if matches!(self.machine.view(pointee), TyView::Str | TyView::Slice(_) | TyView::Dynamic(_)) {
                    self.report_expr(Rule::AmbiguousWidePointerComparisons, expr);
                }
            }
        }
        if enabled(mask, Rule::UnpredictableFunctionPointerComparisons)
            && matches!((lhs, rhs), (TyView::FnPtr(..), TyView::FnPtr(..)))
        {
            self.report_expr(Rule::UnpredictableFunctionPointerComparisons, expr);
        }
    }
}

impl<W: World, C: TypeCtx> Pass<'_, '_, '_, '_, '_, W, C> {
    pub(super) fn dispatch_stmt(&mut self, stmt: Stmt, mask: u128) -> Result<(), Stop> {
        let wave2 = mask & super::dispatch::WAVE2_BODY_RULES;
        if wave2 != 0 {
            self.wave2_stmt(stmt, wave2)?;
        }
        if enabled(mask, Rule::PathStatements) {
            if let Stmt::Expr { expr, semi: true } = stmt {
                if matches!(self.machine.body.expr(expr)?, Expr::Local(_) | Expr::Path(_)) && !matches!(self.view(expr), TyView::Error | TyView::Never) {
                    self.report_expr(Rule::PathStatements, expr);
                }
            }
        }
        Ok(())
    }

    pub(super) fn dispatch_pat(&mut self, id: PatId, pat: Pat) {
        if !matches!(pat, Pat::Bind { .. }) || self.used.get(id.ix()) != Some(&0) {
            return;
        }
        let at = self.machine.body.pat_range(id);
        let Some(text) = self.text(at) else { return };
        let Some(name) = text.split_whitespace().find(|&token| !matches!(token, "ref" | "mut")) else {
            return;
        };
        let name = name.strip_prefix("r#").unwrap_or(name);
        // The range can also cover an annotation or a subpattern. Require the exact binding
        // token and verify it against the lowered name before consulting its spelling.
        if let Pat::Bind { name: lowered, .. } = pat {
            if !name.starts_with('_') && crate::ids::Name::of(name) == lowered {
                self.report(Rule::UnusedVariables, at);
            }
        }
    }

    pub(super) fn lint_block(&mut self, stmts: List, tail: Option<ExprId>, mask: u128) -> Result<(), Stop> {
        let body = self.machine.body;
        let mut diverged = false;
        let mut reported = false;
        let mut previous_assignment = None;
        for &stmt in body.stmt_list(stmts)? {
            let (expr, assignment) = match body.stmt(stmt)? {
                Stmt::Expr { expr, .. } => (expr, true),
                Stmt::Let { init: Some(expr), .. } => (expr, false),
                Stmt::Let { init: None, .. } | Stmt::Item => {
                    previous_assignment = None;
                    continue;
                }
            };
            if diverged {
                if !reported && enabled(mask, Rule::UnreachableCode) {
                    self.report_expr(Rule::UnreachableCode, expr);
                }
                reported = true;
                continue;
            }
            if enabled(mask, Rule::UnusedAssignments) {
                let current = if assignment { self.plain_write(expr)? } else { None };
                if let (Some((previous, old)), Some((_, new))) = (previous_assignment, current) {
                    if old == new {
                        self.report_expr(Rule::UnusedAssignments, previous);
                    }
                }
                previous_assignment = current;
            }
            diverged = matches!(body.expr(expr)?, Expr::Return { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Become { .. })
                || matches!(self.view(expr), TyView::Never);
        }
        if diverged && !reported && enabled(mask, Rule::UnreachableCode) {
            if let Some(expr) = tail {
                self.report_expr(Rule::UnreachableCode, expr);
            }
        }
        Ok(())
    }

    // Two adjacent primitive writes with literal right-hand sides cannot read each other,
    // invoke Drop, or transfer control before the second write.
    fn plain_write(&mut self, expr: ExprId) -> Result<Option<(ExprId, PatId)>, Stop> {
        let body = self.machine.body;
        if let Expr::Assign { lhs, rhs } = body.expr(expr)? {
            if let Expr::Local(binding) = body.expr(lhs)? {
                if matches!(body.expr(rhs)?, Expr::Lit(_)) && matches!(self.view(lhs), TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_)) {
                    return Ok(Some((expr, binding)));
                }
            }
        }
        Ok(None)
    }
}
