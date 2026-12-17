//! Async blocks, and the interior of every future a body makes (typeck.md, "Witness records"). The rules are the Reference's ("Async blocks", "Await expressions", "Closure
//! expressions"); rustc's `check_expr_closure` for a coroutine and its upvar and interior
//! analyses only say what the rules are.
//!
//! - `async { body }` has an anonymous type, one per block: `TyView::Future(block, output,
//!   interior)`, implementing `Future<Output = output>` where `output` is the body's (its tail's,
//!   or what its `return`s and `?`s give). The body is its own return site and async site: a
//!   `return` or `?` in it leaves the future, not the enclosing fn, and `.await` is allowed in it.
//!   The block itself does not diverge when made (its body runs when polled).
//! - Its auto traits (`Send`, `Sync`) are its interior's: its captures and every value live
//!   across an `.await`. The interior is a variable until `analyze_futures` fixes it after the
//!   walk, so an auto-trait goal on the future waits for it. It is never `Unpin` (the solver's
//!   builtin: an async coroutine is immovable).
//!
//! An async block with no suspension stores only its captures. A direct forwarding
//! await can also prove its complete state from the checked operand. For other
//! suspensions flow's saved-local analysis decides what is live (borrow lowering
//! `interior_parts`). Until then the type check uses a provisional superset:
//! - the type of every expression and every pattern in the body, nested closures and blocks
//!   included, which covers every local, every temporary, and every value moved in;
//! - the future each `.await` holds while suspended (`<T as IntoFuture>::IntoFuture`);
//! - for a block that is not `move`, `&T` for every local it names but does not bind: a capture
//!   by reference. When the capture mode is unknown, `T` is kept too: a capture is held as `T`,
//!   `&T` or `&mut T`, and `T` and `&T` together require at least what each of them does.
//!
//! A failed auto-trait obligation on that superset can be decided only on the saved locals
//! and captures, including the pending `IntoFuture` at the suspend point.

use blaze_own::cap::Vec;
use core::ops::Range;

use crate::body::{Capture, Expr, Pat, Stmt};
use crate::columns::CaptureKind;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, LangItem, Mutbl, Name, PatId};
use crate::machine::{Expectation, Flow, Frame, Machine, PendingFuture, Then};
use crate::ty::{Goal, Ty, TyView, TypeCtx};
use crate::world::World;

impl crate::columns::Checked<'_> {
    /// Returns the output and stored types named by the local coroutine at `e`.
    /// An async closure's expression is the closure. Its call signature returns
    /// the future, while a block's expression already has the future type.
    pub fn coroutine_at(
        &self, body: &crate::body::BodyView<'_>, e: ExprId,
    ) -> Result<Option<(u32, crate::portable::PTy, crate::portable::PTy)>, CheckError> {
        use crate::portable::PNode;
        let Some(ordinal) = crate::coroutine_id::coroutine_ordinal(body, e) else { return Ok(None) };
        let refused = CheckError::Malformed(Malformed::CoroutineFactsMissing {
            reader: body.owner, at: body.expr_range(e), owner: body.owner, ordinal,
        });
        let types = self.types.view();
        let ty = if ordinal < crate::coroutine_id::CLOSURE_BASE {
            *self.expr_ty.get(e.ix()).ok_or(refused)?
        } else {
            let row = crate::u32_to_usize(ordinal - crate::coroutine_id::CLOSURE_BASE);
            let sig = *self.closures.column::<2>().get(row).ok_or(refused)?;
            let PNode::FnPtr(io, _) = types.node(sig)? else { return Err(refused) };
            *types.list(io)?.last().ok_or(refused)?
        };
        let PNode::Future(block, output, interior) = types.node(ty)? else { return Err(refused) };
        if block != e {
            return Err(refused);
        }
        Ok(Some((ordinal, output, interior)))
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    pub(crate) fn deny_edition_async(&mut self, at: At) {
        if self.body.blaze_edition.is_some_and(edition::BlazeEdition::forces_explicit_effects) {
            let code = DiagCode::BlazeEditionAsyncDenied;
            self.diag(code, at, About::Rule {
                rule: code.code(),
                says: "Use the suspend effect and .do in place of async and .await.",
            });
        }
    }

    /// `async { body }`: `f.t` is the future, `f.u` its output, `f.a` the body's return site,
    /// `f.b` the divergence before it.
    pub(crate) fn expr_async_block(&mut self, mut f: Frame, e: ExprId, body: ExprId, capture: Capture) -> Result<Flow, Stop> {
        if f.state == 0 {
            if e != self.body.root || self.body.coroutine.is_none() {
                self.deny_edition_async(At::Expr(e));
            }
            // The root block of an `async fn` returns the fn's written type (the Reference,
            // "Async functions"; rules/opaque_def.rs `async_fn_output`).
            let written = self.async_fn_output(e)?;
            let (output, body_expect) = match written {
                Some(t) => (t, Expectation::HasType(t)),
                None => {
                    let hint = self.expected_future_output(f.expect)?;
                    // Keep the body's output inference independent. The destination's
                    // associated-type equality is checked by the enclosing coercion.
                    // This is a non-reporting hint even when the output is sized, so a mismatch
                    // is diagnosed by the future's `Output` projection at the coercion site.
                    let expect = hint.map_or(Expectation::None, Expectation::RvalueLikeUnsized);
                    (self.fresh()?, expect)
                }
            };
            #[cfg(test)]
            let fut_out = if self.plant == crate::machine::Plant::AsyncOutputFromFirst {
                self.fresh()?
            } else {
                output
            };
            #[cfg(not(test))]
            let fut_out = output;
            f.t = self.open_future(e, body, fut_out, capture)?;
            f.u = output;
            f.a = self.new_coerce_many(output)?;
            f.b = u32::from(self.diverges);
            self.ret_sites.try_push(f.a).map_err(|r| table_alloc(r.why))?;
            self.resume(f, 1)?;
            self.push_expr(body, body_expect, Then::CoerceMany(f.a))?;
            return Ok(Flow::Wait);
        }
        self.ret_sites.pop();
        self.async_sites.pop();
        let actual = self.coerce_many_complete(f.a)?;
        #[cfg(test)]
        if self.plant == crate::machine::Plant::AsyncOutputFromFirst {
            if let TyView::Future(_, planted, _) = self.view(f.t) {
                if let Some(first) = self.first_stmt_ty(body)? {
                    self.unify(planted, first)?;
                }
            }
        }
        if !self.is_never(actual) && !self.is_err(actual) {
            self.demand_eq(At::Expr(body), f.u, actual)?;
        }
        self.diverges = f.b != 0;
        Ok(Flow::Done(f.t))
    }

    /// A pointer constructor can supply its unsized pointee as the argument's hint.
    /// For an async block, the object's equality on Future::Output types its return
    /// site. The block itself keeps its concrete future type for the pointer coercion.
    fn expected_future_output(&mut self, expect: Expectation) -> Result<Option<Ty>, Stop> {
        let Some(target) = expect.to_option() else { return Ok(None) };
        let TyView::Dynamic(bounds) = self.view(target) else { return Ok(None) };
        let Some(future) = self.lang(LangItem::Future)? else { return Ok(None) };
        for i in 0..self.ty.list_len(bounds) {
            let predicate = self.ty.list_get(bounds, i);
            if let TyView::ExProj { trait_, name, args_term } = self.view(predicate) {
                if trait_ == future && name == Name::of("Output") {
                    if self.ty.list_len(args_term) != 1 {
                        return Err(CheckError::Malformed(crate::error::Malformed::ObjectPreds { node: predicate.0 }).into());
                    }
                    return Ok(Some(self.ty.list_get(args_term, 0)));
                }
            }
        }
        Ok(None)
    }

    /// Makes the future of the async block or async closure `e` with `body` and `output`, opens
    /// its async site (the caller pops it), and queues its interior for `analyze_futures`.
    pub(crate) fn open_future(&mut self, e: ExprId, body: ExprId, output: Ty, capture: Capture) -> Result<Ty, Stop> {
        let interior = self.fresh()?;
        let fut = self.mk(TyView::Future(e, output, interior))?;
        self.async_sites.try_push(true).map_err(|r| table_alloc(r.why))?;
        self.futures.try_push(PendingFuture {
            expr: e, body, interior, capture, initial: None, witness: crate::CoroutineWitness::NeedsCapturePlaces,
        }).map_err(|r| table_alloc(r.why))?;
        Ok(fut)
    }

    /// The planted bug's output: the type of the block's first statement's expression.
    #[cfg(test)]
    fn first_stmt_ty(&mut self, body: ExprId) -> Result<Option<Ty>, Stop> {
        let Expr::Block { stmts, .. } = self.body.expr(body)? else { return Ok(None) };
        let Some(&s) = self.body.stmt_list(stmts)?.first() else { return Ok(None) };
        Ok(match self.body.stmt(s)? {
            Stmt::Expr { expr, .. } => Some(self.expr_ty[expr.ix()]),
            Stmt::Let { init: Some(i), .. } => Some(self.expr_ty[i.ix()]),
            Stmt::Let { init: None, .. } | Stmt::Item => None,
        })
    }

    /// Fixes each future's interior after the walk and selection,
    /// so the auto-trait goals on the futures can be decided by `select_all`.
    pub(crate) fn analyze_futures(&mut self) -> Result<(), Stop> {
        if self.futures.is_empty() {
            return Ok(());
        }
        let mut seen_expr = blaze_hash::HashSet::new_in(self.alloc);
        let mut bound = blaze_hash::HashSet::new_in(self.alloc);
        let mut exprs = crate::scratch_vec::<ExprId>(self.alloc);
        let mut pats = crate::scratch_vec::<PatId>(self.alloc);
        let mut locals = crate::scratch_vec::<(PatId, Ty)>(self.alloc);
        let mut held = crate::scratch_vec::<Ty>(self.alloc);
        let bound_steps = self.body.exprs.len().saturating_add(self.body.pats.len())
            .saturating_add(self.body.stmts.len()).saturating_add(1);
        for fi in 0..self.futures.len() {
            let future = *self.futures.get(fi).ok_or(CheckError::Limit(Limit::Table))?;
            let PendingFuture { expr, body, interior, capture, .. } = future;
            if future.witness == crate::CoroutineWitness::Complete {
                continue;
            }
            held.clear();
            if let Some(initial) = future.initial {
                let TyView::Tuple(fields) = self.view(initial) else {
                    return Err(CheckError::Malformed(Malformed::Expr(expr)).into());
                };
                for i in 0..self.ty.list_len(fields) {
                    with alloc = self.alloc { held.try_push(self.ty.list_get(fields, i)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            if future.witness == crate::CoroutineWitness::NeedsSavedLocals {
                if let Some(pending) = self.forwarded_await(expr, body)? {
                    with alloc = self.alloc { held.try_push(pending) }.map_err(|r| table_alloc(r.why))?;
                    let state = self.witness_tuple(&mut held)?;
                    self.demand_eq(At::Expr(expr), interior, state)?;
                    self.futures.get_mut(fi).ok_or(CheckError::Malformed(Malformed::Expr(expr)))?.witness =
                        crate::CoroutineWitness::Complete;
                    continue;
                }
            }
            seen_expr.clear();
            bound.clear();
            locals.clear();
            exprs.clear();
            with alloc = self.alloc { exprs.try_push(body) }.map_err(|r| table_alloc(r.why))?;
            let mut steps = 0usize;
            while let Some(x) = exprs.pop() {
                steps += 1;
                if steps > bound_steps || exprs.len() > bound_steps.saturating_sub(steps) {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                seen_expr.insert(x);
                let expr_ty = self.checked_expr_ty(x)?;
                with alloc = self.alloc { held.try_push(expr_ty) }.map_err(|r| table_alloc(r.why))?;
                if let Expr::Local(p) = self.body.expr(x)? {
                    with alloc = self.alloc { locals.try_push((p, expr_ty)) }.map_err(|r| table_alloc(r.why))?;
                }
                pats.clear();
                self.expr_children(x, &mut exprs, &mut pats)?;
                // Every pattern under this expression: its type, and each binding's.
                while let Some(p) = pats.pop() {
                    steps += 1;
                    if steps > bound_steps || pats.len() > bound_steps.saturating_sub(steps) {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    bound.insert(p);
                    with alloc = self.alloc { held.try_push(self.checked_pat_ty(p)?) }.map_err(|r| table_alloc(r.why))?;
                    with alloc = self.alloc { held.try_push(self.checked_local_ty(p)?) }.map_err(|r| table_alloc(r.why))?;
                    self.pat_children(p, &mut pats)?;
                }
            }
            // A capture by reference holds `&T` (module doc: `T` is held too).
            if capture == Capture::Ref {
                for &(p, t) in locals.iter() {
                    self.body.pat(p)?;
                    if !bound.contains(&p) {
                        let r = self.mk(TyView::Ref(Mutbl::Not, t))?;
                        with alloc = self.alloc { held.try_push(r) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
            for &(aw, t) in self.awaited.iter() {
                if seen_expr.contains(&aw) {
                    with alloc = self.alloc { held.try_push(t) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            let witness = self.witness_tuple(&mut held)?;
            self.demand_eq(At::Expr(expr), interior, witness)?;
        }
        Ok(())
    }

    /// A block that forwards directly to a single await has two states holding
    /// user values: its captures before polling and the IntoFuture result while
    /// pending. Only accept operands whose evaluation cannot introduce another
    /// temporary borrowed across that await. All other bodies need flow's
    /// saved-local analysis.
    fn forwarded_await(&mut self, owner: ExprId, body: ExprId) -> Result<Option<Ty>, Stop> {
        if matches!(self.body.expr(owner)?, Expr::Closure { .. }) {
            // Destructuring a call parameter can leave an independently owned
            // field to drop after the await.
            return Ok(None);
        }
        let mut at = body;
        for _ in 0..=self.body.exprs.len() {
            match self.body.expr(at)? {
                Expr::Paren(inner) => at = inner,
                Expr::Block { stmts, tail: Some(tail), .. } => {
                    if stmts.len != 0 {
                        // The lowering of an async fn starts with `let x = x`
                        // for each simple parameter. Both bindings have the
                        // type already present in the initial, by-value state.
                        if owner != self.body.root || self.body.coroutine.is_none() || at != body {
                            return Ok(None);
                        }
                        for &s in self.body.stmt_list(stmts)? {
                            let Stmt::Let { pat, init: Some(init), ty: None, else_: None } = self.body.stmt(s)? else { return Ok(None) };
                            let Expr::Local(arg) = self.body.expr(init)? else { return Ok(None) };
                            if !self.body.params.contains(&arg)
                                || !matches!(self.body.pat(pat)?, Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none())
                                || self.adjust.has(init)
                            {
                                return Ok(None);
                            }
                        }
                    }
                    at = tail;
                }
                Expr::Await(operand) => {
                    let args: &[ExprId] = match self.body.expr(operand)? {
                        Expr::Local(_) | Expr::AsyncBlock { .. } => &[],
                        Expr::Call { callee, args } => {
                            let callee_ty = self.checked_expr_ty(callee)?;
                            let callee_ty = self.ty.shallow_resolve(callee_ty);
                            if !matches!(self.body.expr(callee)?, Expr::Path(_)) || !matches!(self.view(callee_ty), TyView::FnDef(..)) {
                                return Ok(None);
                            }
                            self.body.expr_list(args)?
                        }
                        Expr::MethodCall { receiver, args, .. } if matches!(self.body.expr(receiver)?, Expr::Local(_)) => {
                            // Borrowing a local receiver needs no backing temporary.
                            // An arbitrary receiver adjustment can create one.
                            let kinds = self.adjust.column::<1>();
                            let mut adjustments = self.adjust.rows_rev(receiver).map(|i| kinds.get(i));
                            if !matches!(adjustments.next(), None | Some(Some(crate::columns::AdjustKind::Borrow { raw: false, .. })))
                                || adjustments.next().is_some()
                            {
                                return Ok(None);
                            }
                            self.body.expr_list(args)?
                        }
                        Expr::Missing | Expr::Lit(..) | Expr::Path(..) | Expr::Paren(..) | Expr::Block { .. }
                        | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
                        | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. }
                        | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. }
                        | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. }
                        | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. }
                        | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. }
                        | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..)
                        | Expr::Defer(..) | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                        | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Ok(None),
                    };
                    for &arg in args {
                        if self.adjust.has(arg) {
                            return Ok(None);
                        }
                        let expr = self.body.expr(arg)?;
                        if let Expr::Ref { operand, .. } = expr {
                            if !matches!(self.body.expr(operand)?, Expr::Local(_)) || self.adjust.has(operand) {
                                return Ok(None);
                            }
                        } else if !matches!(expr, Expr::Local(_) | Expr::Lit(_) | Expr::Path(_)) {
                            return Ok(None);
                        }
                    }
                    return Ok(self.awaited.iter().find_map(|&(e, ty)| (e == at).then_some(ty)));
                }
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Block { .. }
                | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
                | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
                | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
                | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
                | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
                | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
                | Expr::FormatArgs { .. } | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. }
                | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. }
                | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Ok(None),
            }
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    pub(super) fn capture_rows(&self, owner: ExprId) -> Range<usize> {
        let start = self.captures.partition_point(|&(c, _, _)| c < owner);
        let end = self.captures.partition_point(|&(c, _, _)| c <= owner);
        start..end
    }

    pub(super) fn stored_capture(&mut self, row: usize) -> Result<Ty, Stop> {
        let &(_, p, kind) = self.captures.get(row).ok_or(CheckError::Malformed(Malformed::List {
            column: "captures", start: u32::try_from(row).unwrap_or(u32::MAX), len: 1,
        }))?;
        let t = self.checked_local_ty(p)?;
        match kind {
            CaptureKind::ByValue => Ok(t),
            CaptureKind::ByRef => self.mk(TyView::Ref(Mutbl::Not, t)),
            CaptureKind::ByMutRef => self.mk(TyView::Ref(Mutbl::Mut, t)),
        }
    }

    /// Whether this body can suspend, if the rows prove its captured places.
    /// The rows name bindings. A direct use of a whole binding in the recorded mode
    /// proves the capture; a field use alone cannot establish that the whole value is stored.
    pub(super) fn whole_capture_witness(
        &mut self,
        body: ExprId,
        capture: Capture,
        rows: &Range<usize>,
        inherited: &[(PatId, CaptureKind)],
        exprs: &mut Vec<ExprId>,
        pats: &mut Vec<PatId>,
        whole: &mut super::closure::PatEpochSet<'a>,
    ) -> Result<Option<bool>, Stop> {
        exprs.clear();
        pats.clear();
        if !rows.is_empty() {
            whole.clear();
            let captures = self.captures.get(rows.clone()).ok_or(CheckError::Malformed(Malformed::Expr(body)))?;
            for &(p, mode) in inherited {
                if let Ok(i) = captures.binary_search_by_key(&p, |&(_, pat, _)| pat) {
                    if captures.get(i).ok_or(CheckError::Malformed(Malformed::Pat(p)))?.2 == mode && !whole.insert_checked(p) {
                        return Err(CheckError::Malformed(Malformed::Pat(p)).into());
                    }
                }
            }
            self.mark_whole_capture(capture, rows, body, None, whole)?;
        }
        let needs_places = self.captures.get(rows.clone()).ok_or(CheckError::Malformed(Malformed::Expr(body)))?
            .iter().any(|&(_, p, _)| !whole.contains(p));
        with alloc = self.alloc { exprs.try_push(body) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0;
        let mut suspends = false;
        while let Some(e) = exprs.pop() {
            steps += 1;
            if steps > self.body.exprs.len() || exprs.len() > self.body.exprs.len().saturating_sub(steps) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            if self.body.verification_block(e) {
                continue;
            }
            let node = self.body.expr(e)?;
            if matches!(node, Expr::Await(_) | Expr::Do(_)) {
                suspends = true;
            } else if matches!(node, Expr::Missing) {
                return Ok(None);
            } else if matches!(node, Expr::AsyncBlock { .. } | Expr::Closure { .. } | Expr::ConstBlock { .. }) {
                // Creating a nested coroutine or closure does not poll or call it.
                continue;
            }
            if needs_places {
                if let Expr::Block { stmts, .. } = node {
                    for &s in self.body.stmt_list(stmts)? {
                        if self.body.ghost_let(s) {
                            continue;
                        }
                        match self.body.stmt(s)? {
                            Stmt::Expr { expr, .. } => self.mark_whole_capture(capture, rows, expr, None, whole)?,
                            // An async fn moves each argument into its root block with a
                            // plain binding. A wildcard or a destructure need not move it.
                            Stmt::Let { init: Some(init), pat, .. }
                                if matches!(self.body.pat(pat)?, Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none()) =>
                            {
                                self.mark_whole_capture(capture, rows, init, None, whole)?;
                            }
                            Stmt::Let { .. } | Stmt::Item => {}
                        }
                    }
                }
                let values = match node {
                    Expr::Tuple { elems } | Expr::Array { elems } => self.body.expr_list(elems)?,
                    Expr::Call { callee, args } => {
                        if let Some(usage) = self.callee_capture_use(e, callee) {
                            let borrow = match usage {
                                0 => Some(Mutbl::Not),
                                1 => Some(Mutbl::Mut),
                                _ => None,
                            };
                            self.mark_whole_capture(capture, rows, callee, borrow, whole)?;
                        }
                        self.body.expr_list(args)?
                    }
                    Expr::Binary { op, lhs, rhs } => {
                        use crate::body::BinOp;
                        let borrow = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                            .then_some(Mutbl::Not);
                        self.mark_whole_capture(capture, rows, lhs, borrow, whole)?;
                        self.mark_whole_capture(capture, rows, rhs, borrow, whole)?;
                        &[]
                    }
                    Expr::Assign { lhs, rhs }
                        if matches!(self.body.expr(lhs)?, Expr::Underscore) && self.discarded_local(rhs)? => &[],
                    Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                        self.mark_whole_capture(capture, rows, lhs, Some(Mutbl::Mut), whole)?;
                        self.mark_whole_capture(capture, rows, rhs, None, whole)?;
                        &[]
                    }
                    Expr::MethodCall { receiver, args, .. } => {
                        self.mark_whole_capture(capture, rows, receiver, None, whole)?;
                        self.body.expr_list(args)?
                    }
                    Expr::Ref { mutbl, operand } => {
                        self.mark_whole_capture(capture, rows, operand, Some(mutbl), whole)?;
                        &[]
                    }
                    Expr::FormatArgs { args, .. } => {
                        for &arg in self.body.expr_list(args)? {
                            // The implicit formatting borrow is an adjustment on the argument.
                            self.mark_whole_capture(capture, rows, arg, None, whole)?;
                        }
                        &[]
                    }
                    Expr::Struct { fields, .. } | Expr::Record { fields, .. } => {
                        for field in self.body.field_init_list(fields)? {
                            self.mark_whole_capture(capture, rows, field.expr, None, whole)?;
                        }
                        &[]
                    }
                    Expr::If { ref cond, .. } => core::slice::from_ref(cond),
                    Expr::Unary { op, ref operand } if op != crate::body::UnOp::Deref => core::slice::from_ref(operand),
                    Expr::Block { tail: Some(ref value), .. }
                    | Expr::Return { value: Some(ref value) }
                    | Expr::Become { ref value }
                    | Expr::Await(ref value)
                    | Expr::Do(ref value) => core::slice::from_ref(value),
                    Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                    | Expr::Block { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
                    | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Field { .. }
                    | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Cast { .. } | Expr::Repeat { .. }
                    | Expr::Index { .. } | Expr::Closure { .. } | Expr::Defer(..) | Expr::AsyncBlock { .. }
                    | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. }
                    | Expr::ConstBlock { .. } | Expr::Asm { .. } => &[],
                };
                for &value in values {
                    self.mark_whole_capture(capture, rows, value, None, whole)?;
                }
            }
            pats.clear();
            self.expr_children(e, exprs, pats)?;
        }
        for &(_, p, _) in self.captures.get(rows.clone()).ok_or(CheckError::Malformed(Malformed::Expr(body)))? {
            if !whole.contains(p) {
                return Ok(None);
            }
        }
        Ok(Some(suspends))
    }

    fn mark_whole_capture(
        &mut self,
        capture: Capture,
        rows: &Range<usize>,
        value: ExprId,
        mut borrow: Option<Mutbl>,
        whole: &mut super::closure::PatEpochSet<'a>,
    ) -> Result<(), Stop> {
        let mut place = value;
        if capture == Capture::Move {
            // The use may be written through parentheses or explicit dereferences.
            // A field reached without dereferencing its base can be disjoint.
            for step in 0..=self.body.exprs.len() {
                if step == self.body.exprs.len() {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                let expr = self.body.expr(place)?;
                if let Expr::Paren(inner) | Expr::Unary { op: crate::body::UnOp::Deref, operand: inner } = expr {
                    place = inner;
                } else if let Expr::Field { base, .. } | Expr::TupleField { base, .. } = expr {
                    let kinds = self.adjust.column::<1>();
                    if !self.adjust.rows_rev(base).any(|i| matches!(kinds.get(i), Some(crate::columns::AdjustKind::Deref { .. }))) {
                        break;
                    }
                    place = base;
                } else {
                    break;
                }
            }
        }
        let Expr::Local(p) = self.body.expr(place)? else { return Ok(()) };
        let malformed = CheckError::Malformed(Malformed::Pat(p));
        let captures = self.captures.get(rows.clone()).ok_or(malformed)?;
        let Ok(i) = captures.binary_search_by_key(&p, |&(_, pat, _)| pat) else { return Ok(()) };
        let actual = captures.get(i).ok_or(malformed)?.2;
        // A move capture ends before the first dereference. The receiver of
        // `move || shared.lock()` is the owned smart pointer, even though the
        // method expects a reference to its target. The same holds for a
        // by-value argument that undergoes a coercion.
        if capture == Capture::Move {
            if actual == CaptureKind::ByValue && !whole.insert_checked(p) {
                return Err(malformed.into());
            }
            return Ok(());
        }
        // Calling Deref on a smart pointer borrows the pointer itself. Box
        // has a special place projection in the Reference and needs its own
        // precision proof. Builtin reborrows through references do too.
        let is_deref_borrow = {
            let kinds = self.adjust.column::<1>();
            let mut rev_steps = self.adjust.rows_rev(value).map(|idx| kinds.get(idx));
            matches!(rev_steps.next(), Some(Some(crate::columns::AdjustKind::Borrow { raw: false, mutbl: Mutbl::Not, .. })))
                && matches!(rev_steps.last(), Some(Some(crate::columns::AdjustKind::Deref { overloaded: Some(Mutbl::Not) })))
        };
        if is_deref_borrow && borrow.is_none() {
            let local = self.checked_local_ty(p)?;
            let ty = self.ty.shallow_resolve(local);
            if let TyView::Adt(adt, _) = self.view(ty) {
                if self.lang(LangItem::OwnedBox)? != Some(adt) && actual == CaptureKind::ByRef && !whole.insert_checked(p) {
                    return Err(malformed.into());
                }
            }
            return Ok(());
        }
        let kinds = self.adjust.column::<1>();
        for idx in self.adjust.rows_rev(value) {
            let &adjustment = kinds.get(idx).ok_or(CheckError::Malformed(Malformed::Expr(value)))?;
            // Borrowing the unprojected receiver still uses the entire binding. An
            // autoderef, unsizing, or other coercion needs the adjusted place instead.
            let crate::columns::AdjustKind::Borrow { mutbl, raw: false, .. } = adjustment else { return Ok(()) };
            if borrow.is_some() && borrow != Some(mutbl) {
                return Ok(());
            }
            borrow = Some(mutbl);
        }
        let mode = match (capture, borrow) {
            (Capture::Move, _) => CaptureKind::ByValue,
            (Capture::Ref, Some(Mutbl::Mut)) => CaptureKind::ByMutRef,
            (Capture::Ref, Some(Mutbl::Not)) => CaptureKind::ByRef,
            (Capture::Ref, None) if self.block_moved_out(value)? => CaptureKind::ByValue,
            (Capture::Ref, None) => CaptureKind::ByRef,
        };
        if actual == mode {
            if !whole.insert_checked(p) {
                return Err(CheckError::Malformed(Malformed::Pat(p)).into());
            }
        }
        Ok(())
    }

    /// Sending or sharing the unpolled future already requires its initial state to
    /// satisfy the trait. Losing a local at a later suspension cannot change this.
    pub(super) fn initial_state_fails(&mut self, block: ExprId, trait_: ItemKey) -> Result<bool, Stop> {
        let Some(initial) = self.futures.iter().find(|f| f.expr == block).and_then(|f| f.initial) else { return Ok(false) };
        if self.witness_source(initial)? != super::async_fn::Witness::Fixed {
            return Ok(false);
        }
        let args = self.mk_list(&[initial])?;
        Ok(!self.ty.may_hold(Goal::Trait { trait_, args }, &mut self.reads)?)
    }

    pub(super) fn witness_tuple(&mut self, held: &mut Vec<Ty>) -> Result<Ty, Stop> {
        for t in held.iter_mut() {
            *t = self.ty.resolve(*t)?;
        }
        let err = self.common.err;
        held.retain_mut(|t| *t != err);
        held.sort_unstable_by_key(|t| t.0);
        held.dedup();
        let list = self.mk_list(held)?;
        self.mk(TyView::Tuple(list))
    }

    /// The direct child expressions of `x` into `exprs`, and the patterns it binds into `pats`.
    pub(crate) fn expr_children(&self, x: ExprId, exprs: &mut Vec<ExprId>, pats: &mut Vec<PatId>) -> Result<(), Stop> {
        self.collect_expr_children(x, exprs, pats, false)
    }

    pub(crate) fn collect_expr_children(
        &self,
        x: ExprId,
        exprs: &mut Vec<ExprId>,
        pats: &mut Vec<PatId>,
        include_logical: bool,
    ) -> Result<(), Stop> {
        if !include_logical && self.body.verification_block(x) {
            return Ok(());
        }
        let b = self.body;
        match b.expr(x)? {
            Expr::Missing
            | Expr::Lit(_)
            | Expr::Local(_)
            | Expr::Path(_)
            | Expr::Continue { .. }
            | Expr::Underscore
            | Expr::OffsetOf { .. } => {}
            Expr::Paren(i) | Expr::Loop { body: i } | Expr::Await(i) | Expr::Do(i) | Expr::Defer(i) | Expr::OutRef { operand: i } => with alloc = self.alloc { exprs.try_push(i) }.map_err(|r| table_alloc(r.why))?,
            Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
                for &s in b.stmt_list(stmts)? {
                    if !include_logical && b.ghost_let(s) {
                        continue;
                    }
                    match b.stmt(s)? {
                        Stmt::Let { pat, init, else_, .. } => {
                            with alloc = self.alloc { pats.try_push(pat) }.map_err(|r| table_alloc(r.why))?;
                            with alloc = self.alloc { exprs.try_extend_from_iter(init) }.map_err(table_alloc)?;
                            with alloc = self.alloc { exprs.try_extend_from_iter(else_) }.map_err(table_alloc)?;
                        }
                        Stmt::Expr { expr, .. } => with alloc = self.alloc { exprs.try_push(expr) }.map_err(|r| table_alloc(r.why))?,
                        Stmt::Item => {}
                    }
                }
                with alloc = self.alloc { exprs.try_extend_from_iter(tail) }.map_err(table_alloc)?;
            }
            Expr::If { cond, then, else_ } => {
                with alloc = self.alloc { exprs.try_push(cond) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_push(then) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_extend_from_iter(else_) }.map_err(table_alloc)?;
            }
            Expr::Let { pat, init } => {
                with alloc = self.alloc { pats.try_push(pat) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_push(init) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Match { scrutinee, arms } => {
                with alloc = self.alloc { exprs.try_push(scrutinee) }.map_err(|r| table_alloc(r.why))?;
                for arm in b.arm_list(arms)? {
                    with alloc = self.alloc { pats.try_push(arm.pat) }.map_err(|r| table_alloc(r.why))?;
                    with alloc = self.alloc { exprs.try_extend_from_iter(arm.guard) }.map_err(table_alloc)?;
                    with alloc = self.alloc { exprs.try_push(arm.body) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Break { value, .. } | Expr::Return { value } => with alloc = self.alloc { exprs.try_extend_from_iter(value) }.map_err(table_alloc)?,
            Expr::Become { value } => with alloc = self.alloc { exprs.try_push(value) }.map_err(|r| table_alloc(r.why))?,
            Expr::Call { callee, args } => {
                with alloc = self.alloc { exprs.try_push(callee) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_extend_from_slice(b.expr_list(args)?) }.map_err(table_alloc)?;
            }
            Expr::MethodCall { receiver, args, .. } => {
                with alloc = self.alloc { exprs.try_push(receiver) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_extend_from_slice(b.expr_list(args)?) }.map_err(table_alloc)?;
            }
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => with alloc = self.alloc { exprs.try_push(base) }.map_err(|r| table_alloc(r.why))?,
            Expr::Unary { operand, .. }
            | Expr::Ref { operand, .. }
            | Expr::RawRef { operand, .. }
            | Expr::Cast { operand, .. } => with alloc = self.alloc { exprs.try_push(operand) }.map_err(|r| table_alloc(r.why))?,
            Expr::Binary { lhs, rhs, .. } | Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                with alloc = self.alloc { exprs.try_push(lhs) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_push(rhs) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Tuple { elems } | Expr::Array { elems } => with alloc = self.alloc { exprs.try_extend_from_slice(b.expr_list(elems)?) }.map_err(table_alloc)?,
            Expr::FormatArgs { args, .. } => with alloc = self.alloc { exprs.try_extend_from_slice(b.expr_list(args)?) }.map_err(table_alloc)?,
            Expr::Asm { operands, .. } => {
                for o in b.asm_operand_list(operands)? {
                    with alloc = self.alloc { exprs.try_push(o.expr) }.map_err(|r| table_alloc(r.why))?;
                    if let Some(x) = o.out_expr {
                        with alloc = self.alloc { exprs.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
            Expr::Repeat { elem, .. } => with alloc = self.alloc { exprs.try_push(elem) }.map_err(|r| table_alloc(r.why))?,
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                for fi in b.field_init_list(fields)? {
                    with alloc = self.alloc { exprs.try_push(fi.expr) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = self.alloc { exprs.try_extend_from_iter(base.expr()) }.map_err(table_alloc)?;
            }
            Expr::Index { base, index } => {
                with alloc = self.alloc { exprs.try_push(base) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_push(index) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Closure { params, body, .. } => {
                with alloc = self.alloc { pats.try_extend_from_slice(b.pat_list(params)?) }.map_err(table_alloc)?;
                with alloc = self.alloc { exprs.try_push(body) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::AsyncBlock { body, .. } => with alloc = self.alloc { exprs.try_push(body) }.map_err(|r| table_alloc(r.why))?,
        }
        Ok(())
    }

    /// The direct sub-patterns of `p` into `pats`.
    pub(super) fn pat_children(&self, p: PatId, pats: &mut Vec<PatId>) -> Result<(), Stop> {
        let b = self.body;
        match b.pat(p)? {
            Pat::Missing | Pat::Wild | Pat::Bind { sub: None, .. } | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Regex { .. } => {}
            Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => with alloc = self.alloc { pats.try_push(s) }.map_err(|r| table_alloc(r.why))?,
            Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Or { alts: elems } | Pat::Slice { elems, .. } => {
                with alloc = self.alloc { pats.try_extend_from_slice(b.pat_list(elems)?) }.map_err(table_alloc)?;
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                for fp in b.field_pat_list(fields)? {
                    with alloc = self.alloc { pats.try_push(fp.pat) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Pat::Range { lo, hi, .. } => {
                with alloc = self.alloc { pats.try_extend_from_iter(lo) }.map_err(table_alloc)?;
                with alloc = self.alloc { pats.try_extend_from_iter(hi) }.map_err(table_alloc)?;
            }
        }
        Ok(())
    }
}
