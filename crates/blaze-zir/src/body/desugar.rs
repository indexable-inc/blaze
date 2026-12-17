//! rustc's desugarings, made as the machine closes the node that needs one: the same shapes
//! `rustc_ast_lowering` builds (its `lower_expr_for`, `lower_expr_while_in_loop_scope`,
//! `lower_expr_try`, `lower_expr_range` and `lower_coroutine_body_with_moved_arguments`), in
//! this crate's columns. A path a desugaring names is a lang item's ([`PathRef::lang`]); the
//! body's set of them is its read list's. `.await` is not desugared: it stays one node
//! ([`Expr::Await`]), since its poll loop is a state machine's, made where code is.
//!
//! Every node made here is written after its children (post-order holds), and every name made
//! here (`iter`, `val`, `residual`, `__argN`) is
//! hygienic: no path of the source finds it, because no binding made here enters the scope
//! map; the desugared expressions name their bindings by pattern directly.
//!
//! Each expansion, as rustc documents it:
//!
//! ```text
//! for PAT in HEAD BODY
//!   => match IntoIterator::into_iter(HEAD) {
//!          mut iter => loop {
//!              match Iterator::next(&mut iter) {
//!                  None => break,
//!                  Some(PAT) => BODY,
//!              }
//!          },
//!      }
//! while COND BODY
//!   => loop { if COND BODY else { break } }
//! EXPR?
//!   => match Try::branch(EXPR) {
//!          ControlFlow::Break(residual) => return FromResidual::from_residual(residual),
//!          ControlFlow::Continue(val) => val,
//!      }
//!      (inside `try { }`: `break 'try FromResidual::from_residual(residual)`)
//! try { STMTS TAIL }
//!   => 'try: { STMTS Try::from_output(TAIL) }   (no tail: `Try::from_output(())`)
//! a..b => Range { start: a, end: b }      a.. => RangeFrom { start: a }
//! ..b  => RangeTo { end: b }              ..  => RangeFull {}
//! a..=b => RangeInclusive::new(a, b)      ..=b => RangeToInclusive { end: b }
//! async fn f(PAT: T) BODY
//!   => fn f(__arg0: T) { async move { let PAT = __arg0; BODY } }, the body's head marked async
//!      (the parameters move into the future; their drop order is the `let`s')
//! ```

use blaze_own::{Alloc, cap::Vec};
use blaze_surface::Range;

use crate::body::asm::AsmKind;
use crate::body::form::{
    Arm, BadRow, BindAnn, BlockKind, CallArgLabel, Closure, CoroutineKind, CoroutineSource, DiagKind,
    Expr, ExprId, FieldInit, FieldPat, FmtArg, LangItem, List, Lit, LoopCost, LoopSource, MatchSource,
    MethodCall, Mutbl, NONE, Pat, PatId, PathIdx, PathRef, Stmt, StmtId, StructBase, unopt,
};
use crate::body::machine::{Machine, idx};

/// A `for` loop's two nodes: the expression it is (the outer `match`) and the loop its
/// `break` and `continue` leave.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ForParts {
    pub(crate) outer: ExprId,
    pub(crate) inner_loop: ExprId,
}

impl Machine<'_, '_, '_, '_> {
    /// A path to a lang item, read by the body.
    fn lang_path(&mut self, lang: LangItem, r: Range) -> PathIdx {
        self.out.langs |= lang.bit();
        let segments = List { start: idx(self.out.buffers.0.rows.len()), len: 0 };
        let p = PathRef { segments, absolute: false, scope: Some(self.scope()), lang: Some(lang) };
        self.put_path(p, r)
    }

    fn lang_call(&mut self, lang: LangItem, args: &[ExprId], r: Range) -> ExprId {
        let path = self.lang_path(lang, r);
        let callee = self.put_expr(Expr::Path(path), r);
        let start = idx(self.out.buffers.0.ids.len());
        with alloc = self.allocator() { self.out.buffers.0.ids.extend_from_iter(args.iter().map(|a| a.0)) };
        self.put_expr(Expr::Call { callee, args: List { start, len: idx(args.len()) } }, r)
    }

    /// An expression naming a binding made here: a local with a path of no segments.
    pub(crate) fn hygienic_local(&mut self, pat: PatId, r: Range) -> ExprId {
        let segments = List { start: idx(self.out.buffers.0.rows.len()), len: 0 };
        let path = self.put_path(PathRef { segments, absolute: false, scope: Some(self.scope()), lang: None }, r);
        self.put_expr(Expr::Local { pat, path }, r)
    }

    fn hygienic_bind(&mut self, name: &str, mutable: bool, r: Range) -> PatId {
        let name = self.synth_name(name, r);
        let ann = BindAnn { by_ref: None, mutable };
        self.put_pat(Pat::Bind { ann, name, sub: None, shadows: None, ty: None }, r)
    }

    /// `Lang(elems..)` as a pattern.
    fn lang_variant_pat(&mut self, lang: LangItem, elems: &[PatId], r: Range) -> PatId {
        let path = self.lang_path(lang, r);
        if elems.is_empty() {
            return self.put_pat(Pat::Path(path), r);
        }
        let start = idx(self.out.buffers.0.ids.len());
        with alloc = self.allocator() { self.out.buffers.0.ids.extend_from_iter(elems.iter().map(|p| p.0)) };
        self.put_pat(Pat::TupleStruct { path, elems: List { start, len: idx(elems.len()) }, rest: None }, r)
    }

    fn arms(&mut self, arms: &[Arm], r: Range) -> List {
        let start = idx(self.out.buffers.0.rows.len());
        for a in arms {
            with alloc = self.allocator() {
                self.out.buffers.0.rows.push(a.encode());
                self.out.buffers.0.row_ranges.push(r);
            }
        }
        List { start, len: idx(arms.len()) }
    }

    pub(crate) fn block_of(&mut self, stmts: &[StmtId], tail: Option<ExprId>, kind: BlockKind, r: Range) -> ExprId {
        let start = idx(self.out.buffers.0.ids.len());
        with alloc = self.allocator() { self.out.buffers.0.ids.extend_from_iter(stmts.iter().map(|s| s.0)) };
        let scope = self.scope();
        self.put_expr(Expr::Block { stmts: List { start, len: idx(stmts.len()) }, tail, scope, kind }, r)
    }

    /// `for PAT in HEAD BODY`; the user's `break`s and `continue`s target `inner_loop`.
    pub(crate) fn for_loop(&mut self, pat: PatId, head: ExprId, body: ExprId, cost: LoopCost, r: Range) -> ForParts {
        let head_r = self.out.buffers.0.expr_ranges.get(head.ix()).copied().unwrap_or(r);
        // `None => break`
        let break_ = self.put_expr(Expr::Break { value: None, target: None }, r);
        let none = self.lang_variant_pat(LangItem::OptionNone, &[], r);
        // `Some(PAT) => BODY`
        let pat_r = self.out.buffers.0.pat_ranges.get(pat.ix()).copied().unwrap_or(r);
        let some = self.lang_variant_pat(LangItem::OptionSome, &[pat], pat_r);
        // `mut iter`
        let iter = self.hygienic_bind("iter", true, head_r);
        // `Iterator::next(&mut iter)`
        let iter_ref = self.hygienic_local(iter, head_r);
        let borrow = self.put_expr(Expr::Ref { mutbl: Mutbl::Mut, raw: false, operand: iter_ref }, head_r);
        let next = self.lang_call(LangItem::IteratorNext, &[borrow], head_r);
        let arms = self.arms(&[Arm { pat: none, guard: None, body: break_ }, Arm { pat: some, guard: None, body }], r);
        let inner = self.put_expr(Expr::Match { scrutinee: next, arms, source: MatchSource::ForLoop }, head_r);
        let stmt = self.put_stmt(Stmt::Expr { expr: inner, semi: false });
        let loop_body = self.block_of(&[stmt], None, BlockKind::Plain, r);
        // ForIndices authorizes bounds elision. Only method resolution can prove
        // that indices() is the compiler-provided method on this container.
        let inner_loop = self.put_expr(Expr::Loop { body: loop_body, source: LoopSource::ForLoop, cost }, r);
        if let Some(slot) = self.out.buffers.0.exprs.get_mut(break_.ix()) {
            *slot = Expr::Break { value: None, target: Some(inner_loop) }.encode();
        } else {
            self.parse_error();
        }
        // `match IntoIterator::into_iter(HEAD) { mut iter => loop { .. } }`
        let into_iter = self.lang_call(LangItem::IntoIterIntoIter, &[head], head_r);
        let arms = self.arms(&[Arm { pat: iter, guard: None, body: inner_loop }], r);
        let outer = self.put_expr(Expr::Match { scrutinee: into_iter, arms, source: MatchSource::ForLoop }, r);
        ForParts { outer, inner_loop }
    }

    /// `while COND BODY`: `loop { if COND BODY else { break } }`. Returns the loop.
    pub(crate) fn while_loop(&mut self, cond: ExprId, body: ExprId, cost: LoopCost, r: Range) -> ExprId {
        let break_ = self.put_expr(Expr::Break { value: None, target: None }, r);
        let stmt = self.put_stmt(Stmt::Expr { expr: break_, semi: false });
        let else_ = self.block_of(&[stmt], None, BlockKind::Plain, r);
        let if_ = self.put_expr(Expr::If { cond, then: body, else_: Some(else_) }, r);
        let block = self.block_of(&[], Some(if_), BlockKind::Plain, r);
        let lp = self.put_expr(Expr::Loop { body: block, source: LoopSource::While, cost }, r);
        if let Some(slot) = self.out.buffers.0.exprs.get_mut(break_.ix()) {
            *slot = Expr::Break { value: None, target: Some(lp) }.encode();
        } else {
            self.parse_error();
        }
        lp
    }

    /// A `try` block's tail: `Try::from_output(TAIL)`, `Try::from_output(())` with none.
    pub(crate) fn try_block_tail(&mut self, tail: Option<ExprId>, r: Range) -> ExprId {
        let value = match tail {
            Some(t) => t,
            None => self.put_expr(Expr::Tuple { elems: List { start: 0, len: 0 } }, r),
        };
        self.lang_call(LangItem::TryTraitFromOutput, &[value], r)
    }

    /// `EXPR?`.
    pub(crate) fn try_op(&mut self, e: ExprId, r: Range) -> ExprId {
        let branch = self.lang_call(LangItem::TryTraitBranch, &[e], r);
        // `ControlFlow::Break(residual) => return FromResidual::from_residual(residual)`
        let residual = self.hygienic_bind("residual", false, r);
        let break_pat = self.lang_variant_pat(LangItem::ControlFlowBreak, &[residual], r);
        let residual_ref = self.hygienic_local(residual, r);
        let from = self.lang_call(LangItem::TryTraitFromResidual, &[residual_ref], r);
        let leave = match self.try_entry() {
            Some(entry) => {
                let b = self.put_expr(Expr::Break { value: Some(from), target: None }, r);
                self.add_jump(entry, b);
                b
            }
            None => self.put_expr(Expr::Return { value: Some(from) }, r),
        };
        // `ControlFlow::Continue(val) => val`
        let val = self.hygienic_bind("val", false, r);
        let continue_pat = self.lang_variant_pat(LangItem::ControlFlowContinue, &[val], r);
        let val_ref = self.hygienic_local(val, r);
        let arms = self.arms(
            &[Arm { pat: break_pat, guard: None, body: leave }, Arm { pat: continue_pat, guard: None, body: val_ref }],
            r,
        );
        self.put_expr(Expr::Match { scrutinee: branch, arms, source: MatchSource::Try }, r)
    }

    /// A range expression, by which ends it has.
    pub(crate) fn range_expr(&mut self, lo: Option<ExprId>, hi: Option<ExprId>, inclusive: bool, r: Range) -> ExprId {
        let lang = match (lo, hi, inclusive) {
            (None, None, false) => LangItem::RangeFull,
            (Some(_), None, false) => LangItem::RangeFrom,
            (None, Some(_), false) => LangItem::RangeTo,
            (Some(_), Some(_), false) => LangItem::Range,
            (None, Some(_), true) => LangItem::RangeToInclusive,
            (Some(lo), Some(hi), true) => return self.lang_call(LangItem::RangeInclusiveNew, &[lo, hi], r),
            (start, None, true) => {
                // E0586; rustc goes on with the half-open range, and so does the lowering.
                self.diag(DiagKind::InclusiveRangeNoEnd, r);
                if start.is_some() { LangItem::RangeFrom } else { LangItem::RangeFull }
            }
        };
        let path = self.lang_path(lang, r);
        let start = idx(self.out.buffers.0.rows.len());
        for (field, e) in [("start", lo), ("end", hi)] {
            if let Some(e) = e {
                let er = self.out.buffers.0.expr_ranges.get(e.ix()).copied().unwrap_or(r);
                let init = FieldInit { name: self.synth_name(field, er), expr: e, shorthand: false };
                self.put_row(init.encode(), r);
            }
        }
        let n = usize::from(lo.is_some()) + usize::from(hi.is_some());
        self.put_expr(Expr::Struct { path, fields: List { start, len: idx(n) }, base: StructBase::None }, r)
    }

    /// `EXPR.await`.
    ///
    /// One node: what it means (`IntoFuture::into_future`, then polling at a suspension point)
    /// is the checker's to type and the code builder's to make into a state machine; spelling
    /// rustc's poll loop here would make every later stage read it back out.
    pub(crate) fn await_op(&mut self, e: ExprId, r: Range) -> ExprId {
        if !self.in_async() {
            // E0728.
            self.diag(DiagKind::AwaitOutsideAsync, r);
            return e;
        }
        self.put_expr(Expr::Await(e), r)
    }

    /// `EXPR.do`: one-shot lexical algebraic effect suspension (`docs/plan/design/sans-io-machines.md`).
        ///
    /// Unlike `.await`, `.do` is legal in any function body without `async`; typeck proves
    /// `T: Request` and projects `<T as Request>::Answer`.
    pub(crate) fn do_op(&mut self, e: ExprId, r: Range) -> ExprId {
        self.put_expr(Expr::Do(e), r)
    }

    /// `defer { body }`: lexical scope-exit cleanup block (`docs/plan/design/sans-io-machines.md`).
    pub(crate) fn defer_op(&mut self, body: ExprId, r: Range) -> ExprId {
        self.put_expr(Expr::Defer(body), r)
    }

    /// Kotlin Elvis null-coalescing `LHS ?: RHS`:
    /// `match LHS { Option::Some(__v) => __v, Option::None => RHS }`.
    ///
    /// `RHS` sits inside the `None` arm so it is evaluated lazily only when `LHS` is `None`.
    pub(crate) fn elvis_op(&mut self, lhs: ExprId, rhs: ExprId, r: Range) -> Expr {
        let val = self.hygienic_bind("val", false, r);
        let some_pat = self.lang_variant_pat(LangItem::OptionSome, &[val], r);
        let val_ref = self.hygienic_local(val, r);
        let none_pat = self.lang_variant_pat(LangItem::OptionNone, &[], r);
        let arms = self.arms(
            &[
                Arm { pat: some_pat, guard: None, body: val_ref },
                Arm { pat: none_pat, guard: None, body: rhs },
            ],
            r,
        );
        Expr::Match { scrutinee: lhs, arms, source: MatchSource::Elvis }
    }

    /// A stage consumes its outer call. Only a bare argument of that call can
    /// select the insertion point. In particular, parentheses are real nodes.
    pub(crate) fn pipe_op(&mut self, lhs: ExprId, rhs: ExprId, r: Range) -> Expr {
        let result = with alloc = self.scratch_allocator() { self.pipe_op_in(lhs, rhs, r) };
        match result {
            Ok(expr) => expr,
            Err(BadRow { .. }) => {
                self.parse_error();
                Expr::Missing
            }
        }
    }

    fn pipe_op_in(&mut self, lhs: ExprId, rhs: ExprId, r: Range) -> Result<Expr, BadRow> using alloc: Alloc<'_> {
        let view = self.out.view(self.text());
        let stage = view.expr(rhs)?;
        let mut method = None;
        let (target, args) = if let Expr::Call { callee, args } = stage {
            (callee, args)
        } else if let Expr::MethodCall { row, scope } = stage {
            let call = MethodCall::decode(view.row(row)?)?;
            method = Some((call, scope));
            (call.receiver, call.args)
        } else {
            (rhs, List::EMPTY)
        };

        // With no placeholder, even an effectful argument follows the inserted value.
        let pure = |e: Expr| matches!(e, Expr::Lit(_) | Expr::Local { .. } | Expr::Path(_));
        // The left side may change a local or mutable static read by a preceding operand.
        let lhs_effect = !pure(view.expr(lhs)?);
        let needs_hoist = |e: Expr| !pure(e) || (lhs_effect && matches!(e, Expr::Local { .. } | Expr::Path(_)));
        let target_expr = view.expr(target)?;
        let mut hoist = needs_hoist(target_expr);
        let mut walk = !pure(target_expr);
        let mut earlier_effect = false;
        let mut hole = None;
        for (index, &id) in view.ids(args)?.iter().enumerate() {
            let arg = view.expr(ExprId(id))?;
            if hole.is_none() && matches!(arg, Expr::Underscore) {
                hole = Some((index, ExprId(id)));
                hoist |= earlier_effect;
            } else {
                earlier_effect |= needs_hoist(arg);
                walk |= !pure(arg);
            }
        }

        // The walk reports every other underscore (including additional direct
        // arguments). Collect before mutating the columns borrowed by the view.
        let mut invalid = crate::scratch::vector::<ExprId>(alloc);
        if walk {
            Self::find_nested_underscores(&view, rhs, hole.map(|(_, id)| id), &mut invalid)?;
        }
        let lhs_r = view.expr_range(lhs)?.raw();
        let labels = if hole.is_none() { view.call_arg_labels(args) } else { List::EMPTY };
        let bad_expr = BadRow { column: "pipe expressions", tag: u16::MAX };
        let bad_ids = BadRow { column: "pipe arguments", tag: u16::MAX };
        if matches!(stage, Expr::Call { .. } | Expr::MethodCall { .. }) {
            *self.out.buffers.0.exprs.get_mut(rhs.ix()).ok_or(bad_expr)? = Expr::Missing.encode();
        }
        if let Some((_, id)) = hole {
            *self.out.buffers.0.exprs.get_mut(id.ix()).ok_or(bad_expr)? = Expr::Missing.encode();
        }
        for &id in invalid.iter() {
            let at = *self.out.buffers.0.expr_ranges.get(id.ix()).ok_or(bad_expr)?;
            self.diag(DiagKind::Syntax, at);
            *self.out.buffers.0.exprs.get_mut(id.ix()).ok_or(bad_expr)? = Expr::Missing.encode();
        }
        if !invalid.is_empty() {
            return Ok(Expr::Missing);
        }

        // Reserve the index space for both the rebuilt argument list and the
        // optional one-statement block. Substitution reuses the existing list.
        let start = idx(self.out.buffers.0.ids.len());
        let added = if hole.is_some() { 0 } else { args.len.checked_add(1).ok_or(bad_ids)? };
        start.checked_add(added).and_then(|n| n.checked_add(u32::from(hoist))).ok_or(bad_ids)?;

        // The local must precede the rebuilt call in post-order. Its binding
        // never enters the source scope, so no written name can capture it.
        let (input, binding) = if hoist {
            let pat = self.hygienic_bind("pipe", false, lhs_r);
            let stmt = self.put_stmt(Stmt::Let { pat, ty: None, init: Some(lhs), else_: None });
            (self.hygienic_local(pat, lhs_r), Some(stmt))
        } else {
            (lhs, None)
        };
        let args = if let Some((index, _)) = hole {
            // The consumed call owned this list exclusively. Labels keep their indices.
            let ids = self.out.buffers.0.ids.get_mut(args.range()).ok_or(bad_ids)?;
            *ids.get_mut(index).ok_or(bad_ids)? = input.0;
            args
        } else {
            with alloc = self.allocator() {
                self.out.buffers.0.ids.push(input.0);
                for i in args.range() {
                    let id = *self.out.buffers.0.ids.get(i).ok_or(bad_ids)?;
                    self.out.buffers.0.ids.push(id);
                }
            }
            // Prepending creates a fresh list after all existing argument lists.
            // Copy the written label spans, shifting only their argument indices.
            if labels.len != 0 {
                let bad_labels = BadRow { column: "pipe argument labels", tag: u16::MAX };
                let first = idx(self.out.buffers.0.rows.len());
                first.checked_add(labels.len).ok_or(bad_labels)?;
                for i in labels.range() {
                    let mut label = CallArgLabel::decode(*self.out.buffers.0.rows.get(i).ok_or(bad_labels)?)?;
                    let range = *self.out.buffers.0.row_ranges.get(i).ok_or(bad_labels)?;
                    label.arg_index = label.arg_index.checked_add(1).ok_or(bad_labels)?;
                    self.put_row(label.encode(), range);
                }
                let shifted = List { start: first, len: labels.len };
                with alloc = self.allocator() { self.out.buffers.0.call_arg_labels.push((start, shifted)) };
            }
            List { start, len: added }
        };
        let call = if let Some((mut call, scope)) = method {
            call.args = args;
            Expr::MethodCall { row: self.put_row(call.encode(), r), scope }
        } else {
            Expr::Call { callee: target, args }
        };
        let Some(stmt) = binding else { return Ok(call) };
        let tail = self.put_expr(call, r);
        let stmts = self.put_ids_of(&[stmt.0]);
        Ok(Expr::Block { stmts, tail: Some(tail), scope: self.scope(), kind: BlockKind::Plain })
    }

    /// Follow expression children only. Jump targets point back into the tree,
    /// patterns have their own wildcard, and assignment places and assembly
    /// outputs have independent meanings for `_`. Bound total enqueues, not
    /// just stack depth, so malformed edges cannot keep the walk alive.
    fn find_nested_underscores(
        view: &crate::body::view::ZirBodyView<'_>,
        rhs: ExprId,
        allowed: Option<ExprId>,
        invalid: &mut Vec<ExprId>,
    ) -> Result<(), BadRow> using alloc: Alloc<'_> {
        let limit = view.exprs.len();
        let bad = BadRow { column: "pipe expression tree", tag: u16::MAX };
        // Only a whole place can discard a value. Index expressions and
        // dereference operands inside a place still need the ordinary walk.
        let discard = |mut place: ExprId| -> Result<bool, BadRow> {
            let mut expr = view.expr(place)?;
            while let Expr::Paren(inner) = expr {
                if inner.0 >= place.0 {
                    return Err(bad);
                }
                place = inner;
                expr = view.expr(place)?;
            }
            Ok(matches!(expr, Expr::Underscore))
        };
        let mut work = crate::scratch::vector::<ExprId>(alloc);
        work.push(rhs);
        let mut next = 0usize;
        while let Some(&id) = work.get(next) {
            next = next.checked_add(1).ok_or(bad)?;
            let mut push = |child: ExprId| -> Result<(), BadRow> {
                if work.len() >= limit {
                    return Err(bad);
                }
                with alloc = alloc { work.push(child) };
                Ok(())
            };
            let mut children = List::EMPTY;
            let mut initializers = List::EMPTY;
            let mut spread = StructBase::None;
            match view.expr(id)? {
                Expr::Missing | Expr::Lit(_) | Expr::Local { .. } | Expr::Path(_)
                | Expr::Continue { .. } | Expr::MacroCall { .. }
                | Expr::OffsetOf { .. } => {}
                Expr::Assign { lhs, rhs } => {
                    if !discard(lhs)? {
                        push(lhs)?;
                    }
                    push(rhs)?;
                }
                Expr::Asm { row } => {
                    let asm = view.asm_form(view.row(row)?)?;
                    for &raw in view.rows(asm.operands)? {
                        let op = view.asm_operand(raw)?;
                        if !matches!(op.kind, AsmKind::Out | AsmKind::LateOut) || !discard(op.expr)? {
                            push(op.expr)?;
                        }
                        if let Some(output) = op.out_expr {
                            if !discard(output)? {
                                push(output)?;
                            }
                        }
                    }
                }
                Expr::Underscore => {
                    if Some(id) != allowed {
                        invalid.push(id);
                    }
                }
                Expr::Paren(e) | Expr::Await(e) | Expr::Do(e) | Expr::Defer(e)
                | Expr::Let { init: e, .. } | Expr::Loop { body: e, .. }
                | Expr::Become { value: e }
                | Expr::Field { base: e, .. } | Expr::TupleField { base: e, .. }
                | Expr::Unary { operand: e, .. } | Expr::Ref { operand: e, .. }
                | Expr::OutRef { operand: e } | Expr::Cast { operand: e, .. } => push(e)?,
                Expr::Break { value, .. } | Expr::Return { value } | Expr::Yield { value } => {
                    if let Some(e) = value {
                        push(e)?;
                    }
                }
                Expr::Binary { lhs, rhs, .. } | Expr::AssignOp { lhs, rhs, .. }
                | Expr::Index { base: lhs, index: rhs } | Expr::Repeat { elem: lhs, len: rhs }
                | Expr::ReflectedField { base: lhs, field: rhs }
                | Expr::InlineFor { iter: lhs, body: rhs, .. } => {
                    push(lhs)?;
                    push(rhs)?;
                }
                Expr::Block { stmts, tail, .. } => {
                    for &stmt in view.ids(stmts)? {
                        match view.stmt(StmtId(stmt))? {
                            Stmt::Expr { expr, .. } => push(expr)?,
                            Stmt::Let { init, else_, .. } => {
                                if let Some(e) = init {
                                    push(e)?;
                                }
                                if let Some(e) = else_ {
                                    push(e)?;
                                }
                            }
                            Stmt::Item { .. } => {}
                        }
                    }
                    if let Some(e) = tail {
                        push(e)?;
                    }
                }
                Expr::If { cond, then, else_ } => {
                    push(cond)?;
                    push(then)?;
                    if let Some(e) = else_ {
                        push(e)?;
                    }
                }
                Expr::Match { scrutinee, arms, .. } => {
                    push(scrutinee)?;
                    for &row in view.rows(arms)? {
                        let arm = Arm::decode(row)?;
                        if let Some(guard) = arm.guard {
                            push(guard)?;
                        }
                        push(arm.body)?;
                    }
                }
                Expr::Call { callee, args } => {
                    push(callee)?;
                    children = args;
                }
                Expr::MethodCall { row, .. } => {
                    let call = MethodCall::decode(view.row(row)?)?;
                    push(call.receiver)?;
                    children = call.args;
                }
                Expr::Tuple { elems } | Expr::Array { elems } => children = elems,
                Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                    initializers = fields;
                    spread = base;
                }
                Expr::InferredVariant { fields, base, .. } => {
                    initializers = fields.unwrap_or(List::EMPTY);
                    spread = base;
                }
                Expr::Closure { row } => push(Closure::decode(view.row(row)?)?.body)?,
                Expr::FormatArgs { row } => {
                    let format = view.format_args(view.row(row)?)?;
                    for &arg in view.rows(format.args)? {
                        push(FmtArg::decode(arg)?.expr)?;
                    }
                }
            }
            for &field in view.rows(initializers)? {
                push(FieldInit::decode(field)?.expr)?;
            }
            match spread {
                StructBase::None | StructBase::Defaults => {}
                StructBase::Expr(base) => push(base)?,
                StructBase::Spreads(bases) => children = bases,
            }
            for &child in view.ids(children)? {
                push(ExprId(child))?;
            }
        }
        Ok(())
    }

    /// Arms a Zig-style `errdefer <body_or_expr>`:
    /// emits `let mut __errdefer_armed = true;` and `defer { if __errdefer_armed { <body_or_expr> } }`.
    pub(crate) fn errdefer_arm(
        &mut self,
        body: ExprId,
        is_block: bool,
        r: Range,
    ) -> (PatId, StmtId, StmtId) {
        let armed_pat = self.hygienic_bind("errdefer_armed", true, r);
        let true_lit = self.put_expr(Expr::Lit(Lit::Bool(true)), r);
        let init_stmt = self.put_stmt(Stmt::Let {
            pat: armed_pat,
            ty: None,
            init: Some(true_lit),
            else_: None,
        });
        let then_block = if is_block {
            body
        } else {
            let s = self.put_stmt(Stmt::Expr { expr: body, semi: true });
            self.block_of(&[s], None, BlockKind::Plain, r)
        };
        let armed_ref = self.hygienic_local(armed_pat, r);
        let guarded = self.put_expr(Expr::If { cond: armed_ref, then: then_block, else_: None }, r);
        let defer_expr = self.defer_op(guarded, r);
        let defer_stmt = self.put_stmt(Stmt::Expr { expr: defer_expr, semi: true });
        (armed_pat, init_stmt, defer_stmt)
    }

    /// Appends `__errdefer_armed = false;` statements for every `flag` in `flags`.
    pub(crate) fn errdefer_disarm_stmts(
        &mut self,
        flags: &[PatId],
        r: Range,
        out: &mut Vec<u32>,
    ) using alloc: Alloc<'_> {
        for &flag in flags {
            let lhs = self.hygienic_local(flag, r);
            let rhs = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
            let assign = self.put_expr(Expr::Assign { lhs, rhs }, r);
            let stmt = self.put_stmt(Stmt::Expr { expr: assign, semi: true });
            out.push(stmt.0);
        }
    }

    /// Wraps an explicit `return [val]` when one or more `errdefer` flags are active:
    /// - `return` (unit): disarms all active flags and returns `()`.
    /// - `return val`: inspects `Try::branch(val)` — disarms all active flags on `Continue(ok)`
    ///   and leaves them armed on `Break(residual)` so `errdefer` runs on `Err`/`None` returns
    ///   and is skipped on `Ok`/`Some` returns.
    pub(crate) fn errdefer_wrap_return(
        &mut self,
        val: Option<ExprId>,
        flags: &[PatId],
        r: Range,
    ) -> Expr {
        let Some(val) = val else {
            let start = idx(self.out.buffers.0.ids.len());
            for &flag in flags {
                let lhs = self.hygienic_local(flag, r);
                let rhs = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
                let assign = self.put_expr(Expr::Assign { lhs, rhs }, r);
                let stmt = self.put_stmt(Stmt::Expr { expr: assign, semi: true });
                with alloc = self.allocator() { self.out.buffers.0.ids.push(stmt.0) };
            }
            let ret = self.put_expr(Expr::Return { value: None }, r);
            return Expr::Block {
                stmts: List { start, len: idx(flags.len()) },
                tail: Some(ret),
                scope: self.scope(),
                kind: BlockKind::Plain,
            };
        };
        // Bind `val` to a hygienic local and constrain it against the enclosing return type via
        // a dead `if false { return __errdefer_ret; }` so bidirectional inference (`Ok(1)`,
        // `Ok(vec![])`, `Err(e.into())`, `Box<dyn Error>`) never loses the expected return type
        // when branching through `Try::branch`.
        let ret_pat = self.hygienic_bind("errdefer_ret", false, r);
        let bind_stmt = self.put_stmt(Stmt::Let {
            pat: ret_pat,
            ty: None,
            init: Some(val),
            else_: None,
        });
        let false_lit = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
        let ret_constrain_ref = self.hygienic_local(ret_pat, r);
        let dead_ret = self.put_expr(Expr::Return { value: Some(ret_constrain_ref) }, r);
        let dead_then = self.block_of(&[], Some(dead_ret), BlockKind::Plain, r);
        let constrain_if = self.put_expr(Expr::If { cond: false_lit, then: dead_then, else_: None }, r);
        let constrain_stmt = self.put_stmt(Stmt::Expr { expr: constrain_if, semi: true });

        let ret_branch_ref = self.hygienic_local(ret_pat, r);
        let branch = self.lang_call(LangItem::TryTraitBranch, &[ret_branch_ref], r);
        // `ControlFlow::Continue(ok) => { flag0 = false; ...; return Try::from_output(ok) }`
        let ok_pat = self.hygienic_bind("ok", false, r);
        let cont_pat = self.lang_variant_pat(LangItem::ControlFlowContinue, &[ok_pat], r);
        let disarm_start = idx(self.out.buffers.0.ids.len());
        for &flag in flags {
            let lhs = self.hygienic_local(flag, r);
            let rhs = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
            let assign = self.put_expr(Expr::Assign { lhs, rhs }, r);
            let stmt = self.put_stmt(Stmt::Expr { expr: assign, semi: true });
            with alloc = self.allocator() { self.out.buffers.0.ids.push(stmt.0) };
        }
        let ok_ref = self.hygienic_local(ok_pat, r);
        let from_ok = self.lang_call(LangItem::TryTraitFromOutput, &[ok_ref], r);
        let ret_ok = self.put_expr(Expr::Return { value: Some(from_ok) }, r);
        let cont_body = self.put_expr(
            Expr::Block {
                stmts: List { start: disarm_start, len: idx(flags.len()) },
                tail: Some(ret_ok),
                scope: self.scope(),
                kind: BlockKind::Plain,
            },
            r,
        );
        // `ControlFlow::Break(residual) => return FromResidual::from_residual(residual)`
        let res_pat = self.hygienic_bind("residual", false, r);
        let break_pat = self.lang_variant_pat(LangItem::ControlFlowBreak, &[res_pat], r);
        let res_ref = self.hygienic_local(res_pat, r);
        let from_res = self.lang_call(LangItem::TryTraitFromResidual, &[res_ref], r);
        let ret_err = self.put_expr(Expr::Return { value: Some(from_res) }, r);
        let arms = self.arms(
            &[
                Arm { pat: cont_pat, guard: None, body: cont_body },
                Arm { pat: break_pat, guard: None, body: ret_err },
            ],
            r,
        );
        let matched = self.put_expr(Expr::Match { scrutinee: branch, arms, source: MatchSource::Try }, r);
        let outer_start = idx(self.out.buffers.0.ids.len());
        with alloc = self.allocator() {
            self.out.buffers.0.ids.push(bind_stmt.0);
            self.out.buffers.0.ids.push(constrain_stmt.0);
        }
        Expr::Block {
            stmts: List { start: outer_start, len: 2 },
            tail: Some(matched),
            scope: self.scope(),
            kind: BlockKind::Plain,
        }
    }

    /// Wraps a block's tail expression when `flags` were armed in that block:
    /// - On the function/closure root block (`is_fn_root`): binds `tail`, constrains it against
    ///   the return type via dead `if false { return __errdefer_ret; }`, and branches on
    ///   `Try::branch` so `Ok`/`Some` disarms `flags` and `Err`/`None` leaves `flags` armed.
    /// - On a non-root block (or `try { ... }` block): evaluates `tail` FIRST (while `flags` stay
    ///   armed in case `tail` exits via `?`), then disarms `flags`, then yields the value.
    pub(crate) fn errdefer_wrap_tail(
        &mut self,
        tail: ExprId,
        flags: &[PatId],
        is_fn_root: bool,
        r: Range,
    ) -> ExprId {
        if is_fn_root {
            let ret_pat = self.hygienic_bind("errdefer_ret", false, r);
            let bind_stmt = self.put_stmt(Stmt::Let {
                pat: ret_pat,
                ty: None,
                init: Some(tail),
                else_: None,
            });
            let false_lit = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
            let ret_constrain_ref = self.hygienic_local(ret_pat, r);
            let dead_ret = self.put_expr(Expr::Return { value: Some(ret_constrain_ref) }, r);
            let dead_then = self.block_of(&[], Some(dead_ret), BlockKind::Plain, r);
            let constrain_if = self.put_expr(Expr::If { cond: false_lit, then: dead_then, else_: None }, r);
            let constrain_stmt = self.put_stmt(Stmt::Expr { expr: constrain_if, semi: true });

            let ret_branch_ref = self.hygienic_local(ret_pat, r);
            let branch = self.lang_call(LangItem::TryTraitBranch, &[ret_branch_ref], r);
            let ok_pat = self.hygienic_bind("ok", false, r);
            let cont_pat = self.lang_variant_pat(LangItem::ControlFlowContinue, &[ok_pat], r);
            let disarm_start = idx(self.out.buffers.0.ids.len());
            for &flag in flags {
                let lhs = self.hygienic_local(flag, r);
                let rhs = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
                let assign = self.put_expr(Expr::Assign { lhs, rhs }, r);
                let stmt = self.put_stmt(Stmt::Expr { expr: assign, semi: true });
                with alloc = self.allocator() { self.out.buffers.0.ids.push(stmt.0) };
            }
            let ok_ref = self.hygienic_local(ok_pat, r);
            let from_ok = self.lang_call(LangItem::TryTraitFromOutput, &[ok_ref], r);
            let cont_body = self.put_expr(
                Expr::Block {
                    stmts: List { start: disarm_start, len: idx(flags.len()) },
                    tail: Some(from_ok),
                    scope: self.scope(),
                    kind: BlockKind::Plain,
                },
                r,
            );
            let res_pat = self.hygienic_bind("residual", false, r);
            let break_pat = self.lang_variant_pat(LangItem::ControlFlowBreak, &[res_pat], r);
            let res_ref = self.hygienic_local(res_pat, r);
            let from_res = self.lang_call(LangItem::TryTraitFromResidual, &[res_ref], r);
            let arms = self.arms(
                &[
                    Arm { pat: cont_pat, guard: None, body: cont_body },
                    Arm { pat: break_pat, guard: None, body: from_res },
                ],
                r,
            );
            let matched = self.put_expr(Expr::Match { scrutinee: branch, arms, source: MatchSource::Try }, r);
            self.block_of(&[bind_stmt, constrain_stmt], Some(matched), BlockKind::Plain, r)
        } else {
            let val_pat = self.hygienic_bind("val", false, r);
            let bind_stmt = self.put_stmt(Stmt::Let {
                pat: val_pat,
                ty: None,
                init: Some(tail),
                else_: None,
            });
            let start = idx(self.out.buffers.0.ids.len());
            with alloc = self.allocator() { self.out.buffers.0.ids.push(bind_stmt.0) };
            for &flag in flags {
                let lhs = self.hygienic_local(flag, r);
                let rhs = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
                let assign = self.put_expr(Expr::Assign { lhs, rhs }, r);
                let stmt = self.put_stmt(Stmt::Expr { expr: assign, semi: true });
                with alloc = self.allocator() { self.out.buffers.0.ids.push(stmt.0) };
            }
            let val_ref = self.hygienic_local(val_pat, r);
            self.put_expr(
                Expr::Block {
                    stmts: List { start, len: idx(flags.len().saturating_add(1)) },
                    tail: Some(val_ref),
                    scope: self.scope(),
                    kind: BlockKind::Plain,
                },
                r,
            )
        }
    }

    /// Wraps a `break [val]` or `continue` that exits scopes owning `flags`:
    /// evaluates any `val` first (while `flags` stay armed in case `val` fails via `?`),
    /// disarms `flags`, and emits the jump expression (returning `(outer_expr, jump_expr)` so
    /// the caller registers `jump_expr` on the target entry).
    pub(crate) fn errdefer_wrap_jump(
        &mut self,
        want_loop: bool,
        value: Option<ExprId>,
        flags: &[PatId],
        r: Range,
    ) -> (ExprId, ExprId) {
        if let (false, Some(val)) = (want_loop, value) {
            let val_pat = self.hygienic_bind("val", false, r);
            let bind_stmt = self.put_stmt(Stmt::Let {
                pat: val_pat,
                ty: None,
                init: Some(val),
                else_: None,
            });
            let start = idx(self.out.buffers.0.ids.len());
            with alloc = self.allocator() { self.out.buffers.0.ids.push(bind_stmt.0) };
            for &flag in flags {
                let lhs = self.hygienic_local(flag, r);
                let rhs = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
                let assign = self.put_expr(Expr::Assign { lhs, rhs }, r);
                let stmt = self.put_stmt(Stmt::Expr { expr: assign, semi: true });
                with alloc = self.allocator() { self.out.buffers.0.ids.push(stmt.0) };
            }
            let val_ref = self.hygienic_local(val_pat, r);
            let jump = self.put_expr(Expr::Break { value: Some(val_ref), target: None }, r);
            let outer = self.put_expr(
                Expr::Block {
                    stmts: List { start, len: idx(flags.len().saturating_add(1)) },
                    tail: Some(jump),
                    scope: self.scope(),
                    kind: BlockKind::Plain,
                },
                r,
            );
            (outer, jump)
        } else {
            let start = idx(self.out.buffers.0.ids.len());
            for &flag in flags {
                let lhs = self.hygienic_local(flag, r);
                let rhs = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
                let assign = self.put_expr(Expr::Assign { lhs, rhs }, r);
                let stmt = self.put_stmt(Stmt::Expr { expr: assign, semi: true });
                with alloc = self.allocator() { self.out.buffers.0.ids.push(stmt.0) };
            }
            let jump = if want_loop {
                self.put_expr(Expr::Continue { target: None }, r)
            } else {
                self.put_expr(Expr::Break { value: None, target: None }, r)
            };
            let outer = self.put_expr(
                Expr::Block {
                    stmts: List { start, len: idx(flags.len()) },
                    tail: Some(jump),
                    scope: self.scope(),
                    kind: BlockKind::Plain,
                },
                r,
            );
            (outer, jump)
        }
    }

    /// An async or generator function's parameters (`pats`, the written patterns) become the coroutine's
    /// moved arguments. Returns the body's root and the fn's parameter patterns, in `ids`.
    pub(crate) fn coroutine_fn(&mut self, kind: CoroutineKind, pats: &[u32], body: ExprId, r: Range) -> (ExprId, List) {
        with alloc = self.scratch_allocator() { self.coroutine_fn_in(kind, pats, body, r) }
    }

    fn coroutine_fn_in(&mut self, kind: CoroutineKind, pats: &[u32], body: ExprId, r: Range) -> (ExprId, List) using alloc: Alloc<'_> {
        let mut stmts = crate::scratch::vector::<StmtId>(alloc);
        let mut params = crate::scratch::vector::<u32>(alloc);
        for (n, &orig) in pats.iter().enumerate() {
            let Some(orig) = unopt(orig).map(PatId) else {
                params.push(NONE);
                continue;
            };
            let (Some(&pr), Some(&row)) = (
                self.out.buffers.0.pat_ranges.get(orig.ix()), self.out.buffers.0.pats.get(orig.ix()),
            ) else {
                self.parse_error();
                params.push(NONE);
                continue;
            };
            let pat = Pat::decode(row);
            let simple = if let Ok(Pat::Bind { ann: BindAnn { by_ref: None, .. }, name, sub: None, .. }) = pat {
                Some(name)
            } else {
                None
            };
            match simple {
                // `x: T` => `x: T`, then `let x = x;`, the written pattern kept.
                Some(name) => {
                    let ann = BindAnn { by_ref: None, mutable: false };
                    let param = self.put_pat(Pat::Bind { ann, name, sub: None, shadows: None, ty: None }, pr);
                    let init = self.hygienic_local(param, pr);
                    stmts.push(self.put_stmt(Stmt::Let { pat: orig, ty: None, init: Some(init), else_: None }));
                    params.push(param.0);
                }
                // `PAT: T` => `__argN: T`, then `let mut __argN = __argN; let PAT = __argN;`.
                None => {
                    let mut text = crate::scratch::string(self.scratch_allocator());
                    if core::fmt::Write::write_fmt(&mut text, format_args!("__arg{n}")).is_err() {
                        self.parse_error();
                        params.push(NONE);
                        continue;
                    }
                    let param = self.hygienic_bind(text.as_str(), false, pr);
                    let moved = self.hygienic_bind(text.as_str(), true, pr);
                    let init = self.hygienic_local(param, pr);
                    stmts.push(self.put_stmt(Stmt::Let { pat: moved, ty: None, init: Some(init), else_: None }));
                    let init = self.hygienic_local(moved, pr);
                    stmts.push(self.put_stmt(Stmt::Let { pat: orig, ty: None, init: Some(init), else_: None }));
                    params.push(param.0);
                }
            }
        }
        // The Reference, "Async functions": "async fn example<'a>(x: &'a str) -> usize { .. } is
        // roughly equivalent to: fn example<'a>(x: &'a str) -> impl Future<Output = usize> + 'a
        // { async move { .. } }". The root is that `async move` block (the same node a written
        // one lowers to: `Machine::block`), holding the parameters' `let`s and the written body.
        // Generator functions use the corresponding move block. The head keeps the
        // written modifiers and return type.
        let inner = self.block_of(&stmts, Some(body), BlockKind::Plain, r);
        let c = Closure {
            params: List { start: 0, len: 0 },
            ret: None,
            effects: None,
            body: inner,
            kind,
            source: CoroutineSource::Block,
            capture_by_value: true,
            konst: false,
            immovable: false,
        };
        let row = self.put_row(c.encode(), r);
        let root = self.put_expr(Expr::Closure { row }, r);
        let params = self.put_ids_of(&params);
        (root, params)
    }

    /// `ASSIGNEE = rhs` where the assignee is a tuple, a slice, a tuple struct or a struct:
    /// `{ let PAT = rhs; place_1 = __lhs; .. }` (the Reference, "Destructuring assignments"),
    /// each place of the assignee replaced in `PAT` by a fresh binding, `_` by `_` and `..` by
    /// `..`, the assignments in the order the places are written. The left side's nodes are
    /// walked breadth first (a node's children consecutive), the patterns made from the last
    /// node back, so every pattern is written after its children.
    pub(crate) fn destructuring_assign(&mut self, lhs: ExprId, rhs: ExprId) -> Expr {
        let result = with alloc = self.scratch_allocator() { self.destructuring_assign_in(lhs, rhs) };
        match result {
            Some(expr) => expr,
            None => {
                self.parse_error();
                Expr::Missing
            }
        }
    }

    fn destructuring_assign_in(&mut self, lhs: ExprId, rhs: ExprId) -> Option<Expr> using alloc: Alloc<'_> {
        let mut nodes = crate::scratch::vector::<Assignee>(alloc);
        nodes.push(self.assignee(lhs, Within::Other)?);
        let mut i = 0;
        while i < nodes.len() {
            let n = *nodes.get(i)?;
            let within = match n.shape {
                Shape::Tuple | Shape::Slice | Shape::TupleStruct(_) => Within::Seq,
                Shape::Place | Shape::Rest | Shape::Wild | Shape::Struct { .. } => Within::Other,
            };
            let first = u32::try_from(nodes.len()).ok()?;
            // A written assignee is a tree, with at most one visit per expression.
            if usize::try_from(first.checked_add(n.src.len)?).ok()? > self.out.buffers.0.exprs.len() {
                return None;
            }
            for k in 0..n.src.len {
                let at = usize::try_from(n.src.start.checked_add(k)?).ok()?;
                let kid = match n.shape {
                    // The struct expression's field rows (`put_rows(f, ROW_FIELD_INIT)`): one that
                    // does not read back is a bug of the lowering, never a field skipped.
                    Shape::Struct { .. } => FieldInit::decode(*self.out.buffers.0.rows.get(at)?).ok()?.expr,
                    Shape::Place | Shape::Rest | Shape::Wild | Shape::Tuple | Shape::Slice
                    | Shape::TupleStruct(_) => ExprId(*self.out.buffers.0.ids.get(at)?),
                };
                let mut a = self.assignee(kid, within)?;
                a.index = k;
                nodes.push(a);
            }
            let node = nodes.get_mut(i)?;
            node.first = first;
            node.kids = n.src.len;
            i += 1;
        }
        let mut pats = crate::scratch::vector::<PatId>(alloc);
        pats.resize(nodes.len(), PatId(0));
        let mut kids = crate::scratch::vector::<u32>(alloc);
        for i in (0..nodes.len()).rev() {
            let n = *nodes.get(i)?;
            let er = *self.out.buffers.0.expr_ranges.get(n.expr.ix())?;
            let first = usize::try_from(n.first).ok()?;
            let end = usize::try_from(n.first.checked_add(n.kids)?).ok()?;
            let below = nodes.get(first..end)?;
            let below_pats = pats.get(first..end)?;
            kids.clear();
            let mut rest = None;
            for (k, p) in below.iter().zip(below_pats) {
                match k.shape {
                    // Only sequence children can be Rest. A slice stores that pattern
                    // in its list, while tuples store only its position.
                    Shape::Rest => {
                        if rest.is_some() {
                            let at = *self.out.buffers.0.expr_ranges.get(k.expr.ix())?;
                            self.diag(DiagKind::Syntax, at);
                        } else {
                            rest = Some(idx(kids.len()));
                            if matches!(n.shape, Shape::Slice) {
                                kids.push(p.0);
                            }
                        }
                    }
                    Shape::Place | Shape::Wild | Shape::Struct { .. } | Shape::Tuple
                    | Shape::TupleStruct(_) | Shape::Slice => kids.push(p.0),
                }
            }
            let pat = match n.shape {
                Shape::Place => self.hygienic_bind("lhs", false, er),
                Shape::Wild => self.put_pat(Pat::Wild, er),
                Shape::Rest => self.put_pat(Pat::Rest, er),
                Shape::Tuple => {
                    let elems = self.put_ids_of(&kids);
                    self.put_pat(Pat::Tuple { elems, rest }, er)
                }
                Shape::Slice => {
                    let elems = self.put_ids_of(&kids);
                    self.put_pat(Pat::Slice { elems, rest }, er)
                }
                Shape::TupleStruct(path) => {
                    let elems = self.put_ids_of(&kids);
                    self.put_pat(Pat::TupleStruct { path, elems, rest }, er)
                }
                Shape::Struct { path, rest } => {
                    let start = idx(self.out.buffers.0.rows.len());
                    for (k, p) in below.iter().zip(below_pats) {
                        let at = usize::try_from(n.src.start.checked_add(k.index)?).ok()?;
                        let init = FieldInit::decode(*self.out.buffers.0.rows.get(at)?).ok()?;
                        let kr = *self.out.buffers.0.expr_ranges.get(k.expr.ix())?;
                        with alloc = self.allocator() {
                            self.out.buffers.0.rows.push(FieldPat { name: init.name, pat: *p, shorthand: false }.encode());
                            self.out.buffers.0.row_ranges.push(kr);
                        }
                    }
                    let fields = List { start, len: u32::try_from(self.out.buffers.0.rows.len()).ok()?.checked_sub(start)? };
                    self.put_pat(Pat::Struct { path, fields, rest }, er)
                }
            };
            *pats.get_mut(i)? = pat;
        }
        // The `let`, then each place's assignment, in the order written: a preorder walk.
        let mut stmts = crate::scratch::vector::<u32>(alloc);
        stmts.push(self.put_stmt(Stmt::Let { pat: *pats.first()?, ty: None, init: Some(rhs), else_: None }).0);
        let mut stack = crate::scratch::vector::<u32>(alloc);
        stack.push(0);
        while let Some(i) = stack.pop() {
            let i = usize::try_from(i).ok()?;
            let n = *nodes.get(i)?;
            if let Shape::Place = n.shape {
                let er = *self.out.buffers.0.expr_ranges.get(n.expr.ix())?;
                let value = self.hygienic_local(*pats.get(i)?, er);
                let assign = self.put_expr(Expr::Assign { lhs: n.expr, rhs: value }, er);
                stmts.push(self.put_stmt(Stmt::Expr { expr: assign, semi: true }).0);
            }
            stack.extend_from_iter((n.first..n.first.checked_add(n.kids)?).rev());
        }
        // The assignee is not a value (the Reference, "Assignee expressions"): its own nodes (the
        // tuple, the struct, a tuple struct's callee path, `_`, `..`, every parenthesis around a
        // node) are now the pattern's and no root reaches them. Each becomes `Missing` so the
        // passes that read every node in order (the conversion to the checker's body, the code
        // builder's scans) see no value there; a place is kept, read by its assignment alone.
        for n in nodes.iter() {
            let mut cur = n.outer;
            while cur != n.expr {
                let Ok(Expr::Paren(inner)) = Expr::decode(*self.out.buffers.0.exprs.get(cur.ix())?) else { return None };
                if inner.0 >= cur.0 {
                    return None;
                }
                *self.out.buffers.0.exprs.get_mut(cur.ix())? = Expr::Missing.encode();
                cur = inner;
            }
            if matches!(n.shape, Shape::Place) {
                continue;
            }
            if let Ok(Expr::Call { callee, .. }) = Expr::decode(*self.out.buffers.0.exprs.get(n.expr.ix())?) {
                *self.out.buffers.0.exprs.get_mut(callee.ix())? = Expr::Missing.encode();
            }
            *self.out.buffers.0.exprs.get_mut(n.expr.ix())? = Expr::Missing.encode();
        }
        let stmts = self.put_ids_of(&stmts);
        Some(Expr::Block { stmts, tail: None, scope: self.scope(), kind: BlockKind::Plain })
    }

    /// What one node of an assignee is (parentheses looked through).
    fn assignee(&mut self, e: ExprId, within: Within) -> Option<Assignee> {
        let mut cur = e;
        let mut shape = Shape::Place;
        let mut src = List { start: 0, len: 0 };
        loop {
            match Expr::decode(*self.out.buffers.0.exprs.get(cur.ix())?) {
                Ok(Expr::Paren(inner)) => {
                    // Parentheses are emitted after their operand. Reject cycles
                    // instead of interpreting an exhausted walk as a place.
                    if inner.0 >= cur.0 {
                        return None;
                    }
                    cur = inner;
                    continue;
                }
                Ok(Expr::Tuple { elems }) => (shape, src) = (Shape::Tuple, elems),
                Ok(Expr::Array { elems }) => (shape, src) = (Shape::Slice, elems),
                Ok(Expr::Call { callee, args }) => {
                    if let Ok(Expr::Path(path)) = Expr::decode(*self.out.buffers.0.exprs.get(callee.ix())?) {
                        (shape, src) = (Shape::TupleStruct(path), args);
                    }
                }
                Ok(Expr::Underscore) => shape = Shape::Wild,
                Ok(Expr::Struct { path, fields, base }) => {
                    let range_full = PathRef::decode(*self.out.buffers.0.paths.get(path.ix())?)
                        .is_ok_and(|p| p.lang == Some(LangItem::RangeFull));
                    if range_full && fields.len == 0 {
                        // `..`: a rest only among a tuple's, a slice's or a tuple struct's.
                        if within == Within::Seq {
                            shape = Shape::Rest;
                        }
                    } else {
                        let rest = match base {
                            StructBase::None => false,
                            StructBase::Defaults => true,
                            StructBase::Expr(b) => {
                                // rustc: "functional record updates are not allowed in
                                // destructuring assignments".
                                let br = *self.out.buffers.0.expr_ranges.get(b.ix())?;
                                self.diag(DiagKind::FruInDestructuringAssignment, br);
                                true
                            }
                            StructBase::Spreads(s) => {
                                let br = usize::try_from(s.start)
                                    .ok()
                                    .and_then(|i| self.out.buffers.0.ids.get(i).copied())
                                    .and_then(|id| usize::try_from(id).ok())
                                    .and_then(|i| self.out.buffers.0.expr_ranges.get(i).copied())
                                    .or_else(|| {
                                        usize::try_from(cur.0)
                                            .ok()
                                            .and_then(|i| self.out.buffers.0.expr_ranges.get(i).copied())
                                    })
                                    .unwrap_or(Range::new(0, 0));
                                self.diag(DiagKind::FruInDestructuringAssignment, br);
                                true
                            }
                        };
                        (shape, src) = (Shape::Struct { path, rest }, fields);
                    }
                }
                Err(_) => return None,
                Ok(
                    Expr::Missing | Expr::Lit(_) | Expr::Local { .. } | Expr::Path(_) | Expr::Block { .. }
                    | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
                    | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. }
                    | Expr::Yield { .. } | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. }
                    | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. }
                    | Expr::Ref { .. } | Expr::OutRef { .. } | Expr::Cast { .. } | Expr::Repeat { .. }
                    | Expr::Index { .. } | Expr::ReflectedField { .. } | Expr::Closure { .. }
                    | Expr::FormatArgs { .. } | Expr::MacroCall { .. } | Expr::Asm { .. } | Expr::OffsetOf { .. }
                    | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_) | Expr::Record { .. }
                    | Expr::InlineFor { .. } | Expr::InferredVariant { .. },
                ) => {}
            }
            break;
        }
        Some(Assignee { outer: e, expr: cur, shape, src, first: 0, kids: 0, index: 0 })
    }
}

/// Where an assignee node stands: `..` is a rest only in a sequence.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Within {
    Seq,
    Other,
}

/// One node of a destructuring assignment's left side; its children are `kids` nodes from
/// `first`, made from `src` (ids, or for a struct rows of [`FieldInit`]).
#[derive(Clone, Copy)]
struct Assignee {
    /// The node as written, parentheses and all; `expr` is the node inside them.
    outer: ExprId,
    expr: ExprId,
    shape: Shape,
    src: List,
    first: u32,
    kids: u32,
    /// Its position in its parent's `src`.
    index: u32,
}

#[derive(Clone, Copy)]
enum Shape {
    /// A place expression: a fresh binding in the pattern, then `place = binding`.
    Place,
    Wild,
    Rest,
    Tuple,
    Slice,
    TupleStruct(PathIdx),
    Struct { path: PathIdx, rest: bool },
}

#[cfg(test)]
mod tests {
    use crate::body::{DiagKind, Edition, Expr, ExprId, LoopSource, NoModule, TestCfg, lower_body};

    #[test]
    fn only_one_direct_pipe_placeholder_is_accepted() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for (src, reject_last) in [
            ("fn p() { x |> f(a, _) }", false),
            ("fn p() { x |> f(_, _) }", true),
            ("fn p() { x |> f((_)) }", true),
            ("fn p() { x |> f(_, g(_)) }", true),
        ] {
            let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(|_| "body")?;
            let v = body.view();
            let mut diags = v.diags();
            if reject_last {
                let diag = diags.next().ok_or("missing placeholder error")?.map_err(|_| "diagnostic")?;
                assert_eq!(diag.kind, DiagKind::Syntax, "{src}");
                let range = diag.range.raw();
                assert_eq!(usize::try_from(range.start).map_err(|_| "offset")?, src.rfind('_').ok_or("hole")?, "{src}");
                assert_eq!(range.get(src), Some("_"), "{src}");
            }
            assert!(diags.next().is_none(), "{src}");
        }
        Ok(())
    }

    #[test]
    fn nested_pipe_bindings_do_not_capture_pipe_parameter() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn p(pipe: i32) { left() |> f(right() |> g(pipe, _), _, pipe) }";
        let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(|_| "body")?;
        let v = body.view();
        assert!(v.diags.is_empty());
        let (_, &[param]) = v.body().ok_or("body root")? else { return Err("one parameter") };
        let count = u32::try_from(v.exprs.len()).map_err(|_| "expression count")?;
        let mut reads = 0;
        let mut temps = std::vec::Vec::new();
        for id in (0..count).map(ExprId) {
            let expr = v.expr(id).map_err(|_| "expression")?;
            assert!(!matches!(expr, Expr::Underscore));
            if let Expr::Local { pat, path } = expr {
                let span = v.expr_range(id).map_err(|_| "local span")?;
                let text = v.text_at(span).map_err(|_| "local text")?;
                if v.path(path).map_err(|_| "local path")?.segments.len == 0 {
                    assert_ne!(pat.0, param);
                    temps.push((pat, text));
                } else {
                    assert_eq!(pat.0, param);
                    assert_eq!(text, "pipe");
                    reads += 1;
                }
            }
        }
        assert_eq!(reads, 2);
        let &[(inner, "right()"), (outer, "left()")] = temps.as_slice() else {
            return Err("missing or misplaced pipe temporaries");
        };
        assert_ne!(inner, outer);
        Ok(())
    }

    #[test]
    fn deep_pipe_stage_walk_reaches_a_closure_placeholder() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let chain = " |> g(_)".repeat(1024);
        let src = std::format!("fn f() {{ x |> stage((|| bad(_)){chain}, _) }}");
        let body = lower_body(&src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(|_| "body")?;
        let v = body.view();
        let mut diags = v.diags();
        let diag = diags.next().ok_or("nested placeholder")?.map_err(|_| "diagnostic")?;
        assert_eq!(diag.kind, DiagKind::Syntax);
        assert_eq!(usize::try_from(diag.range.raw().start).map_err(|_| "offset")?, src.find('_').ok_or("placeholder")?);
        assert!(diags.next().is_none());
        Ok(())
    }

    #[test]
    fn indices_spelling_never_proves_bounds() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "fn f(a: [u8; 1]) { for i in a.indices() { let _ = a[i]; } }",
            "fn f(a: &[u8]) { for i in ((&a).indices()) { let _ = a[i]; } }",
            "fn f(a: Soa<Row>) { for i in a.indices() {} }",
        ] {
            let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(|_| "lower body")?;
            let view = body.view();
            assert!(view.diags.is_empty(), "{src}");
            let mut loops = 0;
            let count = u32::try_from(view.exprs.len()).map_err(|_| "expression count")?;
            for id in (0..count).map(ExprId) {
                if let Expr::Loop { source, .. } = view.expr(id).map_err(|_| "loop expression")? {
                    assert_eq!(source, LoopSource::ForLoop, "{src}");
                    loops += 1;
                }
            }
            assert_eq!(loops, 1, "{src}");
        }
        Ok(())
    }

    #[test]
    fn assignment_rest_is_unique_per_sequence() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "fn f() { (.., x, ..) = (1, 2); }",
            "fn f() { S(.., x, ..) = S(1, 2); }",
            "fn f() { [.., x, ..] = [1, 2]; }",
        ] {
            let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(|_| "lower body")?;
            let view = body.view();
            let mut diags = view.diags();
            let diag = diags.next().ok_or("missing diagnostic")?.map_err(|_| "diagnostic")?;
            assert_eq!(diag.kind, DiagKind::Syntax);
            assert_eq!(usize::try_from(diag.range.raw().start).map_err(|_| "range start")?, src.rfind("..").ok_or("rest")?);
            assert!(diags.next().is_none());
        }
        let src = "fn f() { (.., S(x, ..), [.., y]) = (1, S(2), [3]); }";
        let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(|_| "lower body")?;
        assert!(body.view().diags.is_empty());
        Ok(())
    }
}
