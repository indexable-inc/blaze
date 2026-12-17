//! Bounded late checks: each witness uses only a fixed number of immediate children.
//! Library methods are checked against resolved inherent/trait items, never ADT names.

use crate::body::{BinOp, Expr, Lit, Pat, Stmt, StructBase, UnOp};
use crate::error::{CheckError, Limit, Stop};
use crate::ids::{Edition, ExprId, FloatTy, IntTy, ItemKey, LangItem, List, Mutbl, Name, PatId, Range, Safety, StmtId, UintTy};
use crate::ty::{TyView, TypeCtx};
use crate::world::{ConstCallStatus, Def, Shape, World};

use super::dispatch::{MethodTag, Pass, Rule, enabled, method_tag};

const WHILE_NODE_BUDGET: usize = 64;

struct WhileCondition {
    locals: [Option<PatId>; WHILE_NODE_BUDGET],
    bindings: usize,
    remaining: usize,
}

impl WhileCondition {
    fn step(&mut self) -> bool {
        let Some(remaining) = self.remaining.checked_sub(1) else { return false };
        self.remaining = remaining;
        true
    }

    fn binding(&mut self, local: Option<PatId>) -> Result<(), Stop> {
        *self.locals.get_mut(self.bindings).ok_or(CheckError::Limit(Limit::Frames))? = local;
        self.bindings += 1;
        Ok(())
    }

    fn uses(&self, pat: PatId) -> bool {
        self.locals.contains(&Some(pat))
    }
}

impl<W: World, C: TypeCtx> Pass<'_, '_, '_, '_, '_, W, C> {
    pub(super) fn lint_while_immutable_condition(&mut self, lp: ExprId, wrapper: ExprId) -> Result<(), Stop> {
        // Type checking receives `while cond { work }` as `loop { if cond { work } else { break } }`.
        // Lowering gives all four synthetic nodes the same source range as the outer loop.
        let body = self.machine.body;
        let Expr::Block { stmts, tail: Some(branch), .. } = body.expr(wrapper)? else { return Ok(()) };
        if stmts.len != 0 {
            return Ok(());
        }
        let Expr::If { cond, then, else_: Some(other) } = body.expr(branch)? else { return Ok(()) };
        let Expr::Block { stmts, tail: None, .. } = body.expr(other)? else { return Ok(()) };
        let [stmt] = body.stmt_list(stmts)? else { return Ok(()) };
        let Stmt::Expr { expr: exit, semi: false } = body.stmt(*stmt)? else { return Ok(()) };
        if body.expr(exit)? != (Expr::Break { value: None, target: lp })
            || [wrapper, branch, other, exit].iter().any(|&e| body.expr_range(e) != body.expr_range(lp))
        {
            return Ok(());
        }

        let mut check = WhileCondition {
            locals: [None; WHILE_NODE_BUDGET],
            bindings: 0,
            remaining: WHILE_NODE_BUDGET,
        };
        if self.while_condition_bindings(cond, &mut check)?
            && check.bindings != 0
            && self.while_body_preserves_condition(then, &mut check)?
        {
            self.report_expr(Rule::WhileImmutableCondition, cond);
        }
        Ok(())
    }

    fn while_condition_bindings(&mut self, e: ExprId, check: &mut WhileCondition) -> Result<bool, Stop> {
        let mut pending = [e; WHILE_NODE_BUDGET + 1];
        let mut len = 1;
        while len != 0 {
            len -= 1;
            let &e = pending.get(len).ok_or(CheckError::Limit(Limit::Frames))?;
            if !check.step() || !matches!(self.view(e),
                TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_))
            {
                return Ok(false);
            }
            let children = match self.machine.body.expr(e)? {
                Expr::Local(pat) => {
                    check.binding(Some(pat))?;
                    continue;
                }
                Expr::Path(_) if self.const_paths.get(e.ix()) == Some(&true) => {
                    check.binding(None)?;
                    continue;
                }
                Expr::Lit(_) => continue,
                Expr::Paren(inner) | Expr::Unary { op: UnOp::Not | UnOp::Neg, operand: inner } => [Some(inner), None],
                Expr::Binary { lhs, rhs, .. } => [Some(rhs), Some(lhs)],
                Expr::Missing | Expr::Path(..) | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. }
                | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
                | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. }
                | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Assign { .. }
                | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. }
                | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
                | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..)
                | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore
                | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
                | Expr::Asm { .. } => return Ok(false),
            };
            for child in children.into_iter().flatten() {
                *pending.get_mut(len).ok_or(CheckError::Limit(Limit::Frames))? = child;
                len += 1;
            }
        }
        Ok(true)
    }

    fn while_body_preserves_condition(&self, e: ExprId, check: &mut WhileCondition) -> Result<bool, Stop> {
        #[derive(Clone, Copy)]
        enum Work<'a> {
            Expr(ExprId),
            Stmts(&'a [StmtId]),
            Args(List),
            Exprs(&'a [ExprId]),
        }

        let body = self.machine.body;
        // A budgeted node adds at most two net entries. List work advances
        // one child at a time, with one extra slot before charging that child.
        let mut pending = [Work::Expr(e); 2 * WHILE_NODE_BUDGET + 2];
        let mut len = 1;
        while len != 0 {
            len -= 1;
            let &work = pending.get(len).ok_or(CheckError::Limit(Limit::Frames))?;
            let mut push = |work| -> Result<(), Stop> {
                *pending.get_mut(len).ok_or(CheckError::Limit(Limit::Frames))? = work;
                len += 1;
                Ok(())
            };
            match work {
                Work::Expr(e) => {
                    if !check.step() {
                        return Ok(false);
                    }
                    match body.expr(e)? {
                        Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Continue { .. } => {}
                        Expr::Paren(inner) | Expr::Ref { mutbl: Mutbl::Not, operand: inner } =>
                            push(Work::Expr(inner))?,
                        Expr::Binary { lhs, rhs, .. } => {
                            push(Work::Expr(rhs))?;
                            push(Work::Expr(lhs))?;
                        }
                        Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                            if !matches!(body.expr(lhs)?, Expr::Local(pat) if !check.uses(pat)) {
                                return Ok(false);
                            }
                            push(Work::Expr(rhs))?;
                        }
                        Expr::If { cond, then, else_ } => {
                            if let Some(other) = else_ {
                                push(Work::Expr(other))?;
                            }
                            push(Work::Expr(then))?;
                            push(Work::Expr(cond))?;
                        }
                        Expr::Block { stmts, tail, .. } => {
                            if let Some(tail) = tail {
                                push(Work::Expr(tail))?;
                            }
                            push(Work::Stmts(body.stmt_list(stmts)?))?;
                        }
                        Expr::Call { callee, args } => {
                            push(Work::Args(args))?;
                            push(Work::Expr(callee))?;
                        }
                        Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } =>
                            push(Work::Args(elems))?,
                        // Exits, mutable borrows, implicit receivers, and unhandled shapes end the proof.
                        Expr::Missing | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
                        | Expr::Break { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::MethodCall { .. }
                        | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Ref { .. }
                        | Expr::Cast { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
                        | Expr::Index { .. } | Expr::Closure { .. } | Expr::Await(..) | Expr::Do(..)
                        | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. }
                        | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Ok(false),
                    }
                }
                Work::Stmts([stmt, rest @ ..]) => {
                    if !check.step() {
                        return Ok(false);
                    }
                    let value = match body.stmt(*stmt)? {
                        Stmt::Expr { expr, .. } => Some(expr),
                        Stmt::Let { pat, init, else_: None, .. }
                            if matches!(body.pat(pat)?, Pat::Wild)
                                || matches!(body.pat(pat)?, Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none()) => init,
                        Stmt::Let { .. } | Stmt::Item => return Ok(false),
                    };
                    push(Work::Stmts(rest))?;
                    if let Some(value) = value {
                        push(Work::Expr(value))?;
                    }
                }
                Work::Args(args) => push(Work::Exprs(body.expr_list(args)?))?,
                Work::Exprs([expr, rest @ ..]) => {
                    push(Work::Exprs(rest))?;
                    push(Work::Expr(*expr))?;
                }
                Work::Stmts([]) | Work::Exprs([]) => {}
            }
        }
        Ok(true)
    }

    pub(super) fn wave2_expr(&mut self, e: ExprId, expr: Expr, mask: u128) -> Result<(), Stop> {
        use Rule::{
            AsPtrCastMut, CastSliceDifferentSizes, CharIndicesAsByteIndices, FunctionItemReferences,
            IfLetMutex, ImpossibleComparisons, InvertedSaturatingSub, IterNextLoop, NotUnsafePtrArgDeref,
            RedundantComparisons, SingleRangeInVecInit, TrivialCasts, TrivialNumericCasts,
            UnconditionalPanic, UnnecessaryStructInitialization, ZeroRepeatSideEffects,
        };
        let body = self.machine.body;
        if enabled(mask, CharIndicesAsByteIndices) {
            if let Expr::Match { scrutinee, arms } = expr {
                self.lint_char_indices(scrutinee, arms)?;
            }
        }
        if enabled(mask, IfLetMutex) {
            if let Expr::If { cond, then, else_ } = expr {
                if let Expr::Let { init, .. } = body.expr(cond)? {
                    if let Some(receiver) = self.lock_receiver(init)? {
                        if self.is_same_lock(receiver, then)?
                            || matches!(else_, Some(other) if body.edition < Edition::E2024
                                && self.is_same_lock(receiver, other)?)
                        {
                            self.report_expr(IfLetMutex, init);
                        }
                    }
                }
            }
        }
        match expr {
            Expr::Cast { operand, .. } => {
                let (from, to) = (self.view(operand), self.view(e));
                if enabled(mask, CastSliceDifferentSizes) {
                    if let (TyView::Ptr(_, from), TyView::Ptr(_, to)) = (from, to) {
                        if let (TyView::Slice(from), TyView::Slice(to)) = (self.machine.view(from), self.machine.view(to)) {
                            if let (Some(a), Some(b)) = (scalar_bytes(self.machine.view(from)), scalar_bytes(self.machine.view(to))) {
                                if a != b {
                                    self.report_expr(CastSliceDifferentSizes, e);
                                }
                            }
                        }
                    }
                }
                if self.expr_ty(operand)? == self.expr_ty(e)? {
                    if enabled(mask, TrivialNumericCasts) && numeric(from) {
                        self.report_expr(TrivialNumericCasts, e);
                    }
                    if enabled(mask, TrivialCasts) && matches!(from, TyView::Ref(..) | TyView::Ptr(..)) {
                        self.report_expr(TrivialCasts, e);
                    }
                }
                if !enabled(mask, AsPtrCastMut) { return Ok(()); }
                let (TyView::Ptr(Mutbl::Not, a), TyView::Ptr(Mutbl::Mut, b)) = (from, to) else { return Ok(()) };
                if a != b { return Ok(()); }
                let Expr::MethodCall { receiver, name, args, .. } = body.expr(operand)? else { return Ok(()) };
                if method_tag(name) != Some(MethodTag::AsPtr) || args.len != 0 { return Ok(()); }
                let Some(callee) = self.callee(operand) else { return Ok(()) };
                if self.primitive_method(receiver, name, callee, false)? {
                    self.report_expr(AsPtrCastMut, e);
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                if enabled(mask, UnconditionalPanic) && matches!(op, BinOp::Div | BinOp::Rem)
                    && matches!(self.view(lhs), TyView::Int(_) | TyView::Uint(_))
                    && self.expr_ty(lhs)? == self.expr_ty(rhs)? && self.uint_literal(rhs) == Some(0)
                {
                    self.report_expr(UnconditionalPanic, e);
                }
                if !matches!(op, BinOp::And | BinOp::Or)
                    || mask & (ImpossibleComparisons.bit() | RedundantComparisons.bit()) == 0 { return Ok(()); }
                let (Some((a, lo1, hi1)), Some((b, lo2, hi2))) =
                        (self.uint_interval(lhs)?, self.uint_interval(rhs)?) else { return Ok(()) };
                if a == b {
                    if enabled(mask, ImpossibleComparisons) && op == BinOp::And
                        && (hi1 < lo2 || hi2 < lo1)
                    {
                        self.report_expr(ImpossibleComparisons, e);
                    }
                    if enabled(mask, RedundantComparisons)
                        && ((lo1 <= lo2 && hi1 >= hi2) || (lo2 <= lo1 && hi2 >= hi1))
                        && (lo1, hi1) != (lo2, hi2)
                    {
                        self.report_expr(RedundantComparisons, e);
                    }
                }
            }
            Expr::If { cond, then, else_: Some(other) } if enabled(mask, InvertedSaturatingSub) => {
                let Expr::Binary { op: BinOp::Lt, lhs: a, rhs: b } = body.expr(cond)? else { return Ok(()) };
                if !matches!(self.view(a), TyView::Uint(_)) || self.expr_ty(a)? != self.expr_ty(b)? { return Ok(()); }
                let Some(then) = self.wave2_tail(then)? else { return Ok(()) };
                let Some(other) = self.wave2_tail(other)? else { return Ok(()) };
                if self.uint_literal(other) != Some(0) { return Ok(()); }
                let Expr::Binary { op: BinOp::Sub, lhs, rhs } = body.expr(then)? else { return Ok(()) };
                if same_local(body.expr(a)?, body.expr(lhs)?)
                    && same_local(body.expr(b)?, body.expr(rhs)?)
                {
                    self.report_expr(InvertedSaturatingSub, e);
                }
            }
            Expr::Array { elems } if enabled(mask, SingleRangeInVecInit) => {
                let [range] = body.expr_list(elems)? else { return Ok(()) };
                let Expr::Struct { path, .. } = body.expr(*range)? else { return Ok(()) };
                if body.path(path)?.lang == Some(LangItem::Range) {
                    self.report_expr(SingleRangeInVecInit, e);
                }
            }
            Expr::Match { scrutinee, .. } if enabled(mask, IterNextLoop) => {
                let Some(args) = self.is_lang_call(scrutinee, LangItem::IntoIterIntoIter)? else { return Ok(()) };
                let [input] = body.expr_list(args)? else { return Ok(()) };
                let Some(callee) = self.wave2_callee(*input)? else { return Ok(()) };
                if self.machine.reads.lang_path(LangItem::IteratorNext)? == Some(Def::Fn(callee)) {
                    self.report_expr(IterNextLoop, *input);
                }
            }
            Expr::Unary { op: UnOp::Deref, operand } if enabled(mask, NotUnsafePtrArgDeref) => {
                let Expr::Local(local) = body.expr(operand)? else { return Ok(()) };
                if self.raw_ptr_params.get(local.ix()) == Some(&true)
                    && matches!(self.view(operand), TyView::Ptr(..))
                {
                    self.report_expr(NotUnsafePtrArgDeref, e);
                }
            }
            Expr::Ref { operand, .. } if enabled(mask, FunctionItemReferences) => {
                if matches!(self.view(operand), TyView::FnDef(..)) {
                    self.report_expr(FunctionItemReferences, e);
                }
            }
            Expr::Call { callee, args } => self.wave2_call(e, callee, args, mask)?,
            Expr::Repeat { elem, .. } if enabled(mask, ZeroRepeatSideEffects) => {
                let TyView::Array(_, len) = self.view(e) else { return Ok(()) };
                if !matches!(self.machine.view(len), TyView::ConstValue { bits: 0, .. })
                    || !matches!(body.expr(elem)?, Expr::Call { .. } | Expr::MethodCall { .. }) { return Ok(()); }
                let Some(callee) = self.callee(elem) else { return Ok(()) };
                if self.machine.reads.const_call(body.owner, callee)? == ConstCallStatus::NotConst {
                    self.report_expr(ZeroRepeatSideEffects, e);
                }
            }
            Expr::Struct { fields, base: StructBase::Expr(base), .. }
                if enabled(mask, UnnecessaryStructInitialization) && fields.len == 0
                    && self.expr_ty(base)? == self.expr_ty(e)? =>
            {
                self.report_expr(UnnecessaryStructInitialization, e);
            }
            Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..) | Expr::Block { .. }
            | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
            | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::MethodCall { .. }
            | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Assign { .. }
            | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Tuple { .. } | Expr::Array { .. }
            | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. }
            | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
            | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
            | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
        }
        Ok(())
    }

    pub(super) fn wave2_method(
        &mut self, e: ExprId, receiver: ExprId, callee: ItemKey, tag: MethodTag, mask: u128,
    ) -> Result<(), Stop> {
        use Rule::{
            ConstIsEmpty, InfiniteIter, IterOnEmptyCollections, IterOnSingleItems, ManualContains,
            OptionZipNone, PanickingUnwrap, SearchIsSome, UninitVec, UnitReturnExpectingOrd, ZstOffset,
        };
        let body = self.machine.body;
        let Expr::MethodCall { name, args, .. } = body.expr(e)? else { return Ok(()) };
        if enabled(mask, PanickingUnwrap) && self.option_method(receiver, name, callee)?
            && self.option_none(receiver)?
        {
            self.report_expr(PanickingUnwrap, e);
        }
        if enabled(mask, OptionZipNone) && self.option_method(receiver, name, callee)? {
            if let [arg] = body.expr_list(args)? {
                if self.option_none(*arg)? {
                    self.report_expr(OptionZipNone, e);
                }
            }
        }
        if enabled(mask, ConstIsEmpty) && args.len == 0
            && matches!(body.expr(receiver)?, Expr::Lit(Lit::Str))
            && self.primitive_method(receiver, name, callee, true)?
        {
            self.report_expr(ConstIsEmpty, e);
        }
        if mask & (IterOnEmptyCollections.bit() | IterOnSingleItems.bit()) != 0
            && args.len == 0 && self.primitive_method(receiver, name, callee, false)?
        {
            if let TyView::Array(_, len) = self.peel_refs(receiver)? {
                if let TyView::ConstValue { bits, .. } = self.machine.view(len) {
                    if enabled(mask, IterOnEmptyCollections) && bits == 0 {
                        self.report_expr(IterOnEmptyCollections, e);
                    }
                    if enabled(mask, IterOnSingleItems) && bits == 1 {
                        self.report_expr(IterOnSingleItems, e);
                    }
                }
            }
        }
        if enabled(mask, ZstOffset) && args.len == 1 {
            if let TyView::Ptr(mutbl, inner) = self.view(receiver) {
                if matches!(self.machine.view(inner), TyView::Tuple(items) if self.machine.ty.list_len(items) == 0)
                    && self.inherent_method(Shape::Ptr(mutbl), name, callee)?
                {
                    self.report_expr(ZstOffset, e);
                }
            }
        }
        if enabled(mask, SearchIsSome) && args.len == 0
            && self.option_method(receiver, name, callee)?
        {
            if let Expr::MethodCall { receiver: text, name: search, args, .. } = body.expr(receiver)? {
                if matches!(method_tag(search), Some(MethodTag::Find | MethodTag::Rfind)) && args.len == 1 {
                    if let Some(search_callee) = self.callee(receiver) {
                        if self.primitive_method(text, search, search_callee, true)? {
                            self.report_expr(SearchIsSome, e);
                        }
                    }
                }
            }
        }
        if enabled(mask, ManualContains) && tag == MethodTag::Any && self.manual_contains(e, receiver, callee)? {
            self.report_expr(ManualContains, e);
        }
        if enabled(mask, InfiniteIter) && args.len == 0
            && self.iterator_method(name, callee)?
            && self.known_infinite(receiver)?
        {
            self.report_expr(InfiniteIter, e);
        }
        if enabled(mask, UninitVec) && args.len == 1 {
            self.lint_uninit_vec(receiver, name, callee, args, e)?;
        }
        if !enabled(mask, UnitReturnExpectingOrd) { return Ok(()); }
        let [key] = body.expr_list(args)? else { return Ok(()) };
        let Expr::Closure { body: value, is_async: false, .. } = body.expr(*key)? else { return Ok(()) };
        if self.is_unit(value)
            && self.primitive_method(receiver, name, callee, false)?
        {
            self.report_expr(UnitReturnExpectingOrd, *key);
        }
        Ok(())
    }

    pub(super) fn wave2_stmt(&mut self, stmt: Stmt, mask: u128) -> Result<(), Stop> {
        let body = self.machine.body;
        if enabled(mask, Rule::RedundantLocals) {
            self.lint_redundant_locals(stmt)?;
        }
        if enabled(mask, Rule::UnusedResults) {
            if let Stmt::Expr { expr, semi: true } = stmt {
                if matches!(body.expr(expr)?, Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Binary { .. })
                    && matches!(self.view(expr), TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_))
                {
                    self.report_expr(Rule::UnusedResults, expr);
                }
            }
        }
        if enabled(mask, Rule::LetUnderscoreLock) {
            if let Stmt::Let { pat, init: Some(init), .. } = stmt {
                if body.pat(pat)? == Pat::Wild
                    && self.lock_receiver(init)?.is_some()
                {
                    self.report_expr(Rule::LetUnderscoreLock, init);
                }
            }
        }
        if !enabled(mask, Rule::UnusedIoAmount) { return Ok(()); }
        let Stmt::Expr { expr, semi: true } = stmt else { return Ok(()) };
        let Some(call) = self.unwrapped(expr)? else { return Ok(()) };
        if self.io_method(call)? {
            self.report_expr(Rule::UnusedIoAmount, expr);
        }
        Ok(())
    }

    fn written_path(&self, e: ExprId, names: &[&str]) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::Path(path) = body.expr(e)? else { return Ok(false) };
        let segments = body.segment_list(body.path(path)?.segments)?;
        let segments = match segments.split_first() {
            Some((root, tail)) if root.name == Name::of("{{root}}") => tail,
            Some(_) | None => segments,
        };
        if segments.len() == names.len() {
            return Ok(segments.iter().zip(names).all(|(segment, name)| segment.name == Name::of(name)));
        }
        // Check the written site when the lowering exposes a shortened path.
        let [last] = segments else { return Ok(false) };
        let Some(name) = names.last() else { return Ok(false) };
        let Some(text) = self.text(body.expr_range(e)) else { return Ok(false) };
        let mut written = text.split("::");
        Ok(last.name == Name::of(name) && names.iter().all(|name| written.next() == Some(*name))
            && written.next().is_none())
    }

    fn named_call(&mut self, e: ExprId, names: &[&str]) -> Result<Option<List>, Stop> {
        let Expr::Call { callee, args } = self.machine.body.expr(e)? else { return Ok(None) };
        Ok((matches!(self.view(callee), TyView::FnDef(..)) && self.written_path(callee, names)?)
            .then_some(args))
    }

    fn is_unit(&mut self, e: ExprId) -> bool {
        matches!(self.view(e), TyView::Tuple(items) if self.machine.ty.list_len(items) == 0)
    }

    fn iterator_method(&mut self, name: Name, callee: ItemKey) -> Result<bool, Stop> {
        let Some(Def::Fn(next)) = self.machine.reads.lang_path(LangItem::IteratorNext)? else { return Ok(false) };
        let Some(parent) = self.machine.reads.assoc_parent(next)? else { return Ok(false) };
        Ok(self.machine.reads.assoc_item(parent.container, name)?.is_some_and(|item| item.item == callee))
    }

    fn known_infinite(&mut self, e: ExprId) -> Result<bool, Stop> {
        let body = self.machine.body;
        if let Expr::Struct { path, .. } = body.expr(e)? {
            if body.path(path)?.lang == Some(LangItem::RangeFrom) {
                return Ok(true);
            }
        }
        Ok(self.named_call(e, &["core", "iter", "repeat"])?.is_some()
            || self.named_call(e, &["std", "iter", "repeat"])?.is_some()
            || self.named_call(e, &["core", "iter", "repeat_with"])?.is_some()
            || self.named_call(e, &["std", "iter", "repeat_with"])?.is_some())
    }

    fn adt_named(&mut self, key: ItemKey, name: Name) -> Result<bool, Stop> {
        Ok(self.machine.reads.adt(key)?.is_some_and(|adt| {
            matches!(adt.variants, [variant] if variant.name == name)
        }))
    }

    fn lock_receiver(&mut self, e: ExprId) -> Result<Option<ExprId>, Stop> {
        let body = self.machine.body;
        let e = self.unwrapped(e)?.unwrap_or(e);
        let Expr::MethodCall { receiver, name, args, .. } = body.expr(e)? else { return Ok(None) };
        if method_tag(name) != Some(MethodTag::Lock) || args.len != 0 {
            return Ok(None);
        }
        let TyView::Adt(mutex, _) = self.peel_refs(receiver)? else { return Ok(None) };
        let TyView::Adt(result, args) = self.view(e) else { return Ok(None) };
        if self.machine.ty.list_len(args) != 2 { return Ok(None) }
        let guard_ty = self.machine.ty.list_get(args, 0);
        let error = self.machine.ty.list_get(args, 1);
        let (TyView::Adt(guard, _), TyView::Adt(error, error_args)) =
            (self.machine.view(guard_ty), self.machine.view(error)) else { return Ok(None) };
        if self.machine.ty.list_len(error_args) != 1
            || self.machine.ty.list_get(error_args, 0) != guard_ty
        {
            return Ok(None);
        }
        let Some(callee) = self.callee(e) else { return Ok(None) };
        Ok((self.adt_named(mutex, Name::of("Mutex"))?
            && self.result_adt(result)?
            && self.adt_named(guard, Name::of("MutexGuard"))?
            && self.adt_named(error, Name::of("PoisonError"))?
            && self.inherent_method(Shape::Adt(mutex), name, callee)?).then_some(receiver))
    }

    fn is_same_lock(&mut self, receiver: ExprId, branch: ExprId) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Some(call) = self.first_wave2_expr(branch)? else { return Ok(false) };
        Ok(self.lock_receiver(call)?
            .is_some_and(|other| other == receiver
                || matches!((body.expr(receiver), body.expr(other)),
                    (Ok(Expr::Local(a)), Ok(Expr::Local(b))) if a == b)))
    }

    fn first_wave2_expr(&self, branch: ExprId) -> Result<Option<ExprId>, Stop> {
        let body = self.machine.body;
        let Expr::Block { stmts, tail, .. } = body.expr(branch)? else { return Ok(Some(branch)) };
        Ok(match body.stmt_list(stmts)?.first() {
            Some(&stmt) => statement_value(body.stmt(stmt)?),
            None => tail,
        })
    }

    fn unwrapped(&mut self, e: ExprId) -> Result<Option<ExprId>, Stop> {
        let body = self.machine.body;
        let Expr::MethodCall { receiver, name, args, .. } = body.expr(e)? else { return Ok(None) };
        if !matches!((method_tag(name), args.len), (Some(MethodTag::Unwrap), 0) | (Some(MethodTag::Expect), 1)) {
            return Ok(None);
        }
        let TyView::Adt(result, _) = self.view(receiver) else { return Ok(None) };
        let Some(callee) = self.callee(e) else { return Ok(None) };
        Ok((self.result_adt(result)? && self.inherent_method(Shape::Adt(result), name, callee)?)
            .then_some(receiver))
    }

    fn result_adt(&mut self, key: ItemKey) -> Result<bool, Stop> {
        Ok(self.machine.reads.adt(key)?.is_some_and(|adt| {
            matches!(adt.variants, [ok, err]
                if ok.name == Name::of("Ok") && err.name == Name::of("Err"))
        }))
    }

    fn io_method(&mut self, e: ExprId) -> Result<bool, Stop> {
        let body = self.machine.body;
        let (arg, mutbl) = match body.expr(e)? {
            Expr::MethodCall { receiver, name, args, .. } => {
                let [arg] = body.expr_list(args)? else { return Ok(false) };
                let tag = method_tag(name);
                let mutbl = if tag == Some(MethodTag::Read)
                    && self.named_call(receiver, &["std", "io", "stdin"])?.is_some()
                {
                    Mutbl::Mut
                } else if tag == Some(MethodTag::Write)
                    && (self.named_call(receiver, &["std", "io", "stdout"])?.is_some()
                        || self.named_call(receiver, &["std", "io", "stderr"])?.is_some())
                {
                    Mutbl::Not
                } else {
                    return Ok(false);
                };
                (*arg, mutbl)
            }
            Expr::Call { callee, args } => {
                let [_, arg] = body.expr_list(args)? else { return Ok(false) };
                let mutbl = if self.written_path(callee, &["std", "io", "Read", "read"])? {
                    Mutbl::Mut
                } else if self.written_path(callee, &["std", "io", "Write", "write"])? {
                    Mutbl::Not
                } else {
                    return Ok(false);
                };
                (*arg, mutbl)
            }
            Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..) | Expr::Block { .. }
            | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
            | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Field { .. }
            | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. }
            | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. }
            | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
            | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..)
            | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. }
            | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Ok(false),
        };
        let TyView::Ref(actual, buf) = self.view(arg) else { return Ok(false) };
        if actual != mutbl
            || !matches!(self.machine.view(buf), TyView::Slice(el) | TyView::Array(el, _)
                if matches!(self.machine.view(el), TyView::Uint(UintTy::U8)))
        {
            return Ok(false);
        }
        let TyView::Adt(result, params) = self.view(e) else { return Ok(false) };
        if self.machine.ty.list_len(params) != 2 { return Ok(false) }
        let count = self.machine.ty.list_get(params, 0);
        let error = self.machine.ty.list_get(params, 1);
        Ok(matches!(self.machine.view(count), TyView::Uint(UintTy::Usize))
            && matches!(self.machine.view(error), TyView::Adt(..))
            && self.result_adt(result)?)
    }

    pub(super) fn lint_read_line(&mut self, stmts: List, tail: Option<ExprId>) -> Result<(), Stop> {
        let body = self.machine.body;
        let (first, next) = match body.stmt_list(stmts)? {
            [first, second, ..] => (*first, statement_value(body.stmt(*second)?)),
            [first] => (*first, tail),
            [] => return Ok(()),
        };
        if let (Some(first), Some(next)) = (statement_value(body.stmt(first)?), next) {
            let first = self.unwrapped(first)?.unwrap_or(first);
            let next = self.unwrapped(next)?.unwrap_or(next);
            let Expr::MethodCall { receiver: stdin, name, args, .. } = body.expr(first)? else { return Ok(()) };
            if name != Name::of("read_line")
                || self.named_call(stdin, &["std", "io", "stdin"])?.is_none() { return Ok(()); }
            let [buffer] = body.expr_list(args)? else { return Ok(()) };
            let Expr::Ref { mutbl: Mutbl::Mut, operand } = body.expr(*buffer)? else { return Ok(()) };
            let Expr::MethodCall { receiver, name, args, .. } = body.expr(next)? else { return Ok(()) };
            if name == Name::of("parse") && args.len == 0
                && same_local(body.expr(operand)?, body.expr(receiver)?)
            {
                self.report_expr(Rule::ReadLineWithoutTrim, next);
            }
        }
        Ok(())
    }

    pub(super) fn prepare_raw_ptr_params(&mut self) -> Result<(), Stop> {
        let body = self.machine.body;
        let header = self.text(Range { start: 0, end: body.expr_range(body.root).start });
        if !header.is_some_and(|text| text.trim_start().starts_with("pub "))
            || !self.machine.reads.fn_sig(body.owner)?.is_some_and(|sig| sig.header.safety == Safety::Safe)
        {
            return Ok(());
        }
        with alloc = self.machine.alloc { self.raw_ptr_params.try_resize(body.pats.len(), false) }
            .map_err(crate::error::table_alloc)?;
        for &param in body.params {
            let slot = self.raw_ptr_params.get_mut(param.ix())
                .ok_or(crate::error::CheckError::Malformed(crate::error::Malformed::Pat(param)))?;
            *slot = true;
        }
        Ok(())
    }

    fn wave2_call(&mut self, e: ExprId, callee: ExprId, args: List, mask: u128) -> Result<(), Stop> {
        use Rule::{
            DroppingCopyTypes, DroppingReferences, ForgettingCopyTypes, ForgettingReferences,
            SizeOfInElementCount, UnsoundCollectionTransmute,
        };
        let body = self.machine.body;
        if !matches!(self.view(callee), TyView::FnDef(..)) {
            return Ok(());
        }
        let args = body.expr_list(args)?;
        if let [argument] = args {
            let ty = self.view(*argument);
            if mask & (ForgettingReferences.bit() | ForgettingCopyTypes.bit()) != 0
                && self.mem_call(callee, "forget")?
            {
                if matches!(ty, TyView::Ref(..)) && enabled(mask, ForgettingReferences) {
                    self.report_expr(ForgettingReferences, e);
                } else if primitive_copy(ty) && enabled(mask, ForgettingCopyTypes) {
                    self.report_expr(ForgettingCopyTypes, e);
                }
            }
            if mask & (DroppingReferences.bit() | DroppingCopyTypes.bit()) != 0
                && self.mem_call(callee, "drop")?
            {
                if matches!(ty, TyView::Ref(..)) && enabled(mask, DroppingReferences) {
                    self.report_expr(DroppingReferences, e);
                } else if primitive_copy(ty) && enabled(mask, DroppingCopyTypes) {
                    self.report_expr(DroppingCopyTypes, e);
                }
            }
            if enabled(mask, UnsoundCollectionTransmute)
                && self.mem_call(callee, "transmute")?
            {
                if let (TyView::Adt(from, a), TyView::Adt(to, b)) = (ty, self.view(e)) {
                    if from == to && self.adt_named(from, Name::of("Vec"))?
                        && self.machine.ty.list_len(a) != 0 && self.machine.ty.list_len(b) != 0
                    {
                        let (a, b) = (self.machine.ty.list_get(a, 0), self.machine.ty.list_get(b, 0));
                        if let (Some(a), Some(b)) = (
                                scalar_bytes(self.machine.view(a)), scalar_bytes(self.machine.view(b)),
                            )
                        {
                            if a != b {
                                self.report_expr(UnsoundCollectionTransmute, e);
                            }
                        }
                    }
                }
            }
        }
        if !enabled(mask, SizeOfInElementCount) { return Ok(()); }
        let [src, dst, count] = args else { return Ok(()) };
        if !(self.ptr_call(callee, "copy")? || self.ptr_call(callee, "copy_nonoverlapping")?) { return Ok(()); }
        let (TyView::Ptr(_, a), TyView::Ptr(Mutbl::Mut, b)) = (self.view(*src), self.view(*dst)) else { return Ok(()) };
        if a == b
            && scalar_bytes(self.machine.view(a)).is_some_and(|size| size != 1)
            && self.size_of_element(*count, a)?
        {
            self.report_expr(SizeOfInElementCount, *count);
        }
        Ok(())
    }

    fn size_of_element(&mut self, e: ExprId, element: crate::ty::Ty) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::Call { callee, args } = body.expr(e)? else { return Ok(false) };
        let TyView::FnDef(_, instantiated) = self.view(callee) else { return Ok(false) };
        Ok(self.machine.ty.list_len(instantiated) == 1
            && self.machine.ty.shallow_resolve(self.machine.ty.list_get(instantiated, 0)) == element
            && ((args.len == 0 && self.mem_call(callee, "size_of")?)
                || (args.len == 1 && self.mem_call(callee, "size_of_val")?)))
    }

    fn mem_call(&self, callee: ExprId, name: &str) -> Result<bool, Stop> {
        Ok(self.written_path(callee, &["core", "mem", name])?
            || self.written_path(callee, &["std", "mem", name])?)
    }

    fn ptr_call(&self, callee: ExprId, name: &str) -> Result<bool, Stop> {
        Ok(self.written_path(callee, &["core", "ptr", name])?
            || self.written_path(callee, &["std", "ptr", name])?)
    }

    fn lint_char_indices(&mut self, scrutinee: ExprId, arms: List) -> Result<(), Stop> {
        let body = self.machine.body;
        let Some(args) = self.is_lang_call(scrutinee, LangItem::IntoIterIntoIter)? else { return Ok(()) };
        let [enumerate] = body.expr_list(args)? else { return Ok(()) };
        let Expr::MethodCall { receiver: chars, name, args, .. } = body.expr(*enumerate)? else { return Ok(()) };
        if name != Name::of("enumerate") || args.len != 0 { return Ok(()); }
        let Some(callee) = self.callee(*enumerate) else { return Ok(()) };
        if !self.iterator_method(name, callee)? { return Ok(()); }
        let Expr::MethodCall { receiver: string, name, args, .. } = body.expr(chars)? else { return Ok(()) };
        if name != Name::of("chars") || args.len != 0 { return Ok(()); }
        let Some(callee) = self.callee(chars) else { return Ok(()) };
        if !self.primitive_method(string, name, callee, true)? { return Ok(()); }
        let [arm] = body.arm_list(arms)? else { return Ok(()) };
        let Expr::Loop { body: inner } = body.expr(arm.body)? else { return Ok(()) };
        let Some(next) = self.first_wave2_expr(inner)? else { return Ok(()) };
        let Expr::Match { scrutinee, arms } = body.expr(next)? else { return Ok(()) };
        if self.is_lang_call(scrutinee, LangItem::IteratorNext)?.is_none() { return Ok(()); }
        let [_, some] = body.arm_list(arms)? else { return Ok(()) };
        let Pat::TupleStruct { elems, .. } = body.pat(some.pat)? else { return Ok(()) };
        let [pair] = body.pat_list(elems)? else { return Ok(()) };
        let Pat::Tuple { elems, rest: None } = body.pat(*pair)? else { return Ok(()) };
        let [index_pat, _] = body.pat_list(elems)? else { return Ok(()) };
        let Some(indexed) = self.first_wave2_expr(some.body)? else { return Ok(()) };
        let Expr::Index { base, index } = body.expr(indexed)? else { return Ok(()) };
        if same_local(body.expr(string)?, body.expr(base)?)
            && self.range_uses_local(index, *index_pat)?
        {
            self.report_expr(Rule::CharIndicesAsByteIndices, index);
        }
        Ok(())
    }

    fn range_uses_local(&self, e: ExprId, pat: crate::ids::PatId) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::Struct { path, fields, .. } = body.expr(e)? else { return Ok(false) };
        if !matches!(body.path(path)?.lang, Some(LangItem::Range | LangItem::RangeFrom | LangItem::RangeTo)) {
            return Ok(false);
        }
        let fields = body.field_init_list(fields)?;
        Ok(fields.iter().take(2).any(|field| body.expr(field.expr) == Ok(Expr::Local(pat))))
    }

    fn wave2_callee(&mut self, e: ExprId) -> Result<Option<ItemKey>, Stop> {
        let expr = self.machine.body.expr(e)?;
        if let Expr::MethodCall { .. } = expr {
            return Ok(self.callee(e));
        }
        let Expr::Call { callee, .. } = expr else { return Ok(None) };
        let TyView::FnDef(item, _) = self.view(callee) else { return Ok(None) };
        Ok(Some(item))
    }

    fn option_method(&mut self, e: ExprId, name: Name, callee: ItemKey) -> Result<bool, Stop> {
        let TyView::Adt(adt, _) = self.view(e) else { return Ok(false) };
        let Some(Def::Ctor { adt: option, .. }) = self.machine.reads.lang_path(LangItem::OptionSome)? else {
            return Ok(false);
        };
        Ok(adt == option && self.inherent_method(Shape::Adt(adt), name, callee)?)
    }

    fn option_none(&mut self, e: ExprId) -> Result<bool, Stop> {
        let Expr::Path(path) = self.machine.body.expr(e)? else { return Ok(false) };
        Ok(self.machine.body.path(path)?.lang == Some(LangItem::OptionNone))
    }

    fn wave2_tail(&self, e: ExprId) -> Result<Option<ExprId>, Stop> {
        let Expr::Block { stmts, tail, .. } = self.machine.body.expr(e)? else { return Ok(Some(e)) };
        Ok(if stmts.len == 0 { tail } else { None })
    }

    fn uint_interval(&mut self, e: ExprId) -> Result<Option<(crate::ids::PatId, u128, u128)>, Stop> {
        let body = self.machine.body;
        let Expr::Binary { op, lhs, rhs } = body.expr(e)? else { return Ok(None) };
        let Expr::Local(local) = body.expr(lhs)? else { return Ok(None) };
        if !matches!(self.view(lhs), TyView::Uint(_)) || self.expr_ty(lhs)? != self.expr_ty(rhs)? {
            return Ok(None);
        }
        let Some(n) = self.uint_literal(rhs) else { return Ok(None) };
        let (lo, hi) = match op {
            BinOp::Lt if n > 0 => (0, n - 1), BinOp::Le => (0, n),
            BinOp::Gt if n < u128::MAX => (n + 1, u128::MAX), BinOp::Ge => (n, u128::MAX),
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::BitAnd | BinOp::BitOr
            | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Gt | BinOp::And
            | BinOp::Or => return Ok(None),
        };
        Ok(Some((local, lo, hi)))
    }

    fn manual_contains(&mut self, e: ExprId, receiver: ExprId, callee: ItemKey) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::MethodCall { name, args, .. } = body.expr(e)? else { return Ok(false) };
        let [predicate] = body.expr_list(args)? else { return Ok(false) };
        let Expr::Closure { params, body: closure_body, is_async: false, .. } = body.expr(*predicate)? else { return Ok(false) };
        let [param] = body.pat_list(params)? else { return Ok(false) };
        let Some(comparison) = self.wave2_tail(closure_body)? else { return Ok(false) };
        let Expr::Binary { op: BinOp::Eq, lhs, rhs } = body.expr(comparison)? else { return Ok(false) };
        let Expr::Unary { op: UnOp::Deref, operand } = body.expr(lhs)? else { return Ok(false) };
        if body.expr(operand)? != Expr::Local(*param)
            || !matches!(body.expr(rhs)?, Expr::Local(_) | Expr::Lit(Lit::Int(_) | Lit::Bool(_) | Lit::Char))
            || !matches!(self.view(lhs), TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_))
        {
            return Ok(false);
        }
        let Expr::MethodCall { receiver: slice, name: iter_name, args: iter_args, .. } = body.expr(receiver)? else { return Ok(false) };
        if method_tag(iter_name) != Some(MethodTag::Iter) || iter_args.len != 0 {
            return Ok(false);
        }
        let Some(iter) = self.callee(receiver) else { return Ok(false) };
        if !self.primitive_method(slice, iter_name, iter, false)? { return Ok(false) }
        let Some(Def::Fn(next)) = self.machine.reads.lang_path(LangItem::IteratorNext)? else { return Ok(false) };
        let Some(parent) = self.machine.reads.assoc_parent(next)? else { return Ok(false) };
        Ok(self.machine.reads.assoc_item(parent.container, name)?.is_some_and(|item| item.item == callee))
    }

    fn lint_uninit_vec(&mut self, receiver: ExprId, name: Name, callee: ItemKey, args: List, e: ExprId) -> Result<(), Stop> {
        let body = self.machine.body;
        let Some(capacity) = self.named_call(receiver, &["std", "vec", "Vec", "with_capacity"])? else { return Ok(()) };
        if capacity.len != 1 { return Ok(()); }
        let [new_len] = body.expr_list(args)? else { return Ok(()) };
        if !self.uint_literal(*new_len).is_some_and(|len| len != 0) { return Ok(()); }
        let TyView::Adt(adt, _) = self.view(receiver) else { return Ok(()) };
        if self.inherent_method(Shape::Adt(adt), name, callee)? {
            self.report_expr(Rule::UninitVec, e);
        }
        Ok(())
    }

    fn lint_redundant_locals(&mut self, stmt: Stmt) -> Result<(), Stop> {
        let body = self.machine.body;
        let Stmt::Let { pat, ty: None, init: Some(init), .. } = stmt else { return Ok(()) };
        let Expr::Local(old) = body.expr(init)? else { return Ok(()) };
        let (Pat::Bind { name: a, ann: aa, sub: None, .. }, Pat::Bind { name: b, ann: ba, sub: None, .. }) =
                (body.pat(pat)?, body.pat(old)?) else { return Ok(()) };
        if a == b && aa == ba && aa.by_ref.is_none()
            && matches!(self.view(init), TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_))
        {
            self.report(Rule::RedundantLocals, body.pat_range(pat));
        }
        Ok(())
    }
}

fn same_local(a: Expr, b: Expr) -> bool {
    matches!((a, b), (Expr::Local(a), Expr::Local(b)) if a == b)
}

fn numeric(ty: TyView) -> bool {
    matches!(ty, TyView::Int(_) | TyView::Uint(_) | TyView::Float(_))
}

fn primitive_copy(ty: TyView) -> bool {
    numeric(ty) || matches!(ty, TyView::Bool | TyView::Char | TyView::Ptr(..) | TyView::FnPtr(..) | TyView::FnDef(..))
}

fn statement_value(stmt: Stmt) -> Option<ExprId> {
    match stmt {
        Stmt::Let { init, .. } => init,
        Stmt::Expr { expr, .. } => Some(expr),
        Stmt::Item => None,
    }
}

// Target-independent sizes only. Pointer-sized integers and arbitrary ADTs need layout facts.
fn scalar_bytes(ty: TyView) -> Option<u8> {
    Some(match ty {
        TyView::Bool | TyView::Int(IntTy::I8) | TyView::Uint(UintTy::U8) => 1,
        TyView::Int(IntTy::I16) | TyView::Uint(UintTy::U16) => 2,
        TyView::Char | TyView::Int(IntTy::I32) | TyView::Uint(UintTy::U32) | TyView::Float(FloatTy::F32) => 4,
        TyView::Int(IntTy::I64) | TyView::Uint(UintTy::U64) | TyView::Float(FloatTy::F64) => 8,
        TyView::Int(IntTy::I128) | TyView::Uint(UintTy::U128) => 16,
        TyView::Int(IntTy::Bits(w)) => IntTy::Bits(w).storage_bytes(64),
        TyView::Uint(UintTy::Bits(w)) => UintTy::Bits(w).storage_bytes(64),
        TyView::Int(IntTy::Isize) | TyView::Uint(UintTy::Usize) | TyView::Float(FloatTy::F16 | FloatTy::F128)
        | TyView::Str | TyView::Never | TyView::Tuple(..) | TyView::Record(..) | TyView::Union(..) | TyView::Ref(..)
        | TyView::OutRef(..) | TyView::Ptr(..) | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..)
        | TyView::Adt(..) | TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. }
        | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(..) | TyView::Alias { .. }
        | TyView::Opaque(..) | TyView::Infer(..) | TyView::Error | TyView::ConstValue { .. }
        | TyView::ConstParam(..) | TyView::ConstInfer(..) | TyView::Dynamic(..) | TyView::ExTrait(..)
        | TyView::ExProj { .. } | TyView::ExAuto(..) | TyView::Foreign(..) => return None,
    })
}
