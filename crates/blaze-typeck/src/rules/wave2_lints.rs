//! Bounded late checks: each witness uses only a fixed number of immediate children.
//! Library methods are checked against resolved inherent/trait items, never ADT names.

use crate::body::{BinOp, Expr, Lit, Pat, Stmt, StructBase, UnOp};
use crate::error::Stop;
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

    fn binding(&mut self, local: Option<PatId>) {
        self.locals[self.bindings] = local;
        self.bindings += 1;
    }

    fn uses(&self, pat: PatId) -> bool {
        self.locals[..self.bindings].contains(&Some(pat))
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
            let e = pending[len];
            if !check.step() || !matches!(self.view(e),
                TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_))
            {
                return Ok(false);
            }
            let children = match self.machine.body.expr(e)? {
                Expr::Local(pat) => {
                    check.binding(Some(pat));
                    continue;
                }
                Expr::Path(_) if self.const_paths.get(e.ix()) == Some(&true) => {
                    check.binding(None);
                    continue;
                }
                Expr::Lit(_) => continue,
                Expr::Paren(inner) | Expr::Unary { op: UnOp::Not | UnOp::Neg, operand: inner } => [Some(inner), None],
                Expr::Binary { lhs, rhs, .. } => [Some(rhs), Some(lhs)],
                _ => return Ok(false),
            };
            for child in children.into_iter().flatten() {
                pending[len] = child;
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
            let work = pending[len];
            let mut push = |work| {
                pending[len] = work;
                len += 1;
            };
            match work {
                Work::Expr(e) => {
                    if !check.step() {
                        return Ok(false);
                    }
                    match body.expr(e)? {
                        Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Continue { .. } => {}
                        Expr::Paren(inner) | Expr::Ref { mutbl: Mutbl::Not, operand: inner } =>
                            push(Work::Expr(inner)),
                        Expr::Binary { lhs, rhs, .. } => {
                            push(Work::Expr(rhs));
                            push(Work::Expr(lhs));
                        }
                        Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                            if !matches!(body.expr(lhs)?, Expr::Local(pat) if !check.uses(pat)) {
                                return Ok(false);
                            }
                            push(Work::Expr(rhs));
                        }
                        Expr::If { cond, then, else_ } => {
                            if let Some(other) = else_ {
                                push(Work::Expr(other));
                            }
                            push(Work::Expr(then));
                            push(Work::Expr(cond));
                        }
                        Expr::Block { stmts, tail, .. } => {
                            if let Some(tail) = tail {
                                push(Work::Expr(tail));
                            }
                            push(Work::Stmts(body.stmt_list(stmts)?));
                        }
                        Expr::Call { callee, args } => {
                            push(Work::Args(args));
                            push(Work::Expr(callee));
                        }
                        Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } =>
                            push(Work::Args(elems)),
                        // Exits, mutable borrows, implicit receivers, and unhandled shapes end the proof.
                        _ => return Ok(false),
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
                        _ => return Ok(false),
                    };
                    push(Work::Stmts(rest));
                    if let Some(value) = value {
                        push(Work::Expr(value));
                    }
                }
                Work::Args(args) => push(Work::Exprs(body.expr_list(args)?)),
                Work::Exprs([expr, rest @ ..]) => {
                    push(Work::Exprs(rest));
                    push(Work::Expr(*expr));
                }
                Work::Stmts([]) | Work::Exprs([]) => {}
            }
        }
        Ok(true)
    }

    pub(super) fn wave2_expr(&mut self, e: ExprId, expr: Expr, mask: u128) -> Result<(), Stop> {
        use Rule::*;
        let body = self.machine.body;
        if enabled(mask, CharIndicesAsByteIndices)
            && let Expr::Match { scrutinee, arms } = expr
        {
            self.lint_char_indices(scrutinee, arms)?;
        }
        if enabled(mask, IfLetMutex)
            && let Expr::If { cond, then, else_ } = expr
            && let Expr::Let { init, .. } = body.expr(cond)?
            && let Some(receiver) = self.lock_receiver(init)?
            && (self.is_same_lock(receiver, then)?
                || if let Some(other) = else_ && body.edition < Edition::E2024 {
                    self.is_same_lock(receiver, other)?
                } else {
                    false
                })
        {
            self.report_expr(IfLetMutex, init);
        }
        match expr {
            Expr::Cast { operand, .. } => {
                let (from, to) = (self.view(operand), self.view(e));
                if enabled(mask, CastSliceDifferentSizes)
                    && let (TyView::Ptr(_, from), TyView::Ptr(_, to)) = (from, to)
                    && let (TyView::Slice(from), TyView::Slice(to)) = (self.machine.view(from), self.machine.view(to))
                    && let (Some(a), Some(b)) = (scalar_bytes(self.machine.view(from)), scalar_bytes(self.machine.view(to)))
                    && a != b
                {
                    self.report_expr(CastSliceDifferentSizes, e);
                }
                if self.expr_ty(operand) == self.expr_ty(e) {
                    if enabled(mask, TrivialNumericCasts) && numeric(from) {
                        self.report_expr(TrivialNumericCasts, e);
                    }
                    if enabled(mask, TrivialCasts) && matches!(from, TyView::Ref(..) | TyView::Ptr(..)) {
                        self.report_expr(TrivialCasts, e);
                    }
                }
                if enabled(mask, AsPtrCastMut)
                    && let (TyView::Ptr(Mutbl::Not, a), TyView::Ptr(Mutbl::Mut, b)) = (from, to)
                    && a == b
                    && let Expr::MethodCall { receiver, name, args, .. } = body.expr(operand)?
                    && method_tag(name) == Some(MethodTag::AsPtr) && args.len == 0
                    && let Some(callee) = self.callee(operand)
                    && self.primitive_method(receiver, name, callee, false)?
                {
                    self.report_expr(AsPtrCastMut, e);
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                if enabled(mask, UnconditionalPanic) && matches!(op, BinOp::Div | BinOp::Rem)
                    && matches!(self.view(lhs), TyView::Int(_) | TyView::Uint(_))
                    && self.expr_ty(lhs) == self.expr_ty(rhs) && self.uint_literal(rhs) == Some(0)
                {
                    self.report_expr(UnconditionalPanic, e);
                }
                if matches!(op, BinOp::And | BinOp::Or)
                    && mask & (ImpossibleComparisons.bit() | RedundantComparisons.bit()) != 0
                    && let (Some((a, lo1, hi1)), Some((b, lo2, hi2))) =
                        (self.uint_interval(lhs)?, self.uint_interval(rhs)?)
                    && a == b
                {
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
                if let Expr::Binary { op: BinOp::Lt, lhs: a, rhs: b } = body.expr(cond)?
                    && matches!(self.view(a), TyView::Uint(_)) && self.expr_ty(a) == self.expr_ty(b)
                    && let Some(then) = self.wave2_tail(then)?
                    && let Some(other) = self.wave2_tail(other)?
                    && self.uint_literal(other) == Some(0)
                    && let Expr::Binary { op: BinOp::Sub, lhs, rhs } = body.expr(then)?
                    && same_local(body.expr(a)?, body.expr(lhs)?)
                    && same_local(body.expr(b)?, body.expr(rhs)?)
                {
                    self.report_expr(InvertedSaturatingSub, e);
                }
            }
            Expr::Array { elems } if enabled(mask, SingleRangeInVecInit) => {
                if let [range] = body.expr_list(elems)?
                    && let Expr::Struct { path, .. } = body.expr(*range)?
                    && body.path(path)?.lang == Some(LangItem::Range)
                {
                    self.report_expr(SingleRangeInVecInit, e);
                }
            }
            Expr::Match { scrutinee, .. } if enabled(mask, IterNextLoop) => {
                if let Some(args) = self.is_lang_call(scrutinee, LangItem::IntoIterIntoIter)?
                    && let [input] = body.expr_list(args)?
                    && let Some(callee) = self.wave2_callee(*input)?
                    && self.machine.reads.lang_path(LangItem::IteratorNext)? == Some(Def::Fn(callee))
                {
                    self.report_expr(IterNextLoop, *input);
                }
            }
            Expr::Unary { op: UnOp::Deref, operand } if enabled(mask, NotUnsafePtrArgDeref) => {
                if let Expr::Local(local) = body.expr(operand)?
                    && self.raw_ptr_params.get(local.ix()) == Some(&true)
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
                if let TyView::Array(_, len) = self.view(e)
                    && matches!(self.machine.view(len), TyView::ConstValue { bits: 0, .. })
                    && matches!(body.expr(elem)?, Expr::Call { .. } | Expr::MethodCall { .. })
                    && let Some(callee) = self.callee(elem)
                    && self.machine.reads.const_call(body.owner, callee)? == ConstCallStatus::NotConst
                {
                    self.report_expr(ZeroRepeatSideEffects, e);
                }
            }
            Expr::Struct { fields, base: StructBase::Expr(base), .. }
                if enabled(mask, UnnecessaryStructInitialization) && fields.len == 0
                    && self.expr_ty(base) == self.expr_ty(e) =>
            {
                self.report_expr(UnnecessaryStructInitialization, e);
            }
            _ => {}
        }
        Ok(())
    }

    pub(super) fn wave2_method(
        &mut self, e: ExprId, receiver: ExprId, callee: ItemKey, tag: MethodTag, mask: u128,
    ) -> Result<(), Stop> {
        use Rule::*;
        let body = self.machine.body;
        let Expr::MethodCall { name, args, .. } = body.expr(e)? else { return Ok(()) };
        if enabled(mask, PanickingUnwrap) && self.option_method(receiver, name, callee)?
            && self.option_none(receiver)?
        {
            self.report_expr(PanickingUnwrap, e);
        }
        if enabled(mask, OptionZipNone) && self.option_method(receiver, name, callee)?
            && let [arg] = body.expr_list(args)? && self.option_none(*arg)?
        {
            self.report_expr(OptionZipNone, e);
        }
        if enabled(mask, ConstIsEmpty) && args.len == 0
            && matches!(body.expr(receiver)?, Expr::Lit(Lit::Str))
            && self.primitive_method(receiver, name, callee, true)?
        {
            self.report_expr(ConstIsEmpty, e);
        }
        if mask & (IterOnEmptyCollections.bit() | IterOnSingleItems.bit()) != 0
            && args.len == 0 && self.primitive_method(receiver, name, callee, false)?
            && let TyView::Array(_, len) = self.peel_refs(receiver)
            && let TyView::ConstValue { bits, .. } = self.machine.view(len)
        {
            if enabled(mask, IterOnEmptyCollections) && bits == 0 {
                self.report_expr(IterOnEmptyCollections, e);
            }
            if enabled(mask, IterOnSingleItems) && bits == 1 {
                self.report_expr(IterOnSingleItems, e);
            }
        }
        if enabled(mask, ZstOffset) && args.len == 1
            && let TyView::Ptr(mutbl, inner) = self.view(receiver)
            && matches!(self.machine.view(inner), TyView::Tuple(items) if self.machine.ty.list_len(items) == 0)
            && self.inherent_method(Shape::Ptr(mutbl), name, callee)?
        {
            self.report_expr(ZstOffset, e);
        }
        if enabled(mask, SearchIsSome) && args.len == 0
            && self.option_method(receiver, name, callee)?
            && let Expr::MethodCall { receiver: text, name: search, args, .. } = body.expr(receiver)?
            && matches!(method_tag(search), Some(MethodTag::Find | MethodTag::Rfind)) && args.len == 1
            && let Some(search_callee) = self.callee(receiver)
            && self.primitive_method(text, search, search_callee, true)?
        {
            self.report_expr(SearchIsSome, e);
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
        if enabled(mask, UninitVec) && args.len == 1
            && let Some(capacity) = self.named_call(receiver, &["std", "vec", "Vec", "with_capacity"])?
            && capacity.len == 1
            && let [new_len] = body.expr_list(args)?
            && self.uint_literal(*new_len).is_some_and(|len| len != 0)
            && let TyView::Adt(adt, _) = self.view(receiver)
            && self.inherent_method(Shape::Adt(adt), name, callee)?
        {
            self.report_expr(UninitVec, e);
        }
        if enabled(mask, UnitReturnExpectingOrd)
            && let [key] = body.expr_list(args)?
            && let Expr::Closure { body: value, is_async: false, .. } = body.expr(*key)?
            && self.is_unit(value)
            && self.primitive_method(receiver, name, callee, false)?
        {
            self.report_expr(UnitReturnExpectingOrd, *key);
        }
        Ok(())
    }

    pub(super) fn wave2_stmt(&mut self, stmt: Stmt, mask: u128) -> Result<(), Stop> {
        let body = self.machine.body;
        if enabled(mask, Rule::RedundantLocals)
            && let Stmt::Let { pat, ty: None, init: Some(init), .. } = stmt
            && let Expr::Local(old) = body.expr(init)?
            && let (Pat::Bind { name: a, ann: aa, sub: None, .. }, Pat::Bind { name: b, ann: ba, sub: None, .. }) =
                (body.pat(pat)?, body.pat(old)?)
            && a == b && aa == ba && aa.by_ref.is_none()
            && matches!(self.view(init), TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_))
        {
            self.report(Rule::RedundantLocals, body.pat_range(pat));
        }
        if enabled(mask, Rule::UnusedResults)
            && let Stmt::Expr { expr, semi: true } = stmt
            && matches!(body.expr(expr)?, Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Binary { .. })
            && matches!(self.view(expr), TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_))
        {
            self.report_expr(Rule::UnusedResults, expr);
        }
        if enabled(mask, Rule::LetUnderscoreLock)
            && let Stmt::Let { pat, init: Some(init), .. } = stmt
            && body.pat(pat)? == Pat::Wild
            && self.lock_receiver(init)?.is_some()
        {
            self.report_expr(Rule::LetUnderscoreLock, init);
        }
        if enabled(mask, Rule::UnusedIoAmount)
            && let Stmt::Expr { expr, semi: true } = stmt
            && let Some(call) = self.unwrapped(expr)?
            && self.io_method(call)?
        {
            self.report_expr(Rule::UnusedIoAmount, expr);
        }
        Ok(())
    }

    fn written_path(&self, e: ExprId, names: &[&str]) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::Path(path) = body.expr(e)? else { return Ok(false) };
        let segments = body.segment_list(body.path(path)?.segments)?;
        let segments = if segments.first().is_some_and(|s| s.name == Name::of("{{root}}")) {
            &segments[1..]
        } else {
            segments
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
        if let Expr::Struct { path, .. } = body.expr(e)?
            && body.path(path)?.lang == Some(LangItem::RangeFrom)
        {
            return Ok(true);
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
        let TyView::Adt(mutex, _) = self.peel_refs(receiver) else { return Ok(None) };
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
        Ok(match body.expr(branch)? {
            Expr::Block { stmts, tail, .. } => match body.stmt_list(stmts)?.first() {
                Some(&stmt) => statement_value(body.stmt(stmt)?),
                None => tail,
            },
            _ => Some(branch),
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
                let mutbl = match method_tag(name) {
                    Some(MethodTag::Read) if self.named_call(receiver, &["std", "io", "stdin"])?.is_some() =>
                        Mutbl::Mut,
                    Some(MethodTag::Write) if self.named_call(receiver, &["std", "io", "stdout"])?.is_some()
                        || self.named_call(receiver, &["std", "io", "stderr"])?.is_some() =>
                        Mutbl::Not,
                    _ => return Ok(false),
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
            _ => return Ok(false),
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
            _ => return Ok(()),
        };
        if let (Some(first), Some(next)) = (statement_value(body.stmt(first)?), next) {
            let first = self.unwrapped(first)?.unwrap_or(first);
            let next = self.unwrapped(next)?.unwrap_or(next);
            if let Expr::MethodCall { receiver: stdin, name, args, .. } = body.expr(first)?
                && name == Name::of("read_line")
                && self.named_call(stdin, &["std", "io", "stdin"])?.is_some()
                && let [buffer] = body.expr_list(args)?
                && let Expr::Ref { mutbl: Mutbl::Mut, operand } = body.expr(*buffer)?
                && let Expr::MethodCall { receiver, name, args, .. } = body.expr(next)?
                && name == Name::of("parse") && args.len == 0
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
        self.raw_ptr_params.resize(body.pats.len(), false);
        for &param in body.params {
            self.raw_ptr_params[param.ix()] = true;
        }
        Ok(())
    }

    fn wave2_call(&mut self, e: ExprId, callee: ExprId, args: List, mask: u128) -> Result<(), Stop> {
        use Rule::*;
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
                && let (TyView::Adt(from, a), TyView::Adt(to, b)) = (ty, self.view(e))
                && from == to && self.adt_named(from, Name::of("Vec"))?
                && self.machine.ty.list_len(a) != 0 && self.machine.ty.list_len(b) != 0
                && let (a, b) = (self.machine.ty.list_get(a, 0), self.machine.ty.list_get(b, 0))
                && let (Some(a), Some(b)) = (
                    scalar_bytes(self.machine.view(a)), scalar_bytes(self.machine.view(b)),
                )
                && a != b
            {
                self.report_expr(UnsoundCollectionTransmute, e);
            }
        }
        if enabled(mask, SizeOfInElementCount)
            && let [src, dst, count] = args
            && (self.ptr_call(callee, "copy")? || self.ptr_call(callee, "copy_nonoverlapping")?)
            && let (TyView::Ptr(_, a), TyView::Ptr(Mutbl::Mut, b)) = (self.view(*src), self.view(*dst))
            && a == b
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
        if let Some(args) = self.is_lang_call(scrutinee, LangItem::IntoIterIntoIter)?
            && let [enumerate] = body.expr_list(args)?
            && let Expr::MethodCall { receiver: chars, name, args, .. } = body.expr(*enumerate)?
            && name == Name::of("enumerate") && args.len == 0
            && let Some(callee) = self.callee(*enumerate)
            && self.iterator_method(name, callee)?
            && let Expr::MethodCall { receiver: string, name, args, .. } = body.expr(chars)?
            && name == Name::of("chars") && args.len == 0
            && let Some(callee) = self.callee(chars)
            && self.primitive_method(string, name, callee, true)?
            && let [arm] = body.arm_list(arms)?
            && let Expr::Loop { body: inner } = body.expr(arm.body)?
            && let Some(next) = self.first_wave2_expr(inner)?
            && let Expr::Match { scrutinee, arms } = body.expr(next)?
            && self.is_lang_call(scrutinee, LangItem::IteratorNext)?.is_some()
            && let [_, some] = body.arm_list(arms)?
            && let Pat::TupleStruct { elems, .. } = body.pat(some.pat)?
            && let [pair] = body.pat_list(elems)?
            && let Pat::Tuple { elems, rest: None } = body.pat(*pair)?
            && let [index_pat, _] = body.pat_list(elems)?
            && let Some(indexed) = self.first_wave2_expr(some.body)?
            && let Expr::Index { base, index } = body.expr(indexed)?
            && same_local(body.expr(string)?, body.expr(base)?)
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
        Ok(match self.machine.body.expr(e)? {
            Expr::MethodCall { .. } => self.callee(e),
            Expr::Call { callee, .. } => match self.view(callee) {
                TyView::FnDef(item, _) => Some(item),
                _ => None,
            },
            _ => None,
        })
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
        Ok(match self.machine.body.expr(e)? {
            Expr::Block { stmts, tail, .. } if stmts.len == 0 => tail,
            Expr::Block { .. } => None,
            _ => Some(e),
        })
    }

    fn uint_interval(&mut self, e: ExprId) -> Result<Option<(crate::ids::PatId, u128, u128)>, Stop> {
        let body = self.machine.body;
        let Expr::Binary { op, lhs, rhs } = body.expr(e)? else { return Ok(None) };
        let Expr::Local(local) = body.expr(lhs)? else { return Ok(None) };
        if !matches!(self.view(lhs), TyView::Uint(_)) || self.expr_ty(lhs) != self.expr_ty(rhs) {
            return Ok(None);
        }
        let Some(n) = self.uint_literal(rhs) else { return Ok(None) };
        let (lo, hi) = match op {
            BinOp::Lt if n > 0 => (0, n - 1), BinOp::Le => (0, n),
            BinOp::Gt if n < u128::MAX => (n + 1, u128::MAX), BinOp::Ge => (n, u128::MAX),
            _ => return Ok(None),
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
        _ => return None,
    })
}
