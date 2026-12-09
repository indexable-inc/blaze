//! Clippy predicates over settled primitive operations, bindings and resolved methods.

use crate::body::{BinOp, Expr, Lit, Pat, Stmt, StructBase, UnOp};
use crate::columns::AdjustKind;
use crate::error::Stop;
use crate::ids::{ExprId, IntTy, ItemKey, LangItem, List, Mutbl, Name, PatId, PathIdx, UintTy};
use crate::ty::{TyView, TypeCtx};
use crate::world::{AdtKind, Def, Shape, World};

use super::dispatch::{MethodTag, Pass, Rule, enabled, method_tag};

impl<W: World, C: TypeCtx> Pass<'_, '_, '_, '_, '_, W, C> {
    pub(super) fn dispatch_expr(&mut self, e: ExprId, expr: Expr, mask: u128) -> Result<(), Stop> {
        let wave2 = mask & super::dispatch::WAVE2_BODY_RULES;
        if wave2 != 0 {
            self.wave2_expr(e, expr, wave2)?;
        }
        let body = self.machine.body;
        match expr {
            Expr::Binary { op, lhs, rhs } => self.lint_binary(e, op, lhs, rhs, mask)?,
            Expr::Assign { lhs, rhs } => {
                if same_local(body.expr(lhs)?, body.expr(rhs)?) && scalar(self.view(lhs)) {
                    self.report_expr(Rule::SelfAssignment, e);
                }
            }
            Expr::AssignOp { op, lhs, rhs } => {
                if integer(self.view(lhs))
                    && let Expr::Binary { op: inner, lhs: repeated, rhs: other } = body.expr(rhs)?
                    && inner == op
                    && same_local(body.expr(lhs)?, body.expr(repeated)?)
                    && matches!(body.expr(other)?, Expr::Lit(_) | Expr::Local(_))
                {
                    self.report_expr(Rule::MisrefactoredAssignOp, e);
                }
            }
            Expr::Cast { operand, .. } => {
                if enabled(mask, Rule::UnnecessaryCast)
                    && self.expr_ty(e) == self.expr_ty(operand)
                    && matches!(body.expr(operand)?, Expr::Local(_))
                    && matches!(self.view(e), TyView::Int(_) | TyView::Uint(_) | TyView::Float(_))
                {
                    self.report_expr(Rule::UnnecessaryCast, e);
                }
                if enabled(mask, Rule::CastAbsToUnsigned)
                    && matches!(self.view(e), TyView::Uint(_))
                    && let Expr::MethodCall { receiver, name, args, .. } = body.expr(operand)?
                    && args.len == 0
                    && method_tag(name) == Some(MethodTag::Abs)
                    && let TyView::Int(int) = self.view(receiver)
                    && matches!(self.view(operand), TyView::Int(result) if result == int)
                    && let Some(callee) = self.callee(operand)
                    && self.machine.reads.inherent(Shape::Int(int), name)?
                        .iter().any(|item| item.item == callee)
                {
                    self.report_expr(Rule::CastAbsToUnsigned, e);
                }
            }
            Expr::Index { base, index } => {
                if let Some(idx) = self.uint_literal(index) {
                    let mut ty = self.view(base);
                    if let TyView::Ref(_, inner) = ty {
                        ty = self.machine.view(inner);
                    }
                    if let TyView::Array(_, len) = ty
                        && let TyView::ConstValue { bits, .. } = self.machine.view(len)
                        && idx >= bits
                    {
                        self.report_expr(Rule::OutOfBoundsIndexing, e);
                    }
                }
            }
            Expr::Loop { body: inner } => {
                let first = match body.expr(inner)? {
                    Expr::Block { stmts, tail, .. } => match body.stmt_list(stmts)?.first() {
                        Some(&stmt) => match body.stmt(stmt)? {
                            Stmt::Expr { expr, .. } => Some(expr),
                            _ => None,
                        },
                        None => tail,
                    },
                    _ => Some(inner),
                };
                if let Some(first) = first {
                    let exits = match body.expr(first)? {
                        Expr::Break { value: None, target } => target == e,
                        Expr::Return { value: None } => true,
                        _ => false,
                    };
                    if exits {
                        self.report_expr(Rule::NeverLoop, e);
                    }
                }
            }
            Expr::Match { scrutinee, arms } => self.lint_match(e, scrutinee, arms, mask)?,
            Expr::Struct { path, fields, base: StructBase::None } => {
                if enabled(mask, Rule::AlmostCompleteRange)
                    && body.path(path)?.lang == Some(LangItem::Range)
                    && let [start, end] = body.field_init_list(fields)?
                    && start.name == Name::of("start") && end.name == Name::of("end")
                    && matches!(self.view(start.expr), TyView::Char)
                    && matches!(self.view(end.expr), TyView::Char)
                    && matches!(
                        (self.text(body.expr_range(start.expr)), self.text(body.expr_range(end.expr))),
                        (Some("'a'"), Some("'z'")) | (Some("'A'"), Some("'Z'")) | (Some("'0'"), Some("'9'"))
                    )
                {
                    self.report_expr(Rule::AlmostCompleteRange, e);
                }
            }
            Expr::Call { .. } => {
                if self.vec_macro(e)? && self.adjusted_to_slice(e) {
                    self.report_expr(Rule::UselessVec, e);
                }
            }
            Expr::Ref { operand, .. } => {
                if self.adjusted_to_slice(e) && !self.adjusted_to_slice(operand) && self.vec_macro(operand)? {
                    self.report_expr(Rule::UselessVec, operand);
                }
            }
            Expr::If { cond, then, else_ } => {
                if enabled(mask, Rule::ManualStrip) && self.manual_strip(cond, then)? {
                    self.report_expr(Rule::ManualStrip, e);
                }
                if let Expr::Let { pat, init } = body.expr(cond)? {
                    match body.pat(pat)? {
                        Pat::Lit(Lit::Bool(_)) if matches!(self.view(init), TyView::Bool)
                            && enabled(mask, Rule::RedundantPatternMatching) =>
                        {
                            self.report_expr(Rule::RedundantPatternMatching, cond);
                        }
                        Pat::Lit(Lit::Char) if matches!(self.view(init), TyView::Char)
                            && enabled(mask, Rule::EquatableIfLet) =>
                        {
                            self.report_expr(Rule::EquatableIfLet, cond);
                        }
                        Pat::TupleStruct { path, elems, rest: None }
                            if enabled(mask, Rule::OptionIfLetElse)
                                && else_.is_some()
                                && matches!(self.view(init), TyView::Adt(..)) =>
                        {
                            if let TyView::Adt(adt, _) = self.view(init)
                                && let Some(Def::Ctor { adt: option, .. }) =
                                    self.machine.reads.lang_path(LangItem::OptionSome)?
                                && adt == option && self.is_some_pattern(path)?
                                && let [binding] = body.pat_list(elems)?
                                && matches!(body.pat(*binding)?, Pat::Bind { sub: None, .. })
                            {
                                self.report_expr(Rule::OptionIfLetElse, e);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn lint_match(&mut self, e: ExprId, scrutinee: ExprId, arms: List, mask: u128) -> Result<(), Stop> {
        let body = self.machine.body;
        if enabled(mask, Rule::ManualMemcpy) && self.manual_memcpy(scrutinee, arms)? {
            self.report_expr(Rule::ManualMemcpy, e);
        }
        if enabled(mask, Rule::SignificantDropInScrutinee) && self.lock_temporary(scrutinee)? {
            self.report_expr(Rule::SignificantDropInScrutinee, scrutinee);
        }
        let [first, second] = body.arm_list(arms)? else { return Ok(()) };
        if first.guard.is_some() || second.guard.is_some() {
            return Ok(());
        }
        let first_pat = body.pat(first.pat)?;
        let second_pat = body.pat(second.pat)?;
        if enabled(mask, Rule::MatchBool) && matches!(self.view(scrutinee), TyView::Bool)
            && matches!((first_pat, second_pat),
                (Pat::Lit(Lit::Bool(true)), Pat::Lit(Lit::Bool(false)))
                | (Pat::Lit(Lit::Bool(false)), Pat::Lit(Lit::Bool(true))))
        {
            self.report_expr(Rule::MatchBool, e);
        }
        if enabled(mask, Rule::SingleMatch) && matches!(first_pat, Pat::Lit(_))
            && matches!(second_pat, Pat::Wild)
            && matches!(body.expr(second.body)?, Expr::Block { stmts, tail: None, .. } if stmts.len == 0)
        {
            self.report_expr(Rule::SingleMatch, e);
        }
        Ok(())
    }

    fn lint_binary(&mut self, e: ExprId, op: BinOp, lhs: ExprId, rhs: ExprId, mask: u128) -> Result<(), Stop> {
        let body = self.machine.body;
        let (left, right) = (body.expr(lhs)?, body.expr(rhs)?);
        let (left_ty, right_ty) = (self.view(lhs), self.view(rhs));
        if enabled(mask, Rule::CmpOwned)
            && matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
            && ((self.is_str(rhs) && self.owned_string_conversion(lhs)?)
                || (self.is_str(lhs) && self.owned_string_conversion(rhs)?))
        {
            self.report_expr(Rule::CmpOwned, e);
        }
        if enabled(mask, Rule::LenZero)
            && (self.len_zero(op, lhs, rhs)? || self.len_zero(reverse(op), rhs, lhs)?)
        {
            self.report_expr(Rule::LenZero, e);
        }
        if enabled(mask, Rule::EqOp) && same_local(left, right) && reflexive(left_ty)
            && matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                | BinOp::Sub | BinOp::BitXor | BinOp::And | BinOp::Or)
        {
            self.report_expr(Rule::EqOp, e);
        }
        if enabled(mask, Rule::BoolComparison) && matches!(op, BinOp::Eq | BinOp::Ne)
            && matches!((left_ty, right_ty), (TyView::Bool, TyView::Bool))
            && (matches!(left, Expr::Lit(Lit::Bool(_))) ^ matches!(right, Expr::Lit(Lit::Bool(_))))
        {
            self.report_expr(Rule::BoolComparison, e);
        }
        if !integer(left_ty) || !integer(right_ty) || self.expr_ty(lhs) != self.expr_ty(rhs) {
            return Ok(());
        }
        let (left_num, right_num) = (self.uint_literal(lhs), self.uint_literal(rhs));
        if enabled(mask, Rule::ErasingOp) && matches!(op, BinOp::Mul | BinOp::BitAnd)
            && (left_num == Some(0) || right_num == Some(0))
        {
            self.report_expr(Rule::ErasingOp, e);
        }
        if enabled(mask, Rule::AbsurdExtremeComparisons) && (
            extreme(op, left_ty, right_num) || extreme(reverse(op), right_ty, left_num)
        ) {
            self.report_expr(Rule::AbsurdExtremeComparisons, e);
        }
        if enabled(mask, Rule::IneffectiveBitMask) && matches!(left_ty, TyView::Uint(_))
            && let Some(bound) = right_num
            && let Expr::Binary { op: BinOp::BitOr, rhs: bits, .. } = left
            && let Some(bits) = self.uint_literal(bits)
            && bits != 0
            && let Some(boundary) = match op {
                BinOp::Gt | BinOp::Le => bound.checked_add(1),
                BinOp::Ge | BinOp::Lt => Some(bound),
                _ => None,
            }
            && bits.leading_zeros() + boundary.trailing_zeros() >= u128::BITS
        {
            self.report_expr(Rule::IneffectiveBitMask, e);
        }
        Ok(())
    }

    pub(super) fn dispatch_method(
        &mut self, e: ExprId, receiver: ExprId, callee: ItemKey, tag: MethodTag, mask: u128,
    ) -> Result<(), Stop> {
        let wave2 = mask & super::dispatch::WAVE2_BODY_RULES;
        if wave2 != 0 {
            self.wave2_method(e, receiver, callee, tag, wave2)?;
        }
        let body = self.machine.body;
        if enabled(mask, Rule::SingleCharPattern)
            && let Expr::MethodCall { name, args, .. } = body.expr(e)?
            && let [arg] = body.expr_list(args)?
            && matches!(body.expr(*arg)?, Expr::Lit(Lit::Str))
            && self.text(body.expr_range(*arg)).is_some_and(single_char_string)
            && self.primitive_method(receiver, name, callee, true)?
        {
            self.report_expr(Rule::SingleCharPattern, e);
        }
        if mask & (Rule::IterNth.bit() | Rule::IterCount.bit()) != 0
            && let Expr::MethodCall { receiver: sequence, name, args, .. } = body.expr(receiver)?
            && args.len == 0
            && method_tag(name) == Some(MethodTag::Iter)
            && let Some(iter) = self.callee(receiver)
            && self.primitive_method(sequence, name, iter, false)?
            && let Some(Def::Fn(next)) = self.machine.reads.lang_path(LangItem::IteratorNext)?
            && let Some(parent) = self.machine.reads.assoc_parent(next)?
            && let Expr::MethodCall { name, .. } = body.expr(e)?
            && self.machine.reads.assoc_item(parent.container, name)?
                .is_some_and(|item| item.item == callee)
        {
            self.report_expr(if tag == MethodTag::Nth { Rule::IterNth } else { Rule::IterCount }, e);
        }
        if mask & (Rule::OrThenUnwrap.bit() | Rule::OrFunCall.bit() | Rule::ExpectFunCall.bit()) != 0
            && let TyView::Adt(adt, _) = self.view(receiver)
            && let Some(Def::Ctor { adt: option, .. }) = self.machine.reads.lang_path(LangItem::OptionSome)?
            && adt == option
            && let Expr::MethodCall { name, args, .. } = body.expr(e)?
            && self.inherent_method(Shape::Adt(adt), name, callee)?
        {
            if enabled(mask, Rule::OrThenUnwrap)
                && let Expr::MethodCall { name, args, .. } = body.expr(receiver)?
                && args.len == 1
                && method_tag(name) == Some(MethodTag::Or)
                && let Some(or) = self.callee(receiver)
                && self.inherent_method(Shape::Adt(adt), name, or)?
            {
                self.report_expr(Rule::OrThenUnwrap, e);
            }
            if let [argument] = body.expr_list(args)? {
                let argument = match body.expr(*argument)? {
                    Expr::Ref { operand, .. } => operand,
                    _ => *argument,
                };
                if matches!(body.expr(argument)?, Expr::Call { .. } | Expr::MethodCall { .. }) {
                    if enabled(mask, Rule::OrFunCall) {
                        self.report_expr(Rule::OrFunCall, e);
                    }
                    if enabled(mask, Rule::ExpectFunCall) {
                        self.report_expr(Rule::ExpectFunCall, e);
                    }
                }
            }
        }
        if tag != MethodTag::Clone || self.expr_ty(e) != self.expr_ty(receiver) {
            return Ok(());
        }
        let view = self.view(receiver);
        let rule = if matches!(view, TyView::Ref(Mutbl::Not, _)) && enabled(mask, Rule::NoopMethodCall) {
            Rule::NoopMethodCall
        } else if scalar(view) && enabled(mask, Rule::CloneOnCopy) {
            Rule::CloneOnCopy
        } else { return Ok(()); };
        if let Some(trait_) = self.machine.reads.lang_item(LangItem::Clone)?
            && self.machine.reads.assoc_item(trait_, Name::of("clone"))?.is_some_and(|item| item.item == callee)
        {
            self.report_expr(rule, e);
        }
        Ok(())
    }

    fn len_zero(&mut self, op: BinOp, len: ExprId, bound: ExprId) -> Result<bool, Stop> {
        let equivalent = match self.uint_literal(bound) {
            Some(0) => matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Gt | BinOp::Le),
            Some(1) => matches!(op, BinOp::Lt | BinOp::Ge),
            _ => false,
        };
        if equivalent
            && let Expr::MethodCall { receiver, name, args, .. } = self.machine.body.expr(len)?
            && args.len == 0
            && method_tag(name) == Some(MethodTag::Len)
            && let Some(callee) = self.callee(len)
        {
            return self.primitive_method(receiver, name, callee, false);
        }
        Ok(false)
    }

    pub(super) fn lint_local_block(&mut self, stmts: List, tail: Option<ExprId>, mask: u128) -> Result<(), Stop> {
        let body = self.machine.body;
        let stmts = body.stmt_list(stmts)?;
        if enabled(mask, Rule::RedundantClone)
            && let Some(tail) = tail
            && let Expr::MethodCall { receiver, name, args, .. } = body.expr(tail)?
            && method_tag(name) == Some(MethodTag::Clone) && args.len == 0
            && let Expr::Local(local) = body.expr(receiver)?
            && self.used[local.ix()] == 1
            && matches!(self.view(receiver), TyView::Adt(..))
            && self.expr_ty(tail) == self.expr_ty(receiver)
            && let Some(clone) = self.machine.reads.lang_item(LangItem::Clone)?
            && self.machine.reads.assoc_item(clone, name)?.is_some_and(|item| Some(item.item) == self.callee(tail))
        {
            for &stmt in stmts {
                if matches!(body.stmt(stmt)?, Stmt::Let { pat, init: Some(_), .. } if pat == local)
                    && matches!(body.pat(local)?, Pat::Bind { sub: None, .. })
                {
                    self.report_expr(Rule::RedundantClone, tail);
                    break;
                }
            }
        }
        if enabled(mask, Rule::CollectionIsNeverRead) {
            for (i, &stmt) in stmts.iter().enumerate() {
                let Stmt::Let { pat, init: Some(init), .. } = body.stmt(stmt)? else { continue };
                if !matches!(body.pat(pat)?, Pat::Bind { sub: None, .. })
                    || !self.named_adt(init, "Vec")?
                {
                    continue;
                }
                let mut writes = 0;
                for &stmt in &stmts[i + 1..] {
                    let Stmt::Expr { expr, semi: true } = body.stmt(stmt)? else { break };
                    let Expr::MethodCall { receiver, name, args, .. } = body.expr(expr)? else { break };
                    if name != Name::of("push") || args.len != 1
                        || body.expr(receiver)? != Expr::Local(pat)
                        || !self.inherent_on_adt(receiver, name, expr)?
                        || !matches!(self.view(expr), TyView::Tuple(items) if self.machine.list(items).is_empty())
                    {
                        break;
                    }
                    writes += 1;
                }
                if writes != 0 && self.used[pat.ix()] == writes {
                    self.report(Rule::CollectionIsNeverRead, body.pat_range(pat));
                }
            }
        }
        Ok(())
    }

    fn is_some_pattern(&self, path: PathIdx) -> Result<bool, Stop> {
        let body = self.machine.body;
        let path = body.path(path)?;
        Ok(path.lang == Some(LangItem::OptionSome)
            || body.segment_list(path.segments)?.last().is_some_and(|s| s.name == Name::of("Some")))
    }

    fn named_adt(&mut self, e: ExprId, name: &str) -> Result<bool, Stop> {
        let TyView::Adt(item, _) = self.peel_refs(e) else { return Ok(false) };
        Ok(self.machine.reads.adt_header(item)?.is_some_and(|adt| {
            adt.kind == AdtKind::Struct && adt.variants.contains(Name::of(name))
        }))
    }

    fn is_str(&mut self, e: ExprId) -> bool {
        matches!(self.peel_refs(e), TyView::Str)
    }

    pub(super) fn peel_refs(&mut self, e: ExprId) -> TyView {
        let mut ty = self.view(e);
        while let TyView::Ref(_, inner) = ty {
            ty = self.machine.view(inner);
        }
        ty
    }

    fn inherent_on_adt(&mut self, receiver: ExprId, name: Name, call: ExprId) -> Result<bool, Stop> {
        let (TyView::Adt(item, _), Some(callee)) = (self.peel_refs(receiver), self.callee(call)) else {
            return Ok(false);
        };
        self.inherent_method(Shape::Adt(item), name, callee)
    }

    fn owned_string_conversion(&mut self, e: ExprId) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::MethodCall { receiver, name, args, .. } = body.expr(e)? else { return Ok(false) };
        Ok(args.len == 0 && self.callee(e).is_some()
            && matches!(method_tag(name), Some(MethodTag::ToString | MethodTag::ToOwned))
            && self.is_str(receiver) && self.named_adt(e, "String")?)
    }

    fn adjusted_to_slice(&mut self, e: ExprId) -> bool {
        let adjust = &self.machine.adjust;
        let rows = adjust.column::<2>();
        let slice = adjust.rows_rev(e).find_map(|i| {
            matches!(adjust.column::<1>()[i], AdjustKind::Deref { overloaded: Some(_) }).then_some(rows[i])
        });
        slice.is_some_and(|ty| matches!(self.machine.view(ty), TyView::Slice(_)))
    }

    fn vec_macro(&mut self, e: ExprId) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::Call { callee, .. } = body.expr(e)? else { return Ok(false) };
        let Expr::Path(path) = body.expr(callee)? else { return Ok(false) };
        let path = body.path(path)?;
        let segments = body.segment_list(path.segments)?;
        let expanded_vec = segments.last().is_some_and(|s| {
            s.name == Name::of("from_elem") || s.name == Name::of("box_assume_init_into_vec_unsafe")
        });
        let macro_spelling = self.text(body.expr_range(e)).is_some_and(|text| {
            text.split_once('!').is_some_and(|(path, _)| path.trim_end().rsplit("::").next() == Some("vec"))
        });
        Ok((expanded_vec || macro_spelling) && self.callee(e).is_some() && self.named_adt(e, "Vec")?)
    }

    fn lock_temporary(&mut self, scrutinee: ExprId) -> Result<bool, Stop> {
        let body = self.machine.body;
        let mut e = scrutinee;
        loop {
            match body.expr(e)? {
                Expr::Paren(inner) | Expr::Unary { op: UnOp::Deref, operand: inner }
                | Expr::Field { base: inner, .. } | Expr::TupleField { base: inner, .. } => e = inner,
                Expr::MethodCall { receiver, name, args, .. } if args.len == 0 => {
                    if matches!(method_tag(name), Some(MethodTag::Lock | MethodTag::Read | MethodTag::Write))
                        && (self.named_adt(receiver, "Mutex")? || self.named_adt(receiver, "RwLock")?)
                        && self.inherent_on_adt(receiver, name, e)?
                    {
                        return Ok(true);
                    }
                    e = receiver;
                }
                _ => return Ok(false),
            }
        }
    }

    fn manual_strip(&mut self, cond: ExprId, then: ExprId) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::MethodCall { receiver, name, args, .. } = body.expr(cond)? else { return Ok(false) };
        let [affix] = body.expr_list(args)? else { return Ok(false) };
        let Some(callee) = self.callee(cond) else { return Ok(false) };
        let (range, bound_name) = match method_tag(name) {
            Some(MethodTag::StartsWith) => (LangItem::RangeFrom, Name::of("start")),
            Some(MethodTag::EndsWith) => (LangItem::RangeTo, Name::of("end")),
            _ => return Ok(false),
        };
        if !self.primitive_method(receiver, name, callee, true)? {
            return Ok(false);
        }
        let Expr::Block { stmts, tail, .. } = body.expr(then)? else { return Ok(false) };
        let first = if let Some(&stmt) = body.stmt_list(stmts)?.first() {
            match body.stmt(stmt)? {
                Stmt::Let { init, .. } => init,
                Stmt::Expr { expr, .. } => Some(expr),
                Stmt::Item => None,
            }
        } else {
            tail
        };
        let Some(mut slice) = first else { return Ok(false) };
        if let Expr::Ref { operand, .. } = body.expr(slice)? {
            slice = operand;
        }
        let Expr::Index { base, index } = body.expr(slice)? else { return Ok(false) };
        let Expr::Struct { path, fields, base: StructBase::None } = body.expr(index)? else { return Ok(false) };
        let [bound] = body.field_init_list(fields)? else { return Ok(false) };
        if body.path(path)?.lang != Some(range) || bound.name != bound_name
            || !same_local(body.expr(receiver)?, body.expr(base)?)
        {
            return Ok(false);
        }
        let length = if range == LangItem::RangeTo {
            let Expr::Binary { op: BinOp::Sub, lhs, rhs } = body.expr(bound.expr)? else { return Ok(false) };
            let Some(string) = self.str_len_receiver(lhs)? else { return Ok(false) };
            if !same_local(body.expr(receiver)?, body.expr(string)?) {
                return Ok(false);
            }
            rhs
        } else {
            bound.expr
        };
        let Some(pattern) = self.str_len_receiver(length)? else { return Ok(false) };
        Ok(same_local(body.expr(*affix)?, body.expr(pattern)?)
            || (matches!((body.expr(*affix)?, body.expr(pattern)?), (Expr::Lit(Lit::Str), Expr::Lit(Lit::Str)))
                && self.text(body.expr_range(*affix)).is_some_and(|text| self.text(body.expr_range(pattern)) == Some(text))))
    }

    fn str_len_receiver(&mut self, e: ExprId) -> Result<Option<ExprId>, Stop> {
        if let Expr::MethodCall { receiver, name, args, .. } = self.machine.body.expr(e)?
            && method_tag(name) == Some(MethodTag::Len) && args.len == 0
            && let Some(callee) = self.callee(e)
            && self.primitive_method(receiver, name, callee, true)?
        {
            return Ok(Some(receiver));
        }
        Ok(None)
    }

    pub(super) fn is_lang_call(&self, e: ExprId, lang: LangItem) -> Result<Option<List>, Stop> {
        let body = self.machine.body;
        if let Expr::Call { callee, args } = body.expr(e)?
            && let Expr::Path(path) = body.expr(callee)?
            && body.path(path)?.lang == Some(lang)
        {
            return Ok(Some(args));
        }
        Ok(None)
    }

    // The for-loop lowering is match(into_iter(range)) -> loop -> match(next(&mut iter)).
    // Restrict the copy check to one assignment over distinct, fixed-size primitive arrays.
    fn manual_memcpy(&mut self, scrutinee: ExprId, arms: List) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Some(args) = self.is_lang_call(scrutinee, LangItem::IntoIterIntoIter)? else { return Ok(false) };
        let [range] = body.expr_list(args)? else { return Ok(false) };
        let Expr::Struct { path, fields, base: StructBase::None } = body.expr(*range)? else { return Ok(false) };
        let [start, end] = body.field_init_list(fields)? else { return Ok(false) };
        if body.path(path)?.lang != Some(LangItem::Range) || start.name != Name::of("start")
            || end.name != Name::of("end") || self.uint_literal(start.expr) != Some(0)
        {
            return Ok(false);
        }
        let Some(end) = self.uint_literal(end.expr) else { return Ok(false) };
        let [outer] = body.arm_list(arms)? else { return Ok(false) };
        if outer.guard.is_some() || !matches!(body.pat(outer.pat)?, Pat::Bind { sub: None, .. }) {
            return Ok(false);
        }
        let Expr::Loop { body: loop_body } = body.expr(outer.body)? else { return Ok(false) };
        let Some(inner) = self.only_block_expr(loop_body)? else { return Ok(false) };
        let Expr::Match { scrutinee: next, arms } = body.expr(inner)? else { return Ok(false) };
        let Some(next_args) = self.is_lang_call(next, LangItem::IteratorNext)? else { return Ok(false) };
        let [iter_ref] = body.expr_list(next_args)? else { return Ok(false) };
        if !matches!(body.expr(*iter_ref)?,
            Expr::Ref { mutbl: Mutbl::Mut, operand } if body.expr(operand)? == Expr::Local(outer.pat))
        {
            return Ok(false);
        }
        let [none, some] = body.arm_list(arms)? else { return Ok(false) };
        let Pat::Path(path) = body.pat(none.pat)? else { return Ok(false) };
        if none.guard.is_some() || some.guard.is_some()
            || body.path(path)?.lang != Some(LangItem::OptionNone)
            || !matches!(body.expr(none.body)?, Expr::Break { value: None, target } if target == outer.body)
        {
            return Ok(false);
        }
        let Pat::TupleStruct { path, elems, rest: None } = body.pat(some.pat)? else { return Ok(false) };
        if body.path(path)?.lang != Some(LangItem::OptionSome) {
            return Ok(false);
        }
        let [index] = body.pat_list(elems)? else { return Ok(false) };
        let Some(assign) = self.only_block_expr(some.body)? else { return Ok(false) };
        let Expr::Assign { lhs, rhs } = body.expr(assign)? else { return Ok(false) };
        if end > 0 && scalar(self.view(lhs)) && self.expr_ty(lhs) == self.expr_ty(rhs)
            && let (Some(a), Some(b)) = (self.array_copy_base(lhs, *index, end)?, self.array_copy_base(rhs, *index, end)?)
        {
            return Ok(a != b);
        }
        Ok(false)
    }

    fn only_block_expr(&self, block: ExprId) -> Result<Option<ExprId>, Stop> {
        let body = self.machine.body;
        let Expr::Block { stmts, tail, .. } = body.expr(block)? else { return Ok(None) };
        match body.stmt_list(stmts)? {
            [] => Ok(tail),
            [stmt] if tail.is_none() => Ok(match body.stmt(*stmt)? {
                Stmt::Expr { expr, .. } => Some(expr),
                _ => None,
            }),
            _ => Ok(None),
        }
    }

    fn array_copy_base(&mut self, indexed: ExprId, binding: PatId, end: u128) -> Result<Option<PatId>, Stop> {
        let body = self.machine.body;
        if let Expr::Index { base, index } = body.expr(indexed)?
            && body.expr(index)? == Expr::Local(binding)
            && let Expr::Local(array) = body.expr(base)?
            && let TyView::Array(_, len) = self.view(base)
            && matches!(self.machine.view(len), TyView::ConstValue { bits, .. } if bits >= end)
        {
            return Ok(Some(array));
        }
        Ok(None)
    }

    pub(super) fn primitive_method(
        &mut self, receiver: ExprId, name: Name, callee: ItemKey, str_only: bool,
    ) -> Result<bool, Stop> {
        let shape = match self.peel_refs(receiver) {
            TyView::Str => Shape::Str,
            TyView::Array(..) | TyView::Slice(_) if !str_only => Shape::Slice,
            _ => return Ok(false),
        };
        self.inherent_method(shape, name, callee)
    }

    pub(super) fn inherent_method(&mut self, shape: Shape, name: Name, callee: ItemKey) -> Result<bool, Stop> {
        Ok(self.machine.reads.inherent(shape, name)?.iter().any(|item| item.item == callee))
    }
}

fn single_char_string(text: &str) -> bool {
    let Some(inner) = text.strip_prefix('"').and_then(|text| text.strip_suffix('"')) else {
        return false;
    };
    let mut chars = inner.chars();
    matches!(chars.next(), Some(c) if c != '\\') && chars.next().is_none()
}

fn same_local(lhs: Expr, rhs: Expr) -> bool {
    matches!((lhs, rhs), (Expr::Local(a), Expr::Local(b)) if a == b)
}

fn integer(ty: TyView) -> bool {
    matches!(ty, TyView::Int(_) | TyView::Uint(_))
}

fn reflexive(ty: TyView) -> bool {
    matches!(ty, TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_))
}

fn scalar(ty: TyView) -> bool {
    reflexive(ty) || matches!(ty, TyView::Float(_))
}

fn extreme(op: BinOp, ty: TyView, rhs: Option<u128>) -> bool {
    let Some(rhs) = rhs else { return false };
    if matches!(ty, TyView::Uint(_)) && rhs == 0 && matches!(op, BinOp::Lt | BinOp::Ge) {
        return true;
    }
    let max = match ty {
        TyView::Int(IntTy::I8) => i8::MAX as u128,
        TyView::Int(IntTy::I16) => i16::MAX as u128,
        TyView::Int(IntTy::I32) => i32::MAX as u128,
        TyView::Int(IntTy::I64) => i64::MAX as u128,
        TyView::Int(IntTy::I128) => i128::MAX as u128,
        TyView::Int(IntTy::Bits(w)) => IntTy::Bits(w).max_value_u128(64),
        TyView::Uint(UintTy::U8) => u8::MAX as u128,
        TyView::Uint(UintTy::U16) => u16::MAX as u128,
        TyView::Uint(UintTy::U32) => u32::MAX as u128,
        TyView::Uint(UintTy::U64) => u64::MAX as u128,
        TyView::Uint(UintTy::U128) => u128::MAX,
        TyView::Uint(UintTy::Bits(w)) => UintTy::Bits(w).max_value_u128(64),
        _ => return false,
    };
    rhs == max && matches!(op, BinOp::Gt | BinOp::Le)
}

fn reverse(op: BinOp) -> BinOp {
    match op {
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        other => other,
    }
}
