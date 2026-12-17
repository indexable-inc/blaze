//! Clippy predicates over settled primitive operations, bindings and resolved methods.

use crate::body::{BinOp, Expr, Lit, Pat, Stmt, StructBase, UnOp};
use crate::columns::AdjustKind;
use crate::error::{CheckError, Limit, Stop};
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
                if !integer(self.view(lhs)) { return Ok(()); }
                let Expr::Binary { op: inner, lhs: repeated, rhs: other } = body.expr(rhs)? else { return Ok(()) };
                if inner == op
                    && same_local(body.expr(lhs)?, body.expr(repeated)?)
                    && matches!(body.expr(other)?, Expr::Lit(_) | Expr::Local(_))
                {
                    self.report_expr(Rule::MisrefactoredAssignOp, e);
                }
            }
            Expr::Cast { operand, .. } => {
                if enabled(mask, Rule::UnnecessaryCast)
                    && self.expr_ty(e)? == self.expr_ty(operand)?
                    && matches!(body.expr(operand)?, Expr::Local(_))
                    && matches!(self.view(e), TyView::Int(_) | TyView::Uint(_) | TyView::Float(_))
                {
                    self.report_expr(Rule::UnnecessaryCast, e);
                }
                if !enabled(mask, Rule::CastAbsToUnsigned)
                    || !matches!(self.view(e), TyView::Uint(_)) { return Ok(()); }
                let Expr::MethodCall { receiver, name, args, .. } = body.expr(operand)? else { return Ok(()) };
                if args.len != 0
                    || method_tag(name) != Some(MethodTag::Abs) { return Ok(()); }
                let TyView::Int(int) = self.view(receiver) else { return Ok(()) };
                if !matches!(self.view(operand), TyView::Int(result) if result == int) { return Ok(()); }
                let Some(callee) = self.callee(operand) else { return Ok(()) };
                if self.machine.reads.inherent(Shape::Int(int), name)?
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
                    let TyView::Array(_, len) = ty else { return Ok(()) };
                    let TyView::ConstValue { bits, .. } = self.machine.view(len) else { return Ok(()) };
                    if idx >= bits {
                        self.report_expr(Rule::OutOfBoundsIndexing, e);
                    }
                }
            }
            Expr::Loop { body: inner } => {
                let first = if let Expr::Block { stmts, tail, .. } = body.expr(inner)? {
                    match body.stmt_list(stmts)?.first() {
                        Some(&stmt) => match body.stmt(stmt)? {
                            Stmt::Expr { expr, .. } => Some(expr),
                            Stmt::Item | Stmt::Let { .. } => None,
                        },
                        None => tail,
                    }
                } else {
                    Some(inner)
                };
                if let Some(first) = first {
                    let head = body.expr(first)?;
                    let exits = matches!(head, Expr::Break { value: None, target } if target == e)
                        || matches!(head, Expr::Return { value: None });
                    if exits {
                        self.report_expr(Rule::NeverLoop, e);
                    }
                }
            }
            Expr::Match { scrutinee, arms } => self.lint_match(e, scrutinee, arms, mask)?,
            Expr::Struct { path, fields, base: StructBase::None } => {
                if !enabled(mask, Rule::AlmostCompleteRange)
                    || body.path(path)?.lang != Some(LangItem::Range) { return Ok(()); }
                let [start, end] = body.field_init_list(fields)? else { return Ok(()) };
                if start.name == Name::of("start") && end.name == Name::of("end")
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
                            let TyView::Adt(adt, _) = self.view(init) else { return Ok(()) };
                            let Some(Def::Ctor { adt: option, .. }) =
                                    self.machine.reads.lang_path(LangItem::OptionSome)? else { return Ok(()) };
                            if adt != option || !self.is_some_pattern(path)? { return Ok(()); }
                            let [binding] = body.pat_list(elems)? else { return Ok(()) };
                            if matches!(body.pat(*binding)?, Pat::Bind { sub: None, .. }) {
                                self.report_expr(Rule::OptionIfLetElse, e);
                            }
                        }
                        Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Tuple { .. } | Pat::Ref { .. }
                        | Pat::Lit(..) | Pat::NegLit(..) | Pat::Path(..) | Pat::TupleStruct { .. }
                        | Pat::Struct { .. } | Pat::Record { .. } | Pat::Or { .. } | Pat::Slice { .. }
                        | Pat::Range { .. } | Pat::Regex { .. } => {}
                    }
                }
            }
            Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..) | Expr::Block { .. }
            | Expr::Let { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
            | Expr::Become { .. } | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. }
            | Expr::Unary { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
            | Expr::Struct { .. } | Expr::Record { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. }
            | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore
            | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
            | Expr::Asm { .. } => {}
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
            && ((self.is_str(rhs)? && self.owned_string_conversion(lhs)?)
                || (self.is_str(lhs)? && self.owned_string_conversion(rhs)?))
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
        if !integer(left_ty) || !integer(right_ty) || self.expr_ty(lhs)? != self.expr_ty(rhs)? {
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
        if !enabled(mask, Rule::IneffectiveBitMask) || !matches!(left_ty, TyView::Uint(_)) { return Ok(()); }
        let Some(bound) = right_num else { return Ok(()) };
        let Expr::Binary { op: BinOp::BitOr, rhs: bits, .. } = left else { return Ok(()) };
        let Some(bits) = self.uint_literal(bits) else { return Ok(()) };
        if bits == 0 { return Ok(()); }
        let Some(boundary) = (match op {
            BinOp::Gt | BinOp::Le => bound.checked_add(1),
            BinOp::Ge | BinOp::Lt => Some(bound),
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::BitAnd | BinOp::BitOr
            | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::Eq | BinOp::Ne | BinOp::And | BinOp::Or => None,
        }) else { return Ok(()) };
        if bits.leading_zeros() + boundary.trailing_zeros() >= u128::BITS {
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
        if enabled(mask, Rule::SingleCharPattern) {
            if let Expr::MethodCall { name, args, .. } = body.expr(e)? {
                if let [arg] = body.expr_list(args)? {
                    if matches!(body.expr(*arg)?, Expr::Lit(Lit::Str))
                        && self.text(body.expr_range(*arg)).is_some_and(single_char_string)
                        && self.primitive_method(receiver, name, callee, true)?
                    {
                        self.report_expr(Rule::SingleCharPattern, e);
                    }
                }
            }
        }
        if mask & (Rule::IterNth.bit() | Rule::IterCount.bit()) != 0 {
            self.lint_iter_method(e, receiver, callee, tag)?;
        }
        if mask & (Rule::OrThenUnwrap.bit() | Rule::OrFunCall.bit() | Rule::ExpectFunCall.bit()) != 0 {
            self.lint_option_method(e, receiver, callee, mask)?;
        }
        if tag != MethodTag::Clone || self.expr_ty(e)? != self.expr_ty(receiver)? {
            return Ok(());
        }
        let view = self.view(receiver);
        let rule = if matches!(view, TyView::Ref(Mutbl::Not, _)) && enabled(mask, Rule::NoopMethodCall) {
            Rule::NoopMethodCall
        } else if scalar(view) && enabled(mask, Rule::CloneOnCopy) {
            Rule::CloneOnCopy
        } else { return Ok(()); };
        let Some(trait_) = self.machine.reads.lang_item(LangItem::Clone)? else { return Ok(()) };
        if self.machine.reads.assoc_item(trait_, Name::of("clone"))?.is_some_and(|item| item.item == callee) {
            self.report_expr(rule, e);
        }
        Ok(())
    }

    fn len_zero(&mut self, op: BinOp, len: ExprId, bound: ExprId) -> Result<bool, Stop> {
        let equivalent = match self.uint_literal(bound) {
            Some(0) => matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Gt | BinOp::Le),
            Some(1) => matches!(op, BinOp::Lt | BinOp::Ge),
            None | Some(2..) => false,
        };
        if !equivalent { return Ok(false); }
        let Expr::MethodCall { receiver, name, args, .. } = self.machine.body.expr(len)? else { return Ok(false) };
        if args.len != 0 || method_tag(name) != Some(MethodTag::Len) { return Ok(false); }
        let Some(callee) = self.callee(len) else { return Ok(false) };
        self.primitive_method(receiver, name, callee, false)
    }

    pub(super) fn lint_local_block(&mut self, stmts: List, tail: Option<ExprId>, mask: u128) -> Result<(), Stop> {
        let body = self.machine.body;
        let stmts = body.stmt_list(stmts)?;
        if enabled(mask, Rule::RedundantClone) {
            self.lint_redundant_clone(tail, stmts)?;
        }
        if enabled(mask, Rule::CollectionIsNeverRead) {
            for (i, &stmt) in stmts.iter().enumerate() {
                let Stmt::Let { pat, init: Some(init), .. } = body.stmt(stmt)? else { continue };
                if !matches!(body.pat(pat)?, Pat::Bind { sub: None, .. })
                    || !self.named_adt(init, "Vec")?
                {
                    continue;
                }
                let mut writes = 0u32;
                for &stmt in stmts.iter().skip(i + 1) {
                    let Stmt::Expr { expr, semi: true } = body.stmt(stmt)? else { break };
                    let Expr::MethodCall { receiver, name, args, .. } = body.expr(expr)? else { break };
                    if name != Name::of("push") || args.len != 1
                        || body.expr(receiver)? != Expr::Local(pat)
                        || !self.inherent_on_adt(receiver, name, expr)?
                        || !matches!(self.view(expr), TyView::Tuple(items) if self.machine.ty.list_len(items) == 0)
                    {
                        break;
                    }
                    writes = writes.checked_add(1).ok_or(CheckError::Limit(Limit::Steps))?;
                }
                if writes != 0 && self.used.get(pat.ix()) == Some(&writes) {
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
        let TyView::Adt(item, _) = self.peel_refs(e)? else { return Ok(false) };
        Ok(self.machine.reads.adt_header(item)?.is_some_and(|adt| {
            adt.kind == AdtKind::Struct && adt.variants.contains(Name::of(name))
        }))
    }

    fn is_str(&mut self, e: ExprId) -> Result<bool, Stop> {
        Ok(matches!(self.peel_refs(e)?, TyView::Str))
    }

    pub(super) fn peel_refs(&mut self, e: ExprId) -> Result<TyView, Stop> {
        let mut ty = self.view(e);
        // A remaining reference fails the concrete type matches in these lints.
        for _ in 0..crate::machine::RECURSION_LIMIT {
            let TyView::Ref(_, inner) = ty else { break };
            ty = self.machine.view(inner);
        }
        Ok(ty)
    }

    fn inherent_on_adt(&mut self, receiver: ExprId, name: Name, call: ExprId) -> Result<bool, Stop> {
        let (TyView::Adt(item, _), Some(callee)) = (self.peel_refs(receiver)?, self.callee(call)) else {
            return Ok(false);
        };
        self.inherent_method(Shape::Adt(item), name, callee)
    }

    fn owned_string_conversion(&mut self, e: ExprId) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::MethodCall { receiver, name, args, .. } = body.expr(e)? else { return Ok(false) };
        Ok(args.len == 0 && self.callee(e).is_some()
            && matches!(method_tag(name), Some(MethodTag::ToString | MethodTag::ToOwned))
            && self.is_str(receiver)? && self.named_adt(e, "String")?)
    }

    fn adjusted_to_slice(&mut self, e: ExprId) -> bool {
        let adjust = &self.machine.adjust;
        let rows = adjust.column::<2>();
        let slice = adjust.rows_rev(e).take(rows.len()).find_map(|i| {
            if matches!(adjust.column::<1>().get(i)?, AdjustKind::Deref { overloaded: Some(_) }) {
                rows.get(i).copied()
            } else {
                None
            }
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
        for _ in 0..body.exprs.len() {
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
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Block { .. }
                | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
                | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
                | Expr::MethodCall { .. } | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. }
                | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. }
                | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
                | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..)
                | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore
                | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
                | Expr::Asm { .. } => return Ok(false),
            }
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    fn manual_strip(&mut self, cond: ExprId, then: ExprId) -> Result<bool, Stop> {
        let body = self.machine.body;
        let Expr::MethodCall { receiver, name, args, .. } = body.expr(cond)? else { return Ok(false) };
        let [affix] = body.expr_list(args)? else { return Ok(false) };
        let Some(callee) = self.callee(cond) else { return Ok(false) };
        let tag = method_tag(name);
        let (range, bound_name) = if tag == Some(MethodTag::StartsWith) {
            (LangItem::RangeFrom, Name::of("start"))
        } else if tag == Some(MethodTag::EndsWith) {
            (LangItem::RangeTo, Name::of("end"))
        } else {
            return Ok(false);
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
        let Expr::MethodCall { receiver, name, args, .. } = self.machine.body.expr(e)? else { return Ok(None) };
        if method_tag(name) != Some(MethodTag::Len) || args.len != 0 { return Ok(None); }
        let Some(callee) = self.callee(e) else { return Ok(None) };
        if self.primitive_method(receiver, name, callee, true)? {
            return Ok(Some(receiver));
        }
        Ok(None)
    }

    pub(super) fn is_lang_call(&self, e: ExprId, lang: LangItem) -> Result<Option<List>, Stop> {
        let body = self.machine.body;
        let Expr::Call { callee, args } = body.expr(e)? else { return Ok(None) };
        let Expr::Path(path) = body.expr(callee)? else { return Ok(None) };
        if body.path(path)?.lang == Some(lang) {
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
        if end > 0 && scalar(self.view(lhs)) && self.expr_ty(lhs)? == self.expr_ty(rhs)? {
            if let (Some(a), Some(b)) = (self.array_copy_base(lhs, *index, end)?, self.array_copy_base(rhs, *index, end)?) {
                return Ok(a != b);
            }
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
                Stmt::Item | Stmt::Let { .. } => None,
            }),
            [_] | [_, _, ..] => Ok(None),
        }
    }

    fn array_copy_base(&mut self, indexed: ExprId, binding: PatId, end: u128) -> Result<Option<PatId>, Stop> {
        let body = self.machine.body;
        let Expr::Index { base, index } = body.expr(indexed)? else { return Ok(None) };
        if body.expr(index)? != Expr::Local(binding) { return Ok(None); }
        let Expr::Local(array) = body.expr(base)? else { return Ok(None) };
        let TyView::Array(_, len) = self.view(base) else { return Ok(None) };
        if matches!(self.machine.view(len), TyView::ConstValue { bits, .. } if bits >= end) {
            return Ok(Some(array));
        }
        Ok(None)
    }

    pub(super) fn primitive_method(
        &mut self, receiver: ExprId, name: Name, callee: ItemKey, str_only: bool,
    ) -> Result<bool, Stop> {
        let receiver_ty = self.peel_refs(receiver)?;
        let shape = if matches!(receiver_ty, TyView::Str) {
            Shape::Str
        } else if !str_only && matches!(receiver_ty, TyView::Array(..) | TyView::Slice(_)) {
            Shape::Slice
        } else {
            return Ok(false);
        };
        self.inherent_method(shape, name, callee)
    }

    pub(super) fn inherent_method(&mut self, shape: Shape, name: Name, callee: ItemKey) -> Result<bool, Stop> {
        Ok(self.machine.reads.inherent(shape, name)?.iter().any(|item| item.item == callee))
    }

    fn lint_iter_method(&mut self, e: ExprId, receiver: ExprId, callee: ItemKey, tag: MethodTag) -> Result<(), Stop> {
        let body = self.machine.body;
        let Expr::MethodCall { receiver: sequence, name, args, .. } = body.expr(receiver)? else { return Ok(()) };
        if args.len != 0
            || method_tag(name) != Some(MethodTag::Iter) { return Ok(()); }
        let Some(iter) = self.callee(receiver) else { return Ok(()) };
        if !self.primitive_method(sequence, name, iter, false)? { return Ok(()); }
        let Some(Def::Fn(next)) = self.machine.reads.lang_path(LangItem::IteratorNext)? else { return Ok(()) };
        let Some(parent) = self.machine.reads.assoc_parent(next)? else { return Ok(()) };
        let Expr::MethodCall { name, .. } = body.expr(e)? else { return Ok(()) };
        if self.machine.reads.assoc_item(parent.container, name)?
                .is_some_and(|item| item.item == callee)
        {
            self.report_expr(if tag == MethodTag::Nth { Rule::IterNth } else { Rule::IterCount }, e);
        }
        Ok(())
    }

    fn lint_option_method(&mut self, e: ExprId, receiver: ExprId, callee: ItemKey, mask: u128) -> Result<(), Stop> {
        let body = self.machine.body;
        let TyView::Adt(adt, _) = self.view(receiver) else { return Ok(()) };
        let Some(Def::Ctor { adt: option, .. }) = self.machine.reads.lang_path(LangItem::OptionSome)? else { return Ok(()) };
        if adt != option { return Ok(()); }
        let Expr::MethodCall { name, args, .. } = body.expr(e)? else { return Ok(()) };
        if self.inherent_method(Shape::Adt(adt), name, callee)? {
            if enabled(mask, Rule::OrThenUnwrap) {
                if let Expr::MethodCall { name, args, .. } = body.expr(receiver)? {
                    if args.len == 1
                        && method_tag(name) == Some(MethodTag::Or)
                    {
                        if let Some(or) = self.callee(receiver) {
                            if self.inherent_method(Shape::Adt(adt), name, or)? {
                                self.report_expr(Rule::OrThenUnwrap, e);
                            }
                        }
                    }
                }
            }
            if let [argument] = body.expr_list(args)? {
                let argument = if let Expr::Ref { operand, .. } = body.expr(*argument)? {
                    operand
                } else {
                    *argument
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
        Ok(())
    }

    fn lint_redundant_clone(&mut self, tail: Option<ExprId>, stmts: &[crate::ids::StmtId]) -> Result<(), Stop> {
        let body = self.machine.body;
        let Some(tail) = tail else { return Ok(()) };
        let Expr::MethodCall { receiver, name, args, .. } = body.expr(tail)? else { return Ok(()) };
        if method_tag(name) != Some(MethodTag::Clone) || args.len != 0 { return Ok(()); }
        let Expr::Local(local) = body.expr(receiver)? else { return Ok(()) };
        if self.used.get(local.ix()) != Some(&1)
            || !matches!(self.view(receiver), TyView::Adt(..))
            || self.expr_ty(tail)? != self.expr_ty(receiver)? { return Ok(()); }
        let Some(clone) = self.machine.reads.lang_item(LangItem::Clone)? else { return Ok(()) };
        if self.machine.reads.assoc_item(clone, name)?.is_some_and(|item| Some(item.item) == self.callee(tail)) {
            for &stmt in stmts {
                if matches!(body.stmt(stmt)?, Stmt::Let { pat, init: Some(_), .. } if pat == local)
                    && matches!(body.pat(local)?, Pat::Bind { sub: None, .. })
                {
                    self.report_expr(Rule::RedundantClone, tail);
                    break;
                }
            }
        }
        Ok(())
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
        TyView::Int(kind @ (IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128 | IntTy::Bits(_))) =>
            kind.max_value_u128(64),
        TyView::Uint(kind @ (UintTy::U8 | UintTy::U16 | UintTy::U32 | UintTy::U64 | UintTy::U128 | UintTy::Bits(_))) =>
            kind.max_value_u128(64),
        TyView::Int(IntTy::Isize) | TyView::Uint(UintTy::Usize)
        | TyView::Bool | TyView::Char | TyView::Float(..) | TyView::Str | TyView::Never | TyView::Tuple(..)
        | TyView::Record(..) | TyView::Union(..) | TyView::Ref(..) | TyView::OutRef(..) | TyView::Ptr(..)
        | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..) | TyView::Adt(..) | TyView::FnDef(..)
        | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. }
        | TyView::Future(..) | TyView::Param(..) | TyView::Alias { .. } | TyView::Opaque(..) | TyView::Infer(..)
        | TyView::Error | TyView::ConstValue { .. } | TyView::ConstParam(..) | TyView::ConstInfer(..)
        | TyView::Dynamic(..) | TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(..)
        | TyView::Foreign(..) => return false,
    };
    rhs == max && matches!(op, BinOp::Gt | BinOp::Le)
}

fn reverse(op: BinOp) -> BinOp {
    match op {
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::BitAnd | BinOp::BitOr
        | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::Eq | BinOp::Ne | BinOp::And | BinOp::Or => op,
    }
}
