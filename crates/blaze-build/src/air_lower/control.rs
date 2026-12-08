use core::alloc::Allocator;

use blaze_air::tys::{
    AirTy, BinOp, Block, BlockKind, BorrowKind, ConstKind, LocalKind, Operand, PlaceId, Proj,
    Range, Span, StmtKind, SwitchCase, Value, ref_kind,
};
use blaze_own::Alloc;
use blaze_typeck::{
    AdtKind, BinOp as RustBin, Def, Expr, ExprId, List, Lit, Mutbl, PNode, Pat, PatId, Stmt, StmtId,
};

use super::{Lower, Target, ix, malformed};
use crate::BuildError;

#[derive(Clone, Copy, PartialEq, Eq)]
enum BindPhase {
    Immediate,
    Guard,
    Commit,
}

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn unit(&mut self, place: PlaceId, span: Span) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let ty = self.air.0.places[place.index()].ty;
        if !matches!(self.node(ty)?, PNode::Tuple(fields) if fields.len == 0) {
            return Err(malformed("an AIR unit expression whose destination is not unit"));
        }
        let unit = self.constant(ty, ConstKind::Scalar { bits: 0 })?;
        self.assign(place, Value::Use(unit), span)
    }

    pub(super) fn result(
        &mut self,
        value: Option<ExprId>,
        dest: PlaceId,
        span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        match value {
            Some(value) => self.lower_into(value, dest),
            None => self.unit(dest, span),
        }
    }

    pub(super) fn lower_block(
        &mut self,
        expr: ExprId,
        stmts: List,
        tail: Option<ExprId>,
        dest: PlaceId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let mark = self.live.len();
        let defer_mark = self.defers.len();
        let labelled = self
            .body
            .exprs
            .iter()
            .any(|e| matches!(e, Expr::Break { target, .. } if *target == expr));
        let span = self.span(expr);
        let exit = if labelled {
            let exit = self.block(BlockKind::Normal)?;
            self.targets.push(Target { expr, dest, head: None, exit, mark, defer_mark });
            Some(exit)
        } else {
            None
        };
        let start = stmts.start as usize;
        let list = self
            .body
            .stmt_lists
            .get(start..start + stmts.len as usize)
            .ok_or(malformed("a block's statement list"))?;
        let suffix = self.outlined_suffix(expr);
        let limit = suffix.map_or(list.len(), |(split, _)| split);
        let prefix = list.get(..limit).ok_or(malformed("an outline split outside its block"))?;
        for &stmt in prefix {
            self.statement(stmt, expr)?;
            if self.current.is_none() {
                break;
            }
        }
        let before_tail = self.live.len();
        if self.current.is_some() {
            if let Some((_, region)) = suffix {
                self.emit_outline(region, Some(dest), expr)?;
            } else {
                self.result(tail, dest, span)?;
            }
        }
        let keep_tail = self.current.is_some()
            && tail.is_some()
            && suffix.is_none()
            && self.body.expr_edition(expr) != blaze_typeck::Edition::E2024
            && exit.is_none();
        if self.current.is_some() {
            if keep_tail {
                self.run_defers(defer_mark, span)?;
                self.drop_range(mark, before_tail, span)?;
                self.remove_live_range(mark, before_tail);
            } else {
                self.exit_scope(mark, defer_mark, span)?;
            }
            if let Some(exit) = exit {
                self.emit(StmtKind::Goto(exit), span)?;
            }
        }
        if !keep_tail {
            self.live.truncate(mark);
        }
        self.defers.truncate(defer_mark);
        if let Some(exit) = exit {
            self.targets.pop();
            if self.has_jump(exit) {
                self.begin(exit)?;
            }
        }
        Ok(())
    }

    fn statement(&mut self, stmt: StmtId, block: ExprId) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        let row =
            self.body.stmts.get(stmt.ix()).copied().ok_or(malformed("a block statement index"))?;
        match row {
            Stmt::Item => Ok(()),
            Stmt::Expr { expr, .. } => {
                if let Expr::Defer(cleanup) = self.expr(expr)? {
                    self.defers.push(cleanup);
                    return Ok(());
                }
                let mark = self.live.len();
                let defer_mark = self.defers.len();
                self.discard(expr)?;
                if self.current.is_some() {
                    self.exit_scope(mark, defer_mark, self.span(expr))?;
                }
                self.live.truncate(mark);
                self.defers.truncate(defer_mark);
                Ok(())
            }
            Stmt::Let { pat, init, else_, .. } => {
                if self.body.super_lets.binary_search(&stmt).is_ok() {
                    return Err(self.unsupported(block, "super-let storage extension in AIR"));
                }
                self.let_stmt(block, pat, init, else_)
            }
        }
    }

    fn let_stmt(
        &mut self,
        block: ExprId,
        pat: PatId,
        init: Option<ExprId>,
        else_: Option<ExprId>,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.pat_span(pat);
        if let Pat::Bind { ann, sub: None, .. } = self.pat(pat)?
            && ann.by_ref.is_none()
            && else_.is_none()
        {
            let ty = self.binding_type(pat)?;
            let place = self.local(ty, LocalKind::Var(pat.0), ann.mutable)?;
            self.schedule(place, true, span)?;
            if let Some(init) = init {
                // A reference initializer extends storage through the let scope.
                let mark = self.live.len();
                let defers = self.defers.len();
                self.lower_into(init, place)?;
                if self.current.is_some() {
                    if self.extends_temps(init)? {
                        self.live[mark - 1..].rotate_left(1);
                        for entry in &mut self.live[mark - 1..] {
                            entry.cleanup = None;
                        }
                    } else {
                        self.exit_scope(mark, defers, self.span(init))?;
                        self.live.truncate(mark);
                        self.defers.truncate(defers);
                    }
                }
            }
            return self.bind(pat, place);
        }
        let Some(init) = init else {
            return self.declare_pattern(pat);
        };
        let mark = self.live.len();
        let defers = self.defers.len();
        let source = self.place_base(init)?;
        if let Some(otherwise) = else_ {
            let matched = self.block(BlockKind::Normal)?;
            let failure = self.block(BlockKind::Normal)?;
            self.test_pattern(pat, source, failure, block)?;
            self.emit(StmtKind::Goto(matched), span)?;
            self.begin(failure)?;
            self.exit_scope(mark, defers, span)?;
            let success_locals = self.live.split_off(mark);
            let success_defers = self.defers.split_off(defers);
            self.discard(otherwise)?;
            if self.current.is_some() {
                return Err(malformed("the else of an AIR let-else returned"));
            }
            self.live.truncate(mark);
            self.defers.truncate(defers);
            self.live.extend(success_locals);
            self.defers.extend(success_defers);
            self.begin(matched)?;
        }
        let after_init = self.live.len();
        self.bind_pattern(pat, source)?;
        if !self.pattern_extends_temps(pat)? && !self.extends_temps(init)? {
            self.drop_range(mark, after_init, span)?;
            self.remove_live_range(mark, after_init);
        }
        Ok(())
    }

    fn pattern_extends_temps(&self, pat: PatId) -> Result<bool, BuildError> {
        match self.pat(pat)? {
            Pat::Bind { ann, sub, .. } => {
                if ann.by_ref.is_some() {
                    return Ok(true);
                }
                sub.map_or(Ok(false), |sub| self.pattern_extends_temps(sub))
            }
            Pat::Tuple { elems, .. }
            | Pat::TupleStruct { elems, .. }
            | Pat::Slice { elems, .. } => {
                let pats = self
                    .body
                    .pat_lists
                    .get(elems.range())
                    .ok_or(malformed("an extending pattern list"))?;
                for &pat in pats {
                    if self.pattern_extends_temps(pat)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                let fields = self
                    .body
                    .field_pats
                    .get(fields.range())
                    .ok_or(malformed("an extending field pattern list"))?;
                for field in fields {
                    if self.pattern_extends_temps(field.pat)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }

    fn extends_temps(&self, expr: ExprId) -> Result<bool, BuildError> {
        Ok(match self.expr(expr)? {
            Expr::Ref { .. } => true,
            Expr::Paren(inner) | Expr::Block { tail: Some(inner), .. } => {
                self.extends_temps(inner)?
            }
            Expr::Tuple { elems } | Expr::Array { elems } => {
                let start = elems.start as usize;
                let elems = self
                    .body
                    .expr_lists
                    .get(start..start + elems.len as usize)
                    .ok_or(malformed("an extending expression list"))?;
                for &element in elems {
                    if self.extends_temps(element)? {
                        return Ok(true);
                    }
                }
                false
            }
            _ => false,
        })
    }

    fn condition(
        &mut self,
        cond: ExprId,
        fail: Block,
        mark: usize,
        defers: usize,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        match self.expr(cond)? {
            Expr::Let { pat, init } => {
                let src = self.place_base(init)?;
                let cleanup = self.block(BlockKind::Normal)?;
                self.test_pattern(pat, src, cleanup, cond)?;
                let success = self
                    .current
                    .take()
                    .ok_or(malformed("an AIR pattern with no success continuation"))?;
                self.begin(cleanup)?;
                self.exit_scope(mark, defers, self.span(cond))?;
                self.emit(StmtKind::Goto(fail), self.span(cond))?;
                self.current = Some(success);
                self.bind_pattern(pat, src)
            }
            Expr::Binary { op: RustBin::And, lhs, rhs } => {
                self.condition(lhs, fail, mark, defers)?;
                self.condition(rhs, fail, mark, defers)
            }
            Expr::Paren(inner) => self.condition(inner, fail, mark, defers),
            _ => {
                let value = self.boolean_condition(cond)?;
                if self.live.len() == mark {
                    return self.test_switch(value, 0, fail, self.span(cond));
                }
                let cleanup = self.block(BlockKind::Normal)?;
                self.test_switch(value, 0, cleanup, self.span(cond))?;
                let success = self
                    .current
                    .take()
                    .ok_or(malformed("an AIR condition with no success continuation"))?;
                self.begin(cleanup)?;
                self.exit_scope(mark, defers, self.span(cond))?;
                self.emit(StmtKind::Goto(fail), self.span(cond))?;
                self.current = Some(success);
                Ok(())
            }
        }
    }

    fn boolean_condition(&mut self, cond: ExprId) -> Result<Operand, BuildError> using alloc: Alloc<'a>
    {
        let mark = self.live.len();
        let defers = self.defers.len();
        let value = self.operand(cond)?;
        let ty = self.new_type(PNode::Bool)?;
        let result = self.local(ty, LocalKind::Temp(cond.0), false)?;
        let span = self.span(cond);
        self.assign(result, Value::Use(value), span)?;
        self.exit_scope(mark, defers, span)?;
        self.live.truncate(mark);
        self.defers.truncate(defers);
        Ok(Operand::Copy(result))
    }

    pub(super) fn lower_if(
        &mut self,
        expr: ExprId,
        cond: ExprId,
        then: ExprId,
        else_: Option<ExprId>,
        dest: PlaceId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        let fail = self.block(BlockKind::Normal)?;
        let join = self.block(BlockKind::Normal)?;
        let mark = self.live.len();
        let defers = self.defers.len();
        let pre_2024 = self.body.expr_edition(expr) != blaze_typeck::Edition::E2024;
        let keep = if pre_2024 && let Expr::Let { pat, init } = self.expr(cond)? {
            // Before 2024 the scrutinee is in scope in both arms of a plain if-let.
            let source = self.place_base(init)?;
            let keep = self.live.len();
            self.test_pattern(pat, source, fail, expr)?;
            self.bind_pattern(pat, source)?;
            keep
        } else {
            self.condition(cond, fail, mark, defers)?;
            mark
        };
        self.lower_into(then, dest)?;
        if self.current.is_some() {
            self.exit_scope(mark, defers, span)?;
            self.emit(StmtKind::Goto(join), span)?;
        }
        self.live.truncate(keep);
        self.defers.truncate(defers);
        self.begin(fail)?;
        self.result(else_, dest, span)?;
        if self.current.is_some() {
            self.exit_scope(mark, defers, span)?;
            self.emit(StmtKind::Goto(join), span)?;
        }
        self.live.truncate(mark);
        self.defers.truncate(defers);
        if self.has_jump(join) {
            self.begin(join)?;
        }
        Ok(())
    }

    pub(super) fn short_circuit(
        &mut self,
        expr: ExprId,
        lhs: ExprId,
        rhs: ExprId,
        dest: PlaceId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let condition = self.boolean_condition(lhs)?;
        let short = self.block(BlockKind::Normal)?;
        let joined = self.block(BlockKind::Normal)?;
        let or = matches!(self.expr(expr)?, Expr::Binary { op: RustBin::Or, .. });
        let span = self.span(expr);
        self.test_switch(condition, u128::from(or), short, span)?;
        let mark = self.live.len();
        let defers = self.defers.len();
        self.lower_into(rhs, dest)?;
        if self.current.is_some() {
            self.exit_scope(mark, defers, span)?;
            self.emit(StmtKind::Goto(joined), span)?;
        }
        self.live.truncate(mark);
        self.defers.truncate(defers);
        self.begin(short)?;
        let ty = self.air.0.places[dest.index()].ty;
        let value = self.constant(ty, ConstKind::Scalar { bits: u128::from(or) })?;
        self.assign(dest, Value::Use(value), span)?;
        self.emit(StmtKind::Goto(joined), span)?;
        self.begin(joined)
    }

    pub(super) fn lower_loop(
        &mut self,
        expr: ExprId,
        body: ExprId,
        dest: PlaceId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let head = self.block(BlockKind::Normal)?;
        let exit = self.block(BlockKind::Normal)?;
        let span = self.span(expr);
        self.targets.push(Target {
            expr,
            dest,
            head: Some(head),
            exit,
            mark: self.live.len(),
            defer_mark: self.defers.len(),
        });
        self.emit(StmtKind::Goto(head), span)?;
        self.begin(head)?;
        let mark = self.live.len();
        let defers = self.defers.len();
        self.discard(body)?;
        if self.current.is_some() {
            self.exit_scope(mark, defers, span)?;
            self.emit(StmtKind::Goto(head), span)?;
        }
        self.live.truncate(mark);
        self.defers.truncate(defers);
        self.targets.pop();
        if self.has_jump(exit) {
            self.begin(exit)?;
        }
        Ok(())
    }

    fn has_jump(&self, block: Block) -> bool {
        self.statements.iter().any(|row| matches!(row.row.kind, StmtKind::Goto(b) if b == block))
    }

    pub(super) fn lower_break(
        &mut self,
        expr: ExprId,
        value: Option<ExprId>,
        target: ExprId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let target = self
            .targets
            .iter()
            .rev()
            .find(|t| t.expr == target)
            .copied()
            .ok_or(malformed("an AIR break without a target"))?;
        let span = self.span(expr);
        self.result(value, target.dest, span)?;
        if self.current.is_some() {
            self.exit_scope(target.mark, target.defer_mark, span)?;
            self.emit(StmtKind::Goto(target.exit), span)?;
        }
        Ok(())
    }

    pub(super) fn lower_continue(
        &mut self,
        expr: ExprId,
        target: ExprId,
    ) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let target = self
            .targets
            .iter()
            .rev()
            .find(|t| t.expr == target)
            .copied()
            .ok_or(malformed("an AIR continue without a target"))?;
        let head = target.head.ok_or(malformed("an AIR continue to a labelled block"))?;
        let span = self.span(expr);
        self.exit_scope(target.mark, target.defer_mark, span)?;
        self.emit(StmtKind::Goto(head), span)
    }

    pub(super) fn lower_match(
        &mut self,
        expr: ExprId,
        scrutinee: ExprId,
        arms: List,
        dest: PlaceId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        let outer = self.live.len();
        let outer_defers = self.defers.len();
        let scrutinee = self.place_base(scrutinee)?;
        let start = arms.start as usize;
        let arms = self
            .body
            .arms
            .get(start..start + arms.len as usize)
            .ok_or(malformed("AIR match arms"))?;
        let join = self.block(BlockKind::Normal)?;
        for arm in arms {
            let mark = self.live.len();
            let defers = self.defers.len();
            let fail = self.block(BlockKind::Normal)?;
            self.test_pattern(arm.pat, scrutinee, fail, expr)?;
            if let Some(guard) = arm.guard {
                self.bind_pattern_phase(arm.pat, scrutinee, BindPhase::Guard)?;
                self.condition(guard, fail, mark, defers)?;
                self.bind_pattern_phase(arm.pat, scrutinee, BindPhase::Commit)?;
            } else {
                self.bind_pattern(arm.pat, scrutinee)?;
            }
            self.lower_into(arm.body, dest)?;
            if self.current.is_some() {
                self.exit_scope(mark, defers, span)?;
                self.emit(StmtKind::Goto(join), span)?;
            }
            self.live.truncate(mark);
            self.defers.truncate(defers);
            self.begin(fail)?;
        }
        self.emit(StmtKind::Unreachable, span)?;
        if self.has_jump(join) {
            self.begin(join)?;
            self.exit_scope(outer, outer_defers, span)?;
        }
        self.live.truncate(outer);
        self.defers.truncate(outer_defers);
        Ok(())
    }

    pub(super) fn test_switch(
        &mut self,
        on: Operand,
        value: u128,
        target: Block,
        span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let next = self.block(BlockKind::Normal)?;
        let start = ix(self.air.0.cases.len())?;
        self.air.0.cases.push(SwitchCase { value, target });
        let cases = Range { start, end: ix(self.air.0.cases.len())? };
        self.emit(StmtKind::SwitchInt { on, cases, otherwise: next }, span)?;
        self.begin(next)
    }

    fn declare_pattern(&mut self, pat: PatId) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        match self.pat(pat)? {
            Pat::Wild => Ok(()),
            Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none() => {
                let ty = self.binding_type(pat)?;
                let place = self.local(ty, LocalKind::Var(pat.0), ann.mutable)?;
                self.schedule(place, true, self.pat_span(pat))?;
                self.bind(pat, place)
            }
            _ => Err(BuildError::UnsupportedPat {
                pat,
                what: "an AIR destructuring declaration without an initializer",
            }),
        }
    }

    fn pattern_base(&mut self, pat: PatId, mut source: PlaceId) -> Result<PlaceId, BuildError>
using alloc: Alloc<'a> {
        let peel = match self.pat(pat)? {
            Pat::Tuple { .. }
            | Pat::TupleStruct { .. }
            | Pat::Struct { .. }
            | Pat::Record { .. }
            | Pat::Slice { .. }
            | Pat::Range { .. } => true,
            Pat::Path(_) if matches!(self.pat_def(pat), Some(Def::Const(_))) => {
                let ty = self.pattern_type(pat)?;
                !matches!(self.node(ty)?, PNode::Ref(..))
            }
            Pat::Path(_) => true,
            Pat::Lit(lit) | Pat::NegLit(lit) => {
                !matches!(lit, Lit::Str | Lit::ByteStr(_) | Lit::CStr)
            }
            _ => false,
        };
        if !peel {
            return Ok(source);
        }
        loop {
            let ty = self.air.0.places[source.index()].ty;
            let PNode::Ref(_, inner) = self.node(ty)? else {
                return Ok(source);
            };
            let inner = self.air_type(inner)?;
            source = self.project(source, Proj::Deref, inner)?;
        }
    }

    pub(super) fn bind_pattern(&mut self, pat: PatId, source: PlaceId) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        self.bind_pattern_phase(pat, source, BindPhase::Immediate)
    }

    fn bind_pattern_phase(
        &mut self,
        pat: PatId,
        source: PlaceId,
        phase: BindPhase,
    ) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let source = self.pattern_base(pat, source)?;
        let span = self.pat_span(pat);
        match self.pat(pat)? {
            Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } => Ok(()),
            Pat::Bind { ann, sub, .. } => {
                let ty = self.binding_type(pat)?;
                let src_ty = self.air.0.places[source.index()].ty;
                let by_ref = ann.by_ref.or(if ty != src_ty {
                    match self.node(ty)? {
                        PNode::Ref(mutbl, inner) if inner == self.ground_types[src_ty.index()] => {
                            Some(mutbl)
                        }
                        _ => None,
                    }
                } else {
                    None
                });
                let from = match (phase, by_ref) {
                    // The guard sees the matched place through a shared loan. A failing
                    // guard never moves the place or gives the arm a value to drop.
                    (BindPhase::Guard, None) => {
                        let source_ty = self.ground_types[src_ty.index()];
                        let ref_ty = self.new_type(PNode::Ref(Mutbl::Not, source_ty))?;
                        let reference = self.local(ref_ty, LocalKind::Temp(pat.0), false)?;
                        self.schedule(reference, true, span)?;
                        self.borrow(reference, source, BorrowKind::Shared, span)?;
                        let guarded = self.project(reference, Proj::Deref, src_ty)?;
                        self.bind(pat, guarded)?;
                        source
                    }
                    (BindPhase::Commit, Some(_)) => source,
                    (_, mode) => {
                        let dest = self.local(ty, LocalKind::Var(pat.0), ann.mutable)?;
                        self.schedule(dest, true, span)?;
                        if let Some(mutbl) = mode {
                            self.borrow(dest, source, Self::borrow_kind(mutbl), span)?;
                        } else {
                            self.assign(dest, Value::Use(self.consume(source)?), span)?;
                        }
                        self.bind(pat, dest)?;
                        if mode.is_some() { source } else { dest }
                    }
                };
                if let Some(sub) = sub {
                    self.bind_pattern_phase(sub, from, phase)?;
                }
                Ok(())
            }
            Pat::Or { .. } if !self.moves_in_pattern(pat)? => Ok(()),
            Pat::Tuple { .. }
            | Pat::TupleStruct { .. }
            | Pat::Struct { .. }
            | Pat::Record { .. }
            | Pat::Ref { .. }
            | Pat::Slice { .. } => {
                let fields = self.pattern_fields(pat, source)?;
                for &(pat, source) in &fields {
                    self.bind_pattern_phase(pat, source, phase)?;
                }
                Ok(())
            }
            _ => Err(BuildError::UnsupportedPat {
                pat,
                what: "an AIR pattern with unsupported binding structure",
            }),
        }
    }

    fn moves_in_pattern(&self, pat: PatId) -> Result<bool, BuildError> {
        match self.pat(pat)? {
            Pat::Bind { .. } => Ok(true),
            Pat::Ref { inner, .. } => self.moves_in_pattern(inner),
            Pat::Tuple { elems, .. }
            | Pat::TupleStruct { elems, .. }
            | Pat::Slice { elems, .. }
            | Pat::Or { alts: elems } => {
                let start = elems.start as usize;
                let pats = self
                    .body
                    .pat_lists
                    .get(start..start + elems.len as usize)
                    .ok_or(malformed("an AIR pattern list"))?;
                for &child in pats {
                    if self.moves_in_pattern(child)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                let start = fields.start as usize;
                let fields = self
                    .body
                    .field_pats
                    .get(start..start + fields.len as usize)
                    .ok_or(malformed("an AIR field pattern list"))?;
                for field in fields {
                    if self.moves_in_pattern(field.pat)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }

    fn pattern_type(&mut self, pat: PatId) -> Result<AirTy, BuildError> using alloc: Alloc<'a> {
        let ty = self.checked.pat_ty.get(pat.ix()).copied().ok_or(malformed("a pattern type"))?;
        self.check_type(ty)
    }

    fn pat_def(&self, pat: PatId) -> Option<Def> {
        let row = self.checked.pat_defs.column::<0>().iter().position(|&p| p == pat)?;
        Some(self.checked.pat_defs.column::<1>()[row])
    }

    fn ctor(&self, pat: PatId) -> Option<(blaze_typeck::ItemKey, u32)> {
        match self.pat_def(pat)? {
            Def::Adt(adt) => Some((adt, 0)),
            Def::Ctor { adt, variant, .. } => Some((adt, variant)),
            _ => None,
        }
    }

    fn test_pattern(
        &mut self,
        pat: PatId,
        source: PlaceId,
        fail: Block,
        expr: ExprId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let source = self.pattern_base(pat, source)?;
        let span = self.pat_span(pat);
        match self.pat(pat)? {
            Pat::Wild | Pat::Bind { sub: None, .. } => {}
            Pat::Bind { sub: Some(sub), .. } => self.test_pattern(sub, source, fail, expr)?,
            Pat::Lit(lit) | Pat::NegLit(lit) => {
                let rhs = self.pattern_lit(pat, source, lit)?;
                let cond = self.test_value(expr, BinOp::Eq, Operand::Copy(source), rhs)?;
                self.test_switch(cond, 0, fail, span)?;
            }
            Pat::Range { lo, hi, inclusive } => {
                for (bound, op) in
                    [(lo, BinOp::Ge), (hi, if inclusive { BinOp::Le } else { BinOp::Lt })]
                {
                    if let Some(bound) = bound {
                        let rhs = match self.pat(bound)? {
                            Pat::Lit(lit) | Pat::NegLit(lit) => {
                                self.pattern_lit(bound, source, lit)?
                            }
                            Pat::Path(_) => self.pattern_const(bound, source)?,
                            _ => {
                                return Err(BuildError::UnsupportedPat {
                                    pat: bound,
                                    what: "a named AIR range boundary",
                                });
                            }
                        };
                        let cond = self.test_value(expr, op, Operand::Copy(source), rhs)?;
                        self.test_switch(cond, 0, fail, span)?;
                    }
                }
            }
            Pat::Or { alts } => {
                let done = self.block(BlockKind::Normal)?;
                let start = alts.start as usize;
                let alts = self
                    .body
                    .pat_lists
                    .get(start..start + alts.len as usize)
                    .ok_or(malformed("an AIR or-pattern list"))?;
                for (i, &alt) in alts.iter().enumerate() {
                    let next =
                        if i + 1 == alts.len() { fail } else { self.block(BlockKind::Normal)? };
                    self.test_pattern(alt, source, next, expr)?;
                    self.emit(StmtKind::Goto(done), span)?;
                    if next != fail {
                        self.begin(next)?;
                    }
                }
                self.begin(done)?;
            }
            Pat::Path(_) if matches!(self.pat_def(pat), Some(Def::Const(_))) => {
                let rhs = self.pattern_const(pat, source)?;
                let cond = self.test_value(expr, BinOp::Eq, Operand::Copy(source), rhs)?;
                self.test_switch(cond, 0, fail, span)?;
            }
            Pat::Path(_) | Pat::Struct { .. } | Pat::TupleStruct { .. } => {
                let (item, variant) = self.ctor(pat).ok_or(BuildError::UnsupportedPat {
                    pat,
                    what: "an unresolved constructor pattern in AIR",
                })?;
                let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                if adt.kind == AdtKind::Enum {
                    let facts = self.adts.facts();
                    let mut discr = 0i128;
                    for i in 0..=variant {
                        if let Some(explicit) = facts
                            .discriminant(item, i)
                            .map_err(|m| BuildError::MissingRecord { item: m.item })?
                        {
                            discr = explicit;
                        } else if i > 0 {
                            discr = discr.wrapping_add(1);
                        }
                    }
                    let tag = self.enum_discriminant(expr, source, item)?;
                    let ty = self.operand_type(tag);
                    let bits = self.constant(ty, ConstKind::Scalar { bits: discr as u128 })?;
                    let cond = self.test_value(expr, BinOp::Eq, tag, bits)?;
                    self.test_switch(cond, 0, fail, span)?;
                }
                for &(pat, src) in &self.pattern_fields(pat, source)? {
                    self.test_pattern(pat, src, fail, expr)?;
                }
            }
            Pat::Tuple { .. } | Pat::Ref { .. } | Pat::Record { .. } => {
                for &(pat, src) in &self.pattern_fields(pat, source)? {
                    self.test_pattern(pat, src, fail, expr)?;
                }
            }
            Pat::Slice { elems, rest } => {
                let len_ty = self.new_type(PNode::Uint(blaze_typeck::UintTy::Usize))?;
                let len = self.temp(len_ty, expr)?;
                self.assign(len, Value::Len(source), span)?;
                let count = elems.len - u32::from(rest.is_some());
                let count = self.constant(len_ty, ConstKind::Scalar { bits: u128::from(count) })?;
                let op = if rest.is_some() { BinOp::Ge } else { BinOp::Eq };
                let cond = self.test_value(expr, op, Operand::Copy(len), count)?;
                self.test_switch(cond, 0, fail, span)?;
                for &(pat, src) in &self.pattern_fields(pat, source)? {
                    self.test_pattern(pat, src, fail, expr)?;
                }
            }
            Pat::Missing => return Err(malformed("a missing AIR pattern")),
        }
        Ok(())
    }

    fn pattern_lit(
        &mut self,
        pat: PatId,
        source: PlaceId,
        lit: Lit,
    ) -> Result<Operand, BuildError>
using alloc: Alloc<'a> {
        let ty = self.air.0.places[source.index()].ty;
        let neg = matches!(self.pat(pat)?, Pat::NegLit(_));
        let owner = self.body.owner;
        let missing = BuildError::NoPatValue { pat };
        let bits = match lit {
            Lit::Bool(value) => u128::from(value),
            Lit::Char | Lit::Int(_) => {
                let value = self.adts.int_pat(owner, pat).ok_or(missing)?;
                if neg { value.wrapping_neg() } else { value }
            }
            Lit::Float(_) => {
                let value = self.adts.float_pat(owner, pat).ok_or(missing)?;
                let sign = match self.node(ty)? {
                    PNode::Float(blaze_typeck::FloatTy::F16) => 15,
                    PNode::Float(blaze_typeck::FloatTy::F32) => 31,
                    PNode::Float(blaze_typeck::FloatTy::F64) => 63,
                    PNode::Float(blaze_typeck::FloatTy::F128) => 127,
                    _ => return Err(malformed("an AIR float pattern of non-float type")),
                };
                if neg { value ^ (1u128 << sign) } else { value }
            }
            _ => {
                return Err(BuildError::UnsupportedPat {
                    pat,
                    what: "a string-like literal pattern in AIR",
                });
            }
        };
        self.constant(ty, ConstKind::Scalar { bits })
    }

    fn pattern_const(&mut self, pat: PatId, source: PlaceId) -> Result<Operand, BuildError>
using alloc: Alloc<'a> {
        let Some(Def::Const(key)) = self.pat_def(pat) else {
            return Err(malformed("an AIR pattern constant without a definition"));
        };
        let ty = self.air.0.places[source.index()].ty;
        if !matches!(
            self.node(ty)?,
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Pat(..)
        ) {
            return Err(BuildError::UnsupportedPat { pat, what: "a non-scalar AIR pattern constant" });
        }
        let args = self.ground_args(self.checked.pat_const_args_of(pat).unwrap_or(List::EMPTY))?;
        let kind = ConstKind::Item {
            item: self.item(key, ref_kind::CONST)?,
            args: self.type_list(args, 0)?,
        };
        self.constant(ty, kind)
    }

    fn pattern_fields(
        &mut self,
        pat: PatId,
        source: PlaceId,
    ) -> Result<blaze_own::Vec<(PatId, PlaceId), A>, BuildError>
using alloc: Alloc<'a> {
        let ty = self.air.0.places[source.index()].ty;
        let mut out = blaze_own::Vec::new_in(self.backing);
        match self.pat(pat)? {
            Pat::Ref { inner, .. } => {
                let PNode::Ref(_, pointee) = self.node(ty)? else {
                    return Err(malformed("a reference pattern of non-reference type"));
                };
                let ty = self.air_type(pointee)?;
                out.push((inner, self.project(source, Proj::Deref, ty)?));
            }
            Pat::Tuple { elems, rest } | Pat::TupleStruct { elems, rest, .. } => {
                let (count, variant) = match self.node(ty)? {
                    PNode::Tuple(fields) => (fields.len, 0),
                    PNode::Adt(item, _) => {
                        let (_, variant) =
                            self.ctor(pat).ok_or(malformed("a tuple constructor pattern"))?;
                        let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                        (
                            adt.variants
                                .get(variant as usize)
                                .ok_or(malformed("a tuple constructor variant"))?
                                .fields
                                .len,
                            variant,
                        )
                    }
                    _ => return Err(malformed("a tuple pattern's aggregate type")),
                };
                let src = self.variant_place(source, variant)?;
                let start = elems.start as usize;
                let pats = self
                    .body
                    .pat_lists
                    .get(start..start + elems.len as usize)
                    .ok_or(malformed("a tuple pattern list"))?;
                for (i, &child) in pats.iter().enumerate() {
                    let i = ix(i)?;
                    let index =
                        if rest.is_some_and(|rest| i >= rest) { count - elems.len + i } else { i };
                    let ty = self.field_type(ty, variant, index)?;
                    out.push((child, self.project(src, Proj::Field(index), ty)?));
                }
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                let (variant, names) = match self.node(ty)? {
                    PNode::Record(schema, _) => {
                        let names = self
                            .subst
                            .ground
                            .view()
                            .record_names(schema)
                            .ok_or(malformed("record pattern names"))?;
                        let mut copied = blaze_own::Vec::new_in(self.backing);
                        copied.extend_from_slice(names);
                        (0, copied)
                    }
                    PNode::Adt(item, _) => {
                        let (_, variant) =
                            self.ctor(pat).ok_or(malformed("a brace pattern constructor"))?;
                        let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                        let range = adt
                            .variants
                            .get(variant as usize)
                            .ok_or(malformed("a brace pattern variant"))?
                            .fields;
                        let mut names = blaze_own::Vec::new_in(self.backing);
                        names.extend(
                            adt.fields[range.start as usize..(range.start + range.len) as usize]
                                .iter()
                                .map(|field| field.name),
                        );
                        (variant, names)
                    }
                    _ => return Err(malformed("a brace pattern of non-aggregate type")),
                };
                let src = self.variant_place(source, variant)?;
                let start = fields.start as usize;
                let fields = self
                    .body
                    .field_pats
                    .get(start..start + fields.len as usize)
                    .ok_or(malformed("brace pattern fields"))?;
                for field in fields {
                    let index = names
                        .iter()
                        .position(|&name| name == field.name)
                        .ok_or(malformed("a named pattern field"))?;
                    let index = ix(index)?;
                    let ty = self.field_type(ty, variant, index)?;
                    out.push((field.pat, self.project(src, Proj::Field(index), ty)?));
                }
            }
            Pat::Slice { elems, rest } => {
                let item = match self.node(ty)? {
                    PNode::Array(item, _) | PNode::Slice(item) => self.air_type(item)?,
                    _ => return Err(malformed("an AIR slice pattern of non-slice type")),
                };
                let start = elems.start as usize;
                let pats = self
                    .body
                    .pat_lists
                    .get(start..start + elems.len as usize)
                    .ok_or(malformed("slice pattern elements"))?;
                let min_length = elems.len - u32::from(rest.is_some());
                for (j, &child) in pats.iter().enumerate() {
                    let j = ix(j)?;
                    if rest == Some(j) {
                        if self.pat(child)? != Pat::Wild {
                            let ty = self.pattern_type(child)?;
                            let proj = Proj::Subslice { from: j, to: elems.len - j - 1, from_end: true };
                            out.push((child, self.project(source, proj, ty)?));
                        }
                        continue;
                    }
                    let from_end = rest.is_some_and(|rest| j > rest);
                    let offset = if from_end { elems.len - j } else { j };
                    out.push((
                        child,
                        self.project(
                            source,
                            Proj::ConstIndex { offset, min_length, from_end },
                            item,
                        )?,
                    ));
                }
            }
            Pat::Path(_) => {}
            _ => return Err(malformed("an unexpected structural AIR pattern")),
        }
        Ok(out)
    }
}
