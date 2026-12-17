use core::alloc::Allocator;

use blaze_typeck::typed_body::{
    AirTy, BinOp, Block, BlockKind, BorrowKind, CastKind, ConstKind, LocalKind, Operand, Place, PlaceId, Proj,
    Range, Span, StmtKind, SwitchCase, Value, ref_kind,
};
use blaze_own::{Alloc, blaze_int::Cast, cap::Vec};
use super::{Guarded, guard, scratch};
use super::expr::UnionTransfer;
use blaze_typeck::{
    AdtKind, BinOp as RustBin, Def, Expr, ExprId, FloatTy, List, Lit, Mutbl, Name, PNode, Pat,
    PatId, Stmt, StmtId, UintTy, UnionPat,
};

use super::{
    BindingTy, BuildError, IndexSlots, Lower, NonParamLocalKind, Target, ix, list_range,
    malformed, missing_record, visit_extended_place, visit_extended_temps,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum BindPhase<'g> {
    Immediate,
    Guard { aliases: &'g [(Name, PatId)] },
    Commit,
    Existing,
}

// An or-pattern, its selected alternative, and the number of alternatives.
type Choice = (PatId, usize, usize);

enum PatternChildren {
    All,
    Selected(PatId),
    Skip,
}

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    // A move on one edge cannot invalidate the origins on sibling edges or
    // loop backedges. Restore the enclosing depth even when lowering fails.
    pub(super) fn in_control(
        &mut self,
        lower: impl FnOnce(&mut Self) -> Result<(), BuildError>,
    ) -> Result<(), BuildError> {
        let outer = self.control_depth;
        self.control_depth = outer.checked_add(1).ok_or(malformed("AIR control nesting overflow"))?;
        let result = lower(self);
        self.control_depth = outer;
        // Resolve backedges before a straight-line move or reference rebind
        // can retire a source used inside this control-flow region.
        if outer == 0 && result.is_ok() {
            self.finish_origin_flows()?;
        }
        result
    }

    pub(super) fn unit(&mut self, place: PlaceId, span: Span) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let ty = self.place_row(place)?.ty;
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
        let labelled = self
            .body
            .exprs
            .iter()
            .any(|e| matches!(e, Expr::Break { target, .. } if *target == expr));
        if labelled {
            let exit = self.block(BlockKind::Normal)?;
            self.in_control(|cx| with alloc = alloc {
                cx.lower_block_contents(expr, stmts, tail, dest, Some(exit))
            })
        } else {
            self.lower_block_contents(expr, stmts, tail, dest, None)
        }
    }

    fn lower_block_contents(
        &mut self,
        expr: ExprId,
        stmts: List,
        tail: Option<ExprId>,
        dest: PlaceId,
        exit: Option<Block>,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let mut mark = self.work.0.live.len();
        let alloc_scope_mark = self.work.0.alloc_scopes.len();
        let defer_mark = self.work.0.defers.len();
        let span = self.span(expr);
        if let Some(exit) = exit {
            let scoped_region_mark = self.work.0.scoped_regions.len();
            self.work.0.targets.push(Target {
                loop_id: 0, expr, dest, head: None, backedge: false, exit, mark, defer_mark,
                local_mark: self.air.0.locals.len(),
                alloc_scope_mark: scoped_region_mark,
            });
        }
        let list = self
            .body
            .stmt_lists
            .get(list_range(stmts)?)
            .ok_or(malformed("a block's statement list"))?;
        let suffix = self.outlined_suffix(expr);
        let limit = suffix.map_or(list.len(), |(split, _)| split);
        let prefix = list.get(..limit).ok_or(malformed("an outline split outside its block"))?;
        for &stmt in prefix {
            let first = self.work.0.live.len();
            self.statement(stmt, expr)?;
            if self.body.super_lets.binary_search(&stmt).is_ok() {
                // The enclosing expression's temporary scope now owns these entries.
                let promoted = self.work.0.live.get_mut(first..).ok_or(malformed("a super let scope"))?;
                let count = promoted.len();
                for live in promoted {
                    live.super_block = Some(expr);
                }
                let scope = self.work.0.live.get_mut(mark..).filter(|scope| scope.len() >= count)
                    .ok_or(malformed("a super let enclosing scope"))?;
                scope.rotate_right(count);
                for live in scope {
                    live.cleanup = None;
                }
                mark += count;
                if exit.is_some() {
                    self.work.0.targets.last_mut().ok_or(malformed("an AIR labelled block target"))?.mark = mark;
                }
            }
            if self.current.is_none() {
                break;
            }
        }
        let before_tail = self.work.0.live.len();
        if self.current.is_some() {
            if let Some((_, region)) = suffix {
                self.emit_outline(region, Some(dest), expr)?;
            } else {
                self.result(tail, dest, span)?;
            }
        }
        let keep_tail = tail.is_some()
            && suffix.is_none()
            && !self.body.is_with_block(expr)
            && self.body.expr_edition(expr) != blaze_typeck::Edition::E2024
            && exit.is_none();
        if self.current.is_some() {
            self.run_defers(defer_mark, span)?;
            if keep_tail {
                self.drop_range(mark, before_tail, span)?;
                self.remove_live_range(mark, before_tail)?;
            } else {
                self.finish_initializer(mark, self.work.0.live.len(), span)?;
            }
            if let Some(exit) = exit {
                self.emit(StmtKind::Goto(exit), span)?;
            }
        } else {
            self.work.0.live.truncate(mark);
        }
        self.work.0.defers.truncate(defer_mark);
        self.work.0.alloc_scopes.truncate(alloc_scope_mark);
        if let Some(exit) = exit {
            self.work.0.targets.pop();
            if self.has_jump(exit)? {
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
                    self.work.0.defers.push(cleanup);
                    return Ok(());
                }
                let mark = self.work.0.live.len();
                let defer_mark = self.work.0.defers.len();
                self.discard(expr)?;
                if self.current.is_some() {
                    self.exit_scope(mark, defer_mark, self.span(expr))?;
                }
                self.work.0.live.truncate(mark);
                self.work.0.defers.truncate(defer_mark);
                Ok(())
            }
            Stmt::Let { pat, init, else_, .. } => {
                if let Some(otherwise) = else_ {
                    if self.body.super_lets.binary_search(&stmt).is_ok() {
                        return Err(self.unsupported(otherwise, "a `super let` with an `else` block"));
                    }
                }
                self.let_stmt(block, pat, init, else_)?;
                // The initializer still sees the enclosing capability. Ordinary
                // bindings named alloc never replace a lexical provider.
                if self.current.is_some() && self.body.is_with_stmt(stmt)
                    && matches!(self.pat(pat)?, Pat::Bind { name: blaze_typeck::UsingParam::ALLOC_NAME, .. })
                {
                    let place = self.binding(pat)?;
                    let live_index = self.work.0.live.len();
                    self.push_alloc_scope((place, place), live_index)?;
                }
                Ok(())
            }
        }
    }

    // A buffer can have trivial Rust glue and still own elements that need
    // teardown. Prove the payload and the selected library method inert.
    pub(super) fn bump_payload_needs_drop(
        &mut self,
        value: blaze_typeck::PTy,
        context: blaze_typeck::PTy,
        explicit: Option<(PatId, PatId)>,
        receiver: Place,
        provider: Place,
    ) -> Result<bool, BuildError> {
        use blaze_typeck::drop_with::{DropItem, DropWithPlan, bump_drop_method, plan_drop_with};
        let adts = self.adts;
        let Some(names) = adts.type_names() else { return Ok(true) };
        // AIR types are already substituted. Both sides of the proof need
        // checked bindings, even when the provider came from a using slot.
        let binding = |place: Place| -> Result<Option<PatId>, BuildError> {
            if place.parent.is_some() {
                return Ok(None);
            }
            let decl = self.air.0.locals.get(place.local.index()).ok_or(malformed("an AIR drop local"))?;
            Ok(match decl.kind {
                LocalKind::Var(id) => Some(PatId(id)),
                LocalKind::Param(index) => {
                    let Some(&pat) = self.body.params.get(crate::u32_to_usize(index)) else {
                        return Ok(None);
                    };
                    // Hidden ABI slots and tuple spreading can change indices.
                    let bound = self.work.0.bindings.get(pat.ix()).copied().flatten();
                    (bound == Some(self.root_place(place.local)?)).then_some(pat)
                }
                LocalKind::Temp(_) | LocalKind::DropFlag(_) | LocalKind::Return => None,
            })
        };
        let (pat, owner) = if let Some(pair) = explicit {
            pair
        } else {
            let (Some(pat), Some(owner)) = (binding(receiver)?, binding(provider)?) else {
                return Ok(true);
            };
            (pat, owner)
        };
        let tys = self.checked.types.view();
        let source = *self.checked.local_ty.get(pat.ix()).ok_or(malformed("a binding type"))?;
        let owner = *self.checked.local_ty.get(owner.ix()).ok_or(malformed("a region owner type"))?;
        let item = |key| {
            let mut role = DropItem::Unknown;
            if names.item_path(key, &mut |path| role = DropItem::from_path(path)) {
                role
            } else {
                DropItem::Unknown
            }
        };
        // The symbolic walk rejects every nominal field and generic parameter,
        // including ones nested inside tuples, records and arrays.
        let backing = self.backing;
        let mut selection_error = None;
        let plan = plan_drop_with(
            tys,
            source,
            owner,
            item,
            |ty| matches!(super::place::symbolic_needs_drop(tys, ty, backing), Ok(false)),
            || {
                let target = match adts.drop_with_impl(value, context, self.subst.ground) {
                    Ok(target) => target,
                    Err(error) => {
                        selection_error = Some(error);
                        return false;
                    }
                };
                let mut inert = false;
                names.item_path(target.item, &mut |path| inert = bump_drop_method(path)) && inert
            },
        );
        if let Some(error) = selection_error {
            return Err(error);
        }
        Ok(plan != DropWithPlan::ElidedBumpNoDrop)
    }

    fn let_source(&mut self, pat: PatId, init: ExprId) -> Result<PlaceId, BuildError>
    using alloc: Alloc<'a> {
        // Keep the original place for borrows and moves. Only an integer
        // coercion needs a new destination before we test the pattern.
        let init = self.unadjusted_parens(init)?;
        let src = self.adjusted_type(init)?;
        if self.is_integer(src)? {
            let target = self.pattern_type(pat)?.air_ty();
            if src != target && self.is_integer(target)? {
                let dest = self.temp(target, init)?;
                self.lower_into(init, dest)?;
                return Ok(dest);
            }
        }
        self.place_base(init)
    }

    fn let_stmt(
        &mut self,
        block: ExprId,
        pat: PatId,
        init: Option<ExprId>,
        else_: Option<ExprId>,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.pat_span(pat);
        if let (Pat::Bind { ann: blaze_typeck::BindAnn { by_ref: None, mutable }, sub: None, .. }, None)
            = (self.pat(pat)?, else_)
        {
            let ty = self.binding_type(pat)?;
            let place = self.declare_var(ty, pat, mutable)?;
            self.schedule(place, true, span)?;
            if let Some(init) = init {
                // A reference initializer extends storage through the let scope.
                let mark = self.work.0.live.len();
                let defers = self.work.0.defers.len();
                let mut extended = self.extended_temps(init, false)?;
                blaze_own::swap_linear(&mut self.work.0.active_extended, &mut extended.0);
                self.lower_into(init, place)?;
                if self.current.is_some() {
                    if self.work.0.active_extended.is_empty() {
                        self.exit_scope(mark, defers, self.span(init))?;
                        self.work.0.live.truncate(mark);
                        self.work.0.defers.truncate(defers);
                    } else {
                        let start = mark.checked_sub(1).ok_or(malformed("an unscheduled let binding"))?;
                        let scope = self.work.0.live.get_mut(start..).filter(|scope| !scope.is_empty())
                            .ok_or(malformed("a missing let initializer scope"))?;
                        scope.rotate_left(1);
                        self.finish_initializer(start, self.work.0.live.len() - 1, span)?;
                    }
                }
                blaze_own::swap_linear(&mut self.work.0.active_extended, &mut extended.0);
            }
            return self.bind(pat, place);
        }
        let Some(init) = init else {
            return self.declare_pattern(pat);
        };
        if else_.is_none()
            && matches!(self.pat(pat)?, Pat::Wild)
            && self.is_pure_local_place(init)?
        {
            // A pure local place is neither read nor captured by a wildcard let.
            return Ok(());
        }
        let mark = self.work.0.live.len();
        let defers = self.work.0.defers.len();
        let mut extended = self.extended_temps(init, self.pattern_extends_temps(pat)?)?;
        blaze_own::swap_linear(&mut self.work.0.active_extended, &mut extended.0);
        let source = self.let_source(pat, init)?;
        let after_init = self.work.0.live.len();
        let mut choice = scratch(Vec::new(), alloc);
        self.complete_choices(pat, &mut choice)?;
        if let Some(otherwise) = else_ {
            let matched = self.block(BlockKind::Normal)?;
            let failure = self.block(BlockKind::Normal)?;
            self.test_and_bind(pat, source, failure, block, &mut choice)?;
            self.emit(StmtKind::Goto(matched), span)?;
            self.begin(failure)?;
            self.exit_scope(mark, defers, span)?;
            let bad_scope = || malformed("a let-else scope outside its enclosing block");
            let success_locals = scratch(Vec::from_slice(self.work.0.live.get(mark..).ok_or_else(bad_scope)?), alloc);
            let success_defers = scratch(Vec::from_slice(self.work.0.defers.get(defers..).ok_or_else(bad_scope)?), alloc);
            self.work.0.live.truncate(mark);
            self.work.0.defers.truncate(defers);
            self.in_control(|cx| with alloc = alloc { cx.discard(otherwise) })?;
            if self.current.is_some() {
                return Err(malformed("the else of an AIR let-else returned"));
            }
            self.work.0.live.truncate(mark);
            self.work.0.defers.truncate(defers);
            self.work.0.live.extend_from_slice(&success_locals);
            self.work.0.defers.extend_from_slice(&success_defers);
            self.begin(matched)?;
        } else if choice.is_empty() {
            self.bind_pattern(pat, source)?;
        } else {
            let matched = self.block(BlockKind::Normal)?;
            let failure = self.block(BlockKind::Normal)?;
            self.test_and_bind(pat, source, failure, block, &mut choice)?;
            self.emit(StmtKind::Goto(matched), span)?;
            self.begin(failure)?;
            self.emit(StmtKind::Unreachable, span)?;
            self.begin(matched)?;
        }
        self.finish_initializer(mark, after_init, span)?;
        blaze_own::swap_linear(&mut self.work.0.active_extended, &mut extended.0);
        Ok(())
    }

    fn pattern_extends_temps(&self, root: PatId) -> Result<bool, BuildError> using alloc: Alloc<'a> {
        let mut extends = false;
        self.walk_pattern(root, |_, form| {
            // Reference patterns do not extend their initializer. In
            // `let &ref x = &temp()`, the initializer's borrow does that.
            if matches!(form, Pat::Ref { .. }) {
                return Ok(PatternChildren::Skip);
            }
            if let Pat::Bind { ann, .. } = form {
                extends |= ann.by_ref.is_some();
            }
            Ok(PatternChildren::All)
        })?;
        Ok(extends)
    }

    fn extended_temps(&self, expr: ExprId, extend_place: bool) -> Result<Guarded<'a, Vec<ExprId>>, BuildError> using alloc: Alloc<'a> {
        let mut extended = guard(Vec::new(), alloc);
        let mut visit = |expr| {
            with alloc = alloc {
                extended.0.push(expr);
            }
            false
        };
        if extend_place {
            visit_extended_place(self.body, expr, &mut visit)
                .ok_or(malformed("an extending place expression"))?;
        }
        visit_extended_temps(self.body, self.checked, expr, &mut visit)
            .ok_or(malformed("an extending expression"))?;
        Ok(extended)
    }

    fn finish_initializer(
        &mut self,
        start: usize,
        end: usize,
        span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let extended = &self.work.0.active_extended;
        if extended.is_empty() {
            self.drop_range(start, end, span)?;
            self.remove_live_range(start, end)?;
            return Ok(());
        }
        let is_extended = |entry: &super::Live| -> Result<bool, BuildError> {
            // A `super let` binding promoted out of an extending block (e.g. `core::pin::pin!`)
            // survives with the enclosing `let` scope; one inside a call argument does not.
            if entry.super_block.map_or(false, |block| extended.contains(&block)) {
                return Ok(true);
            }
            let local = self.place_row(entry.place)?.local;
            let row = self.air.0.locals.get(local.index()).ok_or(malformed("an AIR temporary local"))?;
            Ok(matches!(row.kind, LocalKind::Temp(expr) if extended.contains(&ExprId(expr))))
        };
        // Keep both groups in evaluation order. Only the borrowed places
        // survive the statement; sibling operands still clean up here.
        let mut entries = scratch(Vec::new(), alloc);
        let temps = self.work.0.live.get(start..end).ok_or(malformed("an initializer scope"))?;
        for entry in temps {
            if is_extended(entry)? {
                entries.push(*entry);
            }
        }
        let first_short = start + entries.len();
        for entry in temps {
            if !is_extended(entry)? {
                entries.push(*entry);
            }
        }
        let scope = self.work.0.live.get_mut(start..).ok_or(malformed("an initializer scope"))?;
        scope.get_mut(..entries.len()).ok_or(malformed("an initializer temporary list"))?
            .copy_from_slice(&entries);
        for entry in scope {
            entry.cleanup = None;
        }
        self.drop_range(first_short, end, span)?;
        self.remove_live_range(first_short, end)?;
        Ok(())
    }

    // A branch can lend a temporary to the enclosing let. Keep its storage live on
    // the edge to the join, but don't schedule its cleanup in a sibling branch.
    // Drop elaboration at scope exit tests which locals were initialized.
    fn finish_branch(
        &mut self,
        mark: usize,
        defers: usize,
        joined: &mut Vec<super::Live>,
        span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        self.run_defers(defers, span)?;
        self.finish_initializer(mark, self.work.0.live.len(), span)?;
        for mut entry in self.work.0.live.get(mark..).ok_or(malformed("an AIR branch scope"))?.iter().copied() {
            // The merged prefix includes earlier arms' conditional entries.
            // A cleanup cached in this arm would skip those entries on unwind.
            entry.cleanup = None;
            joined.push(entry);
        }
        Ok(())
    }

    fn condition(
        &mut self,
        mut cond: ExprId,
        fail: Block,
        mark: usize,
        defers: usize,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        while let Expr::Paren(inner) = self.expr(cond)? {
            cond = inner;
        }
        let form = self.expr(cond)?;
        if let Expr::Let { pat, init } = form {
            let src = self.let_source(pat, init)?;
            let cleanup = self.block(BlockKind::Normal)?;
            let mut choice = scratch(Vec::new(), alloc);
            self.complete_choices(pat, &mut choice)?;
            self.test_and_bind(pat, src, cleanup, cond, &mut choice)?;
            let success = self
                .current
                .take()
                .ok_or(malformed("an AIR pattern with no success continuation"))?;
            self.begin(cleanup)?;
            self.exit_scope(mark, defers, self.span(cond))?;
            self.emit(StmtKind::Goto(fail), self.span(cond))?;
            self.current = Some(success);
            Ok(())
        } else if let Expr::Binary { op: RustBin::And, lhs, rhs } = form {
            self.condition(lhs, fail, mark, defers)?;
            self.condition(rhs, fail, mark, defers)
        } else {
            let value = self.boolean_condition(cond)?;
            if self.work.0.live.len() == mark {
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

    pub(super) fn pattern_boolean(
        &mut self, expr: ExprId, dest: PlaceId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        let mark = self.work.0.live.len();
        let defers = self.work.0.defers.len();
        let fail = self.block(BlockKind::Normal)?;
        let join = self.block(BlockKind::Normal)?;
        self.condition(expr, fail, mark, defers)?;
        self.exit_scope(mark, defers, span)?;
        self.work.0.live.truncate(mark);
        self.work.0.defers.truncate(defers);
        let ty = self.place_row(dest)?.ty;
        let yes = self.constant(ty, ConstKind::Scalar { bits: 1 })?;
        self.assign(dest, Value::Use(yes), span)?;
        self.emit(StmtKind::Goto(join), span)?;
        self.begin(fail)?;
        let no = self.constant(ty, ConstKind::Scalar { bits: 0 })?;
        self.assign(dest, Value::Use(no), span)?;
        self.emit(StmtKind::Goto(join), span)?;
        self.begin(join)
    }

    fn boolean_condition(&mut self, cond: ExprId) -> Result<Operand, BuildError> using alloc: Alloc<'a>
    {
        let mark = self.work.0.live.len();
        let defers = self.work.0.defers.len();
        let value = self.operand(cond)?;
        let ty = self.new_type(PNode::Bool)?;
        let result = self.local(ty, NonParamLocalKind::Temp(cond.0), false)?;
        let span = self.span(cond);
        self.assign(result, Value::Use(value), span)?;
        self.exit_scope(mark, defers, span)?;
        self.work.0.live.truncate(mark);
        self.work.0.defers.truncate(defers);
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
        let mark = self.work.0.live.len();
        let defers = self.work.0.defers.len();
        let pre_2024 = self.body.expr_edition(expr) != blaze_typeck::Edition::E2024;
        let scrutinee = if pre_2024 { Some(self.expr(cond)?) } else { None };
        let keep = if let Some(Expr::Let { pat, init }) = scrutinee {
            // Before 2024 the enclosing temporary scope owns the scrutinee,
            // including across the join when the if-let is a subexpression.
            let source = self.let_source(pat, init)?;
            let keep = self.work.0.live.len();
            let mut choice = scratch(Vec::new(), alloc);
            self.complete_choices(pat, &mut choice)?;
            self.test_and_bind(pat, source, fail, expr, &mut choice)?;
            keep
        } else {
            self.condition(cond, fail, mark, defers)?;
            mark
        };
        let mut joined = scratch(Vec::new(), alloc);
        self.lower_into(then, dest)?;
        if self.current.is_some() {
            self.finish_branch(keep, defers, &mut joined, span)?;
            self.emit(StmtKind::Goto(join), span)?;
        }
        self.work.0.live.truncate(keep);
        self.work.0.defers.truncate(defers);
        self.begin(fail)?;
        self.result(else_, dest, span)?;
        if self.current.is_some() {
            self.finish_branch(keep, defers, &mut joined, span)?;
            self.emit(StmtKind::Goto(join), span)?;
        }
        self.work.0.live.truncate(keep);
        self.work.0.defers.truncate(defers);
        if self.has_jump(join)? {
            self.begin(join)?;
            self.work.0.live.extend_from_slice(&joined);
        } else {
            self.work.0.live.truncate(mark);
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
        let mark = self.work.0.live.len();
        let defers = self.work.0.defers.len();
        self.lower_into(rhs, dest)?;
        if self.current.is_some() {
            self.exit_scope(mark, defers, span)?;
            self.emit(StmtKind::Goto(joined), span)?;
        }
        self.work.0.live.truncate(mark);
        self.work.0.defers.truncate(defers);
        self.begin(short)?;
        let ty = self.place_row(dest)?.ty;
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
        let live_mark = self.work.0.live.len();
        let defer_mark = self.work.0.defers.len();
        self.next_loop_id = self.next_loop_id.checked_add(1).ok_or(malformed("AIR loop ID overflow"))?;
        let scoped_region_mark = self.work.0.scoped_regions.len();
        self.work.0.targets.push(Target {
            loop_id: self.next_loop_id, expr, dest, head: Some(head), backedge: false,
            local_mark: self.air.0.locals.len(),
            alloc_scope_mark: scoped_region_mark,
            exit, mark: live_mark, defer_mark,
        });
        self.emit(StmtKind::Goto(head), span)?;
        self.begin(head)?;
        self.discard(body)?;
        if self.current.is_some() {
            self.exit_scope(live_mark, defer_mark, span)?;
            self.emit(StmtKind::Goto(head), span)?;
            let target = self.work.0.targets.last_mut().ok_or(malformed("an AIR loop target"))?;
            target.backedge = true;
        }
        self.work.0.live.truncate(live_mark);
        self.work.0.defers.truncate(defer_mark);
        let target = self.work.0.targets.pop().ok_or(malformed("an AIR loop target"))?;
        if target.backedge {
            self.propagate_loop_backedge(target)?;
            self.validate_loop_checks(target.loop_id)?;
        }
        // Later writes can reach these checks only through an enclosing backedge.
        let enclosing_id = self.active_loop().map(|outer| outer.loop_id);
        let retain = |loop_id: &mut u32| {
            if *loop_id != target.loop_id {
                return true;
            }
            let Some(outer_id) = enclosing_id else { return false };
            *loop_id = outer_id;
            true
        };
        self.work.0.checked_calls.retain_mut(|entry| retain(&mut entry.loop_id));
        self.work.0.checked_captures.retain_mut(|entry| retain(&mut entry.loop_id));
        self.work.0.checked_returns.retain_mut(|entry| retain(&mut entry.loop_id));
        self.work.0.loop_writes.retain_mut(|entry| retain(&mut entry.loop_id));
        self.work.0.indirect_ref_writes.retain_mut(|entry| retain(&mut entry.loop_id));
        if self.has_jump(exit)? {
            self.begin(exit)?;
        }
        Ok(())
    }

    pub(super) fn has_jump(&self, block: Block) -> Result<bool, BuildError> {
        Ok(self.work.0.blocks.get(block.index()).ok_or(malformed("an AIR jump block"))?.incoming_goto)
    }

    pub(super) fn lower_break(
        &mut self,
        expr: ExprId,
        value: Option<ExprId>,
        target: ExprId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let target = self
            .work.0.targets
            .iter()
            .copied()
            .rev()
            .find(|t| t.expr == target)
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
            .work.0.targets
            .iter_mut()
            .rev()
            .find(|t| t.expr == target)
            .ok_or(malformed("an AIR continue without a target"))?;
        let head = target.head.ok_or(malformed("an AIR continue to a labelled block"))?;
        target.backedge = true;
        let target = *target;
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
        site: Option<blaze_typeck::const_try::DesugaredTryMatch>,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        let outer = self.work.0.live.len();
        let outer_defers = self.work.0.defers.len();
        let scrutinee = self.place_base(scrutinee)?;
        let arms = self
            .body
            .arms
            .get(list_range(arms)?)
            .ok_or(malformed("AIR match arms"))?;
        let join = self.block(BlockKind::Normal)?;
        let mut joined = scratch(Vec::new(), alloc);
        for arm in arms {
            let bindings = self.pattern_bindings(arm.pat, None)?;
            let guarded_residual = if let Some(guard) = arm.guard
                && self.checked.union_pat_of(arm.pat) == Some(UnionPat::Residual)
                && let Pat::Bind { .. } = self.pat(arm.pat)?
            {
                // A guard could mutate a remapped copy through interior mutability.
                // Neither a later arm nor the committed binding would see those writes.
                if self.guard_reads_binding(guard, &bindings.0)? {
                    return Err(BuildError::UnsupportedPat {
                        pat: arm.pat, what: "guarded residual union narrowing",
                    });
                }
                true
            } else {
                false
            };
            let mut choice = scratch(Vec::new(), alloc);
            if arm.guard.is_some() || !bindings.0.is_empty() {
                self.complete_choices(arm.pat, &mut choice)?;
            }
            let arm_fail = self.block(BlockKind::Normal)?;
            let mark = self.work.0.live.len();
            let defers = self.work.0.defers.len();
            let mut nested_combinations = 0;
            loop {
                let mut next = scratch(choice.clone_in(), alloc);
                let more = self.advance_choices(arm.pat, &mut next, &mut nested_combinations)?;
                let fail = if more { self.block(BlockKind::Normal)? } else { arm_fail };
                let (source, commit) = self.residual_source(arm.pat, scrutinee, fail, expr, guarded_residual)?;
                self.test_pattern(arm.pat, source, fail, expr, &choice)?;
                if let Some(guard) = arm.guard {
                    if !guarded_residual {
                        let phase = BindPhase::Guard { aliases: &bindings.0 };
                        self.bind_pattern_phase(arm.pat, source, phase, &choice)?;
                    }
                    #[cfg(test)]
                    let guard_fail = if self.adts.planted() == crate::Planted::GuardToNextArm {
                        arm_fail
                    } else {
                        fail
                    };
                    #[cfg(not(test))]
                    let guard_fail = fail;
                    self.condition(guard, guard_fail, mark, defers)?;
                }
                let source = if let Some(ty) = commit {
                    // Take the original payload only after the subpattern and guard succeed.
                    let owned = self.local(ty, NonParamLocalKind::Temp(expr.0), true)?;
                    self.remap_union(expr, scrutinee, owned, UnionTransfer::Narrow(fail), span)?;
                    owned
                } else {
                    source
                };
                let phase = if arm.guard.is_some() && !guarded_residual {
                    BindPhase::Commit
                } else {
                    BindPhase::Immediate
                };
                self.bind_pattern_phase(arm.pat, source, phase, &choice)?;
                if !choice.is_empty() {
                    self.alias_bindings(arm.pat, &bindings.0, &choice)?;
                }
                if let Some(site) = site
                    && arm.body == site.break_body
                    && let Some((kind, target)) = self.checked.try_adjustment_of(expr)
                {
                    self.return_union_error(site, kind, target)?;
                } else {
                    self.lower_into(arm.body, dest)?;
                }
                if self.current.is_some() {
                    self.finish_branch(mark, defers, &mut joined, span)?;
                    self.emit(StmtKind::Goto(join), span)?;
                }
                self.work.0.live.truncate(mark);
                self.work.0.defers.truncate(defers);
                self.begin(fail)?;
                if !more {
                    break;
                }
                choice = next;
            }
        }
        self.emit(StmtKind::Unreachable, span)?;
        if self.has_jump(join)? {
            self.begin(join)?;
            // Only the arms introduce temporary scopes. The enclosing expression
            // may still use a borrow of the scrutinee after the match returns.
            self.work.0.live.extend_from_slice(&joined);
        } else {
            self.work.0.live.truncate(outer);
            self.work.0.defers.truncate(outer_defers);
        }
        Ok(())
    }

    fn walk_pattern(
        &self, root: PatId, mut visit: impl FnMut(PatId, Pat) -> Result<PatternChildren, BuildError>,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        enum Work {
            Enter(PatId),
            Exit(usize),
        }
        // Each checked row enters once, so there are at most body.pats.len()
        // visits. Keep the index sparse for small patterns in large bodies.
        let mut slots = IndexSlots::new_in(self.backing);
        let mut visited = scratch(Vec::<(PatId, bool)>::new(), alloc);
        let mut work = scratch(Vec::new(), alloc);
        work.push(Work::Enter(root));
        while let Some(step) = work.pop() {
            let pat = match step {
                Work::Enter(pat) => pat,
                Work::Exit(i) => {
                    visited.get_mut(i).ok_or(malformed("an AIR pattern visit"))?.1 = false;
                    continue;
                }
            };
            let form = self.pat(pat)?;
            let hash = u64::from(pat.0);
            if let Some(i) = slots.find_by(&visited, hash, |row| row.0 == pat) {
                if visited.get(i).ok_or(malformed("an AIR pattern visit"))?.1 {
                    return Err(malformed("a cycle in an AIR pattern"));
                }
                // A completed subtree can be shared by multiple parents.
                continue;
            }
            let i = visited.len();
            visited.push((pat, true));
            slots.record_push(&visited, i, hash, |&(id, _)| u64::from(id.0));
            work.push(Work::Exit(i));
            match visit(pat, form)? {
                PatternChildren::Skip => continue,
                PatternChildren::Selected(child) => {
                    work.push(Work::Enter(child));
                    continue;
                }
                PatternChildren::All => {}
            }
            match form {
                Pat::Bind { sub, .. } => work.extend_from_iter(sub.map(Work::Enter)),
                Pat::Ref { inner, .. } => work.push(Work::Enter(inner)),
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. }
                | Pat::Slice { elems, .. } | Pat::Or { alts: elems } => {
                    let pats = self.body.pat_lists.get(list_range(elems)?)
                        .ok_or(malformed("an AIR pattern list"))?;
                    work.extend_from_iter(pats.iter().rev().copied().map(Work::Enter));
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let fields = self.body.field_pats.get(list_range(fields)?)
                        .ok_or(malformed("an AIR field pattern list"))?;
                    work.extend_from_iter(fields.iter().rev().map(|field| Work::Enter(field.pat)));
                }
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_)
                | Pat::Range { .. } | Pat::Regex { .. } => {}
            }
        }
        Ok(())
    }

    fn chosen_pattern(&self, pat: PatId, choice: &[Choice]) -> Result<PatId, BuildError> {
        let Pat::Or { alts } = self.pat(pat)? else {
            return Err(malformed("an alternative selected for a non-or pattern"));
        };
        let i = choice.iter().find(|row| row.0 == pat)
            .map(|row| row.1).ok_or(malformed("an unselected AIR or-pattern"))?;
        self.body.pat_lists.get(list_range(alts)?).and_then(|alts| alts.get(i)).copied()
            .ok_or(malformed("an AIR or-pattern alternative"))
    }

    fn complete_choices(&self, root: PatId, choice: &mut Vec<Choice>) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let mut seen = 0;
        self.walk_pattern(root, |pat, form| {
            if let Pat::Or { alts } = form {
                if seen == choice.len() {
                    let count = usize::try_from(alts.len).map_err(|_| malformed("an AIR or-pattern count"))?;
                    with alloc = alloc {
                        choice.push((pat, 0, count));
                    }
                }
                seen += 1;
                return Ok(PatternChildren::Selected(self.chosen_pattern(pat, choice)?));
            }
            Ok(PatternChildren::All)
        })
    }

    fn advance_choices(
        &self, root: PatId, choice: &mut Vec<Choice>, nested_combinations: &mut usize,
    ) -> Result<bool, BuildError> using alloc: Alloc<'a> {
        while let Some((pat, selected, count)) = choice.last_mut() {
            *selected += 1;
            if *selected < *count {
                // Advancing the root or-pattern follows a written alternative.
                // Only expansions below it count toward the combination limit.
                if *pat != root {
                    *nested_combinations += 1;
                    if *nested_combinations == 64 {
                        return Err(BuildError::UnsupportedPat {
                            pat: root,
                            what: "an or-pattern with more than 64 alternative combinations",
                        });
                    }
                }
                self.complete_choices(root, choice)?;
                return Ok(true);
            }
            choice.pop();
        }
        Ok(false)
    }

    pub(super) fn pattern_bindings(
        &self, root: PatId, choice: Option<&[Choice]>,
    ) -> Result<Guarded<'a, Vec<(Name, PatId)>>, BuildError> using alloc: Alloc<'a> {
        let mut bindings = guard(Vec::new(), alloc);
        self.walk_pattern(root, |pat, form| {
            if let Pat::Bind { name, .. } = form {
                with alloc = alloc {
                    bindings.0.push((name, pat));
                }
            } else if matches!(form, Pat::Or { .. }) {
                if let Some(choice) = choice {
                    return Ok(PatternChildren::Selected(self.chosen_pattern(pat, choice)?));
                }
            }
            Ok(PatternChildren::All)
        })?;
        Ok(bindings)
    }

    fn alias_bindings(
        &mut self, root: PatId, all: &[(Name, PatId)], choice: &[Choice],
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        if !all.is_empty() {
            for &(name, pat) in self.pattern_bindings(root, Some(choice))?.0.iter() {
                self.alias_binding(name, pat, all)?;
            }
        }
        Ok(())
    }

    fn alias_binding(&mut self, name: Name, pat: PatId, all: &[(Name, PatId)]) -> Result<(), BuildError> {
        let place = self.binding(pat)?;
        for &(_, alias) in all.iter().filter(|row| row.0 == name) {
            self.bind(alias, place)?;
        }
        Ok(())
    }

    fn test_and_bind(
        &mut self, pat: PatId, source: PlaceId, fail: Block, expr: ExprId, choice: &mut Vec<Choice>,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        self.declare_pattern(pat)?;
        let done = self.block(BlockKind::Normal)?;
        let mut nested_combinations = 0;
        loop {
            let mut next = scratch(choice.clone_in(), alloc);
            let more = self.advance_choices(pat, &mut next, &mut nested_combinations)?;
            let miss = if more { self.block(BlockKind::Normal)? } else { fail };
            self.test_pattern(pat, source, miss, expr, choice)?;
            self.in_control(|cx| with alloc = alloc {
                cx.bind_pattern_phase(pat, source, BindPhase::Existing, choice)
            })?;
            self.emit(StmtKind::Goto(done), self.pat_span(pat))?;
            if !more {
                return self.begin(done);
            }
            self.begin(miss)?;
            blaze_own::swap_linear(choice, &mut *next);
        }
    }

    pub(super) fn test_switch(
        &mut self,
        on: Operand,
        value: u128,
        target: Block,
        span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let next = self.block(BlockKind::Normal)?;
        self.branch_switch(on, value, target, next, span)?;
        self.begin(next)
    }

    fn branch_switch(
        &mut self, on: Operand, value: u128, target: Block, otherwise: Block, span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let start = ix(self.air.0.cases.len())?;
        self.air.0.cases.push(SwitchCase { value, target });
        let cases = Range { start, end: ix(self.air.0.cases.len())? };
        self.emit(StmtKind::SwitchInt { on, cases, otherwise }, span)
    }

    fn declare_pattern(&mut self, pat: PatId) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        let bindings = self.pattern_bindings(pat, None)?;
        for (i, &(name, pat)) in bindings.0.iter().enumerate() {
            if let Some(&(_, first)) = bindings.0.iter().take(i).find(|row| row.0 == name) {
                self.bind(pat, self.binding(first)?)?;
                continue;
            }
            let Pat::Bind { ann, .. } = self.pat(pat)? else {
                return Err(malformed("an AIR binding declaration without a binding"));
            };
            let ty = self.binding_type(pat)?;
            let place = self.declare_var(ty, pat, ann.mutable)?;
            self.schedule(place, true, self.pat_span(pat))?;
            self.bind(pat, place)?;
        }
        Ok(())
    }

    pub(super) fn union_tag(
        &mut self, expr: ExprId, source: PlaceId, span: Span,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        let ty = self.new_type(PNode::Uint(UintTy::Usize))?;
        let tag = self.local(ty, NonParamLocalKind::Temp(expr.0), false)?;
        self.assign(tag, Value::Discriminant(source), span)?;
        Ok(Operand::Copy(tag))
    }

    // A guard may refer to the representative of another or-pattern alternative.
    // Walk only the guard, since the arm body commonly reads a deferred binding.
    fn guard_reads_binding(
        &self, root: ExprId, bindings: &[(Name, PatId)],
    ) -> Result<bool, BuildError> using alloc: Alloc<'a> {
        let mut pending = scratch(Vec::new(), alloc);
        let mut seen = guard(blaze_own::cap::BTreeSet::new(), alloc);
        let scratch_error = |cause| BuildError::AirBody(blaze_typeck::typed_body::BodyError::Scratch(cause));
        pending.try_push(root).map_err(|r| scratch_error(r.why))?;
        while let Some(id) = pending.pop() {
            if !seen.0.try_insert(id).map_err(|r| scratch_error(r.why))? {
                continue;
            }
            let expr = self.expr(id)?;
            let mut enqueue = |child| with alloc = alloc {
                pending.try_push(child).map_err(|r| scratch_error(r.why))
            };
            if let Expr::Local(local) = expr {
                if bindings.iter().any(|&(_, pat)| pat == local) {
                    return Ok(true);
                }
            } else if let Expr::Asm { operands, .. } = expr {
                let rows = self.body.asm_operands.get(list_range(operands)?)
                    .ok_or(malformed("AIR assembly operands"))?;
                for row in rows {
                    enqueue(row.expr)?;
                    if let Some(out) = row.out_expr {
                        enqueue(out)?;
                    }
                }
            } else {
                crate::mono_outline::visit_expr_children(self.body, expr, enqueue)?;
            }
        }
        Ok(false)
    }

    // Only an arm's outer catch-all can have a residual type. Prepare it
    // before testing its subpattern, whose tags refer to the smaller union.
    fn residual_source(
        &mut self,
        pat: PatId,
        source: PlaceId,
        fail: Block,
        expr: ExprId,
        guarded_residual: bool,
    ) -> Result<(PlaceId, Option<AirTy>), BuildError> using alloc: Alloc<'a> {
        if self.checked.union_pat_of(pat) != Some(UnionPat::Residual) {
            return Ok((source, None));
        }
        let Pat::Bind { ann, sub, .. } = self.pat(pat)? else {
            return Ok((source, None));
        };
        let target = self.binding_type(pat)?.air_ty();
        // Remapping tags creates a distinct value. A reference to it would
        // lose the original loan and any writes through a mutable binding.
        if ann.by_ref.is_some()
            || self.pattern_pointee(self.place_row(source)?.ty)?.is_some()
            || self.pattern_pointee(target)?.is_some()
        {
            return Err(BuildError::UnsupportedPat { pat, what: "borrowed residual union narrowing" });
        }
        if guarded_residual {
            // A wildcard needs no remapped tags before the guard succeeds.
            if let Some(sub_pat) = sub && self.pat(sub_pat)? != Pat::Wild {
                return Err(BuildError::UnsupportedPat {
                    pat, what: "guarded residual union subpattern narrowing",
                });
            }
            return Ok((source, Some(target)));
        }
        let dest = self.local(target, NonParamLocalKind::Temp(expr.0), true)?;
        // A failing subpattern must not take ownership of the payload.
        let probe = sub.is_some();
        let transfer = if probe { UnionTransfer::Probe(fail) } else { UnionTransfer::Narrow(fail) };
        self.remap_union(expr, source, dest, transfer, self.pat_span(pat))?;
        let take = probe && matches!(self.consume(dest)?, Operand::Move(_));
        Ok((dest, take.then_some(target)))
    }

    fn pattern_base(
        &mut self, pat: PatId, mut source: PlaceId, test: Option<(ExprId, Block)>,
    ) -> Result<PlaceId, BuildError>
using alloc: Alloc<'a> {
        if let Some(kind) = self.checked.union_pat_of(pat) {
            while let Some(inner) = self.pattern_pointee(self.place_row(source)?.ty)? {
                let inner = self.air_type(inner)?;
                source = self.project(source, Proj::Deref, inner)?;
            }
            let ty = self.place_row(source)?.ty;
            let PNode::Union(members) = self.node(ty)? else {
                return Err(malformed("a checked union pattern on a non-union place"));
            };
            // The test must dominate payload reads, including subpatterns
            // and guard loans. Binding reuses the same checked projection.
            if let UnionPat::Variant(variant) = kind {
                if variant >= members.len {
                    return Err(malformed("a variant pattern tag past the union"));
                }
                let member = self.field_type(ty, variant, 0)?;
                if let Some((expr, fail)) = test && members.len > 1 {
                    let span = self.pat_span(pat);
                    let tag = self.union_tag(expr, source, span)?;
                    let target = self.block(BlockKind::Normal)?;
                    self.branch_switch(tag, u128::from(variant), target, fail, span)?;
                    self.begin(target)?;
                }
                let down = self.project(source, Proj::Downcast(variant), ty)?;
                return self.project(down, Proj::Field(0), member);
            }
            return Ok(source);
        }
        let peel = match self.pat(pat)? {
            Pat::Tuple { .. }
            | Pat::TupleStruct { .. }
            | Pat::Struct { .. }
            | Pat::Record { .. }
            | Pat::Slice { .. }
            | Pat::Range { .. } => true,
            Pat::Path(_) if matches!(self.pat_def(pat)?, Some(Def::Const(_))) => {
                let ty = self.pattern_type(pat)?.air_ty();
                !matches!(self.node(ty)?, PNode::Ref(..))
            }
            Pat::Path(_) => true,
            Pat::Lit(lit) | Pat::NegLit(lit) => {
                !matches!(lit, Lit::Str | Lit::ByteStr(_) | Lit::CStr)
            }
            // An or-pattern passes the original place to each alternative. Each alternative
            // decides how much to peel, and an explicit reference consumes one layer itself.
            Pat::Or { .. } | Pat::Ref { .. } | Pat::Regex { .. } => false,
            Pat::Missing | Pat::Wild | Pat::Bind { .. } => false,
        };
        if !peel {
            return Ok(source);
        }
        let matched = self.pattern_type(pat)?.air_ty();
        loop {
            let ty = self.place_row(source)?.ty;
            if ty == matched {
                return Ok(source);
            }
            let Some(inner) = self.pattern_pointee(ty)? else {
                return Ok(source);
            };
            let inner = self.air_type(inner)?;
            source = self.project(source, Proj::Deref, inner)?;
        }
    }

    pub(super) fn pattern_pointee(&self, ty: AirTy) -> Result<Option<blaze_typeck::PTy>, BuildError> {
        let types = self.subst.ground.view();
        let mut ty = self.ground_row(ty)?;
        loop {
            let node = types.node(ty).map_err(BuildError::Erasure)?;
            if let PNode::Pat(base, _) = node {
                ty = base;
            } else if let PNode::Ref(_, pointee) = node {
                return Ok(Some(pointee));
            } else {
                return Ok(None);
            }
        }
    }

    pub(super) fn bind_pattern(&mut self, pat: PatId, source: PlaceId) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let mut choice = scratch(Vec::new(), alloc);
        self.complete_choices(pat, &mut choice)?;
        if choice.is_empty() {
            return self.bind_pattern_phase(pat, source, BindPhase::Immediate, &[]);
        }
        let fail = self.block(BlockKind::Normal)?;
        let span = self.pat_span(pat);
        self.test_and_bind(pat, source, fail, self.body.root, &mut choice)?;
        let success = self.current.take();
        self.begin(fail)?;
        self.emit(StmtKind::Unreachable, span)?;
        self.current = success;
        Ok(())
    }

    fn bind_pattern_phase(
        &mut self,
        pat: PatId,
        source: PlaceId,
        phase: BindPhase<'_>,
        choice: &[Choice],
    ) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let source = self.pattern_base(pat, source, None)?;
        let span = self.pat_span(pat);
        match self.pat(pat)? {
            Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => Ok(()),
            Pat::Bind { name, ann, sub, .. } => {
                let binding_ty = self.binding_type(pat)?;
                let ty = binding_ty.air_ty();
                let src_ty = self.place_row(source)?.ty;
                if ty != src_ty && self.checked.union_pat_of(pat) == Some(UnionPat::Residual) {
                    return Err(malformed("a residual pattern without its remapped source"));
                }
                let by_ref = ann.by_ref.or(if ty != src_ty {
                    if let PNode::Ref(mutbl, inner) = self.node(ty)? {
                        (inner == self.ground_row(src_ty)?).then_some(mutbl)
                    } else {
                        None
                    }
                } else {
                    None
                });
                let from = match (phase, by_ref) {
                    // The guard sees the matched place through a shared loan. A failing
                    // guard never moves the place or gives the arm a value to drop.
                    (BindPhase::Guard { .. }, None) => {
                        let source_ty = self.ground_row(src_ty)?;
                        let ref_ty = self.new_type(PNode::Ref(Mutbl::Not, source_ty))?;
                        let reference = self.local(ref_ty, NonParamLocalKind::Temp(pat.0), false)?;
                        self.schedule(reference, true, span)?;
                        self.borrow(reference, source, BorrowKind::Shared, span)?;
                        let guarded = self.project(reference, Proj::Deref, src_ty)?;
                        self.bind(pat, guarded)?;
                        source
                    }
                    (BindPhase::Commit, Some(_)) => source,
                    (BindPhase::Immediate | BindPhase::Existing, None | Some(_))
                    | (BindPhase::Guard { .. }, Some(_))
                    | (BindPhase::Commit, None) => {
                        let dest = if phase == BindPhase::Existing {
                            self.binding(pat)?
                        } else {
                            let dest = self.declare_var(binding_ty, pat, ann.mutable)?;
                            self.schedule(dest, true, span)?;
                            dest
                        };
                        if let Some(mutbl) = by_ref {
                            let wide = if mutbl == Mutbl::Not {
                                self.transparent_wide_source(source)?
                            } else {
                                None
                            };
                            if let Some(wide) = wide {
                                self.assign(dest, Value::Cast {
                                    kind: CastKind::PtrToPtr, operand: Operand::Copy(wide), ty,
                                }, span)?;
                            } else {
                                self.borrow(dest, source, Self::borrow_kind(mutbl), span)?;
                            }
                        } else {
                            let value = self.consume(source)?;
                            self.assign(dest, Value::Use(value), span)?;
                        }
                        self.bind(pat, dest)?;
                        if by_ref.is_some() { source } else { dest }
                    }
                };
                if let BindPhase::Guard { aliases } = phase && !choice.is_empty() {
                    self.alias_binding(name, pat, aliases)?;
                }
                if let Some(sub) = sub {
                    self.bind_pattern_phase(sub, from, phase, choice)?;
                }
                Ok(())
            }
            // A match with no guard or bindings can test its alternatives in place.
            Pat::Or { .. } if choice.is_empty() => Ok(()),
            Pat::Or { .. } => {
                let selected = self.chosen_pattern(pat, choice)?;
                self.bind_pattern_phase(selected, source, phase, choice)
            }
            Pat::Tuple { .. }
            | Pat::TupleStruct { .. }
            | Pat::Struct { .. }
            | Pat::Record { .. }
            | Pat::Ref { .. }
            | Pat::Slice { .. } => {
                let fields = self.pattern_fields(pat, source)?;
                for &(pat, source) in fields.0.iter() {
                    self.bind_pattern_phase(pat, source, phase, choice)?;
                }
                Ok(())
            }
            Pat::Missing => Err(malformed("a missing AIR binding pattern")),
        }
    }

    fn transparent_wide_source(&self, source: PlaceId) -> Result<Option<PlaceId>, BuildError> {
        let mut row = self.place_row(source)?;
        if !matches!(self.node(row.ty)?, PNode::Slice(_) | PNode::Str | PNode::Dynamic(_)) {
            return Ok(None);
        }
        // Transparent, zero-offset tail fields preserve both words of a shared reference.
        while let Some(parent) = row.parent {
            let parent_row = self.place_row(parent)?;
            let edge = (row.projection, self.node(parent_row.ty)?);
            if matches!(edge, (Some(Proj::Deref), PNode::Ref(Mutbl::Not, _))) {
                return Ok(Some(parent));
            }
            if let (Some(Proj::Field(index)), PNode::Adt(item, _)) = edge {
                let repr = self.adts.facts().repr(item)
                    .map_err(missing_record)?;
                let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                let end = index.checked_add(1).ok_or(malformed("an AIR tail field index"))?;
                if !repr.transparent || adt.kind != AdtKind::Struct
                    || adt.variants.first().map_or(true, |variant| end != variant.fields.len)
                {
                    return Ok(None);
                }
                row = parent_row;
            } else {
                return Ok(None);
            }
        }
        Ok(None)
    }

    fn pattern_type(&mut self, pat: PatId) -> Result<BindingTy, BuildError> using alloc: Alloc<'a> {
        let ty = self.checked.pat_ty.get(pat.ix()).copied().ok_or(malformed("a pattern type"))?;
        self.check_type(ty).map(BindingTy::from_checked)
    }

    fn pat_def(&self, pat: PatId) -> Result<Option<Def>, BuildError> {
        let rows = self.checked.pat_defs.column::<0>();
        let row = rows.partition_point(|&p| p < pat);
        if rows.get(row) != Some(&pat) {
            return Ok(None);
        }
        let def = self.checked.pat_defs.column::<1>().get(row).copied()
            .ok_or(malformed("an AIR pattern definition without a value"))?;
        Ok(Some(def))
    }

    fn ctor(&self, pat: PatId) -> Result<Option<(blaze_typeck::ItemKey, u32)>, BuildError> {
        let Some(def) = self.pat_def(pat)? else { return Ok(None) };
        Ok(match def {
            Def::Adt(adt) => Some((adt, 0)),
            Def::Ctor { adt, variant, .. } => Some((adt, variant)),
            Def::Fn(_)
            | Def::Const(_)
            | Def::Static(_, _)
            | Def::Trait(_)
            | Def::TyParam(_)
            | Def::Prim(_)
            | Def::SelfTy
            | Def::Alias(_) => None,
        })
    }

    fn test_pattern(
        &mut self,
        pat: PatId,
        source: PlaceId,
        fail: Block,
        expr: ExprId,
        choice: &[Choice],
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let source = self.pattern_base(pat, source, Some((expr, fail)))?;
        let span = self.pat_span(pat);
        match self.pat(pat)? {
            Pat::Wild | Pat::Bind { sub: None, .. } => {}
            Pat::Bind { sub: Some(sub), .. } => self.test_pattern(sub, source, fail, expr, choice)?,
            Pat::Lit(lit @ (Lit::Str | Lit::ByteStr(_))) => {
                self.test_bytes(pat, source, lit, fail, expr)?;
            }
            #[cfg(feature = "regex")]
            Pat::Regex { first, len } => {
                self.test_regex_pat(pat, first, len, source, fail, expr)?;
            }
            #[cfg(not(feature = "regex"))]
            Pat::Regex { .. } => {
                return Err(BuildError::UnsupportedPat { pat, what: "a regex pattern without the `regex` feature" });
            }
            Pat::Lit(Lit::CStr) | Pat::NegLit(Lit::CStr) => {
                return Err(BuildError::UnsupportedPat { pat, what: "a C string literal pattern" });
            }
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
                            Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Tuple { .. }
                            | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. }
                            | Pat::Ref { .. } | Pat::Or { .. } | Pat::Slice { .. }
                            | Pat::Range { .. } | Pat::Regex { .. } => {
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
            Pat::Or { alts } if choice.is_empty() => {
                let alts = self.body.pat_lists.get(list_range(alts)?).filter(|alts| !alts.is_empty())
                    .ok_or(malformed("an AIR or-pattern list"))?;
                let done = self.block(BlockKind::Normal)?;
                for (i, &alt) in alts.iter().enumerate() {
                    let next = if i + 1 == alts.len() { fail } else { self.block(BlockKind::Normal)? };
                    self.test_pattern(alt, source, next, expr, choice)?;
                    self.emit(StmtKind::Goto(done), span)?;
                    if next != fail {
                        self.begin(next)?;
                    }
                }
                self.begin(done)?;
            }
            Pat::Or { .. } => {
                let selected = self.chosen_pattern(pat, choice)?;
                self.test_pattern(selected, source, fail, expr, choice)?;
            }
            Pat::Path(_) if matches!(self.pat_def(pat)?, Some(Def::Const(_))) => {
                let rhs = self.pattern_const(pat, source)?;
                let ty = self.operand_type(rhs)?;
                if !self.adts.symbolic_air() && matches!(self.node(ty)?, PNode::Float(_)) {
                    self.reject_nan_pattern(pat, ty)?;
                }
                let rhs_place = self.local(ty, NonParamLocalKind::Temp(expr.0), false)?;
                self.assign(rhs_place, Value::Use(rhs), span)?;
                self.compare_pattern_places(pat, source, rhs_place, fail, expr, 0)?;
            }
            Pat::Path(_) | Pat::Struct { .. } | Pat::TupleStruct { .. } => {
                let (item, variant) = self.ctor(pat)?.ok_or(BuildError::UnsupportedPat {
                    pat,
                    what: "an unresolved constructor pattern in AIR",
                })?;
                let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                if adt.kind == AdtKind::Enum {
                    let discr = self.variant_discriminant(item, variant, adt.variants.len())?;
                    let tag = self.enum_discriminant(expr, source, item)?;
                    let ty = self.operand_type(tag)?;
                    let bits = self.constant(ty, ConstKind::Scalar { bits: discr })?;
                    let cond = self.test_value(expr, BinOp::Eq, tag, bits)?;
                    self.test_switch(cond, 0, fail, span)?;
                }
                for &(pat, src) in self.pattern_fields(pat, source)?.0.iter() {
                    self.test_pattern(pat, src, fail, expr, choice)?;
                }
            }
            Pat::Tuple { .. } | Pat::Ref { .. } | Pat::Record { .. } => {
                for &(pat, src) in self.pattern_fields(pat, source)?.0.iter() {
                    self.test_pattern(pat, src, fail, expr, choice)?;
                }
            }
            Pat::Slice { elems, rest } => {
                let len_ty = self.new_type(PNode::Uint(blaze_typeck::UintTy::Usize))?;
                let len = self.temp(len_ty, expr)?;
                self.assign(len, Value::Len(source), span)?;
                let count = elems.len.checked_sub(u32::from(rest.is_some()))
                    .ok_or(malformed("a rest pattern in an empty slice pattern"))?;
                let count = self.constant(len_ty, ConstKind::Scalar { bits: u128::from(count) })?;
                let op = if rest.is_some() { BinOp::Ge } else { BinOp::Eq };
                let cond = self.test_value(expr, op, Operand::Copy(len), count)?;
                self.test_switch(cond, 0, fail, span)?;
                for &(pat, src) in self.pattern_fields(pat, source)?.0.iter() {
                    self.test_pattern(pat, src, fail, expr, choice)?;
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
        let ty = self.place_row(source)?.ty;
        let neg = matches!(self.pat(pat)?, Pat::NegLit(_));
        let owner = self.body.owner;
        let missing = BuildError::NoPatValue { pat };
        let bits = match lit {
            Lit::Bool(value) => u128::from(value),
            Lit::Char | Lit::Int(_) => {
                let value = self.adts.int_pat(owner, self.body.source_pat(pat)).ok_or(missing)?;
                if neg { value.wrapping_neg() } else { value }
            }
            Lit::Float(_) => {
                let value = self.adts.float_pat(owner, self.body.source_pat(pat)).ok_or(missing)?;
                let PNode::Float(float) = self.node(ty)? else {
                    return Err(malformed("an AIR float pattern of non-float type"));
                };
                let sign = match float {
                    blaze_typeck::FloatTy::F16 => 15,
                    blaze_typeck::FloatTy::F32 => 31,
                    blaze_typeck::FloatTy::F64 => 63,
                    blaze_typeck::FloatTy::F128 => 127,
                };
                if neg { value ^ (1u128 << sign) } else { value }
            }
            Lit::Str | Lit::ByteStr(_) | Lit::CStr => {
                return Err(BuildError::UnsupportedPat {
                    pat,
                    what: "a string-like literal in a scalar AIR pattern",
                });
            }
        };
        self.constant(ty, ConstKind::Scalar { bits })
    }

    fn pattern_const(&mut self, pat: PatId, source: PlaceId) -> Result<Operand, BuildError>
using alloc: Alloc<'a> {
        let Some(Def::Const(key)) = self.pat_def(pat)? else {
            return Err(malformed("an AIR pattern constant without a definition"));
        };
        let ty = self.place_row(source)?.ty;
        let args = self.ground_args(self.checked.pat_const_args_of(pat).unwrap_or(List::EMPTY))?;
        let kind = ConstKind::Item {
            item: self.item(key, ref_kind::CONST)?,
            args: self.type_list(args, 0)?,
        };
        self.constant(ty, kind)
    }

    fn reject_nan_pattern(&mut self, pat: PatId, ty: AirTy) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let Some(Def::Const(item)) = self.pat_def(pat)? else {
            return Err(malformed("an AIR float pattern without its constant"));
        };
        let args = self.ground_args(self.checked.pat_const_args_of(pat).unwrap_or(List::EMPTY))?;
        let types = self.subst.ground.view();
        let args = types.list(args).map_err(BuildError::Erasure)?;
        let record = self.adts.const_record(item, args)
            .ok_or(BuildError::NoPatConstValue { pat, item })?;
        let PNode::Float(float) = self.node(ty)? else {
            return Err(malformed("a NaN check for a non-float AIR pattern"));
        };
        let (width, fraction) = match float {
            FloatTy::F16 => (16, 10),
            FloatTy::F32 => (32, 23),
            FloatTy::F64 => (64, 52),
            FloatTy::F128 => (128, 112),
        };
        let bits = super::expr::scalar_record_bits(record, width / 8, self.adts.target_layout().ptr_bytes)?
            .ok_or(malformed("an AIR float pattern constant with incorrect width or relocations"))?;
        let magnitude = bits & ((1u128 << (width - 1)) - 1);
        let infinity = ((1u128 << (width - fraction - 1)) - 1) << fraction;
        if magnitude > infinity {
            return Err(BuildError::UnsupportedPat { pat, what: "a NaN constant as a pattern" });
        }
        Ok(())
    }

    fn test_bytes(
        &mut self, pat: PatId, mut source: PlaceId, lit: Lit, fail: Block, expr: ExprId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let adts = self.adts;
        let bytes = adts.str_pat(self.body.owner, self.body.source_pat(pat)).ok_or(BuildError::NoPatValue { pat })?;
        let ty = self.place_row(source)?.ty;
        let ty = if let Some(inner) = self.pattern_pointee(ty)? {
            let inner = self.air_type(inner)?;
            source = self.project(source, Proj::Deref, inner)?;
            inner
        } else {
            ty
        };
        let byte = self.new_type(PNode::Uint(UintTy::U8))?;
        let node = self.node(ty)?;
        let string = matches!(node, PNode::Str) && lit == Lit::Str;
        let byte_ty = *self.ground_types.get(byte.index()).ok_or(malformed("an AIR byte type"))?;
        let byte_scrutinee = matches!(node, PNode::Array(elem, _) | PNode::Slice(elem)
            if matches!(lit, Lit::ByteStr(_)) && elem == byte_ty);
        if !string && !byte_scrutinee {
            return Err(BuildError::UnsupportedPat { pat, what: "a string-like literal with an incompatible scrutinee" });
        }
        let span = self.pat_span(pat);
        let length = self.pattern_len(source, expr, span)?;
        let expected = self.constant(
            self.operand_type(length)?, ConstKind::Scalar { bits: Cast::<usize, u128>::widen(bytes.len()) },
        )?;
        let matches = self.test_value(expr, BinOp::Eq, length, expected)?;
        self.test_switch(matches, 0, fail, span)?;
        let count = ix(bytes.len())?;
        for (i, &bits) in bytes.iter().enumerate() {
            let proj = Proj::ConstIndex { offset: ix(i)?, min_length: count, from_end: false };
            let element = self.project(source, proj, byte)?;
            let expected = self.constant(byte, ConstKind::Scalar { bits: u128::from(bits) })?;
            let matches = self.test_value(expr, BinOp::Eq, Operand::Copy(element), expected)?;
            self.test_switch(matches, 0, fail, span)?;
        }
        Ok(())
    }

    pub(super) fn pattern_len(&mut self, place: PlaceId, expr: ExprId, span: Span) -> Result<Operand, BuildError>
using alloc: Alloc<'a> {
        let ty = self.new_type(PNode::Uint(UintTy::Usize))?;
        let len = self.local(ty, NonParamLocalKind::Temp(expr.0), false)?;
        self.assign(len, Value::Len(place), span)?;
        Ok(Operand::Copy(len))
    }

    fn compare_pattern_places(
        &mut self, pat: PatId, lhs: PlaceId, rhs: PlaceId, fail: Block, expr: ExprId, depth: u32,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        if depth == 128 {
            return Err(BuildError::UnsupportedPat { pat, what: "a constant pattern whose comparison exceeds 128 structural levels" });
        }
        let ty = self.place_row(lhs)?.ty;
        let span = self.pat_span(pat);
        match self.node(ty)? {
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Pat(..) => {
                let cond = self.test_value(expr, BinOp::Eq, Operand::Copy(lhs), Operand::Copy(rhs))?;
                self.test_switch(cond, 0, fail, span)
            }
            PNode::Ref(_, inner) => {
                let inner = self.air_type(inner)?;
                let lhs = self.project(lhs, Proj::Deref, inner)?;
                let rhs = self.project(rhs, Proj::Deref, inner)?;
                self.compare_pattern_places(pat, lhs, rhs, fail, expr, depth + 1)
            }
            PNode::Array(item, _) | PNode::Slice(item) => {
                let item = self.air_type(item)?;
                self.compare_pattern_sequence(pat, lhs, rhs, item, fail, expr, depth + 1)
            }
            PNode::Str => {
                let byte = self.new_type(PNode::Uint(UintTy::U8))?;
                self.compare_pattern_sequence(pat, lhs, rhs, byte, fail, expr, depth + 1)
            }
            PNode::Tuple(fields) | PNode::Record(_, fields) => {
                self.compare_pattern_fields(pat, lhs, rhs, ty, 0, fields.len, fail, expr, depth + 1)
            }
            PNode::Adt(item, _) => {
                let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                match adt.kind {
                    AdtKind::Struct => {
                        let variant = adt.variants.first().ok_or(malformed("a struct constant with no fields"))?;
                        self.compare_pattern_fields(pat, lhs, rhs, ty, 0, variant.fields.len, fail, expr, depth + 1)
                    }
                    AdtKind::Union => Err(BuildError::UnsupportedPat { pat, what: "a union constant as a pattern" }),
                    AdtKind::Enum => {
                        let left_tag = self.enum_discriminant(expr, lhs, item)?;
                        let right_tag = self.enum_discriminant(expr, rhs, item)?;
                        let cond = self.test_value(expr, BinOp::Eq, left_tag, right_tag)?;
                        self.test_switch(cond, 0, fail, span)?;
                        let done = self.block(BlockKind::Normal)?;
                        let repr = self.adts.facts().repr(item).map_err(missing_record)?;
                        let mut prev = None;
                        for (i, variant) in adt.variants.iter().enumerate() {
                            let i = ix(i)?;
                            let written = self.adts.facts().discriminant(item, i).map_err(missing_record)?;
                            let discr = repr.next_discriminant(prev, written).map_err(malformed)?;
                            prev = Some(discr);
                            let bits = self.constant(
                                self.operand_type(left_tag)?,
                                ConstKind::Scalar { bits: u128::from_ne_bytes(discr.to_ne_bytes()) },
                            )?;
                            let next = self.block(BlockKind::Normal)?;
                            let cond = self.test_value(expr, BinOp::Eq, left_tag, bits)?;
                            self.test_switch(cond, 0, next, span)?;
                            self.compare_pattern_fields(pat, lhs, rhs, ty, i, variant.fields.len, fail, expr, depth + 1)?;
                            self.emit(StmtKind::Goto(done), span)?;
                            self.begin(next)?;
                        }
                        self.emit(StmtKind::Goto(fail), span)?;
                        self.begin(done)
                    }
                }
            }
            PNode::Never | PNode::Union(_) | PNode::OutRef(_) | PNode::Ptr(..)
            | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
            | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
            | PNode::Foreign(_) => Err(BuildError::UnsupportedPat { pat, what: "a constant pattern without structural equality" }),
        }
    }

    fn compare_pattern_fields(
        &mut self, pat: PatId, lhs: PlaceId, rhs: PlaceId, ty: AirTy, variant: u32,
        count: u32, fail: Block, expr: ExprId, depth: u32,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let lhs = self.variant_place(lhs, variant)?;
        let rhs = self.variant_place(rhs, variant)?;
        for index in 0..count {
            let field = self.field_type(ty, variant, index)?;
            let lhs = self.project(lhs, Proj::Field(index), field)?;
            let rhs = self.project(rhs, Proj::Field(index), field)?;
            self.compare_pattern_places(pat, lhs, rhs, fail, expr, depth)?;
        }
        Ok(())
    }

    fn compare_pattern_sequence(
        &mut self, pat: PatId, lhs: PlaceId, rhs: PlaceId, item: AirTy, fail: Block, expr: ExprId, depth: u32,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.pat_span(pat);
        let count = self.pattern_len(lhs, expr, span)?;
        let right_count = self.pattern_len(rhs, expr, span)?;
        let same = self.test_value(expr, BinOp::Eq, count, right_count)?;
        self.test_switch(same, 0, fail, span)?;
        let usize_ty = self.operand_type(count)?;
        let index = self.local(usize_ty, NonParamLocalKind::Temp(expr.0), true)?;
        let zero = self.constant(usize_ty, ConstKind::Scalar { bits: 0 })?;
        self.assign(index, Value::Use(zero), span)?;
        let head = self.block(BlockKind::Normal)?;
        let done = self.block(BlockKind::Normal)?;
        self.emit(StmtKind::Goto(head), span)?;
        self.begin(head)?;
        let at = Operand::Copy(index);
        let more = self.test_value(expr, BinOp::Lt, at, count)?;
        self.test_switch(more, 0, done, span)?;
        let proj = Proj::Index(self.place_row(index)?.local);
        let lhs = self.project(lhs, proj, item)?;
        let rhs = self.project(rhs, proj, item)?;
        self.compare_pattern_places(pat, lhs, rhs, fail, expr, depth)?;
        let one = self.constant(usize_ty, ConstKind::Scalar { bits: 1 })?;
        self.assign(index, Value::Binary { op: BinOp::Add, lhs: at, rhs: one }, span)?;
        self.emit(StmtKind::Goto(head), span)?;
        self.begin(done)
    }

    fn pattern_fields(
        &mut self,
        pat: PatId,
        source: PlaceId,
    ) -> Result<Guarded<'a, Vec<(PatId, PlaceId)>>, BuildError>
using alloc: Alloc<'a> {
        let ty = self.place_row(source)?.ty;
        let mut out = guard(Vec::new(), alloc);
        match self.pat(pat)? {
            Pat::Ref { inner, .. } => {
                let Some(pointee) = self.pattern_pointee(ty)? else {
                    return Err(malformed("a reference pattern of non-reference type"));
                };
                let ty = self.air_type(pointee)?;
                out.0.push((inner, self.project(source, Proj::Deref, ty)?));
            }
            Pat::Tuple { elems, rest } | Pat::TupleStruct { elems, rest, .. } => {
                let node = self.node(ty)?;
                let (count, variant) = if let PNode::Tuple(fields) = node {
                    (fields.len, 0)
                } else if let PNode::Adt(item, _) = node {
                    let (_, variant) =
                        self.ctor(pat)?.ok_or(malformed("a tuple constructor pattern"))?;
                    let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                    (
                        adt.variants
                            .get(usize::try_from(variant).map_err(|_| malformed("a tuple constructor variant index"))?)
                            .ok_or(malformed("a tuple constructor variant"))?
                            .fields
                            .len,
                        variant,
                    )
                } else {
                    return Err(malformed("a tuple pattern's aggregate type"));
                };
                let src = self.variant_place(source, variant)?;
                let pats = self
                    .body
                    .pat_lists
                    .get(list_range(elems)?)
                    .ok_or(malformed("a tuple pattern list"))?;
                let skipped = count.checked_sub(elems.len)
                    .ok_or(malformed("a tuple pattern with too many fields"))?;
                if rest.map_or(false, |rest| rest > elems.len) {
                    return Err(malformed("a rest outside its tuple pattern"));
                }
                for (i, &child) in pats.iter().enumerate() {
                    let i = ix(i)?;
                    // i < elems.len, so the shifted index is strictly below count.
                    let index = if rest.map_or(false, |rest| i >= rest) { skipped + i } else { i };
                    let ty = self.field_type(ty, variant, index)?;
                    out.0.push((child, self.project(src, Proj::Field(index), ty)?));
                }
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                let node = self.node(ty)?;
                let (variant, names) = if let PNode::Record(schema, _) = node {
                    let names = self
                        .subst
                        .ground
                        .view()
                        .record_names(schema)
                        .ok_or(malformed("record pattern names"))?;
                    let mut copied = scratch(Vec::new(), alloc);
                    copied.extend_from_slice(names);
                    (0, copied)
                } else if let PNode::Adt(item, _) = node {
                    let (_, variant) =
                        self.ctor(pat)?.ok_or(malformed("a brace pattern constructor"))?;
                    let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                    let range = adt
                        .variants
                        .get(usize::try_from(variant).map_err(|_| malformed("a brace pattern variant index"))?)
                        .ok_or(malformed("a brace pattern variant"))?
                        .fields;
                    let mut names = scratch(Vec::new(), alloc);
                    let bad = || malformed("a brace pattern field range");
                    let start = usize::try_from(range.start).map_err(|_| bad())?;
                    let len = usize::try_from(range.len).map_err(|_| bad())?;
                    let end = start.checked_add(len).ok_or_else(bad)?;
                    let fields = adt.fields.get(start..end).ok_or_else(bad)?;
                    names.extend_from_iter(fields.iter().map(|field| field.name));
                    (variant, names)
                } else {
                    return Err(malformed("a brace pattern of non-aggregate type"));
                };
                let src = self.variant_place(source, variant)?;
                let fields = self
                    .body
                    .field_pats
                    .get(list_range(fields)?)
                    .ok_or(malformed("brace pattern fields"))?;
                for field in fields {
                    let index = names
                        .iter()
                        .position(|&name| name == field.name)
                        .ok_or(malformed("a named pattern field"))?;
                    let index = ix(index)?;
                    let ty = self.field_type(ty, variant, index)?;
                    out.0.push((field.pat, self.project(src, Proj::Field(index), ty)?));
                }
            }
            Pat::Slice { elems, rest } => {
                let item = if let PNode::Array(item, _) | PNode::Slice(item) = self.node(ty)? {
                    self.air_type(item)?
                } else {
                    return Err(malformed("an AIR slice pattern of non-slice type"));
                };
                let pats = self
                    .body
                    .pat_lists
                    .get(list_range(elems)?)
                    .ok_or(malformed("slice pattern elements"))?;
                if rest.map_or(false, |rest| rest >= elems.len) {
                    return Err(malformed("a rest outside its slice pattern"));
                }
                let min_length = elems.len - u32::from(rest.is_some());
                for (j, &child) in pats.iter().enumerate() {
                    let j = ix(j)?;
                    if rest == Some(j) {
                        if self.pat(child)? != Pat::Wild {
                            let ty = self.pattern_type(child)?.air_ty();
                            let proj = Proj::Subslice { from: j, to: elems.len - j - 1, from_end: true };
                            out.0.push((child, self.project(source, proj, ty)?));
                        }
                        continue;
                    }
                    let from_end = rest.map_or(false, |rest| j > rest);
                    let offset = if from_end { elems.len - j } else { j };
                    out.0.push((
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
            Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Lit(_) | Pat::NegLit(_)
            | Pat::Range { .. } | Pat::Regex { .. } | Pat::Or { .. } => {
                return Err(malformed("an unexpected structural AIR pattern"));
            }
        }
        Ok(out)
    }
}
