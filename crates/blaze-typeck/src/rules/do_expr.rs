//! Postfix `.do` one-shot lexical algebraic effect suspension (`Expr::Do`,
//! `docs/plan/design/sans-io-machines.md`):
//!
//! 1. **Typing (`expr_do`)**: mirrors `.await` (`rules/async_fmt.rs`). Evaluates `operand` to
//!    type `T`, proves `T: Request` (via `LangItem::Request`, or a unique `Request`-shaped trait
//!    in scope with `type Answer` when no `#[lang = "blaze_request"]` is registered), and
//!    projects `<T as Request>::Answer`. Unlike `.await`, `.do` does not require `async`.
//! 2. **No-local-borrow-across-`.do` (`local_borrow_across_do`)**: post-typeck pass after the
//!    end sequence that verifies no reference (`&local` / `&mut local` / `ref` binding / struct
//!    holding one) to a function's own local variable is held live across any `Expr::Do(_)`
//!    suspension point. This invariant keeps compiled state machines zero-`Pin` and freely
//!    movable across worker threads. Violations emit `TypedFinding::LocalBorrowAcrossDo`
//!    (lint `"local-borrow-across-do"`).

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

use crate::body::{Expr, Pat, RhsEvaluation, Stmt, UnOp, rhs_evaluation};
use crate::columns::AdjustKind;
use crate::diag::At;
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, LangItem, Name, PatId, Range, ScopeId};
use crate::machine::{Expectation, Flow, Frame, Machine, Then};
use crate::portable::PNode;
use crate::rules::args_inline::TypedFinding;
use crate::ty::{Cause, Ty, TyView, TypeCtx};
use crate::world::World;

/// Most type nodes inspected when deciding whether a settled type can hold a borrow (rule 18).
const MOST_TY_NODES: usize = 64;

/// Most parentheses / projections peeled when finding the root local of a place (rule 18).
const MOST_PEELS: usize = 64;

/// Most re-walks per loop header for fixed-point loop-carried borrow checking (rule 18).
const MOST_LOOP_REWALKS: u32 = 32;

/// One live local-borrow edge tracked by [`Machine::local_borrow_across_do`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BorrowEdge {
    /// Binding holding a reference (or aggregate containing a reference).
    holder: PatId,
    /// Local variable of this body whose stack slot is borrowed.
    local: PatId,
    /// True once any `.do` suspension point has executed since `holder` acquired this borrow.
    crossed_do: bool,
}

/// Saved branch join accumulator for `if` / `match` / `let-else` in the iterative walk.
#[blaze::linear]
struct BranchJoinState {
    /// Snapshot of `state` before the branches ran.
    before: Vec<BorrowEdge>,
    /// Union of exit states from all completed branches so far.
    joined: Vec<BorrowEdge>,
    /// Union of borrowed locals returned as the value of completed branches so far.
    result_locals: Vec<PatId>,
    /// Borrowed locals carried by a `match` scrutinee (empty for `if` / `let-else`).
    scrutinee_locals: Vec<PatId>,
    /// Whether at least one branch has completed into `joined`.
    any_done: bool,
}

impl DropWith<Alloc<'_>> for BranchJoinState {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.before.drop_with(alloc);
        self.joined.drop_with(alloc);
        self.result_locals.drop_with(alloc);
        self.scrutinee_locals.drop_with(alloc);
    }
}

impl BranchJoinState {
    fn new() -> Self {
        Self {
            before: Vec::new(),
            joined: Vec::new(),
            result_locals: Vec::new(),
            scrutinee_locals: Vec::new(),
            any_done: false,
        }
    }
}

/// Iterative work-stack step for [`Machine::local_borrow_across_do`] (rule 18: no recursion).
enum Step {
    /// Evaluate expression `expr`, pushing one result slice onto `val_marks`/`val_pool`.
    Eval { expr: ExprId, as_place_write: bool },
    /// Push an empty result slice onto `val_marks`/`val_pool`.
    PushEmpty,
    /// Pop top result slice and discard it.
    Discard,
    /// Combine the top `count` result slices into one, filtering out locals if `check_ty` is
    /// true and `expr`'s settled type cannot hold a borrow.
    Combine { expr: ExprId, count: u32, check_ty: bool },
    /// Finish `&operand` / `&raw operand`: combine `operand`'s borrows with its root local.
    FinishRef { operand: ExprId },
    /// Finish `Expr::Do(operand)`: flag live temporary borrows on the evaluation stack and mark
    /// every active binding borrow in `state` as having crossed a `.do`.
    FinishDo { expr: ExprId },
    /// Finish `let pat = init`: pop `init`'s result slice (if `init.is_some()`) and bind `pat`.
    FinishLet { pat: PatId, init: Option<ExprId> },
    /// Execute a `let pat = init else { else_ };` statement lazily so `joins` stays strictly LIFO.
    LetElse { pat: PatId, init: Option<ExprId>, else_: ExprId },
    /// Finish `lhs = rhs`: pop the place, then the value, replacing a plain local's borrows.
    FinishAssign { lhs: ExprId },
    /// Snapshot `state` into `joins[join_idx].before` after `cond`/`scrutinee`/`init` has run;
    /// when `capture_scrutinee` is true, also pops the scrutinee's borrows into `scrutinee_locals`.
    BranchSnapshot { join_idx: usize, capture_scrutinee: bool },
    /// Bind a `match` arm's pattern against `joins[join_idx].scrutinee_locals`.
    BindArmPat { pat: PatId, scrutinee: ExprId, join_idx: usize },
    /// Restore `joins[join_idx].before` before evaluating a branch.
    BranchStart { join_idx: usize },
    /// Merge current `state` and top result slice into `joins[join_idx]`.
    BranchEnd { join_idx: usize },
    /// Restore `joins[join_idx].before` and pop `joins[join_idx]` (used after diverging `let-else`);
    /// when `restore_scrutinee` is true, pushes `scrutinee_locals` back for `FinishLet`.
    BranchRestore { join_idx: usize, restore_scrutinee: bool },
    /// Finish all branches for `join_idx`: install joined state and push merged branch result.
    BranchFinish { expr: ExprId, join_idx: usize },
    /// Join the back edge into the loop header and repeat until the borrow set stabilizes.
    LoopAfter { body: ExprId, saved_idx: usize, remaining: u32 },
    /// Run all `defer { ... }` cleanup blocks registered in this block scope in LIFO order
    /// at block exit, after every subsequent statement and tail expression has executed.
    BlockExitDefers { defer_idx: usize },
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// `operand.do`: one-shot lexical algebraic effect suspension.
    pub(crate) fn expr_do(&mut self, f: Frame, e: ExprId, operand: ExprId) -> Result<Flow, Stop> {
        if f.state == 0 {
            self.suspends = true;
            self.resume(f, 1)?;
            self.push_expr(operand, Expectation::None, Then::Nothing)?;
            return Ok(Flow::Wait);
        }
        let t = self.ret;
        if self.is_err(t) {
            return Ok(Flow::Done(t));
        }
        let tr = match self.lang(LangItem::Request)? {
            Some(tr) => tr,
            None => match self.request_trait_in_scope()? {
                Some(tr) => tr,
                None => {
                    self.missing_lang(LangItem::Request, At::Expr(e));
                    return Ok(Flow::Done(self.common.err));
                }
            },
        };
        let args = self.mk_list(&[t])?;
        self.register_trait(tr, args, Cause::Expr(e))?;
        Ok(Flow::Done(self.project(tr, args, Name::of("Answer"), Cause::Expr(e))?))
    }

    /// `defer { body }`: lexical scope-exit cleanup block.
    ///
    /// Typechecks `body` with `Expectation::None` (so `.do` and cleanup statements inside `body`
    /// are checked normally and set `self.suspends` via `expr_do`) and produces `()`.
    pub(crate) fn expr_defer(&mut self, mut f: Frame, _e: ExprId, body: ExprId) -> Result<Flow, Stop> {
        if f.state == 0 {
            f.saved = self.diverges;
            self.diverges = false;
            self.resume(f, 1)?;
            self.push_expr(body, Expectation::None, Then::Nothing)?;
            return Ok(Flow::Wait);
        }
        self.diverges = f.saved;
        Ok(Flow::Done(self.common.unit))
    }

    /// Fallback lookup when `LangItem::Request` is not registered: finds a unique 1-generic
    /// trait in scope declaring an `Answer` associated type (matching `blaze_machine::Request`).
    fn request_trait_in_scope(&mut self) -> Result<Option<ItemKey>, Stop> {
        let answer = Name::of("Answer");
        let mut found: Option<ItemKey> = None;
        for &tr in self.reads.traits_in_scope(ScopeId(0))? {
            let Some(def) = self.reads.trait_def(tr)? else { continue };
            if def.generics == 1 && def.assoc_types.iter().any(|a| a.name == answer) {
                if found.is_some() {
                    return Ok(None);
                }
                found = Some(tr);
            }
        }
        Ok(found)
    }

    /// Post-end-sequence check for the no-local-borrow-across-`.do` invariant:
    /// emits [`TypedFinding::LocalBorrowAcrossDo`] whenever a reference to a local variable of
    /// this body is live across an [`Expr::Do`] suspension point.
    pub(crate) fn local_borrow_across_do(&mut self) -> Result<(), Stop> {
        use crate::expr_buckets::ExprArchetype;
        // O(1) fast path for bodies that contain no `.do` expressions.
        if !self.expr_buckets.has(ExprArchetype::Do) {
            return Ok(());
        }
        let alloc = self.alloc;
        let mut local_names = crate::scratch_vec::<Option<Name>>(alloc);
        for &pat in self.body.pats.iter() {
            with alloc = alloc { local_names.try_push(if let Pat::Bind { name, .. } = pat { Some(name) } else { None }) }.map_err(|r| table_alloc(r.why))?;
        }

        // Check the root body and any nested closure/async bodies that contain `.do` independently
        // (each closure/async block is its own suspension scope).
        let mut roots = crate::scratch_vec::<ExprId>(alloc);
        with alloc = alloc { roots.try_push(self.body.root) }.map_err(|r| table_alloc(r.why))?;
        self.expr_buckets.try_for_each_pair_sorted(
            ExprArchetype::Closure,
            ExprArchetype::AsyncBlock,
            |e| -> Result<(), CheckError> {
                if let Expr::Closure { body, .. } | Expr::AsyncBlock { body, .. } = self.body.expr(e)? {
                    with alloc = alloc { roots.try_push(body) }.map_err(|r| table_alloc(r.why))?;
                }
                Ok(())
            },
        )?;

        let mut emitted = crate::scratch_vec::<(Name, Range)>(alloc);
        for &root in roots.iter() {
            self.check_scope_borrows_across_do(root, &local_names, &mut emitted)?;
        }
        Ok(())
    }

    fn check_scope_borrows_across_do(
        &mut self,
        root: ExprId,
        local_names: &[Option<Name>],
        emitted: &mut Vec<(Name, Range)>,
    ) -> Result<(), Stop> {
        let alloc = self.alloc;
        let step_limit = 16usize
            .saturating_mul(self.body.exprs.len().saturating_add(self.body.stmts.len()).saturating_add(self.body.pats.len()))
            .saturating_add(128);

        let mut steps = crate::scratch_vec::<Step>(alloc);
        let mut state = crate::scratch_vec::<BorrowEdge>(alloc);
        let mut val_pool = crate::scratch_vec::<PatId>(alloc);
        let mut val_marks = crate::scratch_vec::<usize>(alloc);
        let mut joins = crate::guard_nested_vec(Vec::<BranchJoinState>::new(), alloc);
        let mut loop_saves = crate::guard_nested_vec(Vec::<Vec<BorrowEdge>>::new(), alloc);
        let mut defer_scopes = crate::guard_nested_vec(Vec::<Vec<ExprId>>::new(), alloc);
        let mut ticks: usize = 0;

        with alloc = alloc { steps.try_push(Step::Eval { expr: root, as_place_write: false }) }.map_err(|r| table_alloc(r.why))?;

        while let Some(step) = steps.pop() {
            if ticks >= step_limit || steps.len() >= step_limit - ticks {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            ticks += 1;
            match step {
                Step::PushEmpty => {
                    with alloc = alloc { val_marks.try_push(val_pool.len()) }.map_err(|r| table_alloc(r.why))?;
                }
                Step::Discard => {
                    if let Some(mark) = val_marks.pop() {
                        val_pool.truncate(mark);
                    }
                }
                Step::Combine { expr, count, check_ty } => {
                    let count = crate::u32_to_usize(count);
                    if count == 0 {
                        with alloc = alloc { val_marks.try_push(val_pool.len()) }.map_err(|r| table_alloc(r.why))?;
                        continue;
                    }
                    let malformed = CheckError::Malformed(crate::error::Malformed::Expr(expr));
                    let base_idx = val_marks.len().checked_sub(count).ok_or(malformed)?;
                    let &base = val_marks.get(base_idx).ok_or(malformed)?;
                    val_marks.truncate(base_idx + 1);
                    if check_ty && !self.ty_may_borrow(self.checked_expr_ty(expr)?)? {
                        val_pool.truncate(base);
                        continue;
                    }
                    dedup_tail(&mut val_pool, base);
                }
                Step::FinishRef { operand } => {
                    let base = val_marks.last().copied().unwrap_or(val_pool.len());
                    if let Some(root_local) = self.place_root_local(operand)? {
                        if !val_pool.get(base..).is_some_and(|s| s.contains(&root_local)) {
                            with alloc = alloc { val_pool.try_push(root_local) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    dedup_tail(&mut val_pool, base);
                }
                Step::FinishDo { expr } => {
                    // Check every local borrow still live on the evaluation stack — BOTH sibling
                    // arguments already evaluated before `.do` (e.g. `f(&x, req.do)`) AND any
                    // local borrow stored inside `operand` itself (`BorrowReq { p: &x }.do`).
                    let at = self.range_of(At::Expr(expr));
                    for &local in val_pool.iter() {
                        self.emit_local_borrow(local, local_names, at, emitted)?;
                    }
                    // Pop `operand`'s result slice and push empty result for `.do`.
                    if let Some(mark) = val_marks.pop() {
                        val_pool.truncate(mark);
                    }
                    with alloc = alloc { val_marks.try_push(val_pool.len()) }.map_err(|r| table_alloc(r.why))?;
                    // Every active binding borrow in `state` has now crossed a suspension point.
                    for edge in state.iter_mut() {
                        edge.crossed_do = true;
                    }
                }
                Step::FinishLet { pat, init } => {
                    let mut init_locals = crate::scratch_vec::<PatId>(alloc);
                    if init.is_some() {
                        if let Some(mark) = val_marks.pop() {
                            if let Some(slice) = val_pool.get(mark..) {
                                with alloc = alloc { init_locals.try_extend_from_slice(slice) }.map_err(table_alloc)?;
                            }
                            val_pool.truncate(mark);
                        }
                    }
                    let init_root = match init {
                        Some(e) => self.place_root_local(e)?,
                        None => None,
                    };
                    self.bind_pat_borrows(pat, &init_locals, init_root, &mut state)?;
                }
                Step::LetElse { pat, init, else_ } => {
                    let join_idx = joins.len();
                    crate::push_linear(&mut joins, BranchJoinState::new(), alloc)?;
                    with alloc = alloc { steps.try_push(Step::FinishLet { pat, init }) }.map_err(|r| table_alloc(r.why))?;
                    with alloc = alloc { steps.try_push(Step::BranchRestore { join_idx, restore_scrutinee: init.is_some() }) }.map_err(|r| table_alloc(r.why))?;
                    with alloc = alloc { steps.try_push(Step::Discard) }.map_err(|r| table_alloc(r.why))?;
                    with alloc = alloc { steps.try_push(Step::Eval { expr: else_, as_place_write: false }) }.map_err(|r| table_alloc(r.why))?;
                    with alloc = alloc { steps.try_push(Step::BranchSnapshot { join_idx, capture_scrutinee: init.is_some() }) }.map_err(|r| table_alloc(r.why))?;
                    if let Some(init_e) = init {
                        with alloc = alloc { steps.try_push(Step::Eval { expr: init_e, as_place_write: false }) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Step::FinishAssign { lhs } => {
                    let malformed = CheckError::Malformed(crate::error::Malformed::Expr(lhs));
                    let lhs_mark = val_marks.pop().ok_or(malformed)?;
                    let rhs_mark = val_marks.pop().ok_or(malformed)?;
                    let rhs_locals = val_pool.get(rhs_mark..lhs_mark).ok_or(malformed)?;
                    if let Some(p) = self.plain_local(lhs)? {
                        state.retain_mut(|edge| edge.holder != p);
                        if self.ty_may_borrow(self.checked_local_ty(p)?)? {
                            for &local in rhs_locals.iter() {
                                push_edge(&mut state, BorrowEdge { holder: p, local, crossed_do: false }, alloc)?;
                            }
                        }
                    }
                    val_pool.truncate(rhs_mark);
                    with alloc = alloc { val_marks.try_push(rhs_mark) }.map_err(|r| table_alloc(r.why))?;
                }
                Step::BranchSnapshot { join_idx, capture_scrutinee } => {
                    if let Some(j) = joins.get_mut(join_idx) {
                        j.before.clear();
                        with alloc = alloc { j.before.try_extend_from_slice(&state) }.map_err(table_alloc)?;
                        if capture_scrutinee {
                            j.scrutinee_locals.clear();
                            if let Some(mark) = val_marks.pop() {
                                if let Some(slice) = val_pool.get(mark..) {
                                    with alloc = alloc { j.scrutinee_locals.try_extend_from_slice(slice) }.map_err(table_alloc)?;
                                }
                                val_pool.truncate(mark);
                            }
                        }
                    }
                }
                Step::BindArmPat { pat, scrutinee, join_idx } => {
                    let scrutinee_root = self.place_root_local(scrutinee)?;
                    let join = joins.get(join_idx).ok_or(CheckError::Malformed(crate::error::Malformed::Expr(scrutinee)))?;
                    self.bind_pat_borrows(pat, &join.scrutinee_locals, scrutinee_root, &mut state)?;
                }
                Step::BranchStart { join_idx } => {
                    state.clear();
                    if let Some(j) = joins.get(join_idx) {
                        with alloc = alloc { state.try_extend_from_slice(&j.before) }.map_err(table_alloc)?;
                    }
                }
                Step::BranchEnd { join_idx } => {
                    if let Some(j) = joins.get_mut(join_idx) {
                        if let Some(mark) = val_marks.pop() {
                            for &local in val_pool.get(mark..).unwrap_or(&[]) {
                                if !j.result_locals.contains(&local) {
                                    with alloc = alloc { j.result_locals.try_push(local) }.map_err(|r| table_alloc(r.why))?;
                                }
                            }
                            val_pool.truncate(mark);
                        }
                        if !j.any_done {
                            j.joined.clear();
                            with alloc = alloc { j.joined.try_extend_from_slice(&state) }.map_err(table_alloc)?;
                            j.any_done = true;
                        } else {
                            merge_states(&mut j.joined, &state, alloc)?;
                        }
                    }
                }
                Step::BranchRestore { join_idx, restore_scrutinee } => {
                    let j = joins.pop().ok_or(CheckError::Malformed(crate::error::Malformed::Expr(root)))?;
                    let j = LinearGuard::new(j, |j| j.drop_with(alloc));
                    if joins.len() != join_idx {
                        return Err(CheckError::Malformed(crate::error::Malformed::Expr(root)).into());
                    }
                    state.clear();
                    with alloc = alloc { state.try_extend_from_slice(&j.before) }.map_err(table_alloc)?;
                    if restore_scrutinee {
                        with alloc = alloc { val_marks.try_push(val_pool.len()) }.map_err(|r| table_alloc(r.why))?;
                        with alloc = alloc { val_pool.try_extend_from_slice(&j.scrutinee_locals) }.map_err(table_alloc)?;
                    }
                }
                Step::BranchFinish { expr, join_idx } => {
                    let j = joins.pop().ok_or(CheckError::Malformed(crate::error::Malformed::Expr(expr)))?;
                    let j = LinearGuard::new(j, |j| j.drop_with(alloc));
                    if joins.len() != join_idx {
                        return Err(CheckError::Malformed(crate::error::Malformed::Expr(expr)).into());
                    }
                    state.clear();
                    if j.any_done {
                        with alloc = alloc { state.try_extend_from_slice(&j.joined) }.map_err(table_alloc)?;
                    } else {
                        with alloc = alloc { state.try_extend_from_slice(&j.before) }.map_err(table_alloc)?;
                    }
                    let base = val_pool.len();
                    with alloc = alloc { val_marks.try_push(base) }.map_err(|r| table_alloc(r.why))?;
                    if self.ty_may_borrow(self.checked_expr_ty(expr)?)? {
                        with alloc = alloc { val_pool.try_extend_from_slice(&j.result_locals) }.map_err(table_alloc)?;
                    }
                }
                Step::LoopAfter { body, saved_idx, remaining } => {
                    // Discard body's value slice from this iteration.
                    if let Some(mark) = val_marks.pop() {
                        val_pool.truncate(mark);
                    }
                    let Some(pre) = loop_saves.get_mut(saved_idx) else {
                        return Err(CheckError::Malformed(crate::error::Malformed::Expr(body)).into());
                    };
                    // Joining only adds edges or changes crossed_do from false to true.
                    let before = (pre.len(), pre.iter().filter(|edge| edge.crossed_do).count());
                    merge_states(pre, &state, alloc)?;
                    let after = (pre.len(), pre.iter().filter(|edge| edge.crossed_do).count());
                    state.clear();
                    with alloc = alloc { state.try_extend_from_slice(pre) }.map_err(table_alloc)?;
                    if before != after {
                        let remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
                        with alloc = alloc { steps.try_push(Step::LoopAfter { body, saved_idx, remaining }) }.map_err(|r| table_alloc(r.why))?;
                        with alloc = alloc { steps.try_push(Step::Eval { expr: body, as_place_write: false }) }.map_err(|r| table_alloc(r.why))?;
                    } else {
                        loop_saves.pop().ok_or(CheckError::Malformed(crate::error::Malformed::Expr(body)))?.drop_with(alloc);
                        with alloc = alloc { val_marks.try_push(val_pool.len()) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Step::BlockExitDefers { defer_idx } => {
                    let scope_defers =
                        defer_scopes.pop().ok_or(CheckError::Malformed(crate::error::Malformed::Expr(root)))?;
                    let scope_defers = LinearGuard::new(scope_defers, |v| v.drop_with(alloc));
                    if defer_scopes.len() != defer_idx {
                        return Err(CheckError::Malformed(crate::error::Malformed::Expr(root)).into());
                    }
                    // Push in registration order onto the LIFO work stack so later `defer` blocks
                    // execute first (LIFO scope-exit semantics).
                    for &body in scope_defers.iter() {
                        with alloc = alloc { steps.try_push(Step::Discard) }.map_err(|r| table_alloc(r.why))?;
                        with alloc = alloc { steps.try_push(Step::Eval { expr: body, as_place_write: false }) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Step::Eval { expr, as_place_write } => {
                    self.step_eval(
                        expr,
                        as_place_write,
                        local_names,
                        &state,
                        &mut steps,
                        &mut val_pool,
                        &mut val_marks,
                        &mut joins,
                        &mut loop_saves,
                        &mut defer_scopes,
                        emitted,
                    )?;
                }
            }
        }
        Ok(())
    }

    fn step_eval(
        &mut self,
        e: ExprId,
        as_place_write: bool,
        local_names: &[Option<Name>],
        state: &[BorrowEdge],
        steps: &mut Vec<Step>,
        val_pool: &mut Vec<PatId>,
        val_marks: &mut Vec<usize>,
        joins: &mut Vec<BranchJoinState>,
        loop_saves: &mut Vec<Vec<BorrowEdge>>,
        defer_scopes: &mut Vec<Vec<ExprId>>,
        emitted: &mut Vec<(Name, Range)>,
    ) -> Result<(), Stop> {
        let alloc = self.alloc;
        let mut schedule = |step| {
            with alloc = alloc { steps.try_push(step) }.map_err(|r| table_alloc(r.why))
        };
        let mut node = self.body.expr(e)?;
        // Both lazy operators join the RHS exit with the skipped path after the LHS.
        // This walk tracks borrows independently of which boolean value takes the branch.
        if let Expr::Binary { op, lhs, rhs } = node {
            match rhs_evaluation(op) {
                RhsEvaluation::Always => {}
                RhsEvaluation::WhenTrue | RhsEvaluation::WhenFalse => {
                    node = Expr::If { cond: lhs, then: rhs, else_: None };
                }
            }
        }

        // Check whether an implicit autoref adjustment borrows this expression's root local
        // (e.g. `local.as_ref()` where `local` is autoref'd as `&local`).
        let autoref_local = if !as_place_write && self.has_borrow_adjust(e) {
            self.place_root_local(e)?
        } else {
            None
        };

        match node {
            Expr::Missing
            | Expr::Lit(_)
            | Expr::Path(_)
            | Expr::Continue { .. }
            | Expr::Underscore
            | Expr::OffsetOf { .. }
            // Nested closures / async blocks are checked in their own scope pass; const blocks
            // cannot suspend.
            | Expr::Closure { .. }
            | Expr::AsyncBlock { .. }
            | Expr::ConstBlock { .. } => {
                with alloc = alloc { val_marks.try_push(val_pool.len()) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Local(p) => {
                let base = val_pool.len();
                with alloc = alloc { val_marks.try_push(base) }.map_err(|r| table_alloc(r.why))?;
                if !as_place_write {
                    let at = self.range_of(At::Expr(e));
                    for edge in state.iter() {
                        if edge.holder == p {
                            if edge.crossed_do {
                                self.emit_local_borrow(edge.local, local_names, at, emitted)?;
                            }
                            if !val_pool.get(base..).is_some_and(|s| s.contains(&edge.local)) {
                                with alloc = alloc { val_pool.try_push(edge.local) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                    }
                    if let Some(rl) = autoref_local {
                        if !val_pool.get(base..).is_some_and(|s| s.contains(&rl)) {
                            with alloc = alloc { val_pool.try_push(rl) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
            }
            Expr::Paren(inner) => {
                if autoref_local.is_some() {
                    schedule(Step::FinishRef { operand: e })?;
                }
                schedule(Step::Eval { expr: inner, as_place_write })?;
            }
            Expr::Block { stmts, tail, .. } => {
                let stmt_ids = self.body.stmt_list(stmts)?;
                let defer_idx = defer_scopes.len();
                crate::push_linear(defer_scopes, Vec::new(), alloc)?;
                schedule(Step::BlockExitDefers { defer_idx })?;
                match tail {
                    Some(t) => schedule(Step::Eval { expr: t, as_place_write: false })?,
                    None => schedule(Step::PushEmpty)?,
                }
                for &s in stmt_ids.iter().rev() {
                    match self.body.stmt(s)? {
                        Stmt::Let { pat, init, else_, .. } => {
                            if let Some(el) = else_ {
                                schedule(Step::LetElse { pat, init, else_: el })?;
                            } else {
                                schedule(Step::FinishLet { pat, init })?;
                                if let Some(init_e) = init {
                                    schedule(Step::Eval { expr: init_e, as_place_write: false })?;
                                }
                            }
                        }
                        Stmt::Expr { expr, .. } => {
                            schedule(Step::Discard)?;
                            schedule(Step::Eval { expr, as_place_write: false })?;
                        }
                        Stmt::Item => {}
                    }
                }
            }
            Expr::If { cond, then, else_ } => {
                let join_idx = joins.len();
                crate::push_linear(joins, BranchJoinState::new(), alloc)?;
                schedule(Step::BranchFinish { expr: e, join_idx })?;
                if let Some(el) = else_ {
                    schedule(Step::BranchEnd { join_idx })?;
                    schedule(Step::Eval { expr: el, as_place_write: false })?;
                    schedule(Step::BranchStart { join_idx })?;
                } else {
                    // Implicit empty `else` preserves the post-`cond` state as one exit path.
                    schedule(Step::BranchEnd { join_idx })?;
                    schedule(Step::PushEmpty)?;
                    schedule(Step::BranchStart { join_idx })?;
                }
                schedule(Step::BranchEnd { join_idx })?;
                schedule(Step::Eval { expr: then, as_place_write: false })?;
                schedule(Step::BranchStart { join_idx })?;
                schedule(Step::BranchSnapshot { join_idx, capture_scrutinee: false })?;
                schedule(Step::Discard)?;
                schedule(Step::Eval { expr: cond, as_place_write: false })?;
            }
            Expr::Let { pat, init } => {
                schedule(Step::PushEmpty)?;
                schedule(Step::FinishLet { pat, init: Some(init) })?;
                schedule(Step::Eval { expr: init, as_place_write: false })?;
            }
            Expr::Match { scrutinee, arms } => {
                let arm_list = self.body.arm_list(arms)?;
                let join_idx = joins.len();
                crate::push_linear(joins, BranchJoinState::new(), alloc)?;
                schedule(Step::BranchFinish { expr: e, join_idx })?;
                for arm in arm_list.iter().rev() {
                    schedule(Step::BranchEnd { join_idx })?;
                    schedule(Step::Eval { expr: arm.body, as_place_write: false })?;
                    if let Some(g) = arm.guard {
                        schedule(Step::Discard)?;
                        schedule(Step::Eval { expr: g, as_place_write: false })?;
                    }
                    schedule(Step::BindArmPat { pat: arm.pat, scrutinee, join_idx })?;
                    schedule(Step::BranchStart { join_idx })?;
                }
                schedule(Step::BranchSnapshot { join_idx, capture_scrutinee: true })?;
                schedule(Step::Eval { expr: scrutinee, as_place_write: false })?;
            }
            Expr::Loop { body } => {
                let saved_idx = loop_saves.len();
                let mut saved = crate::scratch_vec::<BorrowEdge>(alloc);
                with alloc = alloc { saved.try_extend_from_slice(state) }.map_err(table_alloc)?;
                crate::push_linear(loop_saves, LinearGuard::dismiss(saved), alloc)?;
                schedule(Step::LoopAfter { body, saved_idx, remaining: MOST_LOOP_REWALKS })?;
                schedule(Step::Eval { expr: body, as_place_write: false })?;
            }
            Expr::Break { value, .. } | Expr::Return { value } => {
                if let Some(v) = value {
                    schedule(Step::Combine { expr: e, count: 1, check_ty: true })?;
                    schedule(Step::Eval { expr: v, as_place_write: false })?;
                } else {
                    with alloc = alloc { val_marks.try_push(val_pool.len()) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Become { value } => {
                schedule(Step::Combine { expr: e, count: 1, check_ty: true })?;
                schedule(Step::Eval { expr: value, as_place_write: false })?;
            }
            Expr::Call { callee, args } => {
                let arg_list = self.body.expr_list(args)?;
                let count = args.len.checked_add(1).ok_or(CheckError::Limit(Limit::Steps))?;
                schedule(Step::Combine { expr: e, count, check_ty: true })?;
                for &a in arg_list.iter().rev() {
                    schedule(Step::Eval { expr: a, as_place_write: false })?;
                }
                schedule(Step::Eval { expr: callee, as_place_write: false })?;
            }
            Expr::MethodCall { receiver, args, .. } => {
                let arg_list = self.body.expr_list(args)?;
                let count = args.len.checked_add(1).ok_or(CheckError::Limit(Limit::Steps))?;
                schedule(Step::Combine { expr: e, count, check_ty: true })?;
                for &a in arg_list.iter().rev() {
                    schedule(Step::Eval { expr: a, as_place_write: false })?;
                }
                schedule(Step::Eval { expr: receiver, as_place_write: false })?;
            }
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                if autoref_local.is_some() {
                    schedule(Step::FinishRef { operand: e })?;
                }
                schedule(Step::Combine { expr: e, count: 1, check_ty: !as_place_write })?;
                schedule(Step::Eval { expr: base, as_place_write })?;
            }
            Expr::Unary { op, operand } => {
                // `*r = val` reads `r` even when `*r` is the LHS of an assignment.
                let inner_write = as_place_write && op != UnOp::Deref;
                schedule(Step::Combine { expr: e, count: 1, check_ty: true })?;
                schedule(Step::Eval { expr: operand, as_place_write: inner_write })?;
            }
            Expr::Binary { lhs, rhs, .. } | Expr::AssignOp { lhs, rhs, .. } => {
                schedule(Step::Combine { expr: e, count: 2, check_ty: true })?;
                schedule(Step::Eval { expr: rhs, as_place_write: false })?;
                schedule(Step::Eval { expr: lhs, as_place_write: false })?;
            }
            Expr::Assign { lhs, rhs } => {
                // LIFO: keep the RHS live while computing the place, e.g. slots[req.do] = &x.
                schedule(Step::FinishAssign { lhs })?;
                schedule(Step::Eval { expr: lhs, as_place_write: true })?;
                schedule(Step::Eval { expr: rhs, as_place_write: false })?;
            }
            Expr::Ref { operand, .. } | Expr::RawRef { operand, .. } | Expr::OutRef { operand } => {
                schedule(Step::FinishRef { operand })?;
                schedule(Step::Eval { expr: operand, as_place_write: false })?;
            }
            Expr::Cast { operand, .. } => {
                schedule(Step::Combine { expr: e, count: 1, check_ty: true })?;
                schedule(Step::Eval { expr: operand, as_place_write: false })?;
            }
            Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } => {
                let list = self.body.expr_list(elems)?;
                let count = elems.len;
                schedule(Step::Combine { expr: e, count, check_ty: true })?;
                for &x in list.iter().rev() {
                    schedule(Step::Eval { expr: x, as_place_write: false })?;
                }
            }
            Expr::Repeat { elem, .. } => {
                schedule(Step::Combine { expr: e, count: 1, check_ty: true })?;
                schedule(Step::Eval { expr: elem, as_place_write: false })?;
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                let inits = self.body.field_init_list(fields)?;
                let base_expr = base.expr();
                let count = fields.len
                    .checked_add(u32::from(base_expr.is_some())).ok_or(CheckError::Limit(Limit::Steps))?;
                schedule(Step::Combine { expr: e, count, check_ty: true })?;
                if let Some(b) = base_expr {
                    schedule(Step::Eval { expr: b, as_place_write: false })?;
                }
                for f in inits.iter().rev() {
                    schedule(Step::Eval { expr: f.expr, as_place_write: false })?;
                }
            }
            Expr::Index { base, index } => {
                if autoref_local.is_some() {
                    schedule(Step::FinishRef { operand: e })?;
                }
                schedule(Step::Combine { expr: e, count: 2, check_ty: !as_place_write })?;
                schedule(Step::Eval { expr: index, as_place_write: false })?;
                schedule(Step::Eval { expr: base, as_place_write })?;
            }
            Expr::Await(operand) => {
                schedule(Step::Combine { expr: e, count: 1, check_ty: true })?;
                schedule(Step::Eval { expr: operand, as_place_write: false })?;
            }
            Expr::Do(operand) => {
                schedule(Step::FinishDo { expr: e })?;
                schedule(Step::Eval { expr: operand, as_place_write: false })?;
            }
            Expr::Defer(body) => {
                if let Some(scope_defers) = defer_scopes.last_mut() {
                    // `defer { body }` evaluates to `()` immediately and executes `body` at its
                    // enclosing block's exit (LIFO), catching both borrows held across `.do`
                    // inside the enclosing scope and borrows crossing `.do` inside `body`.
                    with alloc = alloc { val_marks.try_push(val_pool.len()) }.map_err(|r| table_alloc(r.why))?;
                    with alloc = alloc { scope_defers.try_push(body) }.map_err(|r| table_alloc(r.why))?;
                } else {
                    schedule(Step::PushEmpty)?;
                    schedule(Step::Discard)?;
                    schedule(Step::Eval { expr: body, as_place_write: false })?;
                }
            }
            Expr::Asm { operands, .. } => {
                let ops = self.body.asm_operand_list(operands)?;
                let mut count = 0u32;
                for o in ops.iter() {
                    count = count.checked_add(1 + u32::from(o.out_expr.is_some())).ok_or(CheckError::Limit(Limit::Steps))?;
                }
                schedule(Step::Combine { expr: e, count, check_ty: true })?;
                for o in ops.iter().rev() {
                    if let Some(out) = o.out_expr {
                        schedule(Step::Eval { expr: out, as_place_write: true })?;
                    }
                    schedule(Step::Eval { expr: o.expr, as_place_write: false })?;
                }
            }
        }
        Ok(())
    }

    /// Binds every `Pat::Bind` inside `pat` to its borrowed local(s) in `state`.
    fn bind_pat_borrows(
        &mut self,
        root_pat: PatId,
        init_locals: &[PatId],
        init_root: Option<PatId>,
        state: &mut Vec<BorrowEdge>,
    ) -> Result<(), Stop> {
        let alloc = self.alloc;
        let mut work = crate::scratch_vec::<PatId>(alloc);
        with alloc = alloc { work.try_push(root_pat) }.map_err(|r| table_alloc(r.why))?;
        let mut seen = 0usize;
        while let Some(p) = work.pop() {
            seen += 1;
            if seen > self.body.pats.len().saturating_add(1) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            match self.body.pat(p)? {
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Regex { .. } => {}
                Pat::Bind { ann, sub, .. } => {
                    // Shadowing / re-binding clears any prior edges on this `PatId`.
                    state.retain_mut(|edge| edge.holder != p);
                    if ann.by_ref.is_some() {
                        if let Some(local) = init_root {
                            push_edge(state, BorrowEdge { holder: p, local, crossed_do: false }, alloc)?;
                        }
                    }
                    if self.ty_may_borrow(self.checked_local_ty(p)?)? {
                        for &local in init_locals {
                            push_edge(state, BorrowEdge { holder: p, local, crossed_do: false }, alloc)?;
                        }
                    }
                    if let Some(s) = sub {
                        with alloc = alloc { work.try_push(s) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Ref { inner, .. } => with alloc = alloc { work.try_push(inner) }.map_err(|r| table_alloc(r.why))?,
                Pat::Tuple { elems, .. }
                | Pat::TupleStruct { elems, .. }
                | Pat::Slice { elems, .. }
                | Pat::Or { alts: elems } => {
                    for &child in self.body.pat_list(elems)? {
                        with alloc = alloc { work.try_push(child) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    for f in self.body.field_pat_list(fields)? {
                        with alloc = alloc { work.try_push(f.pat) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Range { lo, hi, .. } => {
                    if let Some(l) = lo {
                        with alloc = alloc { work.try_push(l) }.map_err(|r| table_alloc(r.why))?;
                    }
                    if let Some(h) = hi {
                        with alloc = alloc { work.try_push(h) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
        }
        Ok(())
    }

    /// If `e` (peeling parentheses) is a plain local variable `Expr::Local(p)`, returns `Some(p)`.
    fn plain_local(&self, mut e: ExprId) -> Result<Option<PatId>, Stop> {
        for _ in 0..MOST_PEELS {
            let node = self.body.expr(e)?;
            if let Expr::Paren(inner) = node {
                e = inner;
            } else if let Expr::Local(p) = node {
                return Ok(Some(p));
            } else {
                return Ok(None);
            }
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    /// Root local variable of a stack place expression (`x`, `x.f`, `x.0`, `x[i]`), stopping at
    /// any explicit or implicit dereference (since dereferencing leaves the local's stack slot).
    fn place_root_local(&self, mut e: ExprId) -> Result<Option<PatId>, Stop> {
        for _ in 0..MOST_PEELS {
            let node = self.body.expr(e)?;
            if let Expr::Paren(inner) = node {
                e = inner;
            } else if let Expr::Local(p) = node {
                return Ok(Some(p));
            } else if let Expr::Field { base, .. } | Expr::TupleField { base, .. } | Expr::Index { base, .. } = node {
                if self.has_deref_adjust(base) {
                    return Ok(None);
                }
                e = base;
            } else {
                return Ok(None);
            }
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    fn has_deref_adjust(&self, e: ExprId) -> bool {
        let kinds = self.adjust.column::<1>();
        self.adjust.rows_rev(e).any(|i| matches!(kinds.get(i), Some(AdjustKind::Deref { .. })))
    }

    fn has_borrow_adjust(&self, e: ExprId) -> bool {
        let kinds = self.adjust.column::<1>();
        self.adjust.rows_rev(e).any(|i| matches!(kinds.get(i), Some(AdjustKind::Borrow { .. })))
    }

    /// Whether a settled type `ty` can hold a reference/pointer (i.e. a borrow of a local).
    /// Returns `false` for pure scalars (`u32`, `bool`, `()`, fn items/ptrs) and ADTs whose fields
    /// are all pure scalars, preventing false positives on `let y = *r;` or `let n = x.len();`.
    fn ty_may_borrow(&mut self, ty: Ty) -> Result<bool, Stop> {
        let alloc = self.alloc;
        let mut work = crate::scratch_vec::<Ty>(alloc);
        let mut seen_adts = blaze_hash::HashSet::new_in(alloc);
        with alloc = alloc { work.try_push(ty) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0usize;
        while let Some(cur) = work.pop() {
            steps += 1;
            if steps > MOST_TY_NODES {
                return Ok(true);
            }
            let cur = self.ty.shallow_resolve(cur);
            match self.view(cur) {
                TyView::Bool
                | TyView::Char
                | TyView::Int(_)
                | TyView::Uint(_)
                | TyView::Float(_)
                | TyView::Never
                | TyView::FnDef(..)
                | TyView::FnPtr(..)
                | TyView::ConstValue { .. }
                | TyView::ConstParam(_)
                | TyView::ConstInfer(_)
                | TyView::ExTrait(..)
                | TyView::ExProj { .. }
                | TyView::ExAuto(_) => {}
                TyView::Ref(..)
                | TyView::OutRef(..)
                | TyView::Ptr(..)
                | TyView::Str
                | TyView::Param(_)
                | TyView::Alias { .. }
                | TyView::Opaque(..)
                | TyView::Dynamic(_)
                | TyView::Closure(..)
                | TyView::ClosureOf { .. }
                | TyView::Future(..)
                | TyView::CoroutineOf { .. }
                | TyView::Infer(_)
                | TyView::Error
                | TyView::Foreign(_) => return Ok(true),
                TyView::Slice(elem) | TyView::Array(elem, _) | TyView::Pat(elem, _) => {
                    with alloc = alloc { work.try_push(elem) }.map_err(|r| table_alloc(r.why))?;
                }
                TyView::Tuple(list) | TyView::Record(_, list) | TyView::Union(list) => {
                    if blaze_own::blaze_int::idx(self.ty.list_len(list)) > (MOST_TY_NODES - steps).saturating_sub(work.len()) {
                        return Ok(true);
                    }
                    for i in 0..self.ty.list_len(list) {
                        with alloc = alloc { work.try_push(self.ty.list_get(list, i)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::Adt(adt, args) => {
                    if blaze_own::blaze_int::idx(self.ty.list_len(args)) > (MOST_TY_NODES - steps).saturating_sub(work.len()) {
                        return Ok(true);
                    }
                    for i in 0..self.ty.list_len(args) {
                        with alloc = alloc { work.try_push(self.ty.list_get(args, i)) }.map_err(|r| table_alloc(r.why))?;
                    }
                    if !seen_adts.insert(adt) {
                        continue;
                    }
                    let Some(def) = self.reads.adt(adt)? else { return Ok(true) };
                    if adt_fields_may_borrow(def.types, def.fields, alloc)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    fn emit_local_borrow(
        &mut self,
        local: PatId,
        local_names: &[Option<Name>],
        at: Range,
        emitted: &mut Vec<(Name, Range)>,
    ) -> Result<(), CheckError> {
        let alloc = self.alloc;
        let Some(name) = local_names.get(local.ix()).copied().flatten() else {
            return Ok(());
        };
        if emitted.contains(&(name, at)) {
            return Ok(());
        }
        with alloc = alloc { emitted.try_push((name, at)) }.map_err(|r| table_alloc(r.why))?;
        self.typed_findings.try_push(TypedFinding::LocalBorrowAcrossDo { local: name, at })
            .map_err(|r| table_alloc(r.why))
    }
}

/// Inspects an ADT's field `PNode`s to check if any field directly carries a reference/pointer
/// or nested aggregate that may hold a borrow.
fn adt_fields_may_borrow(
    types: crate::portable::PTys<'_>,
    fields: &[crate::world::Field],
    alloc: Alloc<'_>,
) -> Result<bool, CheckError> {
    if fields.len() > MOST_TY_NODES {
        return Ok(true);
    }
    let mut work = crate::scratch_vec::<crate::portable::PTy>(alloc);
    for f in fields {
        with alloc = alloc { work.try_push(f.ty) }.map_err(|r| table_alloc(r.why))?;
    }
    let mut steps = 0usize;
    while let Some(t) = work.pop() {
        steps += 1;
        if steps > MOST_TY_NODES {
            return Ok(true);
        }
        let node = types.node(t)?;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Never
            | PNode::FnDef(..)
            | PNode::FnPtr(..)
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_) => {}
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                let elems = types.list(l)?;
                if elems.len() > (MOST_TY_NODES - steps).saturating_sub(work.len()) {
                    return Ok(true);
                }
                with alloc = alloc { work.try_extend_from_slice(elems) }.map_err(table_alloc)?;
            }
            PNode::Array(elem, _) | PNode::Slice(elem) | PNode::Pat(elem, _) => {
                with alloc = alloc { work.try_push(elem) }.map_err(|r| table_alloc(r.why))?;
            }
            // Note: `PNode::Param` is already checked via the ADT's instantiated `args` in
            // `ty_may_borrow`, so a generic `struct Boxed<T>(T)` instantiated at `u32` is pure!
            PNode::Param(_) => {}
            PNode::Str | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Adt(..)
            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Alias { .. }
            | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::Dynamic(_) | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => return Ok(true),
        }
    }
    Ok(false)
}

fn push_edge(state: &mut Vec<BorrowEdge>, edge: BorrowEdge, alloc: Alloc<'_>) -> Result<(), CheckError> {
    for cur in state.iter_mut() {
        if cur.holder == edge.holder && cur.local == edge.local {
            cur.crossed_do |= edge.crossed_do;
            return Ok(());
        }
    }
    with alloc = alloc { state.try_push(edge) }.map_err(|r| table_alloc(r.why))?;
    Ok(())
}

fn merge_states(dst: &mut Vec<BorrowEdge>, src: &[BorrowEdge], alloc: Alloc<'_>) -> Result<(), CheckError> {
    for &edge in src {
        push_edge(dst, edge, alloc)?;
    }
    Ok(())
}

fn dedup_tail(pool: &mut Vec<PatId>, base: usize) {
    let mut write = base;
    for read in base..pool.len() {
        let Some(&p) = pool.get(read) else { break };
        if !pool.get(base..write).is_some_and(|s| s.contains(&p)) {
            if let Some(slot) = pool.get_mut(write) {
                *slot = p;
            }
            write += 1;
        }
    }
    pool.truncate(write);
}
