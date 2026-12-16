//! Immovable self-referential type checking (`#[blaze::immovable]`, `blaze-typeck::rules::immovable`).
//!
//! Enforces address stability for `#[blaze::immovable]` types and any composite type containing
//! an immovable field (structs, enums, unions, tuples, arrays, records, pattern types, and
//! instantiated generic wrappers) without requiring `Pin<&mut T>` or `unsafe`:
//!
//! - **Allowed:**
//!   - Direct in-place construction into a home slot (`let x = MyImmovable { .. };`,
//!     `let x = Outer { inner: MyImmovable { .. } };`, or `*dst = MyImmovable { .. };` into
//!     an `&out T` parameter).
//!   - Destination-passing initialization (`let x: MyImmovable; init(&out x);`).
//!   - Shared, mutable, raw, and output borrows (`&x`, `&mut x`, `&raw const x`, `&raw mut x`,
//!     `&out x`, `&self`/`&mut self` method calls, reading non-immovable fields `x.len`).
//!   - In-place destructuring (`let MyImmovable { a, b } = x;` into movable fields, `ref`
//!     bindings, or `_` wildcards) and dropping in place at scope exit.
//! - **Rejected with [`DiagCode::ImmovableMove`]:**
//!   - Moving an initialized immovable place by value (`let y = x;`, `y = x;`, `consume(x)`,
//!     `return x;`, tail `x`, `Outer { inner: x }`, `(x,)`, `[x]`, `x.by_value_method()`,
//!     by-value closure capture, or binding an immovable sub-place by value in `let`/`match`).
//!   - Calling `core::mem::swap`, `core::mem::replace`, or `core::mem::take` (or any function
//!     marked [`TypeAttrs::MOVES_POINTED_MUT`]) on `&mut T` where `T` is immovable.
//!   - Implementing `Copy` on an immovable ADT.
//!
//! Sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, iterative (zero recursion), and bounded
//! by [`MAX_WALK_DEPTH`], [`MAX_WALK_STEPS`], and [`MAX_BODY_STEPS`] (Rule 18).

#![forbid(unsafe_code)]

use blaze_own::{Alloc, Vec};

use crate::body::{Expr, Pat, Stmt, UnOp};
use crate::columns::{AdjustKind, CaptureKind};
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, LangItem, Mutbl, Name, PatId};
use crate::machine::Machine;
use crate::portable::{PNode, PTy, PTys};
use crate::ty::{Ty, TyView, TypeCtx};
use crate::world::{Adt, ImplPolarity, Shape, World};

/// Maximum nesting depth for transitive immovability type walks (Rule 18).
const MAX_WALK_DEPTH: u8 = 32;

/// Maximum type nodes inspected per `is_ty_immovable` query (Rule 18).
const MAX_WALK_STEPS: usize = 32_768;

/// Maximum AST worklist steps per body in `check_immovable` (Rule 18).
const MAX_BODY_STEPS: usize = 65_536;

/// Evaluation context of an expression in the immovability walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum UseCtx {
    /// Expression's value is consumed / moved by value.
    Move,
    /// Expression is evaluated only for its address / place (borrow, assignment LHS,
    /// non-immovable field projection base, `&self`/`&mut self` receiver, or destructuring
    /// scrutinee whose pattern is checked separately).
    Place,
}

/// One entry in the generic substitution environment used when walking portable ADT fields.
#[derive(Clone, Copy)]
enum EnvEntry<'w> {
    Live(Ty),
    Portable { owner: ItemKey, tys: PTys<'w>, ty: PTy, env: Option<u32> },
}

/// Explicit worklist item for transitive immovability walks.
#[derive(Clone, Copy)]
enum TyWork<'w> {
    Live(Ty, u8),
    Portable { owner: ItemKey, tys: PTys<'w>, ty: PTy, env: Option<u32>, depth: u8 },
}

fn push_adt_fields<'w>(
    work: &mut Vec<TyWork<'w>, Alloc<'_>>,
    owner: ItemKey,
    adt: Adt<'w>,
    env: Option<u32>,
    depth: u8,
) -> Result<(), CheckError> {
    for v in adt.variants {
        let fields = adt.checked_fields(v)?;
        if fields.len() > MAX_WALK_STEPS.saturating_sub(work.len()) {
            return Err(CheckError::Limit(Limit::Steps));
        }
        for f in fields {
            work.push(TyWork::Portable { owner, tys: adt.types, ty: f.ty, env, depth });
        }
    }
    Ok(())
}

/// Only a fully drained walk can justify caching the absence of an immovable field.
struct ExhaustedWorklist(());

/// Explicit AST worklist task for [`Machine::check_immovable`].
#[derive(Clone, Copy)]
enum AstTask {
    Expr(ExprId, UseCtx),
    /// Checks `pat` against a place scrutinee `scrutinee`: any by-value binding whose resolved
    /// type is immovable reports [`DiagCode::ImmovableMove`].
    PatAgainstPlace { pat: PatId, scrutinee: ExprId, top_level: bool },
}

/// Memoized immovability queries for one checked body.
struct ImmovableCache<'a> {
    ty_memo: blaze_hash::HashMap<Ty, bool, Alloc<'a>>,
    adt_no_args_memo: blaze_hash::HashMap<ItemKey, bool, Alloc<'a>>,
    checked_copy_adts: blaze_hash::IndexSet<ItemKey, Alloc<'a>>,
    phantom_data: Option<ItemKey>,
    owned_box: Option<ItemKey>,
    copy_trait: Option<ItemKey>,
    langs_loaded: bool,
}

impl<'a> ImmovableCache<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            ty_memo: blaze_hash::HashMap::new_in(alloc),
            adt_no_args_memo: blaze_hash::HashMap::new_in(alloc),
            checked_copy_adts: blaze_hash::IndexSet::new_in(alloc),
            phantom_data: None,
            owned_box: None,
            copy_trait: None,
            langs_loaded: false,
        }
    }

    fn record_immovable(&mut self, root_ty: Ty, root: TyView) -> bool {
        if let TyView::Adt(root_k, _) = root {
            self.checked_copy_adts.insert(root_k);
        }
        self.ty_memo.insert(root_ty, true);
        true
    }

    fn record_movable(
        &mut self,
        root_ty: Ty,
        no_args: Option<ItemKey>,
        visited_no_args: &blaze_hash::HashSet<ItemKey, Alloc<'a>>,
        _: ExhaustedWorklist,
    ) {
        if let Some(root_k) = no_args {
            self.adt_no_args_memo.entry(root_k).or_insert(false);
        }
        for &k in visited_no_args.iter() {
            self.adt_no_args_memo.entry(k).or_insert(false);
        }
        self.ty_memo.insert(root_ty, false);
    }
}

impl<'w, 'a, W: World, C: TypeCtx> Machine<'_, 'w, '_, 'a, W, C> {
    /// Place scrutinees can be destructured in situ even through nested parentheses.
    fn immovable_place_expr(&self, e: ExprId) -> Result<bool, Stop> {
        Ok(matches!(
            self.body.expr(self.unparen(e)?)?,
            Expr::Local(_)
                | Expr::Field { .. }
                | Expr::TupleField { .. }
                | Expr::Index { .. }
                | Expr::Unary { op: UnOp::Deref, .. }
        ))
    }

    /// Recognize a path ending in `mem::swap`, `mem::replace`, or `mem::take`.
    fn is_mem_swap_or_replace_path(&self, e: ExprId) -> Result<bool, Stop> {
        let Expr::Path(pidx) = self.body.expr(self.unparen(e)?)? else {
            return Ok(false);
        };
        let segs = self.body.segment_list(self.body.path(pidx)?.segments)?;
        let [.., prev, last] = segs else { return Ok(false) };
        let (prev, last) = (prev.name, last.name);
        Ok(prev == Name::of("mem")
            && (last == Name::of("swap") || last == Name::of("replace") || last == Name::of("take")))
    }
    /// Checks all `#[blaze::immovable]` invariants for this body:
    /// 1. No initialized immovable value (direct or transitively wrapped) is moved by value.
    /// 2. No `&mut T` of an immovable `T` is passed to `mem::swap` / `mem::replace` / `mem::take`.
    /// 3. No immovable ADT used in this body carries a positive `Copy` impl.
    pub(crate) fn check_immovable(&mut self) -> Result<(), Stop> {
        let mut cache = ImmovableCache::new_in(self.alloc);

        // Fast gate: check whether ANY type in this body could mention an ADT. Bodies that only
        // touch primitives / references / pointers pay one linear scan and zero `World` queries.
        let mut any_adt_candidate = false;
        let mut seen_adts = blaze_hash::IndexSet::new_in(self.alloc);
        let is_candidate = |ty: &mut C, raw: Ty, seen_adts: &mut blaze_hash::IndexSet<ItemKey, Alloc<'a>>| -> bool {
            let t = ty.shallow_resolve(raw);
            let view = ty.view(t);
            if let TyView::Adt(k, _) = view {
                seen_adts.insert(k);
            }
            matches!(
                view,
                TyView::Adt(..)
                    | TyView::Tuple(_)
                    | TyView::Record(..)
                    | TyView::Union(_)
                    | TyView::Array(..)
                    | TyView::Slice(_)
                    | TyView::Pat(..)
                    | TyView::Closure(..)
                    | TyView::Ref(Mutbl::Mut, _)
                    | TyView::FnDef(..)
            )
        };
        for &raw in self.expr_ty.iter().chain(self.pat_ty.iter()).chain(self.local_ty.iter()) {
            if is_candidate(&mut *self.ty, raw, &mut seen_adts) {
                any_adt_candidate = true;
            }
        }
        if !any_adt_candidate {
            return Ok(());
        }
        // Any directly `#[blaze::immovable]` ADT referenced in this body must have no positive
        // `Copy` impl, even if the body never moves a value of it.
        for &adt_key in seen_adts.iter() {
            if self.reads.attrs(adt_key)?.is_immovable() {
                cache.checked_copy_adts.insert(adt_key);
            }
        }

        // Check by-value closure/async-block captures of immovable places.
        let capture_count = self.captures.len();
        for idx in 0..capture_count {
            let &(closure_expr, pat, kind) = self.captures.get(idx).ok_or(CheckError::Limit(Limit::Table))?;
            if kind != CaptureKind::ByValue {
                continue;
            }
            let raw_ty = self.checked_local_ty(pat)?;
            let ty = self.ty.shallow_resolve(raw_ty);
            if self.is_ty_immovable(ty, &mut cache)? {
                self.diag(DiagCode::ImmovableMove, At::Expr(closure_expr), About::found(ty));
            }
        }

        // Iterative AST walk over the body checking all move sites and `mem::swap`/`replace` calls.
        let mut tasks: Vec<AstTask, Alloc<'a>> = Vec::with_capacity_in(32, self.alloc);
        tasks.push(AstTask::Expr(self.body.root, UseCtx::Move));

        let mut steps = 0usize;
        while let Some(task) = tasks.pop() {
            steps += 1;
            if steps > MAX_BODY_STEPS || tasks.len() > MAX_BODY_STEPS - steps {
                return Err(Stop::Error(CheckError::Limit(Limit::Steps)));
            }
            match task {
                AstTask::PatAgainstPlace { pat, scrutinee, top_level } => {
                    self.check_pat_against_place(pat, scrutinee, top_level, &mut cache, &mut tasks)?;
                }
                AstTask::Expr(e, ctx) => {
                    let node = self.body.expr(e)?;
                    match node {
                        Expr::Paren(inner) => {
                            tasks.push(AstTask::Expr(inner, ctx));
                        }
                        Expr::Local(_) => {
                            if ctx == UseCtx::Move {
                                self.check_place_move(e, &mut cache)?;
                            }
                        }
                        Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                            if ctx == UseCtx::Move {
                                self.check_place_move(e, &mut cache)?;
                            }
                            // Projecting a field borrows/indexes `base` in place; moving the
                            // field itself is checked above.
                            tasks.push(AstTask::Expr(base, UseCtx::Place));
                        }
                        Expr::Index { base, index } => {
                            if ctx == UseCtx::Move {
                                self.check_place_move(e, &mut cache)?;
                            }
                            tasks.push(AstTask::Expr(index, UseCtx::Move));
                            tasks.push(AstTask::Expr(base, UseCtx::Place));
                        }
                        Expr::Unary { op: UnOp::Deref, operand } => {
                            if ctx == UseCtx::Move {
                                self.check_place_move(e, &mut cache)?;
                            }
                            tasks.push(AstTask::Expr(operand, UseCtx::Move));
                        }
                        Expr::Unary { operand, .. } | Expr::Cast { operand, .. } => {
                            tasks.push(AstTask::Expr(operand, UseCtx::Move));
                        }
                        Expr::Ref { operand, .. }
                        | Expr::RawRef { operand, .. }
                        | Expr::OutRef { operand } => {
                            // `&x`, `&mut x`, `&raw x`, `&out x` operate on `operand` in place
                            // without moving it.
                            tasks.push(AstTask::Expr(operand, UseCtx::Place));
                        }
                        Expr::Assign { lhs, rhs } => {
                            // Assigning INTO `lhs` (e.g. `*dst = MyImmovable { .. }`) writes in
                            // place; `rhs` is moved into `lhs`.
                            tasks.push(AstTask::Expr(rhs, UseCtx::Move));
                            tasks.push(AstTask::Expr(lhs, UseCtx::Place));
                        }
                        Expr::AssignOp { lhs, rhs, .. } => {
                            tasks.push(AstTask::Expr(rhs, UseCtx::Move));
                            tasks.push(AstTask::Expr(lhs, UseCtx::Place));
                        }
                        Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
                            if let Some(t) = tail {
                                tasks.push(AstTask::Expr(t, ctx));
                            }
                            let stmt_ids = self.body.stmt_list(stmts)?;
                            for &sid in stmt_ids.iter().rev() {
                                match self.body.stmt(sid)? {
                                    Stmt::Let { pat, init, else_, .. } => {
                                        if let Some(else_e) = else_ {
                                            tasks.push(AstTask::Expr(else_e, UseCtx::Move));
                                        }
                                        if let Some(init_e) = init {
                                            if self.immovable_place_expr(init_e)? {
                                                tasks.push(AstTask::PatAgainstPlace {
                                                    pat,
                                                    scrutinee: init_e,
                                                    top_level: true,
                                                });
                                                tasks.push(AstTask::Expr(init_e, UseCtx::Place));
                                            } else {
                                                // Fresh constructor / rvalue initialized directly
                                                // into `pat`'s home slot; still validate inner
                                                // sub-expressions (e.g. `Outer { inner: x }`).
                                                tasks.push(AstTask::Expr(init_e, UseCtx::Move));
                                            }
                                        }
                                    }
                                    Stmt::Expr { expr: se, .. } => {
                                        tasks.push(AstTask::Expr(se, UseCtx::Move));
                                    }
                                    Stmt::Item => {}
                                }
                            }
                        }
                        Expr::If { cond, then, else_ } => {
                            if let Some(else_e) = else_ {
                                tasks.push(AstTask::Expr(else_e, ctx));
                            }
                            tasks.push(AstTask::Expr(then, ctx));
                            tasks.push(AstTask::Expr(cond, UseCtx::Move));
                        }
                        Expr::Let { pat, init } => {
                            if self.immovable_place_expr(init)? {
                                tasks.push(AstTask::PatAgainstPlace {
                                    pat,
                                    scrutinee: init,
                                    top_level: true,
                                });
                                tasks.push(AstTask::Expr(init, UseCtx::Place));
                            } else {
                                tasks.push(AstTask::Expr(init, UseCtx::Move));
                            }
                        }
                        Expr::Match { scrutinee, arms } => {
                            let arm_slice = self.body.arm_list(arms)?;
                            let scrut_is_place = self.immovable_place_expr(scrutinee)?;
                            for arm in arm_slice.iter().rev() {
                                tasks.push(AstTask::Expr(arm.body, ctx));
                                if let Some(g) = arm.guard {
                                    tasks.push(AstTask::Expr(g, UseCtx::Move));
                                }
                                if scrut_is_place {
                                    tasks.push(AstTask::PatAgainstPlace {
                                        pat: arm.pat,
                                        scrutinee,
                                        top_level: true,
                                    });
                                }
                            }
                            tasks.push(AstTask::Expr(
                                scrutinee,
                                if scrut_is_place { UseCtx::Place } else { UseCtx::Move },
                            ));
                        }
                        Expr::Loop { body: loop_body } => {
                            tasks.push(AstTask::Expr(loop_body, UseCtx::Move));
                        }
                        Expr::Break { value, .. } => {
                            if let Some(v) = value {
                                tasks.push(AstTask::Expr(v, UseCtx::Move));
                            }
                        }
                        Expr::Return { value } => {
                            if let Some(v) = value {
                                tasks.push(AstTask::Expr(v, UseCtx::Move));
                            }
                        }
                        Expr::Become { value } => {
                            tasks.push(AstTask::Expr(value, UseCtx::Move));
                        }
                        Expr::Call { callee, args } => {
                            let arg_ids = self.body.expr_list(args)?;
                            self.check_mem_swap_call(e, callee, arg_ids, &mut cache)?;
                            for &a in arg_ids.iter().rev() {
                                tasks.push(AstTask::Expr(a, UseCtx::Move));
                            }
                            tasks.push(AstTask::Expr(callee, UseCtx::Move));
                        }
                        Expr::MethodCall { receiver, args, .. } => {
                            let arg_ids = self.body.expr_list(args)?;
                            for &a in arg_ids.iter().rev() {
                                tasks.push(AstTask::Expr(a, UseCtx::Move));
                            }
                            // `&self` / `&mut self` methods apply an `AdjustKind::Borrow` to the
                            // receiver; only by-value `self` methods move the receiver.
                            let mut borrowed = false;
                            for i in self.adjust.rows_rev(receiver) {
                                let kind = self.adjust.column::<1>().get(i).ok_or(CheckError::Limit(Limit::Table))?;
                                if matches!(kind, AdjustKind::Borrow { .. }) {
                                    borrowed = true;
                                    break;
                                }
                            }
                            tasks.push(AstTask::Expr(
                                receiver,
                                if borrowed { UseCtx::Place } else { UseCtx::Move },
                            ));
                        }
                        Expr::Binary { lhs, rhs, .. } => {
                            tasks.push(AstTask::Expr(rhs, UseCtx::Move));
                            tasks.push(AstTask::Expr(lhs, UseCtx::Move));
                        }
                        Expr::Tuple { elems } | Expr::Array { elems } => {
                            let elem_ids = self.body.expr_list(elems)?;
                            for &el in elem_ids.iter().rev() {
                                tasks.push(AstTask::Expr(el, UseCtx::Move));
                            }
                        }
                        Expr::Repeat { elem, .. } => {
                            tasks.push(AstTask::Expr(elem, UseCtx::Move));
                        }
                        Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                            if let Some(b) = base.expr() {
                                // Struct update `S { a: 1, ..base }` moves untouched fields out
                                // of `base`; reject if `base` is an immovable place.
                                tasks.push(AstTask::Expr(b, UseCtx::Move));
                            }
                            let field_inits = self.body.field_init_list(fields)?;
                            for f in field_inits.iter().rev() {
                                tasks.push(AstTask::Expr(f.expr, UseCtx::Move));
                            }
                        }
                        Expr::Closure { body: cbody, .. }
                        | Expr::AsyncBlock { body: cbody, .. }
                        | Expr::Defer(cbody) => {
                            tasks.push(AstTask::Expr(cbody, UseCtx::Move));
                        }
                        Expr::Await(operand) | Expr::Do(operand) => {
                            tasks.push(AstTask::Expr(operand, UseCtx::Move));
                        }
                        Expr::FormatArgs { args, .. } => {
                            let arg_ids = self.body.expr_list(args)?;
                            for &a in arg_ids.iter().rev() {
                                tasks.push(AstTask::Expr(a, UseCtx::Place));
                            }
                        }
                        Expr::Asm { operands, .. } => {
                            for operand in self.body.asm_operand_list(operands)?.iter().rev() {
                                if let Some(out) = operand.out_expr {
                                    tasks.push(AstTask::Expr(out, UseCtx::Place));
                                }
                                let ctx = if operand.kind.is_output() && !operand.kind.is_input() {
                                    UseCtx::Place
                                } else {
                                    UseCtx::Move
                                };
                                tasks.push(AstTask::Expr(operand.expr, ctx));
                            }
                        }
                        Expr::Missing
                        | Expr::Lit(_)
                        | Expr::Path(_)
                        | Expr::Continue { .. }
                        | Expr::Underscore
                        | Expr::OffsetOf { .. } => {}
                    }
                }
            }
        }

        // Backstop check: if any immovable ADT encountered in this body carries a positive `Copy`
        // impl (written or derived), emit `DiagCode::ImmovableMove`.
        self.check_immovable_copy_impls(&mut cache)?;

        Ok(())
    }

    /// Checks whether moving place expression `e` moves an immovable type.
    fn check_place_move(
        &mut self,
        e: ExprId,
        cache: &mut ImmovableCache<'a>,
    ) -> Result<(), Stop> {
        let raw_ty = self.checked_expr_ty(e)?;
        let ty = self.ty.shallow_resolve(raw_ty);
        if self.is_ty_immovable(ty, cache)? {
            self.diag(DiagCode::ImmovableMove, At::Expr(e), About::found(ty));
        }
        Ok(())
    }

    /// Checks `pat` matched against a place scrutinee `scrutinee`:
    /// - Wildcard `_`, literals, ranges, and `ref` / `ref mut` bindings (including match
    ///   ergonomics, where `local_ty[pat]` is `&T`/`&mut T`) do NOT move immovable values.
    /// - Struct/tuple/enum destructuring into non-immovable leaf fields does NOT move the
    ///   immovable container.
    /// - Any by-value binding whose resolved type is immovable emits [`DiagCode::ImmovableMove`].
    fn check_pat_against_place(
        &mut self,
        pat: PatId,
        scrutinee: ExprId,
        top_level: bool,
        cache: &mut ImmovableCache<'a>,
        tasks: &mut Vec<AstTask, Alloc<'a>>,
    ) -> Result<(), Stop> {
        let node = self.body.pat(pat)?;
        match node {
            Pat::Bind { sub, .. } => {
                {
                    let raw_ty = self.checked_local_ty(pat)?;
                    let ty = self.ty.shallow_resolve(raw_ty);
                    if self.is_ty_immovable(ty, cache)? {
                        let at = if top_level { At::Expr(scrutinee) } else { At::Pat(pat) };
                        self.diag(DiagCode::ImmovableMove, at, About::found(ty));
                        return Ok(());
                    }
                }
                if let Some(sub_p) = sub {
                    tasks.push(AstTask::PatAgainstPlace {
                        pat: sub_p,
                        scrutinee,
                        top_level: false,
                    });
                }
            }
            Pat::Tuple { elems, .. }
            | Pat::TupleStruct { elems, .. }
            | Pat::Slice { elems, .. } => {
                let ps = self.body.pat_list(elems)?;
                for &p in ps.iter().rev() {
                    tasks.push(AstTask::PatAgainstPlace {
                        pat: p,
                        scrutinee,
                        top_level: false,
                    });
                }
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                let fs = self.body.field_pat_list(fields)?;
                for f in fs.iter().rev() {
                    tasks.push(AstTask::PatAgainstPlace {
                        pat: f.pat,
                        scrutinee,
                        top_level: false,
                    });
                }
            }
            Pat::Ref { inner, .. } => {
                tasks.push(AstTask::PatAgainstPlace {
                    pat: inner,
                    scrutinee,
                    top_level: false,
                });
            }
            Pat::Or { alts } => {
                let ps = self.body.pat_list(alts)?;
                for &p in ps.iter().rev() {
                    tasks.push(AstTask::PatAgainstPlace {
                        pat: p,
                        scrutinee,
                        top_level,
                    });
                }
            }
            Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
        }
        Ok(())
    }

    /// Rejects calls to `core::mem::swap`, `core::mem::replace`, `core::mem::take` (or any
    /// callee with [`crate::world::TypeAttrs::MOVES_POINTED_MUT`]) when instantiated with an
    /// immovable type `T`.
    fn check_mem_swap_call(
        &mut self,
        call_expr: ExprId,
        callee: ExprId,
        arg_ids: &[ExprId],
        cache: &mut ImmovableCache<'a>,
    ) -> Result<(), Stop> {
        let mut moves_mut = self.is_mem_swap_or_replace_path(callee)?;
        let mut fn_args = None;
        {
            let raw_callee_ty = self.checked_expr_ty(callee)?;
            let callee_ty = self.ty.shallow_resolve(raw_callee_ty);
            if let TyView::FnDef(callee_key, args) = self.view(callee_ty) {
                fn_args = Some(args);
                if !moves_mut && self.reads.attrs(callee_key)?.is_moves_pointed_mut() {
                    moves_mut = true;
                }
            }
        }
        if !moves_mut {
            return Ok(());
        }
        // Check generic type arguments of `swap::<T>` / `replace::<T>` / `take::<T>`.
        if let Some(args) = fn_args {
            let n = self.ty.list_len(args);
            for i in 0..n {
                let t = self.ty.shallow_resolve(self.ty.list_get(args, i));
                if self.is_ty_immovable(t, cache)? {
                    self.diag(DiagCode::ImmovableMove, At::Expr(call_expr), About::found(t));
                    return Ok(());
                }
            }
        }
        // Also check `&mut T` arguments directly (e.g. non-generic helper stubs).
        for &a in arg_ids {
            let raw_ty = self.checked_expr_ty(a)?;
            let ty = self.ty.shallow_resolve(raw_ty);
            if let TyView::Ref(Mutbl::Mut, inner) = self.view(ty) {
                let inner = self.ty.shallow_resolve(inner);
                if self.is_ty_immovable(inner, cache)? {
                    self.diag(DiagCode::ImmovableMove, At::Expr(call_expr), About::found(inner));
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    /// Backstop check: for every ADT that was found immovable in this body, verify it carries no
    /// positive `Copy` impl.
    fn check_immovable_copy_impls(&mut self, cache: &mut ImmovableCache<'a>) -> Result<(), Stop> {
        if cache.checked_copy_adts.is_empty() {
            return Ok(());
        }
        self.ensure_immovable_langs(cache)?;
        let Some(copy_trait) = cache.copy_trait else {
            return Ok(());
        };
        let mut anchors = None;
        for &adt_key in cache.checked_copy_adts.iter() {
            let impls = self.reads.impls_of(copy_trait, Shape::Adt(adt_key))?;
            for &imp in impls {
                if self.reads.impl_header(imp)?.is_some_and(|h| matches!(h.polarity, ImplPolarity::Positive)) {
                    // Build once on the diagnostic path, keeping the first expression for each ADT.
                    if anchors.is_none() {
                        let mut index = blaze_hash::HashMap::new_in(self.alloc);
                        for (ix, &raw) in self.expr_ty.iter().enumerate() {
                            let t = self.ty.shallow_resolve(raw);
                            if let TyView::Adt(k, _) = self.ty.view(t) {
                                let id = crate::table_index(ix)?;
                                index.entry(k).or_insert((ExprId(id), t));
                            }
                        }
                        anchors = Some(index);
                    }
                    if let Some(&(expr, ty)) = anchors.as_ref().and_then(|index| index.get(&adt_key)) {
                        self.diag(DiagCode::ImmovableMove, At::Expr(expr), About::found(ty));
                    } else {
                        let root_ty = self.checked_expr_ty(self.body.root)?;
                        self.diag(DiagCode::ImmovableMove, At::Expr(self.body.root), About::found(root_ty));
                    }
                    break;
                }
            }
        }
        Ok(())
    }

    fn ensure_immovable_langs(&mut self, cache: &mut ImmovableCache<'a>) -> Result<(), Stop> {
        if !cache.langs_loaded {
            cache.phantom_data = self.reads.lang_item(LangItem::PhantomData)?;
            cache.owned_box = self.reads.lang_item(LangItem::OwnedBox)?;
            cache.copy_trait = self.reads.lang_item(LangItem::Copy)?;
            cache.langs_loaded = true;
        }
        Ok(())
    }

    /// Returns `true` iff `root_ty` is directly `#[blaze::immovable]` or transitively owns an
    /// immovable field (struct, enum, union, tuple, array, slice, record, pattern type, or
    /// instantiated generic container). References, raw pointers, `Box<T>`, `PhantomData<T>`, and
    /// function pointers are NOT immovable.
    fn is_ty_immovable(
        &mut self,
        root_ty: Ty,
        cache: &mut ImmovableCache<'a>,
    ) -> Result<bool, Stop> {
        let root_ty = self.ty.shallow_resolve(root_ty);
        if let Some(&cached) = cache.ty_memo.get(&root_ty) {
            return Ok(cached);
        }
        // Leaf roots have an empty worklist and need neither allocation nor lang items.
        let mut work: Vec<TyWork<'w>, Alloc<'a>> = Vec::new_in(self.alloc);
        let root = self.view(root_ty);
        match root {
            TyView::Bool
            | TyView::Char
            | TyView::Int(_)
            | TyView::Uint(_)
            | TyView::Float(_)
            | TyView::Str
            | TyView::Never
            | TyView::Ref(..)
            | TyView::OutRef(_)
            | TyView::Ptr(..)
            | TyView::FnDef(..)
            | TyView::FnPtr(..)
            | TyView::Dynamic(..)
            | TyView::Foreign(_)
            | TyView::Param(_)
            | TyView::Infer(_)
            | TyView::Closure(..)
            | TyView::ClosureOf { .. }
            | TyView::CoroutineOf { .. }
            | TyView::Future(..)
            | TyView::Alias { .. }
            | TyView::Opaque(..)
            | TyView::ConstValue { .. }
            | TyView::ConstParam(_)
            | TyView::ConstInfer(_)
            | TyView::ExTrait(..)
            | TyView::ExProj { .. }
            | TyView::ExAuto(_)
            | TyView::Error => {}
            TyView::Adt(..)
            | TyView::Tuple(_)
            | TyView::Record(..)
            | TyView::Union(_)
            | TyView::Array(..)
            | TyView::Slice(_)
            | TyView::Pat(..) => {
                self.ensure_immovable_langs(cache)?;
                work.push(TyWork::Live(root_ty, 0));
            }
        }

        let phantom_data = cache.phantom_data;
        let owned_box = cache.owned_box;

        let mut envs = crate::scratch_vec::<EnvEntry<'w>>(self.alloc);
        let mut env_ranges = crate::scratch_vec::<(u32, u32)>(self.alloc);
        let mut visited_no_args: blaze_hash::HashSet<ItemKey, Alloc<'a>> = blaze_hash::HashSet::new_in(self.alloc);
        let mut visited_live: blaze_hash::HashSet<Ty, Alloc<'a>> = blaze_hash::HashSet::new_in(self.alloc);
        let mut visited_portable: blaze_hash::HashSet<(ItemKey, PTy, Option<u32>), Alloc<'a>> =
            blaze_hash::HashSet::new_in(self.alloc);

        let mut steps = 0usize;

        while let Some(item) = work.pop() {
            steps += 1;
            if steps > MAX_WALK_STEPS || work.len() > MAX_WALK_STEPS - steps {
                return Err(Stop::Error(CheckError::Limit(Limit::Steps)));
            }
            match item {
                TyWork::Live(t, depth) => {
                    if depth >= MAX_WALK_DEPTH {
                        return Err(Stop::Error(CheckError::Limit(Limit::Steps)));
                    }
                    let t = self.ty.shallow_resolve(t);
                    if let Some(&cached) = cache.ty_memo.get(&t) {
                        if cached {
                            return Ok(cache.record_immovable(root_ty, root));
                        }
                        continue;
                    }
                    if !visited_live.insert(t) {
                        continue;
                    }
                    match self.view(t) {
                        TyView::Adt(k, args) => {
                            if Some(k) == phantom_data || Some(k) == owned_box {
                                continue;
                            }
                            let n_args = self.ty.list_len(args);
                            if n_args == 0 {
                                if let Some(&ans) = cache.adt_no_args_memo.get(&k) {
                                    if ans {
                                        return Ok(cache.record_immovable(root_ty, root));
                                    }
                                    continue;
                                }
                                if !visited_no_args.insert(k) {
                                    continue;
                                }
                            }
                            if self.reads.attrs(k)?.is_immovable() {
                                cache.checked_copy_adts.insert(k);
                                if n_args == 0 {
                                    cache.adt_no_args_memo.insert(k, true);
                                }
                                return Ok(cache.record_immovable(root_ty, root));
                            }
                            let Some(adt) = self.reads.adt(k)? else {
                                continue;
                            };
                            let env_id = if n_args > 0 {
                                let start = crate::table_index(envs.len())?;
                                let id = crate::table_index(env_ranges.len())?;
                                let count = crate::u32_to_usize(n_args);
                                if count > MAX_WALK_STEPS.saturating_sub(envs.len()) {
                                    return Err(CheckError::Limit(Limit::Steps).into());
                                }
                                for i in 0..n_args {
                                    let value = EnvEntry::Live(self.ty.list_get(args, i));
                                    with alloc = self.alloc { envs.try_push(value) }.map_err(|r| table_alloc(r.why))?;
                                }
                                with alloc = self.alloc { env_ranges.try_push((start, n_args)) }.map_err(|r| table_alloc(r.why))?;
                                Some(id)
                            } else {
                                None
                            };
                            push_adt_fields(&mut work, k, adt, env_id, depth + 1)?;
                        }
                        TyView::Tuple(l) | TyView::Record(_, l) | TyView::Union(l) => {
                            let n = self.ty.list_len(l);
                            let count = crate::u32_to_usize(n);
                            if count > MAX_WALK_STEPS.saturating_sub(work.len()) {
                                return Err(CheckError::Limit(Limit::Steps).into());
                            }
                            for i in 0..n {
                                work.push(TyWork::Live(self.ty.list_get(l, i), depth + 1));
                            }
                        }
                        TyView::Array(e, _) | TyView::Slice(e) | TyView::Pat(e, _) => {
                            work.push(TyWork::Live(e, depth + 1));
                        }
                        TyView::Bool
                        | TyView::Char
                        | TyView::Int(_)
                        | TyView::Uint(_)
                        | TyView::Float(_)
                        | TyView::Str
                        | TyView::Never
                        | TyView::Ref(..)
                        | TyView::OutRef(_)
                        | TyView::Ptr(..)
                        | TyView::FnDef(..)
                        | TyView::FnPtr(..)
                        | TyView::Closure(..)
                        | TyView::ClosureOf { .. }
                        | TyView::CoroutineOf { .. }
                        | TyView::Future(..)
                        | TyView::Param(_)
                        | TyView::Alias { .. }
                        | TyView::Opaque(..)
                        | TyView::Infer(_)
                        | TyView::Error
                        | TyView::ConstValue { .. }
                        | TyView::ConstParam(_)
                        | TyView::ConstInfer(_)
                        | TyView::Dynamic(_)
                        | TyView::ExTrait(..)
                        | TyView::ExProj { .. }
                        | TyView::ExAuto(_)
                        | TyView::Foreign(_) => {}
                    }
                }
                TyWork::Portable { owner, tys, ty, env, depth } => {
                    if depth >= MAX_WALK_DEPTH {
                        return Err(Stop::Error(CheckError::Limit(Limit::Steps)));
                    }
                    if !visited_portable.insert((owner, ty, env)) {
                        continue;
                    }
                    let node = tys.node(ty)?;
                    match node {
                        PNode::Param(ix) => {
                            let entry = env.and_then(|eid| env_ranges.get(crate::u32_to_usize(eid)))
                                .filter(|&&(_, len)| ix < len)
                                .and_then(|&(start, _)| start.checked_add(ix).and_then(|slot| envs.get(crate::u32_to_usize(slot))));
                            if let Some(&entry) = entry {
                                match entry {
                                    EnvEntry::Live(t) => work.push(TyWork::Live(t, depth)),
                                    EnvEntry::Portable { owner: powner, tys: ptys, ty: pty, env: penv } => {
                                        work.push(TyWork::Portable {
                                            owner: powner,
                                            tys: ptys,
                                            ty: pty,
                                            env: penv,
                                            depth,
                                        });
                                    }
                                }
                            }
                        }
                        PNode::Adt(k, args) => {
                            if Some(k) == phantom_data || Some(k) == owned_box {
                                continue;
                            }
                            let arg_slice = tys.list(args)?;
                            if arg_slice.is_empty() {
                                if let Some(&ans) = cache.adt_no_args_memo.get(&k) {
                                    if ans {
                                        return Ok(cache.record_immovable(root_ty, root));
                                    }
                                    continue;
                                }
                                if !visited_no_args.insert(k) {
                                    continue;
                                }
                            }
                            if self.reads.attrs(k)?.is_immovable() {
                                cache.checked_copy_adts.insert(k);
                                if arg_slice.is_empty() {
                                    cache.adt_no_args_memo.insert(k, true);
                                }
                                return Ok(cache.record_immovable(root_ty, root));
                            }
                            let Some(adt) = self.reads.adt(k)? else {
                                continue;
                            };
                            let child_env = if !arg_slice.is_empty() {
                                let start = crate::table_index(envs.len())?;
                                let id = crate::table_index(env_ranges.len())?;
                                if arg_slice.len() > MAX_WALK_STEPS.saturating_sub(envs.len()) {
                                    return Err(CheckError::Limit(Limit::Steps).into());
                                }
                                for &a in arg_slice {
                                    let value = EnvEntry::Portable { owner, tys, ty: a, env };
                                    with alloc = self.alloc { envs.try_push(value) }.map_err(|r| table_alloc(r.why))?;
                                }
                                with alloc = self.alloc { env_ranges.try_push((start, args.len)) }.map_err(|r| table_alloc(r.why))?;
                                Some(id)
                            } else {
                                None
                            };
                            push_adt_fields(&mut work, k, adt, child_env, depth + 1)?;
                        }
                        PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                            let elems = tys.list(l)?;
                            if elems.len() > MAX_WALK_STEPS.saturating_sub(work.len()) {
                                return Err(CheckError::Limit(Limit::Steps).into());
                            }
                            for &el in elems {
                                work.push(TyWork::Portable { owner, tys, ty: el, env, depth: depth + 1 });
                            }
                        }
                        PNode::Array(e, _) | PNode::Slice(e) | PNode::Pat(e, _) => {
                            work.push(TyWork::Portable {
                                owner,
                                tys,
                                ty: e,
                                env,
                                depth: depth + 1,
                            });
                        }
                        PNode::Bool
                        | PNode::Char
                        | PNode::Int(_)
                        | PNode::Uint(_)
                        | PNode::Float(_)
                        | PNode::Str
                        | PNode::Never
                        | PNode::Ref(..)
                        | PNode::OutRef(_)
                        | PNode::Ptr(..)
                        | PNode::FnDef(..)
                        | PNode::FnPtr(..)
                        | PNode::Closure { .. }
                        | PNode::Future(..)
                        | PNode::Coroutine { .. }
                        | PNode::Alias { .. }
                        | PNode::Opaque(..)
                        | PNode::Infer
                        | PNode::Error
                        | PNode::ConstValue { .. }
                        | PNode::ConstParam(_)
                        | PNode::Dynamic(_)
                        | PNode::ExTrait(..)
                        | PNode::ExProj { .. }
                        | PNode::ExAuto(_)
                        | PNode::Foreign(_) => {}
                    }
                }
            }
        }

        if steps != 0 {
            let no_args = if let TyView::Adt(root_k, args) = root {
                (self.ty.list_len(args) == 0).then_some(root_k)
            } else {
                None
            };
            cache.record_movable(root_ty, no_args, &visited_no_args, ExhaustedWorklist(()));
        }
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use crate::body::{Expr, IntSuffix, Lit, UnOp};
    use crate::diag::DiagCode;
    use crate::fixture::{Bb, Fx};
    use crate::ids::{LangItem, List, Mutbl, UintTy};
    use crate::infer::InferCtx;
    use crate::portable::PNode;
    use crate::world::{Needs, TypeAttrs};
    use crate::{CheckError, Limit, Outcome, check};

    fn check_diags(fx: &Fx, bv: &crate::body::BodyView<'_>) -> std::vec::Vec<DiagCode> {
        let mut cx = InferCtx::new_in(heap().alloc());
        match check(bv, fx, &mut cx, &Needs::new_in(heap().alloc()), heap().alloc()) {
            Ok(Outcome::Done(ck)) => ck.diags.iter().map(|d| d.code).collect(),
            Ok(Outcome::Need(n)) => panic!("unexpected world miss: {:?}", n.questions),
            Err(e) => panic!("unexpected check error: {e:?}"),
        }
    }

    #[test]
    fn immovable_in_place_init_and_borrows_pass_while_moves_fail() {
        let mut fx = Fx::new();
        let u64_t = fx.ty(PNode::Uint(UintTy::U64));
        let unit_t = fx.unit();

        // `#[blaze::immovable] struct Doc { val: u64 }`
        let doc_k = fx.strukt("Doc", 0, &[("val", u64_t)]);
        fx.set_attrs(doc_k, TypeAttrs(TypeAttrs::IMMOVABLE));
        let doc_t = fx.ty(PNode::Adt(doc_k, List::EMPTY));
        let out_doc_t = fx.ty(PNode::OutRef(doc_t));
        let ref_doc_t = fx.ty(PNode::Ref(Mutbl::Not, doc_t));
        let mut_doc_t = fx.ty(PNode::Ref(Mutbl::Mut, doc_t));

        // `struct Outer { inner: Doc, tag: u64 }` (auto-propagated immovable!)
        let outer_k = fx.strukt("Outer", 0, &[("inner", doc_t), ("tag", u64_t)]);
        let outer_t = fx.ty(PNode::Adt(outer_k, List::EMPTY));

        // Helper functions
        let f_init = fx.func("init_doc", 0, &[out_doc_t], unit_t, Default::default());
        let f_consume = fx.func("consume_doc", 0, &[doc_t], unit_t, Default::default());
        let f_borrow = fx.func("read_doc", 0, &[ref_doc_t], u64_t, Default::default());
        let f_mutate = fx.func("mutate_doc", 0, &[mut_doc_t], unit_t, Default::default());
        let f_swap = fx.func("swap_doc", 0, &[mut_doc_t, mut_doc_t], unit_t, Default::default());
        fx.set_attrs(f_swap, TypeAttrs(TypeAttrs::MOVES_POINTED_MUT));

        let f_ok_let = fx.func("ok_let", 0, &[], u64_t, Default::default());
        let f_ok_out = fx.func("ok_out", 0, &[], u64_t, Default::default());
        let f_bad_assign = fx.func("bad_assign", 0, &[], unit_t, Default::default());
        let f_bad_call = fx.func("bad_call", 0, &[], unit_t, Default::default());
        let f_bad_ret = fx.func("bad_ret", 0, &[], doc_t, Default::default());
        let f_bad_outer = fx.func("bad_outer", 0, &[], unit_t, Default::default());
        let f_bad_swap = fx.func("bad_swap", 0, &[], unit_t, Default::default());
        let f_ok_destructure = fx.func("ok_destructure", 0, &[], u64_t, Default::default());
        fx.finish();
        let _ = (f_consume, f_borrow, f_mutate, outer_t);

        // 1a. Constructing `#[blaze::immovable]` via `let x = Doc { val: 1 };` and borrowing `&x` / `&mut x` PASSES.
        {
            let mut b = Bb::new();
            let one = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let ctor = b.struct_lit(&["Doc"], &[("val", one)], None);
            let x = b.bind("x");
            let s_let = b.let_(x, None, ctor);
            let x1 = b.local(x);
            let mut_x = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: x1 });
            let c_mut = b.path(&["mutate_doc"]);
            let call_mut = b.call(c_mut, &[mut_x]);
            let s_mut = b.semi(call_mut);
            let x2 = b.local(x);
            let ref_x = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: x2 });
            let c_rd = b.path(&["read_doc"]);
            let tail = b.call(c_rd, &[ref_x]);
            let root = b.block(&[s_let, s_mut], Some(tail));
            let diags = check_diags(&fx, &b.view(f_ok_let, root));
            assert!(diags.is_empty(), "direct init + &mut/& borrows must pass, got: {diags:?}");
        }

        // 1b. Constructing `#[blaze::immovable]` via `let x: Doc; init_doc(&out x);` and borrowing `&x` PASSES.
        {
            let mut b = Bb::new();
            let doc_pty = b.ty(PNode::Adt(doc_k, List::EMPTY));
            let x = b.bind("x");
            let s_uninit = b.let_uninit(x, Some(doc_pty));
            let x1 = b.local(x);
            let out_x = b.e(Expr::OutRef { operand: x1 });
            let c_init = b.path(&["init_doc"]);
            let call_init = b.call(c_init, &[out_x]);
            let s_init = b.semi(call_init);
            let x2 = b.local(x);
            let ref_x = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: x2 });
            let c_rd = b.path(&["read_doc"]);
            let tail = b.call(c_rd, &[ref_x]);
            let root = b.block(&[s_uninit, s_init], Some(tail));
            let diags = check_diags(&fx, &b.view(f_ok_out, root));
            assert!(diags.is_empty(), "`&out x` init + `&x` borrow must pass, got: {diags:?}");
        }

        // 1c. In-place constructor `fn init_doc(dst: &out Doc) { *dst = Doc { val: 1 }; }` PASSES.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let p_dst = b.local(dst);
            let lhs = b.e(Expr::Unary { op: UnOp::Deref, operand: p_dst });
            let one = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let ctor = b.struct_lit(&["Doc"], &[("val", one)], None);
            let assign = b.e(Expr::Assign { lhs, rhs: ctor });
            let s = b.semi(assign);
            let root = b.block(&[s], None);
            let diags = check_diags(&fx, &b.view(f_init, root));
            assert!(diags.is_empty(), "`*dst = Doc {{ .. }}` in `&out` ctor must pass, got: {diags:?}");
        }

        // 2a. Moving via `let y = x;` FAILS with `DiagCode::ImmovableMove`.
        {
            let mut b = Bb::new();
            let one = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let ctor = b.struct_lit(&["Doc"], &[("val", one)], None);
            let x = b.bind("x");
            let s1 = b.let_(x, None, ctor);
            let y = b.bind("y");
            let x_use = b.local(x);
            let s2 = b.let_(y, None, x_use);
            let root = b.block(&[s1, s2], None);
            let diags = check_diags(&fx, &b.view(f_bad_assign, root));
            assert!(
                diags.contains(&DiagCode::ImmovableMove),
                "`let y = x` on immovable must fail with ImmovableMove, got: {diags:?}"
            );
        }

        // 2b. Passing by value `consume_doc(x)` FAILS with `DiagCode::ImmovableMove`.
        {
            let mut b = Bb::new();
            let one = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let ctor = b.struct_lit(&["Doc"], &[("val", one)], None);
            let x = b.bind("x");
            let s1 = b.let_(x, None, ctor);
            let x_use = b.local(x);
            let callee = b.path(&["consume_doc"]);
            let call = b.call(callee, &[x_use]);
            let s2 = b.semi(call);
            let root = b.block(&[s1, s2], None);
            let diags = check_diags(&fx, &b.view(f_bad_call, root));
            assert!(
                diags.contains(&DiagCode::ImmovableMove),
                "`consume_doc(x)` on immovable must fail with ImmovableMove, got: {diags:?}"
            );
        }

        // 2c. Returning by value `return x;` FAILS with `DiagCode::ImmovableMove`.
        {
            let mut b = Bb::new();
            let one = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let ctor = b.struct_lit(&["Doc"], &[("val", one)], None);
            let x = b.bind("x");
            let s1 = b.let_(x, None, ctor);
            let x_use = b.local(x);
            let ret = b.e(Expr::Return { value: Some(x_use) });
            let root = b.block(&[s1], Some(ret));
            let diags = check_diags(&fx, &b.view(f_bad_ret, root));
            assert!(
                diags.contains(&DiagCode::ImmovableMove),
                "`return x` on immovable must fail with ImmovableMove, got: {diags:?}"
            );
        }

        // 3. Auto-propagation: wrapping `Doc` in `Outer { inner: Doc { .. }, tag: 1 }` makes
        //    `Outer` immovable too -> `let o2 = o;` FAILS with `DiagCode::ImmovableMove`.
        {
            let mut b = Bb::new();
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let inner = b.struct_lit(&["Doc"], &[("val", v1)], None);
            let v2 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let outer_ctor = b.struct_lit(&["Outer"], &[("inner", inner), ("tag", v2)], None);
            let o = b.bind("o");
            let s1 = b.let_(o, None, outer_ctor);
            let o2 = b.bind("o2");
            let o_use = b.local(o);
            let s2 = b.let_(o2, None, o_use);
            let root = b.block(&[s1, s2], None);
            let diags = check_diags(&fx, &b.view(f_bad_outer, root));
            assert!(
                diags.contains(&DiagCode::ImmovableMove),
                "moving wrapper struct containing immovable field must fail with ImmovableMove, got: {diags:?}"
            );
        }

        // 4. `mem::swap(&mut a, &mut b)` on immovable type FAILS with `DiagCode::ImmovableMove`.
        {
            let mut b = Bb::new();
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let c1 = b.struct_lit(&["Doc"], &[("val", v1)], None);
            let a = b.bind("a");
            let s1 = b.let_(a, None, c1);
            let v2 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let c2 = b.struct_lit(&["Doc"], &[("val", v2)], None);
            let bb = b.bind("b");
            let s2 = b.let_(bb, None, c2);
            let a_ref = b.local(a);
            let b_ref = b.local(bb);
            let ma = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: a_ref });
            let mb = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: b_ref });
            let callee = b.path(&["swap_doc"]);
            let call = b.call(callee, &[ma, mb]);
            let s3 = b.semi(call);
            let root = b.block(&[s1, s2, s3], None);
            let diags = check_diags(&fx, &b.view(f_bad_swap, root));
            assert!(
                diags.contains(&DiagCode::ImmovableMove),
                "`mem::swap` on immovable `&mut` must fail with ImmovableMove, got: {diags:?}"
            );
        }

        // 5. Destructuring `let Doc { val } = x;` into movable field `val: u64` PASSES.
        {
            let mut b = Bb::new();
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let ctor = b.struct_lit(&["Doc"], &[("val", v1)], None);
            let x = b.bind("x");
            let s1 = b.let_(x, None, ctor);
            let val_pat = b.bind("val");
            let doc_pat = b.struct_pat(&["Doc"], &[("val", val_pat)], false);
            let mut x_use = b.local(x);
            for _ in 0..65 {
                x_use = b.e(Expr::Paren(x_use));
            }
            let s2 = b.let_(doc_pat, None, x_use);
            let tail = b.local(val_pat);
            let root = b.block(&[s1, s2], Some(tail));
            let diags = check_diags(&fx, &b.view(f_ok_destructure, root));
            assert!(diags.is_empty(), "destructuring immovable into movable fields must pass, got: {diags:?}");
        }
    }

    #[test]
    fn repeated_wrapper_checks_each_by_value_argument() {
        let mut fx = Fx::new();
        let doc = fx.strukt("Doc", 0, &[]);
        fx.set_attrs(doc, TypeAttrs(TypeAttrs::IMMOVABLE));
        let doc = fx.adt(doc, &[]);
        let byte = fx.u8();
        let t = fx.param(0);
        let u = fx.param(1);
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, u));
        let mut fields = [byte; 34];
        fields[0] = t;
        fields[1] = ptr;
        let wrapper = fx.tuple_strukt("Wrapper", 2, &fields);
        // Forward<T, U> stores Wrapper<U, T>. The immovable Doc behind *const T
        // must never propagate, even when replaying a nested substitution.
        let inner = fx.adt(wrapper, &[u, t]);
        let forward = fx.strukt("Forward", 2, &[("inner", inner)]);
        let mut instances = [byte; 128];
        for (i, instance) in instances.iter_mut().enumerate() {
            let array = fx.array(byte, i as u64);
            *instance = fx.adt(forward, &[doc, array]);
        }
        // Each instance forwards its own argument. Repeated scalar fields share a type.
        let ok = fx.tuple_strukt("OkRoot", 0, &instances);
        // The LIFO walk sees this field last, after warming the same two ADTs.
        instances[0] = fx.adt(forward, &[byte, doc]);
        let bad = fx.tuple_strukt("BadRoot", 0, &instances);
        let ok = fx.adt(ok, &[]);
        let bad = fx.adt(bad, &[]);
        let movable = fx.func("move_ok", 0, &[ok], ok, Default::default());
        let immovable = fx.func("move_bad", 0, &[bad], bad, Default::default());
        fx.finish();

        let mut b = Bb::new();
        let x = b.param("x");
        let root = b.local(x);
        assert!(check_diags(&fx, &b.view(movable, root)).is_empty());
        assert!(check_diags(&fx, &b.view(immovable, root)).contains(&DiagCode::ImmovableMove));
    }

    #[test]
    fn moving_wide_type_at_immovable_step_limit_fails_closed() {
        let alloc = heap().alloc();
        let mut fx = Fx::new();
        let byte = fx.u8();
        // Distinct array lengths, no reusable ADT fields, and only three levels deep.
        let arrays: std::vec::Vec<_> = (0..super::MAX_WALK_STEPS).map(|i| fx.array(byte, i as u64)).collect();
        let wide = fx.tuple_strukt("Wide", 0, &arrays);
        let wide = fx.adt(wide, &[]);
        let owner = fx.func("move_wide", 0, &[wide], wide, Default::default());
        fx.finish();

        let mut b = Bb::new();
        let x = b.param("x");
        let root = b.local(x);
        let mut cx = InferCtx::new_in(alloc);
        let result = check(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), alloc);
        assert!(matches!(result, Err(CheckError::Limit(Limit::Steps))));
    }

    #[test]
    fn moving_wrapper_at_immovable_depth_limit_fails_closed() {
        let alloc = heap().alloc();
        let mut fx = Fx::new();
        let doc = fx.strukt("Doc", 0, &[]);
        fx.set_attrs(doc, TypeAttrs(TypeAttrs::IMMOVABLE));
        let mut outer_key = doc;
        let mut outer = fx.ty(PNode::Adt(doc, List::EMPTY));
        // The outermost wrapper starts at depth zero, placing Doc exactly at the limit.
        for i in 0..32 {
            let name = blaze_own::format_in!(alloc, "Wrapper{i}");
            let wrapper = fx.strukt(&name, 0, &[("inner", outer)]);
            outer_key = wrapper;
            outer = fx.ty(PNode::Adt(wrapper, List::EMPTY));
        }
        let owner = fx.func("move_outer", 0, &[outer], outer, Default::default());
        fx.finish();

        let mut b = Bb::new();
        let x = b.param("x");
        let root = b.local(x);
        let mut cx = InferCtx::new_in(alloc);
        let result = check(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), alloc);
        assert!(matches!(result, Err(CheckError::Limit(Limit::Steps))));

        // Also verify directly that a depth-exhausted query fails closed without poisoning
        // `ty_memo` or `adt_no_args_memo` with `false`.
        let mut cx2 = InferCtx::new_in(alloc);
        let reads = crate::world::Reads::new_in(&fx, alloc);
        let mut m = crate::tests::success(crate::machine::Machine::new_in(
            b.view(owner, root),
            reads,
            &mut cx2,
            crate::machine::Plant::None,
            alloc,
        ));
        let empty = m.common.empty;
        let outer_ty = crate::tests::success(m.mk(crate::ty::TyView::Adt(outer_key, empty)));
        let mut cache = super::ImmovableCache::new_in(alloc);
        assert_eq!(
            m.is_ty_immovable(outer_ty, &mut cache),
            Err(crate::error::Stop::Error(CheckError::Limit(Limit::Steps))),
        );
        assert!(
            !cache.ty_memo.contains_key(&outer_ty),
            "depth-limited query must not poison ty_memo with false"
        );
        assert!(
            !cache.adt_no_args_memo.contains_key(&outer_key),
            "depth-limited query must not poison adt_no_args_memo with false"
        );
        // Repeating the query against the same cache must still fail closed.
        assert_eq!(
            m.is_ty_immovable(outer_ty, &mut cache),
            Err(crate::error::Stop::Error(CheckError::Limit(Limit::Steps))),
        );
    }

    #[test]
    fn immovable_copy_impl_is_rejected() {
        let mut fx = Fx::new();
        let copy_tr = fx.tr("Copy", 0, Default::default(), &[]);
        fx.lang(LangItem::Copy, copy_tr);
        let u64_t = fx.ty(PNode::Uint(UintTy::U64));
        let unit_t = fx.unit();
        let doc_k = fx.strukt("BadCopyDoc", 0, &[("val", u64_t)]);
        fx.set_attrs(doc_k, TypeAttrs(TypeAttrs::IMMOVABLE));
        let doc_t = fx.ty(PNode::Adt(doc_k, List::EMPTY));
        fx.imp("copy_bad_doc", 0, doc_t, Some((copy_tr, &[])), &[], Default::default());
        let f = fx.func("use_bad_copy", 0, &[], unit_t, Default::default());
        fx.finish();

        let mut b = Bb::new();
        let one = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
        let ctor = b.struct_lit(&["BadCopyDoc"], &[("val", one)], None);
        let x = b.bind("x");
        let s1 = b.let_(x, None, ctor);
        let x_use = b.local(x);
        let y = b.bind("y");
        let s2 = b.let_(y, None, x_use);
        let root = b.block(&[s1, s2], None);
        let diags = check_diags(&fx, &b.view(f, root));
        assert!(
            diags.contains(&DiagCode::ImmovableMove),
            "positive `Copy` impl on immovable type must fail with ImmovableMove, got: {diags:?}"
        );
    }
}
