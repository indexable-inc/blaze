//! Mutable places: an overloaded dereference that a place used mutably goes through calls
//! `DerefMut::deref_mut`, not `Deref::deref`, and an overloaded index `IndexMut::index_mut`,
//! not `Index::index`: one rule for which of each pair a place takes.
//!
//! Follows rustc_hir_typeck/src/place_op.rs (`convert_place_derefs_to_mutable`, called there
//! from method confirmation, assignment, `&mut` and `ref mut` bindings); here it is one pass
//! after the walk (rules/fallback.rs `end_sequence`), before every obligation is selected, so
//! the `DerefMut` goals it registers are proven with the rest.
//!
//! The rule. The Reference, "Operator expressions", "The dereference operator": "On non-pointer
//! types `*x` is equivalent to `*std::ops::Deref::deref(&x)` in an immutable place expression
//! context and `*std::ops::DerefMut::deref_mut(&mut x)` in a mutable place expression context."
//! "Place expressions and value expressions", "Mutability": "For a place expression to be
//! assigned to, mutably borrowed, implicitly mutably borrowed, or bound to a pattern containing
//! `ref mut`, it must be mutable. We call these mutable place expressions." The pinned library
//! (core/src/ops/deref.rs, "Mutable deref coercion"): "If `T` implements `DerefMut<Target =
//! U>`, and `v` is a value of type `T`, then: In mutable contexts, `*v` (where `T` is neither a
//! reference nor a raw pointer) is equivalent to `*DerefMut::deref_mut(&mut v)`."
//!
//! The mutable roots: an expression with a recorded `&mut` (or `&raw mut`) borrow adjustment
//! (a method receiver's autoref, a reborrowing coercion); the operand of `&mut` and `&raw
//! mut`; the left of `=` and of a compound assignment (each place of a destructuring one); the
//! scrutinee of a `let`, `let` condition or `match` whose pattern holds an explicit `ref mut`
//! binding (rustc's `contains_explicit_ref_binding`). From each root the place chain is
//! followed down through parentheses, fields, indexing and `*`; every overloaded dereference
//! recorded on an expression of the chain (an autoderef step, or an explicit `*x`, which the
//! check records on `x`) becomes `DerefMut` when the type it dereferences may implement
//! `DerefMut`, and that goal is registered. Where it does not (an `Rc`), the dereference stays
//! `Deref::deref`, as rustc's `try_mutable_overloaded_place_op` finds no method there: the
//! program writes through a shared reference, which the borrow check refuses (E0596), and the
//! code builder refuses by name meanwhile (blaze-build walk.rs `deref_call`). A world with no
//! `DerefMut` lang item has no type implementing it: the same.
//!
//! IndexMut. The same rule for an index: the Reference, "Array and slice indexing
//! expressions": "For other types an index expression a[b] is equivalent to
//! *std::ops::Index::index(&a, b), or *std::ops::IndexMut::index_mut(&mut a, b) in a mutable
//! place expression context." The walk types every index with `Index` (rules/field.rs
//! `expr_index`); here each overloaded index on a mutable place's chain (its base after its
//! adjustments not an array or slice indexed by `usize`) asks `Self: IndexMut<Idx>` at the
//! types the walk chose, and where it may hold registers it and lists the expression in
//! `Checked::index_mut`, which the builder reads (blaze-build walk/index.rs). Where it cannot
//! hold, the program writes or uniquely borrows through `Index::index`'s shared reference:
//! E0596 (rustc's borrow check: "cannot borrow data in an index of `T` as mutable"), except
//! below a raw pointer's dereference (`*v[0] = x` with `v[0]: *mut T`), where the index's place
//! is only read for the pointer even when `IndexMut` exists. The derefs of a directly indexed base are
//! upgraded too: `b[0] = 2` through a `DerefMut` wrapper records `*DerefMut` on `b`.
//!
//! Linear in the body: each expression joins a mutable chain at most once, and the
//! adjustments are scanned once. No recursion: work lists.

use blaze_own::cap::Vec;

use crate::body::{Expr, Pat, Stmt, UnOp};
use crate::columns::AdjustKind;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, LangItem, Mutbl, PatId, UintTy};
use crate::machine::Machine;
use crate::ty::{Cause, Goal, Ty, TyView, TypeCtx};
use crate::world::World;

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Proofs may write their own mutable bindings. A reference stored in
    /// such a binding can still point into runtime memory, so its pointee
    /// (including through implicit deref) is not covered by this proof.
    pub(super) fn logical_mutation_allowed(&self, expr: Expr) -> Result<bool, Stop> {
        let (Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. }
            | Expr::Ref { operand: lhs, .. } | Expr::RawRef { operand: lhs, .. }
            | Expr::OutRef { operand: lhs }) = expr else {
            return Ok(false);
        };
        let Expr::Local(p) = self.body.expr(self.unparen(lhs)?)? else {
            return Ok(false);
        };
        Ok(self.ghost_binding(p) && matches!(self.body.pat(p)?, Pat::Bind { ann, .. } if ann.mutable))
    }

    /// Upgrades every overloaded dereference a mutable place goes through to `DerefMut` (the
    /// module doc).
    pub(crate) fn mut_places(&mut self) -> Result<(), Stop> {
        let shared_deref = AdjustKind::Deref { overloaded: Some(Mutbl::Not) };
        let any_deref = self.adjust.column::<1>().contains(&shared_deref);
        let any_index = self.expr_buckets.has(crate::expr_buckets::ExprArchetype::Index);
        if !any_deref && !any_index {
            return Ok(());
        }
        let n = self.body.exprs.len();
        let mut mutable = crate::scratch_vec::<bool>(self.alloc);
        with alloc = self.alloc { mutable.try_resize(n, false) }.map_err(table_alloc)?;
        let mut roots = crate::scratch_vec::<ExprId>(self.alloc);
        self.mutable_roots(&mut roots)?;
        while let Some(root) = roots.pop() {
            self.body.expr(root)?;
            // A rejected logical write must never upgrade the runtime borrow.
            if self.expr_mode(root) != blaze_zir::FnMode::Exec {
                continue;
            }
            let mut x = root;
            loop {
                let node = self.body.expr(x)?;
                let Some(slot) = mutable.get_mut(x.ix()) else {
                    return Err(Stop::Error(CheckError::Malformed(Malformed::Expr(x))));
                };
                if *slot {
                    break;
                }
                *slot = true;
                if let Expr::Paren(base) | Expr::Field { base, .. } | Expr::TupleField { base, .. }
                    | Expr::Index { base, .. } = node
                {
                    x = base;
                } else if let Expr::Unary { op: UnOp::Deref, operand } = node {
                    // `*p` of a raw pointer: the place below is only read for the pointer.
                    let op_ty = self.checked_expr_ty(operand)?;
                    let t = self.try_structurally_resolve(op_ty)?;
                    if matches!(self.view(t), TyView::Ptr(..)) {
                        break;
                    }
                    x = operand;
                } else {
                    break;
                }
            }
        }
        let mut adjusted = crate::scratch_vec::<Option<Ty>>(self.alloc);
        with alloc = self.alloc { adjusted.try_resize(n, None) }.map_err(table_alloc)?;
        self.mut_derefs(&mutable, &mut adjusted)?;
        if any_index {
            self.mut_indexes(&mutable, &adjusted)?;
        }
        Ok(())
    }

    /// The overloaded dereferences of the mutable places become `DerefMut` (the module doc).
    /// Gives each expression's type after its adjustments, when it has any.
    fn mut_derefs(&mut self, mutable: &[bool], last: &mut [Option<Ty>]) -> Result<(), Stop> {
        let shared_deref = AdjustKind::Deref { overloaded: Some(Mutbl::Not) };
        // Each expression's adjustments, in order: the type an adjustment starts from is the
        // expression's own for its first, else the one the adjustment before it made.
        // The `DerefMut` lang item, read only when a mutable place meets an overloaded deref.
        let mut deref_mut: Option<Option<ItemKey>> = None;
        for i in 0..self.adjust.len() {
            let (&e, &kind, &target) = self.adjust.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            let Some(prev) = last.get_mut(e.ix()) else {
                return Err(Stop::Error(CheckError::Malformed(Malformed::Expr(e))));
            };
            let source = match *prev {
                Some(t) => t,
                None => self.checked_expr_ty(e)?,
            };
            *prev = Some(target);
            if kind != shared_deref || !*mutable.get(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? {
                continue;
            }
            let tr = match deref_mut {
                Some(known) => known,
                None => {
                    let got = self.lang(LangItem::DerefMut)?;
                    deref_mut = Some(got);
                    got
                }
            };
            let Some(tr) = tr else {
                continue;
            };
            let source = self.try_structurally_resolve(source)?;
            let args = self.mk_list(&[source])?;
            if self.ty.may_hold(Goal::Trait { trait_: tr, args }, &mut self.reads)? {
                self.register_trait(tr, args, Cause::Expr(e))?;
                self.adjust.set_kind(i, AdjustKind::Deref { overloaded: Some(Mutbl::Mut) });
            }
        }
        Ok(())
    }

    /// Each overloaded index that is a mutable place calls `IndexMut::index_mut` where `Self:
    /// IndexMut<Idx>` may hold (that goal registered, the expression listed in `index_mut`);
    /// where it does not, emit E0596.
    fn mut_indexes(&mut self, mutable: &[bool], adjusted: &[Option<Ty>]) -> Result<(), Stop> {
        let body = self.body;
        // The `IndexMut` lang item, read only when a mutable place meets an overloaded index.
        let mut index_mut: Option<Option<ItemKey>> = None;
        for (ix, &node) in body.exprs.iter().enumerate() {
            let Expr::Index { base, index } = node else { continue };
            let e = ExprId(crate::table_index(ix)?);
            if !*mutable.get(ix).ok_or(CheckError::Malformed(Malformed::Expr(e)))? {
                continue;
            }
            let operand_ty = |id: ExprId| match adjusted.get(id.ix()) {
                Some(Some(ty)) => Ok(*ty),
                Some(None) => self.checked_expr_ty(id),
                None => Err(CheckError::Malformed(Malformed::Expr(id))),
            };
            let self_ty = operand_ty(base)?;
            let idx_ty = operand_ty(index)?;
            let self_ty = self.try_structurally_resolve(self_ty)?;
            let idx_ty = self.try_structurally_resolve(idx_ty)?;
            if self.is_err(self_ty) || self.is_err(idx_ty) {
                continue;
            }
            // The builtin element (rules/field.rs `builtin_index`, which made an integer
            // variable index `usize`): no method.
            let builtin = matches!(self.view(self_ty), TyView::Array(..) | TyView::Slice(_))
                && matches!(self.view(idx_ty), TyView::Uint(UintTy::Usize));
            if builtin {
                continue;
            }
            let tr = match index_mut {
                Some(known) => known,
                None => {
                    let got = self.lang(LangItem::IndexMut)?;
                    index_mut = Some(got);
                    got
                }
            };
            let Some(tr) = tr else {
                self.missing_lang(LangItem::IndexMut, At::Expr(e));
                continue;
            };
            let args = self.mk_list(&[self_ty, idx_ty])?;
            if self.ty.may_hold(Goal::Trait { trait_: tr, args }, &mut self.reads)? {
                self.register_trait(tr, args, Cause::Expr(e))?;
                self.index_mut.try_push(e).map_err(|r| table_alloc(r.why))?;
            } else {
                self.diag(DiagCode::IndexNotMut, At::Expr(e), About::found(self_ty));
            }
        }
        Ok(())
    }

    /// The expressions used as mutable places (the module doc's roots), into `roots`.
    pub(crate) fn mutable_roots(&mut self, roots: &mut Vec<ExprId>) -> Result<(), Stop> {
        let body = self.body;
        let (es, ks) = (self.adjust.column::<0>(), self.adjust.column::<1>());
        for (&expr, &kind) in es.iter().zip(ks.iter()) {
            if matches!(kind, AdjustKind::Borrow { mutbl: Mutbl::Mut, .. }) {
                with alloc = self.alloc { roots.try_push(expr) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        let mut lhs = crate::scratch_vec::<ExprId>(self.alloc);
        let mut pats = crate::scratch_vec::<PatId>(self.alloc);
        for &node in body.exprs {
            if let Expr::Ref { mutbl: Mutbl::Mut, operand } | Expr::RawRef { mutbl: Mutbl::Mut, operand }
                | Expr::OutRef { operand } = node
            {
                with alloc = self.alloc { roots.try_push(operand) }.map_err(|r| table_alloc(r.why))?;
            } else if let Expr::Assign { lhs: l, .. } | Expr::AssignOp { lhs: l, .. } = node {
                with alloc = self.alloc { lhs.try_push(l) }.map_err(|r| table_alloc(r.why))?;
            } else if let Expr::Asm { operands, .. } = node {
                for operand in body.asm_operand_list(operands)? {
                    if operand.kind.is_output() {
                        with alloc = self.alloc { roots.try_push(operand.out_expr.unwrap_or(operand.expr)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            } else if let Expr::Let { pat, init } = node {
                if self.binds_ref_mut(pat, &mut pats)? {
                    with alloc = self.alloc { roots.try_push(init) }.map_err(|r| table_alloc(r.why))?;
                }
            } else if let Expr::Match { scrutinee, arms } = node {
                for arm in body.arm_list(arms)? {
                    if self.binds_ref_mut(arm.pat, &mut pats)? {
                        with alloc = self.alloc { roots.try_push(scrutinee) }.map_err(|r| table_alloc(r.why))?;
                        break;
                    }
                }
            }
        }
        for &stmt in body.stmts {
            if let Stmt::Let { pat, init: Some(init), .. } = stmt {
                if self.binds_ref_mut(pat, &mut pats)? {
                    with alloc = self.alloc { roots.try_push(init) }.map_err(|r| table_alloc(r.why))?;
                }
            }
        }
        // The left of an assignment: a place, or a destructuring one's places (the Reference,
        // "Destructuring assignments": tuples, slices, tuple structs, structs, `_`).
        // A shared or cyclic destructuring graph must not expand the same place twice.
        let mut visited = blaze_hash::HashSet::new_in(self.alloc);
        while let Some(l) = lhs.pop() {
            if !visited.insert(l) {
                continue;
            }
            let node = body.expr(l)?;
            if let Expr::Paren(inner) = node {
                with alloc = self.alloc { lhs.try_push(inner) }.map_err(|r| table_alloc(r.why))?;
            } else if let Expr::Tuple { elems } | Expr::Array { elems } = node {
                with alloc = self.alloc { lhs.try_extend_from_slice(body.expr_list(elems)?) }.map_err(table_alloc)?;
            } else if let Expr::Call { args, .. } = node {
                with alloc = self.alloc { lhs.try_extend_from_slice(body.expr_list(args)?) }.map_err(table_alloc)?;
            } else if let Expr::Struct { fields, .. } | Expr::Record { fields, .. } = node {
                for fi in body.field_init_list(fields)? {
                    with alloc = self.alloc { lhs.try_push(fi.expr) }.map_err(|r| table_alloc(r.why))?;
                }
            } else if !matches!(node, Expr::Underscore) {
                with alloc = self.alloc { roots.try_push(l) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// Whether pattern `p` holds an explicit `ref mut` binding anywhere (rustc's
    /// `contains_explicit_ref_binding` giving `Mut`). `work` is scratch.
    pub(crate) fn binds_ref_mut(&self, p: PatId, work: &mut Vec<PatId>) -> Result<bool, Stop> {
        let body = self.body;
        work.clear();
        with alloc = self.alloc { work.try_push(p) }.map_err(|r| table_alloc(r.why))?;
        let mut remaining = body.pats.len();
        while let Some(p) = work.pop() {
            if remaining == 0 || work.len() >= remaining {
                return Err(CheckError::Limit(crate::error::Limit::Steps).into());
            }
            remaining -= 1;
            match body.pat(p)? {
                Pat::Bind { ann, sub, .. } => {
                    if ann.by_ref == Some(Mutbl::Mut) {
                        return Ok(true);
                    }
                    if let Some(s) = sub {
                        with alloc = self.alloc { work.try_push(s) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } => {
                    with alloc = self.alloc { work.try_extend_from_slice(body.pat_list(elems)?) }.map_err(table_alloc)?
                }
                Pat::Or { alts } => with alloc = self.alloc { work.try_extend_from_slice(body.pat_list(alts)?) }.map_err(table_alloc)?,
                Pat::Ref { inner, .. } => with alloc = self.alloc { work.try_push(inner) }.map_err(|r| table_alloc(r.why))?,
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    for fp in body.field_pat_list(fields)? {
                        with alloc = self.alloc { work.try_push(fp.pat) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
            }
        }
        Ok(false)
    }
}
