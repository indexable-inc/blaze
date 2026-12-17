//! Constant promotion (ASYNC.md D-A10, P10): which shared borrows of a fn body are borrows of a
//! `'static` slot rather than of a frame temporary.
//!
//! The Reference, "Destructors", "Constant promotion": "Promotion of a value expression to a
//! `'static` slot occurs when the expression could be written in a constant and borrowed, and
//! that borrow could be dereferenced where the expression was originally written, without
//! changing the runtime behavior. That is, the promoted expression can be evaluated at
//! compile-time and the resulting value does not contain interior mutability or destructors
//! (these properties are determined based on the value where possible, e.g. `&None` always has
//! the type `&'static Option<_>`, as it contains nothing disallowed)."
//!
//! The library leans on it: core/src/task/wake.rs marks `RawWakerVTable::new`
//! `#[rustc_promotable]`, and tokio's `fn waker_vtable<W: Wake>() -> &'static RawWakerVTable {
//! &RawWakerVTable::new(clone_arc_raw::<W>, ..) }` returns such a borrow. Without promotion the
//! borrow points into the returning fn's frame: a dangling vtable, silently wrong code.
//!
//! The rule as decided here, after the walk (the expression tree and the solver are the
//! checker's): an `Expr::Ref { mutbl: Not, operand }` (or a leading shared autoref or leading
//! shared overloaded `Deref` adjustment on an expression, e.g. `Fork::B.boxed()` or `&*CONST`)
//! is listed in `Checked::promoted` when
//! - its operand is promotable: a literal; a path to a `const`, a fn item or a unit or tuple
//!   ctor; an inline `const { .. }` block or `offset_of!(..)` expression; a tuple, array,
//!   structural record or struct literal (no `..base`) of promotable operands; a call of a
//!   fn item whose attributes carry `#[rustc_promotable]` ([`TypeAttrs::PROMOTABLE`]), or of a
//!   tuple ctor, with promotable arguments; a direct field or tuple-field projection of a
//!   promotable non-union `Freeze`-and-no-drop base (no `Deref` adjustment, e.g. hashbrown's
//!   `&ALIGNED_BYTES.bytes`); parentheses around one of these;
//! - and the operand's type is `Freeze` with no drop glue, decided structurally where the type
//!   says so (scalars, `&T`, raw and fn pointers, fn items, tuples and arrays of such) and by
//!   the lang `freeze` trait (a proven auto trait: core/src/marker.rs `pub unsafe auto
//!   trait Freeze {}`, `impl<T: PointeeSized> !Freeze for UnsafeCell<T> {}`) and the ADT's
//!   fields for an ADT.
//!
//! Mutable borrows (`&mut operand`) and mutable autorefs (`operand.iter_mut()`) are listed only
//! when the operand is a promotable zero-length array `[T; 0]` (e.g. `&mut []`, `[].iter_mut()`,
//! `[0u8; 0].iter_mut()`), which has zero size, no interior mutability, and no drop glue.
//!
//! "Where possible" is narrowed, never widened: a type this rule cannot decide (a parameter, a
//! projection, an opaque, a closure, a future, a trait object, a variable) is not listed, and
//! nor is an ADT when the world has no `freeze` lang item. A borrow not listed is a frame
//! temporary, as before this rule. A borrow inside an inline `const { .. }` is never listed:
//! the block is consteval's and its borrows are part of its value.

use blaze_own::blaze_int::idx;
use blaze_hash::cap::Map;
use crate::zir::Guarded;

use crate::body::Expr;
use crate::columns::AdjustKind;
use crate::diag::At;
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, LangItem, Mutbl, PatId};
use crate::machine::{Lower, Machine};
use crate::rules::{AdtMarker, HeaderPolicy, has_adt_marker};
use crate::ty::{Cause, Goal, Ty, TyView, TypeCtx};
use crate::world::{AdtKind, CtorKind, Def, TypeAttrs, World};

/// What a promotable call expression calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PromotableCallee {
    /// A tuple struct or enum tuple-variant constructor (`Def::Ctor { kind: CtorKind::Tuple }`).
    TupleCtor(ItemKey),
    /// A fn item carrying `#[rustc_promotable]` (`TypeAttrs::PROMOTABLE`).
    PromotableFn,
    /// Not a promotable callee.
    No,
}

/// Bound the three dense per-expression tables and the pending expression queue.
const MOST_PROMOTION_EXPRS: usize = 1 << 20;

/// The most types one `Freeze`-and-no-drop decision visits.
const MOST_TYPE_STEPS: usize = 1 << 14;

/// Per-expression bit flags precomputed once for [`Machine::analyze_promotions`].
const FLAG_HAS_DEREF: u8 = 1;
const FLAG_HAS_CAPTURE: u8 = 1 << 1;

/// Precomputed per-body indices and memoization tables for [`Machine::analyze_promotions`].
///
/// Replaces `O(E_promo · |defs|)` linear scans over `self.defs` / `self.captures` with `O(1)`
/// `ExprId`-indexed lookups and memoizes `freeze_without_drop` and ADT `Drop`/`!Freeze` queries
/// across repeated types within the body. Lang items are cached lazily so bodies with no
/// promotion candidates record the exact same reads as before.
struct PromoteCtx<'s, 'a> {
    first_adjust: &'s mut [Option<AdjustKind>],
    expr_flags: &'s mut [u8],
    expr_def: &'s mut [Option<Def>],
    freeze_memo: Guarded<'a, Map<Ty, bool>>,
    adt_drop: Guarded<'a, Map<ItemKey, bool>>,
    adt_neg_freeze: Guarded<'a, Map<ItemKey, bool>>,
    freeze: Option<Option<ItemKey>>,
    manually_drop: Option<Option<ItemKey>>,
    drop_trait: Option<Option<ItemKey>>,
}

impl PromoteCtx<'_, '_> {
    #[inline]
    fn def_of(&self, x: ExprId) -> Option<Def> {
        self.expr_def.get(x.ix()).copied().flatten()
    }

    #[inline]
    fn has_deref(&self, x: ExprId) -> bool {
        self.expr_flags.get(x.ix()).copied().unwrap_or(0) & FLAG_HAS_DEREF != 0
    }

    #[inline]
    fn has_capture(&self, x: ExprId) -> bool {
        self.expr_flags.get(x.ix()).copied().unwrap_or(0) & FLAG_HAS_CAPTURE != 0
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Lists every promoted borrow of the body in `self.promoted`, sorted by expression (the
    /// module doc). Called in the end sequence after `analyze_futures`, when every type the
    /// rule reads is as resolved as the walk makes it.
    pub(crate) fn analyze_promotions(&mut self) -> Result<(), Stop> {
        self.promoted.clear();
        let expr_count = self.body.exprs.len();
        if expr_count > MOST_PROMOTION_EXPRS {
            return Err(CheckError::Limit(Limit::Table).into());
        }
        let bound = expr_count.saturating_add(self.body.pats.len())
            .saturating_add(self.body.stmts.len()).saturating_add(1);
        // Precompute each expression's first adjustment, deref/capture flags, and last recorded
        // def in O(exprs + adjusts + defs + captures): a leading shared non-raw autoref
        // (`AdjustKind::Borrow { mutbl: Mutbl::Not, raw: false, .. }` with no leading derefs, e.g.
        // `EthereumHardfork::Frontier.boxed()` or `[1, 2, 3].as_slice()`) borrows the expression's
        // own rvalue, and is promoted by the same rule as `&operand`.
        let mut first_adjust = crate::scratch_vec::<Option<AdjustKind>>(self.alloc);
        let mut expr_flags = crate::scratch_vec::<u8>(self.alloc);
        let mut expr_def = crate::scratch_vec::<Option<Def>>(self.alloc);
        with alloc = self.alloc {
            first_adjust.try_resize(expr_count, None).map_err(table_alloc)?;
            expr_flags.try_resize(expr_count, 0).map_err(table_alloc)?;
            expr_def.try_resize(expr_count, None).map_err(table_alloc)?;
        }
        let mut ctx = PromoteCtx {
            first_adjust: &mut first_adjust,
            expr_flags: &mut expr_flags,
            expr_def: &mut expr_def,
            freeze_memo: Guarded::new(Map::new(), self.alloc),
            adt_drop: Guarded::new(Map::new(), self.alloc),
            adt_neg_freeze: Guarded::new(Map::new(), self.alloc),
            freeze: None,
            manually_drop: None,
            drop_trait: None,
        };
        for (&e, &k) in self.adjust.column::<0>().iter().zip(self.adjust.column::<1>().iter()) {
            if let Some(slot) = ctx.first_adjust.get_mut(e.ix()) {
                if slot.is_none() {
                    *slot = Some(k);
                }
            }
            if matches!(k, AdjustKind::Deref { .. }) {
                if let Some(slot) = ctx.expr_flags.get_mut(e.ix()) {
                    *slot |= FLAG_HAS_DEREF;
                }
            }
        }
        for &(at, def) in self.defs.iter() {
            if let At::Expr(e) = at {
                if let Some(slot) = ctx.expr_def.get_mut(e.ix()) {
                    *slot = Some(def);
                }
            }
        }
        for &(c, _, _) in self.captures.iter() {
            if let Some(slot) = ctx.expr_flags.get_mut(c.ix()) {
                *slot |= FLAG_HAS_CAPTURE;
            }
        }
        let owned_box = self.lang(LangItem::OwnedBox)?;
        // The whole tree from the root, each expression with whether it is under a const block.
        let mut work = crate::scratch_vec::<(ExprId, bool)>(self.alloc);
        let mut kids = crate::scratch_vec::<ExprId>(self.alloc);
        let mut pats = crate::scratch_vec::<PatId>(self.alloc);
        let mut found = crate::scratch_vec::<ExprId>(self.alloc);
        with alloc = self.alloc { work.try_push((self.body.root, false)) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0usize;
        while let Some((x, in_const)) = work.pop() {
            steps += 1;
            if steps > bound {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let node = self.body.expr(x)?;
            let under = in_const || matches!(node, Expr::ConstBlock { .. });
            if !in_const {
                match node {
                    Expr::Ref { mutbl: Mutbl::Not, operand } => {
                        if self.promotable_value(operand, &mut ctx)? {
                            with alloc = self.alloc { found.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                        } else {
                            let inner = self.unparen(operand)?;
                            if let Expr::Index { base, .. } = self.body.expr(inner)? {
                                if self.promotable_index_base(inner, base, &mut ctx)? {
                                    with alloc = self.alloc { found.try_push(inner) }.map_err(|r| table_alloc(r.why))?;
                                }
                            }
                        }
                    }
                    Expr::Ref { mutbl: Mutbl::Mut, operand } => {
                        if self.promotable_mut_empty_array(operand, &mut ctx)? {
                            with alloc = self.alloc { found.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                        } else {
                            let inner = self.unparen(operand)?;
                            if let Expr::Index { base, .. } = self.body.expr(inner)? {
                                if self.promotable_mut_empty_array(base, &mut ctx)? {
                                    with alloc = self.alloc { found.try_push(inner) }.map_err(|r| table_alloc(r.why))?;
                                }
                            }
                        }
                    }
                    Expr::Index { base, .. } => match ctx.first_adjust.get(x.ix()).copied().flatten() {
                        Some(AdjustKind::Borrow { mutbl: Mutbl::Not, raw: false, .. })
                            if self.promotable_index_base(x, base, &mut ctx)? =>
                        {
                            with alloc = self.alloc { found.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                        }
                        Some(AdjustKind::Borrow { mutbl: Mutbl::Mut, raw: false, .. })
                            if self.promotable_mut_empty_array(base, &mut ctx)? =>
                        {
                            with alloc = self.alloc { found.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                        }
                        None | Some(AdjustKind::Borrow { .. } | AdjustKind::Deref { .. }
                            | AdjustKind::NeverToAny | AdjustKind::ReifyFnPointer
                                | AdjustKind::ClosureFnPointer | AdjustKind::UnsafeFnPointer
                                | AdjustKind::MutToConstPointer | AdjustKind::Unsize
                                | AdjustKind::UnionInject { .. } | AdjustKind::UnionWiden
                                | AdjustKind::RecordProject | AdjustKind::UniformityWiden) => {}
                    },
                    Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                    | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
                    | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
                    | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Field { .. }
                    | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. }
                    | Expr::AssignOp { .. } | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. }
                    | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. } | Expr::Closure { .. }
                    | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                    | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                    | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => match ctx.first_adjust.get(x.ix()).copied().flatten() {
                        Some(AdjustKind::Borrow { mutbl: Mutbl::Not, raw: false, .. }) => {
                            if self.expr_ty.get(x.ix()).is_some() && self.promotable_value(x, &mut ctx)? {
                                with alloc = self.alloc { found.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        Some(AdjustKind::Borrow { mutbl: Mutbl::Mut, raw: false, .. }) => {
                            if self.promotable_mut_empty_array(x, &mut ctx)? {
                                with alloc = self.alloc { found.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        Some(AdjustKind::Deref { overloaded: Some(Mutbl::Not) }) => {
                            if let Some(&ty) = self.expr_ty.get(x.ix()) {
                                let t = self.ty.resolve(ty)?;
                                let is_box = matches!(self.view(t), TyView::Adt(k, _) if owned_box == Some(k));
                                if !is_box && self.promotable_value(x, &mut ctx)? {
                                    with alloc = self.alloc { found.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                                }
                            }
                        }
                        None | Some(AdjustKind::Borrow { raw: true, .. }
                            | AdjustKind::Deref { overloaded: None | Some(Mutbl::Mut) }
                            | AdjustKind::NeverToAny | AdjustKind::ReifyFnPointer
                                | AdjustKind::ClosureFnPointer | AdjustKind::UnsafeFnPointer
                                | AdjustKind::MutToConstPointer | AdjustKind::Unsize
                                | AdjustKind::UnionInject { .. } | AdjustKind::UnionWiden
                                | AdjustKind::RecordProject | AdjustKind::UniformityWiden) => {}
                    },
                }
            }
            kids.clear();
            pats.clear();
            self.expr_children(x, &mut kids, &mut pats)?;
            if kids.len().saturating_add(work.len()) > bound.saturating_sub(steps).min(MOST_PROMOTION_EXPRS) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            for &k in kids.iter() {
                with alloc = self.alloc { work.try_push((k, under)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        found.sort_unstable_by_key(|e| e.0);
        found.dedup();
        self.promoted.try_extend_from_slice(&found).map_err(table_alloc)?;
        Ok(())
    }

    fn promote_lang_items(&mut self, ctx: &mut PromoteCtx<'_, 'a>) -> Result<(Option<ItemKey>, Option<ItemKey>, Option<ItemKey>), Stop> {
        let freeze = match ctx.freeze {
            Some(v) => v,
            None => {
                let v = self.lang(LangItem::Freeze)?;
                ctx.freeze = Some(v);
                v
            }
        };
        let manually_drop = match ctx.manually_drop {
            Some(v) => v,
            None => {
                let v = self.lang(LangItem::ManuallyDrop)?;
                ctx.manually_drop = Some(v);
                v
            }
        };
        let drop_trait = match ctx.drop_trait {
            Some(v) => v,
            None => {
                let v = self.lang(LangItem::Drop)?;
                ctx.drop_trait = Some(v);
                v
            }
        };
        Ok((freeze, manually_drop, drop_trait))
    }

    /// Whether shared index `idx_expr` (`&base[idx]` or shared autoref `base[idx].m()`) has a
    /// promotable rvalue `base` whose value can live in a `'static` slot (e.g. `&[("/b", B)][..]`).
    fn promotable_index_base(
        &mut self,
        idx_expr: ExprId,
        base: ExprId,
        ctx: &mut PromoteCtx<'_, 'a>,
    ) -> Result<bool, Stop> {
        if self.index_mut.contains(&idx_expr) {
            return Ok(false);
        }
        if matches!(
            ctx.first_adjust.get(idx_expr.ix()).copied().flatten(),
            Some(AdjustKind::Borrow { mutbl: Mutbl::Mut, .. })
        ) {
            return Ok(false);
        }
        let Some(&bt) = self.expr_ty.get(base.ix()) else {
            return Ok(false);
        };
        let bt = self.ty.resolve(bt)?;
        if matches!(self.view(bt), TyView::Ref(..) | TyView::Ptr(..) | TyView::Slice(_) | TyView::Str) {
            return Ok(false);
        }
        self.promotable_value(base, ctx)
    }

    /// Whether `op` is a promotable zero-length array `[T; 0]` (e.g. `&mut []`, `[].iter_mut()`,
    /// `[0u8; 0].iter_mut()`). Rust's rvalue static promotion promotes `&mut` borrows only for
    /// empty arrays, which have zero size, no interior mutability, and no drop glue.
    fn promotable_mut_empty_array(&mut self, op: ExprId, ctx: &mut PromoteCtx<'_, 'a>) -> Result<bool, Stop> {
        let Some(&ty) = self.expr_ty.get(op.ix()) else {
            return Ok(false);
        };
        let t = self.ty.resolve(ty)?;
        let TyView::Array(_, len) = self.view(t) else {
            return Ok(false);
        };
        let len = self.ty.resolve(len)?;
        if !matches!(self.view(len), TyView::ConstValue { bits: 0, .. }) {
            return Ok(false);
        }
        self.promotable_value(op, ctx)
    }

    /// Whether `op` is a promotable operand whose constructed value holds no interior mutability
    /// and needs no drop (the Reference, "Constant promotion": value-based where possible, e.g.
    /// `&[CrateType::Bin]` or `&None::<String>` when another variant has `Drop` or `!Freeze`,
    /// falling back to type-based [`Self::freeze_without_drop`] for opaque subexpressions such as
    /// `const` paths, `#[rustc_promotable]` calls, field projections, and unions).
    fn promotable_value(&mut self, op: ExprId, ctx: &mut PromoteCtx<'_, 'a>) -> Result<bool, Stop> {
        let (freeze, manually_drop, drop_trait) = self.promote_lang_items(ctx)?;
        let bound = self.body.exprs.len().saturating_add(1);
        let mut work = crate::scratch_vec::<ExprId>(self.alloc);
        with alloc = self.alloc { work.try_push(op) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0usize;
        while let Some(x) = work.pop() {
            steps += 1;
            if steps > bound {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let remaining = bound.saturating_sub(steps).saturating_sub(work.len());
            match self.body.expr(x)? {
                Expr::Lit(_) => {
                    let Some(&ty) = self.expr_ty.get(x.ix()) else {
                        return Ok(false);
                    };
                    let t = self.ty.resolve(ty)?;
                    if !matches!(
                        self.view(t),
                        TyView::Bool
                            | TyView::Char
                            | TyView::Int(_)
                            | TyView::Uint(_)
                            | TyView::Float(_)
                            | TyView::Str
                            | TyView::Ref(Mutbl::Not, _)
                    ) {
                        return Ok(false);
                    }
                }
                Expr::Paren(i) | Expr::Ref { mutbl: Mutbl::Not, operand: i } => with alloc = self.alloc { work.try_push(i) }.map_err(|r| table_alloc(r.why))?,
                Expr::Path(_) => match ctx.def_of(x) {
                    Some(Def::Fn(_)) | Some(Def::Ctor { kind: CtorKind::Tuple, .. }) => {}
                    Some(Def::Const(_)) => {
                        let Some(&ty) = self.expr_ty.get(x.ix()) else {
                            return Ok(false);
                        };
                        if !self.freeze_without_drop(ty, ctx)? {
                            return Ok(false);
                        }
                    }
                    Some(Def::Ctor { adt: k, kind: CtorKind::Unit, .. }) => {
                        let Some(freeze_tr) = freeze else {
                            return Ok(false);
                        };
                        let Some(&ty) = self.expr_ty.get(x.ix()) else {
                            return Ok(false);
                        };
                        let t = self.ty.resolve(ty)?;
                        if !matches!(self.view(t), TyView::Adt(ak, _) if ak == k) {
                            return Ok(false);
                        }
                        if self.adt_has_explicit_drop(drop_trait, manually_drop, k, ctx)?
                            || self.adt_has_negative_freeze(freeze_tr, k, ctx)?
                        {
                            return Ok(false);
                        }
                    }
                    None | Some(Def::Ctor { kind: CtorKind::Braces, .. }
                        | Def::Static(..) | Def::Adt(..) | Def::Trait(..) | Def::TyParam(..) | Def::Prim(..)
                        | Def::SelfTy | Def::Alias(..)) => return Ok(false),
                },
                Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                    if ctx.has_deref(base) {
                        return Ok(false);
                    }
                    let Some(&bt) = self.expr_ty.get(base.ix()) else {
                        return Ok(false);
                    };
                    let bt_res = self.ty.resolve(bt)?;
                    if let TyView::Adt(k, _) = self.view(bt_res) {
                        if self.reads.adt(k)?.map_or(true, |adt| adt.kind == AdtKind::Union) {
                            return Ok(false);
                        }
                    }
                    if !self.freeze_without_drop(bt_res, ctx)? {
                        return Ok(false);
                    }
                    with alloc = self.alloc { work.try_push(base) }.map_err(|r| table_alloc(r.why))?;
                }
                Expr::ConstBlock { .. } => {
                    // RFC 2920 / Reference "Constant promotion": an inline `const { .. }` block
                    // desugars to an anonymous `const` item with the enclosing generics in scope,
                    // so its borrow promotes whenever its type is `Freeze` with no drop glue
                    // (e.g. `memchr_n`'s `&const { ScanOps::new(f::<S, K>, ..) }`).
                    let Some(&ty) = self.expr_ty.get(x.ix()) else {
                        return Ok(false);
                    };
                    if !self.freeze_without_drop(ty, ctx)? {
                        return Ok(false);
                    }
                }
                Expr::OffsetOf { .. } => {}
                Expr::Record { fields, base: crate::body::StructBase::None }
                | Expr::Struct { fields, base: crate::body::StructBase::None, .. } => {
                    let Some(&ty) = self.expr_ty.get(x.ix()) else {
                        return Ok(false);
                    };
                    let t = self.ty.resolve(ty)?;
                    let inits = self.body.field_init_list(fields)?;
                    if inits.len() > remaining {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    if let TyView::Record(_, field_tys) = self.view(t) {
                        let n = idx(self.ty.list_len(field_tys));
                        if inits.len() < n && !self.freeze_without_drop(t, ctx)? {
                            return Ok(false);
                        }
                        for f in inits {
                            with alloc = self.alloc { work.try_push(f.expr) }.map_err(|r| table_alloc(r.why))?;
                        }
                    } else {
                        let Some(freeze_tr) = freeze else {
                            return Ok(false);
                        };
                        let TyView::Adt(k, _) = self.view(t) else {
                            return Ok(false);
                        };
                        let Some(adt) = self.reads.adt(k)? else {
                            return Ok(false);
                        };
                        match adt.kind {
                            AdtKind::Union => {
                                if !self.freeze_without_drop(t, ctx)? {
                                    return Ok(false);
                                }
                            }
                            AdtKind::Struct | AdtKind::Enum => {
                                if self.adt_has_explicit_drop(drop_trait, manually_drop, k, ctx)?
                                    || self.adt_has_negative_freeze(freeze_tr, k, ctx)?
                                {
                                    return Ok(false);
                                }
                                let variant = if adt.kind == AdtKind::Struct {
                                    0u32
                                } else {
                                    let Some(Def::Ctor { adt: ak, variant, .. }) = ctx.def_of(x) else {
                                        return Ok(false);
                                    };
                                    if ak != k {
                                        return Ok(false);
                                    }
                                    variant
                                };
                                let index = idx(variant);
                                let Some(v) = adt.variants.get(index) else {
                                    return Ok(false);
                                };
                                if inits.len() < adt.checked_fields(v)?.len() && !self.freeze_without_drop(t, ctx)? {
                                    return Ok(false);
                                }
                            }
                        }
                        for f in inits {
                            with alloc = self.alloc { work.try_push(f.expr) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
                Expr::Tuple { elems } | Expr::Array { elems } => {
                    let children = self.body.expr_list(elems)?;
                    if children.len() > remaining {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    with alloc = self.alloc { work.try_extend_from_slice(children) }.map_err(table_alloc)?;
                }
                Expr::Repeat { elem, .. } => with alloc = self.alloc { work.try_push(elem) }.map_err(|r| table_alloc(r.why))?,
                Expr::Closure { is_async: false, .. } => {
                    // A non-capturing closure is a zero-sized `Copy + Freeze + !Drop` value:
                    // `&|x| ...` (including unsizing to `&'static dyn Fn(...)`) promotes to `'static`.
                    if ctx.has_capture(x) {
                        return Ok(false);
                    }
                }
                Expr::Call { callee, args } => {
                    match self.promotable_callee(callee, ctx)? {
                        PromotableCallee::TupleCtor(k) => {
                            let Some(freeze_tr) = freeze else {
                                return Ok(false);
                            };
                            let Some(&ty) = self.expr_ty.get(x.ix()) else {
                                return Ok(false);
                            };
                            let t = self.ty.resolve(ty)?;
                            if !matches!(self.view(t), TyView::Adt(ak, _) if ak == k) {
                                return Ok(false);
                            }
                            if self.adt_has_explicit_drop(drop_trait, manually_drop, k, ctx)?
                                || self.adt_has_negative_freeze(freeze_tr, k, ctx)?
                            {
                                return Ok(false);
                            }
                        }
                        PromotableCallee::PromotableFn => {
                            let Some(&ty) = self.expr_ty.get(x.ix()) else {
                                return Ok(false);
                            };
                            if !self.freeze_without_drop(ty, ctx)? {
                                return Ok(false);
                            }
                        }
                        PromotableCallee::No => return Ok(false),
                    }
                    let children = self.body.expr_list(args)?;
                    if children.len() > remaining {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    with alloc = self.alloc { work.try_extend_from_slice(children) }.map_err(table_alloc)?;
                }
                Expr::Ref { mutbl: Mutbl::Mut, .. } | Expr::Closure { is_async: true, .. }
                | Expr::Record { base: crate::body::StructBase::Expr(_) | crate::body::StructBase::Defaults, .. }
                | Expr::Struct { base: crate::body::StructBase::Expr(_) | crate::body::StructBase::Defaults, .. }
                | Expr::Missing | Expr::Local(..) | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. }
                | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
                | Expr::Return { .. } | Expr::Become { .. } | Expr::MethodCall { .. } | Expr::Unary { .. }
                | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Cast { .. }
                | Expr::Index { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::RawRef { .. } | Expr::OutRef { .. }
                | Expr::Asm { .. } => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether `callee` is a path to a tuple ctor or to a fn item carrying
    /// `#[rustc_promotable]`.
    fn promotable_callee(&mut self, callee: ExprId, ctx: &PromoteCtx<'_, 'a>) -> Result<PromotableCallee, Stop> {
        let c = self.unparen(callee)?;
        if !matches!(self.body.expr(c)?, Expr::Path(_)) {
            return Ok(PromotableCallee::No);
        }
        if let Some(Def::Ctor { adt, kind: CtorKind::Tuple, .. }) = ctx.def_of(c) {
            return Ok(PromotableCallee::TupleCtor(adt));
        }
        let Some(&c_ty) = self.expr_ty.get(c.ix()) else {
            return Ok(PromotableCallee::No);
        };
        let t = self.ty.resolve(c_ty)?;
        let TyView::FnDef(item, _) = self.view(t) else { return Ok(PromotableCallee::No) };
        let attrs = self.reads.attrs(item)?;
        Ok(if attrs.0 & TypeAttrs::PROMOTABLE != 0 {
            PromotableCallee::PromotableFn
        } else {
            PromotableCallee::No
        })
    }

    /// Whether ADT `k` itself has an explicit `impl Drop` (E0366/E0367: a `Drop` impl applies to
    /// every instance of `k`, independent of variant or generic arguments). Conservatively returns
    /// `true` if a candidate impl header is unreadable.
    fn adt_has_explicit_drop(
        &mut self,
        drop_trait: Option<ItemKey>,
        manually_drop: Option<ItemKey>,
        k: ItemKey,
        ctx: &mut PromoteCtx<'_, 'a>,
    ) -> Result<bool, Stop> {
        if let Some(&cached) = ctx.adt_drop.get(&k) {
            return Ok(cached);
        }
        let ans = if manually_drop == Some(k) {
            false
        } else if let Some(d) = drop_trait {
            has_adt_marker(&mut self.reads, k, AdtMarker::Drop(d), HeaderPolicy::Promotion)?
        } else {
            false
        };
        let _ = with alloc = self.alloc { ctx.adt_drop.value_mut().try_insert(k, ans) }.map_err(|r| table_alloc(r.why))?;
        Ok(ans)
    }

    /// Whether ADT `k` itself has a negative (or non-positive) `impl !Freeze` (such as
    /// `UnsafeCell<T>`). Conservatively returns `true` if a candidate impl header is unreadable.
    fn adt_has_negative_freeze(
        &mut self,
        freeze: ItemKey,
        k: ItemKey,
        ctx: &mut PromoteCtx<'_, 'a>,
    ) -> Result<bool, Stop> {
        if let Some(&cached) = ctx.adt_neg_freeze.get(&k) {
            return Ok(cached);
        }
        let found = has_adt_marker(&mut self.reads, k, AdtMarker::NegativeFreeze(freeze), HeaderPolicy::Promotion)?;
        let _ = with alloc = self.alloc { ctx.adt_neg_freeze.value_mut().try_insert(k, found) }.map_err(|r| table_alloc(r.why))?;
        Ok(found)
    }

    /// Whether a value of `t` holds no interior mutability and needs no drop (the module
    /// doc). `false` for whatever this rule cannot decide. Memoized per resolved [`Ty`] across
    /// the whole body walk via post-order completion (and ancestor invalidation on `false`,
    /// since every composite node is a conjunction over its children).
    fn freeze_without_drop(&mut self, t: Ty, ctx: &mut PromoteCtx<'_, 'a>) -> Result<bool, Stop> {
        let root = self.ty.resolve(t)?;
        if let Some(&cached) = ctx.freeze_memo.get(&root) {
            return Ok(cached);
        }
        let (freeze, manually_drop, drop_trait) = self.promote_lang_items(ctx)?;
        let mut work = crate::scratch_vec::<(Ty, bool)>(self.alloc);
        let mut active = crate::scratch_vec::<Ty>(self.alloc);
        let alloc = self.alloc;
        let remember = |memo: &mut Map<Ty, bool>, ty: Ty, answer: bool| -> Result<(), CheckError> {
            let _ = with alloc = alloc { memo.try_insert(ty, answer) }.map_err(|r| table_alloc(r.why))?;
            Ok(())
        };
        let fail = |memo: &mut Map<Ty, bool>, active: &[Ty], t: Ty| -> Result<bool, Stop> {
            remember(memo, t, false)?;
            for &anc in active {
                remember(memo, anc, false)?;
            }
            Ok(false)
        };
        with alloc = self.alloc { work.try_push((root, false)) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0usize;
        while let Some((node, finished)) = work.pop() {
            // Account for every queued edge, including memo hits and completion frames.
            steps += 1;
            if steps > MOST_TYPE_STEPS {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            if finished {
                active.pop();
                remember(ctx.freeze_memo.value_mut(), node, true)?;
                continue;
            }
            let t = self.ty.resolve(node)?;
            if let Some(&cached) = ctx.freeze_memo.get(&t) {
                if !cached {
                    for &anc in active.iter() {
                        remember(ctx.freeze_memo.value_mut(), anc, false)?;
                    }
                    return Ok(false);
                }
                continue;
            }
            let remaining = MOST_TYPE_STEPS.saturating_sub(steps).saturating_sub(work.len());
            match self.view(t) {
                TyView::Bool
                | TyView::Char
                | TyView::Int(_)
                | TyView::Uint(_)
                | TyView::Float(_)
                | TyView::Str
                | TyView::Never
                | TyView::FnDef(..)
                | TyView::FnPtr(..)
                | TyView::Ptr(..)
                | TyView::Ref(Mutbl::Not, _) => {
                    remember(ctx.freeze_memo.value_mut(), t, true)?;
                }
                TyView::Tuple(l) | TyView::Record(_, l) | TyView::Union(l) => {
                    let n = self.ty.list_len(l);
                    let count = idx(n);
                    if count != 0 && count >= remaining {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    if n == 0 {
                        remember(ctx.freeze_memo.value_mut(), t, true)?;
                    } else {
                        with alloc = self.alloc { work.try_push((t, true)) }.map_err(|r| table_alloc(r.why))?;
                        with alloc = self.alloc { active.try_push(t) }.map_err(|r| table_alloc(r.why))?;
                        for i in 0..n {
                            with alloc = self.alloc { work.try_push((self.ty.list_get(l, i), false)) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
                TyView::Array(elem, _) | TyView::Slice(elem) | TyView::Pat(elem, _) => {
                    with alloc = self.alloc { work.try_push((t, true)) }.map_err(|r| table_alloc(r.why))?;
                    with alloc = self.alloc { active.try_push(t) }.map_err(|r| table_alloc(r.why))?;
                    if remaining < 2 {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    with alloc = self.alloc { work.try_push((elem, false)) }.map_err(|r| table_alloc(r.why))?;
                }
                TyView::Adt(k, args) => {
                    let Some(freeze) = freeze else { return fail(ctx.freeze_memo.value_mut(), &active, t) };
                    let one = self.mk_list(&[t])?;
                    let goal = Goal::Trait { trait_: freeze, args: one };
                    if self.ty.probe_answer(goal, &|_| false, &mut self.reads)?.0 != blaze_solve::Answer::Yes {
                        return fail(ctx.freeze_memo.value_mut(), &active, t);
                    }
                    // core/src/mem/manually_drop.rs: "`ManuallyDrop<T>` ... inhibit[s] the
                    // compiler from automatically calling `T`'s destructor".
                    if manually_drop == Some(k) {
                        remember(ctx.freeze_memo.value_mut(), t, true)?;
                        continue;
                    }
                    let Some(adt) = self.reads.adt(k)? else {
                        return fail(ctx.freeze_memo.value_mut(), &active, t);
                    };
                    if let Some(d) = drop_trait {
                        if self.ty.may_hold(Goal::Trait { trait_: d, args: one }, &mut self.reads)? {
                            return fail(ctx.freeze_memo.value_mut(), &active, t);
                        }
                    }
                    // The Reference, "Unions": "Unions have no notion of an active field ... no
                    // drop glue"; a union's fields are `Copy` or `ManuallyDrop` (an explicit
                    // `impl Drop for MyUnion` was already rejected above).
                    if adt.kind == AdtKind::Union || adt.fields.is_empty() {
                        remember(ctx.freeze_memo.value_mut(), t, true)?;
                        continue;
                    }
                    with alloc = self.alloc { work.try_push((t, true)) }.map_err(|r| table_alloc(r.why))?;
                    with alloc = self.alloc { active.try_push(t) }.map_err(|r| table_alloc(r.why))?;
                    if adt.fields.len() >= remaining {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    for f in adt.fields.iter() {
                        // Promotion inspects the field immediately. A deferred projection
                        // (e.g. T::NonZeroInner) would still be an unbound inference variable.
                        let ft = self.lower(adt.types, f.ty, Lower::NormalizedArgs(args), Cause::Body)?;
                        with alloc = self.alloc { work.try_push((ft, false)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                // `&mut T`, parameters, projections, opaques, closures, futures, trait
                // objects, variables and the error type: not decided here, so not promoted.
                TyView::Ref(Mutbl::Mut, _) | TyView::OutRef(..) | TyView::Closure(..)
                | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(..)
                | TyView::Alias { .. } | TyView::Opaque(..) | TyView::Infer(..) | TyView::Error
                | TyView::ConstValue { .. } | TyView::ConstParam(..) | TyView::ConstInfer(..)
                | TyView::Dynamic(..) | TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(..)
                | TyView::Foreign(..) => {
                    return fail(ctx.freeze_memo.value_mut(), &active, t);
                }
            }
        }
        Ok(true)
    }
}
