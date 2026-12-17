//! Casts: checked with the target as a castable expectation, then deferred past fallback.
//!
//! Follows rustc_hir_typeck/src/expr.rs (`check_expr_cast`) and cast.rs (`CastCheck::check`,
//! `try_coercion_cast`, `do_check`, `CastTy::from_ty`); Relax maps them in typeck/cast.rs.
//!
//! rustc defers every cast to `check_casts`, which runs after integer and float fallback: an
//! unsuffixed literal under `ExpectCastableToType(u8)` is `u8` already (`check_lit`'s hint),
//! and the variables left are resolved by fallback before the cast is judged. A cast is
//! first tried as a coercion (a trivial cast); then by the kinds of both sides: numeric to
//! numeric, `bool`/`char`/C-like enum to integer, `u8` to `char` (other integers are E0604),
//! pointer to pointer or address, address to pointer, fn item or pointer to pointer or address,
//! `&[T; N]` to `*const T`. A non-primitive side is E0605, anything else E0606.
//!
//! A target written with holes (`x as _`, `p as *const _`; the Reference, "Type cast
//! expressions", and "Inferred type": `_` "asks the compiler to infer the type if possible")
//! is lowered with a fresh type variable per hole, and the cast expression has that type, so
//! the body's later uses decide it (`let y = 7u8 as _; let z: u16 = y;`). When the casts are
//! judged, a side whose head is still a variable is E0282 (rustc's `structurally_resolve_type`
//! in `CastCheck::check`): a hole is never given the operand's type by the trivial cast.
//!
//! A fn item source (rustc's `do_check`, its `FnDef` case): an intrinsic has no address
//! (core/src/intrinsics/mod.rs: "The actual implementations live in the compiler."), so any
//! cast of it is E0606 (the coercion's `IntrinsicCast` becomes the cast's `IllegalCast`), a fn
//! pointer target included; a fn pointer type is no cast target past a coercion (rustc's
//! `(_, Int(CEnum) | FnPtr) => NonScalar`, E0605), so a safe `#[target_feature]` fn cast to a
//! safe fn pointer outside its features (rules/target_feature.rs) is E0605.
//!
//! Raw casts can discard metadata or reuse compatible metadata. They cannot create it.

use crate::diag::{About, At, DiagCode};
use crate::error::Stop;
use crate::ids::{ExprId, LangItem, Mutbl, Safety, UintTy};
use crate::machine::{CastCheck, Expectation, Flow, Frame, Machine, Then};
use crate::portable::PTy;
use crate::rules::target_feature::Gate;
use crate::ty::{Goal, Ty, TyView, TypeCtx};
use crate::world::{AdtKind, CtorKind, Reads, TypeAttrs, World};

/// Arena properties omit the body's where-clauses. Only a definite proof
/// permits a one-word pointer to a generic tail.
pub(super) fn proves_sized<W: World, C: TypeCtx>(
    cx: &mut C, tail: Ty, reads: &mut Reads<'_, '_, W>,
) -> Result<bool, Stop> {
    let Some(sized) = reads.lang_item(LangItem::Sized)? else { return Ok(false) };
    let args = cx.mk_list(&[tail])?;
    let goal = Goal::Trait { trait_: sized, args };
    Ok(cx.probe_answer(goal, &|_| false, reads)?.0 == blaze_solve::Answer::Yes)
}

/// rustc's `CastTy`, coarsened to what the rules need.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// An integer; `true` for `u8`.
    Int(bool),
    Float,
    /// `bool`, `char` or a C-like enum: castable to an integer only.
    IntLike,
    Char,
    Ptr(Mutbl, Ty),
    FnPtr,
    /// A reference to an array: castable to a pointer.
    RefArray(Mutbl, Ty),
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Metadata {
    Thin,
    Slice,
    Dyn(Ty),
    UnknownUnsized(Ty),
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    pub(crate) fn expr_cast(&mut self, mut f: Frame, e: ExprId, operand: ExprId, ty: PTy) -> Result<Flow, Stop> {
        if f.state == 0 {
            let to = self.lower_body_ty(ty, At::Expr(e))?;
            f.t = to;
            self.resume(f, 1)?;
            // A cast to a trait object coerces a concrete source: the target is no
            // expectation for the operand (rustc checks a cast's operand with
            // `check_expr_without_expectation`). Propagating `dyn Trait` into the
            // operand's `if`/`match` arms fails each arm against `dyn Trait` where
            // rustc unifies the arms and coerces the whole (`params![if c { 1 } else { 0 }]`).
            // For a concrete target the hint stays: `&0 as &u8` infers `0: u8`.
            let expectation = if self.dyn_cast_target(to) { Expectation::None } else { Expectation::Castable(to) };
            self.push_expr(operand, expectation, Then::Nothing)?;
            return Ok(Flow::Wait);
        }
        let from = self.ret;
        let to = f.t;
        if !self.is_err(from) && !self.is_err(to) {
            self.casts.push(CastCheck { expr: e, operand, from, to });
        }
        Ok(Flow::Done(to))
    }

    /// Whether `to` (a cast's target) is a trait object or a reference/pointer to one: the
    /// cast targets for which the operand takes no expectation (see [`Self::expr_cast`]).
    fn dyn_cast_target(&mut self, to: Ty) -> bool {
        let target = self.view(to);
        if let TyView::Ref(_, inner) | TyView::Ptr(_, inner) = target {
            return matches!(self.view(inner), TyView::Dynamic(_));
        }
        matches!(target, TyView::Dynamic(_))
    }

    /// Inline assembly can pass a raw pointer in a scalar register only with a proved thin tail.
    pub(crate) fn pointer_is_thin(&mut self, inner: Ty) -> Result<bool, Stop> {
        Ok(matches!(self.cast_metadata(inner)?, Metadata::Thin))
    }

    fn cast_metadata(&mut self, inner: Ty) -> Result<Metadata, Stop> {
        let tail = self.struct_tail(inner)?;
        if self.ty.prop_state(tail, blaze_ty::Prop::IS_SIZED) == blaze_ty::PropState::True {
            return Ok(Metadata::Thin);
        }
        let view = self.view(tail);
        if matches!(view, TyView::Foreign(_)) {
            return Ok(Metadata::Thin);
        }
        if matches!(view, TyView::Slice(_) | TyView::Str) {
            return Ok(Metadata::Slice);
        }
        if matches!(view, TyView::Dynamic(_)) {
            return Ok(Metadata::Dyn(tail));
        }
        if proves_sized(self.ty, tail, &mut self.reads)? {
            return Ok(Metadata::Thin);
        }
        Ok(Metadata::UnknownUnsized(tail))
    }

    fn cast_kind(&mut self, t: Ty) -> Result<Kind, Stop> {
        Ok(match self.view(t) {
            TyView::Int(_) => Kind::Int(false),
            TyView::Uint(u) => Kind::Int(u == UintTy::U8),
            TyView::Float(_) => Kind::Float,
            TyView::Bool => Kind::IntLike,
            TyView::Char => Kind::Char,
            TyView::Ptr(m, inner) => Kind::Ptr(m, inner),
            TyView::FnPtr(..) | TyView::FnDef(..) => Kind::FnPtr,
            TyView::Ref(m, inner) => {
                if let TyView::Array(elem, _) = self.view(inner) {
                    Kind::RefArray(m, elem)
                } else {
                    Kind::Other
                }
            }
            TyView::Adt(k, _) => match self.reads.adt(k)? {
                Some(adt)
                    if adt.kind == AdtKind::Enum
                        && !adt.variants.is_empty()
                        && adt.variants.iter().all(|v| v.ctor == CtorKind::Unit) =>
                {
                    Kind::IntLike
                }
                Some(_) | None => Kind::Other,
            },
            TyView::Str | TyView::Never | TyView::Tuple(_) | TyView::Record(..) | TyView::Union(_)
            | TyView::OutRef(_) | TyView::Array(..) | TyView::Slice(_) | TyView::Pat(..)
            | TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. }
            | TyView::Future(..) | TyView::Param(_) | TyView::Alias { .. } | TyView::Opaque(..)
            | TyView::Infer(_) | TyView::Error | TyView::ConstValue { .. } | TyView::ConstParam(_)
            | TyView::ConstInfer(_) | TyView::Dynamic(_) | TyView::ExTrait(..) | TyView::ExProj { .. }
            | TyView::ExAuto(_) | TyView::Foreign(_) => Kind::Other,
        })
    }

    /// `check_casts`: every deferred cast, in the order the walk met them.
    pub(crate) fn check_casts(&mut self) -> Result<(), Stop> {
        let mut i = 0;
        while let Some(&c) = self.casts.get(i) {
            i += 1;
            // rustc's `CastCheck::check` first `structurally_resolve_type`s both sides: a cast
            // decides its kind on known types only. A side whose head is still a type variable
            // here (after fallback: `let w = 7u8 as _;` that nothing constrains) is E0282 at
            // the cast, never settled by the trivial-cast coercion below: that coercion would
            // unify the variable with the other side, giving `_` the operand's own type
            // (`E::V as _` typed `E`, so `u32 == (E::V as _)` became `u32: PartialEq<E>`). A
            // head that is known with holes inside (`&x as *const _`) is the coercion's to
            // fill, as rustc's `try_coercion_cast` fills it.
            let from = self.structurally_resolve(c.from, At::Expr(c.operand))?;
            let to = self.structurally_resolve(c.to, At::Expr(c.expr))?;
            let from = self.ty.resolve(from)?;
            let to = self.ty.resolve(to)?;
            if self.is_err(from) || self.is_err(to) {
                continue;
            }
            // A fn item's own rules (the module doc), before the trivial cast: an intrinsic is
            // E0606 whatever the target; a gated `#[target_feature]` fn to a safe fn pointer is
            // E0605. A body with features of its own goes on to the coercion, which refuses it
            // by name (rules/reify.rs).
            if let TyView::FnDef(k, _) = self.view(from) {
                let attrs = self.reads.attrs(k)?;
                if attrs.0 & TypeAttrs::INTRINSIC != 0 {
                    self.diag(DiagCode::InvalidCast, At::Expr(c.expr), About::types(to, from));
                    continue;
                }
                if let TyView::FnPtr(_, hb) = self.view(to) {
                    if hb.safety == Safety::Safe {
                        if let Some(sig) = self.reads.fn_sig(k)? {
                            if self.feature_gate(attrs, sig.header.safety)? == Gate::Unsafe {
                                self.diag(DiagCode::NonPrimitiveCast, At::Expr(c.expr), About::types(to, from));
                                continue;
                            }
                        }
                    }
                }
            }
            // References can reborrow the whole array or unsize to a slice. Only
            // after coercion fails does an array reference cast to its element.
            // Raw arrays also carry a known length for array-to-slice unsizing.
            let check_pointer = if let (TyView::Ptr(_, src), TyView::Ptr(_, dst)) = (self.view(from), self.view(to)) {
                src != dst && !self.is_ty_var(dst)
                    && !matches!((self.view(src), self.view(dst)), (TyView::Array(..), TyView::Slice(_)))
            } else {
                false
            };
            if !check_pointer {
                if self.commit_if(|m| -> Result<Option<()>, Stop> {
                    Ok(m.coerce(Some(c.operand), from, to, false)?.then_some(()))
                })?.is_some() {
                    continue;
                }
            }
            let ok = match (self.cast_kind(from)?, self.cast_kind(to)?) {
                (Kind::Int(_) | Kind::Float, Kind::Int(_) | Kind::Float) => Ok(()),
                (Kind::IntLike | Kind::Char, Kind::Int(_)) => Ok(()),
                (Kind::Int(true), Kind::Char) => Ok(()),
                (Kind::Int(false), Kind::Char) => Err(DiagCode::CharCast),
                (Kind::FnPtr, Kind::Int(_)) => Ok(()),
                (Kind::Ptr(_, inner), Kind::Int(_)) | (Kind::Int(_) | Kind::FnPtr, Kind::Ptr(_, inner)) => {
                    self.pointer_is_thin(inner)?.then_some(()).ok_or(DiagCode::InvalidCast)
                }
                (Kind::Ptr(_, src), Kind::Ptr(_, dst)) => {
                    let target = self.cast_metadata(dst)?;
                    (target == Metadata::Thin || self.cast_metadata(src)? == target)
                        .then_some(()).ok_or(DiagCode::InvalidCast)
                }
                (Kind::RefArray(r, elem), Kind::Ptr(p, inner)) => {
                    if r == Mutbl::Not && p == Mutbl::Mut {
                        Err(DiagCode::InvalidCast)
                    } else {
                        self.commit_if(|m| -> Result<Option<()>, Stop> {
                            Ok(m.unify(elem, inner)?.then_some(()))
                        })?.ok_or(DiagCode::InvalidCast)
                    }
                }
                // A fn pointer is no cast target past a coercion.
                (Kind::Other, Kind::Other | Kind::Int(_) | Kind::IntLike | Kind::Float | Kind::Char
                    | Kind::FnPtr | Kind::Ptr(..) | Kind::RefArray(..))
                | (Kind::Int(_) | Kind::Float | Kind::IntLike | Kind::Char | Kind::Ptr(..)
                    | Kind::FnPtr | Kind::RefArray(..), Kind::Other | Kind::FnPtr) => Err(DiagCode::NonPrimitiveCast),
                (Kind::Int(_) | Kind::Float | Kind::IntLike | Kind::Char | Kind::Ptr(..)
                    | Kind::FnPtr | Kind::RefArray(..), Kind::RefArray(..) | Kind::IntLike)
                | (Kind::RefArray(..), Kind::Int(_))
                | (Kind::IntLike | Kind::Char | Kind::Ptr(..) | Kind::FnPtr | Kind::RefArray(..), Kind::Float)
                | (Kind::Float | Kind::IntLike | Kind::Char | Kind::Ptr(..) | Kind::FnPtr | Kind::RefArray(..), Kind::Char)
                | (Kind::Float | Kind::IntLike | Kind::Char, Kind::Ptr(..)) => Err(DiagCode::InvalidCast),
            };
            if let Err(code) = ok {
                self.diag(code, At::Expr(c.expr), About::types(to, from));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use core::fmt::Write;

    use super::{DiagCode, LangItem, Mutbl, PTy};
    use crate::body::Expr;
    use crate::fixture::{Bb, Fx};
    use crate::ids::{FnPtrHeader, List};
    use crate::infer::InferPlant;
    use crate::machine::Plant;
    use crate::portable::PNode;
    use crate::suite::check_body_by;

    // Give each cast its own argument. Compare diagnostic locations too, so an extra
    // rejection of a valid cast cannot cancel a missed rejection in the same body.
    fn check<const N: usize>(mut fx: Fx, cases: &[(PTy, PTy, bool); N]) {
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        let unit = fx.unit();
        let inputs = cases.map(|(src, _, _)| src);
        let owner = fx.func("casts", 4, &inputs, unit, [].into());
        fx.unsized_fn_param(owner, 1);
        fx.unsized_fn_param(owner, 2);
        fx.finish();
        let mut b = Bb::new();
        let casts: [_; N] = core::array::from_fn(|index| {
            let (_, dst, valid) = cases[index];
            let mut name = blaze_own::FixedString::<24>::new();
            crate::tests::success(write!(name, "x{index}"));
            let param = b.param(&name);
            let operand = b.local(param);
            let ty = crate::tests::success(b.t.copy_from(fx.t.view(), dst, None));
            let cast = b.e(Expr::Cast { operand, ty });
            (b.semi(cast), (!valid).then_some((DiagCode::InvalidCast, cast.0)))
        });
        let stmts = casts.map(|(stmt, _)| stmt);
        let root = b.block(&stmts, None);
        let (checked, _) = check_body_by(&fx, &b, owner, root, Plant::None, InferPlant::None, false);
        let mut got = checked.diags.iter().map(|d| (d.code, d.at.start));
        for expected in casts.into_iter().filter_map(|(_, diag)| diag) {
            assert_eq!(got.next(), Some(expected));
        }
        assert_eq!(got.next(), None);
    }

    #[test]
    fn only_thin_pointers_interconvert_with_addresses() {
        let mut fx = Fx::new();
        let addr = fx.usize();
        let byte = fx.u8();
        let thin = fx.ty(PNode::Ptr(Mutbl::Not, byte));
        let slice = fx.ty(PNode::Slice(byte));
        let wide = fx.ty(PNode::Ptr(Mutbl::Not, slice));
        let unit = fx.unit();
        let sig = fx.list(&[unit]);
        let func = fx.ty(PNode::FnPtr(sig, FnPtrHeader::RUST));
        let tail = fx.param(0);
        let wrapper = fx.strukt("Wrapper", 1, &[("tail", tail)]);
        let wrapped = fx.adt(wrapper, &[slice]);
        let wrapped_ptr = fx.ty(PNode::Ptr(Mutbl::Not, wrapped));
        check(fx, &[
            (addr, thin, true), (thin, addr, true), (func, thin, true), (func, addr, true),
            (addr, wide, false), (wide, addr, false), (func, wide, false),
            (thin, wide, false), (wide, thin, true),
            (wrapped_ptr, addr, false), (wide, wrapped_ptr, true),
        ]);
    }

    #[test]
    fn raw_casts_preserve_or_drop_metadata() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let word = fx.u16();
        let thin = fx.ty(PNode::Ptr(Mutbl::Not, byte));
        let other = fx.ty(PNode::Ptr(Mutbl::Mut, word));
        let bytes = fx.ty(PNode::Slice(byte));
        let words = fx.ty(PNode::Slice(word));
        let text = fx.ty(PNode::Str);
        let slice = fx.ty(PNode::Ptr(Mutbl::Not, bytes));
        let words_ptr = fx.ty(PNode::Ptr(Mutbl::Not, words));
        let text_ptr = fx.ty(PNode::Ptr(Mutbl::Not, text));
        let array = fx.array(byte, 4);
        let array_ptr = fx.ty(PNode::Ptr(Mutbl::Not, array));
        let object = |fx: &mut Fx, name: &str| {
            let tr = fx.tr(name, 1, [].into(), &[]);
            let pred = fx.ty(PNode::ExTrait(tr, List::EMPTY));
            crate::tests::success(fx.t.dynamic(&[pred]))
        };
        let a = object(&mut fx, "A");
        let b = object(&mut fx, "B");
        let pa = fx.ty(PNode::Ptr(Mutbl::Not, a));
        let ma = fx.ty(PNode::Ptr(Mutbl::Mut, a));
        let pb = fx.ty(PNode::Ptr(Mutbl::Not, b));
        check(fx, &[
            (thin, other, true), (slice, words_ptr, true), (text_ptr, slice, true),
            (array_ptr, slice, true), (array_ptr, words_ptr, false), (slice, pa, false), (pa, slice, false),
            (pa, ma, true), (pa, pb, false), (pa, thin, true), (thin, pa, false),
        ]);
    }

    #[test]
    fn unknown_metadata_requires_the_same_tail_or_a_thin_target() {
        let mut fx = Fx::new();
        let addr = fx.usize();
        let [sized, x, y, other_sized] = [0, 1, 2, 3].map(|index| {
            let param = fx.param(index);
            fx.ty(PNode::Ptr(Mutbl::Not, param))
        });
        let t = fx.param(1);
        let mx = fx.ty(PNode::Ptr(Mutbl::Mut, t));
        check(fx, &[
            (sized, addr, true), (addr, sized, true), (x, addr, false), (addr, x, false),
            (sized, other_sized, true), (other_sized, addr, true),
            (x, mx, true), (x, y, false), (x, sized, true), (sized, x, false),
        ]);
    }

    #[test]
    fn array_references_require_compatible_mutability_and_the_element_type() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let word = fx.u16();
        let arr = fx.array(byte, 4);
        let shared = fx.r(Mutbl::Not, arr);
        let unique = fx.r(Mutbl::Mut, arr);
        let bytes = fx.ty(PNode::Slice(byte));
        let slice = fx.ty(PNode::Ptr(Mutbl::Not, bytes));
        let p = fx.ty(PNode::Ptr(Mutbl::Not, byte));
        let m = fx.ty(PNode::Ptr(Mutbl::Mut, byte));
        let wrong = fx.ty(PNode::Ptr(Mutbl::Not, word));
        let wrong_mut = fx.ty(PNode::Ptr(Mutbl::Mut, word));
        let whole = fx.ty(PNode::Ptr(Mutbl::Not, arr));
        let hole = fx.ty(PNode::Infer);
        let inferred = fx.ty(PNode::Ptr(Mutbl::Not, hole));
        check(fx, &[
            (shared, p, true), (unique, p, true), (unique, m, true), (shared, m, false),
            (shared, wrong, false), (shared, wrong_mut, false), (unique, wrong_mut, false),
            (shared, slice, true), (shared, whole, true), (shared, inferred, true),
        ]);
    }
}
