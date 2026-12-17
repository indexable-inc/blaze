//! Tuples, arrays, repeat expressions and struct expressions.
//!
//! Follows rustc_hir_typeck/src/expr.rs (`check_expr_tuple`, `check_expr_array`,
//! `check_expr_repeat`, `check_expr_struct`, `check_expr_struct_fields`, `check_struct_path`);
//! Relax maps them in typeck.rs (`check_tuple`, `check_array`, `check_struct_lit`).
//!
//! A tuple element is coerced to the expected tuple's element when the expectation is a tuple
//! of that position, else checked with no expectation. Array elements are one coercion site
//! aimed at the expected element type (of an expected array or slice) or a fresh variable, each
//! checked with that type as a hint; `[]` is an array of a fresh variable. A repeat's element is
//! coerced to an expected element type, else must have a fresh variable's type. A struct
//! expression resolves its path to a variant, takes the expected type as a hint when they unify,
//! coerces each field to its declared type (E0560 for a name the variant lacks), checks the base
//! of `..base` as the struct's type, and without a base reports missing fields (E0063).
//!
//! A repeat's operand must be `Copy` unless its length is 0 or 1 or it is a constant: checked
//! once after the walk and fallback ([`Machine::check_repeat_exprs`], rules/fallback.rs).
//!
//! Omitted for now:
//! - the `Sized` obligation of a struct expression's type (rustc's `require_type_is_sized`
//!   with `StructInitializerSized`: `S::<str> { tail: *s }` is E0277). It is one site of a
//!   class this checker registers nowhere (a value's type must be `Sized` at a `let`, an
//!   argument, a return, a field initializer); an unsized value reaching the builder is
//!   refused by a typed error (blaze-build walk/unsized_tail.rs `UNSIZED_BY_VALUE`), so it is
//!   a missing E0277, not a miscompile;
//! - the definition rule that only a struct's last field may be unsized (E0277, rustc's
//!   wfcheck `check_type_defn`): a rule of the ADT item, not of a body, so no body check here
//!   reaches it; blaze-build layout.rs refuses such a layout as `Refusal::Malformed`.

use blaze_own::Alloc;

use crate::body::{Expr, Segment};
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, LangItem, List, Mutbl, Name, PathIdx, RecordSchema};
use crate::machine::{Expectation, FieldNameSet, Flow, Frame, Lower, Machine, Then};
use crate::portable::PTy;
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx, Var, VarKind};
use crate::world::{AdtKind, Def, PathRes, World};

/// The segment `Self` (the Reference, "Paths", "`Self`").
const SELF_NAME: Name = Name::of("Self");

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// The expected tuple's elements, if the expectation is a tuple. `f.l` holds them, `f.c`
    /// whether there are any, `f.a` the next element.
    pub(crate) fn expr_tuple(&mut self, mut f: Frame, _e: ExprId, elems: List) -> Result<Flow, Stop> {
        let ids = self.body.expr_list(elems)?;
        if f.state == 0 {
            f.c = 0;
            if let Some(t) = f.expect.only_has_type() {
                let t = self.try_structurally_resolve(t)?;
                if let TyView::Tuple(l) = self.view(t) {
                    f.l = l;
                    f.c = 1;
                }
            }
            f.a = 0;
        }
        let n = if f.c == 1 { self.ty.list_len(f.l) } else { 0 };
        if let Some(&el) = ids.get(crate::u32_to_usize(f.a)) {
            let i = f.a;
            f.a += 1;
            self.resume(f, 1)?;
            if i < n {
                let to = self.ty.list_get(f.l, i);
                self.push_coercible(el, to)?;
            } else {
                self.push_expr(el, Expectation::None, Then::Nothing)?;
            }
            return Ok(Flow::Wait);
        }
        let mut tys = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { tys.try_reserve(ids.len().min(super::MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
        for (i, &el) in (0..elems.len).zip(ids.iter()) {
            let value = if i < n { self.ty.list_get(f.l, i) } else { self.checked_expr_ty(el)? };
            with alloc = self.alloc { tys.try_push(value) }.map_err(|r| table_alloc(r.why))?;
        }
        let l = self.mk_list(&tys)?;
        Ok(Flow::Done(self.mk(TyView::Tuple(l))?))
    }

    /// The element type an expectation of an array or slice gives.
    fn expected_elem(&mut self, ex: Expectation) -> Option<Ty> {
        let t = ex.to_option()?;
        if let TyView::Array(e, _) | TyView::Slice(e) = self.view(t) {
            Some(e)
        } else {
            None
        }
    }

    /// `f.a` is the next element, `f.b` the site, `f.t` the target.
    pub(crate) fn expr_array(&mut self, mut f: Frame, _e: ExprId, elems: List) -> Result<Flow, Stop> {
        let ids = self.body.expr_list(elems)?;
        if f.state == 0 {
            if ids.is_empty() {
                let v = self.fresh()?;
                let n = self.len_value(0)?;
                return Ok(Flow::Done(self.mk(TyView::Array(v, n))?));
            }
            f.t = match self.expected_elem(f.expect) {
                Some(t) => t,
                None => self.fresh()?,
            };
            f.b = self.new_coerce_many(f.t)?;
            f.a = 0;
        }
        if let Some(&el) = ids.get(crate::u32_to_usize(f.a)) {
            f.a += 1;
            self.resume(f, 1)?;
            let hint = self.coerce_many_hint(f.b);
            self.push_expr(el, Expectation::HasType(hint), Then::CoerceMany(f.b))?;
            return Ok(Flow::Wait);
        }
        let elem = self.coerce_many_complete(f.b)?;
        let n = self.len_value(u64::from(elems.len))?;
        Ok(Flow::Done(self.mk(TyView::Array(elem, n))?))
    }

    /// `[elem; len]` (the Reference, "Array expressions": `len` a constant expression of type
    /// `usize`, here already a const term of the body's types).
    /// `[elem; len]`: state 0 checks `elem`, state 1 the length's own expression `count` as a
    /// `usize` (the Reference, "Array expressions"), state 2 makes `[T; len]`.
    pub(crate) fn expr_repeat(&mut self, mut f: Frame, e: ExprId, elem: ExprId, len: PTy, count: Option<ExprId>) -> Result<Flow, Stop> {
        if f.state == 0 {
            match f.expect.only_has_type().and_then(|_| self.expected_elem(f.expect)) {
                Some(t) => {
                    f.t = t;
                    self.resume(f, 1)?;
                    self.push_coercible(elem, t)?;
                }
                None => {
                    let t = self.fresh()?;
                    f.t = t;
                    self.resume(f, 1)?;
                    self.push_has_type(elem, t)?;
                }
            }
            return Ok(Flow::Wait);
        }
        if let (1, Some(c)) = (f.state, count) {
            let usize_ = self.common.usize_;
            self.resume(f, 2)?;
            self.push_has_type(c, usize_)?;
            return Ok(Flow::Wait);
        }
        let len = self.lower_len(len, At::Expr(e))?;
        Ok(Flow::Done(self.mk(TyView::Array(f.t, len))?))
    }

    /// The `Copy` requirement of every array repeat `[x; N]` of the body, after the walk and
    /// fallback (rustc defers it the same way, `check_repeat_exprs`), so a length `_` a later
    /// use fixed is known by then.
    ///
    /// The Reference, "Array expressions": "If the length operand has a value greater than 1
    /// then this requires the type of the repeat operand to be `Copy` or that it must be a path
    /// to a constant item." So `x: Copy` is registered at the operand (E0277 when unmet) unless:
    /// the length is the value 0 (no element is made) or 1 (the one element is the operand,
    /// moved); or the operand is a constant, evaluated afresh for each element: a path to a
    /// `const` item or an associated const, or an inline `const { .. }` (rustc's own reading,
    /// `enforce_repeat_element_needs_copy_bound`), through parentheses. A length that is a
    /// generic parameter, or a variable still open, may be more than 1: the bound is required.
    ///
    /// Nothing after the checker asks again: the builder stores the one value `N` times
    /// bitwise (blaze-build walk.rs `repeat`) and the borrow lowering moves it once
    /// (borrow lowering `Expr::Repeat`), so a `[String::new(); 2]` admitted here frees one
    /// buffer twice.
    pub(crate) fn check_repeat_exprs(&mut self) -> Result<(), Stop> {
        let body = self.body;
        // The `Copy` lang item, read only when a repeat needs it.
        let mut copy: Option<Option<ItemKey>> = None;
        for (ix, &node) in body.exprs.iter().enumerate() {
            let Expr::Repeat { elem, .. } = node else { continue };
            let id = ExprId(crate::table_index(ix)?);
            let TyView::Array(elem_ty, len) = self.view(self.checked_expr_ty(id)?) else { continue };
            let len = self.ty.shallow_resolve(len);
            if matches!(self.len_of(len), Some(0 | 1)) || self.repeat_operand_is_const(elem)? {
                continue;
            }
            let elem_ty = self.ty.shallow_resolve(elem_ty);
            // A negative fact always needs the obligation. A positive aggregate or
            // pattern still needs the Copy lang item and its constituent impls.
            if self.ty.prop_state(elem_ty, blaze_ty::Prop::IS_COPY) != blaze_ty::PropState::False {
                let view = self.ty.view(elem_ty);
                if language_copy(view) || matches!(view, TyView::Error) {
                    continue;
                }
            }
            let tr = match copy {
                Some(known) => known,
                None => {
                    let got = self.need_lang(LangItem::Copy, At::Expr(elem))?;
                    copy = Some(got);
                    got
                }
            };
            // `need_lang` filed the one finding naming the lang item; the body is tainted.
            let Some(tr) = tr else { return Ok(()) };
            let args = self.mk_list(&[elem_ty])?;
            self.register_trait(tr, args, Cause::Expr(elem))?;
        }
        Ok(())
    }

    /// Whether a repeat operand is a constant re-evaluated per element: a path to a `const`
    /// item or associated const, or an inline `const { .. }`, under any parentheses.
    fn repeat_operand_is_const(&self, mut x: ExprId) -> Result<bool, Stop> {
        // Each step goes to a child: a body of `n` expressions has at most `n` of them.
        for _ in 0..=self.body.exprs.len() {
            let expr = self.body.expr(x)?;
            if let Expr::Paren(inner) = expr {
                x = inner;
            } else {
                return Ok(matches!(expr, Expr::ConstBlock { .. })
                    || (matches!(expr, Expr::Path(_)) && matches!(self.expr_def(x), Some(Def::Const(_)))));
            }
        }
        Err(CheckError::Malformed(crate::error::Malformed::Expr(x)).into())
    }

    /// `check_struct_path`: the ADT, the variant and its arguments, or `None` after a
    /// diagnostic.
    ///
    /// The path names a struct, a union or an enum variant (the Reference, "Struct
    /// expressions": "A struct expression creates a struct, enum, or union value. It consists of
    /// a path to a struct, enum variant, or union item followed by the values for the fields of
    /// the item"; "Struct patterns": "Struct patterns match struct, enum, and union values"). A
    /// variant may be named through a type: `Self::A { .. }` or `Alias::A { .. }` (the
    /// Reference's own example there: `<Enum as Tr>::T::Tuple(); // OK`). The
    /// world answers such a prefix as `Def::Adt` with one segment left; that segment is a
    /// variant of the enum ([`Self::struct_variant`]). `Self`'s arguments are the impl's own
    /// self type's ([`Self::self_struct_args`]), never fresh: `Self` is that type (the
    /// Reference, "Paths", "`Self`": "In an implementation, it refers to the type being
    /// implemented"). Still E0574: a struct or union prefix with a trailing segment, a name
    /// that is no variant, a prefix that is no ADT, more than one trailing segment.
    pub(crate) fn struct_path(&mut self, at: At, path: PathIdx, expect: Expectation) -> Result<Option<(ItemKey, u32, TyList)>, Stop> {
        let bp = self.body.path(path)?;
        let segs = self.body.segment_list(bp.segments)?;
        if bp.inferred_enum {
            let Some(seg) = segs.first().copied() else {
                return Ok(None);
            };
            let Some((k, variant, _, ctor, args)) = self.resolve_inferred_variant_info(at, seg.name, expect)? else {
                return Ok(None);
            };
            self.defs.push((at, Def::Ctor { adt: k, variant, kind: ctor }));
            return Ok(Some((k, variant, args)));
        }
        let mut names = crate::scratch_vec::<crate::ids::Name>(self.alloc);
        with alloc = self.alloc { names.try_reserve(segs.len().min(super::MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
        for s in segs {
            with alloc = self.alloc { names.try_push(s.name) }.map_err(|r| table_alloc(r.why))?;
        }
        let last = segs.last().map(|s| s.name);
        // Anchored struct pattern `<T>::Variant { .. }`: resolve `T` directly as an enum type.
        if let Some(anchor) = bp.anchor {
            if anchor.trait_.is_some() {
                self.diag(DiagCode::NotAStruct, at, About::path(last));
                return Ok(None);
            }
            let [v] = segs else {
                self.diag(DiagCode::NotAStruct, at, About::path(last));
                return Ok(None);
            };
            let self_ty = self.lower_body_ty(anchor.ty, at)?;
            let self_ty = self.try_structurally_resolve(self_ty)?;
            let TyView::Adt(k, args) = self.view(self_ty) else {
                self.diag(DiagCode::NotAStruct, at, About::path(last));
                return Ok(None);
            };
            let Some(adt) = self.reads.adt(k)? else {
                self.diag(DiagCode::NotAStruct, at, About::path(last));
                return Ok(None);
            };
            if adt.kind != AdtKind::Enum {
                self.diag(DiagCode::NotAStruct, at, About::path(last));
                return Ok(None);
            }
            let Some((variant, def)) = self.struct_variant(at, k, *v)? else {
                return Ok(None);
            };
            self.defs.push((at, def));
            return Ok(Some((k, variant, args)));
        }
        let res = self.path_res(bp, path, &names, at)?;
        // The segments the world consumed: the last of them names the type.
        let consumed = match &res {
            Ok(r) => crate::u32_to_usize(r.consumed),
            Err(_) => 0,
        };
        if let Ok(PathRes { def: Def::Alias(alias), consumed: c }) = res {
            return self.alias_struct_path(at, alias, segs, crate::u32_to_usize(c), last);
        }
        // `Self::Output { .. }`, `T::Out { .. }`: one segment after `Self` or a parameter that
        // is no variant names an associated type ([`Self::assoc_struct_path`]).
        if let Ok(PathRes { def, consumed: c }) = res {
            if c != 0 && c.checked_add(1) == Some(bp.segments.len) {
                use crate::rules::self_path::AssocPrefix;
                let seg = *segs.get(crate::u32_to_usize(c)).ok_or(CheckError::Malformed(Malformed::List {
                    column: "associated struct segment", start: c, len: 1,
                }))?;
                let by_self = c == 1 && segs.first().is_some_and(|s| s.name == SELF_NAME);
                let prefix = match def {
                    Def::TyParam(i) => Some(AssocPrefix::Param(i)),
                    Def::SelfTy => Some(AssocPrefix::ImplSelf),
                    Def::Adt(k) if by_self && self.assoc_route_for_adt(k, seg.name)? => Some(AssocPrefix::ImplSelf),
                    Def::Fn(_)
                    | Def::Const(_)
                    | Def::Static(_, _)
                    | Def::Ctor { .. }
                    | Def::Adt(_)
                    | Def::Trait(_)
                    | Def::Prim(_)
                    | Def::Alias(_) => None,
                };
                if let Some(prefix) = prefix {
                    return self.assoc_struct_path(at, prefix, seg, last);
                }
            }
        }
        let (k, variant, def) = match res {
            Ok(r) if crate::u32_to_usize(r.consumed) == segs.len() => match r.def {
                Def::Adt(k) => (k, None, r.def),
                Def::Ctor { adt, variant, .. } => (adt, Some(variant), r.def),
                Def::Fn(_)
                | Def::Const(_)
                | Def::Static(_, _)
                | Def::Trait(_)
                | Def::TyParam(_)
                | Def::Prim(_)
                | Def::SelfTy
                | Def::Alias(_) => {
                    self.diag(DiagCode::NotAStruct, at, About::path(last));
                    return Ok(None);
                }
            },
            // Type-relative: `Self::A`, `Alias::A`, the prefix an enum and `A` its variant.
            Ok(PathRes { def: Def::Adt(k), consumed: c }) if c != 0 && c.checked_add(1) == Some(bp.segments.len) => {
                let seg = *segs.get(crate::u32_to_usize(c)).ok_or(CheckError::Malformed(Malformed::List {
                    column: "struct variant segment", start: c, len: 1,
                }))?;
                match self.struct_variant(at, k, seg)? {
                    Some((variant, def)) => (k, Some(variant), def),
                    None => return Ok(None),
                }
            }
            Ok(_) => {
                self.diag(DiagCode::NotAStruct, at, About::path(last));
                return Ok(None);
            }
            Err(why) => {
                self.unresolved(why, at, &names);
                return Ok(None);
            }
        };
        let Some(adt) = self.reads.adt(k)? else {
            self.diag(DiagCode::NotAStruct, at, About::path(last));
            return Ok(None);
        };
        let variant = match (variant, adt.kind) {
            (Some(v), AdtKind::Struct | AdtKind::Union | AdtKind::Enum) => v,
            (None, AdtKind::Struct | AdtKind::Union) => 0,
            (None, AdtKind::Enum) => {
                self.diag(DiagCode::NotAStruct, at, About::path(last));
                return Ok(None);
            }
        };
        // `Self { .. }` and `Self::A { .. }`: the world consumed exactly the segment `Self`.
        let by_self = consumed == 1 && segs.first().is_some_and(|s| s.name == SELF_NAME);
        let args = if by_self {
            if segs.first().is_some_and(|s| s.has_args) {
                // The Reference, "Paths", "`Self`": "The Self path cannot include generic
                // arguments (as in Self::<i32>)." Refused by name: rustc's E0109, for which the
                // checker has no code.
                return Err(CheckError::Unported("generic arguments on `Self` in a struct expression or pattern (E0109)").into());
            }
            match self.self_struct_args(at, k)? {
                Some(args) => args,
                None => return Ok(None),
            }
        } else {
            let written = segs.iter().rev().find(|s| s.has_args).copied();
            self.explicit_args(at, written, k, 0, adt.generics)?
        };
        self.defs.push((at, def));
        Ok(Some((k, variant, args)))
    }

    /// A struct path through a type alias the world answered as [`Def::Alias`] (rules/
    /// alias_path.rs): `A { .. }` is the struct or union the aliased type is, at the arguments
    /// the alias gives it; `A::V { .. }` a variant of the enum it is ([`Self::struct_variant`]).
    /// E0574 for an aliased type that is no ADT, an enum named whole, a struct or union with a
    /// trailing segment, or more than one trailing segment.
    fn alias_struct_path(&mut self, at: At, alias: ItemKey, segs: &[Segment], consumed: usize, last: Option<crate::ids::Name>) -> Result<Option<(ItemKey, u32, TyList)>, Stop> {
        let (Some(&seg), true) = (consumed.checked_sub(1).and_then(|i| segs.get(i)), consumed >= segs.len().saturating_sub(1)) else {
            self.diag(DiagCode::NotAStruct, at, About::path(last));
            return Ok(None);
        };
        let Some(t) = self.alias_path_ty(at, at.cause(), alias, seg)? else { return Ok(None) };
        let TyView::Adt(k, args) = self.view(t) else {
            self.diag(DiagCode::NotAStruct, at, About::path(last));
            return Ok(None);
        };
        let Some(adt) = self.reads.adt(k)? else {
            self.diag(DiagCode::NotAStruct, at, About::path(last));
            return Ok(None);
        };
        let (variant, def) = match (segs.get(consumed), adt.kind) {
            (None, AdtKind::Struct | AdtKind::Union) => (0, Def::Adt(k)),
            (Some(&v), AdtKind::Enum) => match self.struct_variant(at, k, v)? {
                Some(found) => found,
                None => return Ok(None),
            },
            (Some(_), AdtKind::Struct | AdtKind::Union) | (None, AdtKind::Enum) => {
                self.diag(DiagCode::NotAStruct, at, About::path(last));
                return Ok(None);
            }
        };
        self.defs.push((at, def));
        Ok(Some((k, variant, args)))
    }

    /// Whether `k` is an enum with a variant named `name` (what a type-relative struct path's
    /// last segment is looked up as first: rustc `associated_path_to_ty` tries the variants of
    /// an enum before its associated types).
    fn names_variant(&mut self, k: ItemKey, name: Name) -> Result<bool, Stop> {
        Ok(match self.reads.adt(k)? {
            Some(adt) => adt.kind == AdtKind::Enum && self.find_adt_variant(k, adt.variants, name).is_some(),
            None => false,
        })
    }

    /// Whether `Self::name { .. }`, `Self` the ADT `k`, takes the associated-type route. rustc
    /// `lower_assoc_path` looks a name up as a variant of an enum first; failing that, as an
    /// associated item, and when that fails too an enum reports "no variant named `name`"
    /// (here E0574 naming it, [`Self::struct_variant`]). An ADT `Self` can only have an
    /// associated type through the impl's trait, so the route is taken for an enum only in a
    /// trait impl (an inherent impl of a struct still takes it: rustc's E0223 there).
    fn assoc_route_for_adt(&mut self, k: ItemKey, name: Name) -> Result<bool, Stop> {
        let enum_ = matches!(self.reads.adt(k)?, Some(adt) if adt.kind == AdtKind::Enum);
        if !enum_ {
            return Ok(true);
        }
        if self.names_variant(k, name)? {
            return Ok(false);
        }
        let header = match self.reads.assoc_parent(self.body.owner)? {
            Some(parent) => self.reads.impl_header(parent.container)?,
            None => None,
        };
        Ok(header.is_some_and(|h| h.trait_.is_some()))
    }

    /// A struct path `P::Assoc { .. }` whose prefix `P` is `Self` or a generic parameter and
    /// whose last segment names an associated type of it (ark-poly's `impl Add for &Sparse<F>
    /// { type Output = Sparse<F>; fn add(..) -> Self::Output { Self::Output { .. } } }`, an
    /// `impl IntoIterator` building `Self::IntoIter { .. }`). The Reference, "Struct
    /// expressions": the path names "a struct, enum variant, or union item"; rustc resolves a
    /// type-relative struct path as a type (`check_struct_path` through
    /// `lower_assoc_path`), so the associated type is projected and normalized, and the
    /// struct or union it IS is the path's ADT at the arguments the normalized type gives it.
    /// E0574 when it normalizes to anything else (an enum named whole, a primitive, a rigid
    /// projection); E0220/E0221/E0223 from [`Self::assoc_ty_of_prefix`] when no single trait
    /// of the prefix declares the name.
    fn assoc_struct_path(
        &mut self,
        at: At,
        prefix: crate::rules::self_path::AssocPrefix,
        seg: Segment,
        last: Option<Name>,
    ) -> Result<Option<(ItemKey, u32, TyList)>, Stop> {
        let Some(projected) = self.assoc_ty_of_prefix(at, at.cause(), prefix, seg)? else { return Ok(None) };
        let t = self.try_structurally_resolve(projected)?;
        let TyView::Adt(k, args) = self.view(t) else {
            self.diag(DiagCode::NotAStruct, at, About::path(last));
            return Ok(None);
        };
        match self.reads.adt(k)? {
            Some(adt) if matches!(adt.kind, AdtKind::Struct | AdtKind::Union) => {
                self.defs.push((at, Def::Adt(k)));
                Ok(Some((k, 0, args)))
            }
            Some(_) | None => {
                self.diag(DiagCode::NotAStruct, at, About::path(last));
                Ok(None)
            }
        }
    }

    /// The variant `seg` of the enum `k` that a type-relative struct path names (`Self::A`,
    /// `Alias::A`): its index and its definition, or `None` after E0574 naming `seg` (`k` no
    /// enum, or no variant of that name). Generic arguments on the variant's own segment of a
    /// type-relative path are refused by name: rustc prohibits them there (E0109, "type
    /// arguments are not allowed on this type"), and the checker has no code for it.
    fn struct_variant(&mut self, at: At, k: ItemKey, seg: Segment) -> Result<Option<(u32, Def)>, Stop> {
        let Some(adt) = self.reads.adt(k)? else {
            self.diag(DiagCode::NotAStruct, at, About::name(seg.name));
            return Ok(None);
        };
        let found = match adt.kind {
            AdtKind::Enum => self.find_adt_variant(k, adt.variants, seg.name)
                .and_then(|i| adt.variants.get(crate::u32_to_usize(i)).map(|v| (i, v.ctor))),
            AdtKind::Struct | AdtKind::Union => None,
        };
        let Some((i, ctor)) = found else {
            self.diag(DiagCode::NotAStruct, at, About::name(seg.name));
            return Ok(None);
        };
        if seg.has_args {
            return Err(CheckError::Unported("generic arguments on a type-relative enum variant in a struct expression or pattern (E0109)").into());
        }
        Ok(Some((i, Def::Ctor { adt: k, variant: i, kind: ctor })))
    }

    /// `Self`'s generic arguments in a struct path: those of the impl's own self type as the
    /// body sees them (`Self::A { .. }` in `impl<T> E<T>` builds `E<T>`, not `E` at fresh
    /// arguments), as [`Self::self_ctor_value`] takes them for `Self` as a value. `None` after a
    /// diagnostic: E0574 naming `Self` where the body is in no impl, or where the impl's self
    /// type is not the ADT `adt` the world answered `Self` with.
    fn self_struct_args(&mut self, at: At, adt: ItemKey) -> Result<Option<TyList>, Stop> {
        let header = match self.reads.assoc_parent(self.body.owner)? {
            Some(parent) => self.reads.impl_header(parent.container)?,
            None => None,
        };
        let Some(h) = header else {
            self.diag(DiagCode::NotAStruct, at, About::name(SELF_NAME));
            return Ok(None);
        };
        let self_ty = self.lower(h.types, h.self_ty, Lower::Body, at.cause())?;
        let self_ty = self.try_structurally_resolve(self_ty)?;
        if let TyView::Adt(k, args) = self.view(self_ty) {
            if k == adt {
                return Ok(Some(args));
            }
        }
        self.diag(DiagCode::NotAStruct, at, About::found_named(self_ty, SELF_NAME));
        Ok(None)
    }

    /// `check_expr_struct`. `f.t` is the struct's type, `f.l` its arguments, `f.c` the variant,
    /// `f.a` the next field, `f.b` 1 once the path failed.
    pub(crate) fn expr_struct(&mut self, mut f: Frame, e: ExprId, path: PathIdx, fields: List, base: crate::body::StructBase) -> Result<Flow, Stop> {
        let inits = self.body.field_init_list(fields)?;
        if f.state == 0 {
            f.a = 0;
            match self.struct_path(At::Expr(e), path, f.expect)? {
                Some((k, variant, args)) => {
                    let adt_ty = self.mk(TyView::Adt(k, args))?;
                    if let Some(hint) = f.expect.only_has_type() {
                        self.commit_if(|m| -> Result<Option<()>, Stop> {
                            Ok(if m.unify(adt_ty, hint)? { Some(()) } else { None })
                        })?;
                    }
                    f.t = adt_ty;
                    f.l = args;
                    f.c = variant;
                    f.b = 0;
                }
                None => {
                    f.t = self.common.err;
                    f.b = 1;
                }
            }
            f.state = 1;
        }
        self.finish_nominal_struct(f, e, inits, base, 1, 2, self.body.blaze_edition.is_some())
    }

    /// Whether ADT `k` is a braced nominal struct (eligible for `.{ ... }` inferred struct
    /// literals).
    fn is_braced_struct(&mut self, k: ItemKey) -> Result<bool, Stop> {
        Ok(self.reads.adt(k)?.is_some_and(|adt| {
            adt.kind == AdtKind::Struct
                && adt.variants.first().is_some_and(|v| v.ctor == crate::world::CtorKind::Braces)
        }))
    }

    /// An enum-level attribute reserves new variants, not new fields on existing
    /// variants. The owning ADT always determines the crate, even for a ctor key.
    pub(crate) fn foreign_non_exhaustive(&mut self, k: ItemKey, kind: AdtKind, variant_key: ItemKey) -> Result<bool, Stop> {
        let item = match kind {
            AdtKind::Struct | AdtKind::Union => k,
            AdtKind::Enum if k != variant_key && self.reads.supports_variant_attrs() => variant_key,
            AdtKind::Enum => return Ok(false),
        };
        Ok(self.reads.attrs(item)?.0 & crate::world::TypeAttrs::NON_EXHAUSTIVE != 0
            && !self.reads.same_crate(self.body.owner, k)?)
    }

    /// A struct expression uses every field, including fields provided by defaults or
    /// `..base`. A union uses only the selected field. Enum fields inherit visibility.
    /// Check once before scheduling the children, also for inferred nominal expressions.
    fn check_construction(
        &mut self,
        e: ExprId,
        ty: Ty,
        variant: u32,
        inits: &[crate::body::FieldInit],
    ) -> Result<(), Stop> {
        let TyView::Adt(k, _) = self.view(ty) else {
            return Err(CheckError::Malformed(Malformed::Expr(e)).into());
        };
        let adt = self.reads.adt(k)?.ok_or(CheckError::Malformed(Malformed::NoRecord(crate::world::Question::Adt(k))))?;
        let v = adt.variants.get(crate::u32_to_usize(variant)).ok_or(CheckError::Malformed(Malformed::List {
            column: "constructor variant", start: variant, len: 1,
        }))?;
        let fields = adt.checked_fields(v)?;
        self.check_ctor_access(e, ty, k, adt, v.key)?;
        if adt.kind == AdtKind::Union {
            if inits.len() != 1 {
                let count = About::Count { expected: 1, got: crate::table_index(inits.len())?, found: Some(ty) };
                self.diag(DiagCode::ArgCount, At::Expr(e), count);
            }
            for init in inits {
                if self.find_adt_field(k, variant, fields, init.name).is_some() && !self.reads.member_visible(k, init.name)? {
                    self.diag(DiagCode::PrivateField, At::Expr(init.expr), About::found_named(ty, init.name));
                }
            }
        }
        Ok(())
    }

    pub(crate) fn check_ctor_access(
        &mut self,
        e: ExprId,
        ty: Ty,
        k: ItemKey,
        adt: crate::world::Adt<'_>,
        variant_key: ItemKey,
    ) -> Result<(), Stop> {
        if self.foreign_non_exhaustive(k, adt.kind, variant_key)? {
            self.diag(DiagCode::MissingFields, At::Expr(e), About::found(ty));
        }
        if adt.kind != AdtKind::Enum {
            let [v] = adt.variants else {
                return Err(CheckError::Malformed(Malformed::List {
                    column: "struct or union variants", start: 0, len: crate::table_index(adt.variants.len())?,
                }).into());
            };
            if adt.kind == AdtKind::Union {
                return Ok(());
            }
            for field in adt.checked_fields(v)? {
                if !self.reads.member_visible(k, field.name)? {
                    self.diag(DiagCode::PrivateField, At::Expr(e), About::found_named(ty, field.name));
                }
            }
        }
        Ok(())
    }

    /// A duplicate must not disappear when forming the set of fields to omit from
    /// defaults or a base. Reuse the set needed for the declaration walk.
    fn checked_init_set<'s>(
        &mut self,
        e: ExprId,
        ty: Ty,
        inits: &'s [crate::body::FieldInit],
    ) -> FieldNameSet<'s, 'a, crate::body::FieldInit> {
        let (set, duplicate) = FieldNameSet::with_duplicate(inits, self.alloc);
        if let Some(name) = duplicate {
            self.diag(DiagCode::NoSuchFieldInit, At::Expr(e), About::found_named(ty, name));
        }
        set
    }

    /// Shared states for checking field initializers, base expression (`..base`), and
    /// omitted/defaulted fields of a nominal struct or enum-variant expression (used by both
    /// `expr_struct` and inferred `.{ ... }` in `expr_record`).
    ///
    /// Expects `f.t` = ADT type, `f.l` = type args, `f.c` = variant, `f.a` = next field index,
    /// `f.b` = 1 if path/target failed else 0.
    fn finish_nominal_struct(
        &mut self,
        mut f: Frame,
        e: ExprId,
        inits: &[crate::body::FieldInit],
        base: crate::body::StructBase,
        fields_state: u8,
        fru_state: u8,
        auto_fill_defaults: bool,
    ) -> Result<Flow, Stop> {
        use crate::body::StructBase;
        if f.state == fields_state {
            if f.a == 0 && f.b == 0 {
                self.check_construction(e, f.t, f.c, inits)?;
            }
            if let Some(init) = inits.get(crate::u32_to_usize(f.a)).copied() {
                f.a += 1;
                let to = if f.b == 1 { None } else { self.struct_field_ty(f.t, f.c, f.l, init.name, crate::ty::Cause::Expr(init.expr))? };
                self.resume(f, fields_state)?;
                match to {
                    Some(t) => self.push_coercible(init.expr, t)?,
                    None => {
                        if f.b == 0 {
                            self.diag(DiagCode::NoSuchFieldInit, At::Expr(init.expr), About::found_named(f.t, init.name));
                        }
                        self.push_expr(init.expr, Expectation::None, Then::Nothing)?;
                    }
                }
                return Ok(Flow::Wait);
            }
            match base {
                StructBase::Expr(b) => {
                    self.resume(f, fru_state)?;
                    self.push_has_type(b, f.t)?;
                    return Ok(Flow::Wait);
                }
                StructBase::None if f.b == 0 && auto_fill_defaults => {
                    self.record_default_fields(e, f.t, f.c, f.l, inits)?;
                }
                StructBase::None if f.b == 0 => self.check_missing_fields(e, f.t, f.c, inits)?,
                StructBase::Defaults if f.b == 0 => self.record_default_fields(e, f.t, f.c, f.l, inits)?,
                StructBase::None | StructBase::Defaults => {}
            }
        }
        if f.state == fru_state && f.b == 0 {
            self.record_fru_fields(e, f.t, f.l, inits)?;
        }
        Ok(Flow::Done(f.t))
    }

    /// Checks written fields of an inferred `.{ field: val, ..base }` expression whose `base`
    /// expression was already checked and resolved to a braced nominal struct, then records
    /// `fru_fields`.
    fn finish_nominal_struct_after_base(
        &mut self,
        mut f: Frame,
        e: ExprId,
        inits: &[crate::body::FieldInit],
    ) -> Result<Flow, Stop> {
        if f.a == 0 {
            self.check_construction(e, f.t, 0, inits)?;
        }
        if let Some(init) = inits.get(crate::u32_to_usize(f.a)).copied() {
            f.a += 1;
            let to = self.struct_field_ty(f.t, 0, f.l, init.name, crate::ty::Cause::Expr(init.expr))?;
            self.resume(f, 7)?;
            match to {
                Some(t) => self.push_coercible(init.expr, t)?,
                None => {
                    self.diag(DiagCode::NoSuchFieldInit, At::Expr(init.expr), About::found_named(f.t, init.name));
                    self.push_expr(init.expr, Expectation::None, Then::Nothing)?;
                }
            }
            return Ok(Flow::Wait);
        }
        self.record_fru_fields(e, f.t, f.l, inits)?;
        Ok(Flow::Done(f.t))
    }

    /// Structural record literal `{ b: 1u8, a: 2i32 }`, record update `{ a: 9, ..base }`,
    /// multi-spread record composition `.{ ..a, ..b, c: 3 }`, and inferred nominal struct literal
    /// `.{ host: "ix.dev" }` against an expected braced struct.
    /// States:
    /// - 0: dispatch multi-spread record (-> state 8), expected nominal braced struct (-> states
    ///   5/6), single `StructBase::Expr` (push base -> state 1), or `StructBase::None`/`Defaults`
    ///   (expected record -> state 3, inferred anonymous record -> state 4; `Defaults` with no
    ///   expected record -> a finding at the literal, then state 3 with `f.b == 1`).
    /// - 1: base finished; resolve base record (state 2) or nominal braced struct (state 7).
    /// - 2: check written fields against base record type, then record `fru_fields` and finish.
    /// - 3: check written fields against expected record type, fill defaults / missing fields.
    /// - 4: check written fields with no expectation, assemble canonical `TyView::Record`.
    /// - 5/6: nominal braced struct from expected type (written fields -> defaults or FRU base).
    /// - 7: nominal braced struct update from inferred base expression.
    /// - 8: multi-spread base tuple finished; check explicit fields and merge spreads left-to-right.
    pub(crate) fn expr_record(
        &mut self,
        mut f: Frame,
        e: ExprId,
        fields: List,
        base: crate::body::StructBase,
    ) -> Result<Flow, Stop> {
        use crate::body::StructBase;
        let inits = self.body.field_init_list(fields)?;
        if f.state == 5 || f.state == 6 {
            return self.finish_nominal_struct(f, e, inits, base, 5, 6, true);
        }
        if f.state == 7 {
            return self.finish_nominal_struct_after_base(f, e, inits);
        }
        if f.state == 8 {
            if let Some(spreads) = crate::zir::multi_spread_bases(&self.body, e, base) {
                return self.finish_multi_spread_record(f, e, inits, spreads);
            }
            return Err(CheckError::Malformed(Malformed::Expr(e)).into());
        }
        if f.state == 0 {
            if let Some(base_expr) = base.expr() {
                if crate::zir::multi_spread_bases(&self.body, e, base).is_some() {
                    f.a = 0;
                    self.resume(f, 8)?;
                    self.push_expr(base_expr, Expectation::None, Then::Nothing)?;
                    return Ok(Flow::Wait);
                }
            }
            let mut exp_rec = None;
            let mut exp_nominal = None;
            if let Some(t) = f.expect.only_has_type() {
                let r = self.try_structurally_resolve(t)?;
                let view = self.view(r);
                if let TyView::Record(_, l) = view {
                    exp_rec = Some((r, l));
                } else if let TyView::Adt(k, args) = view {
                    if self.is_braced_struct(k)? {
                        exp_nominal = Some((k, r, args));
                    }
                }
            }
            if let Some((k, adt_ty, args)) = exp_nominal {
                self.defs.push((At::Expr(e), Def::Adt(k)));
                f.t = adt_ty;
                f.l = args;
                f.c = 0;
                f.b = 0;
                f.a = 0;
                f.state = 5;
                return self.finish_nominal_struct(f, e, inits, base, 5, 6, true);
            }
            match base {
                StructBase::Expr(base_expr) => {
                    // For open-record row extensions (`{ hp: 100, ..e }`), `base_expr` is narrower
                    // than an expected extended open record; only forward `exp_rec` as a base hint
                    // when `exp_rec` is closed and covers every written init field.
                    let base_expect = match exp_rec {
                        Some((r, _)) if !self.is_open_record(r) => Expectation::HasType(r),
                        Some(_) | None => Expectation::None,
                    };
                    self.resume(f, 1)?;
                    self.push_expr(base_expr, base_expect, Then::Nothing)?;
                    return Ok(Flow::Wait);
                }
                StructBase::None | StructBase::Defaults => {
                    f.a = 0;
                    if let Some((rec_ty, field_tys)) = exp_rec {
                        let is_open_exp = self.is_open_record(rec_ty);
                        let is_wider = base == StructBase::None
                            && (is_open_exp
                                || if let TyView::Record(exp_schema, _) = self.view(rec_ty) {
                                    self.record_names(exp_schema).is_some_and(|exp_names| {
                                        if inits.len() <= exp_names.len() {
                                            return false;
                                        }
                                        let init_set = FieldNameSet::new(inits, self.alloc);
                                        exp_names.iter().all(|&en| init_set.contains(en))
                                    })
                                } else {
                                    false
                                });
                        f.t = rec_ty;
                        f.l = field_tys;
                        if is_wider {
                            f.b = 3;
                            f.state = 4;
                        } else {
                            f.b = 0;
                            f.state = 3;
                        }
                    } else if base == StructBase::Defaults {
                        // `{ a: 1, .. }` takes its other fields' defaults from its type, so it
                        // needs a known expected record type (records.md, "Values"); the
                        // lowering files no schema for it (its names are a subset of the
                        // type's). A user's error at the literal, never `Malformed`: an
                        // undecided variable is E0282 with its origin, another type E0308,
                        // no type at all `RecordDefaultsNeedType`. The literal is the error
                        // type; state 3 with `f.b == 1` still checks each written field's
                        // expression, with no expectation and no field findings.
                        match f.expect.only_has_type() {
                            Some(t) => {
                                let r = self.structurally_resolve(t, At::Expr(e))?;
                                if !matches!(self.view(r), TyView::Error) {
                                    self.diag(DiagCode::Mismatch, At::Expr(e), About::expected(r));
                                }
                            }
                            None => {
                                let about = match inits.first() {
                                    Some(init) => About::Name(init.name),
                                    None => About::found(self.common.err),
                                };
                                self.diag(DiagCode::RecordDefaultsNeedType, At::Expr(e), about);
                            }
                        }
                        f.t = self.common.err;
                        f.b = 1;
                        f.state = 3;
                    } else {
                        f.b = 2;
                        f.state = 4;
                    }
                }
            }
        }
        if f.state == 1 {
            let base_expr = base.expr().unwrap_or(e);
            let base_ty = self.structurally_resolve(self.ret, At::Expr(base_expr))?;
            match self.view(base_ty) {
                TyView::Record(base_schema, field_tys) => {
                    let is_extending = self.is_open_record(base_ty)
                        && inits.iter().any(|init| self.record_field_index(base_schema, init.name).is_none());
                    if !is_extending {
                        if let Some(hint) = f.expect.only_has_type() {
                            self.commit_if(|m| -> Result<Option<()>, Stop> {
                                Ok(if m.unify(base_ty, hint)? { Some(()) } else { None })
                            })?;
                        }
                    }
                    f.t = base_ty;
                    f.l = field_tys;
                    f.b = 0;
                }
                TyView::Adt(k, args) => {
                    if self.is_braced_struct(k)? {
                        if let Some(hint) = f.expect.only_has_type() {
                            self.commit_if(|m| -> Result<Option<()>, Stop> {
                                Ok(if m.unify(base_ty, hint)? { Some(()) } else { None })
                            })?;
                        }
                        self.defs.push((At::Expr(e), Def::Adt(k)));
                        f.t = base_ty;
                        f.l = args;
                        f.c = 0;
                        f.b = 0;
                        f.a = 0;
                        f.state = 7;
                        return self.finish_nominal_struct_after_base(f, e, inits);
                    }
                    self.diag(DiagCode::Mismatch, At::Expr(base_expr), About::found(base_ty));
                    f.t = self.common.err;
                    f.b = 1;
                }
                TyView::Error => {
                    f.t = self.common.err;
                    f.b = 1;
                }
                TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..) | TyView::Str
                | TyView::Never | TyView::Tuple(..) | TyView::Union(..) | TyView::Ref(..) | TyView::OutRef(..)
                | TyView::Ptr(..) | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..) | TyView::FnDef(..)
                | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. }
                | TyView::Future(..) | TyView::Param(..) | TyView::Alias { .. } | TyView::Opaque(..)
                | TyView::Infer(..) | TyView::ConstValue { .. } | TyView::ConstParam(..) | TyView::ConstInfer(..)
                | TyView::Dynamic(..) | TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(..)
                | TyView::Foreign(..) => {
                    self.diag(DiagCode::Mismatch, At::Expr(base_expr), About::found(base_ty));
                    f.t = self.common.err;
                    f.b = 1;
                }
            }
            f.a = 0;
            f.state = 2;
        }
        if f.state == 2 || f.state == 3 {
            let cur_state = f.state;
            if let Some(init) = inits.get(crate::u32_to_usize(f.a)).copied() {
                f.a += 1;
                let (to, open_tail) = if let Some(TyView::Record(schema, field_tys)) = (f.b == 0).then(|| self.view(f.t)) {
                    let explicit_n = match self.record_names(schema) {
                        Some(ns) => crate::table_index(ns.len())?,
                        None => self.ty.list_len(field_tys),
                    };
                    let tail = if cur_state == 2
                        && RecordSchema::is_open_arity(blaze_own::blaze_int::idx(explicit_n), self.ty.list_len(field_tys))
                    {
                        Some(self.ty.list_get(field_tys, explicit_n))
                    } else {
                        None
                    };
                    let field_ty = self
                        .record_field_index(schema, init.name)
                        .filter(|&idx| idx < explicit_n && idx < self.ty.list_len(field_tys))
                        .map(|idx| self.ty.list_get(field_tys, idx));
                    (field_ty, tail)
                } else {
                    (None, None)
                };
                self.resume(f, cur_state)?;
                match to {
                    Some(t) => self.push_coercible(init.expr, t)?,
                    None => {
                        if let Some(tail_ty) = open_tail {
                            // Row extension on an open record (`{ hp: 100, ..e }`): requires
                            // `tail_ty: Lacks<init.name>`. Check the field with any expected
                            // record field type hint.
                            self.required_row_lacks.push((tail_ty, init.name, Cause::Expr(init.expr)));
                            let hint = if let Some(exp) = f.expect.only_has_type() {
                                let exp_r = self.try_structurally_resolve(exp)?;
                                self.record_init_hint(exp_r, init.name)
                            } else {
                                Expectation::None
                            };
                            self.push_expr(init.expr, hint, Then::Nothing)?;
                        } else {
                            if f.b == 0 {
                                self.diag(DiagCode::NoField, At::Expr(init.expr), About::found_named(f.t, init.name));
                            }
                            self.push_expr(init.expr, Expectation::None, Then::Nothing)?;
                        }
                    }
                }
                return Ok(Flow::Wait);
            }
            if let Some(TyView::Record(schema, field_tys)) = (f.b == 0).then(|| self.view(f.t)) {
                if cur_state == 2 {
                    let n = self.ty.list_len(field_tys);
                    let mut unwritten = crate::scratch_vec::<u32>(self.alloc);
                    let mut explicit_fields = crate::scratch_vec::<(Name, Ty)>(self.alloc);
                    let init_set = self.checked_init_set(e, f.t, inits);
                    if let Some(names) = self.record_names(schema) {
                        for (idx, &nm) in (0u32..n).zip(names.iter()) {
                            let value = (nm, self.ty.list_get(field_tys, idx));
                            with alloc = self.alloc { explicit_fields.try_push(value) }.map_err(|r| table_alloc(r.why))?;
                            if !init_set.contains(nm) {
                                with alloc = self.alloc { unwritten.try_push(idx) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                    }
                    for &idx in unwritten.iter() {
                        if idx < n {
                            let t = self.ty.list_get(field_tys, idx);
                            self.fru_fields.push((e, idx, t));
                        }
                    }
                    // If `f.t` is open and `inits` introduced new fields not already in
                    // `explicit_fields`, assemble and return the extended open record type.
                    if let Some((_, Some(tail_ty))) = self.record_arity_and_tail(schema, field_tys) {
                        let mut extended = false;
                        let mut declared = blaze_hash::HashSet::new_in(self.alloc);
                        for &(nm, _) in explicit_fields.iter() {
                            declared.insert(nm);
                        }
                        for init in inits {
                            if !declared.insert(init.name) {
                                continue;
                            }
                            let &ety = self
                                .expr_ty
                                .get(init.expr.ix())
                                .ok_or(CheckError::Malformed(Malformed::Expr(init.expr)))?;
                            with alloc = self.alloc { explicit_fields.try_push((init.name, ety)) }.map_err(|r| table_alloc(r.why))?;
                            extended = true;
                        }
                        if extended {
                            let ext_ty = self.mk_record_from_fields(&explicit_fields, Some(tail_ty), false)?;
                            return Ok(Flow::Done(ext_ty));
                        }
                    }
                } else {
                    let init_set = self.checked_init_set(e, f.t, inits);
                    let has_omitted = self.record_names(schema).is_some_and(|names| {
                        names.iter().any(|&nm| !init_set.contains(nm))
                    });
                    if has_omitted {
                        let n = self.ty.list_len(field_tys);
                        let mut missing: Option<Name> = None;
                        let mut unwritten = crate::scratch_vec::<(u32, ItemKey)>(self.alloc);
                        {
                            let defaults_tag = self.ty.record_defaults_tag(f.t);
                            let defaults_key = schema.scoped_defaults_key(defaults_tag);
                            let defaults = self.reads.field_defaults(defaults_key)?;
                            if let Some(names) = self.record_names(schema) {
                                for (i, &nm) in names.iter().enumerate() {
                                    if init_set.contains(nm) {
                                        continue;
                                    }
                                    match defaults.get(i).copied().flatten() {
                                        Some(key) => {
                                            let idx = crate::table_index(i)?;
                                            with alloc = self.alloc { unwritten.try_push((idx, key)) }.map_err(|r| table_alloc(r.why))?;
                                        }
                                        None => {
                                            if missing.is_none() {
                                                missing = Some(nm);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(nm) = missing {
                            self.diag(DiagCode::MissingFields, At::Expr(e), About::found_named(f.t, nm));
                        } else {
                            for &(idx, key) in unwritten.iter() {
                                if idx < n {
                                    let t = self.ty.list_get(field_tys, idx);
                                    self.fru_fields.push((e, idx, t));
                                    self.default_fields.push((e, idx, key));
                                }
                            }
                        }
                    }
                }
            }
            return Ok(Flow::Done(f.t));
        }
        // State 4: inferred anonymous record literal `{ b: 1u8, a: 2i32 }` (or wider record
        // literal coerced via width-subtyping when `f.b == 3`).
        if let Some(init) = inits.get(crate::u32_to_usize(f.a)).copied() {
            f.a += 1;
            let hint = if f.b == 3 {
                self.record_init_hint(f.t, init.name)
            } else {
                Expectation::None
            };
            self.resume(f, 4)?;
            self.push_expr(init.expr, hint, Then::Nothing)?;
            return Ok(Flow::Wait);
        }
        // The lowering files each record literal's canonical schema (`BodyView::
        // record_expr_schemas`, zir.rs); a literal without one, a schema whose
        // names are not registered, or a field outside it is the lowering's bug, refused by
        // the expression, never a schema guessed from the field names.
        let schema = self.body.record_expr_schema(e).ok_or(CheckError::Malformed(Malformed::NoRecordSchema(e)))?;
        let field_count = self.record_names(schema).ok_or(CheckError::Malformed(Malformed::NoRecordSchema(e)))?.len();
        if let (_, Some(name)) = FieldNameSet::with_duplicate(inits, self.alloc) {
            self.diag(DiagCode::NoSuchFieldInit, At::Expr(e), About::name(name));
            return Ok(Flow::Done(self.common.err));
        }
        if field_count != inits.len() {
            return Err(CheckError::Malformed(Malformed::NoRecordSchema(e)).into());
        }
        let mut canonical = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { canonical.try_resize(field_count, self.common.err) }.map_err(table_alloc)?;
        for init in inits {
            let outside = CheckError::Malformed(Malformed::RecordFieldOutsideSchema { expr: e, name: init.name });
            let idx = self.record_field_index(schema, init.name).ok_or(outside)?;
            let slot = canonical.get_mut(crate::u32_to_usize(idx)).ok_or(outside)?;
            // State 4 pushed every init above, so each has its type.
            let &ety = self.expr_ty.get(init.expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(init.expr)))?;
            *slot = ety;
        }
        let list = self.mk_list(&canonical)?;
        Ok(Flow::Done(self.mk(TyView::Record(schema, list))?))
    }

    fn record_init_hint(&mut self, ty: Ty, name: Name) -> Expectation {
        let TyView::Record(schema, fields) = self.view(ty) else { return Expectation::None };
        self.record_field_index(schema, name)
            .filter(|&index| index < self.ty.list_len(fields))
            .map_or(Expectation::None, |index| Expectation::HasType(self.ty.list_get(fields, index)))
    }

    /// Multi-spread structural record literal (`.{ ..a, ..b }` / `.{ ..a, ..b, c: 3 }`):
    /// checks explicit `inits` in source order (forwarding field-type expectations when the
    /// enclosing expectation is a record), merges spread fields left-to-right (later spread
    /// overrides earlier spread cleanly), applies explicit `inits` (overriding any spread field
    /// of the same name), and builds the canonical merged `TyView::Record`.
    fn finish_multi_spread_record(
        &mut self,
        mut f: Frame,
        e: ExprId,
        inits: &[crate::body::FieldInit],
        spreads: &[ExprId],
    ) -> Result<Flow, Stop> {
        if let Some(init) = inits.get(crate::u32_to_usize(f.a)).copied() {
            f.a += 1;
            let hint = if let Some(exp) = f.expect.only_has_type() {
                let exp_r = self.try_structurally_resolve(exp)?;
                self.record_init_hint(exp_r, init.name)
            } else {
                Expectation::None
            };
            self.resume(f, 8)?;
            self.push_expr(init.expr, hint, Then::Nothing)?;
            return Ok(Flow::Wait);
        }

        let mut merged = crate::scratch_vec::<(Name, Ty)>(self.alloc);
        let mut row_tail: Option<Ty> = None;
        let mut open_spread_names = blaze_hash::HashSet::new_in(self.alloc);
        let mut positions: blaze_hash::HashMap<Name, usize, Alloc<'a>> = blaze_hash::HashMap::new_in(self.alloc);
        let mut had_error = false;
        // A written field may override a spread, but two written fields cannot share a name.
        if let (_, Some(name)) = FieldNameSet::with_duplicate(inits, self.alloc) {
            self.diag(DiagCode::NoSuchFieldInit, At::Expr(e), About::name(name));
            had_error = true;
        }

        for &spread_expr in spreads {
            let &raw_ty = self
                .expr_ty
                .get(spread_expr.ix())
                .ok_or(CheckError::Malformed(Malformed::Expr(spread_expr)))?;
            let spread_ty = self.structurally_resolve(raw_ty, At::Expr(spread_expr))?;
            match self.view(spread_ty) {
                TyView::Record(schema, field_tys) => {
                    let Some((explicit_n, tail_opt)) = self.record_arity_and_tail(schema, field_tys) else {
                        self.diag(DiagCode::Mismatch, At::Expr(spread_expr), About::found(spread_ty));
                        had_error = true;
                        continue;
                    };
                    if let Some(tail) = tail_opt {
                        if row_tail.is_some() {
                            self.diag(DiagCode::Mismatch, At::Expr(spread_expr), About::found(spread_ty));
                            had_error = true;
                        } else {
                            row_tail = Some(tail);
                            if let Some(names) = self.record_names(schema) {
                                for &nm in names {
                                    open_spread_names.insert(nm);
                                }
                            }
                        }
                    }
                    // record_arity_and_tail verified the list contains exactly the named fields
                    // plus the optional open tail. Only the former can take part in the merge.
                    let names = self.record_names(schema).ok_or(CheckError::Malformed(Malformed::NoRecordSchema(spread_expr)))?;
                    let count = crate::table_index(explicit_n)?;
                    for (idx, &nm) in (0..count).zip(names.iter()) {
                        let fty = self.ty.list_get(field_tys, idx);
                        if let Some(&pos) = positions.get(&nm) {
                            merged.get_mut(pos).ok_or(CheckError::Malformed(Malformed::Expr(e)))?.1 = fty;
                        } else {
                            positions.insert(nm, merged.len());
                            with alloc = self.alloc { merged.try_push((nm, fty)) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
                TyView::Error => {
                    had_error = true;
                }
                TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..) | TyView::Str
                | TyView::Never | TyView::Tuple(..) | TyView::Union(..) | TyView::Ref(..) | TyView::OutRef(..)
                | TyView::Ptr(..) | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..) | TyView::Adt(..)
                | TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. }
                | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(..) | TyView::Alias { .. }
                | TyView::Opaque(..) | TyView::Infer(..) | TyView::ConstValue { .. } | TyView::ConstParam(..)
                | TyView::ConstInfer(..) | TyView::Dynamic(..) | TyView::ExTrait(..) | TyView::ExProj { .. }
                | TyView::ExAuto(..) | TyView::Foreign(..) => {
                    self.diag(DiagCode::Mismatch, At::Expr(spread_expr), About::found(spread_ty));
                    had_error = true;
                }
            }
        }

        for init in inits {
            let &ety = self
                .expr_ty
                .get(init.expr.ix())
                .ok_or(CheckError::Malformed(Malformed::Expr(init.expr)))?;
            if let Some(&pos) = positions.get(&init.name) {
                merged.get_mut(pos).ok_or(CheckError::Malformed(Malformed::Expr(e)))?.1 = ety;
            } else {
                positions.insert(init.name, merged.len());
                with alloc = self.alloc { merged.try_push((init.name, ety)) }.map_err(|r| table_alloc(r.why))?;
            }
        }

        if had_error {
            return Ok(Flow::Done(self.common.err));
        }

        if let Some(tail_ty) = row_tail {
            for &(nm, _) in merged.iter() {
                if !open_spread_names.contains(&nm) {
                    self.required_row_lacks.push((tail_ty, nm, Cause::Expr(e)));
                }
            }
        }

        let merged_ty = self.mk_record_from_fields(&merged, row_tail, false)?;
        Ok(Flow::Done(merged_ty))
    }

    /// `fru_field_types`: after the base of `S { a: x, ..base }` unified with `S<args>`, one
    /// row per field the update takes from the base (every field not written), in declaration
    /// order, with its declared type at `args`. The flow lowering moves or copies each
    /// `base.f` by that type (borrow lowering, `Expr::Struct`), so a place base is moved out
    /// of field by field, as `let x = base.f;` is. The Reference, "Struct expressions",
    /// "Functional update syntax": the base must be a struct type, so a union or an enum
    /// variant is refused by name (rustc's E0436, for which the checker has no code).
    fn record_fru_fields(&mut self, e: ExprId, adt_ty: Ty, args: TyList, inits: &[crate::body::FieldInit]) -> Result<(), Stop> {
        let TyView::Adt(k, _) = self.view(adt_ty) else { return Ok(()) };
        let Some(adt) = self.reads.adt(k)? else { return Ok(()) };
        if adt.kind != AdtKind::Struct {
            return Err(CheckError::Unported("functional record update of a union or an enum variant (E0436)").into());
        }
        let Some(v) = adt.variants.first() else { return Ok(()) };
        let declared = adt.checked_fields(v)?;
        let init_set = self.checked_init_set(e, adt_ty, inits);
        for (i, d) in (0..v.fields.len).zip(declared.iter()) {
            if init_set.contains(d.name) {
                continue;
            }
            let t = self.lower(adt.types, d.ty, Lower::Args(args), crate::ty::Cause::Expr(e))?;
            self.fru_fields.push((e, i, t));
        }
        Ok(())
    }

    /// A field's declared type in variant `variant` of `adt_ty`, instantiated with `args`.
    fn struct_field_ty(
        &mut self,
        adt_ty: Ty,
        variant: u32,
        args: TyList,
        name: crate::ids::Name,
        cause: crate::ty::Cause,
    ) -> Result<Option<Ty>, Stop> {
        let TyView::Adt(k, _) = self.view(adt_ty) else { return Ok(None) };
        let Some(adt) = self.reads.adt(k)? else { return Ok(None) };
        let Some(v) = adt.variants.get(crate::u32_to_usize(variant)) else { return Ok(None) };
        let declared = adt.checked_fields(v)?;
        match self.find_adt_field(k, variant, declared, name).and_then(|i| declared.get(crate::u32_to_usize(i))) {
            Some(d) => Ok(Some(self.lower(adt.types, d.ty, Lower::Args(args), cause)?)),
            None => Ok(None),
        }
    }

    /// `S { a: 1, .. }` with no base (RFC 3681, `default_field_values`): each field of the
    /// variant the expression does not write takes its default, the field's anonymous constant
    /// at the expression's type arguments. A field the expression leaves out that has no
    /// default is E0063 (`MissingFields`), one finding per such field, each naming it. Each
    /// defaulted field gets a `fru_fields` row (its index in the variant and its type at
    /// `args`, so the lowering sizes the aggregate as a struct update's) and a
    /// `default_fields` row (the default's key, the value the lowering puts there). A union
    /// has no defaults (the declaration is refused where its head is made), so every one of
    /// its unwritten fields is simply unwritten, as `U { a: 1 }` is.
    fn record_default_fields(&mut self, e: ExprId, adt_ty: Ty, variant: u32, args: TyList, inits: &[crate::body::FieldInit]) -> Result<(), Stop> {
        let TyView::Adt(k, _) = self.view(adt_ty) else { return Ok(()) };
        let Some(adt) = self.reads.adt(k)? else { return Ok(()) };
        let Some(v) = adt.variants.get(crate::u32_to_usize(variant)) else { return Ok(()) };
        let first = crate::u32_to_usize(v.fields.start);
        let declared = adt.checked_fields(v)?;
        let init_set = self.checked_init_set(e, adt_ty, inits);
        // Fast path: when every declared field is explicitly written (or `adt` is a union,
        // which cannot have field defaults), skip querying `field_defaults` so read lists stay
        // tight and call sites overriding all fields are not invalidated by default edits.
        if adt.kind == AdtKind::Union || declared.iter().all(|d| init_set.contains(d.name)) {
            return Ok(());
        }
        let defaults = self.reads.field_defaults(k)?;
        for (i, d) in (0..v.fields.len).zip(declared.iter()) {
            if init_set.contains(d.name) {
                continue;
            }
            match defaults.get(first + crate::u32_to_usize(i)).copied().flatten() {
                Some(key) => {
                    let t = self.lower(adt.types, d.ty, Lower::Args(args), crate::ty::Cause::Expr(e))?;
                    self.fru_fields.push((e, i, t));
                    self.default_fields.push((e, i, key));
                }
                None => self.diag(DiagCode::MissingFields, At::Expr(e), About::found_named(adt_ty, d.name)),
            }
        }
        Ok(())
    }

    fn check_missing_fields(&mut self, e: ExprId, adt_ty: Ty, variant: u32, inits: &[crate::body::FieldInit]) -> Result<(), Stop> {
        let TyView::Adt(k, _) = self.view(adt_ty) else { return Ok(()) };
        let Some(adt) = self.reads.adt(k)? else { return Ok(()) };
        let Some(v) = adt.variants.get(crate::u32_to_usize(variant)) else { return Ok(()) };
        if adt.kind != AdtKind::Union {
            let declared = adt.checked_fields(v)?;
            let init_set = self.checked_init_set(e, adt_ty, inits);
            if let Some(d) = declared.iter().find(|d| !init_set.contains(d.name)) {
                self.diag(DiagCode::MissingFields, At::Expr(e), About::found_named(adt_ty, d.name));
            }
        }
        Ok(())
    }
}

/// Whether a type is `Copy` by the language, with no impl to select (the Reference, "Special
/// types and traits", "`Copy`": the numeric types, `char`, `bool`, `!`, shared references,
/// raw pointers, fn items and fn pointers; an integer or float variable is one of the numeric
/// types whatever it becomes). Every other type asks the solver.
fn language_copy(v: TyView) -> bool {
    matches!(
        v,
        TyView::Bool
            | TyView::Char
            | TyView::Int(_)
            | TyView::Uint(_)
            | TyView::Float(_)
            | TyView::Never
            | TyView::Ref(Mutbl::Not, _)
            | TyView::Ptr(..)
            | TyView::FnDef(..)
            | TyView::FnPtr(..)
            | TyView::Infer(Var { kind: VarKind::Int | VarKind::Float, .. })
    )
}

#[cfg(test)]
mod tests {
    use std::format;
    use std::string::String;
    use std::vec::Vec;

    use blaze_own::Alloc;

    use crate::body::{Expr, IntSuffix};
    use crate::diag::DiagCode;
    use crate::fixture::{Bb, Fx};
    use crate::ids::{ExprId, ItemKey, Name, UintTy};
    use crate::infer::InferCtx;
    use crate::portable::PNode;

    fn run_check(fx: &Fx, b: &Bb, owner: ItemKey, root: ExprId) -> crate::Checked<'static> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::new_in(alloc);
        match crate::check_with(&b.view(owner, root), fx, &mut cx, &crate::world::Needs::new_in(alloc), crate::machine::Plant::None, alloc).expect("check") {
            crate::Outcome::Done(c) => c,
            crate::Outcome::Need(n) => panic!("unexpected need: {n:?}"),
        }
    }

    #[test]
    fn large_struct_literal_200_fields_fru_and_accesses_are_exact_and_deterministic() {
        const N: usize = 200;
        let names: Vec<String> = (0..N).map(|i| format!("f{i}")).collect();
        let mut fx = Fx::new();
        let u8_ = fx.ty(PNode::Uint(UintTy::U8));
        let u16_ = fx.ty(PNode::Uint(UintTy::U16));
        let u32_ = fx.ty(PNode::Uint(UintTy::U32));
        let unit = fx.unit();
        let field_defs: Vec<(&str, crate::portable::PTy)> = names
            .iter()
            .enumerate()
            .map(|(i, s)| (s.as_str(), match i % 3 { 0 => u8_, 1 => u16_, _ => u32_ }))
            .collect();
        fx.strukt("Big", 0, &field_defs);
        let main = fx.func("main", 0, &[], unit, Vec::new());
        let missing_fn = fx.func("missing_fn", 0, &[], unit, Vec::new());
        fx.finish();

        // Body 1: construct 200-field struct in reverse order, update half via `..s`, and read all 200 fields.
        let mut b = Bb::new();
        let mut inits: Vec<(&str, ExprId)> = Vec::with_capacity(N);
        for i in (0..N).rev() {
            let v = match i % 3 {
                0 => b.int(Some(IntSuffix::Uint(UintTy::U8))),
                1 => b.int(Some(IntSuffix::Uint(UintTy::U16))),
                _ => b.int(Some(IntSuffix::Uint(UintTy::U32))),
            };
            inits.push((names[i].as_str(), v));
        }
        let lit = b.struct_lit(&["Big"], &inits, None);
        let s_pat = b.bind("s");
        let mut stmts = Vec::with_capacity(N + 2);
        stmts.push(b.let_(s_pat, None, lit));

        let mut fru_inits: Vec<(&str, ExprId)> = Vec::with_capacity(N / 2);
        for i in (0..N).step_by(2) {
            let v = match i % 3 {
                0 => b.int(Some(IntSuffix::Uint(UintTy::U8))),
                1 => b.int(Some(IntSuffix::Uint(UintTy::U16))),
                _ => b.int(Some(IntSuffix::Uint(UintTy::U32))),
            };
            fru_inits.push((names[i].as_str(), v));
        }
        let s_base = b.local(s_pat);
        let fru_expr = b.struct_lit(&["Big"], &fru_inits, Some(s_base));
        let s2_pat = b.bind("s2");
        stmts.push(b.let_(s2_pat, None, fru_expr));

        let mut field_exprs = Vec::with_capacity(N);
        for name in &names {
            let recv = b.local(s2_pat);
            let fe = b.e(Expr::Field { base: recv, name: Name::of(name.as_str()) });
            field_exprs.push(fe);
            stmts.push(b.semi(fe));
        }
        let root = b.block(&stmts, None);

        let c1 = run_check(&fx, &b, main, root);
        let c2 = run_check(&fx, &b, main, root);
        assert!(c1.diags.is_empty(), "expected no diags, got {:?}", c1.diags);
        // Every odd field index (1, 3, ..., 199) must be recorded in declaration order as an FRU field.
        assert_eq!(c1.fru_fields.len(), N / 2);
        for (k, &idx) in c1.fru_fields.column::<1>().iter().enumerate() {
            assert_eq!(crate::u32_to_usize(idx), k * 2 + 1);
        }
        // Every field access resolves to its exact declared type.
        let view = c1.types.view();
        for (i, &fe) in field_exprs.iter().enumerate() {
            let want = match i % 3 {
                0 => PNode::Uint(UintTy::U8),
                1 => PNode::Uint(UintTy::U16),
                _ => PNode::Uint(UintTy::U32),
            };
            assert_eq!(view.node(c1.expr_ty[fe.ix()]), Ok(want));
        }
        // Deterministic across independent runs.
        assert_eq!(c1.fields.column::<2>(), c2.fields.column::<2>());
        assert_eq!(c1.fru_fields.column::<1>(), c2.fru_fields.column::<1>());

        // Body 2: omit field `f137` and verify `MissingFields` names `f137` deterministically.
        let mut b2 = Bb::new();
        let mut partial: Vec<(&str, ExprId)> = Vec::with_capacity(N - 1);
        for i in 0..N {
            if i == 137 {
                continue;
            }
            let v = match i % 3 {
                0 => b2.int(Some(IntSuffix::Uint(UintTy::U8))),
                1 => b2.int(Some(IntSuffix::Uint(UintTy::U16))),
                _ => b2.int(Some(IntSuffix::Uint(UintTy::U32))),
            };
            partial.push((names[i].as_str(), v));
        }
        let bad_lit = b2.struct_lit(&["Big"], &partial, None);
        let st = b2.semi(bad_lit);
        let root2 = b2.block(&[st], None);
        let c_missing = run_check(&fx, &b2, missing_fn, root2);
        assert_eq!(c_missing.diags.len(), 1);
        assert_eq!(c_missing.diags[0].code, DiagCode::MissingFields);
        assert_eq!(c_missing.diags[0].name, Some(Name::of("f137")));
    }

    #[test]
    fn inline_struct_field_defaults_autofill_nominal_and_inferred_record_literals() {
        let mut fx = Fx::new();
        let str_ty = fx.ty(PNode::Str);
        let ref_str = fx.ty(PNode::Ref(crate::ids::Mutbl::Not, str_ty));
        let u16_ = fx.ty(PNode::Uint(UintTy::U16));
        let bool_ = fx.ty(PNode::Bool);
        let unit = fx.unit();

        let opts = fx.strukt("ConnectOpts", 0, &[("host", ref_str), ("port", u16_), ("tls", bool_)]);
        let opts_ty = fx.adt(opts, &[]);
        let port_default = fx.konst("ConnectOpts::port::default", u16_);
        let tls_default = fx.konst("ConnectOpts::tls::default", bool_);
        fx.set_field_defaults(opts, &[None, Some(port_default), Some(tls_default)]);

        let _connect = fx.func("connect", 0, &[opts_ty], u16_, Vec::new());
        let caller = fx.func("caller", 0, &[], unit, Vec::new());
        let bad_default = fx.konst("BadOpts::port::default", u16_);
        fx.finish();

        // 1. Blaze 2026.11: `connect(.{ host: "ix.dev" })`, `ConnectOpts { host: "ix.dev" }`,
        //    `ConnectOpts { host: "ix.dev", port: 8443 }`, and explicit `..` forms all check clean
        //    with exact `default_fields` rows.
        let mut b = Bb::new();
        b.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let host1 = b.str_();
        let inferred_lit = b.record_lit(&[("host", host1)], true);
        let connect_callee1 = b.path(&["connect"]);
        let call_inferred = b.call(connect_callee1, &[inferred_lit]);
        let s1 = b.semi(call_inferred);

        let host2 = b.str_();
        let nominal_lit = b.struct_lit(&["ConnectOpts"], &[("host", host2)], None);
        let s2 = b.semi(nominal_lit);

        let host3 = b.str_();
        let port3 = b.int(Some(IntSuffix::Uint(UintTy::U16)));
        let override_lit = b.struct_lit(&["ConnectOpts"], &[("host", host3), ("port", port3)], None);
        let s3 = b.semi(override_lit);

        let host4 = b.str_();
        let explicit_dots = b.struct_lit_defaults(&["ConnectOpts"], &[("host", host4)]);
        let s4 = b.semi(explicit_dots);

        let host5 = b.str_();
        let inferred_dots = b.record_lit_defaults(&[("host", host5)]);
        let connect_callee2 = b.path(&["connect"]);
        let call_inferred_dots = b.call(connect_callee2, &[inferred_dots]);
        let s5 = b.semi(call_inferred_dots);

        let root = b.block(&[s1, s2, s3, s4, s5], None);
        let checked = run_check(&fx, &b, caller, root);
        assert!(checked.diags.is_empty(), "expected clean check, got {:?}", checked.diags);
        assert_eq!(checked.default_fields_of(inferred_lit), (&[1u32, 2][..], &[port_default, tls_default][..]));
        assert_eq!(checked.default_fields_of(nominal_lit), (&[1u32, 2][..], &[port_default, tls_default][..]));
        assert_eq!(checked.default_fields_of(override_lit), (&[2u32][..], &[tls_default][..]));
        assert_eq!(checked.default_fields_of(explicit_dots), (&[1u32, 2][..], &[port_default, tls_default][..]));
        assert_eq!(checked.default_fields_of(inferred_dots), (&[1u32, 2][..], &[port_default, tls_default][..]));
        let inferred_def = checked
            .expr_defs
            .column::<0>()
            .binary_search(&inferred_lit)
            .ok()
            .map(|i| checked.expr_defs.column::<1>()[i]);
        assert_eq!(inferred_def, Some(crate::world::Def::Adt(opts)));
        assert_eq!(checked.types.view().node(checked.expr_ty[inferred_lit.ix()]), Ok(PNode::Adt(opts, crate::ids::List::EMPTY)));

        // 2. Omitting required `host` (no default) fails cleanly with `MissingFields` naming `host`
        //    for both `ConnectOpts { port: 8443 }` and `connect(.{ port: 8443 })`.
        let mut b_missing = Bb::new();
        b_missing.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let p_nom = b_missing.int(Some(IntSuffix::Uint(UintTy::U16)));
        let missing_nom = b_missing.struct_lit(&["ConnectOpts"], &[("port", p_nom)], None);
        let sm1 = b_missing.semi(missing_nom);
        let p_rec = b_missing.int(Some(IntSuffix::Uint(UintTy::U16)));
        let missing_rec = b_missing.record_lit(&[("port", p_rec)], true);
        let connect_callee = b_missing.path(&["connect"]);
        let call_missing = b_missing.call(connect_callee, &[missing_rec]);
        let sm2 = b_missing.semi(call_missing);
        let root_missing = b_missing.block(&[sm1, sm2], None);
        let checked_missing = run_check(&fx, &b_missing, caller, root_missing);
        assert_eq!(checked_missing.diags.len(), 2, "expected 2 MissingFields diags, got {:?}", checked_missing.diags);
        assert_eq!(checked_missing.diags[0].code, DiagCode::MissingFields);
        assert_eq!(checked_missing.diags[0].name, Some(Name::of("host")));
        assert_eq!(checked_missing.diags[1].code, DiagCode::MissingFields);
        assert_eq!(checked_missing.diags[1].name, Some(Name::of("host")));

        // 3. Wrong default value type (`port: u16 = "bad"`): checking the default constant's body
        //    against `u16` fails cleanly with `DiagCode::Mismatch`.
        let mut b_bad = Bb::new();
        b_bad.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let bad_val = b_bad.str_();
        let checked_bad = run_check(&fx, &b_bad, bad_default, bad_val);
        assert!(
            checked_bad.diags.iter().any(|d| d.code == DiagCode::Mismatch),
            "wrong default value type must report Mismatch, got {:?}",
            checked_bad.diags,
        );

        // 4. Plain Rust 2024 (`blaze_edition: None`): `ConnectOpts { host: "ix.dev" }` without `..`
        //    still emits `MissingFields` (plain Rust 2024 behavior untouched).
        let mut b_rust = Bb::new();
        b_rust.body_edition(crate::ids::Edition::E2024);
        let host_rust = b_rust.str_();
        let rust_lit = b_rust.struct_lit(&["ConnectOpts"], &[("host", host_rust)], None);
        let sr = b_rust.semi(rust_lit);
        let root_rust = b_rust.block(&[sr], None);
        let checked_rust = run_check(&fx, &b_rust, caller, root_rust);
        assert_eq!(checked_rust.diags.len(), 1, "plain Rust 2024 must still require `..` or all fields: {:?}", checked_rust.diags);
        assert_eq!(checked_rust.diags[0].code, DiagCode::MissingFields);
    }

    #[test]
    fn value_multi_spread_record_composition_inferred_checked_override_and_union() {
        use crate::ids::{IntTy, RecordSchema};
        use crate::portable::PortableTys;

        struct TestCfg;
        impl blaze_zir::body::Cfg for TestCfg {
            fn atom(&mut self, _: &str, _: Option<&str>) -> blaze_zir::body::CfgAnswer {
                blaze_zir::body::CfgAnswer::Yes
            }
        }

        struct MiniTypes<'a> {
            aliases: Vec<(Name, crate::portable::PTy)>,
            field_names: Vec<(Name, String)>,
            alloc: Alloc<'a>,
        }

        impl crate::zir::Types for MiniTypes<'_> {
            fn ty(
                &mut self,
                view: &blaze_zir::body::view::ZirBodyView<'_>,
                t: blaze_zir::body::form::TypeId,
                tys: &mut PortableTys<'_>,
            ) -> Result<crate::portable::PTy, crate::zir::Refused> {
                use blaze_zir::body::form::TypeRef;
                let range = view.site(view.type_range(t)?)?;
                match view.ty(t)? {
                    TypeRef::Record(fields) => {
                        crate::zir::lower_record_type_ref(view, fields, range, self, tys)
                    }
                    TypeRef::Union(members) => {
                        let ids = view.ids(members)?;
                        let mut out = blaze_own::Vec::with_capacity_in(ids.len(), self.alloc);
                        for &id in ids {
                            out.push(self.ty(view, blaze_zir::body::form::TypeId(id), tys)?);
                        }
                        let list = tys.intern_list(&out)?;
                        Ok(tys.intern(PNode::Union(list))?)
                    }
                    TypeRef::Path(p) => {
                        let raw = view.text_at(view.path_range(p)?)?.trim();
                        Ok(match raw {
                            "i32" => tys.intern(PNode::Int(IntTy::I32))?,
                            "u8" => tys.intern(PNode::Uint(UintTy::U8))?,
                            "u16" => tys.intern(PNode::Uint(UintTy::U16))?,
                            "bool" => tys.intern(PNode::Bool)?,
                            other => {
                                let key = Name::of(other);
                                if let Some(&(_, ty)) = self.aliases.iter().find(|&&(nm, _)| nm == key) {
                                    ty
                                } else {
                                    return Err(crate::zir::Refused::Form { what: "unknown path", range });
                                }
                            }
                        })
                    }
                    TypeRef::Ref { .. } | TypeRef::OutRef { .. } | TypeRef::Ptr { .. } | TypeRef::Tuple(..)
                    | TypeRef::Array { .. } | TypeRef::Slice(..) | TypeRef::FnPtr { .. } | TypeRef::Dyn(..)
                    | TypeRef::Impl(..) | TypeRef::Never | TypeRef::Infer | TypeRef::Macro(..)
                    | TypeRef::For { .. } | TypeRef::Pat { .. } | TypeRef::InRegion { .. }
                    | TypeRef::Refined { .. } | TypeRef::Error => Err(crate::zir::Refused::Form { what: "unsupported type", range }),
                }
            }

            fn repeat_len(
                &mut self,
                view: &blaze_zir::body::view::ZirBodyView<'_>,
                len: ExprId,
            ) -> Result<u64, crate::zir::Refused> {
                Err(crate::zir::Refused::Form { what: "unused", range: view.site(view.expr_range(len)?)? })
            }

            fn const_arg(
                &mut self,
                view: &blaze_zir::body::view::ZirBodyView<'_>,
                c: blaze_zir::body::form::ConstIdx,
                _tys: &mut PortableTys<'_>,
            ) -> Result<crate::portable::PTy, crate::zir::Refused> {
                Err(crate::zir::Refused::Form { what: "unused", range: view.site(view.const_range(c)?)? })
            }

            fn note_record_field_name(&mut self, name: Name, text: &str) {
                if !self.field_names.iter().any(|(nm, _)| *nm == name) {
                    self.field_names.push((name, String::from(text)));
                }
            }

            fn record_field_name(&self, name: Name) -> Option<&str> {
                self.field_names.iter().find(|(nm, _)| *nm == name).map(|(_, s)| s.as_str())
            }
        }

        let alloc = blaze_own::testing::heap().alloc();

        // Shared types: A = { a: i32, b: u8 }, B = { b: bool, z: u16 }, Merged = { a: i32, b: bool, c: i32, z: u16 }.
        let mut fx = Fx::new();
        let i32_t = fx.ty(PNode::Int(IntTy::I32));
        let u8_t = fx.ty(PNode::Uint(UintTy::U8));
        let u16_t = fx.ty(PNode::Uint(UintTy::U16));
        let bool_t = fx.ty(PNode::Bool);

        let a_ty = fx.record(&[("a", i32_t), ("b", u8_t)]);
        let b_ty = fx.record(&[("b", bool_t), ("z", u16_t)]);
        let merged_ty = fx.record(&[("a", i32_t), ("b", bool_t), ("c", i32_t), ("z", u16_t)]);
        let ab_only_ty = fx.record(&[("a", i32_t), ("b", bool_t), ("z", u16_t)]);
        let narrow_a_ty = fx.record(&[("a", i32_t)]);
        let cd_ty = fx.record(&[("c", bool_t), ("d", i32_t)]);
        let c_only_ty = fx.record(&[("c", bool_t)]);
        let union_list = fx.t.intern_list(&[narrow_a_ty, cd_ty]).expect("union list");
        let union_ty = fx.ty(PNode::Union(union_list));

        let fn_checked = fx.func("checked_merge", 0, &[a_ty, b_ty], merged_ty, Vec::new());
        let fn_inferred = fx.func("inferred_merge", 0, &[a_ty, b_ty], bool_t, Vec::new());
        let fn_ab_only = fx.func("ab_only", 0, &[a_ty, b_ty], ab_only_ty, Vec::new());
        let fn_tuple_err = fx.func("tuple_err", 0, &[a_ty, b_ty], ab_only_ty, Vec::new());
        let fn_union = fx.func("in_union", 0, &[c_only_ty], union_ty, Vec::new());
        fx.finish();

        let check_src = |src: &str, owner: ItemKey| -> (ExprId, crate::Checked<'static>) {
            let lowered = blaze_zir::body::lower_body_with_extensions(
                src,
                blaze_surface::Edition::E2024,
                blaze_zir::Extensions::ALL_BLAZE,
                &mut TestCfg,
                &mut blaze_zir::body::NoModule,
                alloc,
            )
            .expect("body lowers");
            let mut body_tys = PortableTys::new_in(alloc);
            let mut env = MiniTypes { aliases: Vec::new(), field_names: Vec::new(), alloc };
            let tb = with alloc = alloc { crate::zir::to_typeck(&lowered.view(), owner, &mut body_tys, &mut env) }
                .expect("to_typeck");
            let root = tb.root;
            let mut cx = InferCtx::new_in(alloc);
            let checked = match crate::check_with(
                &tb.view(body_tys.view()),
                &fx,
                &mut cx,
                &crate::world::Needs::new_in(alloc),
                crate::machine::Plant::None,
                alloc,
            )
            .expect("check_with")
            {
                crate::Outcome::Done(c) => c,
                crate::Outcome::Need(n) => panic!("unexpected need: {n:?}"),
            };
            (root, checked)
        };

        // 1. Checked against expected return type with right-overrides-left (`b.b: bool` overrides `a.b: u8`) + explicit `c: 3`.
        let (_, c1) = check_src("fn checked_merge(a: A, b: B) { .{ ..a, ..b, c: 3 } }", fn_checked);
        assert!(c1.diags.is_empty(), "checked multi-spread failed: {:?}", c1.diags);

        // 2. Pure inference `.{ ..a, ..b, c: 3 }`: verify `r.b` has type `bool` (b overrode a!) and `r.c` has type `i32`.
        let (_, c2) = check_src("fn inferred_merge(a: A, b: B) { let r = .{ ..a, ..b, c: 3 }; let _c: i32 = r.c; r.b }", fn_inferred);
        assert!(c2.diags.is_empty(), "inferred multi-spread failed: {:?}", c2.diags);

        // 3. Two-spread merge `.{ ..a, ..b }` with no explicit fields; verify exact merged schema & field types.
        let (root3, c3) = check_src("fn ab_only(a: A, b: B) { .{ ..a, ..b } }", fn_ab_only);
        assert!(c3.diags.is_empty(), "two-spread merge failed: {:?}", c3.diags);
        let tv3 = c3.types.view();
        let PNode::Record(schema3, flist3) = tv3.node(c3.expr_ty[root3.ix()]).expect("root record") else {
            panic!("expected merged PNode::Record");
        };
        assert_eq!(
            tv3.record_names(schema3),
            Some(&[Name::of("a"), Name::of("b"), Name::of("z")][..]),
        );
        let want_schema = RecordSchema::of_sorted_names(&[Name::of("a"), Name::of("b"), Name::of("z")]);
        assert_eq!(schema3, want_schema);
        assert_eq!(tv3.list(flist3).expect("field tys").len(), 3);

        // 4. User-written `.{ ..(a, b) }` (single spread of a tuple) must STILL be rejected with Mismatch!
        let (_, c4) = check_src("fn tuple_err(a: A, b: B) { .{ ..(a, b) } }", fn_tuple_err);
        assert!(
            c4.diags.iter().any(|d| d.code == DiagCode::Mismatch),
            "single spread of tuple `.{{ ..(a, b) }}` must emit Mismatch, got {:?}",
            c4.diags,
        );

        // 5. Multi-spread / extended record inside structural union `{ ..A, -b } | { ..C, d: i32 }`.
        let (_, c5) = check_src("fn in_union(c: C) { .{ ..c, ..c, d: 7 } }", fn_union);
        assert!(c5.diags.is_empty(), "multi-spread inside structural union failed: {:?}", c5.diags);
    }
}
