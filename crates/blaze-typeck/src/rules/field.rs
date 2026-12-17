//! Field access, tuple indexing and indexing.
//!
//! Follows rustc_hir_typeck/src/expr.rs (`check_expr_field`, `check_field`, `ban_nonexisting_field`)
//! and place_op.rs (`lookup_indexing`, `try_index_step`, `try_overloaded_place_op`); Relax maps
//! them in typeck.rs (`check_field_access`, `check_index`) and typeck/place.rs.
//!
//! A field: the base is checked with no expectation and resolved structurally; autoderef finds
//! the first step that is a struct or union with that field (a tuple with that index), and the
//! derefs to it are the base's adjustments. A primitive at step 0 is E0610, else E0609.
//!
//! An index: base, then index, each with no expectation. At each autoderef step of the base
//! (then the array's slice), the builtin case first (an array or slice indexed by `usize` or an
//! integer variable, which becomes `usize`), then `Index` through the solver at `[step.ty, idx]`,
//! then overloaded `Index` with index-argument coercion (`try_overloaded_place_op` +
//! `demand_coerce`: a unique constrained index shape such as `BTreeMap<(u64, u64), u32>`
//! selecting `Index<&(u64, u64)>` via `Borrow`, or `Index<&str>`, coerces `index` to it, e.g.
//! `&&(u64, u64) -> &(u64, u64)` or `&String -> &str`) before advancing to the next autoderef
//! step, its `Output` the type. None at all is E0608. In a mutable place, the base's overloaded
//! derefs become `DerefMut` and an overloaded index itself `IndexMut` after the walk
//! (rules/mut_places.rs, rustc's `convert_place_derefs_to_mutable`; `Checked::index_mut`).
//!
//! Privacy: autoderef passes a field the body may not name ([`World::member_visible`]) to find
//! a visible one of the name at a later step. If none is found, report E0616 and use the
//! first private field's type for recovery. `offset_of!` reports E0616 immediately.

use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Malformed, ParamSite, Stop};
use crate::ids::{ExprId, ItemKey, LangItem, Name};
use crate::machine::{Expectation, Flow, Frame, Lower, Machine, Then};
use crate::ty::{Cause, Goal, Ty, TyView, TypeCtx, Var, VarKind};
use crate::world::{Adt, AdtKind, World};

impl<'b, 'w, 'c, W: World, C: TypeCtx> Machine<'b, 'w, 'c, '_, W, C> {
    /// The ADT a field access reads. Under the planted bug it bypasses the recorder.
    fn field_adt(&mut self, k: ItemKey) -> Result<Option<Adt<'w>>, Stop> {
        #[cfg(test)]
        if self.plant == crate::machine::Plant::PeekFields {
            return self
                .reads
                .peek_unrecorded_adt(k)
                .map_err(|_| Stop::Need(crate::world::Question::Adt(k)));
        }
        self.reads.adt(k)
    }

    pub(crate) fn expr_field(&mut self, f: Frame, e: ExprId, base: ExprId, name: Name) -> Result<Flow, Stop> {
        self.field_like(f, e, base, Some(name), 0)
    }

    pub(crate) fn expr_tuple_field(&mut self, f: Frame, e: ExprId, base: ExprId, index: u32) -> Result<Flow, Stop> {
        self.field_like(f, e, base, None, index)
    }

    /// A named field when `name` is given, else tuple field `index` (which a tuple struct's
    /// fields also answer, their names being their indices in the lowering).
    fn field_like(&mut self, f: Frame, e: ExprId, base: ExprId, name: Option<Name>, index: u32) -> Result<Flow, Stop> {
        if f.state == 0 {
            self.resume(f, 1)?;
            self.push_expr(base, Expectation::None, Then::Nothing)?;
            return Ok(Flow::Wait);
        }
        let base_ty = self.structurally_resolve(self.ret, At::Expr(base))?;
        if self.is_err(base_ty) {
            return Ok(Flow::Done(self.common.err));
        }
        let (steps, limit) = self.autoderef(base_ty, false)?;
        let mut first_private = None;
        for (i, step) in steps.iter().enumerate() {
            let found = match self.view(step.ty) {
                TyView::Tuple(l) if name.is_none() => {
                    if index < self.ty.list_len(l) { Some((self.ty.list_get(l, index), 0, index, false)) } else { None }
                }
                TyView::Record(schema, l) if name.is_some() => {
                    if let Some(want) = name {
                        if let Some(at) = self.record_field_index(schema, want).filter(|&at| at < self.ty.list_len(l)) {
                            Some((self.ty.list_get(l, at), 0, at, false))
                        } else if let Some((ty, at)) = self.open_record_tail_field(step.ty, want)? {
                            Some((ty, 0, at, false))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                TyView::Adt(k, args) => {
                    let Some(adt) = self.field_adt(k)? else { continue };
                    if !matches!(adt.kind, AdtKind::Struct | AdtKind::Union) {
                        None
                    } else {
                        let want = name.unwrap_or(Name::of_index(index));
                        let v = adt.variants.first().ok_or(CheckError::Malformed(Malformed::List {
                            column: "ADT variants", start: 0, len: 1,
                        }))?;
                        let fields = adt.checked_fields(v)?;
                        match self.find_adt_field(k, 0, fields, want).map(|idx| idx as usize) {
                            Some(at) => {
                                let &field = fields.get(at).ok_or(CheckError::Malformed(Malformed::List {
                                    column: "ADT fields", start: at as u32, len: 1,
                                }))?;
                                // Skip inaccessible fields of wrapper structs (e.g.
                                // `ManuallyDrop<ScopeGuard<T, F>>::value` is private in `core`, so
                                // autoderef must continue to `ScopeGuard::value: T`). Remember the
                                // first private match: if no later deref step has a visible
                                // field of that name, it is E0616 there.
                                if !self.reads.member_visible(k, want)? {
                                    if first_private.is_none() {
                                        first_private = Some((i, k, args, at, adt, field));
                                    }
                                    None
                                } else {
                                    let ty = self.lower(adt.types, field.ty, Lower::Args(args), Cause::Expr(e)).map_err(|err| match err {
                                        Stop::Error(CheckError::Malformed(Malformed::Param { index, args, site: ParamSite::Lower { at: Some(at) } })) => {
                                            let site = ParamSite::Field { owner: self.body.owner, expr: e, adt: k, field: field.name, at };
                                            Stop::Error(CheckError::Malformed(Malformed::Param { index, args, site }))
                                        }
                                        other => other,
                                    })?;
                                    Some((ty, 0, at as u32, adt.kind == AdtKind::Union))
                                }
                            }
                            None => None,
                        }
                    }
                }
                TyView::Tuple(_) | TyView::Record(..) | TyView::Bool | TyView::Char | TyView::Int(_)
                | TyView::Uint(_) | TyView::Float(_) | TyView::Str | TyView::Never | TyView::Union(_)
                | TyView::Ref(..) | TyView::OutRef(_) | TyView::Ptr(..) | TyView::Array(..) | TyView::Slice(_)
                | TyView::Pat(..) | TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Closure(..)
                | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(_)
                | TyView::Alias { .. } | TyView::Opaque(..) | TyView::Infer(_) | TyView::Error
                | TyView::ConstValue { .. } | TyView::ConstParam(_) | TyView::ConstInfer(_) | TyView::Dynamic(_)
                | TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(_) | TyView::Foreign(_) => None,
            };
            if let Some((ty, variant, at, union_)) = found {
                self.adjust_autoderef(base, &steps, i);
                self.fields.push((e, variant, at));
                if union_ {
                    // Read by the unsafety pass (rules/unsafety.rs): a union's field read is
                    // `unsafe`, its write is not. Pushed in walk order, sorted there.
                    self.union_fields.push(e);
                }
                return Ok(Flow::Done(ty));
            }
        }
        if let Some((i, k, args, at, adt, field)) = first_private {
            // E0616 (rustc's `ban_private_field_access`: "field `{}` of {} `{}` is private"):
            // autoderef found the field only where the body may not name it (the Reference,
            // "Visibility and privacy"). The field's type is still given, so one private
            // access reports once and nothing after it cascades.
            self.diag(DiagCode::PrivateField, At::Expr(e), About::found_named(steps[i].ty, field.name));
            let ty = self.lower(adt.types, field.ty, Lower::Args(args), Cause::Expr(e)).map_err(|err| match err {
                Stop::Error(CheckError::Malformed(Malformed::Param { index, args, site: ParamSite::Lower { at: Some(at) } })) => {
                    let site = ParamSite::Field { owner: self.body.owner, expr: e, adt: k, field: field.name, at };
                    Stop::Error(CheckError::Malformed(Malformed::Param { index, args, site }))
                }
                other => other,
            })?;
            self.adjust_autoderef(base, &steps, i);
            self.fields.push((e, 0, at as u32));
            if adt.kind == AdtKind::Union {
                self.union_fields.push(e);
            }
            return Ok(Flow::Done(ty));
        }
        let primitive = !matches!(self.view(base_ty), TyView::Adt(..) | TyView::Record(..) | TyView::Ref(..) | TyView::Param(_));
        let code = if limit {
            DiagCode::RecursionLimit
        } else if primitive && name.is_some() {
            DiagCode::PrimitiveField
        } else {
            DiagCode::NoField
        };
        self.diag(code, At::Expr(e), About::found_maybe_named(base_ty, name));
        Ok(Flow::Done(self.common.err))
    }

    /// `offset_of!(T, a.b.0)` (the pinned library's `core::mem::offset_of!`: "Expands to the
    /// offset in bytes of a field from the beginning of the given type. The type may be a
    /// `struct`, `enum`, `union`, or tuple. The field may be a nested field (`field1.field2`),
    /// but not an array index ... The offset is returned as a `usize`"; `offset_of_enum`:
    /// "allows `enum` variants to be traversed as if they were fields"): `usize`. Each step is
    /// looked up on the type the step before reached, with no autoderef (a reference's
    /// pointee is not inside it); a step that type lacks is E0609 naming the type and the
    /// step, as is a path that ends on a variant. A struct's or union's field the body may not
    /// name ([`World::member_visible`], the Reference, "Visibility and privacy": a private
    /// field is visible in its module and those under it) is E0616 naming the type and the
    /// step (rustc's `check_expr_offset_of`: "field `{}` of {} `{}` is private"). An enum
    /// variant's fields are as public as the enum, so none is asked. The value is the
    /// layout's, not this crate's.
    pub(crate) fn expr_offset_of(&mut self, e: ExprId, ty: crate::PTy, fields: crate::List) -> Result<Flow, Stop> {
        let at = At::Expr(e);
        let usize_ = self.common.usize_;
        let mut cur = self.lower_body_ty(ty, at)?;
        let steps = self.body.segment_list(fields)?;
        // The variant the step before named, when it named one of an enum's.
        let mut variant: Option<usize> = None;
        for s in steps {
            let want = s.name;
            let here = self.structurally_resolve(cur, at)?;
            if self.is_err(here) {
                return Ok(Flow::Done(usize_));
            }
            let next = match self.view(here) {
                TyView::Tuple(l) if variant.is_none() => {
                    let n = self.ty.list_len(l);
                    (0..n).find(|&i| Name::of_index(i) == want).map(|i| self.ty.list_get(l, i))
                }
                TyView::Record(schema, l) if variant.is_none() => {
                    match self
                        .record_field_index(schema, want)
                        .filter(|&i| i < self.ty.list_len(l))
                        .map(|i| self.ty.list_get(l, i))
                    {
                        Some(ty) => Some(ty),
                        None => self.open_record_tail_field(here, want)?.map(|(ty, _)| ty),
                    }
                }
                TyView::Adt(k, args) => match self.field_adt(k)? {
                    Some(adt) if adt.kind == AdtKind::Enum && variant.is_none() => {
                        if let Some(i) = self.find_adt_variant(k, adt.variants, want) {
                            variant = Some(i as usize);
                            continue;
                        }
                        None
                    }
                    Some(adt) => {
                        let var_idx = variant.unwrap_or(0);
                        let v = adt.variants.get(var_idx).ok_or(CheckError::Malformed(Malformed::List {
                            column: "ADT variants", start: var_idx as u32, len: 1,
                        }))?;
                        let fs = adt.checked_fields(v)?;
                        match self.find_adt_field(k, var_idx as u32, fs, want).map(|i| i as usize) {
                            Some(_) if adt.kind != AdtKind::Enum && !self.reads.member_visible(k, want)? => {
                                // E0616: a field the body may not name. Not autoderef's
                                // case: no later step can have it instead.
                                self.diag(DiagCode::PrivateField, at, About::found_named(here, want));
                                return Ok(Flow::Done(usize_));
                            }
                            Some(i) => {
                                variant = None;
                                let field = fs.get(i).ok_or(CheckError::Malformed(Malformed::List {
                                    column: "ADT fields", start: i as u32, len: 1,
                                }))?;
                                Some(self.lower(adt.types, field.ty, Lower::Args(args), Cause::Expr(e))?)
                            }
                            None => None,
                        }
                    }
                    None => None,
                },
                TyView::Tuple(_) | TyView::Record(..) | TyView::Bool | TyView::Char | TyView::Int(_)
                | TyView::Uint(_) | TyView::Float(_) | TyView::Str | TyView::Never | TyView::Union(_)
                | TyView::Ref(..) | TyView::OutRef(_) | TyView::Ptr(..) | TyView::Array(..) | TyView::Slice(_)
                | TyView::Pat(..) | TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Closure(..)
                | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(_)
                | TyView::Alias { .. } | TyView::Opaque(..) | TyView::Infer(_) | TyView::Error
                | TyView::ConstValue { .. } | TyView::ConstParam(_) | TyView::ConstInfer(_) | TyView::Dynamic(_)
                | TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(_) | TyView::Foreign(_) => None,
            };
            match next {
                Some(t) => cur = t,
                None => {
                    self.diag(DiagCode::NoField, at, About::found_named(here, want));
                    return Ok(Flow::Done(usize_));
                }
            }
        }
        if variant.is_some() {
            // `offset_of!(E, V)`: a variant is no field.
            let last = steps.last().map(|s| s.name);
            self.diag(DiagCode::NoField, at, About::found_maybe_named(cur, last));
        }
        Ok(Flow::Done(usize_))
    }

    pub(crate) fn expr_index(&mut self, mut f: Frame, e: ExprId, base: ExprId, index: ExprId) -> Result<Flow, Stop> {
        match f.state {
            0 => {
                self.resume(f, 1)?;
                self.push_expr(base, Expectation::None, Then::Nothing)?;
                Ok(Flow::Wait)
            }
            1 => {
                f.t = self.ret;
                self.resume(f, 2)?;
                self.push_expr(index, Expectation::None, Then::Nothing)?;
                Ok(Flow::Wait)
            }
            _ => {
                let idx = self.ret;
                let base_ty = self.structurally_resolve(f.t, At::Expr(base))?;
                if self.is_err(base_ty) {
                    return Ok(Flow::Done(self.common.err));
                }
                let (mut steps, _limit) = self.autoderef(base_ty, false)?;
                if let Some(last) = steps.last().copied() {
                    if let TyView::Array(elem, _) = self.view(last.ty) {
                        let slice = self.mk(TyView::Slice(elem))?;
                        steps.push(crate::machine::Step { ty: slice, overloaded: false });
                    }
                }
                let index_trait = self.lang(LangItem::Index)?;
                for i in 0..steps.len() {
                    let step = steps[i];
                    if let Some(elem) = self.builtin_index(step.ty, idx)? {
                        // An array is indexed at its own step, so the slice step is never
                        // reached by the builtin case.
                        self.adjust_autoderef(base, &steps, i);
                        self.check_index_for_soa_bounds(e, base, index, idx)?;
                        return Ok(Flow::Done(elem));
                    }
                    if let Some(tr) = index_trait {
                        let args = self.mk_list(&[step.ty, idx])?;
                        if self.ty.may_hold(Goal::Trait { trait_: tr, args }, &mut self.reads)? {
                            self.register_trait(tr, args, Cause::Expr(e))?;
                            let out = self.finish_overloaded_index(e, base, &steps, i, tr, args)?;
                            self.check_index_for_soa_bounds(e, base, index, idx)?;
                            return Ok(Flow::Done(out));
                        }
                        if let Some(out) = self.try_coerced_index(e, base, index, &steps, i, tr, idx)? {
                            self.check_index_for_soa_bounds(e, base, index, idx)?;
                            return Ok(Flow::Done(out));
                        }
                    }
                }
                if index_trait.is_none() {
                    self.missing_lang(LangItem::Index, At::Expr(e));
                    return Ok(Flow::Done(self.common.err));
                }
                self.diag(DiagCode::CantIndex, At::Expr(e), About::found(base_ty));
                Ok(Flow::Done(self.common.err))
            }
        }
    }

    /// Commits an overloaded `Index` match at autoderef step `i` and projects `Index::Output`.
    fn finish_overloaded_index(
        &mut self,
        e: ExprId,
        base: ExprId,
        steps: &[crate::machine::Step],
        i: usize,
        tr: ItemKey,
        args: crate::ty::TyList,
    ) -> Result<Ty, Stop> {
        self.adjust_autoderef(base, steps, i);
        let out_name = Name::of("Output");
        let out = self.project(tr, args, out_name, Cause::Expr(e))?;
        self.projected.push((e, tr, Some(out_name), args));
        Ok(out)
    }

    /// Tries overloaded `Index` at autoderef step `i` with coercion of `index` (`idx`) to the
    /// index type constrained by `step.ty: Index<?Idx>` (rustc `place_op.rs`
    /// `try_overloaded_place_op` + `demand_coerce`): e.g. `BTreeMap<(u64, u64), u32>[k]` where
    /// `k: &&(u64, u64)` (`(u64, u64): Borrow<?Q>` uniquely fixes `?Q = (u64, u64)` and `&&K`
    /// deref-coerces to `&K`) or `StrMap[&owned_str]` (`&String -> &str`). Rejects and rolls back
    /// cleanly when `?Idx` remains an unconstrained inference variable (e.g. multiple competing
    /// `Index` impls on `Vec<T>`/`[T]`), when `idx` does not coerce, or when `Index` cannot hold
    /// at the coerced type.
    fn try_coerced_index(
        &mut self,
        e: ExprId,
        base: ExprId,
        index: ExprId,
        steps: &[crate::machine::Step],
        i: usize,
        tr: ItemKey,
        idx: Ty,
    ) -> Result<Option<Ty>, Stop> {
        let Some(&step) = steps.get(i) else {
            return Ok(None);
        };
        if self.is_err(idx) {
            return Ok(None);
        }
        self.commit_if(|m| {
            let idx_var = m.fresh()?;
            let args = m.mk_list(&[step.ty, idx_var])?;
            if !m.ty.may_hold(Goal::Trait { trait_: tr, args }, &mut m.reads)? {
                return Ok(None);
            }
            m.register_trait(tr, args, Cause::Expr(e))?;
            m.ty.select_where_possible(&mut m.reads)?;
            let expected_idx = m.ty.resolve(idx_var)?;
            if matches!(m.view(expected_idx), TyView::Infer(_)) {
                return Ok(None);
            }
            let expected_idx = if m.ty.ty_flags(expected_idx).has(crate::ty::TyFlags::HAS_ALIAS) {
                m.try_structurally_resolve(expected_idx)?
            } else {
                expected_idx
            };
            if matches!(m.view(expected_idx), TyView::Infer(_)) {
                return Ok(None);
            }
            if !m.coerce(Some(index), idx, expected_idx, false)? {
                return Ok(None);
            }
            let final_idx = m.ty.resolve(expected_idx)?;
            let final_args = m.mk_list(&[step.ty, final_idx])?;
            if !m.ty.may_hold(Goal::Trait { trait_: tr, args: final_args }, &mut m.reads)? {
                return Ok(None);
            }
            Ok(Some(m.finish_overloaded_index(e, base, steps, i, tr, final_args)?))
        })
    }

    /// `builtin_index`: an array or slice by `usize`, an integer variable, or a `LenRefinedIdx`
    /// (`usize is 0..LEN` interned as `TyView::Pat`).
    fn builtin_index(&mut self, base: Ty, idx: Ty) -> Result<Option<Ty>, Stop> {
        let (TyView::Array(elem, _) | TyView::Slice(elem)) = self.view(base) else { return Ok(None) };
        let usize_ = self.common.usize_;
        let index = self.view(idx);
        let ok = if let TyView::Uint(crate::ids::UintTy::Usize) = index {
            true
        } else if let TyView::Infer(Var { kind: VarKind::Int, .. }) = index {
            self.unify(idx, usize_)?
        } else if let TyView::Pat(pat_base, _) = index {
            let resolved = self.ty.shallow_resolve(pat_base);
            self.decode_len_refined_idx(idx).is_some()
                && matches!(self.view(resolved), TyView::Uint(crate::ids::UintTy::Usize))
        } else {
            false
        };
        Ok(if ok { Some(elem) } else { None })
    }
}
