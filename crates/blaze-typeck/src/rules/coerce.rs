//! Coercions at a single site.
//!
//! Follows rustc_hir_typeck/src/coercion.rs, `Coerce::coerce` and its order: error types pass;
//! `!` becomes any type (`NeverToAny`, the target recorded as diverging when it is a variable);
//! from an unresolved variable, unify; then `coerce_unsized` in its own snapshot; then by the
//! target (`coerce_raw_ptr`, `coerce_borrowed_pointer`); then by the source (`coerce_from_fn_item`;
//! a fn pointer or closure source unifies here); else unify. Unsizing first was checked against
//! Relax's port of coercion.rs @8d1a764: types/src/typeck.rs `coerce` ("coercion.rs coerce:
//! unsizing is tried first": never, then `coerce_unsized`, then the reference arms, then fn
//! items) and types/src/typeck/coerce_unsized.rs (`coerce_unsized`).
//!
//! Unsizing (`coerce_unsized`): `[T; N]` to `[T]` behind a reference or pointer by unification;
//! to a `dyn` pointee, and between two instances of one struct whose tail unsizes, by the
//! solver's `Unsize`; one ADT's two instances (`Box`, `Pin<Box<_>>`)
//! by `CoerceUnsized`; each goal asked in a probe, then registered. Said where it differs: two
//! unresolved variables unify instead of registering a `Coerce` predicate. A closure that
//! captures nothing coerces to a fn pointer (`ClosureFnPointer`).

use crate::columns::AdjustKind;
use crate::diag::{At, DiagCode, PendingDiag, PendingGoal};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, FnPtrHeader, ItemKey, LangItem, Mutbl, Name, RecordSchema, Safety};
use crate::machine::Machine;
use crate::ty::{Cause, Goal, Ty, TyList, TyView, TypeCtx};
use crate::world::World;

const MAX_DYN_WALK: usize = 256;

/// Deduplicate before enqueueing. A wide list of repeated arguments costs
/// one queue slot, while distinct children cannot grow it past the walk limit.
fn queue_dyn_node<T: Copy + Eq + core::hash::Hash>(
    work: &mut blaze_own::cap::Vec<T>,
    visited: &mut blaze_hash::HashSet<T, blaze_own::Alloc<'_>>,
    node: T,
    alloc: blaze_own::Alloc<'_>,
) -> Result<bool, Stop> {
    if !visited.insert(node) {
        return Ok(true);
    }
    if work.len() >= MAX_DYN_WALK {
        return Ok(false);
    }
    with alloc = alloc { work.try_push(node) }.map_err(|r| table_alloc(r.why))?;
    Ok(true)
}

#[derive(Clone, Copy)]
enum Unsizing {
    Adjust,
    Diagnosed,
    ProjectionMismatch(PendingDiag),
}

enum UnsizeShape {
    Pointer { source: Ty, target: Ty, mutbl: Mutbl, raw: bool },
    Adt(TyList),
    Unresolved,
}

/// Classify the outer constructors before taking a snapshot. Keep uncertain
/// heads on the speculative path and leave all pointee work inside it.
fn unsize_shape(a: TyView, b: TyView) -> Option<UnsizeShape> {
    use TyView::{Adt, Alias, ConstInfer, ConstParam, Error, Infer, Opaque, Param, Ptr, Ref};
    if let (Ref(ma, source), Ref(mb, target) | Ptr(mb, target)) | (Ptr(ma, source), Ptr(mb, target)) = (a, b) {
        if ma == Mutbl::Not && mb == Mutbl::Mut {
            return None;
        }
        return Some(UnsizeShape::Pointer { source, target, mutbl: mb, raw: matches!(b, Ptr(..)) });
    }
    if let (Adt(ka, _), Adt(kb, args)) = (a, b) {
        return (ka == kb).then_some(UnsizeShape::Adt(args));
    }
    let unresolved = |t| matches!(t, Alias { .. } | Infer(_) | Param(_) | ConstInfer(_) | ConstParam(_) | Opaque(..) | Error);
    (unresolved(a) || unresolved(b)).then_some(UnsizeShape::Unresolved)
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    fn push_adjustment(&mut self, kind: AdjustKind, target: Ty) -> Result<(), CheckError> {
        with alloc = self.alloc { self.deferred.value_mut().adj_scratch.try_push((kind, target)) }
            .map_err(|r| table_alloc(r.why))
    }

    /// Coerces `a` to `b`, recording the adjustments on `e`. `false`: they do not coerce, and
    /// nothing was bound.
    pub(crate) fn coerce(&mut self, e: Option<ExprId>, a: Ty, b: Ty, two_phase: bool) -> Result<bool, Stop> {
        let mut a = self.ty.shallow_resolve(a);
        let mut b = self.ty.shallow_resolve(b);
        if matches!(self.view(a), TyView::Alias { .. })
            || (matches!(self.view(a), TyView::Infer(_))
                && matches!(
                    self.view(b),
                    TyView::Ref(..) | TyView::Ptr(..) | TyView::FnPtr(..) | TyView::Union(..) | TyView::Record(..) | TyView::Adt(..)
                ))
        {
            a = self.try_structurally_resolve(a)?;
        }
        if matches!(self.view(b), TyView::Alias { .. }) {
            b = self.try_structurally_resolve(b)?;
        }
        if self.is_err(a) || self.is_err(b) {
            self.unify(a, b)?;
            return Ok(true);
        }
        if self.is_never(a) {
            if let Some(e) = e {
                self.adjust.push((e, AdjustKind::NeverToAny, b));
            }
            if self.is_ty_var(b) && self.active_inferred_err_var() != Some(b) {
                self.diverging.try_push(b).map_err(|r| table_alloc(r.why))?;
            }
            return Ok(true);
        }
        if self.active_inferred_err_var() == Some(b) {
            with alloc = self.alloc { self.deferred.value_mut().inferred_err_coercions.try_push((e, a)) }.map_err(|r| table_alloc(r.why))?;
            return Ok(true);
        }
        if self.is_ty_var(a) {
            return self.unify(a, b);
        }
        let cause = e.map_or(Cause::Body, Cause::Expr);
        // Literal membership is evidence about this expression only. The
        // reverse LUB probe reuses one type proof for all previous arms.
        if let TyView::Pat(base, ranges) = self.view(b) {
            if a != b && self.body.package_edition().allows_pattern_widening()
                && self.commit_if(|m| -> Result<_, Stop> {
                    Ok(m.refinement_accepts(a, base, ranges, cause)?.then_some(()))
                })?.is_some()
            {
                return Ok(true);
            }
        }
        let got = self.commit_if(|m| m.try_coerce(a, b, two_phase, cause))?;
        if got.is_none() {
            return Ok(false);
        }
        if let Some(e) = e {
            for &(kind, target) in self.deferred.adj_scratch.iter() {
                self.adjust.push((e, kind, target));
            }
        }
        self.deferred.value_mut().adj_scratch.clear();
        Ok(true)
    }

    fn unify_some(&mut self, a: Ty, b: Ty) -> Result<Option<()>, Stop> {
        Ok(if self.unify(a, b)? { Some(()) } else { None })
    }

    /// `Coerce::coerce` past its first cases: the adjustments are left in `adj_scratch` for the
    /// caller to record (on one source here; on every earlier source of a site in
    /// rules/coerce_lub.rs `lub_earlier_to_new`). Run inside `commit_if`.
    pub(crate) fn try_coerce(&mut self, a: Ty, b: Ty, two_phase: bool, cause: Cause) -> Result<Option<()>, Stop> {
        self.deferred.value_mut().adj_scratch.clear();
        let Some(shape) = unsize_shape(self.view(a), self.view(b)) else {
            return self.coerce_without_unsizing(a, b, two_phase, cause);
        };
        let mismatch = match self.commit_if(|m| m.coerce_unsized(a, b, shape, cause))? {
            Some(Unsizing::Adjust | Unsizing::Diagnosed) => return Ok(Some(())),
            Some(Unsizing::ProjectionMismatch(diag)) => diag,
            None => return self.coerce_without_unsizing(a, b, two_phase, cause),
        };
        // An ordinary deref coercion can reach the target even when unsizing the
        // original pointee fails one of its associated-type equalities.
        if self.commit_if(|m| m.coerce_without_unsizing(a, b, two_phase, cause))?.is_none() {
            self.errors = self.errors.checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
            self.diags.try_push(mismatch).map_err(|r| table_alloc(r.why))?;
        }
        Ok(Some(()))
    }

    /// Even with an empty environment an async closure uses the coroutine calling
    /// convention. Both single-site coercions and branch joins need this gate.
    pub(super) fn can_reify_closure(&mut self, c: ExprId) -> Result<bool, Stop> {
        if !matches!(self.body.expr(c)?, crate::body::Expr::Closure { is_async: false, .. }) {
            return Ok(false);
        }
        self.captures_nothing(c)
    }

    // TyView omits the effects and binder arity. Check the complete headers
    // directionally, then unify just the inputs and output under one binder.
    fn coerce_fn_signature(
        &mut self, source: Ty, target: Ty, list: TyList, header: FnPtrHeader,
    ) -> Result<bool, Stop> {
        let source = self.ty.shallow_resolve(source);
        let target = self.ty.shallow_resolve(target);
        let (Some(src), Some(dst)) = (self.ty.fn_ptr_header(source), self.ty.fn_ptr_header(target)) else {
            return Ok(false);
        };
        if blaze_ty::effect_ty::fn_ptr_coerces(src, dst).is_err() {
            return Ok(false);
        }
        let widened = if src == dst { source } else {
            self.ty.rebuild_view(target, TyView::FnPtr(list, header))?
        };
        self.unify(widened, target)
    }

    fn coerce_without_unsizing(&mut self, a: Ty, b: Ty, two_phase: bool, cause: Cause) -> Result<Option<()>, Stop> {
        self.deferred.value_mut().adj_scratch.clear();
        let target = self.view(b);
        if let TyView::Ptr(mb, _) = target {
            return self.coerce_raw_ptr(a, b, mb);
        }
        if let TyView::Ref(mb, _) = target {
            return self.coerce_borrowed(a, b, mb, two_phase, cause);
        }
        if let TyView::Union(lb) = target {
            return self.coerce_to_union(a, b, lb);
        }
        let pair = (self.view(a), target);
        if a != b && self.integer_widens(a, b) {
            return Ok(Some(()));
        }
        // `coerce_from_fn_item`: the fn's own header (`extern "C" fn` reifies to
        // `extern "C" fn(..)`), then, to an `unsafe` target, `UnsafeFnPointer` after it.
        if let (TyView::FnDef(k, args), TyView::FnPtr(_, hb)) = pair {
            // The one rule for reifying a fn item (rules/reify.rs): an intrinsic is refused
            // by name there, and the coercion taken, so no second error follows as a
            // mismatch (as a missing lang item in `coerce_unsized`).
            let (reified, list, ha) = match self.reify_fn_item(a, k, args, cause)? {
                crate::rules::reify::Reify::Ptr { ty, list, header, gated } => {
                    // A safe `#[target_feature]` fn to a SAFE pointer outside its features
                    // (rules/target_feature.rs): Rust's refusal by name, and the coercion
                    // taken, so no second error follows as a mismatch.
                    if gated && hb.safety == Safety::Safe {
                        self.diag(
                            crate::diag::DiagCode::TargetFeatureToSafeFnPointer,
                            crate::diag::At::of(cause),
                            crate::diag::About::types(b, a),
                        );
                        return Ok(Some(()));
                    }
                    (ty, list, header)
                }
                crate::rules::reify::Reify::NoSig => return Ok(None),
                crate::rules::reify::Reify::Refused => return Ok(Some(())),
            };
            if !self.coerce_fn_signature(reified, b, list, hb)? {
                return Ok(None);
            }
            if ha.safety == Safety::Safe && hb.safety == Safety::Unsafe {
                self.push_adjustment(AdjustKind::ReifyFnPointer, reified)?;
                self.push_adjustment(AdjustKind::UnsafeFnPointer, b)?;
                return Ok(Some(()));
            }
            self.push_adjustment(AdjustKind::ReifyFnPointer, b)?;
            return Ok(Some(()));
        }
        // `coerce_closure_to_fn`: the Reference, "Type coercions", "Coercion types": "Non
        // capturing closures to `fn` pointers". The pointer is the closure's signature with
        // the Rust ABI and the target's safety (rustc's `ClosureFnPointer(safety)`).
        if let (TyView::Closure(c, sig), TyView::FnPtr(_, hb)) = pair {
            let TyView::FnPtr(l, _) = self.view(sig) else { return Ok(None) };
            // Single-site Blaze coercions defer environment checking to the
            // committed argument or annotation. Async closures still need a
            // coroutine calling convention, even without any captures.
            let deferred = self.body.package_edition().unifies_callable_effects()
                && matches!(cause, Cause::Expr(_))
                && matches!(self.body.expr(c)?, crate::body::Expr::Closure { is_async: false, .. });
            if !deferred && !self.can_reify_closure(c)? {
                return Ok(None);
            }
            // A local closure starts with the empty lower bound. The committed
            // adjustment is checked again after its body effects propagate.
            let sig = self.ty.shallow_resolve(sig);
            let ptr = if self.ty.declared_fn_effects(sig).is_some() { sig } else {
                self.ty.with_fn_effects(sig, blaze_ty::effect_ty::EffectSet::PURE)?
            };
            if !self.coerce_fn_signature(ptr, b, l, hb)? {
                return Ok(None);
            }
            self.push_adjustment(AdjustKind::ClosureFnPointer, b)?;
            return Ok(Some(()));
        }
        if let (TyView::FnPtr(l, ha), TyView::FnPtr(_, hb)) = pair {
            if !self.coerce_fn_signature(a, b, l, hb)? {
                return Ok(None);
            }
            if ha.safety != hb.safety {
                self.push_adjustment(AdjustKind::UnsafeFnPointer, b)?;
            }
            return Ok(Some(()));
        }
        // Width-subtyping projection of closed structural records: `{ a, b } -> { a }`.
        // Open row-polymorphic records fall through to `unify_some` -> `unify_records_row_poly`
        // so the tail variable `..R` receives the residual fields and `Lacks` is checked.
        if let (TyView::Record(src_schema, src_tys), TyView::Record(dst_schema, dst_tys)) = pair {
            if src_schema != dst_schema
                && !self.is_open_record(a)
                && !self.is_open_record(b)
                && self.ty.list_len(src_tys) > self.ty.list_len(dst_tys)
            {
                return self.coerce_record_project(b, src_schema, src_tys, dst_schema, dst_tys);
            }
        }
        // GPU uniformity widening: `Uniform<T> -> SubgroupUniform<T> -> Varying<T>` (runtime no-op).
        // Narrowing (`Varying<T> -> Uniform<T>`) returns `None` so LUB can try the wider arm
        // and direct coercion sites emit `DiagCode::UniformityNarrowing`.
        if let (TyView::Adt(..), TyView::Adt(..)) = pair {
            if let (Some((ua, inner_a)), Some((ub, inner_b))) =
                (self.uniformity_wrapper(a)?, self.uniformity_wrapper(b)?)
            {
                if ua == ub {
                    return self.unify_some(a, b);
                }
                if ua.can_widen_to(ub) && self.unify(inner_a, inner_b)? {
                    self.push_adjustment(AdjustKind::UniformityWiden, b)?;
                    return Ok(Some(()));
                }
                return Ok(None);
            }
        }
        self.unify_some(a, b)
    }

    /// `coerce_unsized` (the Reference, "Coercion types": "TyCtor(`T`) to TyCtor(`U`), where
    /// TyCtor(`T`) is one of `&T`, `&mut T`, `*const T`, `*mut T`, `Box<T>`, and where `U` can be
    /// obtained from `T` by unsized coercion"). A reference or raw pointer: `&[T; N]` to `&[T]`
    /// by unification, and to a `dyn` pointee by the solver's `Pointee: Unsize<dyn ..>` (to an
    /// object, between objects; an auto trait dropped, never added); then deref, borrow, unsize.
    /// Another pointer of one ADT whose target holds a `dyn` or slice argument (`Box<T>` to
    /// `Box<dyn Tr>`): `Source: CoerceUnsized<Target>` (core's and alloc's impls). Each goal is
    /// asked in a probe, then registered. When the target reaches a `dyn` object and the source
    /// at that position is still an unresolved type variable, alias, or opaque type, unsizing is
    /// registered directly rather than falling through to unification (which would prematurely
    /// equate `?E = dyn Tr`).
    fn coerce_unsized(&mut self, a: Ty, b: Ty, shape: UnsizeShape, cause: Cause) -> Result<Option<Unsizing>, Stop> {
        let (mut pointee_a, mut pointee_b, mb, raw) = match shape {
            UnsizeShape::Pointer { source, target, mutbl, raw } => (source, target, mutbl, raw),
            UnsizeShape::Adt(args) => return self.coerce_unsized_adt(a, b, args, cause),
            UnsizeShape::Unresolved => return Ok(None),
        };
        // A type that names an associated type (an indexed `<Vec<[u8; 32]> as Index<usize>>::Output`,
        // a field `digest: T::Digest` read through `&self.digest`, a call's `-> &T::Digest`) is
        // lowered as a variable bound by its `Projection` obligation (`Machine::lower` /
        // `Machine::project`), and is the concrete array/struct or rigid alias only once that
        // obligation is selected. Resolve before matching any unsizable target (slice, `dyn`, or
        // struct reaching unsized), as autoderef does at each step: else the variable refuses the
        // unsizing, the reborrow arm resolves it via autoderef, and `&[u8; 32]` to `&[u8]` or
        // `&Alias` to `&dyn Debug` is E0308.
        if matches!(self.view(pointee_b), TyView::Alias { .. }) {
            pointee_b = self.try_structurally_resolve(pointee_b)?;
        }
        let target = self.view(pointee_b);
        let target_is_unsizable = if let TyView::Adt(_, lb) = target {
            self.target_reaches_unsized(lb)?
        } else {
            matches!(target, TyView::Slice(_) | TyView::Dynamic(_))
        };
        if target_is_unsizable && (self.is_ty_var(pointee_a) || matches!(self.view(pointee_a), TyView::Alias { .. })) {
            pointee_a = self.try_structurally_resolve(pointee_a)?;
        }
        let pair = (self.view(pointee_a), self.view(pointee_b));
        let unsizing = if let (TyView::Array(elem_a, _), TyView::Slice(elem_b)) = pair {
            if !self.unify(elem_a, elem_b)? {
                return Ok(None);
            }
            Some(Unsizing::Adjust)
        } else if matches!(pair.1, TyView::Dynamic(_)) {
            self.unsize_to_dyn(pointee_a, pointee_b, cause)?
        } else if let (TyView::Adt(ka, _), TyView::Adt(kb, _)) = pair {
            if ka != kb || !target_is_unsizable {
                return Ok(None);
            }
            // A struct whose tail field unsizes (the Reference, "Type coercions", "Unsized
            // Coercions": "`Foo<.., T, ..>` to `Foo<.., U, ..>`, when `Foo` is a struct, `T`
            // implements `Unsize<U>`, the last field of `Foo` has a type involving `T` ..";
            // core's `array::IntoIter::unsize_mut`, `&mut PolymorphicIter<[MaybeUninit<T>; N]>`
            // to `&mut PolymorphicIter<[MaybeUninit<T>]>`): the solver's structural
            // `Unsize` (blaze-solve `step_struct_unsize`) decides which parameters may change.
            // Asked only when the target's arguments reach a slice or `dyn`
            // (rules/coerce_nested.rs): `&S<?0>` to `&S<u8>` would register an ambiguous goal.
            let skip_eq_probe = self.has_unresolved_to_dyn(pointee_a, pointee_b)?;
            self.unsize_pointee(pointee_a, pointee_b, !skip_eq_probe, cause)?
        } else {
            return Ok(None);
        };
        if !matches!(unsizing, Some(Unsizing::Adjust)) {
            return Ok(unsizing);
        }
        // A raw pointer can be null or dangling. Widen the pointer value directly,
        // without introducing a fictitious dereference or loan of its pointee.
        if matches!(self.view(a), TyView::Ref(..)) {
            let borrowed = if raw { self.mk(TyView::Ptr(mb, pointee_a))? } else { self.mk(TyView::Ref(mb, pointee_a))? };
            self.push_adjustment(AdjustKind::Deref { overloaded: None }, pointee_a)?;
            self.push_adjustment(AdjustKind::Borrow { mutbl: mb, two_phase: false, raw }, borrowed)?;
        }
        self.push_adjustment(AdjustKind::Unsize, b)?;
        Ok(unsizing)
    }

    /// The pointee `a` unsizes to the object `b` (`a: Unsize<b>`), as [`Self::unsize_pointee`].
    fn unsize_to_dyn(&mut self, a: Ty, b: Ty, cause: Cause) -> Result<Option<Unsizing>, Stop> {
        // An opaque type, an unnormalized alias, or an unresolved type variable must not
        // short-circuit via `probe(unify)`: a type variable unifies with `dyn ..`
        // unconditionally, and unification with an alias or opaque is lazy (deferred and
        // "succeeds"), which would fall through to `coerce_borrowed` and prematurely equate
        // `?E = dyn Tr` (or `impl Tr == dyn Tr` / `Alias == dyn Tr`) instead of unsizing.
        let skip_eq_probe = matches!(
            self.view(a),
            TyView::Opaque(..)
                | TyView::Alias { .. }
                | TyView::Infer(crate::ty::Var { kind: crate::ty::VarKind::Ty, .. })
        );
        self.unsize_pointee(a, b, !skip_eq_probe, cause)
    }

    /// Equal pointees take the reborrow arms. Otherwise the solver decides the unsizing.
    fn unsize_pointee(&mut self, a: Ty, b: Ty, equal_is_no_unsize: bool, cause: Cause) -> Result<Option<Unsizing>, Stop> {
        if equal_is_no_unsize && self.probe(|m| m.unify_some(a, b))?.is_some() {
            return Ok(None);
        }
        let unsizing = self.unsize_goal(LangItem::Unsize, a, b, cause)?;
        if !equal_is_no_unsize && matches!(unsizing, Some(Unsizing::Adjust)) {
            with alloc = self.alloc { self.deferred.value_mut().dyn_unsizes.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
        }
        Ok(unsizing)
    }

    /// `coerce_unsized` for one ADT's two instances (`Box<T>` to `Box<dyn Tr>`, and nested:
    /// `Pin<Box<T>>` to `Pin<Box<dyn Tr>>`, a user `Wrap<Rc<T>>`): only when the target's
    /// arguments `lb` reach a `dyn` or a slice through ADT arguments and pointers
    /// (rules/coerce_nested.rs) and the two do not unify as they are (unless an unresolved
    /// variable, alias, or opaque in `a` faces a `dyn` in `b`); then the one general
    /// question `a: CoerceUnsized<b>`, asked, registered, and one `Unsize` adjustment. The
    /// nested pointer's own `CoerceUnsized` is the impl's where-clause, the solver's goal.
    fn coerce_unsized_adt(&mut self, mut a: Ty, b: Ty, lb: TyList, cause: Cause) -> Result<Option<Unsizing>, Stop> {
        if !self.target_reaches_unsized(lb)? {
            return Ok(None);
        }
        if !self.ty.ty_flags(a).is_empty() {
            a = self.try_structurally_resolve(a)?;
        }
        let unresolved_to_dyn = self.has_unresolved_to_dyn(a, b)?;
        if !unresolved_to_dyn && self.probe(|m| m.unify_some(a, b))?.is_some() {
            return Ok(None);
        }
        let unsizing = self.unsize_goal(LangItem::CoerceUnsized, a, b, cause)?;
        if matches!(unsizing, Some(Unsizing::Adjust)) {
            if unresolved_to_dyn {
                with alloc = self.alloc { self.deferred.value_mut().dyn_unsizes.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
            }
            self.push_adjustment(AdjustKind::Unsize, b)?;
        }
        Ok(unsizing)
    }

    /// Resolves any type variable `?V` constrained by BOTH:
    /// 1. a deferred unsizing where `?V` directly faces a trait object `dyn U` (`?V: Unsize<dyn U>`,
    ///    `Box<?V>: CoerceUnsized<Box<dyn U>>`, `NonNull<?V>`, `Pin<Box<?V>>`, ...), AND
    /// 2. a pending `< ?V as Pointee >::Metadata == DynMetadata<dyn T>` projection (as from
    ///    `ptr::from_raw_parts(data, meta)` / `ptr::from_raw_parts_mut` / `NonNull::from_raw_parts`).
    ///
    /// In Rust's type system, `dyn T` is the unique type satisfying both constraints:
    /// - `<X as Pointee>::Metadata == DynMetadata<dyn T>` rules out all `Sized` types (`()`),
    ///   `str`/`[E]` (`usize`), and any other `dyn Other`, leaving only `dyn T` or an unsized
    ///   struct/tuple whose tail is `dyn T`;
    /// - `X: Unsize<dyn U>` (or equality at a non-tail parameter) rules out unsized structs/tuples
    ///   (`UnsizeToDyn` requires `Self: Sized`).
    ///
    /// Unifying `?V = dyn T` (not `dyn U`) also preserves trait upcasting (`DynMetadata<dyn Sub>`
    /// coerced to `&dyn Super` resolves `?V = dyn Sub` and proves `dyn Sub: Unsize<dyn Super>`)
    /// and diagnoses incompatible traits (`DynMetadata<dyn Other>` coerced to `&dyn Display`) with
    /// E0277 instead of ambiguity.
    pub(crate) fn resolve_dyn_metadata_unsized(&mut self) -> Result<bool, Stop> {
        let metadata_name = Name::of("Metadata");
        let mut goals = crate::scratch_vec(self.alloc);
        self.ty.pending_goals(&mut goals, self.alloc)?;
        if !goals.iter().any(|g| matches!(*g, Goal::Projection { name, .. } if name == metadata_name)) {
            return Ok(false);
        }
        let Some(pointee) = self.lang(LangItem::Pointee)? else {
            return Ok(false);
        };
        let Some(dyn_metadata) = self.lang(LangItem::DynMetadata)? else {
            return Ok(false);
        };
        let mut candidates = crate::scratch_vec::<(Ty, Ty)>(self.alloc);
        for &goal in goals.iter() {
            let Goal::Projection { trait_, args, name, term } = goal else { continue };
            if trait_ != pointee || name != metadata_name || self.ty.list_len(args) != 1 {
                continue;
            }
            let TyView::Adt(k, largs) = self.view(term) else { continue };
            if k != dyn_metadata || self.ty.list_len(largs) != 1 {
                continue;
            }
            let dyn_ty = self.ty.shallow_resolve(self.ty.list_get(largs, 0));
            let var = self.ty.shallow_resolve(self.ty.list_get(args, 0));
            if self.is_ty_var(var) && matches!(self.view(dyn_ty), TyView::Dynamic(_)) {
                with alloc = self.alloc { candidates.try_push((var, dyn_ty)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        if candidates.is_empty() {
            return Ok(false);
        }
        let mut facing_dyn = blaze_hash::HashSet::new_in(self.alloc);
        let mut work = crate::scratch_vec(self.alloc);
        let mut visited = blaze_hash::HashSet::new_in(self.alloc);
        let mut i = 0;
        while let Some(&(a, b)) = self.deferred.dyn_unsizes.get(i) {
            i += 1;
            work.clear();
            visited.clear();
            let root = (self.ty.shallow_resolve(a), self.ty.shallow_resolve(b));
            with alloc = self.alloc { work.try_push(root) }.map_err(|r| table_alloc(r.why))?;
            visited.insert(root);
            let mut head = 0usize;
            while let Some(&(x, y)) = work.get(head) {
                head += 1;
                if x == y {
                    continue;
                }
                let pair = (self.view(x), self.view(y));
                if matches!(pair, (TyView::Infer(crate::ty::Var { kind: crate::ty::VarKind::Ty, .. }), TyView::Dynamic(_))) {
                    facing_dyn.insert(x);
                } else if !self.queue_dyn_children(pair, true, &mut work, &mut visited)? {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
            }
        }
        if facing_dyn.is_empty() {
            return Ok(false);
        }
        let mut any = false;
        for &(var, dyn_ty) in candidates.iter() {
            if facing_dyn.contains(&var) && self.is_ty_var(var) && self.unify(var, dyn_ty)? {
                any = true;
            }
        }
        Ok(any)
    }

    /// Queue only distinct, unequal pairs. Metadata inference also follows tuples.
    fn queue_dyn_children(
        &mut self,
        pair: (TyView, TyView),
        tuples: bool,
        work: &mut blaze_own::cap::Vec<(Ty, Ty)>,
        visited: &mut blaze_hash::HashSet<(Ty, Ty), blaze_own::Alloc<'_>>,
    ) -> Result<bool, Stop> {
        let (lx, ly) = if let (TyView::Adt(kx, lx), TyView::Adt(ky, ly)) = pair {
            if kx != ky {
                return Ok(true);
            }
            (lx, ly)
        } else if let (TyView::Tuple(lx), TyView::Tuple(ly)) = pair {
            if !tuples {
                return Ok(true);
            }
            (lx, ly)
        } else if let (TyView::Ref(_, px) | TyView::Ptr(_, px), TyView::Ref(_, py) | TyView::Ptr(_, py)) = pair {
            let child = (self.ty.shallow_resolve(px), self.ty.shallow_resolve(py));
            return Ok(child.0 == child.1 || queue_dyn_node(work, visited, child, self.alloc)?);
        } else {
            return Ok(true);
        };
        let n = self.ty.list_len(lx).min(self.ty.list_len(ly));
        for i in 0..n {
            let (p, q) = (self.ty.list_get(lx, i), self.ty.list_get(ly, i));
            let child = (self.ty.shallow_resolve(p), self.ty.shallow_resolve(q));
            if child.0 != child.1 && !queue_dyn_node(work, visited, child, self.alloc)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `t` reaches a `dyn ..` trait object through ADT arguments, references, and raw
    /// pointers (BFS bounded by `MAX_DYN_WALK`, deduplicating DAG-shared nodes). Past the
    /// bound, returns `true` conservatively so callers do not miss a nested `dyn` target.
    fn ty_reaches_dyn(&mut self, t: Ty) -> Result<bool, Stop> {
        let mut work = crate::scratch_vec(self.alloc);
        let mut visited = blaze_hash::HashSet::new_in(self.alloc);
        let t = self.ty.shallow_resolve(t);
        with alloc = self.alloc { work.try_push(t) }.map_err(|r| table_alloc(r.why))?;
        visited.insert(t);
        let mut head = 0usize;
        while let Some(&x) = work.get(head) {
            head += 1;
            let v = self.view(x);
            if matches!(v, TyView::Dynamic(_)) {
                return Ok(true);
            } else if let TyView::Adt(_, args) = v {
                for i in 0..self.ty.list_len(args) {
                    let child = self.ty.list_get(args, i);
                    if !queue_dyn_node(&mut work, &mut visited, self.ty.shallow_resolve(child), self.alloc)? {
                        return Ok(true);
                    }
                }
            } else if let TyView::Ref(_, p) | TyView::Ptr(_, p) = v {
                if !queue_dyn_node(&mut work, &mut visited, self.ty.shallow_resolve(p), self.alloc)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Whether an unresolved source position facing `y` can be an unsizing to a `dyn`: `y` is
    /// the object itself (`?V: Unsize<dyn U>`), or a pointer one step above it (`&dyn U`,
    /// `*const dyn U`, an ADT with a `dyn U` argument such as `Box<dyn U>`: the `Pin<?P>` to
    /// `Pin<Box<dyn U>>` case, `?P: CoerceUnsized<Box<dyn U>>`). Anything deeper is not: an
    /// `Unsize` target is unsized, so `?T` facing a sized `Mutex<Option<Retained<ProtocolObject<
    /// dyn U>>>>` can only be that type (rustc's `coerce_unsized` defers only `?V: Unsize<dyn ..>`
    /// and otherwise falls to unification). Before this, `let b: Arc<Mutex<..dyn..>> =
    /// Arc::default();` deferred `Arc<?T>: CoerceUnsized<..>`, never bound `?T`, and was E0283 on
    /// `Arc<?T>: Default` (harness-native-render media/shader.rs).
    fn faces_dyn(&mut self, y: Ty) -> bool {
        let y = self.ty.shallow_resolve(y);
        match self.view(y) {
            TyView::Dynamic(_) => true,
            TyView::Ref(_, p) | TyView::Ptr(_, p) => {
                let p = self.ty.shallow_resolve(p);
                matches!(self.view(p), TyView::Dynamic(_))
            }
            TyView::Adt(_, args) => {
                let n = self.ty.list_len(args);
                for i in 0..n {
                    let arg = self.ty.list_get(args, i);
                    let arg = self.ty.shallow_resolve(arg);
                    if matches!(self.view(arg), TyView::Dynamic(_)) {
                        return true;
                    }
                }
                false
            }
            TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..) | TyView::Str
            | TyView::Never | TyView::Tuple(..) | TyView::Record(..) | TyView::Union(..) | TyView::OutRef(..)
            | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..) | TyView::FnDef(..) | TyView::FnPtr(..)
            | TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. } | TyView::Future(..)
            | TyView::Param(..) | TyView::Alias { .. } | TyView::Opaque(..) | TyView::Infer(..) | TyView::Error
            | TyView::ConstValue { .. } | TyView::ConstParam(..) | TyView::ConstInfer(..) | TyView::ExTrait(..)
            | TyView::ExProj { .. } | TyView::ExAuto(..) | TyView::Foreign(..) => false,
        }
    }

    /// Whether `a` has an unresolved type variable, unnormalized alias, or opaque type at any
    /// position where `b` is a trait object `dyn ..` or a pointer one step above one
    /// ([`Self::faces_dyn`]), walking through matching ADTs, references, and raw pointers (BFS
    /// bounded by `MAX_DYN_WALK`).
    ///
    /// Identical subtrees (`x == y`) are skipped in O(1) and visited `(x, y)` pairs are
    /// deduplicated so DAG-shared types never inflate the walk count. When `b` reaches no
    /// `dyn ..` (e.g. slice-only `Box<[u8]>`), returns `false`. Past the bound, returns `true`
    /// conservatively (as `target_reaches_unsized` does) so the site asks the solver rather than
    /// prematurely equating `?E = dyn Tr` via `probe(unify)`.
    fn has_unresolved_to_dyn(&mut self, a: Ty, b: Ty) -> Result<bool, Stop> {
        let (a, b) = (self.ty.shallow_resolve(a), self.ty.shallow_resolve(b));
        if a == b || !self.ty_reaches_dyn(b)? {
            return Ok(false);
        }
        let mut work = crate::scratch_vec(self.alloc);
        let mut visited = blaze_hash::HashSet::new_in(self.alloc);
        with alloc = self.alloc { work.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
        visited.insert((a, b));
        let mut head = 0usize;
        while let Some(&(x, y)) = work.get(head) {
            head += 1;
            let pair = (self.view(x), self.view(y));
            if matches!(pair.0, TyView::Infer(crate::ty::Var { kind: crate::ty::VarKind::Ty, .. })
                | TyView::Opaque(..) | TyView::Alias { .. })
            {
                if self.faces_dyn(y) {
                    return Ok(true);
                }
            } else if !self.queue_dyn_children(pair, false, &mut work, &mut visited)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A failed object equality diagnoses the coercion at its source without installing an
    /// adjustment. Other inapplicable unsizings leave the site free to take a different coercion.
    fn unsize_goal(&mut self, item: LangItem, a: Ty, b: Ty, cause: Cause) -> Result<Option<Unsizing>, Stop> {
        let Some(tr) = self.need_lang(item, At::of(cause))? else { return Ok(Some(Unsizing::Diagnosed)) };
        let args = self.mk_list(&[a, b])?;
        #[cfg(test)]
        if self.plant == crate::machine::Plant::UnsizeUnasked {
            return Ok(Some(Unsizing::Adjust));
        }
        // A `No` that may rest only on a future's superset interior is not the answer: the
        // coercion is taken and the goal registered; its failure is the interior gap
        // (rules/coerce_interior.rs).
        if !self.ty.may_hold(Goal::Trait { trait_: tr, args }, &mut self.reads)?
            && !self.unsize_no_may_rest_on_interior(tr, args)?
        {
            return self.diagnose_unsize_projection(tr, args, cause);
        }
        self.register_trait(tr, args, cause)?;
        Ok(Some(Unsizing::Adjust))
    }

    fn diagnose_unsize_projection(&mut self, tr: ItemKey, args: TyList, cause: Cause) -> Result<Option<Unsizing>, Stop> {
        let Some(unsize) = self.lang(LangItem::Unsize)? else { return Ok(None) };
        if self.ty.list_len(args) != 2 {
            return Ok(None);
        }
        let (a, b) = (self.ty.list_get(args, 0), self.ty.list_get(args, 1));
        // The pointee pair under the failed `CoerceUnsized` goal (`Pin<Box<A>>` to `Pin<Box<dyn
        // F>>` reaches `A: Unsize<dyn F>` through two impls' where-clauses), read off the two
        // types (`unsize_pair`). Not off the solver's why-chain: its steps keep no goal naming a
        // variable (infer/mod.rs `why_rows_into`), and an async block's interior is one until
        // the body's check ends (rules/coroutine.rs `open_future`), so the `Unsize` step of
        // `Pin<Box<{async}>>` was never found and E0271 became E0308 (suite/pin_unsize.rs (c)).
        let pair = if tr == unsize { Some((a, b)) } else { self.unsize_pair(a, b)? };
        let Some((source, target)) = pair else { return Ok(None) };
        let TyView::Dynamic(rows) = self.view(target) else { return Ok(None) };
        // Object upcasting compares the two objects' existing bounds. Only concrete-to-object
        // unsizing introduces a projection obligation on the source (blaze-solve step_unsize_to_dyn).
        if matches!(self.view(source), TyView::Dynamic(_)) {
            return Ok(None);
        }
        for i in 0..self.ty.list_len(rows) {
            let row = self.ty.list_get(rows, i);
            let TyView::ExProj { trait_, name, args_term } = self.view(row) else { continue };
            // The object's existential equality becomes a projection obligation with the
            // concrete pointee as Self, just as in the solver's step_unsize_to_dyn.
            let len = self.ty.list_len(args_term);
            let Some(last) = len.checked_sub(1) else {
                return Err(CheckError::Malformed(Malformed::ObjectPreds { node: row.0 }).into());
            };
            let term = self.ty.list_get(args_term, last);
            let mut args = crate::scratch_vec::<Ty>(self.alloc);
            with alloc = self.alloc { args.try_push(source) }.map_err(|r| table_alloc(r.why))?;
            for j in 0..last {
                with alloc = self.alloc { args.try_push(self.ty.list_get(args_term, j)) }.map_err(|r| table_alloc(r.why))?;
            }
            let args = self.mk_list(&args)?;
            let goal = Goal::Projection { trait_, args, name, term };
            if self.ty.may_hold(goal, &mut self.reads)? {
                continue;
            }
            // An absent implementation can also fail a projection. E0271 requires a
            // known associated type which disagrees with the requested term.
            if let Some(found) = self.projection_found(trait_, args, name)? {
                let at = if let TyView::Future(block, ..) = self.view(source) {
                    At::Expr(block)
                } else {
                    At::of(cause)
                };
                let goal = PendingGoal::Projection { trait_, args, name, term };
                let mut diag = PendingDiag::unmet(DiagCode::ProjectionMismatch, at, Some(found), goal, None);
                diag.expected = Some(term);
                diag.name = Some(name);
                return Ok(Some(Unsizing::ProjectionMismatch(diag)));
            }
        }
        Ok(None)
    }

    /// The pair `(source, dyn ..)` a failed `a: CoerceUnsized<b>` unsizes at, for its diagnosis
    /// only (the solver has answered No): the first position, through one ADT's arguments
    /// (the Reference, "Unsized Coercions": "`Foo<T>` can implement `CoerceUnsized<Foo<U>>`
    /// when `T` implements `Unsize<U>` or `CoerceUnsized<Foo<U>>`") and `&`/`&mut`/raw
    /// pointers, where the target is an object and the source is a known non-object type
    /// (an object's upcast compares bounds, no projection of the source). A work list bounded
    /// by `MAX_DYN_WALK`, charging distinct argument positions before pushing.
    fn unsize_pair(&mut self, a: Ty, b: Ty) -> Result<Option<(Ty, Ty)>, Stop> {
        let mut work = crate::scratch_vec(self.alloc);
        with alloc = self.alloc { work.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
        let mut remaining = MAX_DYN_WALK - 1;
        while let Some((x, y)) = work.pop() {
            let (x, y) = (self.ty.shallow_resolve(x), self.ty.shallow_resolve(y));
            if x == y {
                continue;
            }
            let pair = (self.view(x), self.view(y));
            if matches!(pair.0, TyView::Dynamic(_) | TyView::Infer(_)) {
                continue;
            }
            if matches!(pair.1, TyView::Dynamic(_)) {
                return Ok(Some((x, y)));
            }
            if let (TyView::Adt(kx, lx), TyView::Adt(ky, ly)) = pair {
                if kx != ky {
                    continue;
                }
                let n = self.ty.list_len(lx).min(self.ty.list_len(ly));
                // Last pushed is first popped: the first argument is looked at first.
                for i in (0..n).rev() {
                    let (p, q) = (self.ty.list_get(lx, i), self.ty.list_get(ly, i));
                    if p != q {
                        remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
                        with alloc = self.alloc { work.try_push((p, q)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            } else if let (TyView::Ref(_, px) | TyView::Ptr(_, px), TyView::Ref(_, py) | TyView::Ptr(_, py)) = pair {
                remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
                with alloc = self.alloc { work.try_push((px, py)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(None)
    }

    /// `coerce_borrowed_pointer`: autoderef the source, skipping its first step, until `&mb U`
    /// unifies with the target; then the derefs and a reborrow.
    fn coerce_borrowed(&mut self, a: Ty, b: Ty, mb: Mutbl, two_phase: bool, cause: Cause) -> Result<Option<()>, Stop> {
        let TyView::Ref(ma, _) = self.view(a) else {
            return self.unify_some(a, b);
        };
        if ma == Mutbl::Not && mb == Mutbl::Mut {
            return Ok(None);
        }
        let (steps, limit) = self.autoderef(a, false)?;
        for (previous, step) in steps.iter().zip(steps.iter().skip(1)) {
            // Each edge must support the requested loan. In particular &mut &T
            // cannot yield &mut T, and an output place is not initialized for reads.
            let source = previous.ty;
            if step.overloaded {
                if mb == Mutbl::Mut {
                    let Some(tr) = self.lang(LangItem::DerefMut)? else { return Ok(None) };
                    let args = self.mk_list(&[source])?;
                    if !self.ty.may_hold(Goal::Trait { trait_: tr, args }, &mut self.reads)? {
                        return Ok(None);
                    }
                    self.register_trait(tr, args, cause)?;
                }
            } else if !matches!(self.view(source), TyView::Ref(m, _) if m == Mutbl::Mut || mb == Mutbl::Not) {
                return Ok(None);
            }
            let kind = AdjustKind::Deref { overloaded: step.overloaded.then_some(mb) };
            self.push_adjustment(kind, step.ty)?;
            let cand = self.mk(TyView::Ref(mb, step.ty))?;
            if self.commit_if(|m| m.unify_some(cand, b))?.is_some() {
                let two_phase = two_phase && mb == Mutbl::Mut;
                self.push_adjustment(AdjustKind::Borrow { mutbl: mb, two_phase, raw: false }, b)?;
                return Ok(Some(()));
            }
        }
        if limit {
            return Err(CheckError::Limit(Limit::Steps).into());
        }
        Ok(None)
    }

    /// `coerce_raw_ptr`: `&T` or `*mut T` to `*const T` / `*mut T`.
    fn coerce_raw_ptr(&mut self, a: Ty, b: Ty, mb: Mutbl) -> Result<Option<()>, Stop> {
        let source = self.view(a);
        let (is_ref, ma, pointee) = if let TyView::Ref(m, t) = source {
            (true, m, t)
        } else if let TyView::Ptr(m, t) = source {
            (false, m, t)
        } else {
            return self.unify_some(a, b);
        };
        if ma == Mutbl::Not && mb == Mutbl::Mut {
            return Ok(None);
        }
        let a_raw = self.mk(TyView::Ptr(mb, pointee))?;
        if !self.unify(a_raw, b)? {
            return Ok(None);
        }
        if is_ref {
            self.push_adjustment(AdjustKind::Deref { overloaded: None }, pointee)?;
            self.push_adjustment(AdjustKind::Borrow { mutbl: mb, two_phase: false, raw: true }, b)?;
        } else if ma != mb {
            self.push_adjustment(AdjustKind::MutToConstPointer, b)?;
        }
        Ok(Some(()))
    }

    /// Coercion into a structural union `b = Union(lb)`:
    /// 1. If `a` is `Union(la)`: exact unification when arities match; otherwise sub-union
    ///    widening (`A | B -> A | B | C`) when every member of `la` unifies with a unique member
    ///    of `lb` and distinct source tags keep distinct target tags (`AdjustKind::UnionWiden`).
    /// 2. If `a` is not a union: member injection (`A -> A | B`) when `a` unifies with a unique
    ///    member `v` of `lb` (`AdjustKind::UnionInject { variant: v }`).
    fn coerce_to_union(&mut self, a: Ty, b: Ty, lb: TyList) -> Result<Option<()>, Stop> {
        let nb = self.ty.list_len(lb);
        if let TyView::Union(la) = self.view(a) {
            let na = self.ty.list_len(la);
            if na > nb {
                return Ok(None);
            }
            if na == nb && self.commit_if(|m| m.unify_some(a, b))?.is_some() {
                return Ok(Some(()));
            }
            let widened = self.commit_if(|m| -> Result<Option<()>, Stop> {
                // Error unions usually have distinct nominal heads. Index those once
                // instead of speculatively unifying every source with every target.
                // An open head or repeated constructor still needs ambiguity probes.
                let mut nominal = blaze_hash::HashMap::new_in(m.alloc);
                for j in 0..nb {
                    let member = m.ty.list_get(lb, j);
                    let TyView::Adt(key, _) = m.view(member) else { break };
                    if nominal.insert(key, j).is_some() {
                        break;
                    }
                }
                let mut claimed = blaze_hash::HashSet::new_in(m.alloc);
                for i in 0..na {
                    let ma = m.ty.list_get(la, i);
                    let candidates = if u32::try_from(nominal.len()) == Ok(nb) {
                        if let TyView::Adt(key, _) = m.view(ma) {
                            let Some(&j) = nominal.get(&key) else { return Ok(None) };
                            j..j + 1
                        } else {
                            0..nb
                        }
                    } else {
                        0..nb
                    };
                    let mut matched: Option<u32> = None;
                    for j in candidates {
                        let mb = m.ty.list_get(lb, j);
                        if m.probe(|m2| m2.unify(ma, mb))? {
                            if matched.replace(j).is_some() {
                                return Ok(None);
                            }
                        }
                    }
                    let Some(j) = matched else { return Ok(None) };
                    // Probe even previously claimed tags so ambiguity cannot disappear
                    // by source order. Inference can make two sources select the same tag.
                    if !claimed.insert(j) {
                        return Ok(None);
                    }
                    let mb = m.ty.list_get(lb, j);
                    if !m.unify(ma, mb)? {
                        return Ok(None);
                    }
                }
                Ok(Some(()))
            })?;
            if widened.is_some() {
                self.push_adjustment(AdjustKind::UnionWiden, b)?;
                return Ok(Some(()));
            }
            return Ok(None);
        }
        let mut matched: Option<u32> = None;
        let mut count = 0u32;
        for j in 0..nb {
            let mb = self.ty.list_get(lb, j);
            if self.probe(|m| m.unify(a, mb))? {
                matched = Some(j);
                count += 1;
                if count > 1 {
                    return Ok(None);
                }
            }
        }
        if let Some(variant) = matched {
            let mb = self.ty.list_get(lb, variant);
            if self.unify(a, mb)? {
                self.push_adjustment(AdjustKind::UnionInject { variant }, b)?;
                return Ok(Some(()));
            }
        }
        Ok(None)
    }

    /// Structural record width-subtyping projection: `{ a, b, .. } -> { a }` when every field
    /// name of `dst_schema` exists in `src_schema` and its field types unify.
    fn coerce_record_project(
        &mut self,
        b: Ty,
        src_schema: RecordSchema,
        src_tys: TyList,
        dst_schema: RecordSchema,
        dst_tys: TyList,
    ) -> Result<Option<()>, Stop> {
        let src_len = self.ty.list_len(src_tys);
        let dst_len = self.ty.list_len(dst_tys);
        if src_len <= dst_len {
            return Ok(None);
        }
        let Some(src_name_len) = self.record_names(src_schema).map(|ns| ns.len()) else { return Ok(None) };
        let Some(dst_name_len) = self.record_names(dst_schema).map(|ns| ns.len()) else { return Ok(None) };
        if u32::try_from(src_name_len) != Ok(src_len) || u32::try_from(dst_name_len) != Ok(dst_len) {
            return Ok(None);
        }
        let projected = self.commit_if(|m| -> Result<Option<()>, Stop> {
            for di in 0..dst_len {
                let index = crate::u32_to_usize(di);
                let Some(&name) = m.record_names(dst_schema).and_then(|names| names.get(index)) else {
                    return Ok(None);
                };
                let Some(si) = m.record_field_index(src_schema, name) else { return Ok(None) };
                if si >= src_len || !m.unify(m.ty.list_get(src_tys, si), m.ty.list_get(dst_tys, di))? {
                    return Ok(None);
                }
            }
            Ok(Some(()))
        })?;
        if projected.is_some() {
            self.push_adjustment(AdjustKind::RecordProject, b)?;
            return Ok(Some(()));
        }
        Ok(None)
    }
}

#[cfg(test)]
#[test]
fn unsizing_only_skips_definitely_ineligible_heads() {
    use crate::ty::{Var, VarKind};

    let shared = TyView::Ref(Mutbl::Not, Ty(1));
    let raw = TyView::Ptr(Mutbl::Not, Ty(2));
    let adt = TyView::Adt(ItemKey(1), TyList(0));
    assert!(unsize_shape(TyView::Bool, TyView::Char).is_none());
    assert!(unsize_shape(raw, shared).is_none());
    assert!(unsize_shape(shared, TyView::Ptr(Mutbl::Mut, Ty(2))).is_none());
    assert!(unsize_shape(adt, TyView::Adt(ItemKey(2), TyList(0))).is_none());
    assert!(matches!(unsize_shape(adt, adt), Some(UnsizeShape::Adt(TyList(0)))));
    assert!(matches!(unsize_shape(shared, shared), Some(UnsizeShape::Pointer { raw: false, .. })));
    assert!(matches!(unsize_shape(shared, raw), Some(UnsizeShape::Pointer { raw: true, .. })));
    assert!(matches!(unsize_shape(raw, raw), Some(UnsizeShape::Pointer { raw: true, .. })));
    for head in [
        TyView::Infer(Var { kind: VarKind::Ty, index: 0 }),
        TyView::Param(0),
        TyView::Alias { trait_: ItemKey(3), name: Name::of("Item"), args: TyList(0) },
    ] {
        assert!(matches!(unsize_shape(head, shared), Some(UnsizeShape::Unresolved)));
        assert!(matches!(unsize_shape(shared, head), Some(UnsizeShape::Unresolved)));
    }
}

#[cfg(test)]
#[test]
fn dyn_walks_bound_wide_lists_before_enqueue_and_reject_partial_inference() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};
    use crate::machine::Plant;
    use crate::ty::Obligation;
    use crate::world::Reads;

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = Fx::new();
    let pointee = world.tr("Pointee", 1, Default::default(), &["Metadata"]);
    let metadata = world.strukt("DynMetadata", 1, &[]);
    world.lang(LangItem::Pointee, pointee);
    world.lang(LangItem::DynMetadata, metadata);
    world.finish();
    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let reads = Reads::new_in(&world, alloc);
    let mut m = Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc)?;
    let bytes = [m.common.u8_; MAX_DYN_WALK + 1];
    let mut distinct = bytes;
    for (i, ty) in (0u32..).zip(distinct.iter_mut()) {
        *ty = m.mk(TyView::Param(i))?;
    }
    let lhs = m.mk_list(&bytes)?;
    let rhs = m.mk_list(&distinct)?;
    let a = m.mk(TyView::Adt(ItemKey(43), lhs))?;
    let b = m.mk(TyView::Adt(ItemKey(43), rhs))?;
    assert!(matches!(m.ty_reaches_dyn(a), Ok(false)));
    assert!(matches!(m.ty_reaches_dyn(b), Ok(true)));
    assert!(matches!(m.has_unresolved_to_dyn(a, b), Ok(true)));
    assert!(matches!(m.unsize_pair(a, b), Err(Stop::Error(CheckError::Limit(Limit::Steps)))));
    with alloc = alloc { m.deferred.value_mut().dyn_unsizes.push((a, b)); }
    assert!(!m.resolve_dyn_metadata_unsized()?);

    let var = m.fresh()?;
    let auto = m.mk(TyView::ExAuto(ItemKey(44)))?;
    let rows = m.mk_list(&[auto])?;
    let object = m.mk(TyView::Dynamic(rows))?;
    let inner = m.mk_list(&[object])?;
    let term = m.mk(TyView::Adt(metadata, inner))?;
    let args = m.mk_list(&[var])?;
    let goal = Goal::Projection { trait_: pointee, name: Name::of("Metadata"), args, term };
    m.ty.register(Obligation { goal, cause: Cause::Body })?;
    with alloc = alloc { m.deferred.value_mut().dyn_unsizes.push((var, object)); }
    assert!(matches!(m.resolve_dyn_metadata_unsized(), Err(Stop::Error(CheckError::Limit(Limit::Steps)))));
    assert!(m.is_ty_var(var));
    m.deferred.value_mut().dyn_unsizes.clear();
    with alloc = alloc { m.deferred.value_mut().dyn_unsizes.push((var, object)); }
    assert!(m.resolve_dyn_metadata_unsized()?);
    assert_eq!(m.ty.shallow_resolve(var), object);
    Ok(())
}

#[cfg(test)]
#[test]
fn nominal_union_widening_still_checks_type_arguments_and_repeated_heads() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};
    use crate::machine::Plant;
    use crate::world::Reads;

    let alloc = blaze_own::testing::heap().alloc();
    let world = Fx::new();
    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let reads = Reads::new_in(&world, alloc);
    let mut m = Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc)?;
    let (byte, boolean) = (m.common.u8_, m.common.bool_);
    let bytes = m.mk_list(&[byte])?;
    let bools = m.mk_list(&[boolean])?;
    let x = m.mk(TyView::Adt(ItemKey(1), bytes))?;
    let other = m.mk(TyView::Adt(ItemKey(1), bools))?;
    let y = m.mk(TyView::Adt(ItemKey(2), bytes))?;
    let z = m.mk(TyView::Adt(ItemKey(3), bytes))?;
    let src = m.mk_list(&[x, y])?;
    let from = m.mk(TyView::Union(src))?;
    for (members, expected) in [([y, z, x], true), ([y, z, other], false), ([y, other, x], true)] {
        let list = m.mk_list(&members)?;
        let to = m.mk(TyView::Union(list))?;
        assert_eq!(m.coerce(None, from, to, false)?, expected);
    }
    Ok(())
}
