//! The least upper bound of two fn items (or a fn item and a closure that captures nothing) at
//! a coercion site with several sources: rustc_hir_typeck/src/coercion.rs,
//! `try_find_coercion_lub`'s first case ("Function items or non-capturing closures of differing
//! IDs or GenericArgs").
//!
//! The Reference, "Type coercions", "Least upper bound coercions", and "Function item types":
//! each fn item has its own zero-sized type, and where the arms of an `if` or a `match` are two
//! different fn items of one signature, both coerce to the fn pointer of that signature. std's
//! own source rests on it: library/std/src/sys/sync/rwlock/queue.rs:362 (`RwLock::
//! lock_contended`), `let update_fn = if write { write_lock } else { read_lock };`, where
//! `write_lock` and `read_lock` are both `fn(State) -> Option<State>` (queue.rs:145, :151).
//! Before this case the second arm was E0308, "found FnDef(read_lock), expected
//! FnDef(write_lock)": the owner's hello world stopped there.
//!
//! The order: the two types unified first (one fn item at equal arguments, or one closure,
//! stays itself: nothing is reified); else each side's fn pointer (a fn item's with its own
//! header; a closure's with the Rust ABI and, beside a fn item, that item's safety, else safe:
//! rustc's `closure_sig_as_fn_ptr_ty` with `b_sig.safety()` / `Safety::Safe`), the two pointers
//! unified after taking the union of their required effects; every
//! earlier source of the site and the new one record the pointer as their adjustment
//! (`ReifyFnPointer` or `ClosureFnPointer`). Two pointers that do not unify (another signature,
//! ABI or safety) are the site's mismatch: nothing else is tried after this case, as in rustc.
//! A closure that captures anything is not this case (rustc's `is_capturing_closure`).
//! A fn item is reified by the one rule (rules/reify.rs): an intrinsic on either side is
//! refused by name at its own source, and the site becomes the error type.
//!
//! An existing pointer also participates in the effect union, including the pointer produced
//! by a previous pair of arms. Only items reify, and a safety widening remains a separate step.
//!
//! The other direction ([`Machine::lub_earlier_to_new`]; the Reference, "Least upper bound
//! coercions"; rustc's `try_find_coercion_lub`, "Then try to coerce the previous expressions to
//! the type of the new one"): when the new source does not coerce to the site's type, every
//! earlier source coerces to the new source's type instead, each recording the adjustments
//! for ordinary coercions. Only when no
//! earlier source carries an adjustment of its own, a noop reborrow aside; else the plain lub
//! (equal types). A noop reborrow (rustc's `try_find_coercion_lub`: "other than noop
//! reborrows") is a builtin deref and a borrow of the mutability of the source's own reference
//! type (`&mut *b` where `b: &mut T`, recorded when `b` met an earlier `&mut T`): it is
//! REPLACED by the new adjustments, which begin with that same deref (rustc's
//! `apply_adjustments`: "A reborrow has no effect before a dereference"): its two rows are
//! overwritten in place and the rest pushed. In place is sound: this runs at the walk's
//! coercion site, never inside a probe (a probe is a closure over the machine, and the walk's
//! frames are not inside one), so no snapshot taken before those rows is rolled back over them;
//! rules/mut_places.rs writes adjustment rows in place the same way.
//!
//! A safe `#[target_feature]` fn's pointer is `unsafe` outside its features
//! (rules/target_feature.rs): beside a safe fn item, where only safety sets the two pointers
//! apart, the site is Rust's refusal by name at the gated item
//! ([`DiagCode::TargetFeatureToSafeFnPointer`]); two gated items meet at `unsafe fn(..)`; a
//! closure beside a gated item takes `unsafe` (rustc's `closure_sig_as_fn_ptr_ty` with the
//! item's signature's safety).

use crate::columns::AdjustKind;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Malformed, Stop};
use crate::ids::{ExprId, FnPtrHeader, Safety};
use crate::machine::Machine;
use crate::rules::reify::Reify;
use crate::rules::target_feature::Gate;
use crate::ty::{Cause, Ty, TyView, TypeCtx};
use crate::world::World;
use blaze_ty::effect_ty::EffectSet;

fn joined_effects(a: Option<EffectSet>, b: Option<EffectSet>) -> EffectSet {
    a.unwrap_or(EffectSet::HOST_ALL).union(b.unwrap_or(EffectSet::HOST_ALL))
}

/// What [`Machine::fn_lub`] found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FnLub {
    /// The site goes on to its plain coercions.
    NotFns,
    /// The site's type is now this (the merged type itself, or the fn pointer both reify to).
    Merged(Ty),
    /// Both are fns, and their pointers do not unify: the site's mismatch.
    Mismatch,
}

/// An earlier source's adjustments, as the lub's second direction sees them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Earlier {
    /// None.
    Plain,
    /// A noop reborrow (the module doc): the rows of its deref and its borrow.
    Reborrow(usize, usize),
    /// Any other: the plain lub only.
    Other,
}

/// One side of the lub, before it is reified.
#[derive(Clone, Copy, Debug)]
enum Side {
    /// A fn item and its arguments.
    Item(crate::ids::ItemKey, crate::ty::TyList),
    /// A closure that captures nothing, and its signature's list (inputs then output).
    Closure(crate::ty::TyList),
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    /// Join an open site only when one arm already admits every value of the other.
    /// A fixed integer target uses expression coercion instead, since a literal
    /// can belong to a refinement even when its full type does not.
    /// For equal-width pointer and fixed integers, prefer the pointer type
    /// independently of which arm appeared first.
    pub(crate) fn integer_lub(&mut self, merged: Ty, ty: Ty) -> Option<Ty> {
        if merged == ty || !self.body.package_edition().allows_pattern_widening() {
            return None;
        }
        let pointer = matches!(self.view(ty),
            TyView::Uint(crate::UintTy::Usize) | TyView::Int(crate::IntTy::Isize));
        let (first, second) = if pointer { (ty, merged) } else { (merged, ty) };
        if self.integer_widens(second, first) {
            Some(first)
        } else {
            self.integer_widens(first, second).then_some(second)
        }
    }

    /// The fn-item case of the lub of `merged` (the site's type so far) and `ty` (source `e`'s
    /// type) at site `site`; the module doc says the order.
    pub(crate) fn fn_lub(&mut self, site: u32, e: ExprId, merged: Ty, ty: Ty) -> Result<FnLub, Stop> {
        let merged = self.ty.shallow_resolve(merged);
        let ty = self.ty.shallow_resolve(ty);
        if let Some(a) = self.ty.fn_ptr_header(merged) {
            if let Some(b) = self.ty.fn_ptr_header(ty) {
                if b.is_unsafe() && !a.is_unsafe() {
                    return self.pointer_lub(site, None, ty, merged);
                }
                return self.pointer_lub(site, Some(e), merged, ty);
            }
            if matches!(self.view(ty), TyView::FnDef(..)) {
                return self.pointer_lub(site, Some(e), merged, ty);
            }
            return Ok(FnLub::NotFns);
        }
        if self.ty.fn_ptr_header(ty).is_some() {
            #[cfg(test)]
            if self.plant == crate::machine::Plant::LubEarlierOff {
                return Ok(FnLub::NotFns);
            }
            if matches!(self.view(merged), TyView::FnDef(..)) {
                return self.pointer_lub(site, None, ty, merged);
            }
            return Ok(FnLub::NotFns);
        }
        // Repeated uses of the same closure keep its type even when it captures.
        // Avoid a body-sized capture walk per arm before discovering that identity.
        if merged == ty && matches!(self.view(merged), TyView::Closure(..) | TyView::FnDef(..)) {
            return Ok(FnLub::Merged(merged));
        }
        let Some(a) = self.fn_side(merged)? else { return Ok(FnLub::NotFns) };
        let Some(b) = self.fn_side(ty)? else { return Ok(FnLub::NotFns) };
        if self.commit_if(|m| Ok::<_, Stop>(if m.unify(merged, ty)? { Some(()) } else { None }))?.is_some() {
            return Ok(FnLub::Merged(merged));
        }
        let cause = Cause::Expr(e);
        // The site's side is named at its first source, the new side at `e`.
        let first = self.checked_coerce_site(site)?.first_source;
        let cause_a = Cause::Expr(self.lub_source(first)?.0);
        let (pa, ga) = match self.side_ptr(merged, a, b, cause_a)? {
            Reify::Ptr { ty, gated, .. } => (ty, gated),
            Reify::NoSig => return Ok(FnLub::Mismatch),
            Reify::Refused => return Ok(FnLub::Merged(self.common.err)),
        };
        let (pb, gb) = match self.side_ptr(ty, b, a, cause)? {
            Reify::Ptr { ty, gated, .. } => (ty, gated),
            Reify::NoSig => return Ok(FnLub::Mismatch),
            Reify::Refused => return Ok(FnLub::Merged(self.common.err)),
        };
        // Both branches flow into the same pointer. A still-latent closure
        // or an unmarked item carries the ordinary host pointer budget.
        let (ea, eb) = (self.ty.declared_fn_effects(pa), self.ty.declared_fn_effects(pb));
        let (pa, pb) = if ea != eb {
            let joined = joined_effects(ea, eb);
            (self.ty.with_fn_effects(pa, joined)?, self.ty.with_fn_effects(pb, joined)?)
        } else {
            (pa, pb)
        };
        if self.commit_if(|m| Ok::<_, Stop>(if m.unify(pa, pb)? { Some(()) } else { None }))?.is_none() {
            // One side a gated `#[target_feature]` fn, the other safe, and nothing else apart:
            // Rust's refusal by name at the gated side's source (the module doc); the site is
            // the error type, so no second finding follows.
            if ga != gb {
                let (gated_ptr, other_ptr, at, found) = if ga { (pa, pb, cause_a, merged) } else { (pb, pa, cause, ty) };
                if self.only_safety_apart(gated_ptr, other_ptr)? {
                    self.diag(DiagCode::TargetFeatureToSafeFnPointer, At::of(at), About::types(other_ptr, found));
                    return Ok(FnLub::Merged(self.common.err));
                }
            }
            return Ok(FnLub::Mismatch);
        }
        let ka = Self::reify_kind(a);
        let kb = Self::reify_kind(b);
        // Every earlier source of this site had the merged type with no adjustment of its own
        // (a `!` source keeps its `NeverToAny` and is not listed: rustc's `apply_adjustments`
        // keeps a `NeverToAny`); each now reifies to the pointer.
        let mut cur = first;
        while cur != u32::MAX {
            let (src, next) = self.lub_source(cur)?;
            self.adjust.push((src, ka, pa));
            cur = next;
        }
        self.adjust.push((e, kb, pa));
        Ok(FnLub::Merged(pa))
    }

    /// Widen an existing pointer's effects before checking the other signature. `source`
    /// names the new arm when it converts, or is absent when earlier arms convert together.
    fn pointer_lub(&mut self, site: u32, source: Option<ExprId>, ptr: Ty, other: Ty) -> Result<FnLub, Stop> {
        let first = self.checked_coerce_site(site)?.first_source;
        let at = match source {
            Some(e) => e,
            None => self.lub_source(first)?.0,
        };
        let item = self.view(other);
        let src = if let TyView::FnDef(k, args) = item {
            match self.reify_fn_item(other, k, args, Cause::Expr(at))? {
                Reify::Ptr { ty, gated, .. } => {
                    if gated && matches!(self.view(ptr), TyView::FnPtr(_, h) if h.safety == Safety::Safe) {
                        self.diag(DiagCode::TargetFeatureToSafeFnPointer, At::Expr(at), About::types(ptr, other));
                        return Ok(FnLub::Merged(self.common.err));
                    }
                    ty
                }
                Reify::NoSig => return Ok(FnLub::Mismatch),
                Reify::Refused => return Ok(FnLub::Merged(self.common.err)),
            }
        } else {
            other
        };
        let (Some(a), Some(b)) = (self.ty.fn_ptr_header(ptr), self.ty.fn_ptr_header(src)) else {
            return Ok(FnLub::Mismatch);
        };
        let (ea, eb) = (a.declared_effects(), b.declared_effects());
        let joined = joined_effects(ea, eb);
        let target = if ea == eb || ea == Some(joined) {
            ptr
        } else {
            self.ty.with_fn_effects(ptr, joined)?
        };
        if !self.coerce(None, src, target, false)? {
            return Ok(FnLub::Mismatch);
        }
        let widen = a.is_unsafe() && !b.is_unsafe();
        let reify = matches!(item, TyView::FnDef(..));
        if reify || widen {
            let record = |m: &mut Self, e| {
                if reify {
                    m.adjust.push((e, AdjustKind::ReifyFnPointer, if widen { src } else { target }));
                }
                if widen {
                    m.adjust.push((e, AdjustKind::UnsafeFnPointer, target));
                }
            };
            if let Some(e) = source {
                record(self, e);
            } else {
                let mut cur = first;
                while cur != u32::MAX {
                    let (e, next) = self.lub_source(cur)?;
                    record(self, e);
                    cur = next;
                }
            }
        }
        Ok(FnLub::Merged(target))
    }

    /// `t` as a side of the lub: a fn item, or a closure that captures nothing; else `None`.
    fn fn_side(&mut self, t: Ty) -> Result<Option<Side>, Stop> {
        let head = self.view(t);
        if let TyView::FnDef(k, args) = head {
            return Ok(Some(Side::Item(k, args)));
        }
        let TyView::Closure(c, sig) = head else { return Ok(None) };
        let TyView::FnPtr(l, _) = self.view(sig) else { return Ok(None) };
        Ok(self.can_reify_closure(c)?.then_some(Side::Closure(l)))
    }

    /// The fn pointer `side` (of type `t`) reifies to beside `other`: a fn item by the one rule
    /// (rules/reify.rs, which refuses an intrinsic by name at `cause`); [`Reify::NoSig`] when a
    /// fn item's signature is not in the world (no pointer, so no lub).
    fn side_ptr(&mut self, t: Ty, side: Side, other: Side, cause: Cause) -> Result<Reify, Stop> {
        match side {
            Side::Item(k, args) => self.reify_fn_item(t, k, args, cause),
            Side::Closure(l) => {
                let safety = match other {
                    Side::Item(k, _) => {
                        let own = match self.reads.fn_sig(k)? {
                            Some(sig) => sig.header.safety,
                            None => return Ok(Reify::NoSig),
                        };
                        let attrs = self.reads.attrs(k)?;
                        match self.feature_gate(attrs, own)? {
                            Gate::Open => own,
                            // The item's pointer is `unsafe` here; a body with features of its
                            // own is refused at the item's own side (rules/reify.rs).
                            Gate::Unsafe | Gate::FeatureBody => Safety::Unsafe,
                        }
                    }
                    Side::Closure(_) => Safety::Safe,
                };
                let header = FnPtrHeader { safety, ..FnPtrHeader::RUST };
                let ty = self.mk(TyView::FnPtr(l, header))?;
                Ok(Reify::Ptr { ty, list: l, header, gated: false })
            }
        }
    }

    /// Ordinary sources are appended in order. Reject cycles before replaying adjustments.
    fn lub_source(&self, index: u32) -> Result<(ExprId, u32), CheckError> {
        let (src, next) = self.checked_coerce_source(index)?;
        if next <= index {
            return Err(CheckError::Malformed(Malformed::List { column: "coerce_sources", start: index, len: 1 }));
        }
        Ok((src, next))
    }

    /// Whether the `unsafe` fn pointer `gated` would unify with `other` were it safe (asked in a
    /// probe: nothing bound).
    fn only_safety_apart(&mut self, gated: Ty, other: Ty) -> Result<bool, Stop> {
        let TyView::FnPtr(l, h) = self.view(gated) else { return Ok(false) };
        let safe = self.ty.rebuild_view(gated, TyView::FnPtr(l, FnPtrHeader { safety: Safety::Safe, ..h }))?;
        self.probe(|m| m.unify(safe, other))
    }

    /// Earlier source `src`'s adjustments so far (the module doc): none, a noop reborrow (its
    /// two rows), or any other. O(1) via `AdjustLog::rows_rev`.
    fn earlier_adjust(&mut self, src: ExprId) -> Result<Earlier, Stop> {
        let mut rows = self.adjust.rows_rev(src);
        let Some(r1) = rows.next() else { return Ok(Earlier::Plain) };
        let Some(r0) = rows.next() else { return Ok(Earlier::Other) };
        if rows.next().is_some() {
            return Ok(Earlier::Other);
        }
        let ks = self.adjust.column::<1>();
        let (Some(&k0), Some(&k1)) = (ks.get(r0), ks.get(r1)) else {
            return Err(CheckError::Malformed(Malformed::Expr(src)).into());
        };
        let AdjustKind::Deref { overloaded: None } = k0 else { return Ok(Earlier::Other) };
        let AdjustKind::Borrow { mutbl, raw: false, .. } = k1 else { return Ok(Earlier::Other) };
        let source_ty = self.checked_expr_ty(src)?;
        let own = self.ty.shallow_resolve(source_ty);
        Ok(if matches!(self.view(own), TyView::Ref(m, _) if m == mutbl) {
            Earlier::Reborrow(r0, r1)
        } else {
            Earlier::Other
        })
    }

    /// The lub's other direction (the module doc): every earlier source of site `site`, whose
    /// type is the site's `merged`, coerced to the new source's type `ty`, each recording the
    /// same adjustments (a noop reborrow's two rows overwritten by the first two); `Some(ty)`
    /// when taken. `None`: not taken and nothing bound or written (an earlier source carries an
    /// adjustment other than a noop reborrow, there is none, a side is unresolved, they do not
    /// coerce, or a reborrow is there and the new adjustments do not begin with a builtin deref
    /// and a second row). Runs only after the new source failed to coerce to `merged`, so the
    /// scans of the adjustments per earlier source are off the common path.
    pub(crate) fn lub_earlier_to_new(&mut self, site: u32, merged: Ty, ty: Ty) -> Result<Option<Ty>, Stop> {
        #[cfg(test)]
        let reborrow_on = self.plant != crate::machine::Plant::LubReborrowOff;
        #[cfg(not(test))]
        let reborrow_on = true;
        let mut first = None;
        let mut reborrows = false;
        let cm = self.checked_coerce_site(site)?;
        let mut cur = cm.first_source;
        let mut expressions = 0;
        while cur != u32::MAX {
            let (src, next) = self.lub_source(cur)?;
            expressions += 1;
            match self.earlier_adjust(src)? {
                Earlier::Plain => {}
                Earlier::Reborrow(..) if reborrow_on => reborrows = true,
                Earlier::Reborrow(..) | Earlier::Other => return Ok(None),
            }
            if first.is_none() {
                first = Some(src);
            }
            cur = next;
        }
        // A bare break/return contributes a forced unit but has no value expression
        // to adjust. Never widen only the explicit sources (e.g. () to () | bool).
        // Diverging sources are absent from both counts.
        if expressions != cm.pushed {
            return Ok(None);
        }
        let Some(first) = first else { return Ok(None) };
        if self.is_err(merged) || self.is_never(merged) || self.is_ty_var(merged) || self.is_ty_var(ty) {
            return Ok(None);
        }
        let cause = Cause::Expr(first);
        let got = self.commit_if(|m| {
            if m.try_coerce(merged, ty, false, cause)?.is_none() {
                return Ok(None);
            }
            // A reborrow is replaced only by adjustments that begin with its own deref.
            if reborrows && !matches!(
                m.deferred.adj_scratch.as_slice(),
                [(AdjustKind::Deref { overloaded: None }, _), _, ..]
            )
            {
                return Ok(None);
            }
            Ok::<_, Stop>(Some(()))
        })?;
        if got.is_none() {
            self.deferred.value_mut().adj_scratch.clear();
            return Ok(None);
        }
        let mut cur = self.checked_coerce_site(site)?.first_source;
        while cur != u32::MAX {
            let (src, next) = self.lub_source(cur)?;
            let earlier = self.earlier_adjust(src)?;
            let mut adjustments = self.deferred.adj_scratch.iter().copied();
            if let Earlier::Reborrow(d, b) = earlier {
                // The two rows are overwritten in place (the module doc says why that is sound).
                let (Some((k0, t0)), Some((k1, t1))) = (adjustments.next(), adjustments.next()) else {
                    return Err(CheckError::Malformed(Malformed::List {
                        column: "adj_scratch", start: 0, len: 2,
                    }).into());
                };
                self.adjust.set_kind_ty(d, k0, t0);
                self.adjust.set_kind_ty(b, k1, t1);
            }
            for (kind, target) in adjustments {
                self.adjust.push((src, kind, target));
            }
            cur = next;
        }
        self.deferred.value_mut().adj_scratch.clear();
        Ok(Some(ty))
    }

    fn reify_kind(side: Side) -> AdjustKind {
        match side {
            Side::Item(..) => AdjustKind::ReifyFnPointer,
            Side::Closure(_) => AdjustKind::ClosureFnPointer,
        }
    }

    /// Least upper bound of two GPU uniformity wrapper arms (`Uniform<T>`, `SubgroupUniform<T>`,
    /// `Varying<T>`): joins `ua.join(ub)`, unifies the inner `T`, and records
    /// [`AdjustKind::UniformityWiden`] on whichever side(s) are narrower.
    pub(crate) fn uniformity_lub(&mut self, site: u32, e: ExprId, merged: Ty, ty: Ty) -> Result<Option<Ty>, Stop> {
        let Some((ua, inner_a)) = self.uniformity_wrapper(merged)? else { return Ok(None) };
        let Some((ub, inner_b)) = self.uniformity_wrapper(ty)? else { return Ok(None) };
        if ua == ub {
            return Ok(None);
        }
        let target_u = ua.join(ub);
        let target_ty = if target_u == ua { merged } else { ty };
        if self.commit_if(|m| Ok::<_, Stop>(if m.unify(inner_a, inner_b)? { Some(()) } else { None }))?.is_none() {
            return Ok(None);
        }
        if ua < target_u {
            let mut cur = self.checked_coerce_site(site)?.first_source;
            while cur != u32::MAX {
                let (src, next) = self.lub_source(cur)?;
                self.adjust.push((src, AdjustKind::UniformityWiden, target_ty));
                cur = next;
            }
        }
        if ub < target_u {
            self.adjust.push((e, AdjustKind::UniformityWiden, target_ty));
        }
        Ok(Some(target_ty))
    }
}

#[cfg(test)]
mod tests {
    use crate::columns::AdjustKind;
    use crate::fixture::{Bb, Fx, show};
    use crate::ids::{ExprId, FnPtrHeader, ItemKey, Mutbl, UintTy};
    use crate::infer::InferCtx;
    use crate::portable::PNode;

    #[test]
    fn integer_coercion_and_join_use_the_target_and_every_range() -> Result<(), crate::error::Stop> {
        use crate::machine::{Machine, Plant, Source};
        use crate::ty::TyView;
        use crate::world::Reads;
        use blaze_air::checked_arith::TargetPtrBits;

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let owner = fx.func("join", 0, &[], unit, [].into());
        use crate::pattern_domain::{BuiltinDomainKind, PatternDomainCheck, RefinedDomainTy};
        use crate::tests::success;
        let port = success(PatternDomainCheck::check_refinement_alias_predicate(
            blaze_ty::pat_ty::IdxIntTy::U16,
            RefinedDomainTy::new(BuiltinDomainKind::IntInterval, "1.."),
            None, success(edition::PackageEdition::of_manifest("blaze-2026.11")),
        )).lower(&mut fx.t)?;
        fx.finish();
        for edition in [None, Some(edition::BlazeEdition::Blaze2026_11)] {
            let mut body = Bb::new();
            body.blaze_edition(edition);
            let arms = [body.int(None), body.int(None)];
            let http = body.int_valued(None, 80);
            let https = body.int_valued(None, 443);
            let invalid = body.int_valued(None, 0);
            let root = body.bool();
            let mut cx = InferCtx::new_in(alloc);
            let mut m = Machine::new_in(body.view(owner, root), Reads::new_in(&fx, alloc), &mut cx, Plant::None, alloc)?;
            let word = m.mk(TyView::Uint(UintTy::Usize))?;
            let small = m.mk(TyView::Uint(UintTy::U32))?;
            let big = m.mk(TyView::Uint(UintTy::U64))?;
            let byte = m.mk(TyView::Uint(UintTy::U8))?;
            let signed = m.mk(TyView::Int(crate::IntTy::I32))?;
            let port = m.lower_sig_ty(fx.t.view(), port, crate::Cause::Body)?;
            let literal = m.fresh_int()?;
            assert_eq!(m.coerce(Some(http), literal, port, false)?, edition.is_some());
            assert!(!m.coerce(Some(invalid), literal, port, false)?);
            assert_eq!(m.coerce(None, port, small, false)?, edition.is_some());
            assert!(!m.coerce(None, port, byte, false)?);
            if edition.is_some() {
                let base = m.mk(TyView::Uint(UintTy::U16))?;
                for (next, expected) in [(https, port), (invalid, m.common.err)] {
                    let site = m.new_coerce_many(port)?;
                    m.coerce_many_push(site, Source::Expr(http), base)?;
                    m.coerce_many_push(site, Source::Expr(next), base)?;
                    assert_eq!(m.coerce_many_complete(site)?, expected);
                }
            }
            let mut range = |ty, lo, hi| -> Result<_, crate::error::Stop> {
                let a = m.mk(TyView::ConstValue { ty, bits: lo })?;
                let b = m.mk(TyView::ConstValue { ty, bits: hi })?;
                let list = m.mk_list(&[a, b])?;
                m.mk(TyView::Pat(ty, list))
            };
            let valid = range(signed, 0, 255)?;
            let bad = range(signed, u128::from(u32::MAX), 255)?;
            let bounded = range(word, 0, u128::from(u32::MAX))?;
            let tag = m.mk(TyView::Never)?;
            let digest = m.mk_list(&[tag, valid])?;
            let set = m.mk(TyView::Pat(signed, digest))?;
            assert!(!m.coerce(None, set, byte, false)?);
            assert!(!m.coerce(None, bad, byte, false)?);
            for bits in [Some(TargetPtrBits::Bits32), Some(TargetPtrBits::Bits64), None] {
                m.target_ptr_bits = bits;
                assert_eq!(m.coerce(None, small, word, false)?, edition.is_some());
                assert_eq!(m.coerce(None, bounded, small, false)?, edition.is_some());
                assert_eq!(m.coerce(None, valid, byte, false)?, edition.is_some());
                assert_eq!(m.coerce(None, big, word, false)?,
                    edition.is_some() && bits == Some(TargetPtrBits::Bits64));
                if edition.is_some() {
                    for order in [[small, word], [word, small], [bounded, small], [small, bounded]] {
                        let hint = m.fresh()?;
                        let site = m.new_coerce_many(hint)?;
                        for (arm, ty) in arms.into_iter().zip(order) {
                            m.coerce_many_push(site, Source::Expr(arm), ty)?;
                        }
                        let expected = if order.contains(&bounded) { small } else { word };
                        assert_eq!(m.coerce_many_complete(site)?, expected);
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn pointer_and_item_effect_joins_ignore_arm_order() -> Result<(), crate::error::Stop> {
        use crate::machine::{Machine, Plant, Source};
        use crate::ty::{Ty, TyView};
        use crate::world::Reads;
        use blaze_ty::effect_ty::{EffectRow, EffectSet};

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let noop = fx.func("noop", 0, &[], unit, [].into());
        let read = fx.func("read", 0, &[], unit, [].into());
        let send = fx.func("send", 0, &[], unit, [].into());
        fx.set_effect_row(noop, EffectRow::PURE);
        fx.set_effect_row(read, EffectRow::concrete(EffectSet::BLOCK));
        fx.set_effect_row(send, EffectRow::concrete(EffectSet::SUSPEND));
        fx.finish();
        let mut body = Bb::new();
        let arms = [body.bool(), body.bool(), body.bool()];
        let root = body.bool();
        let mut cx = InferCtx::new_in(alloc);
        let tys = &mut cx.terms.cx.tys;
        let io = tys.mk_ty_list(&[blaze_ty::Ty::UNIT]);
        let mut ptr = |effects| Ty(tys.fn_ptr(io, blaze_ty::FnHeader::RUST.with_effects(effects)).node().bits());
        let pure = ptr(EffectSet::PURE);
        let block = ptr(EffectSet::BLOCK);
        let suspend = ptr(EffectSet::SUSPEND);
        let expected = ptr(EffectSet::BLOCK.union(EffectSet::SUSPEND));
        let mut m = Machine::new_in(body.view(noop, root), Reads::new_in(&fx, alloc), &mut cx, Plant::None, alloc)?;
        let args = m.mk_list(&[])?;
        let f = m.mk(TyView::FnDef(noop, args))?;
        let g = m.mk(TyView::FnDef(read, args))?;
        let h = m.mk(TyView::FnDef(send, args))?;
        for [a, b, c] in [[f, g, h], [pure, g, h], [f, block, suspend], [pure, block, suspend]] {
            for order in [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]] {
                let hint = m.fresh()?;
                let site = m.new_coerce_many(hint)?;
                for (arm, ty) in arms.into_iter().zip(order) {
                    m.coerce_many_push(site, Source::Expr(arm), ty)?;
                }
                assert_eq!(m.coerce_many_complete(site)?, expected);
            }
        }
        Ok(())
    }

    fn run_check(
        fx: &Fx, b: &Bb, owner: ItemKey, root: ExprId,
    ) -> Result<crate::Checked<'static>, crate::error::CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::new_in(alloc);
        match crate::check_with(&b.view(owner, root), fx, &mut cx, &crate::world::Needs::new_in(alloc), crate::machine::Plant::None, alloc)? {
            crate::Outcome::Done(c) => Ok(c),
            crate::Outcome::Need(n) => panic!("unexpected need: {n:?}"),
        }
    }

    #[test]
    fn large_match_and_array_200_coercible_arms_are_deterministic() -> Result<(), crate::error::CheckError> {
        const ARMS: usize = 200;
        let mut fx = Fx::new();
        let u8_ = fx.ty(PNode::Uint(UintTy::U8));
        let usize_ = fx.ty(PNode::Uint(UintTy::Usize));
        let unit = fx.unit();
        let fn_io = fx.list(&[u8_, u8_]);
        let fn_ptr = fx.ty(PNode::FnPtr(fn_io, FnPtrHeader::RUST));
        let four = fx.ty(PNode::ConstValue { ty: usize_, bits: 4 });
        let arr = fx.ty(PNode::Array(u8_, four));
        let slice = fx.ty(PNode::Slice(u8_));
        let r_arr = fx.r(Mutbl::Mut, arr);
        let r_slice = fx.r(Mutbl::Mut, slice);
        fx.func("f_a", 0, &[u8_], u8_, [].into());
        fx.func("f_b", 0, &[u8_], u8_, [].into());
        let main = fx.func("main", 0, &[fn_ptr, r_arr, r_slice], unit, [].into());
        fx.finish();

        let mut b = Bb::new();
        let p_fn = b.param("p_fn");
        let p_arr = b.param("p_arr");
        let p_slice = b.param("p_slice");

        // 1. 200-arm match: 199 arms of `f_a`, last arm `f_b` -> all 200 reify via `fn_lub`.
        let scr1 = b.bool();
        let match_arms: [_; ARMS] = core::array::from_fn(|i| {
            let pat = b.wild();
            let arm = b.path(&[if i + 1 < ARMS { "f_a" } else { "f_b" }]);
            (pat, arm)
        });
        let m1 = b.match_(scr1, &match_arms);
        let f1 = b.bind("f1");
        let s1 = b.let_(f1, None, m1);

        // 2. 200-element array: 199 elements of `f_a`, last element `p_fn: fn(u8) -> u8`
        //    -> all 199 earlier elements reify via `pointer_lub`.
        let arr_elems: [_; ARMS] = core::array::from_fn(|i| {
            if i + 1 < ARMS { b.path(&["f_a"]) } else { b.local(p_fn) }
        });
        let arr_expr = b.array(&arr_elems);
        let f2 = b.bind("f2");
        let s2 = b.let_(f2, None, arr_expr);

        // 3. 200-arm match: 199 arms of `p_arr: &mut [u8; 4]` (accumulating noop reborrows
        //    on arms 1..199), last arm `p_slice: &mut [u8]` -> earlier reborrows overwritten
        //    in place and unsized via `lub_earlier_to_new` + `AdjustLog`.
        let scr2 = b.bool();
        let reborrow_arms: [_; ARMS] = core::array::from_fn(|i| {
            let pat = b.wild();
            let arm = b.local(if i + 1 < ARMS { p_arr } else { p_slice });
            (pat, arm)
        });
        let m2 = b.match_(scr2, &reborrow_arms);
        let f3 = b.bind("f3");
        let s3 = b.let_(f3, None, m2);

        let root = b.block(&[s1, s2, s3], None);
        let c1 = run_check(&fx, &b, main, root)?;
        let c2 = run_check(&fx, &b, main, root)?;
        assert!(c1.diags.is_empty(), "expected no diags, got {:?}", c1.diags);
        assert_eq!(show(&fx, c1.types.view(), c1.local_ty[f1.ix()]), "fn(u8) -> u8");
        assert_eq!(show(&fx, c1.types.view(), c1.local_ty[f3.ix()]), "&mut [u8]");

        // Every arm in `m1` has exactly one `ReifyFnPointer` adjustment.
        let mut m1_reified = 0usize;
        for i in 0..c1.adjusts.len() {
            let e = c1.adjusts.column::<0>()[i];
            let k = c1.adjusts.column::<1>()[i];
            if match_arms.iter().any(|&(_, arm)| arm == e) && k == AdjustKind::ReifyFnPointer {
                m1_reified += 1;
            }
        }
        assert_eq!(m1_reified, ARMS);

        // Every earlier arm in `m2` (0..199) has exactly 3 adjustments: Deref, Borrow(Mut), Unsize
        // (noop reborrows replaced in place, never stacked).
        for &(_, arm) in reborrow_arms.iter().take(ARMS - 1) {
            let kinds = (0..c1.adjusts.len())
                .filter(|&i| c1.adjusts.column::<0>()[i] == arm)
                .map(|i| c1.adjusts.column::<1>()[i]);
            assert!(kinds.eq([
                AdjustKind::Deref { overloaded: None },
                AdjustKind::Borrow { mutbl: Mutbl::Mut, two_phase: false, raw: false },
                AdjustKind::Unsize,
            ]), "unexpected reborrow adjustments for {arm:?}");
        }

        // Exact determinism across independent runs.
        assert_eq!(c1.adjusts.column::<0>(), c2.adjusts.column::<0>());
        assert_eq!(c1.adjusts.column::<1>(), c2.adjusts.column::<1>());
        Ok(())
    }
}
