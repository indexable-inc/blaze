//! Specialization at a ground selection: among the impls that hold, the most specific one is
//! the one used (walk list-AJ, P9).
//!
//! The pinned alloc enables `min_specialization` and writes, in library/alloc/src/string.rs,
//! `impl<T: fmt::Display + ?Sized> ToString for T { default fn to_string(&self) .. }` beside
//! `impl ToString for str` (and `String`, `char`, `bool`, `u8`, `i8`, `Cow<'_, str>`,
//! `fmt::Arguments<'_>`); core's library/core/src/fmt/mod.rs has `impl<W: Write + ?Sized>
//! SpecWriteFmt for &mut W { default fn spec_write_fmt .. }` beside `impl<W: Write>
//! SpecWriteFmt for &mut W`. At an instance (`<str as ToString>::to_string`, `write_fmt` at a
//! sized writer) both impls hold.
//!
//! The rule (specialization is unstable, so RFC 1210 and the library's own feature are the
//! evidence): impl A specializes impl B when every trait reference A applies to, B applies to:
//! A's trait reference, its parameters left rigid, is an instance of B's (B's header unifies
//! with it, B's parameters fresh variables), and B's where-clauses hold under A's where-clauses
//! as assumptions. At a ground selection the impl that specializes every other holding impl is
//! chosen; when none does (or two do, which only identical headers can), the selection is the
//! `Overlap` it always was. Whether B's item is `default` is the definition check's question
//! (a program whose specializing impl overrides a non-`default` item is refused there), not the
//! instance's.

use crate::error::CheckError;
use crate::ids::ItemKey;
use crate::infer::InferCtxIn;
use crate::instance::{ClauseRole, NoClosures, ResolveError, header_args, import, import_list, register_impl_clauses, unify_header};
use crate::portable::PTys;
use crate::ty::{FulfillErrorKind, Goal, Ty, TypeCtx};
use crate::world::{ImplHeader, PClause, Question, Reads, World};

/// Where-clause `c` of a record in `types`, imported with `Param(i)` as `subst[i]` (a
/// parameter past `subst` stays a rigid `TyView::Param(i)`), as a goal; `None` for an outlives
/// clause (borrow checking, D148).
pub(crate) fn clause_goal(cx: &mut InferCtxIn<'_, '_>, types: PTys<'_>, c: PClause, subst: &[Ty]) -> Result<Option<Goal>, CheckError> {
    Ok(Some(match c {
        PClause::Trait { trait_, args } => Goal::Trait { trait_, args: import_list(cx, &mut NoClosures, types, args, subst, 0)? },
        PClause::Projection { trait_, args, name, term } => Goal::Projection {
            trait_,
            args: import_list(cx, &mut NoClosures, types, args, subst, 0)?,
            name,
            term: import(cx, &mut NoClosures, types, term, subst, 0)?,
        },
        PClause::Const { cond, args } => Goal::ConstHolds { cond, args: import_list(cx, &mut NoClosures, types, args, subst, 0)? },
        PClause::ForFields { container, trait_, args } => Goal::ForFields {
            container: import(cx, &mut NoClosures, types, container, subst, 0)?,
            trait_,
            args: import_list(cx, &mut NoClosures, types, args, subst, 0)?,
        },
        PClause::RowLacks { row, field } => {
            let row = import(cx, &mut NoClosures, types, row, subst, 0)?;
            Goal::ConstHolds { cond: crate::world::row_condition(field), args: cx.mk_list(&[row])? }
        }
        PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. } => return Ok(None),
    }))
}

/// Whether impl `a` specializes impl `b` (both impls of `trait_`): A's trait reference with
/// its own parameters rigid, B's header unified against it with fresh variables by kind, B's
/// where-clauses proved with only A's assumed. A snapshot can undo writes but cannot hide
/// existing assumptions or pending obligations, so only reuse an isolated context.
pub(crate) fn specializes<W: World>(
    cx: &mut InferCtxIn<'_, '_>,
    reads: &mut Reads<'_, '_, W>,
    a: ItemKey,
    b: ItemKey,
    trait_: ItemKey,
) -> Result<bool, ResolveError> {
    let Some(ha) = reads.impl_header(a)? else { return Err(ResolveError::Missing(Question::ImplHeader(a))) };
    let Some(hb) = reads.impl_header(b)? else { return Err(ResolveError::Missing(Question::ImplHeader(b))) };
    // Both came out of the selection of `trait_`; anything else is a caller's slip, refused by
    // name rather than answered.
    if ha.trait_ != Some(trait_) {
        return Err(ResolveError::NoImpl { trait_, item: a });
    }
    if hb.trait_ != Some(trait_) {
        return Err(ResolveError::NoImpl { trait_, item: b });
    }
    if !cx.isolated_selection() {
        let mut clean = crate::infer::InferCtx::post_analysis_in(cx.alloc());
        return specializes_in(&mut clean, reads, a, &ha, b, &hb);
    }
    let s = cx.snapshot();
    let r = specializes_in(cx, reads, a, &ha, b, &hb);
    cx.rollback_to(s);
    r
}

fn specializes_in<W: World>(
    cx: &mut InferCtxIn<'_, '_>,
    reads: &mut Reads<'_, '_, W>,
    a: ItemKey,
    ha: &ImplHeader<'_>,
    b: ItemKey,
    hb: &ImplHeader<'_>,
) -> Result<bool, ResolveError> {
    // A's trait reference, self first, imported with an empty substitution: its parameters
    // stay rigid `Param(i)` (and `ConstParam(i)`), as in A's own definition check.
    let a_args = header_args(cx, ha, &[], None)?;
    let a_ref = cx.mk_list(&a_args)?;
    // A's where-clauses (its implied sizedness included) are the param env.
    let wa = reads.predicates(a)?;
    register_impl_clauses(cx, a, &wa, ClauseRole::Assume)?;
    // B's header, its parameters fresh variables by kind, against A's trait reference.
    let Some((fresh, mut params)) = unify_header(cx, hb, a_ref)? else { return Ok(false) };
    let wb = reads.predicates(b)?;
    register_impl_clauses(cx, b, &wb, ClauseRole::Prove(&fresh, &mut params))?;
    impl_clauses_hold(cx, reads, b)
}

/// A single failed clause disproves the conjunction even if another clause overflowed.
/// Ambiguity alone must never become a cached negative specialization answer.
pub(crate) fn impl_clauses_hold<W: World>(
    cx: &mut InferCtxIn<'_, '_>,
    reads: &mut Reads<'_, '_, W>,
    imp: ItemKey,
) -> Result<bool, ResolveError> {
    cx.select_all(reads)?;
    let mut outcome = Ok(true);
    while let Some(error) = cx.next_error() {
        match error.kind {
            FulfillErrorKind::Unsatisfied | FulfillErrorKind::Mismatch => outcome = Ok(false),
            FulfillErrorKind::Ambiguous => {
                if outcome == Ok(true) {
                    outcome = Err(ResolveError::NotGround { item: imp });
                }
            }
        }
    }
    outcome
}

/// Of the impls of `trait_` that hold (`holding`, in selection order, at least one), the one
/// that specializes every other; `Overlap` naming two of them when none does, or when a
/// second one does too.
pub(crate) fn most_specific<W: World>(
    cx: &mut InferCtxIn<'_, '_>,
    reads: &mut Reads<'_, '_, W>,
    trait_: ItemKey,
    holding: &[ItemKey],
) -> Result<usize, ResolveError> {
    let (Some(&first), Some(&second)) = (holding.first(), holding.get(1)) else {
        return match holding.first() {
            Some(_) => Ok(0),
            None => Err(ResolveError::NotGround { item: trait_ }),
        };
    };
    // Specialization is inclusion of applicable trait references. If the
    // current candidate covers the next one, keep the earlier representative
    // (including on equality). Otherwise it cannot be a winner. Incomparable
    // candidates can still have a common specialization later in the list.
    let (mut winner, mut chosen) = (0, first);
    for (i, &other) in holding.iter().enumerate().skip(1) {
        if !specializes(cx, reads, chosen, other, trait_)? {
            winner = i;
            chosen = other;
        }
    }
    // All later rows were proved above. Check the skipped prefix before
    // diagnosing a tie, so incomparable rows retain the original diagnostic.
    for &other in holding.iter().take(winner) {
        if !specializes(cx, reads, chosen, other, trait_)? {
            return Err(ResolveError::Overlap { trait_, first, second });
        }
    }
    // By transitivity any other winner must specialize this one and vice
    // versa. A single reverse pass detects equivalent headers in source order.
    for (i, &other) in holding.iter().enumerate() {
        if i != winner && specializes(cx, reads, other, chosen, trait_)? {
            return Err(ResolveError::Overlap { trait_, first: chosen, second: other });
        }
    }
    Ok(winner)
}

#[cfg(test)]
mod tests {
    use super::{FulfillErrorKind, Goal, Reads, ResolveError, TypeCtx, specializes};
    use crate::fixture::Fx;
    use crate::infer::InferCtx;
    use crate::portable::{PNode, PortableTys};

    #[test]
    fn inductive_cycle_leaves_specialization_undecided_unless_another_clause_fails() {
        let mut fx = Fx::new();
        let t = fx.param(0);
        let byte = fx.u8();
        let recursive = fx.tr("Recursive", 1, Default::default(), &[]);
        let missing = fx.tr("Missing", 1, Default::default(), &[]);
        let show = fx.tr("Show", 1, Default::default(), &[]);
        let cycle = fx.bound(recursive, &[t]);
        let fails = fx.bound(missing, &[t]);
        fx.imp("impl<T: Recursive> Recursive for T", 1, t, Some((recursive, &[])), &[], [cycle].into());
        let a = fx.imp("impl Show for u8", 0, byte, Some((show, &[])), &[], Default::default());
        let b = fx.imp("impl<T: Recursive> Show for T", 1, t, Some((show, &[])), &[], [cycle].into());
        let c = fx.imp("impl<T: Recursive + Missing> Show for T", 1, t, Some((show, &[])), &[], [cycle, fails].into());
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::post_analysis_in(alloc);
        let mut reads = Reads::new_in(&fx, alloc);
        assert_eq!(specializes(&mut cx, &mut reads, a, b, show), Err(ResolveError::NotGround { item: b }));
        assert_eq!(specializes(&mut cx, &mut reads, a, c, show), Ok(false));
        assert!(cx.isolated_selection());
    }

    #[test]
    fn owner_bound_selects_an_impl_without_making_the_blanket_equivalent() -> Result<(), ResolveError> {
        let mut fx = Fx::new();
        let t = fx.param(0);
        let bound = fx.tr("Bound", 1, Default::default(), &[]);
        let show = fx.tr("Show", 1, Default::default(), &[]);
        let required = fx.bound(bound, &[t]);
        let blanket = fx.imp("impl<T> Show for T", 1, t, Some((show, &[])), &[], Default::default());
        let restricted = fx.imp("impl<T: Bound> Show for T", 1, t, Some((show, &[])), &[], [required].into());
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::post_analysis_in(alloc);
        let mut reads = Reads::new_in(&fx, alloc);
        let mut ground = PortableTys::new_in(alloc);
        let param = ground.intern(PNode::Param(0))?;
        // In the restricted impl's body both candidates hold. Its T: Bound is irrelevant
        // when deciding whether the blanket implies the restricted impl for all T.
        let selected = crate::instance::select_owning_owner(
            &mut cx, &mut reads, restricted, None, show, &[param], &mut ground,
        )?;
        let Some((chosen, args)) = selected else { panic!("both impls hold") };
        assert_eq!(chosen, restricted);
        assert_eq!(ground.view().list(args)?, &[param]);
        assert!(cx.isolated_selection());
        assert!(!specializes(&mut cx, &mut reads, blanket, restricted, show)?);

        // A pending unsatisfied owner obligation also cannot disprove the reverse direction.
        let boolean = cx.mk(crate::ty::TyView::Bool)?;
        let args = cx.mk_list(&[boolean])?;
        cx.register(crate::ty::Obligation {
            goal: Goal::Trait { trait_: bound, args },
            cause: crate::ty::Cause::Body,
        })?;
        assert!(specializes(&mut cx, &mut reads, restricted, blanket, show)?);
        cx.select_all(&mut reads)?;
        assert_eq!(cx.next_error().map(|e| e.kind), Some(FulfillErrorKind::Unsatisfied));
        Ok(())
    }
}
