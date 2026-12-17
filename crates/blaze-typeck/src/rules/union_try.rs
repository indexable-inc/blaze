//! Structural value unions, error-union `?` widening and flow-sensitive `match` narrowing
//! (`blaze-typeck::rules::union_try`).
//!
//! Connects `blaze_ty::union_ty`'s canonical union algebra to type-checker adjustment and pattern
//! records:
//!
//! 1. **Automatic `?` widening ([`check_union_try_operator`])**: inside a function returning
//!    `Result<U, E_out>` where `E_out` is a structural union (`IoErr | ParseErr | TimeoutErr`),
//!    evaluating `expr?` on `Result<T, E_in>` computes the exact [`TryWidenPlan`] and
//!    [`AdjustKind`] without manual `impl From` boilerplate:
//!    - `E_in == E_out` (or `!`): [`TryWidenPlan::Identity`], no adjustment.
//!    - Single member `A -> A | B | C`: [`TryWidenPlan::InjectMember`], `AdjustKind::UnionInject`.
//!    - Subset union `A | B -> A | B | C`: [`TryWidenPlan::RemapTags`], `AdjustKind::UnionWiden`.
//!    - Missing members yield [`UnionError::NotSubset`]. Strict widening behind a
//!      reference of matching mutability yields [`UnionError::RefCannotWiden`].
//! 2. **Flow-sensitive `match` narrowing ([`check_union_match_narrowing`])** removes whole
//!    members covered by unguarded arms, preserving the scrutinee's original tags for
//!    [`UnionPat::Variant`] and [`UnionPat::Residual`]. The pattern matrix checks exhaustiveness.

use blaze_own::Alloc;
use blaze_ty::union_ty::{TryWidenPlan, UnionError, UnionTy, plan_try_widen};
#[cfg(test)]
use blaze_own::{DropWith, LinearGuard, cap::Vec};
#[cfg(test)]
use blaze_ty::type_set::erase_regions;
#[cfg(test)]
use blaze_ty::union_ty::{
    MatchArm, MatchArmKind, MatchExhaustiveness, NarrowResult, check_match_exhaustiveness,
};
use blaze_ty::{Ty, TyCx};

use crate::columns::{AdjustKind, UnionPat};
use crate::ids::ExprId;
#[cfg(test)]
use crate::ids::PatId;

impl crate::PortableTys<'_> {
    /// Lower a union at any type position. ZIR stores singleton literals
    /// separately, so interleave them before assigning the source tags.
    /// The two callbacks resolve names and singleton types in the caller's scope.
    pub fn lower_zir_union(
        &mut self,
        view: &blaze_zir::ZirBodyView<'_>,
        ty: blaze_zir::body::TypeId,
        mut lower_type: impl FnMut(&mut Self, blaze_zir::body::TypeId) -> Result<crate::PTy, crate::zir::Refused>,
        mut lower_literal: impl FnMut(&mut Self, blaze_zir::body::UnionLiteral) -> Result<crate::PTy, crate::zir::Refused>,
    ) -> Result<crate::PTy, crate::zir::Refused> {
        use blaze_zir::body::{BadRow, TypeId, TypeRef};
        use crate::zir::Refused;
        let TypeRef::Union(list) = view.ty(ty)? else {
            return Err(Refused::Form { what: "expected union", range: view.site(view.type_range(ty)?)? });
        };
        let mut types = view.ids(list)?.iter().copied().map(TypeId);
        let alloc = self.alloc();
        let mut members = crate::scratch_vec(alloc);
        let mut push = |member| {
            with alloc = alloc { members.try_push(member) }.map_err(|r| crate::error::table_alloc(r.why))
        };
        let mut position = 0;
        for literal in view.union_literal_members(ty)? {
            let literal = literal?;
            while position < literal.position {
                let id = types.next().ok_or(BadRow { column: "union members", tag: u16::MAX })?;
                push(lower_type(self, id)?)?;
                position += 1;
            }
            push(lower_literal(self, literal)?)?;
            position = literal.position.checked_add(1).ok_or(crate::CheckError::Limit(crate::Limit::Table))?;
        }
        for id in types {
            push(lower_type(self, id)?)?;
        }
        let members = self.intern_list(&members)?;
        Ok(self.intern(crate::PNode::Union(members))?)
    }
}

impl crate::PTys<'_> {
    /// Instantiate a portable union from a signature or inferred output.
    /// The caller maps each portable member to its arena handle and applies
    /// its substitution, including substitutions inside aggregate members.
    /// The result uses the concrete arena's canonical tag order.
    pub fn instantiate_union<E>(
        &self,
        members: crate::List,
        cx: &mut TyCx<'_>,
        mut lower: impl FnMut(&mut TyCx<'_>, crate::PTy) -> Result<Ty, E>,
        mut substitute: impl FnMut(Ty) -> Ty,
        alloc: Alloc<'_>,
    ) -> Result<Ty, E>
    where
        E: From<crate::CheckError> + From<UnionError>,
    {
        let mut raw = crate::scratch_vec(alloc);
        for &member in self.list(members)? {
            let ty = lower(cx, member)?;
            if ty != Ty::NEVER {
                with alloc = alloc { raw.try_push(substitute(ty)) }.map_err(|r| crate::error::table_alloc(r.why))?;
            }
        }
        let union = UnionTy::from_members(cx, &raw, alloc)?;
        Ok(match union.members() {
            [] => Ty::NEVER,
            [only] => only.ty,
            [_, _, ..] => union.to_ty(cx),
        })
    }
}

#[cfg(test)]
/// Failures materializing the arm-by-arm narrowing trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnionTryError {
    /// Underlying structural union error (`NotSubset`, `RefCannotWiden`, `UnknownMember`, ...).
    Union(UnionError),
    Allocation(crate::AllocationCause),
    TagOverflow(blaze_own::blaze_int::Narrowed),
}

#[cfg(test)]
blaze_own::enum_from!(UnionTryError { Union(UnionError) });

/// Recorded type-checker decision for one `Result<ok_ty, src_err>?` expression inside a function
/// returning `Result<_, dst_union>`.
#[derive(Debug, PartialEq, Eq)]
pub struct UnionTryDecision<'a> {
    /// Expression id of the `?` operator site.
    pub expr: ExprId,
    /// Success type `T` produced when the `?` operand is `Ok(T)`.
    pub ok_ty: Ty,
    /// Incoming error type `E_in` on the `Err` path of the `?` operand.
    pub src_err: Ty,
    /// Exact compile-time coercion / re-tagging plan from `src_err` into `dst_union`.
    pub plan: TryWidenPlan<Alloc<'a>>,
    /// Error payload adjustment recorded separately from the success value's coercions.
    pub adjust: Option<AdjustKind>,
}

/// Checks a `?` operator site `Result<ok_ty, src_err>?` inside a function returning
/// `Result<_, dst_union>` where `dst_union` is a canonical structural union.
///
/// Computes the exact [`TryWidenPlan`] via [`plan_try_widen`] and derives the matching
/// [`AdjustKind`] (`None`, `UnionInject`, or `UnionWiden`).
pub fn check_union_try_operator<'a>(
    cx: &mut TyCx<'_>,
    expr: ExprId,
    ok_ty: Ty,
    src_err: Ty,
    dst_union: &UnionTy<'_>,
    alloc: Alloc<'a>,
) -> Result<UnionTryDecision<'a>, UnionError> {
    let plan = plan_try_widen(cx, src_err, dst_union, alloc)?;
    let adjust = match &plan {
        TryWidenPlan::Identity => None,
        TryWidenPlan::InjectMember { target_tag } => {
            Some(AdjustKind::UnionInject { variant: u32::from(*target_tag) })
        }
        TryWidenPlan::RemapTags(_) => Some(AdjustKind::UnionWiden),
    };
    Ok(UnionTryDecision { expr, ok_ty, src_err, plan, adjust })
}

/// Checks a sequence of chained `?` operator sites `(expr, ok_ty, src_err)` within one body
/// returning `Result<_, dst_union>`, recording each site's exact widening plan in order.
pub fn check_union_try_sites<'a>(
    cx: &mut TyCx<'_>,
    sites: impl IntoIterator<Item = (ExprId, Ty, Ty)>,
    dst_union: &UnionTy<'_>,
    alloc: Alloc<'a>,
) -> impl Iterator<Item = Result<UnionTryDecision<'a>, UnionError>> {
    sites.into_iter().map(move |(expr, ok, src)| check_union_try_operator(cx, expr, ok, src, dst_union, alloc))
}

/// Index by original tag. XOR cancels each removed tag, leaving the sole
/// survivor's original tag when the count reaches one.
pub(crate) struct UnionRemaining<'a> {
    alive: blaze_own::Vec<bool, Alloc<'a>>,
    count: usize,
    tag_xor: u32,
}

impl<'a> UnionRemaining<'a> {
    pub(super) fn new(n: u32, alloc: Alloc<'a>) -> Result<Self, blaze_own::AllocFailure> {
        let count = crate::u32_to_usize(n);
        let mut alive = blaze_own::Vec::try_with_capacity_in(count.min(super::MAX_INITIAL_CAPACITY), alloc)?;
        let mut tag_xor = 0;
        for tag in 0..n {
            alive.try_push(true).map_err(|r| r.why)?;
            tag_xor ^= tag;
        }
        Ok(Self { alive, count, tag_xor })
    }

    pub(super) fn len(&self) -> usize {
        self.count
    }

    pub(super) fn contains(&self, tag: u32) -> bool {
        self.alive.get(crate::u32_to_usize(tag)) == Some(&true)
    }

    pub(super) fn tags(&self) -> impl Iterator<Item = u32> + '_ {
        (0u32..).zip(self.alive.iter()).filter_map(|(tag, &alive)| alive.then_some(tag))
    }

    pub(super) fn residual_pattern(&self) -> Option<UnionPat> {
        match self.count {
            0 => None,
            1 => Some(UnionPat::Variant(self.tag_xor)),
            2.. => Some(UnionPat::Residual),
        }
    }

    #[cfg(test)]
    fn snapshot<'b>(&self, union: &UnionTy<'_>, alloc: Alloc<'b>) -> NarrowResult<'b> {
        if self.count == 0 {
            NarrowResult::Empty
        } else {
            union.narrow_keep_mask(self.alive.as_slice(), alloc)
        }
    }
}

/// Advance one whole-member pattern or catch-all. A guard may fail, so
/// guarded arms only inspect coverage. The exhaustiveness matrix handles
/// partial payload patterns, which cannot remove a whole member here.
pub(super) fn check_union_match_narrowing(
    remaining: &mut UnionRemaining<'_>,
    pattern: UnionPat,
    guarded: bool,
) -> Option<UnionPat> {
    match pattern {
        UnionPat::Variant(tag) => {
            let slot = remaining.alive.get_mut(crate::u32_to_usize(tag))?;
            if !*slot {
                return None;
            }
            if !guarded {
                *slot = false;
                remaining.count -= 1;
                remaining.tag_xor ^= tag;
            }
            Some(pattern)
        }
        UnionPat::Residual => {
            let bound = remaining.residual_pattern();
            if !guarded {
                remaining.alive.clear();
                remaining.count = 0;
                remaining.tag_xor = 0;
            }
            bound
        }
    }
}

#[cfg(test)]
/// One arm passed to [`check_union_match_arms`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnionMatchArmInput {
    /// Pattern id of this `match` arm.
    pub pat: PatId,
    /// Union pattern kind and guard flag.
    pub arm: MatchArm,
}

#[cfg(test)]
/// Flow-sensitive narrowing decision recorded for one arm of a `match` over a [`UnionTy`].
#[derive(Debug)]
pub struct UnionMatchArmDecision<'a> {
    /// Pattern id of this arm.
    pub pat: PatId,
    /// Pattern binding strategy recorded in `Checked::union_pats`:
    /// - `Some(UnionPat::Variant(tag))` for a concrete member arm or a catch-all narrowed to one
    ///   remaining concrete error type
    /// - `Some(UnionPat::Residual)` for a catch-all narrowed to a 2+ member sub-union
    /// - `None` when the arm is dead (unreachable)
    pub union_pat: Option<UnionPat>,
    /// Flow-sensitive type bound by this arm's pattern.
    pub bound_ty: NarrowResult<'a>,
    /// Residual uncovered union remaining after this arm executes (unchanged if guarded).
    pub remaining_after: NarrowResult<'a>,
}

#[cfg(test)]
/// Complete flow-sensitive narrowing and exhaustiveness outcome for a `match` over a [`UnionTy`].
#[derive(Debug)]
#[blaze::linear]
pub struct UnionMatchDecision<'a> {
    /// Per-arm flow-sensitive narrowing decisions in source order.
    pub arms: Vec<UnionMatchArmDecision<'a>>,
    /// Exhaustiveness and dead-arm verdict computed by [`check_match_exhaustiveness`].
    pub exhaustiveness: MatchExhaustiveness<Alloc<'a>>,
    /// Uncovered residual state after the final arm (`NarrowResult::Empty` iff exhaustive).
    pub final_remaining: NarrowResult<'a>,
}

#[cfg(test)]
impl DropWith<Alloc<'_>> for UnionMatchDecision<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.arms.drop_with(alloc);
    }
}

#[cfg(test)]
/// Checks a `match` expression over a structural [`UnionTy`] with flow-sensitive arm narrowing.
///
/// Each unguarded arm removes its matched variant(s) from the active remaining set so:
/// - Subsequent arms only see the remaining uncovered members.
/// - A catch-all arm reached with exactly 1 member left collapses cleanly to
///   `NarrowResult::Single(sole_ty)` and `UnionPat::Variant(sole_tag)`.
/// - A catch-all arm reached with 2+ members left binds the narrowed residual sub-union
///   (`NarrowResult::Union(...)`, `UnionPat::Residual`), ready for re-widening via `?`.
/// - Missing members and unreachable dead arms are reported via [`check_match_exhaustiveness`].
pub fn check_union_match_arms<'a>(
    cx: &mut TyCx<'_>,
    scrutinee: &UnionTy<'_>,
    arms: &[UnionMatchArmInput],
) -> Result<UnionMatchDecision<'a>, UnionTryError> using alloc: Alloc<'a> {
    let scratch = cx.tys.allocator();

    let mut raw_arms = crate::scratch_vec::<MatchArm>(scratch);
    with alloc = scratch { raw_arms.try_extend_from_iter(arms.iter().map(|input| input.arm)) }
        .map_err(|cause| UnionTryError::Allocation(cause.into()))?;
    let exhaustiveness = check_match_exhaustiveness(cx, scrutinee, &raw_arms, alloc)?;

    let member_count = blaze_own::blaze_int::Cast::<usize, u32>::narrow(scrutinee.len())
        .map_err(UnionTryError::TagOverflow)?;
    let mut remaining = UnionRemaining::new(member_count, scratch)
        .map_err(|cause| UnionTryError::Allocation(cause.into()))?;
    let mut arm_decisions = crate::scratch_vec(alloc);
    for input in arms {
        let (pattern, bound_ty) = match input.arm.kind {
            MatchArmKind::Member(ty) => {
                let key = erase_regions(cx, ty, scratch);
                let tag = scrutinee.tag_of_key(key).ok_or(UnionError::UnknownMember { key })?;
                let bound = if remaining.contains(u32::from(tag)) {
                    let member = scrutinee.members().get(usize::from(tag))
                        .ok_or(UnionError::UnknownMember { key })?;
                    NarrowResult::Single(member.ty)
                } else {
                    NarrowResult::Empty
                };
                (UnionPat::Variant(u32::from(tag)), bound)
            }
            MatchArmKind::CatchAll => (UnionPat::Residual, remaining.snapshot(scrutinee, alloc)),
        };
        let union_pat = check_union_match_narrowing(&mut remaining, pattern, input.arm.guarded);
        let decision = UnionMatchArmDecision {
            pat: input.pat,
            union_pat,
            bound_ty,
            remaining_after: remaining.snapshot(scrutinee, alloc),
        };
        arm_decisions.try_push(decision)
            .map_err(|r| UnionTryError::Allocation(r.why.into()))?;
    }

    let final_remaining = remaining.snapshot(scrutinee, alloc);
    Ok(UnionMatchDecision {
        arms: LinearGuard::dismiss(arm_decisions),
        exhaustiveness,
        final_remaining,
    })
}

#[cfg(test)]
mod tests {
    use super::{
        AdjustKind, ExprId, MatchArm, MatchExhaustiveness, NarrowResult, PatId, TryWidenPlan,
        Ty, TyCx, UnionError, UnionMatchArmInput, UnionPat, UnionTy,
        check_union_match_arms, check_union_try_operator, check_union_try_sites, erase_regions,
    };
    use crate::infer::item_key;
    use blaze_ty::{List, Mutability, Region, UintTy};

    enum InstanceError {
        Type(crate::CheckError),
        Union(UnionError),
    }

    impl core::fmt::Debug for InstanceError {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self {
                Self::Type(error) => core::fmt::Debug::fmt(error, f),
                Self::Union(error) => core::fmt::Debug::fmt(error, f),
            }
        }
    }

    blaze_own::enum_from!(InstanceError { Type(crate::CheckError), Union(UnionError) });

    #[test]
    fn instantiate_generic_error_member_before_assigning_tags() -> Result<(), InstanceError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let mut types = crate::PortableTys::new_in(alloc);
        let parameter = types.intern(crate::PNode::Param(0))?;
        let other = types.intern(crate::PNode::Char)?;
        let members = types.intern_list(&[parameter, other])?;
        let e = cx.tys.param(0);
        let b = Ty::uint(UintTy::U8);
        let c = Ty::CHAR;
        let bc = UnionTy::from_members(&mut cx, &[b, c], alloc)?.to_ty(&mut cx);
        for (argument, expected) in [(b, bc), (bc, bc), (c, c), (Ty::NEVER, c)] {
            let result = types.view().instantiate_union::<InstanceError>(
                members,
                &mut cx,
                |_, member| Ok(if member == parameter { e } else { c }),
                |member| if member == e { argument } else { member },
                alloc,
            )?;
            assert_eq!(result, expected);
        }
        let all_never = types.view().instantiate_union::<InstanceError>(
            members,
            &mut cx,
            |_, member| Ok(if member == parameter { e } else { Ty::NEVER }),
            |_| Ty::NEVER,
            alloc,
        )?;
        assert_eq!(all_never, Ty::NEVER);
        Ok(())
    }

    #[test]
    fn value_match_residual_agrees_with_direct_member_removal() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let (a, b, c) = (Ty::BOOL, Ty::CHAR, Ty::uint(UintTy::U8));
        let abc = UnionTy::from_members(&mut cx, &[a, b, c], alloc)?;
        let NarrowResult::Union(bc) = abc.narrow_without_member(&mut cx, a, alloc)? else {
            return Err(UnionError::UnknownMember { key: a });
        };
        let mut remaining = super::UnionRemaining::new(3, alloc).map_err(UnionError::AllocationRefused)?;
        for member in [a, b] {
            let tag = abc.tag_of_key(member).ok_or(UnionError::UnknownMember { key: member })?;
            let pat = UnionPat::Variant(u32::from(tag));
            assert_eq!(super::check_union_match_narrowing(&mut remaining, pat, false), Some(pat));
            let rest = remaining.snapshot(&abc, alloc);
            if member == a {
                assert!(matches!(rest, NarrowResult::Union(ref u) if u.eq_canonical(&bc)));
            } else {
                assert!(matches!(rest, NarrowResult::Single(t) if t == c));
                assert!(matches!(bc.narrow_without_member(&mut cx, b, alloc)?, NarrowResult::Single(t) if t == c));
            }
        }
        Ok(())
    }

    #[test]
    fn chained_try_operator_widens_three_distinct_errors_and_sub_unions() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let d1 = cx.tys.def(item_key(1));
        let d2 = cx.tys.def(item_key(2));
        let d3 = cx.tys.def(item_key(3));
        let io_err = cx.tys.adt(d1, List::EMPTY);
        let parse_err = cx.tys.adt(d2, List::EMPTY);
        let timeout_err = cx.tys.adt(d3, List::EMPTY);
        let u32_ty = Ty::uint(UintTy::U32);
        let u64_ty = Ty::uint(UintTy::U64);

        let Ok(app_err) = UnionTy::from_members(&mut cx, &[io_err, parse_err, timeout_err], alloc)
        else {
            panic!("failed to build IoErr | ParseErr | TimeoutErr");
        };
        let Ok(io_or_timeout) = UnionTy::from_members(&mut cx, &[timeout_err, io_err], alloc)
        else {
            panic!("failed to build IoErr | TimeoutErr");
        };
        let io_or_timeout_ty = io_or_timeout.to_ty(&mut cx);
        let app_err_ty = app_err.to_ty(&mut cx);

        // Chained `?` sites across IoErr, ParseErr, TimeoutErr, subset (IoErr | TimeoutErr), and identity:
        let sites = [
            (ExprId(0), u32_ty, io_err),
            (ExprId(1), Ty::BOOL, parse_err),
            (ExprId(2), u64_ty, timeout_err),
            (ExprId(3), Ty::UNIT, io_or_timeout_ty),
            (ExprId(4), u32_ty, app_err_ty),
        ];

        let decisions = blaze_own::Vec::from_iter_in(
            check_union_try_sites(&mut cx, sites, &app_err, alloc).map(crate::tests::success),
            alloc,
        );
        assert_eq!(decisions.len(), 5);

        // 1. IoErr -> InjectMember { target_tag: 0 } + AdjustKind::UnionInject { variant: 0 }
        assert_eq!(decisions[0].expr, ExprId(0));
        assert_eq!(decisions[0].ok_ty, u32_ty);
        assert_eq!(decisions[0].plan, TryWidenPlan::InjectMember { target_tag: 0 });
        assert_eq!(decisions[0].adjust, Some(AdjustKind::UnionInject { variant: 0 }));

        // 2. ParseErr -> InjectMember { target_tag: 1 } + AdjustKind::UnionInject { variant: 1 }
        assert_eq!(decisions[1].plan, TryWidenPlan::InjectMember { target_tag: 1 });
        assert_eq!(decisions[1].adjust, Some(AdjustKind::UnionInject { variant: 1 }));

        // 3. TimeoutErr -> InjectMember { target_tag: 2 } + AdjustKind::UnionInject { variant: 2 }
        assert_eq!(decisions[2].plan, TryWidenPlan::InjectMember { target_tag: 2 });
        assert_eq!(decisions[2].adjust, Some(AdjustKind::UnionInject { variant: 2 }));

        // 4. Subset (IoErr | TimeoutErr) -> RemapTags([0, 2]) + AdjustKind::UnionWiden
        let TryWidenPlan::RemapTags(ref tag_map) = decisions[3].plan else {
            panic!("expected RemapTags for subset union `?`");
        };
        assert_eq!(tag_map.as_slice(), &[0, 2]);
        assert_eq!(decisions[3].adjust, Some(AdjustKind::UnionWiden));

        // 5. Identical (IoErr | ParseErr | TimeoutErr) -> Identity + no adjustment
        assert_eq!(decisions[4].plan, TryWidenPlan::Identity);
        assert_eq!(decisions[4].adjust, None);
    }

    #[test]
    fn try_operator_rejects_non_subset_and_reference_widening() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let d10 = cx.tys.def(item_key(10));
        let d11 = cx.tys.def(item_key(11));
        let d12 = cx.tys.def(item_key(12));
        let d13 = cx.tys.def(item_key(13));
        let io_err = cx.tys.adt(d10, List::EMPTY);
        let parse_err = cx.tys.adt(d11, List::EMPTY);
        let timeout_err = cx.tys.adt(d12, List::EMPTY);
        let net_err = cx.tys.adt(d13, List::EMPTY);

        let app_err = UnionTy::from_members(&mut cx, &[io_err, parse_err, timeout_err], alloc)?;
        let bad_sub = UnionTy::from_members(&mut cx, &[io_err, net_err], alloc)?;
        let good_sub = UnionTy::from_members(&mut cx, &[io_err, parse_err], alloc)?;

        // Single unknown error `NetErr` is rejected with NotSubset.
        assert_eq!(
            check_union_try_operator(&mut cx, ExprId(10), Ty::UNIT, net_err, &app_err, alloc),
            Err(UnionError::NotSubset { missing_member: net_err })
        );

        // Non-subset union `IoErr | NetErr` is rejected with NotSubset { missing_member: NetErr }.
        let bad_sub_ty = bad_sub.to_ty(&mut cx);
        assert_eq!(
            check_union_try_operator(&mut cx, ExprId(11), Ty::UNIT, bad_sub_ty, &app_err, alloc),
            Err(UnionError::NotSubset { missing_member: net_err })
        );

        // A by-value destination has no reference member to widen into.
        let good_sub_ty = good_sub.to_ty(&mut cx);
        let ref_sub_ty = cx.tys.reference(Region::STATIC, good_sub_ty, Mutability::Not);
        let missing_member = erase_regions(&mut cx, ref_sub_ty, alloc);
        assert_eq!(
            check_union_try_operator(&mut cx, ExprId(12), Ty::UNIT, ref_sub_ty, &app_err, alloc),
            Err(UnionError::NotSubset { missing_member })
        );
        let app_ty = app_err.to_ty(&mut cx);
        let ref_app = cx.tys.reference(Region::STATIC, app_ty, Mutability::Not);
        let dst = UnionTy::from_members(&mut cx, &[ref_app, net_err], alloc)?;
        assert_eq!(
            check_union_try_operator(&mut cx, ExprId(13), Ty::UNIT, ref_sub_ty, &dst, alloc),
            Err(UnionError::RefCannotWiden)
        );
        Ok(())
    }

    #[test]
    fn flow_sensitive_match_narrowing_collapses_to_single_concrete_error_type() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let d20 = cx.tys.def(item_key(20));
        let d21 = cx.tys.def(item_key(21));
        let d22 = cx.tys.def(item_key(22));
        let d23 = cx.tys.def(item_key(23));
        let io_err = cx.tys.adt(d20, List::EMPTY);
        let parse_err = cx.tys.adt(d21, List::EMPTY);
        let timeout_err = cx.tys.adt(d22, List::EMPTY);
        let net_err = cx.tys.adt(d23, List::EMPTY);

        let Ok(u3) = UnionTy::from_members(&mut cx, &[io_err, parse_err, timeout_err], alloc) else {
            panic!("failed to build 3-member error union");
        };

        // 1. Match IoErr, then ParseErr, then catch-all `timeout => ...`:
        //    Arm 2 MUST narrow flow-sensitively to the single concrete type `TimeoutErr`!
        let arms = [
            UnionMatchArmInput { pat: PatId(0), arm: MatchArm::member(io_err) },
            UnionMatchArmInput { pat: PatId(1), arm: MatchArm::member(parse_err) },
            UnionMatchArmInput { pat: PatId(2), arm: MatchArm::catch_all() },
        ];
        let result = with alloc = alloc { check_union_match_arms(&mut cx, &u3, &arms) };
        let Ok(dec) = result else {
            panic!("expected exhaustive narrowing to succeed");
        };
        let dec = crate::zir::Guarded::new(dec, alloc);
        assert_eq!(dec.exhaustiveness, MatchExhaustiveness::Exhaustive);
        assert!(matches!(dec.final_remaining, NarrowResult::Empty));
        assert_eq!(dec.arms.len(), 3);

        // Arm 0: bound `IoErr`, remaining `ParseErr | TimeoutErr`.
        assert_eq!(dec.arms[0].union_pat, Some(UnionPat::Variant(0)));
        assert!(matches!(dec.arms[0].bound_ty, NarrowResult::Single(t) if t == io_err));
        let NarrowResult::Union(ref rem0) = dec.arms[0].remaining_after else {
            panic!("expected 2-member remaining union after Arm 0");
        };
        assert_eq!(rem0.len(), 2);

        // Arm 1: bound `ParseErr`, remaining collapses to `Single(TimeoutErr)`!
        assert_eq!(dec.arms[1].union_pat, Some(UnionPat::Variant(1)));
        assert!(matches!(dec.arms[1].bound_ty, NarrowResult::Single(t) if t == parse_err));
        assert!(matches!(dec.arms[1].remaining_after, NarrowResult::Single(t) if t == timeout_err));

        // Arm 2 (catch-all): bound collapses directly to concrete `Single(TimeoutErr)` + Variant(2)!
        assert_eq!(dec.arms[2].union_pat, Some(UnionPat::Variant(2)));
        assert!(matches!(dec.arms[2].bound_ty, NarrowResult::Single(t) if t == timeout_err));
        assert!(matches!(dec.arms[2].remaining_after, NarrowResult::Empty));

        // 2. Match IoErr, forward residual `rest` into caller's `ParseErr | TimeoutErr | NetErr`:
        let arms_forward = [
            UnionMatchArmInput { pat: PatId(10), arm: MatchArm::member(io_err) },
            UnionMatchArmInput { pat: PatId(11), arm: MatchArm::catch_all() },
        ];
        let result = with alloc = alloc { check_union_match_arms(&mut cx, &u3, &arms_forward) };
        let Ok(fwd_dec) = result else {
            panic!("expected residual narrowing to succeed");
        };
        let fwd_dec = crate::zir::Guarded::new(fwd_dec, alloc);
        assert_eq!(fwd_dec.exhaustiveness, MatchExhaustiveness::Exhaustive);
        assert_eq!(fwd_dec.arms[1].union_pat, Some(UnionPat::Residual));
        let NarrowResult::Union(ref residual_union) = fwd_dec.arms[1].bound_ty else {
            panic!("expected 2-member residual union on catch-all arm");
        };
        let Ok(caller_err) =
            UnionTy::from_members(&mut cx, &[parse_err, timeout_err, net_err], alloc)
        else {
            panic!("failed to build caller union");
        };
        let residual_ty = residual_union.to_ty(&mut cx);
        let Ok(re_widen) =
            check_union_try_operator(&mut cx, ExprId(50), Ty::UNIT, residual_ty, &caller_err, alloc)
        else {
            panic!("expected residual union to widen into caller union");
        };
        let TryWidenPlan::RemapTags(ref remap) = re_widen.plan else {
            panic!("expected RemapTags for residual widening");
        };
        assert_eq!(remap.as_slice(), &[0, 1]);
        assert_eq!(re_widen.adjust, Some(AdjustKind::UnionWiden));

        // 3. Non-exhaustive match reports exact missing witness and keeps it in `final_remaining`.
        let arms_incomplete = [
            UnionMatchArmInput { pat: PatId(20), arm: MatchArm::guarded_member(io_err) },
            UnionMatchArmInput { pat: PatId(21), arm: MatchArm::member(parse_err) },
        ];
        let result = with alloc = alloc { check_union_match_arms(&mut cx, &u3, &arms_incomplete) };
        let Ok(inc_dec) = result else {
            panic!("expected non-exhaustive analysis result");
        };
        let inc_dec = crate::zir::Guarded::new(inc_dec, alloc);
        let MatchExhaustiveness::MissingMembers(ref missing) = inc_dec.exhaustiveness else {
            panic!("expected MissingMembers");
        };
        assert_eq!(missing.as_slice(), &[io_err, timeout_err]);
        let NarrowResult::Union(ref final_rem) = inc_dec.final_remaining else {
            panic!("expected 2-member final_remaining");
        };
        assert_eq!(final_rem.len(), 2);
    }
}
