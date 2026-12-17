//! First-class structural error-union `?` widening & flow-sensitive `match` narrowing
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
//!    - Non-subsets and `&Union` references are rejected with [`UnionError::NotSubset`] /
//!      [`UnionError::RefCannotWiden`].
//! 2. **Flow-sensitive `match` narrowing ([`check_union_match_narrowing`])**: walks match arms in
//!    source order, removing each unguarded matched error variant from the active scrutinee union,
//!    collapsing a 1-remaining catch-all directly to `NarrowResult::Single(Ty)`, recording
//!    [`UnionPat::Variant`] / [`UnionPat::Residual`], and verifying exhaustiveness and arm
//!    reachability via [`check_match_exhaustiveness`].

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_ty::type_set::erase_regions;
use blaze_ty::union_ty::{
    MatchArm, MatchArmKind, MatchExhaustiveness, NarrowResult, TryWidenPlan, UnionError, UnionTy,
    check_match_exhaustiveness, plan_try_widen,
};
use blaze_ty::{Ty, TyCx};

use crate::columns::{AdjustKind, UnionPat};
use crate::ids::{ExprId, PatId};

/// Errors produced by structural error-union `?` widening or flow-sensitive `match` narrowing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnionTryError {
    /// Underlying structural union error (`NotSubset`, `RefCannotWiden`, `UnknownMember`, ...).
    Union(UnionError),
    Allocation(crate::AllocationCause),
    TagOverflow(blaze_own::blaze_int::Narrowed),
    /// Enclosing return error type is not a structural union.
    TargetNotUnion { target: Ty },
}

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
    /// Coercion adjustment recorded in `Checked::adjusts` (`None` for zero-cost `Identity`).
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
) -> Result<UnionTryDecision<'a>, UnionTryError> {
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
    sites: &[(ExprId, Ty, Ty)],
    dst_union: &UnionTy<'_>,
) -> Result<Vec<UnionTryDecision<'a>>, UnionTryError> using alloc: Alloc<'a> {
    let mut decisions = crate::scratch_vec(alloc);
    for &(expr, ok_ty, src_err) in sites {
        let decision = check_union_try_operator(cx, expr, ok_ty, src_err, dst_union, alloc)?;
        decisions.try_push(decision)
            .map_err(|r| UnionTryError::Allocation(r.why.into()))?;
    }
    Ok(LinearGuard::dismiss(decisions))
}

/// One arm passed to [`check_union_match_narrowing`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnionMatchArmInput {
    /// Pattern id of this `match` arm.
    pub pat: PatId,
    /// Union pattern kind and guard flag.
    pub arm: MatchArm,
}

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

impl DropWith<Alloc<'_>> for UnionMatchDecision<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.arms.drop_with(alloc);
    }
}

/// Checks a `match` expression over a structural [`UnionTy`] with flow-sensitive arm narrowing.
///
/// Each unguarded arm removes its matched variant(s) from the active remaining set so:
/// - Subsequent arms only see the remaining uncovered members.
/// - A catch-all arm reached with exactly 1 member left collapses cleanly to
///   `NarrowResult::Single(sole_ty)` and `UnionPat::Variant(sole_tag)`.
/// - A catch-all arm reached with 2+ members left binds the narrowed residual sub-union
///   (`NarrowResult::Union(...)`, `UnionPat::Residual`), ready for re-widening via `?`.
/// - Missing members and unreachable dead arms are reported via [`check_match_exhaustiveness`].
pub fn check_union_match_narrowing<'a>(
    cx: &mut TyCx<'_>,
    scrutinee: &UnionTy<'_>,
    arms: &[UnionMatchArmInput],
) -> Result<UnionMatchDecision<'a>, UnionTryError> using alloc: Alloc<'a> {
    let scratch = cx.tys.allocator();

    let mut raw_arms = crate::scratch_vec::<MatchArm>(scratch);
    with alloc = scratch { raw_arms.try_extend_from_iter(arms.iter().map(|input| input.arm)) }
        .map_err(|cause| UnionTryError::Allocation(cause.into()))?;
    let exhaustiveness = check_match_exhaustiveness(cx, scrutinee, &raw_arms, alloc)?;

    let member_count = scrutinee.len();
    let mut keep = crate::scratch_vec::<bool>(scratch);
    with alloc = scratch { keep.try_resize(member_count, true) }
        .map_err(|cause| UnionTryError::Allocation(cause.into()))?;
    let mut remaining_count = member_count;

    let mut arm_decisions = crate::scratch_vec(alloc);

    for input in arms {
        let decision = match input.arm.kind {
            MatchArmKind::Member(ty) => {
                let key = erase_regions(cx, ty, scratch);
                let Some(tag_u16) = scrutinee.tag_of_key(key) else {
                    return Err(UnionError::UnknownMember { key }.into());
                };
                let pos = usize::from(tag_u16);
                let live = keep.get_mut(pos).ok_or(UnionError::UnknownMember { key })?;
                if !*live {
                    let remaining_after = scrutinee.narrow_keep_mask(&keep, alloc);
                    UnionMatchArmDecision {
                        pat: input.pat,
                        union_pat: None,
                        bound_ty: NarrowResult::Empty,
                        remaining_after,
                    }
                } else {
                    let member_ty = scrutinee.members().get(pos).ok_or(UnionError::UnknownMember { key })?.ty;
                    if !input.arm.guarded {
                        *live = false;
                        remaining_count = remaining_count.saturating_sub(1);
                    }
                    let remaining_after = scrutinee.narrow_keep_mask(&keep, alloc);
                    UnionMatchArmDecision {
                        pat: input.pat,
                        union_pat: Some(UnionPat::Variant(u32::from(tag_u16))),
                        bound_ty: NarrowResult::Single(member_ty),
                        remaining_after,
                    }
                }
            }
            MatchArmKind::CatchAll => match remaining_count {
                0 => {
                    UnionMatchArmDecision {
                        pat: input.pat,
                        union_pat: None,
                        bound_ty: NarrowResult::Empty,
                        remaining_after: NarrowResult::Empty,
                    }
                }
                1 => {
                    let mut sole: Option<(usize, Ty)> = None;
                    for (idx, m) in scrutinee.members().iter().enumerate() {
                        if keep.get(idx).copied().unwrap_or(false) {
                            sole = Some((idx, m.ty));
                            break;
                        }
                    }
                    let (union_pat, bound_ty) = match sole {
                        Some((sole_idx, sole_ty)) => {
                            let tag = blaze_own::blaze_int::Cast::<usize, u16>::narrow(sole_idx)
                                .map_err(UnionTryError::TagOverflow)?;
                            (Some(UnionPat::Variant(u32::from(tag))), NarrowResult::Single(sole_ty))
                        }
                        None => (None, NarrowResult::Empty),
                    };
                    if !input.arm.guarded {
                        for slot in keep.iter_mut() {
                            *slot = false;
                        }
                        remaining_count = 0;
                    }
                    let remaining_after = scrutinee.narrow_keep_mask(&keep, alloc);
                    UnionMatchArmDecision {
                        pat: input.pat,
                        union_pat,
                        bound_ty,
                        remaining_after,
                    }
                }
                _ => {
                    let bound_ty = scrutinee.narrow_keep_mask(&keep, alloc);
                    if !input.arm.guarded {
                        for slot in keep.iter_mut() {
                            *slot = false;
                        }
                        remaining_count = 0;
                    }
                    let remaining_after = scrutinee.narrow_keep_mask(&keep, alloc);
                    UnionMatchArmDecision {
                        pat: input.pat,
                        union_pat: Some(UnionPat::Residual),
                        bound_ty,
                        remaining_after,
                    }
                }
            },
        };
        arm_decisions.try_push(decision)
            .map_err(|r| UnionTryError::Allocation(r.why.into()))?;
    }

    let final_remaining = scrutinee.narrow_keep_mask(&keep, alloc);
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
        Ty, TyCx, UnionError, UnionMatchArmInput, UnionPat, UnionTryError, UnionTy,
        check_union_match_narrowing, check_union_try_operator, check_union_try_sites,
    };
    use crate::infer::item_key;
    use blaze_ty::{List, Mutability, Region, UintTy};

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

        let result = with alloc = alloc { check_union_try_sites(&mut cx, &sites, &app_err) };
        let Ok(decisions) = result else {
            panic!("expected chained `?` widening to succeed");
        };
        let decisions = crate::zir::Guarded::new(decisions, alloc);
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
    fn try_operator_rejects_non_subset_and_reference_widening() {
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

        let Ok(app_err) = UnionTy::from_members(&mut cx, &[io_err, parse_err, timeout_err], alloc)
        else {
            panic!("failed to build app_err union");
        };
        let Ok(bad_sub) = UnionTy::from_members(&mut cx, &[io_err, net_err], alloc) else {
            panic!("failed to build bad_sub union");
        };
        let Ok(good_sub) = UnionTy::from_members(&mut cx, &[io_err, parse_err], alloc) else {
            panic!("failed to build good_sub union");
        };

        // Single unknown error `NetErr` is rejected with NotSubset.
        assert_eq!(
            check_union_try_operator(&mut cx, ExprId(10), Ty::UNIT, net_err, &app_err, alloc),
            Err(UnionTryError::Union(UnionError::NotSubset { missing_member: net_err }))
        );

        // Non-subset union `IoErr | NetErr` is rejected with NotSubset { missing_member: NetErr }.
        let bad_sub_ty = bad_sub.to_ty(&mut cx);
        assert_eq!(
            check_union_try_operator(&mut cx, ExprId(11), Ty::UNIT, bad_sub_ty, &app_err, alloc),
            Err(UnionTryError::Union(UnionError::NotSubset { missing_member: net_err }))
        );

        // Reference widening `&(IoErr | ParseErr)` -> `IoErr | ParseErr | TimeoutErr` is refused.
        let good_sub_ty = good_sub.to_ty(&mut cx);
        let ref_sub_ty = cx.tys.reference(Region::STATIC, good_sub_ty, Mutability::Not);
        assert_eq!(
            check_union_try_operator(&mut cx, ExprId(12), Ty::UNIT, ref_sub_ty, &app_err, alloc),
            Err(UnionTryError::Union(UnionError::RefCannotWiden))
        );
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
        let result = with alloc = alloc { check_union_match_narrowing(&mut cx, &u3, &arms) };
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
        let result = with alloc = alloc { check_union_match_narrowing(&mut cx, &u3, &arms_forward) };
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
        let result = with alloc = alloc { check_union_match_narrowing(&mut cx, &u3, &arms_incomplete) };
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
