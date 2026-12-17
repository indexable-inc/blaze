//! Late lint routing over settled inference and the body's item-relative columns.

use blaze_lint_defs::{Level, LintId};
use blaze_own::AllocFailure;
use blaze_own::blaze_int::{Cast, idx};
use blaze_own::cap::Vec as Column;

use crate::body::{BodyView, Expr, Lit, Pat, Stmt};
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{Edition, ExprId, ItemKey, Name, PatId, Range, StmtId};
use crate::machine::Machine;
use crate::ty::{Ty, TyView, TypeCtx};
use crate::world::{Def, World};

#[repr(u8)]
#[derive(Clone, Copy)]
pub(super) enum Rule {
    PathStatements, NoopMethodCall, UnusedVariables, UnusedAssignments, UnreachableCode, EqOp, ErasingOp,
    AbsurdExtremeComparisons, NeverLoop, SelfAssignment, IneffectiveBitMask, OutOfBoundsIndexing,
    CastAbsToUnsigned, MisrefactoredAssignOp, BoolComparison, UnnecessaryCast, CloneOnCopy,
    RedundantPatternMatching, MatchBool, SingleMatch, OrThenUnwrap, SingleCharPattern, IterNth, IterCount,
    OrFunCall, ExpectFunCall, LenZero, EquatableIfLet, AlmostCompleteRange, OptionIfLetElse, ManualMemcpy,
    UselessVec, CmpOwned, ManualStrip, RedundantClone, SignificantDropInScrutinee, CollectionIsNeverRead,
    CastSliceDifferentSizes, ImpossibleComparisons, RedundantComparisons, InvertedSaturatingSub,
    PanickingUnwrap, ZstOffset, ConstIsEmpty, OptionZipNone, RedundantLocals, SingleRangeInVecInit,
    ZeroRepeatSideEffects, ManualContains, AsPtrCastMut, IterOnEmptyCollections, IterOnSingleItems,
    SearchIsSome, UnnecessaryStructInitialization, UnusedResults, TrivialNumericCasts, TrivialCasts,
    UnconditionalPanic, AmbiguousWidePointerComparisons, UnpredictableFunctionPointerComparisons,
    IterNextLoop, CharIndicesAsByteIndices, InfiniteIter, LetUnderscoreLock, NotUnsafePtrArgDeref,
    ReadLineWithoutTrim, SizeOfInElementCount, UninitVec, UnitReturnExpectingOrd, UnsoundCollectionTransmute,
    UnusedIoAmount, IfLetMutex, FunctionItemReferences, ForgettingReferences, DroppingReferences,
    ForgettingCopyTypes, DroppingCopyTypes, WhileImmutableCondition,
}

impl Rule {
    const ALL: &[Self] = &[
        Self::PathStatements, Self::NoopMethodCall, Self::UnusedVariables, Self::UnusedAssignments,
        Self::UnreachableCode, Self::EqOp, Self::ErasingOp, Self::AbsurdExtremeComparisons, Self::NeverLoop,
        Self::SelfAssignment, Self::IneffectiveBitMask, Self::OutOfBoundsIndexing, Self::CastAbsToUnsigned,
        Self::MisrefactoredAssignOp, Self::BoolComparison, Self::UnnecessaryCast, Self::CloneOnCopy,
        Self::RedundantPatternMatching, Self::MatchBool, Self::SingleMatch, Self::OrThenUnwrap,
        Self::SingleCharPattern, Self::IterNth, Self::IterCount, Self::OrFunCall, Self::ExpectFunCall,
        Self::LenZero, Self::EquatableIfLet, Self::AlmostCompleteRange, Self::OptionIfLetElse,
        Self::ManualMemcpy, Self::UselessVec, Self::CmpOwned, Self::ManualStrip, Self::RedundantClone,
        Self::SignificantDropInScrutinee, Self::CollectionIsNeverRead, Self::CastSliceDifferentSizes,
        Self::ImpossibleComparisons, Self::RedundantComparisons, Self::InvertedSaturatingSub,
        Self::PanickingUnwrap, Self::ZstOffset, Self::ConstIsEmpty, Self::OptionZipNone,
        Self::RedundantLocals, Self::SingleRangeInVecInit, Self::ZeroRepeatSideEffects, Self::ManualContains,
        Self::AsPtrCastMut, Self::IterOnEmptyCollections, Self::IterOnSingleItems, Self::SearchIsSome,
        Self::UnnecessaryStructInitialization, Self::UnusedResults, Self::TrivialNumericCasts,
        Self::TrivialCasts, Self::UnconditionalPanic, Self::AmbiguousWidePointerComparisons,
        Self::UnpredictableFunctionPointerComparisons, Self::IterNextLoop, Self::CharIndicesAsByteIndices,
        Self::InfiniteIter, Self::LetUnderscoreLock, Self::NotUnsafePtrArgDeref, Self::ReadLineWithoutTrim,
        Self::SizeOfInElementCount, Self::UninitVec, Self::UnitReturnExpectingOrd,
        Self::UnsoundCollectionTransmute, Self::UnusedIoAmount, Self::IfLetMutex,
        Self::FunctionItemReferences, Self::ForgettingReferences, Self::DroppingReferences,
        Self::ForgettingCopyTypes, Self::DroppingCopyTypes, Self::WhileImmutableCondition,
    ];

    pub(super) const fn bit(self) -> u128 {
        match self {
            Self::PathStatements => 1u128 << 0,
            Self::NoopMethodCall => 1u128 << 1,
            Self::UnusedVariables => 1u128 << 2,
            Self::UnusedAssignments => 1u128 << 3,
            Self::UnreachableCode => 1u128 << 4,
            Self::EqOp => 1u128 << 5,
            Self::ErasingOp => 1u128 << 6,
            Self::AbsurdExtremeComparisons => 1u128 << 7,
            Self::NeverLoop => 1u128 << 8,
            Self::SelfAssignment => 1u128 << 9,
            Self::IneffectiveBitMask => 1u128 << 10,
            Self::OutOfBoundsIndexing => 1u128 << 11,
            Self::CastAbsToUnsigned => 1u128 << 12,
            Self::MisrefactoredAssignOp => 1u128 << 13,
            Self::BoolComparison => 1u128 << 14,
            Self::UnnecessaryCast => 1u128 << 15,
            Self::CloneOnCopy => 1u128 << 16,
            Self::RedundantPatternMatching => 1u128 << 17,
            Self::MatchBool => 1u128 << 18,
            Self::SingleMatch => 1u128 << 19,
            Self::OrThenUnwrap => 1u128 << 20,
            Self::SingleCharPattern => 1u128 << 21,
            Self::IterNth => 1u128 << 22,
            Self::IterCount => 1u128 << 23,
            Self::OrFunCall => 1u128 << 24,
            Self::ExpectFunCall => 1u128 << 25,
            Self::LenZero => 1u128 << 26,
            Self::EquatableIfLet => 1u128 << 27,
            Self::AlmostCompleteRange => 1u128 << 28,
            Self::OptionIfLetElse => 1u128 << 29,
            Self::ManualMemcpy => 1u128 << 30,
            Self::UselessVec => 1u128 << 31,
            Self::CmpOwned => 1u128 << 32,
            Self::ManualStrip => 1u128 << 33,
            Self::RedundantClone => 1u128 << 34,
            Self::SignificantDropInScrutinee => 1u128 << 35,
            Self::CollectionIsNeverRead => 1u128 << 36,
            Self::CastSliceDifferentSizes => 1u128 << 37,
            Self::ImpossibleComparisons => 1u128 << 38,
            Self::RedundantComparisons => 1u128 << 39,
            Self::InvertedSaturatingSub => 1u128 << 40,
            Self::PanickingUnwrap => 1u128 << 41,
            Self::ZstOffset => 1u128 << 42,
            Self::ConstIsEmpty => 1u128 << 43,
            Self::OptionZipNone => 1u128 << 44,
            Self::RedundantLocals => 1u128 << 45,
            Self::SingleRangeInVecInit => 1u128 << 46,
            Self::ZeroRepeatSideEffects => 1u128 << 47,
            Self::ManualContains => 1u128 << 48,
            Self::AsPtrCastMut => 1u128 << 49,
            Self::IterOnEmptyCollections => 1u128 << 50,
            Self::IterOnSingleItems => 1u128 << 51,
            Self::SearchIsSome => 1u128 << 52,
            Self::UnnecessaryStructInitialization => 1u128 << 53,
            Self::UnusedResults => 1u128 << 54,
            Self::TrivialNumericCasts => 1u128 << 55,
            Self::TrivialCasts => 1u128 << 56,
            Self::UnconditionalPanic => 1u128 << 57,
            Self::AmbiguousWidePointerComparisons => 1u128 << 58,
            Self::UnpredictableFunctionPointerComparisons => 1u128 << 59,
            Self::IterNextLoop => 1u128 << 60,
            Self::CharIndicesAsByteIndices => 1u128 << 61,
            Self::InfiniteIter => 1u128 << 62,
            Self::LetUnderscoreLock => 1u128 << 63,
            Self::NotUnsafePtrArgDeref => 1u128 << 64,
            Self::ReadLineWithoutTrim => 1u128 << 65,
            Self::SizeOfInElementCount => 1u128 << 66,
            Self::UninitVec => 1u128 << 67,
            Self::UnitReturnExpectingOrd => 1u128 << 68,
            Self::UnsoundCollectionTransmute => 1u128 << 69,
            Self::UnusedIoAmount => 1u128 << 70,
            Self::IfLetMutex => 1u128 << 71,
            Self::FunctionItemReferences => 1u128 << 72,
            Self::ForgettingReferences => 1u128 << 73,
            Self::DroppingReferences => 1u128 << 74,
            Self::ForgettingCopyTypes => 1u128 << 75,
            Self::DroppingCopyTypes => 1u128 << 76,
            Self::WhileImmutableCondition => 1u128 << 77,
        }
    }

    const fn id(self) -> LintId {
        match self {
            Self::PathStatements => LintId::named("path_statements"),
            Self::NoopMethodCall => LintId::named("noop_method_call"),
            Self::UnusedVariables => LintId::named("unused_variables"),
            Self::UnusedAssignments => LintId::named("unused_assignments"),
            Self::UnreachableCode => LintId::named("unreachable_code"),
            Self::EqOp => LintId::named("clippy::eq_op"),
            Self::ErasingOp => LintId::named("clippy::erasing_op"),
            Self::AbsurdExtremeComparisons => LintId::named("clippy::absurd_extreme_comparisons"),
            Self::NeverLoop => LintId::named("clippy::never_loop"),
            Self::SelfAssignment => LintId::named("clippy::self_assignment"),
            Self::IneffectiveBitMask => LintId::named("clippy::ineffective_bit_mask"),
            Self::OutOfBoundsIndexing => LintId::named("clippy::out_of_bounds_indexing"),
            Self::CastAbsToUnsigned => LintId::named("clippy::cast_abs_to_unsigned"),
            Self::MisrefactoredAssignOp => LintId::named("clippy::misrefactored_assign_op"),
            Self::BoolComparison => LintId::named("clippy::bool_comparison"),
            Self::UnnecessaryCast => LintId::named("clippy::unnecessary_cast"),
            Self::CloneOnCopy => LintId::named("clippy::clone_on_copy"),
            Self::RedundantPatternMatching => LintId::named("clippy::redundant_pattern_matching"),
            Self::MatchBool => LintId::named("clippy::match_bool"),
            Self::SingleMatch => LintId::named("clippy::single_match"),
            Self::OrThenUnwrap => LintId::named("clippy::or_then_unwrap"),
            Self::SingleCharPattern => LintId::named("clippy::single_char_pattern"),
            Self::IterNth => LintId::named("clippy::iter_nth"),
            Self::IterCount => LintId::named("clippy::iter_count"),
            Self::OrFunCall => LintId::named("clippy::or_fun_call"),
            Self::ExpectFunCall => LintId::named("clippy::expect_fun_call"),
            Self::LenZero => LintId::named("clippy::len_zero"),
            Self::EquatableIfLet => LintId::named("clippy::equatable_if_let"),
            Self::AlmostCompleteRange => LintId::named("clippy::almost_complete_range"),
            Self::OptionIfLetElse => LintId::named("clippy::option_if_let_else"),
            Self::ManualMemcpy => LintId::named("clippy::manual_memcpy"),
            Self::UselessVec => LintId::named("clippy::useless_vec"),
            Self::CmpOwned => LintId::named("clippy::cmp_owned"),
            Self::ManualStrip => LintId::named("clippy::manual_strip"),
            Self::RedundantClone => LintId::named("clippy::redundant_clone"),
            Self::SignificantDropInScrutinee => LintId::named("clippy::significant_drop_in_scrutinee"),
            Self::CollectionIsNeverRead => LintId::named("clippy::collection_is_never_read"),
            Self::CastSliceDifferentSizes => LintId::named("clippy::cast_slice_different_sizes"),
            Self::ImpossibleComparisons => LintId::named("clippy::impossible_comparisons"),
            Self::RedundantComparisons => LintId::named("clippy::redundant_comparisons"),
            Self::InvertedSaturatingSub => LintId::named("clippy::inverted_saturating_sub"),
            Self::PanickingUnwrap => LintId::named("clippy::panicking_unwrap"),
            Self::ZstOffset => LintId::named("clippy::zst_offset"),
            Self::ConstIsEmpty => LintId::named("clippy::const_is_empty"),
            Self::OptionZipNone => LintId::named("clippy::option_zip_none"),
            Self::RedundantLocals => LintId::named("clippy::redundant_locals"),
            Self::SingleRangeInVecInit => LintId::named("clippy::single_range_in_vec_init"),
            Self::ZeroRepeatSideEffects => LintId::named("clippy::zero_repeat_side_effects"),
            Self::ManualContains => LintId::named("clippy::manual_contains"),
            Self::AsPtrCastMut => LintId::named("clippy::as_ptr_cast_mut"),
            Self::IterOnEmptyCollections => LintId::named("clippy::iter_on_empty_collections"),
            Self::IterOnSingleItems => LintId::named("clippy::iter_on_single_items"),
            Self::SearchIsSome => LintId::named("clippy::search_is_some"),
            Self::UnnecessaryStructInitialization => LintId::named("clippy::unnecessary_struct_initialization"),
            Self::UnusedResults => LintId::named("unused_results"),
            Self::TrivialNumericCasts => LintId::named("trivial_numeric_casts"),
            Self::TrivialCasts => LintId::named("trivial_casts"),
            Self::UnconditionalPanic => LintId::named("unconditional_panic"),
            Self::AmbiguousWidePointerComparisons => LintId::named("ambiguous_wide_pointer_comparisons"),
            Self::UnpredictableFunctionPointerComparisons => LintId::named("unpredictable_function_pointer_comparisons"),
            Self::IterNextLoop => LintId::named("clippy::iter_next_loop"),
            Self::CharIndicesAsByteIndices => LintId::named("clippy::char_indices_as_byte_indices"),
            Self::InfiniteIter => LintId::named("clippy::infinite_iter"),
            Self::LetUnderscoreLock => LintId::named("clippy::let_underscore_lock"),
            Self::NotUnsafePtrArgDeref => LintId::named("clippy::not_unsafe_ptr_arg_deref"),
            Self::ReadLineWithoutTrim => LintId::named("clippy::read_line_without_trim"),
            Self::SizeOfInElementCount => LintId::named("clippy::size_of_in_element_count"),
            Self::UninitVec => LintId::named("clippy::uninit_vec"),
            Self::UnitReturnExpectingOrd => LintId::named("clippy::unit_return_expecting_ord"),
            Self::UnsoundCollectionTransmute => LintId::named("clippy::unsound_collection_transmute"),
            Self::UnusedIoAmount => LintId::named("clippy::unused_io_amount"),
            Self::IfLetMutex => LintId::named("clippy::if_let_mutex"),
            Self::FunctionItemReferences => LintId::named("function_item_references"),
            Self::ForgettingReferences => LintId::named("forgetting_references"),
            Self::DroppingReferences => LintId::named("dropping_references"),
            Self::ForgettingCopyTypes => LintId::named("forgetting_copy_types"),
            Self::DroppingCopyTypes => LintId::named("dropping_copy_types"),
            Self::WhileImmutableCondition => LintId::named("clippy::while_immutable_condition"),
        }
    }
}

// The masks below use contiguous runs of bits. Keep the registry in bit order.
const _: () = {
    assert!(Rule::ALL.len() <= idx(u128::BITS));
    let mut rules = Rule::ALL;
    let mut slot = 0;
    while let Some((&rule, rest)) = rules.split_first() {
        assert!(rule.bit() == 1u128 << slot);
        slot += 1;
        rules = rest;
    }
};

/// One bit per lint implemented by the late body pass.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ActiveLintMask(u128);

impl ActiveLintMask {
    pub const EMPTY: Self = Self(0);

    /// Resolve effective settings once. `None` uses the registry's edition-specific default.
    pub fn for_body(edition: Edition, mut level: impl FnMut(LintId) -> Option<Level>) -> Self {
        let edition = match edition {
            Edition::E2015 => edition::Edition::Edition2015,
            Edition::E2018 => edition::Edition::Edition2018,
            Edition::E2021 => edition::Edition::Edition2021,
            Edition::E2024 => edition::Edition::Edition2024,
        };
        let mut active = Self::EMPTY;
        for &rule in Rule::ALL {
            let id = rule.id();
            if level(id).unwrap_or_else(|| id.lint().default_level(edition)) != Level::Allow {
                active.0 |= rule.bit();
            }
        }
        active
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub fn contains(self, lint: LintId) -> bool {
        Rule::ALL.iter().any(|&rule| rule.id() == lint && enabled(self.0, rule))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypedLintFinding {
    pub lint: LintId,
    pub at: Range,
}

pub(super) const fn enabled(mask: u128, rule: Rule) -> bool {
    mask & rule.bit() != 0
}

use Rule::{
    PathStatements, NoopMethodCall, UnusedVariables, UnusedAssignments, UnreachableCode, EqOp, ErasingOp,
    AbsurdExtremeComparisons, NeverLoop, SelfAssignment, IneffectiveBitMask, OutOfBoundsIndexing,
    CastAbsToUnsigned, MisrefactoredAssignOp, BoolComparison, UnnecessaryCast, CloneOnCopy,
    RedundantPatternMatching, MatchBool, SingleMatch, OrThenUnwrap, SingleCharPattern, IterNth, IterCount,
    OrFunCall, ExpectFunCall, LenZero, EquatableIfLet, AlmostCompleteRange, OptionIfLetElse, ManualMemcpy,
    UselessVec, CmpOwned, ManualStrip, RedundantClone, SignificantDropInScrutinee, CollectionIsNeverRead,
    CastSliceDifferentSizes, ImpossibleComparisons, RedundantComparisons, InvertedSaturatingSub,
    PanickingUnwrap, ZstOffset, ConstIsEmpty, OptionZipNone, RedundantLocals, SingleRangeInVecInit,
    ZeroRepeatSideEffects, ManualContains, AsPtrCastMut, IterOnEmptyCollections, IterOnSingleItems,
    SearchIsSome, UnnecessaryStructInitialization, UnusedResults, TrivialNumericCasts, TrivialCasts,
    UnconditionalPanic, AmbiguousWidePointerComparisons, UnpredictableFunctionPointerComparisons,
    IterNextLoop, CharIndicesAsByteIndices, InfiniteIter, LetUnderscoreLock, NotUnsafePtrArgDeref,
    ReadLineWithoutTrim, SizeOfInElementCount, UninitVec, UnitReturnExpectingOrd, UnsoundCollectionTransmute,
    UnusedIoAmount, IfLetMutex, FunctionItemReferences, ForgettingReferences, DroppingReferences,
    ForgettingCopyTypes, DroppingCopyTypes, WhileImmutableCondition,
};

const CLONE_RULES: u128 = NoopMethodCall.bit() | CloneOnCopy.bit();
const STRING_PATTERNS: u128 = SingleCharPattern.bit();
const METHOD_RULES: u128 = CLONE_RULES | STRING_PATTERNS | OrThenUnwrap.bit()
    | IterNth.bit() | IterCount.bit() | OrFunCall.bit() | ExpectFunCall.bit()
    | PanickingUnwrap.bit() | ZstOffset.bit() | ConstIsEmpty.bit() | OptionZipNone.bit()
    | ManualContains.bit() | IterOnEmptyCollections.bit() | IterOnSingleItems.bit() | SearchIsSome.bit()
    | InfiniteIter.bit() | UninitVec.bit() | UnitReturnExpectingOrd.bit();
const FLOW_RULES: u128 = UnreachableCode.bit() | UnusedAssignments.bit();
const LOCAL_BLOCK_RULES: u128 = RedundantClone.bit() | CollectionIsNeverRead.bit();
const BLOCK_RULES: u128 = FLOW_RULES | LOCAL_BLOCK_RULES | ReadLineWithoutTrim.bit();
const LOCAL_RULES: u128 = UnusedVariables.bit() | LOCAL_BLOCK_RULES;
const BINARY_RULES: u128 = EqOp.bit() | ErasingOp.bit() | AbsurdExtremeComparisons.bit()
    | IneffectiveBitMask.bit() | BoolComparison.bit() | LenZero.bit() | CmpOwned.bit()
    | ImpossibleComparisons.bit() | RedundantComparisons.bit() | UnconditionalPanic.bit();

const POINTER_COMPARISONS: u128 =
    AmbiguousWidePointerComparisons.bit() | UnpredictableFunctionPointerComparisons.bit();
pub(super) const WAVE2_BODY_RULES: u128 =
    ((UnconditionalPanic.bit() | (UnconditionalPanic.bit() - 1)) & !(CastSliceDifferentSizes.bit() - 1))
    | ((DroppingCopyTypes.bit() | (DroppingCopyTypes.bit() - 1)) & !(IterNextLoop.bit() - 1));

const WAVE2_CALL_RULES: u128 = SizeOfInElementCount.bit() | UnsoundCollectionTransmute.bit()
    | ForgettingReferences.bit() | ForgettingCopyTypes.bit() | DroppingReferences.bit() | DroppingCopyTypes.bit();
const WAVE2_NEIGHBOR_RULES: u128 = ReadLineWithoutTrim.bit() | CharIndicesAsByteIndices.bit() | IfLetMutex.bit();

#[inline]
const fn expr_mask(node: Expr) -> u128 {
    match node {
        Expr::Local(..) => LOCAL_RULES,
        Expr::Block { .. } => BLOCK_RULES,
        Expr::If { .. } => RedundantPatternMatching.bit() | EquatableIfLet.bit() | OptionIfLetElse.bit() | ManualStrip.bit()
            | InvertedSaturatingSub.bit() | IfLetMutex.bit(),
        Expr::Match { .. } => MatchBool.bit() | SingleMatch.bit() | ManualMemcpy.bit()
            | SignificantDropInScrutinee.bit() | IterNextLoop.bit() | CharIndicesAsByteIndices.bit(),
        Expr::Loop { .. } => NeverLoop.bit() | WhileImmutableCondition.bit(),
        Expr::Call { .. } => UselessVec.bit() | WAVE2_CALL_RULES,
        Expr::MethodCall { .. } => METHOD_RULES,
        Expr::Unary { .. } => NotUnsafePtrArgDeref.bit(),
        Expr::Binary { .. } => BINARY_RULES | POINTER_COMPARISONS,
        Expr::Assign { .. } => SelfAssignment.bit(),
        Expr::AssignOp { .. } => MisrefactoredAssignOp.bit(),
        Expr::Ref { .. } => UselessVec.bit() | FunctionItemReferences.bit(),
        Expr::Cast { .. } => UnnecessaryCast.bit() | CastAbsToUnsigned.bit()
            | CastSliceDifferentSizes.bit() | AsPtrCastMut.bit() | TrivialNumericCasts.bit() | TrivialCasts.bit(),
        Expr::Array { .. } => SingleRangeInVecInit.bit(),
        Expr::Repeat { .. } => ZeroRepeatSideEffects.bit(),
        Expr::Struct { .. } => AlmostCompleteRange.bit() | UnnecessaryStructInitialization.bit(),
        Expr::Index { .. } => OutOfBoundsIndexing.bit(),
        Expr::ConstBlock { .. } => BLOCK_RULES,
        Expr::Missing | Expr::Lit(..) | Expr::Path(..) | Expr::Paren(..) | Expr::Let { .. }
        | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. }
        | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Tuple { .. } | Expr::Record { .. }
        | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
        | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
        | Expr::OutRef { .. } | Expr::Asm { .. } => 0,
    }
}

#[inline]
const fn pat_mask(node: Pat) -> u128 {
    match node {
        Pat::Bind { .. } => UnusedVariables.bit(),
        Pat::Or { .. } => UnusedVariables.bit(),
        Pat::Missing | Pat::Wild | Pat::Tuple { .. } | Pat::Ref { .. } | Pat::Lit(..) | Pat::NegLit(..)
        | Pat::Path(..) | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. }
        | Pat::Slice { .. } | Pat::Range { .. } | Pat::Regex { .. } => 0,
    }
}

#[inline]
const fn stmt_mask(node: Stmt) -> u128 {
    match node {
        Stmt::Let { .. } => RedundantLocals.bit() | LetUnderscoreLock.bit(),
        Stmt::Expr { .. } => PathStatements.bit() | UnusedResults.bit() | UnusedIoAmount.bit(),
        Stmt::Item => 0,
    }
}

// `Def` is the item-head vocabulary visible to this crate. Body lints have no head handlers.
#[inline]
const fn item_mask(node: Def) -> u128 {
    match node {
        Def::Fn(..) | Def::Const(..) | Def::Static(..) | Def::Ctor { .. } | Def::Adt(..) | Def::Trait(..)
        | Def::TyParam(..) | Def::Prim(..) | Def::SelfTy | Def::Alias(..) => 0,
    }
}

impl ActiveLintMask {
    /// Whether this pass has work for a resolved item head.
    pub const fn dispatches_item(self, head: Def) -> bool {
        item_mask(head) & self.0 != 0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum MethodTag {
    Clone, Nth, Len, IsEmpty, Push, Insert, Remove, Unwrap, Expect, UnwrapOr, OkOr, MapOr, MapOrElse,
    Contains, StartsWith, EndsWith, Find, Rfind, Split, Rsplit, TrimStartMatches, TrimEndMatches, Count,
    Iter, IntoIter, ToString, ToOwned, Deref, Borrow, Abs, Lock, Read, Write, Or, Zip, Any, IsSome, IsNone,
    AsPtr, Offset, WrappingOffset, Add, Sub, WrappingAdd, WrappingSub, Last, SetLen, SortByKey,
}

impl MethodTag {
    const fn mask(self) -> u128 {
        match self {
            Self::Clone => CLONE_RULES,
            Self::Nth => IterNth.bit(),
            Self::Len | Self::Push | Self::Insert | Self::Remove | Self::MapOr
            | Self::MapOrElse | Self::IntoIter | Self::ToString | Self::ToOwned | Self::Deref
            | Self::Borrow | Self::Abs | Self::Lock | Self::Read | Self::Write | Self::Or
            | Self::AsPtr => 0,
            Self::IsEmpty => ConstIsEmpty.bit(),
            Self::Unwrap => OrThenUnwrap.bit() | PanickingUnwrap.bit(),
            Self::Expect => ExpectFunCall.bit() | PanickingUnwrap.bit(),
            Self::UnwrapOr | Self::OkOr => OrFunCall.bit(),
            Self::Contains | Self::StartsWith | Self::EndsWith | Self::Find | Self::Rfind
            | Self::Split | Self::Rsplit | Self::TrimStartMatches | Self::TrimEndMatches => STRING_PATTERNS,
            Self::Count => IterCount.bit() | InfiniteIter.bit(),
            Self::Iter => IterOnEmptyCollections.bit() | IterOnSingleItems.bit(),
            Self::Zip => OptionZipNone.bit(),
            Self::Any => ManualContains.bit(),
            Self::IsSome | Self::IsNone => SearchIsSome.bit(),
            Self::Offset | Self::WrappingOffset | Self::Add | Self::Sub | Self::WrappingAdd
            | Self::WrappingSub => ZstOffset.bit(),
            Self::Last => InfiniteIter.bit(),
            Self::SetLen => UninitVec.bit(),
            Self::SortByKey => UnitReturnExpectingOrd.bit(),
        }
    }
}

// Keep each spelling beside its tag. Hash the spellings only at compile time.
pub(super) const METHODS: &[(MethodTag, &str)] = &[
    (MethodTag::Clone, "clone"),
    (MethodTag::Nth, "nth"),
    (MethodTag::Len, "len"),
    (MethodTag::IsEmpty, "is_empty"),
    (MethodTag::Push, "push"),
    (MethodTag::Insert, "insert"),
    (MethodTag::Remove, "remove"),
    (MethodTag::Unwrap, "unwrap"),
    (MethodTag::Expect, "expect"),
    (MethodTag::UnwrapOr, "unwrap_or"),
    (MethodTag::OkOr, "ok_or"),
    (MethodTag::MapOr, "map_or"),
    (MethodTag::MapOrElse, "map_or_else"),
    (MethodTag::Contains, "contains"),
    (MethodTag::StartsWith, "starts_with"),
    (MethodTag::EndsWith, "ends_with"),
    (MethodTag::Find, "find"),
    (MethodTag::Rfind, "rfind"),
    (MethodTag::Split, "split"),
    (MethodTag::Rsplit, "rsplit"),
    (MethodTag::TrimStartMatches, "trim_start_matches"),
    (MethodTag::TrimEndMatches, "trim_end_matches"),
    (MethodTag::Count, "count"),
    (MethodTag::Iter, "iter"),
    (MethodTag::IntoIter, "into_iter"),
    (MethodTag::ToString, "to_string"),
    (MethodTag::ToOwned, "to_owned"),
    (MethodTag::Deref, "deref"),
    (MethodTag::Borrow, "borrow"),
    (MethodTag::Abs, "abs"),
    (MethodTag::Lock, "lock"),
    (MethodTag::Read, "read"),
    (MethodTag::Write, "write"),
    (MethodTag::Or, "or"),
    (MethodTag::Zip, "zip"),
    (MethodTag::Any, "any"),
    (MethodTag::IsSome, "is_some"),
    (MethodTag::IsNone, "is_none"),
    (MethodTag::AsPtr, "as_ptr"),
    (MethodTag::Offset, "offset"),
    (MethodTag::WrappingOffset, "wrapping_offset"),
    (MethodTag::Add, "add"),
    (MethodTag::Sub, "sub"),
    (MethodTag::WrappingAdd, "wrapping_add"),
    (MethodTag::WrappingSub, "wrapping_sub"),
    (MethodTag::Last, "last"),
    (MethodTag::SetLen, "set_len"),
    (MethodTag::SortByKey, "sort_by_key"),
];

const METHOD_ROWS: [(u64, MethodTag); METHODS.len()] = {
    let mut rows = [(0, MethodTag::Clone); METHODS.len()];
    let mut slots: &mut [(u64, MethodTag)] = &mut rows;
    let mut methods = METHODS;
    while let (Some((slot, tail)), Some((&(tag, spelling), rest))) =
        (slots.split_first_mut(), methods.split_first())
    {
        *slot = (Name::of(spelling).0, tag);
        slots = tail;
        methods = rest;
    }
    rows
};

// Lowering preserves the identifier hash. Build a pointer-free perfect hash over those
// integers and verify the full ID on lookup, including for names outside the vocabulary.
const fn method_slot(id: u64, multiplier: u64) -> usize {
    let [high, ..] = id.wrapping_mul(multiplier).to_be_bytes();
    Cast::<u8, usize>::widen(high)
}

const METHOD_NAME_PHF: (u64, [u8; 256]) = {
    let mut attempt = 1u64;
    loop {
        assert!(attempt < 65536, "method names must admit a collision-free hash");
        let multiplier = attempt.wrapping_mul(0x9e3779b97f4a7c15) | 1;
        let mut slots = [0; 256];
        // Each occupied slot stores the one-based method index.
        let mut i = 0u8;
        let mut rows: &[(u64, MethodTag)] = &METHOD_ROWS;
        while let Some((&(id, _), rest)) = rows.split_first() {
            let slot = method_slot(id, multiplier);
            if slot >= slots.len() {
                break;
            }
            let (_, tail) = slots.split_at_mut(slot);
            let Some(entry) = tail.first_mut() else { break };
            if *entry != 0 {
                break;
            }
            i += 1;
            *entry = i;
            rows = rest;
        }
        if rows.is_empty() {
            break (multiplier, slots);
        }
        attempt += 1;
    }
};

#[inline]
pub(super) fn method_tag(name: Name) -> Option<MethodTag> {
    let index = METHOD_NAME_PHF.1.get(method_slot(name.0, METHOD_NAME_PHF.0))?;
    let i = usize::from(index.checked_sub(1)?);
    let &(id, tag) = METHOD_ROWS.get(i)?;
    (id == name.0).then_some(tag)
}

pub(crate) struct LintRun<'s> {
    pub active: ActiveLintMask,
    pub source: Option<&'s str>,
    pub findings: &'s mut Column<TypedLintFinding>,
}

#[derive(Clone, Copy)]
pub(super) enum Node {
    Expr(ExprId, Expr),
    Pat(PatId, Pat),
    Stmt(StmtId, Stmt),
}

#[inline]
pub(super) fn visit<E>(
    body: BodyView<'_>,
    active: ActiveLintMask,
    mut observe: impl FnMut(Node),
    mut dispatch: impl FnMut(Node, u128) -> Result<(), E>,
) -> Result<(), E> {
    if active.is_empty() {
        return Ok(());
    }
    for (i, &expr) in (0..=u32::MAX).zip(body.exprs.iter()) {
        let node = Node::Expr(ExprId(i), expr);
        observe(node);
        let mask = expr_mask(expr) & active.0;
        if mask != 0 {
            dispatch(node, mask)?;
        }
    }
    for (i, &pat) in (0..=u32::MAX).zip(body.pats.iter()) {
        let node = Node::Pat(PatId(i), pat);
        observe(node);
        let mask = pat_mask(pat) & active.0;
        if mask != 0 {
            dispatch(node, mask)?;
        }
    }
    for (i, &stmt) in (0..=u32::MAX).zip(body.stmts.iter()) {
        let node = Node::Stmt(StmtId(i), stmt);
        observe(node);
        let mask = stmt_mask(stmt) & active.0;
        if mask != 0 {
            dispatch(node, mask)?;
        }
    }
    Ok(())
}

pub(crate) fn run<'a, W: World, C: TypeCtx>(
    machine: &mut Machine<'_, '_, '_, 'a, W, C>,
    lints: LintRun<'_>,
) -> Result<(), Stop> {
    if lints.active.is_empty() || !machine.diags.is_empty() {
        return Ok(());
    }
    let body = machine.body;
    // visit() pairs each column with representable item-relative identifiers.
    if body.exprs.len().max(body.pats.len()).max(body.stmts.len()) > idx(u32::MAX) {
        return Err(CheckError::Limit(Limit::Table).into());
    }
    let alloc = machine.alloc;
    let mut used = crate::scratch_vec::<u32>(alloc);
    let mut ints = crate::scratch_vec::<LintRow>(alloc);
    let mut raw_ptr_params = crate::scratch_vec::<bool>(alloc);
    let mut const_paths = crate::scratch_vec::<bool>(alloc);
    let mut pending_blocks = crate::scratch_vec(alloc);
    let mut pass = Pass {
        machine,
        source: lints.source,
        findings: lints.findings,
        failure: None,
        used: &mut used,
        alt_patterns: false,
        read_callees: lints.active.0 & (METHOD_RULES | LenZero.bit() | CastAbsToUnsigned.bit() | CmpOwned.bit()
            | ManualStrip.bit() | RedundantClone.bit() | SignificantDropInScrutinee.bit()
            | CollectionIsNeverRead.bit() | UselessVec.bit() | AsPtrCastMut.bit() | ZeroRepeatSideEffects.bit()
            | IterNextLoop.bit() | LetUnderscoreLock.bit() | UnusedIoAmount.bit()
            | WAVE2_NEIGHBOR_RULES) != 0,
        ints: &mut ints,
        raw_ptr_params: &mut raw_ptr_params,
        const_paths: &mut const_paths,
    };
    if enabled(lints.active.0, WhileImmutableCondition) && !pass.machine.defs.is_empty() {
        with alloc = alloc { pass.const_paths.try_resize(body.exprs.len(), false) }.map_err(table_alloc)?;
        for &(at, def) in pass.machine.defs.iter() {
            if let crate::diag::At::Expr(e) = at {
                let slot = pass.const_paths.get_mut(e.ix())
                    .ok_or(CheckError::Malformed(crate::error::Malformed::Expr(e)))?;
                *slot = matches!(def, Def::Const(..));
            }
        }
    }
    if lints.active.0 & LOCAL_BLOCK_RULES != 0
        || (lints.source.is_some() && enabled(lints.active.0, UnusedVariables))
    {
        with alloc = alloc { pass.used.try_resize(body.pats.len(), 0) }.map_err(table_alloc)?;
    }
    if lints.active.0 & (BINARY_RULES | OutOfBoundsIndexing.bit() | ManualMemcpy.bit()
        | InvertedSaturatingSub.bit() | UninitVec.bit()) != 0
        && !body.call_arg_ints.is_empty()
    {
        with alloc = alloc { pass.ints.try_resize(body.exprs.len(), LintRow::MISSING) }.map_err(table_alloc)?;
        for (i, &(expr, _)) in body.call_arg_ints.iter().enumerate() {
            if let Some(slot) = pass.ints.get_mut(expr.ix()) {
                *slot = LintRow::new(i)?;
            }
        }
    }
    if enabled(lints.active.0, NotUnsafePtrArgDeref) {
        pass.prepare_raw_ptr_params()?;
    }
    visit(body, lints.active, |_| {}, |node, mask| pass.dispatch(node, mask, &mut pending_blocks))?;
    // Blocks can precede their children in the columns. Their whole-body use counts are
    // available once the expression walk finishes.
    for &(stmts, tail, mask) in pending_blocks.as_slice() {
        pass.lint_local_block(stmts, tail, mask)?;
        pass.finish_reports()?;
    }
    // Alternate arms may store one binding more than once. The lowering resolves uses to one
    // representative; suppress unused-binding findings until the equivalence classes are known.
    if pass.alt_patterns {
        let id = UnusedVariables.id();
        pass.findings.retain_mut(|finding| finding.lint != id);
    }
    Ok(())
}

/// Remember the last literal row per expression without copying its 128-bit payload.
#[derive(Clone, Copy)]
struct LintRow(u32);

const _: () = assert!(core::mem::size_of::<LintRow>() == 4);

impl LintRow {
    const MISSING: Self = Self(u32::MAX);

    fn new(index: usize) -> Result<Self, CheckError> {
        let index = crate::table_index(index)?;
        if index == Self::MISSING.0 {
            return Err(CheckError::Limit(Limit::Table));
        }
        Ok(Self(index))
    }

    fn get<T>(self, rows: &[T]) -> Option<&T> {
        if self.0 == Self::MISSING.0 {
            return None;
        }
        rows.get(idx(self.0))
    }
}

#[cfg(test)]
#[test]
fn lint_row_preserves_full_payload_and_reserves_missing() -> Result<(), CheckError> {
    let rows = [0, u128::MAX];
    assert_eq!(LintRow::MISSING.get(&rows), None);
    assert_eq!(LintRow::new(0)?.get(&rows), Some(&0));
    assert_eq!(LintRow::new(1)?.get(&rows), Some(&u128::MAX));
    assert!(matches!(LintRow::new(idx(u32::MAX)), Err(CheckError::Limit(Limit::Table))));
    Ok(())
}

pub(super) struct Pass<'s, 'b, 'w, 'c, 'a, W: World, C: TypeCtx> {
    pub machine: &'s mut Machine<'b, 'w, 'c, 'a, W, C>,
    source: Option<&'s str>,
    findings: &'s mut Column<TypedLintFinding>,
    pub used: &'s mut Column<u32>,
    failure: Option<AllocFailure>,
    alt_patterns: bool,
    read_callees: bool,
    ints: &'s mut Column<LintRow>,
    pub(super) raw_ptr_params: &'s mut Column<bool>,
    pub(super) const_paths: &'s mut Column<bool>,
}

impl<W: World, C: TypeCtx> Pass<'_, '_, '_, '_, '_, W, C> {
    fn dispatch(
        &mut self,
        node: Node,
        mask: u128,
        pending_blocks: &mut Column<(crate::ids::List, Option<ExprId>, u128)>,
    ) -> Result<(), Stop> {
        match node {
            Node::Expr(_, Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. }) => {
                if enabled(mask, ReadLineWithoutTrim) {
                    self.lint_read_line(stmts, tail)?;
                }
                if mask & FLOW_RULES != 0 {
                    self.lint_block(stmts, tail, mask)?;
                }
                let local = mask & LOCAL_BLOCK_RULES;
                if local != 0 {
                    with alloc = self.machine.alloc { pending_blocks.try_push((stmts, tail, local)) }
                        .map_err(|r| table_alloc(r.why))?;
                }
            }
            Node::Expr(_, Expr::Local(p)) => {
                if let Some(used) = self.used.get_mut(p.ix()) {
                    *used = used.saturating_add(1);
                }
            }
            Node::Expr(e, Expr::MethodCall { receiver, name, .. }) => {
                if let Some(tag) = method_tag(name) {
                    let methods = tag.mask() & mask;
                    if methods != 0 {
                        if let Some(callee) = self.callee(e) {
                            self.dispatch_method(e, receiver, callee, tag, methods)?;
                        }
                    }
                }
            }
            Node::Expr(e, x) => {
                if enabled(mask, WhileImmutableCondition) {
                    if let Expr::Loop { body } = x {
                        self.lint_while_immutable_condition(e, body)?;
                    }
                }
                if mask & POINTER_COMPARISONS != 0 {
                    if let Expr::Binary { op, lhs, rhs } = x {
                        self.lint_pointer_comparison(e, op, lhs, rhs, mask);
                    }
                }
                if mask & !(POINTER_COMPARISONS | WhileImmutableCondition.bit()) != 0 {
                    self.dispatch_expr(e, x, mask)?;
                }
            }
            Node::Pat(_, Pat::Or { .. }) => self.alt_patterns = true,
            Node::Pat(p, pat) => self.dispatch_pat(p, pat),
            Node::Stmt(_, stmt) => self.dispatch_stmt(stmt, mask)?,
        }
        self.finish_reports()
    }

    // Rules report synchronously inside a node or deferred block. Propagate the first
    // allocation failure at that boundary before visiting any more nodes.
    fn finish_reports(&self) -> Result<(), Stop> {
        match self.failure {
            None => Ok(()),
            Some(cause) => Err(table_alloc(cause).into()),
        }
    }

    pub fn report(&mut self, rule: Rule, at: Range) {
        if self.failure.is_none() {
            let row = TypedLintFinding { lint: rule.id(), at };
            if let Err(r) = (with alloc = self.machine.alloc { self.findings.try_push(row) }) {
                self.failure = Some(r.why);
            }
        }
    }

    pub fn report_expr(&mut self, rule: Rule, expr: ExprId) {
        self.report(rule, self.machine.body.expr_range(expr));
    }

    pub fn expr_ty(&mut self, e: ExprId) -> Result<Ty, Stop> {
        let ty = self.machine.checked_expr_ty(e)?;
        Ok(self.machine.ty.shallow_resolve(ty))
    }

    pub fn view(&mut self, e: ExprId) -> TyView {
        match self.machine.checked_expr_ty(e) {
            Ok(ty) => self.machine.view(ty),
            Err(_) => TyView::Error,
        }
    }

    pub fn text(&self, range: Range) -> Option<&str> {
        self.source?.get(idx(range.start)..idx(range.end))
    }

    pub fn callee(&self, e: ExprId) -> Option<ItemKey> {
        if !self.read_callees {
            return None;
        }
        // The machine already indexes the last surviving row after probe rollback.
        self.machine.last_callee(e).map(|(item, _)| item)
    }

    pub fn uint_literal(&self, e: ExprId) -> Option<u128> {
        if !matches!(self.machine.body.expr(e).ok()?, Expr::Lit(Lit::Int(_))) {
            return None;
        }
        if let Some(&(_, bits)) = self.ints.get(e.ix()).and_then(|row| row.get(self.machine.body.call_arg_ints)) {
            return Some(bits);
        }
        let text = self.text(self.machine.body.expr_range(e))?;
        let (radix, digits) = if let Some(s) = text.strip_prefix("0x") {
            (16, s)
        } else if let Some(s) = text.strip_prefix("0o") {
            (8, s)
        } else if let Some(s) = text.strip_prefix("0b") {
            (2, s)
        } else {
            (10, text)
        };
        let mut value = 0u128;
        let mut saw_digit = false;
        let mut suffix = "";
        for (i, c) in digits.char_indices() {
            if c == '_' {
                continue;
            }
            let Some(digit) = c.to_digit(radix) else {
                suffix = digits.get(i..)?;
                break;
            };
            saw_digit = true;
            value = value.checked_mul(u128::from(radix))?.checked_add(u128::from(digit))?;
        }
        (saw_digit && matches!(suffix, "" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize"
            | "i8" | "i16" | "i32" | "i64" | "i128" | "isize")).then_some(value)
    }
}
