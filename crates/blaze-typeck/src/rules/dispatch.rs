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

// Keep each rule, bit and registry name in one declaration. The enum prevents duplicate slots.
macro_rules! lint_bits {
    ($($slot:literal: $bit:ident => $name:literal),+ $(,)?) => {
        #[repr(u8)]
        #[derive(Clone, Copy)]
        pub(super) enum Rule { $($bit = $slot),+ }

        impl Rule {
            const ALL: &[Self] = &[$(Self::$bit),+];
            pub(super) const fn bit(self) -> u128 {
                match self { $(Self::$bit => 1u128 << $slot),+ }
            }
            const fn id(self) -> LintId {
                match self { $(Self::$bit => LintId::named($name)),+ }
            }
        }

        const _: () = {
            assert!(Rule::ALL.len() <= idx(u128::BITS));
            $(assert!($slot < Rule::ALL.len());)+
        };
    };
}

lint_bits! {
    0: PathStatements => "path_statements",
    1: NoopMethodCall => "noop_method_call",
    2: UnusedVariables => "unused_variables",
    3: UnusedAssignments => "unused_assignments",
    4: UnreachableCode => "unreachable_code",
    5: EqOp => "clippy::eq_op",
    6: ErasingOp => "clippy::erasing_op",
    7: AbsurdExtremeComparisons => "clippy::absurd_extreme_comparisons",
    8: NeverLoop => "clippy::never_loop",
    9: SelfAssignment => "clippy::self_assignment",
    10: IneffectiveBitMask => "clippy::ineffective_bit_mask",
    11: OutOfBoundsIndexing => "clippy::out_of_bounds_indexing",
    12: CastAbsToUnsigned => "clippy::cast_abs_to_unsigned",
    13: MisrefactoredAssignOp => "clippy::misrefactored_assign_op",
    14: BoolComparison => "clippy::bool_comparison",
    15: UnnecessaryCast => "clippy::unnecessary_cast",
    16: CloneOnCopy => "clippy::clone_on_copy",
    17: RedundantPatternMatching => "clippy::redundant_pattern_matching",
    18: MatchBool => "clippy::match_bool",
    19: SingleMatch => "clippy::single_match",
    20: OrThenUnwrap => "clippy::or_then_unwrap",
    21: SingleCharPattern => "clippy::single_char_pattern",
    22: IterNth => "clippy::iter_nth",
    23: IterCount => "clippy::iter_count",
    24: OrFunCall => "clippy::or_fun_call",
    25: ExpectFunCall => "clippy::expect_fun_call",
    26: LenZero => "clippy::len_zero",
    27: EquatableIfLet => "clippy::equatable_if_let",
    28: AlmostCompleteRange => "clippy::almost_complete_range",
    29: OptionIfLetElse => "clippy::option_if_let_else",
    30: ManualMemcpy => "clippy::manual_memcpy",
    31: UselessVec => "clippy::useless_vec",
    32: CmpOwned => "clippy::cmp_owned",
    33: ManualStrip => "clippy::manual_strip",
    34: RedundantClone => "clippy::redundant_clone",
    35: SignificantDropInScrutinee => "clippy::significant_drop_in_scrutinee",
    36: CollectionIsNeverRead => "clippy::collection_is_never_read",
    37: CastSliceDifferentSizes => "clippy::cast_slice_different_sizes",
    38: ImpossibleComparisons => "clippy::impossible_comparisons",
    39: RedundantComparisons => "clippy::redundant_comparisons",
    40: InvertedSaturatingSub => "clippy::inverted_saturating_sub",
    41: PanickingUnwrap => "clippy::panicking_unwrap",
    42: ZstOffset => "clippy::zst_offset",
    43: ConstIsEmpty => "clippy::const_is_empty",
    44: OptionZipNone => "clippy::option_zip_none",
    45: RedundantLocals => "clippy::redundant_locals",
    46: SingleRangeInVecInit => "clippy::single_range_in_vec_init",
    47: ZeroRepeatSideEffects => "clippy::zero_repeat_side_effects",
    48: ManualContains => "clippy::manual_contains",
    49: AsPtrCastMut => "clippy::as_ptr_cast_mut",
    50: IterOnEmptyCollections => "clippy::iter_on_empty_collections",
    51: IterOnSingleItems => "clippy::iter_on_single_items",
    52: SearchIsSome => "clippy::search_is_some",
    53: UnnecessaryStructInitialization => "clippy::unnecessary_struct_initialization",
    54: UnusedResults => "unused_results",
    55: TrivialNumericCasts => "trivial_numeric_casts",
    56: TrivialCasts => "trivial_casts",
    57: UnconditionalPanic => "unconditional_panic",
    58: AmbiguousWidePointerComparisons => "ambiguous_wide_pointer_comparisons",
    59: UnpredictableFunctionPointerComparisons => "unpredictable_function_pointer_comparisons",
    60: IterNextLoop => "clippy::iter_next_loop",
    61: CharIndicesAsByteIndices => "clippy::char_indices_as_byte_indices",
    62: InfiniteIter => "clippy::infinite_iter",
    63: LetUnderscoreLock => "clippy::let_underscore_lock",
    64: NotUnsafePtrArgDeref => "clippy::not_unsafe_ptr_arg_deref",
    65: ReadLineWithoutTrim => "clippy::read_line_without_trim",
    66: SizeOfInElementCount => "clippy::size_of_in_element_count",
    67: UninitVec => "clippy::uninit_vec",
    68: UnitReturnExpectingOrd => "clippy::unit_return_expecting_ord",
    69: UnsoundCollectionTransmute => "clippy::unsound_collection_transmute",
    70: UnusedIoAmount => "clippy::unused_io_amount",
    71: IfLetMutex => "clippy::if_let_mutex",
    72: FunctionItemReferences => "function_item_references",
    73: ForgettingReferences => "forgetting_references",
    74: DroppingReferences => "dropping_references",
    75: ForgettingCopyTypes => "forgetting_copy_types",
    76: DroppingCopyTypes => "dropping_copy_types",
    77: WhileImmutableCondition => "clippy::while_immutable_condition",
}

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

use Rule::*;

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

// Generate the tag enum and all parallel perfect-hash columns from the same ordered rows.
macro_rules! methods {
    ($($tag:ident : $name:literal => $mask:expr),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(u8)]
        pub(super) enum MethodTag { $($tag),+ }
        const METHOD_TAG_COUNT: usize = [$(stringify!($tag)),+].len();
        pub(super) const METHOD_NAMES: [&str; METHOD_TAG_COUNT] = [$($name),+];
        const METHOD_IDS: [u64; METHOD_TAG_COUNT] = [$(Name::of($name).0),+];
        const METHOD_TAGS: [MethodTag; METHOD_TAG_COUNT] = [$(MethodTag::$tag),+];
        impl MethodTag {
            const fn mask(self) -> u128 {
                match self { $(Self::$tag => $mask),+ }
            }
        }
    };
}

methods! {
    Clone: "clone" => CLONE_RULES, Nth: "nth" => IterNth.bit(), Len: "len" => 0,
    IsEmpty: "is_empty" => ConstIsEmpty.bit(), Push: "push" => 0, Insert: "insert" => 0,
    Remove: "remove" => 0, Unwrap: "unwrap" => OrThenUnwrap.bit() | PanickingUnwrap.bit(),
    Expect: "expect" => ExpectFunCall.bit() | PanickingUnwrap.bit(),
    UnwrapOr: "unwrap_or" => OrFunCall.bit(), OkOr: "ok_or" => OrFunCall.bit(), MapOr: "map_or" => 0,
    MapOrElse: "map_or_else" => 0, Contains: "contains" => STRING_PATTERNS, StartsWith: "starts_with" => STRING_PATTERNS,
    EndsWith: "ends_with" => STRING_PATTERNS, Find: "find" => STRING_PATTERNS, Rfind: "rfind" => STRING_PATTERNS,
    Split: "split" => STRING_PATTERNS, Rsplit: "rsplit" => STRING_PATTERNS,
    TrimStartMatches: "trim_start_matches" => STRING_PATTERNS, TrimEndMatches: "trim_end_matches" => STRING_PATTERNS,
    Count: "count" => IterCount.bit() | InfiniteIter.bit(), Iter: "iter" => IterOnEmptyCollections.bit() | IterOnSingleItems.bit(),
    IntoIter: "into_iter" => 0, ToString: "to_string" => 0, ToOwned: "to_owned" => 0,
    Deref: "deref" => 0, Borrow: "borrow" => 0, Abs: "abs" => 0, Lock: "lock" => 0,
    Read: "read" => 0, Write: "write" => 0, Or: "or" => 0,
    Zip: "zip" => OptionZipNone.bit(), Any: "any" => ManualContains.bit(),
    IsSome: "is_some" => SearchIsSome.bit(), IsNone: "is_none" => SearchIsSome.bit(),
    AsPtr: "as_ptr" => 0,
    Offset: "offset" => ZstOffset.bit(), WrappingOffset: "wrapping_offset" => ZstOffset.bit(),
    Add: "add" => ZstOffset.bit(), Sub: "sub" => ZstOffset.bit(),
    WrappingAdd: "wrapping_add" => ZstOffset.bit(), WrappingSub: "wrapping_sub" => ZstOffset.bit(),
    Last: "last" => InfiniteIter.bit(),
    SetLen: "set_len" => UninitVec.bit(), SortByKey: "sort_by_key" => UnitReturnExpectingOrd.bit(),
}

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
        let mut ids: &[u64] = &METHOD_IDS;
        while let Some((&id, rest)) = ids.split_first() {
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
            ids = rest;
        }
        if ids.is_empty() {
            break (multiplier, slots);
        }
        attempt += 1;
    }
};

#[inline]
pub(super) fn method_tag(name: Name) -> Option<MethodTag> {
    let index = METHOD_NAME_PHF.1.get(method_slot(name.0, METHOD_NAME_PHF.0))?;
    let i = usize::from(index.checked_sub(1)?);
    (*METHOD_IDS.get(i)? == name.0).then_some(*METHOD_TAGS.get(i)?)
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
fn lint_row_preserves_full_payload_and_reserves_missing() {
    let rows = [0, u128::MAX];
    assert_eq!(LintRow::MISSING.get(&rows), None);
    assert_eq!(LintRow::new(0).unwrap().get(&rows), Some(&0));
    assert_eq!(LintRow::new(1).unwrap().get(&rows), Some(&u128::MAX));
    assert!(matches!(LintRow::new(idx(u32::MAX)), Err(CheckError::Limit(Limit::Table))));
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
