//! Late lint routing over settled inference and the body's item-relative columns.

use blaze_lint_defs::{Level, LintId};
use blaze_own::{Alloc, Vec};

use crate::body::{BodyView, Expr, Lit, Pat, Stmt};
use crate::error::Stop;
use crate::ids::{Edition, ExprId, ItemKey, Name, PatId, Range, StmtId};
use crate::machine::Machine;
use crate::ty::{Ty, TyView, TypeCtx};
use crate::world::{Def, World};

macro_rules! lint_bits {
    ($($bit:ident => $name:literal),+ $(,)?) => {
        #[repr(u8)]
        #[derive(Clone, Copy)]
        pub(super) enum Rule { $($bit),+ }

        impl Rule {
            const ALL: &[Self] = &[$(Self::$bit),+];
            pub(super) const fn bit(self) -> u128 { 1 << (self as u8) }
            const fn id(self) -> LintId {
                match self { $(Self::$bit => LintId::named($name)),+ }
            }
        }

        const _: () = assert!(Rule::ALL.len() <= u128::BITS as usize);
    };
}

lint_bits! {
    PathStatements => "path_statements",
    NoopMethodCall => "noop_method_call",
    UnusedVariables => "unused_variables",
    UnusedAssignments => "unused_assignments",
    UnreachableCode => "unreachable_code",
    EqOp => "clippy::eq_op",
    ErasingOp => "clippy::erasing_op",
    AbsurdExtremeComparisons => "clippy::absurd_extreme_comparisons",
    NeverLoop => "clippy::never_loop",
    SelfAssignment => "clippy::self_assignment",
    IneffectiveBitMask => "clippy::ineffective_bit_mask",
    OutOfBoundsIndexing => "clippy::out_of_bounds_indexing",
    CastAbsToUnsigned => "clippy::cast_abs_to_unsigned",
    MisrefactoredAssignOp => "clippy::misrefactored_assign_op",
    BoolComparison => "clippy::bool_comparison",
    UnnecessaryCast => "clippy::unnecessary_cast",
    CloneOnCopy => "clippy::clone_on_copy",
    RedundantPatternMatching => "clippy::redundant_pattern_matching",
    MatchBool => "clippy::match_bool",
    SingleMatch => "clippy::single_match",
    OrThenUnwrap => "clippy::or_then_unwrap",
    SingleCharPattern => "clippy::single_char_pattern",
    IterNth => "clippy::iter_nth",
    IterCount => "clippy::iter_count",
    OrFunCall => "clippy::or_fun_call",
    ExpectFunCall => "clippy::expect_fun_call",
    LenZero => "clippy::len_zero",
    EquatableIfLet => "clippy::equatable_if_let",
    AlmostCompleteRange => "clippy::almost_complete_range",
    OptionIfLetElse => "clippy::option_if_let_else",
    ManualMemcpy => "clippy::manual_memcpy",
    UselessVec => "clippy::useless_vec",
    CmpOwned => "clippy::cmp_owned",
    ManualStrip => "clippy::manual_strip",
    RedundantClone => "clippy::redundant_clone",
    SignificantDropInScrutinee => "clippy::significant_drop_in_scrutinee",
    CollectionIsNeverRead => "clippy::collection_is_never_read",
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

macro_rules! tags {
    ($node:ident, $tag:ident, $count:ident, $table:ident; $($kind:ident [$($shape:tt)*] => $mask:expr),+ $(,)?) => {
        #[derive(Clone, Copy)]
        #[repr(u8)]
        enum $tag { $($kind),+ }
        const $count: usize = [$(stringify!($kind)),+].len();
        const $table: [u128; $count] = [$($mask),+];
        impl $tag {
            #[inline]
            const fn index(node: $node) -> usize {
                match node { $($node::$kind $($shape)* => Self::$kind as usize),+ }
            }
        }
    };
}

use Rule::*;

const CLONE_RULES: u128 = NoopMethodCall.bit() | CloneOnCopy.bit();
const STRING_PATTERNS: u128 = SingleCharPattern.bit();
const METHOD_RULES: u128 = CLONE_RULES | STRING_PATTERNS | OrThenUnwrap.bit()
    | IterNth.bit() | IterCount.bit() | OrFunCall.bit() | ExpectFunCall.bit();
const FLOW_RULES: u128 = UnreachableCode.bit() | UnusedAssignments.bit();
const LOCAL_BLOCK_RULES: u128 = RedundantClone.bit() | CollectionIsNeverRead.bit();
const BLOCK_RULES: u128 = FLOW_RULES | LOCAL_BLOCK_RULES;
const LOCAL_RULES: u128 = UnusedVariables.bit() | LOCAL_BLOCK_RULES;
const BINARY_RULES: u128 = EqOp.bit() | ErasingOp.bit() | AbsurdExtremeComparisons.bit()
    | IneffectiveBitMask.bit() | BoolComparison.bit() | LenZero.bit() | CmpOwned.bit();

tags!(Expr, ExprTag, EXPR_TAG_COUNT, EXPR_DISPATCH_MASK;
    Missing [] => 0, Lit [(..)] => 0, Local [(..)] => LOCAL_RULES,
    Path [(..)] => 0, Paren [(..)] => 0,
    Block [{ .. }] => BLOCK_RULES,
    If [{ .. }] => RedundantPatternMatching.bit() | EquatableIfLet.bit() | OptionIfLetElse.bit() | ManualStrip.bit(),
    Let [{ .. }] => 0,
    Match [{ .. }] => MatchBool.bit() | SingleMatch.bit() | ManualMemcpy.bit() | SignificantDropInScrutinee.bit(),
    Loop [{ .. }] => NeverLoop.bit(),
    Break [{ .. }] => 0, Continue [{ .. }] => 0, Return [{ .. }] => 0, Become [{ .. }] => 0,
    Call [{ .. }] => UselessVec.bit(), MethodCall [{ .. }] => METHOD_RULES,
    Field [{ .. }] => 0, TupleField [{ .. }] => 0, Unary [{ .. }] => 0,
    Binary [{ .. }] => BINARY_RULES,
    Assign [{ .. }] => SelfAssignment.bit(),
    AssignOp [{ .. }] => MisrefactoredAssignOp.bit(),
    Ref [{ .. }] => UselessVec.bit(), Cast [{ .. }] => UnnecessaryCast.bit() | CastAbsToUnsigned.bit(), Tuple [{ .. }] => 0,
    Array [{ .. }] => 0, Repeat [{ .. }] => 0, Struct [{ .. }] => AlmostCompleteRange.bit(), Record [{ .. }] => 0,
    Index [{ .. }] => OutOfBoundsIndexing.bit(),
    Closure [{ .. }] => 0, FormatArgs [{ .. }] => 0, Await [(..)] => 0, Do [(..)] => 0,
    Defer [(..)] => 0, AsyncBlock [{ .. }] => 0, Underscore [] => 0, OffsetOf [{ .. }] => 0,
    RawRef [{ .. }] => 0, OutRef [{ .. }] => 0, ConstBlock [{ .. }] => BLOCK_RULES, Asm [{ .. }] => 0,
);

tags!(Pat, PatTag, PAT_TAG_COUNT, PAT_DISPATCH_MASK;
    Missing [] => 0, Wild [] => 0, Bind [{ .. }] => UnusedVariables.bit(), Tuple [{ .. }] => 0,
    Ref [{ .. }] => 0, Lit [(..)] => 0, NegLit [(..)] => 0, Path [(..)] => 0, TupleStruct [{ .. }] => 0,
    Struct [{ .. }] => 0, Record [{ .. }] => 0, Or [{ .. }] => UnusedVariables.bit(),
    Slice [{ .. }] => 0, Range [{ .. }] => 0,
);

tags!(Stmt, StmtTag, STMT_TAG_COUNT, STMT_DISPATCH_MASK;
    Let [{ .. }] => 0, Expr [{ .. }] => PathStatements.bit(), Item [] => 0,
);

// `Def` is the item-head vocabulary visible to this crate. Body lints have no head handlers.
tags!(Def, ItemTag, ITEM_TAG_COUNT, ITEM_DISPATCH_MASK;
    Fn [(..)] => 0, Const [(..)] => 0, Static [(..)] => 0, Ctor [{ .. }] => 0, Adt [(..)] => 0,
    Trait [(..)] => 0, TyParam [(..)] => 0, Prim [(..)] => 0, SelfTy [] => 0, Alias [(..)] => 0,
);

impl ActiveLintMask {
    /// Whether this pass has work for a resolved item head.
    pub const fn dispatches_item(self, head: Def) -> bool {
        ITEM_DISPATCH_MASK[ItemTag::index(head)] & self.0 != 0
    }
}

macro_rules! methods {
    ($($tag:ident : $name:literal => $mask:expr),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(u8)]
        pub(super) enum MethodTag { $($tag),+ }
        const METHOD_TAG_COUNT: usize = [$(stringify!($tag)),+].len();
        pub(super) const METHOD_NAMES: [&str; METHOD_TAG_COUNT] = [$($name),+];
        const METHOD_IDS: [u64; METHOD_TAG_COUNT] = [$(Name::of($name).0),+];
        const METHOD_TAGS: [MethodTag; METHOD_TAG_COUNT] = [$(MethodTag::$tag),+];
        const METHOD_DISPATCH_MASK: [u128; METHOD_TAG_COUNT] = [$($mask),+];
    };
}

methods! {
    Clone: "clone" => CLONE_RULES, Nth: "nth" => IterNth.bit(), Len: "len" => 0,
    IsEmpty: "is_empty" => 0, Push: "push" => 0, Insert: "insert" => 0,
    Remove: "remove" => 0, Unwrap: "unwrap" => OrThenUnwrap.bit(), Expect: "expect" => ExpectFunCall.bit(),
    UnwrapOr: "unwrap_or" => OrFunCall.bit(), OkOr: "ok_or" => OrFunCall.bit(), MapOr: "map_or" => 0,
    MapOrElse: "map_or_else" => 0, Contains: "contains" => STRING_PATTERNS, StartsWith: "starts_with" => STRING_PATTERNS,
    EndsWith: "ends_with" => STRING_PATTERNS, Find: "find" => STRING_PATTERNS, Rfind: "rfind" => STRING_PATTERNS,
    Split: "split" => STRING_PATTERNS, Rsplit: "rsplit" => STRING_PATTERNS,
    TrimStartMatches: "trim_start_matches" => STRING_PATTERNS, TrimEndMatches: "trim_end_matches" => STRING_PATTERNS,
    Count: "count" => IterCount.bit(), Iter: "iter" => 0,
    IntoIter: "into_iter" => 0, ToString: "to_string" => 0, ToOwned: "to_owned" => 0,
    Deref: "deref" => 0, Borrow: "borrow" => 0, Abs: "abs" => 0, Lock: "lock" => 0,
    Read: "read" => 0, Write: "write" => 0, Or: "or" => 0,
}

// Lowering preserves the identifier hash. Build a pointer-free perfect hash over those
// integers and verify the full ID on lookup, including for names outside the vocabulary.
const fn method_slot(id: u64, multiplier: u64) -> usize {
    (id.wrapping_mul(multiplier) >> 56) as usize
}

const METHOD_NAME_PHF: (u64, [u8; 256]) = {
    let mut attempt = 1u64;
    loop {
        assert!(attempt < 4096, "method names must admit a collision-free hash");
        let multiplier = attempt.wrapping_mul(0x9e3779b97f4a7c15) | 1;
        let mut slots = [0; 256];
        let mut i = 0;
        while i < METHOD_TAG_COUNT {
            let slot = method_slot(METHOD_IDS[i], multiplier);
            if slots[slot] != 0 {
                break;
            }
            slots[slot] = (i + 1) as u8;
            i += 1;
        }
        if i == METHOD_TAG_COUNT {
            break (multiplier, slots);
        }
        attempt += 1;
    }
};

#[inline]
pub(super) fn method_tag(name: Name) -> Option<MethodTag> {
    let index = METHOD_NAME_PHF.1[method_slot(name.0, METHOD_NAME_PHF.0)];
    let i = usize::from(index.checked_sub(1)?);
    (METHOD_IDS[i] == name.0).then_some(METHOD_TAGS[i])
}

pub(crate) struct LintRun<'s, 'a> {
    pub active: ActiveLintMask,
    pub source: Option<&'s str>,
    pub findings: &'s mut Vec<TypedLintFinding, Alloc<'a>>,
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
    for (i, &expr) in body.exprs.iter().enumerate() {
        let node = Node::Expr(ExprId(i as u32), expr);
        observe(node);
        let mask = EXPR_DISPATCH_MASK[ExprTag::index(expr)] & active.0;
        if mask != 0 {
            dispatch(node, mask)?;
        }
    }
    for (i, &pat) in body.pats.iter().enumerate() {
        let node = Node::Pat(PatId(i as u32), pat);
        observe(node);
        let mask = PAT_DISPATCH_MASK[PatTag::index(pat)] & active.0;
        if mask != 0 {
            dispatch(node, mask)?;
        }
    }
    for (i, &stmt) in body.stmts.iter().enumerate() {
        let node = Node::Stmt(StmtId(i as u32), stmt);
        observe(node);
        let mask = STMT_DISPATCH_MASK[StmtTag::index(stmt)] & active.0;
        if mask != 0 {
            dispatch(node, mask)?;
        }
    }
    Ok(())
}

pub(crate) fn run<'a, W: World, C: TypeCtx>(
    machine: &mut Machine<'_, '_, '_, 'a, W, C>,
    lints: LintRun<'_, 'a>,
) -> Result<(), Stop> {
    if lints.active.is_empty() || !machine.diags.is_empty() {
        return Ok(());
    }
    let body = machine.body;
    let alloc = machine.alloc;
    let mut pass = Pass {
        machine,
        source: lints.source,
        findings: lints.findings,
        used: Vec::new_in(alloc),
        alt_patterns: false,
        callees: Vec::new_in(alloc),
        ints: Vec::new_in(alloc),
        pending_blocks: Vec::new_in(alloc),
    };
    if lints.active.0 & LOCAL_BLOCK_RULES != 0
        || (lints.source.is_some() && enabled(lints.active.0, UnusedVariables))
    {
        pass.used.resize(body.pats.len(), 0);
    }
    if lints.active.0 & (METHOD_RULES | LenZero.bit() | CastAbsToUnsigned.bit() | CmpOwned.bit()
        | ManualStrip.bit() | RedundantClone.bit() | SignificantDropInScrutinee.bit()
        | CollectionIsNeverRead.bit() | UselessVec.bit()) != 0
        && !pass.machine.callees.is_empty()
    {
        pass.callees.resize(body.exprs.len(), None);
        for &(expr, callee, _) in pass.machine.callees.iter() {
            pass.callees[expr.ix()] = Some(callee);
        }
    }
    if lints.active.0 & (BINARY_RULES | OutOfBoundsIndexing.bit() | ManualMemcpy.bit()) != 0
        && !body.call_arg_ints.is_empty()
    {
        pass.ints.resize(body.exprs.len(), None);
        for &(expr, value) in body.call_arg_ints {
            if let Some(slot) = pass.ints.get_mut(expr.ix()) {
                *slot = Some(value);
            }
        }
    }
    visit(body, lints.active, |_| {}, |node, mask| pass.dispatch(node, mask))?;
    // Blocks can precede their children in the columns. Their whole-body use counts are
    // available once the expression walk finishes.
    for i in 0..pass.pending_blocks.len() {
        let (stmts, tail, mask) = pass.pending_blocks[i];
        pass.lint_local_block(stmts, tail, mask)?;
    }
    // Alternate arms may store one binding more than once. The lowering resolves uses to one
    // representative; suppress unused-binding findings until the equivalence classes are known.
    if pass.alt_patterns {
        let id = UnusedVariables.id();
        pass.findings.retain(|finding| finding.lint != id);
    }
    Ok(())
}

pub(super) struct Pass<'s, 'b, 'w, 'c, 'a, W: World, C: TypeCtx> {
    pub machine: &'s mut Machine<'b, 'w, 'c, 'a, W, C>,
    source: Option<&'s str>,
    findings: &'s mut Vec<TypedLintFinding, Alloc<'a>>,
    pub used: Vec<u32, Alloc<'a>>,
    alt_patterns: bool,
    callees: Vec<Option<ItemKey>, Alloc<'a>>,
    ints: Vec<Option<u128>, Alloc<'a>>,
    pending_blocks: Vec<(crate::ids::List, Option<ExprId>, u128), Alloc<'a>>,
}

impl<W: World, C: TypeCtx> Pass<'_, '_, '_, '_, '_, W, C> {
    fn dispatch(&mut self, node: Node, mask: u128) -> Result<(), Stop> {
        match node {
            Node::Expr(_, Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. }) => {
                if mask & FLOW_RULES != 0 {
                    self.lint_block(stmts, tail, mask)?;
                }
                let local = mask & LOCAL_BLOCK_RULES;
                if local != 0 {
                    self.pending_blocks.push((stmts, tail, local));
                }
            }
            Node::Expr(_, Expr::Local(p)) => {
                if let Some(used) = self.used.get_mut(p.ix()) {
                    *used += 1;
                }
            }
            Node::Expr(e, Expr::MethodCall { receiver, name, .. }) => {
                if let Some(tag) = method_tag(name) {
                    let methods = METHOD_DISPATCH_MASK[tag as usize] & mask;
                    if methods != 0 && let Some(callee) = self.callee(e) {
                        self.dispatch_method(e, receiver, callee, tag, methods)?;
                    }
                }
            }
            Node::Expr(e, x) => self.dispatch_expr(e, x, mask)?,
            Node::Pat(_, Pat::Or { .. }) => self.alt_patterns = true,
            Node::Pat(p, pat) => self.dispatch_pat(p, pat),
            Node::Stmt(_, stmt) => self.dispatch_stmt(stmt)?,
        }
        Ok(())
    }

    pub fn report(&mut self, rule: Rule, at: Range) {
        self.findings.push(TypedLintFinding { lint: rule.id(), at });
    }

    pub fn report_expr(&mut self, rule: Rule, expr: ExprId) {
        self.report(rule, self.machine.body.expr_range(expr));
    }

    pub fn expr_ty(&mut self, e: ExprId) -> Ty {
        self.machine.ty.shallow_resolve(self.machine.expr_ty[e.ix()])
    }

    pub fn view(&mut self, e: ExprId) -> TyView {
        self.machine.view(self.machine.expr_ty[e.ix()])
    }

    pub fn text(&self, range: Range) -> Option<&str> {
        self.source?.get(range.start as usize..range.end as usize)
    }

    pub fn callee(&self, e: ExprId) -> Option<ItemKey> {
        self.callees.get(e.ix()).copied().flatten()
    }

    pub fn uint_literal(&self, e: ExprId) -> Option<u128> {
        if !matches!(self.machine.body.expr(e).ok()?, Expr::Lit(Lit::Int(_))) {
            return None;
        }
        if let Some(bits) = self.ints.get(e.ix()).copied().flatten() {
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
        let mut count = 0;
        let mut suffix = "";
        for (i, c) in digits.char_indices() {
            if c == '_' {
                continue;
            }
            let Some(digit) = c.to_digit(radix) else {
                suffix = &digits[i..];
                break;
            };
            count += 1;
            value = value.checked_mul(u128::from(radix))?.checked_add(u128::from(digit))?;
        }
        (count != 0 && matches!(suffix, "" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize"
            | "i8" | "i16" | "i32" | "i64" | "i128" | "isize")).then_some(value)
    }
}
