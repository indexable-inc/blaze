//! Compile-time complexity & bump-arena leak lint pass (`blaze-lint`).
//!
//! Catches three high-impact compiler slowdown classes statically at compile time:
//! 1. **`interleaved-bump-vec-push`** (`blaze::interleaved_bump_vec_push`, deny-by-default):
//!    detects loops pushing into `>= 2` distinct vectors on one path backed by the same
//!    concrete bump provider without dominating `with_capacity` / `reserve` (the exact
//!    `insert_prologue_epilogue` 4.2 GiB geometric bump-arena leak).
//! 2. **`quadratic-loop-op`** (`blaze::quadratic_loop_op`, deny-by-default):
//!    detects `O(N)` collection operations (`insert_shift`, `try_insert_shift`, `remove_shift`, `insert(0, ..)`,
//!    `remove(0)`, `.contains(..)`, `.position(..)`, `.iter().find(..)`, `.scan_for(..)`) nested
//!    inside a non-constant loop over a collection (`O(N²)` blowup).
//! 3. **`max-complexity-attr`** (`blaze::max_complexity_attr`, deny-by-default):
//!    parses `#[blaze::max_complexity(O(1) | O(N) | O(N log N))]` on functions and statically
//!    verifies:
//!    - loop nesting depth does not exceed the declared Big-O degree (`0` loops for `O(1)`, max
//!      depth `1` for `O(N)` / `O(N log N)` unless justified by `// complexity-proof: <reason>`
//!      or a small constant loop bound), and
//!    - lower-complexity functions (e.g. `O(1)` boot paths) do not call higher-complexity callees
//!      (same-file `#[blaze::max_complexity(O(N))]` / `O(N log N)` helpers or known `O(N)`
//!      full-store maintenance operations such as `map_all_for_maintenance`).
//!
//! Pure, deterministic, `#![no_std]`, `#![forbid(unsafe_code)]`, explicit allocator only.

use blaze_hash::cap::Map;
use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_own::{Alloc, cap::{BTreeMap, BTreeSet, Vec}};
use bstd::int::Int as _;

use crate::engine::{Cand, K, NO_MATCH_POS, Plan, Tok as EngineTok};
use crate::loop_tokens::{
    Token, is_double_colon, is_ident, is_linear_seq_type_name, is_pipe, match_delim,
    parse_uint_lit, preceding_iter_chain_dot, receiver_is_small_array, small_array, text_slice, tok_str,
};
use crate::{Arg, Cost, Rule, RuleSet, Span, Template};

/// Workspace-relative crate path prefixes for Blaze's core compiler crates where complexity &
/// bump-arena leak lints are enforced as hard deny-by-default errors.
pub const CORE_COMPILER_CRATES: [&str; 17] = [
    "crates/blaze-emit/",
    "crates/blaze-lir/",
    "crates/blaze-surface/",
    "crates/blaze-typeck/",
    "crates/blaze-zir/",
    "crates/blaze-cas/",
    "crates/blaze-cli/",
    "crates/blaze-drive/",
    "crates/blaze-lint/",
    "crates/blaze-lex/",
    "crates/blaze-scope/",
    "crates/blaze-expand/",
    "crates/blaze-tier/",
    "crates/blaze-run/",
    "crates/blaze-launch/",
    "crates/blaze-own/",
    "crates/blaze-std/",
];

/// Returns `true` when `path` belongs to one of Blaze's core compiler crates (workspace-relative
/// or absolute path containing `crates/<core-crate>/`), where complexity & bump-arena leak lints
/// are required / deny-by-default.
pub fn is_core_compiler_crate_path(path: &str) -> bool {
    let mut i = 0usize;
    // Bounded: fixed 17-entry table.
    while i < CORE_COMPILER_CRATES.len() {
        let prefix = CORE_COMPILER_CRATES[i];
        if path.contains(prefix) {
            return true;
        }
        i += 1;
    }
    false
}

/// Declared upper-bound asymptotic complexity from `#[blaze::max_complexity(...)]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ComplexityClass {
    /// `O(1)`: zero non-constant unproved loops and zero calls to `O(N)` / `O(N log N)` callees.
    O1 = 0,
    /// `O(N)`: max effective loop depth `1`; cannot call `O(N log N)` or `O(N)` inside a loop.
    ON = 1,
    /// `O(N log N)`: max effective loop depth `1`; cannot nest `O(N)` / `O(N log N)` inside a loop.
    ONLogN = 2,
}

impl ComplexityClass {
    /// Maximum allowed unproved non-constant loop nesting depth.
    #[inline]
    pub const fn max_loop_depth(self) -> u32 {
        match self {
            ComplexityClass::O1 => 0,
            ComplexityClass::ON | ComplexityClass::ONLogN => 1,
        }
    }

    /// Canonical display spelling of this complexity class.
    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            ComplexityClass::O1 => "O(1)",
            ComplexityClass::ON => "O(N)",
            ComplexityClass::ONLogN => "O(N log N)",
        }
    }

    /// Numeric ordering rank (`0` for `O(1)`, `1` for `O(N)`, `2` for `O(N log N)`).
    #[inline]
    pub const fn rank(self) -> u32 {
        match self {
            ComplexityClass::O1 => 0,
            ComplexityClass::ON => 1,
            ComplexityClass::ONLogN => 2,
        }
    }
}

/// Specific violation category reported by [`analyze_complexity`] / [`analyze_complexity_with`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ComplexityLintKind {
    /// Loop pushing into `>= 2` distinct collections backed by the same bump `Frame`/`Arena`
    /// without dominating `with_capacity` / `reserve`.
    InterleavedBumpVecPush = 1,
    /// `O(N)` collection operation nested inside a non-constant loop over a collection.
    QuadraticLoopOp = 2,
    /// `#[blaze::max_complexity(...)]` function exceeds its declared loop nesting depth without
    /// a `// complexity-proof:` comment or small constant loop bound.
    MaxComplexityDepth = 3,
    /// `#[blaze::max_complexity(...)]` function calls a higher-complexity callee (or an `O(N)`
    /// callee inside a non-constant unproved loop).
    MaxComplexityCall = 4,
    /// Malformed `#[blaze::max_complexity(...)]` annotation payload.
    MaxComplexityMalformed = 5,
}

impl ComplexityLintKind {
    /// Canonical hyphenated lint rule name.
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            ComplexityLintKind::InterleavedBumpVecPush => "interleaved-bump-vec-push",
            ComplexityLintKind::QuadraticLoopOp => "quadratic-loop-op",
            ComplexityLintKind::MaxComplexityDepth
            | ComplexityLintKind::MaxComplexityCall
            | ComplexityLintKind::MaxComplexityMalformed => "max-complexity-attr",
        }
    }

    /// Specific sub-kind identifier.
    #[inline]
    pub const fn detail(self) -> &'static str {
        match self {
            ComplexityLintKind::InterleavedBumpVecPush => "interleaved-bump-vec-push",
            ComplexityLintKind::QuadraticLoopOp => "quadratic-loop-op",
            ComplexityLintKind::MaxComplexityDepth => "max-complexity-loop-depth",
            ComplexityLintKind::MaxComplexityCall => "max-complexity-callee",
            ComplexityLintKind::MaxComplexityMalformed => "max-complexity-malformed",
        }
    }

    /// Corresponding [`Rule`] in `blaze-lint`.
    #[inline]
    pub const fn rule(self) -> Rule {
        match self {
            ComplexityLintKind::InterleavedBumpVecPush => Rule::InterleavedBumpVecPush,
            ComplexityLintKind::QuadraticLoopOp => Rule::QuadraticLoopOp,
            ComplexityLintKind::MaxComplexityDepth
            | ComplexityLintKind::MaxComplexityCall
            | ComplexityLintKind::MaxComplexityMalformed => Rule::MaxComplexityAttr,
        }
    }

    /// Corresponding [`Template`] in `blaze-lint`.
    #[inline]
    pub const fn template(self) -> Template {
        match self {
            ComplexityLintKind::InterleavedBumpVecPush => Template::InterleavedBumpVecPush,
            ComplexityLintKind::QuadraticLoopOp => Template::QuadraticLoopOp,
            ComplexityLintKind::MaxComplexityDepth => Template::MaxComplexityDepth,
            ComplexityLintKind::MaxComplexityCall => Template::MaxComplexityCall,
            ComplexityLintKind::MaxComplexityMalformed => Template::MaxComplexityMalformed,
        }
    }
}

/// One compile-time complexity or bump-arena leak finding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ComplexityFinding {
    /// Check that produced this finding.
    pub kind: ComplexityLintKind,
    /// Byte span of the offending loop, operation, call, or attribute in the source text.
    pub range: Span,
    /// Byte span of the enclosing function name (or `range` if not inside a named `fn`).
    pub fn_name: Span,
    /// Observed count / loop depth / callee complexity rank.
    pub observed: u32,
    /// Allowed limit for the rule.
    pub limit: u32,
}

/// Configuration thresholds for [`analyze_complexity_with`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComplexityConfig {
    /// Maximum constant trip count (`0..K`, `0..=K`, or inline array literal length) treated as
    /// `O(1)` constant-bounded for loop-depth and quadratic-op checks (default: `64`).
    pub small_const_loop_bound: u64,
}

impl ComplexityConfig {
    /// Treat constant trip counts up to and including 64 as small.
    pub const DEFAULT: ComplexityConfig = ComplexityConfig { small_const_loop_bound: 64 };
}

/// Parses the body inside `#[blaze::max_complexity(<body...>)]` into a [`ComplexityClass`].
///
/// Accepts `O(1)`, `O(N)`, `O(N log N)` (plus ASCII case/whitespace variants such as `O(n)`,
/// `O(n log n)`, `O(N * log N)`). Returns `None` for invalid or unsupported classes such as
/// `O(N^2)`.
pub fn parse_max_complexity_attr(body: &str) -> Option<ComplexityClass> {
    let trimmed = body.trim();
    let rest = trimmed.strip_prefix('O').or_else(|| trimmed.strip_prefix('o'))?.trim_start();
    let inner = rest.strip_prefix('(')?.strip_suffix(')')?.trim();
    if inner == "1" {
        return Some(ComplexityClass::O1);
    }
    let tail = inner.strip_prefix('N').or_else(|| inner.strip_prefix('n'))?;
    if tail.is_empty() {
        return Some(ComplexityClass::ON);
    }
    // Require a separator after N. A single star is legal only at this boundary.
    let trimmed = tail.trim_start();
    let factor = if let Some(rest) = trimmed.strip_prefix('*') {
        rest
    } else if trimmed.len() < tail.len() {
        trimmed
    } else {
        return None;
    };
    let mut words = factor.split_ascii_whitespace();
    let log = words.next()?;
    if log.eq_ignore_ascii_case("log") {
        if !words.next()?.eq_ignore_ascii_case("n") {
            return None;
        }
    } else if !log.eq_ignore_ascii_case("logn") {
        return None;
    }
    words.next().is_none().then_some(ComplexityClass::ONLogN)
}

/// Analyzes `text` using [`ComplexityConfig::DEFAULT`].
/// Free the returned vector with the same `using alloc: Alloc<'_>` capability.
pub fn analyze_complexity(text: &str) -> Vec<ComplexityFinding> using alloc: Alloc<'_> {
    analyze_complexity_with(text, ComplexityConfig::DEFAULT)
}

/// Engine integration hook invoked from `Pass::walk` when any of [`Rule::COMPLEXITY_DENY`] runs.
/// Skips findings falling inside child item `K::Hole` spans so parent units never duplicate
/// child-item diagnostics.
pub(crate) fn run_for_pass(
    text: &str,
    engine_toks: &[EngineTok],
    rules: &RuleSet,
    cost: &mut Cost,
    cands: &mut Vec<Cand>,
) using alloc: Alloc<'_> {
    // Fast-path gate: if the item has no loop keyword and no `max_complexity` identifier,
    // none of the three checks can possibly fire — zero allocations.
    let mut has_loop = false;
    let mut has_contract = false;
    let mut hole_count = 0usize;
    let mut idx = 0usize;
    // Bounded: single linear scan over pre-lexed engine tokens.
    while idx < engine_toks.len() {
        let tok = engine_toks[idx];
        match tok.k {
            K::Hole => hole_count += 1,
            K::Ident if !has_loop || !has_contract => {
                let s = text_slice(text, Span::new(tok.start, tok.end));
                has_loop |= matches!(s, "for" | "while" | "loop");
                has_contract |= s == "max_complexity";
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Other => {}
        }
        idx += 1;
    }
    if !has_loop && !has_contract {
        return;
    }

    if rules.runs(Rule::InterleavedBumpVecPush) {
        cost.add(Rule::InterleavedBumpVecPush);
    }
    if rules.runs(Rule::QuadraticLoopOp) {
        cost.add(Rule::QuadraticLoopOp);
    }
    if rules.runs(Rule::MaxComplexityAttr) {
        cost.add(Rule::MaxComplexityAttr);
    }

    let mut hole_spans = Vec::<Span>::with_capacity(hole_count);
    if hole_count > 0 {
        let mut h = 0usize;
        // Bounded: collects `K::Hole` spans once in sorted order.
        while h < engine_toks.len() {
            let tok = engine_toks[h];
            if tok.k == K::Hole {
                hole_spans.push(Span::new(tok.start, tok.end));
            }
            h += 1;
        }
    }

    // A declared bound may depend on a callee declared inside a child.
    // Only that check needs discovery across holes. Loop checks are local.
    let read_callees = has_contract && rules.runs(Rule::MaxComplexityAttr);
    let findings = analyze_unit(text, ComplexityConfig::DEFAULT, &hole_spans, read_callees);
    let mut holes = hole_spans.as_slice();
    let mut fi = 0usize;
    // Bounded: one iteration per finding emitted.
    while fi < findings.len() {
        let f = findings[fi];
        let rule = f.kind.rule();
        if rules.runs(rule) && !inside_child(&mut holes, f.range.start) {
            cands.push(Cand {
                template: f.kind.template(),
                range: f.range,
                arg: Some(Arg::Int(f.observed)),
                plan: Plan::None,
            });
        }
        fi += 1;
    }
    hole_spans.free();
    findings.free();
}

#[inline]
fn inside_child(holes: &mut &[Span], pos: u32) -> bool {
    // Both discovery and final findings are in ascending source order.
    while let Some((first, rest)) = holes.split_first() {
        if first.end > pos {
            return first.start <= pos;
        }
        *holes = rest;
    }
    false
}

#[cfg(test)]
#[test]
fn outlined_complexity_keeps_parent_offsets_and_child_contracts() {
    use crate::{Findings, Scope, TestBits, Unit, lint};

    let alloc = blaze_own::testing::heap().alloc();
    for (text, child, template, tail) in [
        (
            "fn f(xs: &[u8]) { fn g() { /* complexity-proof: β */ } loop { xs.contains(&x); } }",
            "fn g() { /* complexity-proof: β */ }",
            Template::QuadraticLoopOp,
            "contains(&x)",
        ),
        (
            "#[blaze::max_complexity(O(1))] fn f() { #[blaze::max_complexity(O(N))] fn g() {} g(); }",
            "#[blaze::max_complexity(O(N))] fn g() {}",
            Template::MaxComplexityCall,
            "g()",
        ),
        (
            "#[blaze::max_complexity(O(1))] fn f() { fn g() { /* complexity-proof: private */ } loop {} }",
            "fn g() { /* complexity-proof: private */ }",
            Template::MaxComplexityDepth,
            "loop",
        ),
    ] {
        let Some(start) = text.find(child) else { panic!("missing child {child}") };
        let (Ok(start), Ok(end)) = (u32::try_from(start), u32::try_from(start + child.len())) else {
            panic!("child span exceeds u32");
        };
        let holes = [Span::new(start, end)];
        let unit = Unit { text, holes: &holes, scope: Scope::file(TestBits::NONE, false, false) };
        let mut out = Findings::new_in(alloc);
        if let Err(error) = lint(&RuleSet::only(&Rule::COMPLEXITY_DENY), &unit, alloc, &mut out) {
            panic!("lint failed for {text}: {error:?}");
        }
        assert_eq!(out.list.len(), 1, "{text}");
        assert_eq!(out.list[0].template, template);
        assert!(out.list[0].range.start >= holes[0].end);
        assert!(out.list[0].range.of(text).ends_with(tail));
    }
}

#[cfg(test)]
#[test]
fn private_grandchild_contract_does_not_shadow_parent_callee() {
    use crate::{Findings, Scope, TestBits, Unit, lint};
    let text = concat!(
        "#[blaze::max_complexity(O(1))] fn f() { ",
        "#[attr(fn decoy)] pub(crate) async fn child() { #[blaze::max_complexity(O(N))] fn g() {} }",
        " fn g() {} g(); }",
    );
    let Some(start) = text.find("#[attr") else { panic!("missing child") };
    let Some(end) = text.rfind(" fn g()") else { panic!("missing parent callee") };
    let (Ok(start), Ok(end)) = (u32::try_from(start), u32::try_from(end)) else {
        panic!("child span exceeds u32");
    };
    let holes = [Span::new(start, end)];
    let unit = Unit { text, holes: &holes, scope: Scope::file(TestBits::NONE, false, false) };
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    if let Err(error) = lint(&RuleSet::only(&[Rule::MaxComplexityAttr]), &unit, alloc, &mut out) {
        panic!("lint failed: {error:?}");
    }
    assert!(out.list.is_empty());
}

// ---------------------------------------------------------------------------
// Internal token representation & precomputed delimiter map
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Tok {
    kind: TokenKind,
    start: u32,
    end: u32,
    line: u32,
    /// True when a valid `// complexity-proof: <reason>` comment appeared directly before this token.
    proof_before: bool,
    // Bidirectional angle links. While indexing, a pending '<' links to its parent.
    angle: u32,
}

const SUPPRESS_INTERLEAVED: u8 = 1 << 0;
const SUPPRESS_QUADRATIC: u8 = 1 << 1;
const SUPPRESS_MAX_COMPLEXITY: u8 = 1 << 2;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Owner<'t> {
    Free,
    Module(&'t str),
    Method(&'t str),
    TraitImpl { ty: &'t str, trait_name: &'t str },
    AnyMethod,
}

#[derive(Clone, Copy)]
struct FnItem<'t> {
    owner: Owner<'t>,
    name_span: Span,
    sig_start: u32,
    body_open: u32,
    body_close: u32,
    max_complexity: Option<ComplexityClass>,
    suppress_mask: u8,
}

#[derive(Clone, Copy)]
struct CalleeEntry<'t> {
    name: &'t str,
    owner: Owner<'t>,
    class: ComplexityClass,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LocalKind {
    LinearSeq,
    Deque,
    String,
    Bounded,
    /// A small function-local constant.
    SmallCount,
    /// A checked generic or imported constant.
    CheckedCount,
    /// Index of a named length whose proof may appear in the body.
    Array(usize),
    Bump(u32),
    Other,
}

#[derive(Clone, Copy)]
enum Growth {
    Unknown,
    Ambient,
    Explicit(u32),
}

#[derive(Clone, Copy)]
struct LocalVar {
    previous: Option<usize>,
    name_span: Span,
    decl_tok: usize,
    scope_depth: u32,
    kind: LocalKind,
    growth: Growth,
    /// A reservation ceases to dominate on leaving its block.
    reserved_at: Option<u32>,
}

impl LocalVar {
    fn new(name: Tok, decl_tok: usize, scope_depth: u32, kind: LocalKind) -> Self {
        Self {
            previous: None,
            name_span: name.span(),
            decl_tok,
            scope_depth,
            kind,
            growth: Growth::Unknown,
            reserved_at: None,
        }
    }
}

/// The declaration stack owns stable indices for reservations and aliases.
/// Only the innermost binding of a name is visible. Save its predecessor
/// on push so scope exit and the array shadow check need no reverse scan.
struct Locals<'t> {
    text: &'t str,
    stack: Vec<LocalVar>,
    active: Map<&'t str, usize>,
}

impl Locals<'_> {
    fn lookup(&self, name: &str) -> Option<usize> {
        self.active.get(name).copied()
    }

    fn push(&mut self, mut var: LocalVar) using alloc: Alloc<'_> {
        var.previous = self.active.insert(text_slice(self.text, var.name_span), self.stack.len());
        self.stack.push(var);
    }

    fn leave(&mut self, depth: u32) using alloc: Alloc<'_> {
        while self.stack.last().is_some_and(|v| v.scope_depth >= depth) {
            let Some(var) = self.stack.pop() else { break };
            let name = text_slice(self.text, var.name_span);
            if let Some(previous) = var.previous {
                let _previous = self.active.insert(name, previous);
            } else {
                let _removed = self.active.remove(name);
            }
        }
    }
}

#[derive(Clone, Copy)]
struct LoopFrame {
    header_span: Span,
    /// Innermost repeating frame, inherited through small constant loops.
    repeating: Option<usize>,
    body_open: usize,
    body_brace_depth: u32,
    is_small_const: bool,
    has_proof: bool,
}

#[derive(Clone, Copy)]
struct UsingAllocFrame {
    brace_depth: u32,
    group_id: Option<u32>,
}

impl Token for Tok {
    fn span(self) -> Span {
        Span::new(self.start, self.end)
    }

    fn kind(self) -> K {
        crate::engine::token_kind(self.kind)
    }
}

/// True when a comment token carries a non-empty `complexity-proof: <reason>` justification.
fn comment_has_complexity_proof(comment: &str) -> bool {
    let marker = "complexity-proof:";
    let bytes = comment.as_bytes();
    let mbytes = marker.as_bytes();
    if bytes.len() < mbytes.len() {
        return false;
    }
    let mut i = 0usize;
    let limit = bytes.len() - mbytes.len();
    // Bounded: single linear scan over comment bytes.
    while i <= limit {
        let mut matched = true;
        let mut j = 0usize;
        while j < mbytes.len() {
            if bytes[i + j].to_ascii_lowercase() != mbytes[j] {
                matched = false;
                break;
            }
            j += 1;
        }
        if matched {
            let after = &comment[i + mbytes.len()..];
            let trimmed = after.trim().trim_end_matches("*/").trim();
            return !trimmed.is_empty();
        }
        i += 1;
    }
    false
}

#[inline]
fn uint_token(text: &str, tok: Tok) -> Option<u64> {
    if tok.kind() != K::Int {
        return None;
    }
    parse_uint_lit(tok_str(text, tok))
}

#[inline]
fn is_zero_int_tok(text: &str, tok: Tok) -> bool {
    uint_token(text, tok) == Some(0)
}

/// Analyzes `text` for bump-arena interleaved pushes, quadratic loop operations, and
/// `#[blaze::max_complexity(...)]` violations under `config`.
///
/// Free the returned vector with the same `using alloc: Alloc<'_>` capability.
pub fn analyze_complexity_with(
    text: &str,
    config: ComplexityConfig,
) -> Vec<ComplexityFinding> using alloc: Alloc<'_> {
    analyze_unit(text, config, &[], false)
}

/// An outlined local function contributes its attributes and name to the
/// caller's callee table. Its body, including its private declarations, is
/// visible only to its own unit. Keep modules and impls for qualified calls.
fn child_declarations(text: &str, hole: Span, line: u32, toks: &mut Vec<Tok>) using alloc: Alloc<'_> {
    let mut pos = hole.start;
    let mut depth = 0usize;
    let mut after_fn = false;
    for raw in tokenize(hole.of(text), FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        pos += raw.len;
        let kind = raw.kind;
        if matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        let tok = Tok { kind, start, end: pos, line, proof_before: false, angle: NO_MATCH_POS };
        toks.push(tok);
        if after_fn && matches!(kind, TokenKind::Ident | TokenKind::RawIdent) {
            // Both function discovery and nested-item skipping expect a body.
            for brace in [TokenKind::OpenBrace, TokenKind::CloseBrace] {
                toks.push(Tok { kind: brace, start: pos, end: pos, ..tok });
            }
            return;
        }
        after_fn = depth == 0 && is_ident(text, tok, "fn");
        if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            depth += 1;
        } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
            depth = depth.saturating_sub(1);
        }
    }
}

fn analyze_unit(
    text: &str,
    config: ComplexityConfig,
    holes: &[Span],
    read_callees: bool,
) -> Vec<ComplexityFinding> using alloc: Alloc<'_> {
    let mut out = Vec::<ComplexityFinding>::new();
    let Ok(end) = u32::try_from(text.len()) else { return out };
    if text.is_empty() {
        return out;
    }

    // The engine validated every hole's order and UTF-8 boundaries.
    let own_bytes = holes.iter().fold(text.len(), |n, hole| n - hole.len().widen_to::<usize>());
    let mut toks = Vec::<Tok>::with_capacity((own_bytes / 4 + holes.len()).max(32));
    let mut proof_lines = Vec::<u32>::with_capacity(16);
    let mut line = 1u32;
    let mut from = 0u32;
    for hole in holes.iter().copied().chain(core::iter::once(Span::new(end, end))) {
        let mut pos = from;
        let mut pending_proof = false;
        let run = Span::new(from, hole.start).of(text);
        for raw in tokenize(run, FrontmatterAllowed::No, Cpu::BASELINE) {
            let start = pos;
            pos += raw.len;
            let tok_line = line;
            let slice = Span::new(start, pos).of(text);
            for b in slice.bytes() {
                if b == b'\n' {
                    line = line.saturating_add(1);
                }
            }
            if matches!(raw.kind, TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
                if comment_has_complexity_proof(slice) {
                    pending_proof = true;
                    if proof_lines.last().copied() != Some(tok_line) {
                        proof_lines.push(tok_line);
                    }
                }
            } else if raw.kind != TokenKind::Whitespace {
                toks.push(Tok {
                    kind: raw.kind, start, end: pos, line: tok_line, proof_before: pending_proof,
                    angle: NO_MATCH_POS,
                });
                pending_proof = false;
            }
        }
        if !hole.is_empty() {
            if read_callees {
                child_declarations(text, hole, line, &mut toks);
            }
            // Never join attributes, expressions or same-line proof comments
            // across an omitted item. Line numbers are private proof keys.
            toks.push(Tok {
                kind: TokenKind::Semi, start: hole.end, end: hole.end, line, proof_before: false,
                angle: NO_MATCH_POS,
            });
            line = line.saturating_add(1);
        }
        from = hole.end;
    }

    // Build O(1) matching delimiter table for `()`, `[]`, `{}`.
    let n = toks.len();
    let mut match_pos = Vec::<u32>::with_capacity(n);
    let mut continues = Vec::new();
    let mut delim_stack = Vec::<(u32, TokenKind)>::with_capacity(64);
    let mut pending = NO_MATCH_POS;
    for ti in 0..n {
        let Some(tok) = toks.get(ti).copied() else { break };
        if is_ident(text, tok, "continue") {
            continues.push(ti);
        }
        match_pos.push(NO_MATCH_POS);
        let kind = tok.kind;
        // Generic calls can nest arbitrarily. Index them once, isolating comparisons
        // in const expressions and ignoring the punctuation in ->, => and |>.
        if kind == TokenKind::Lt {
            if let (Ok(open), Some(t)) = (u32::try_from(ti), toks.get_mut(ti)) {
                t.angle = pending;
                pending = open;
            }
        } else if kind == TokenKind::Gt && pending != NO_MATCH_POS && !compound_gt(toks.as_slice(), ti) {
            if let (Ok(close), Some(t)) = (u32::try_from(ti), toks.get_mut(crate::index(pending))) {
                let open = pending;
                pending = core::mem::replace(&mut t.angle, close);
                if let Some(t) = toks.get_mut(ti) {
                    t.angle = open;
                }
            }
        } else if kind == TokenKind::Semi {
            pending = NO_MATCH_POS;
        } else if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            if let Ok(open) = u32::try_from(ti) {
                delim_stack.push((open, kind));
                if let Some(t) = toks.get_mut(ti) {
                    t.angle = pending;
                }
                pending = NO_MATCH_POS;
            }
        } else if let Some(&(open, opener)) = delim_stack.last() {
            let matches_opener = matches!((opener, kind),
                (TokenKind::OpenParen, TokenKind::CloseParen)
                | (TokenKind::OpenBracket, TokenKind::CloseBracket)
                | (TokenKind::OpenBrace, TokenKind::CloseBrace));
            if matches_opener {
                let _ = delim_stack.pop();
                pending = toks.get(crate::index(open)).map_or(NO_MATCH_POS, |t| t.angle);
                if let Ok(close) = u32::try_from(ti) {
                    match_pos[open.widen_to::<usize>()] = close;
                    match_pos[ti] = open;
                }
            }
        }
    }
    delim_stack.free();

    // Pass 1: discover all `fn` items, parse their `#[blaze::max_complexity(...)]` and
    // `#[expect(blaze::..., ...)]` attributes, and build the sorted callee complexity table.
    let mut fns = Vec::<FnItem<'_>>::with_capacity(32);
    let mut callees = Vec::<CalleeEntry<'_>>::with_capacity(16);
    discover_functions(
        text,
        toks.as_slice(),
        match_pos.as_slice(),
        &mut fns,
        &mut callees,
        &mut out,
    );

    // The first entry for each (name, owner) has the highest declared complexity.
    callees.sort_unstable_by(|a, b| {
        (a.name, a.owner).cmp(&(b.name, b.owner)).then_with(|| b.class.cmp(&a.class))
    });

    // Pass 2: analyze each function body independently in one linear pass.
    let mut branches = Vec::new();
    let mut remaining = holes;
    let mut fi = 0usize;
    // Bounded: one pass per discovered function.
    while fi < fns.len() {
        if inside_child(&mut remaining, fns[fi].name_span.start) {
            fi += 1;
            continue;
        }
        analyze_function(
            text,
            toks.as_slice(),
            match_pos.as_slice(),
            proof_lines.as_slice(),
            callees.as_slice(),
            continues.as_slice(),
            &mut branches,
            fns[fi],
            config,
            &mut out,
        );
        fi += 1;
    }

    branches.free();
    continues.free();
    callees.free();
    fns.free();
    match_pos.free();
    proof_lines.free();
    toks.free();

    out.sort_unstable_by(|a, b| {
        a.range
            .start
            .cmp(&b.range.start)
            .then_with(|| a.range.end.cmp(&b.range.end))
            .then_with(|| a.kind.cmp(&b.kind))
    });
    out
}

// ---------------------------------------------------------------------------
// Pass 1: function & attribute discovery
// ---------------------------------------------------------------------------

/// Track inline modules, trait defaults and the nominal type of each impl.
fn block_owner<'t>(text: &'t str, toks: &[Tok], match_pos: &[u32], mut at: usize, end: usize) -> Owner<'t> {
    if at < end && is_ident(text, toks[at], "pub") {
        at += 1;
        if at < end && toks[at].kind == TokenKind::OpenParen {
            if let Some(close) = match_delim(match_pos, at) {
                at = close + 1;
            }
        }
    }
    while at < end && matches!(tok_str(text, toks[at]), "unsafe" | "default") {
        at += 1;
    }
    if at + 1 < end {
        let name = tok_str(text, toks[at + 1]);
        match tok_str(text, toks[at]) {
            "mod" => return Owner::Module(name),
            "trait" => return Owner::Method(name),
            _ => {}
        }
    }
    if at >= end || !is_ident(text, toks[at], "impl") {
        return Owner::Free;
    }
    at += 1;
    if at < end && toks[at].kind == TokenKind::Lt {
        at = skip_angle_group(toks, at, end);
    }
    let mut i = at;
    while i < end && !is_ident(text, toks[i], "where") {
        if is_ident(text, toks[i], "for") {
            if let (Some(trait_name), Some(ty)) = (
                last_path_segment_at(text, toks, at, i),
                last_path_segment_at(text, toks, i + 1, end),
            ) {
                return Owner::TraitImpl { ty, trait_name };
            }
            at = i + 1;
            break;
        }
        if toks[i].kind == TokenKind::Lt {
            i = skip_angle_group(toks, i, end);
        } else {
            i += 1;
        }
    }
    last_path_segment_at(text, toks, at, end).map_or(Owner::Free, Owner::Method)
}

// Discovery and nested-item skipping must agree on which braces own the body.
// In particular, `using` is contextual and may also name the return type.
fn item_body_open(
    text: &str, toks: &[Tok], match_pos: &[u32], item: usize, limit: usize,
) -> Option<usize> {
    let function = is_ident(text, toks[item], "fn");
    let mut j = item + 1;
    while j < limit {
        let tok = *toks.get(j)?;
        let kind = tok.kind;
        // A second named function cannot be part of this header. Avoid assigning
        // the same suffix/body to every prefix of malformed `fn a fn b ...`.
        if matches!(kind, TokenKind::Semi | TokenKind::CloseBrace)
            || is_ident(text, tok, "fn") && toks.get(j + 1)
                .is_some_and(|t| matches!(t.kind, TokenKind::Ident | TokenKind::RawIdent))
        {
            return None;
        }
        if kind == TokenKind::Lt {
            if let Some(after) = after_angles(toks, j, limit) {
                j = after;
                continue;
            }
        }
        if kind == TokenKind::OpenBrace {
            let prev = tok_str(text, *toks.get(j - 1)?);
            let type_name = j >= item + 3 && (is_double_colon(toks, j - 3)
                || (toks.get(j - 3)?.kind == TokenKind::Minus && toks.get(j - 2)?.kind == TokenKind::Gt));
            if !crate::rules::signature_group(function, prev, type_name) {
                return Some(j);
            }
        }
        if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            j = match_delim(match_pos, j)?;
        }
        j += 1;
    }
    None
}

fn discover_functions<'t>(
    text: &'t str,
    toks: &[Tok],
    match_pos: &[u32],
    fns: &mut Vec<FnItem<'t>>,
    callees: &mut Vec<CalleeEntry<'t>>,
    out: &mut Vec<ComplexityFinding>,
) using alloc: Alloc<'_> {
    let n = toks.len();
    let mut i = 0usize;
    let mut owners = Vec::<Owner<'_>>::with_capacity(8);
    let mut header = 0usize;
    // Bounded: advances `i` strictly over `toks`.
    while i < n {
        match toks[i].kind() {
            K::P(b'{') => {
                owners.push(block_owner(text, toks, match_pos, header, i));
                header = i + 1;
            }
            K::P(b'}') => {
                let _ = owners.pop();
                header = i + 1;
            }
            K::P(b';') => header = i + 1,
            K::P(b'#') => {
                let inner = i + 1 < n && toks[i + 1].kind == TokenKind::Bang;
                let open = i + 1 + usize::from(inner);
                if open < n && toks[open].kind == TokenKind::OpenBracket {
                    if let Some(close) = match_delim(match_pos, open) {
                        i = close + 1;
                        header = i;
                        continue;
                    }
                }
            }
            K::P(_) | K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit
            | K::Hole | K::Other => {}
        }
        // Skip `macro_rules! name { ... }` blocks completely.
        if is_ident(text, toks[i], "macro_rules")
            && i + 3 < n
            && toks[i + 1].kind == TokenKind::Bang
        {
            // A malformed definition can put an enclosing closer here.
            if let Some(body_end) = match_delim(match_pos, i + 3).filter(|&end| end > i + 3) {
                i = body_end + 1;
                header = i;
                continue;
            }
        }
        // Discover nested runtime items even inside compile-time regions.
        // The per-function walk skips their enclosing compile-time expressions.
        if is_ident(text, toks[i], "fn")
            && i + 1 < n
            && matches!(toks[i + 1].kind, TokenKind::Ident | TokenKind::RawIdent)
        {
            // Reject function-pointer types (`fn(...) -> ...`) where `fn` is followed by `(`.
            let name_tok = toks[i + 1];
            let name_span = Span::new(name_tok.start, name_tok.end);
            let body_open = item_body_open(text, toks, match_pos, i, n);

            if let Some((open_idx, close_idx)) = body_open.and_then(|open| {
                match_delim(match_pos, open).map(|close| (open, close))
            }) {
                let block = owners.last().copied().unwrap_or(Owner::Free);
                let owner = match block {
                    Owner::TraitImpl { ty, .. } => Owner::Method(ty),
                    Owner::Free | Owner::Module(_) | Owner::Method(_) | Owner::AnyMethod => block,
                };
                let (max_complexity, suppress_mask, comptime) =
                    scan_fn_outer_attrs(text, toks, match_pos, i, name_span, out);
                // Keep malformed contract diagnostics, but neither charge a compile-time
                // body to its caller nor index it as a runtime callee.
                if comptime {
                    i = open_idx;
                    continue;
                }
                if let (Ok(sig_start), Ok(bo), Ok(bc)) = (
                    u32::try_from(i + 2),
                    u32::try_from(open_idx),
                    u32::try_from(close_idx),
                ) {
                    fns.push(FnItem {
                        owner,
                        name_span,
                        sig_start,
                        body_open: bo,
                        body_close: bc,
                        max_complexity,
                        suppress_mask,
                    });
                }
                if let Some(class) = max_complexity {
                    let name = text_slice(text, name_span);
                    callees.push(CalleeEntry { name, owner, class });
                    if block != owner {
                        callees.push(CalleeEntry { name, owner: block, class });
                    }
                    // Index module imports and unknown receivers separately. Sorting
                    // puts the most expensive method first for each dot-call name.
                    let alias = match owner {
                        Owner::Module(_) => Some(Owner::Free),
                        // Only a receiver permits dot syntax. Exclude `self::Type`
                        // paths in associated function signatures.
                        Owner::Method(_) if (i + 2..open_idx).any(|k| {
                            is_ident(text, toks[k], "self") && !is_double_colon(toks, k + 1)
                        }) => Some(Owner::AnyMethod),
                        Owner::Free | Owner::Method(_) | Owner::TraitImpl { .. } | Owner::AnyMethod => None,
                    };
                    if let Some(owner) = alias {
                        callees.push(CalleeEntry { name, owner, class });
                    }
                }
            }
        }
        i += 1;
    }
    owners.free();
}

/// Walks backward from `fn_idx` over visibility, modifiers and ABI to read outer attributes.
fn scan_fn_outer_attrs(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    fn_idx: usize,
    fn_name: Span,
    out: &mut Vec<ComplexityFinding>,
) -> (Option<ComplexityClass>, u8, bool) using alloc: Alloc<'_> {
    let mut cur = fn_idx;
    let mut comptime = false;
    // 1. Step backward over item qualifiers.
    // Bounded: strictly decrements `cur`.
    while cur > 0 {
        let prev = toks[cur - 1];
        if prev.kind == TokenKind::CloseParen {
            let Some(open) = match_delim(match_pos, cur - 1) else { break };
            if open > 0 && is_ident(text, toks[open - 1], "pub") {
                cur = open - 1;
                continue;
            }
        }
        if matches!(prev.kind, TokenKind::Literal { kind: LiteralKind::Str { .. }, .. })
            && cur >= 2
            && is_ident(text, toks[cur - 2], "extern")
        {
            cur -= 2;
            continue;
        }
        if prev.kind == TokenKind::Ident {
            let word = tok_str(text, prev);
            if matches!(word, "pub" | "extern") || crate::engine::is_fn_modifier(word) {
                comptime |= word == "comptime";
                cur -= 1;
                continue;
            }
        }
        break;
    }

    let mut max_complexity: Option<ComplexityClass> = None;
    let mut suppress_mask = 0u8;

    // 2. Step backward over contiguous outer attributes `#[...]`.
    // Bounded: strictly jumps backward over each attribute bracket pair.
    while cur >= 2 && toks[cur - 1].kind == TokenKind::CloseBracket {
        let close_b = cur - 1;
        let Some(open_b) = match_delim(match_pos, close_b) else { break };
        if open_b == 0 || toks[open_b - 1].kind != TokenKind::Pound {
            break;
        }
        let attr_start = open_b - 1;
        // Skip inner attributes `#![...]` (those belong to enclosing module/file).
        if toks.get(open_b + 1).is_some_and(|t| t.kind == TokenKind::Bang) {
            break;
        }

        // Check `#[blaze::max_complexity(...)]`.
        if open_b + 4 < close_b
            && is_ident(text, toks[open_b + 1], "blaze")
            && is_double_colon(toks, open_b + 2)
            && is_ident(text, toks[open_b + 4], "max_complexity")
        {
            let args = match_delim(match_pos, open_b + 5)
                .filter(|&end| toks[open_b + 5].kind == TokenKind::OpenParen && end + 1 == close_b);
            if let Some(arg_close) = args {
                let body_start = toks[open_b + 5].end;
                let body_end = toks[arg_close].start;
                let body = text_slice(text, Span::new(body_start, body_end));
                match parse_max_complexity_attr(body) {
                    Some(class) => {
                        if max_complexity.is_none() {
                            max_complexity = Some(class);
                        }
                    }
                    None => {
                        out.push(ComplexityFinding {
                            kind: ComplexityLintKind::MaxComplexityMalformed,
                            range: Span::new(toks[attr_start].start, toks[close_b].end),
                            fn_name,
                            observed: 0,
                            limit: 0,
                        });
                    }
                }
            } else {
                out.push(ComplexityFinding {
                    kind: ComplexityLintKind::MaxComplexityMalformed,
                    range: Span::new(toks[attr_start].start, toks[close_b].end),
                    fn_name,
                    observed: 0,
                    limit: 0,
                });
            }
        }

        // Check `#[expect(blaze::..., reason = "...")]` / `#[allow(blaze::...)]` suppressions.
        if open_b + 2 < close_b
            && (is_ident(text, toks[open_b + 1], "expect")
                || is_ident(text, toks[open_b + 1], "allow"))
            && toks[open_b + 2].kind == TokenKind::OpenParen
        {
            let Some(arg_close) = match_delim(match_pos, open_b + 2) else {
                cur = attr_start;
                continue;
            };
            let mut k = open_b + 3;
            // Bounded: walks tokens inside attribute argument list.
            while k < arg_close {
                if toks[k].kind == TokenKind::Ident {
                    match tok_str(text, toks[k]) {
                        "interleaved_bump_vec_push" => suppress_mask |= SUPPRESS_INTERLEAVED,
                        "quadratic_loop_op" => suppress_mask |= SUPPRESS_QUADRATIC,
                        "max_complexity_attr" => suppress_mask |= SUPPRESS_MAX_COMPLEXITY,
                        _ => {}
                    }
                }
                k += 1;
            }
        }

        cur = attr_start;
    }

    (max_complexity, suppress_mask, comptime)
}

fn comptime_block(text: &str, toks: &[Tok], match_pos: &[u32], at: usize) -> Option<usize> {
    if is_ident(text, *toks.get(at)?, "comptime") && toks.get(at + 1)?.kind == TokenKind::OpenBrace
        && !at.checked_sub(2).is_some_and(|i| is_double_colon(toks, i))
    {
        return match_delim(match_pos, at + 1);
    }
    None
}

// ---------------------------------------------------------------------------
// Pass 2: single-pass per-function analysis
// ---------------------------------------------------------------------------

fn analyze_function(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    proof_lines: &[u32],
    callees: &[CalleeEntry<'_>],
    continues: &[usize],
    branches: &mut Vec<(usize, usize)>,
    item: FnItem<'_>,
    config: ComplexityConfig,
    out: &mut Vec<ComplexityFinding>,
) using alloc: Alloc<'_> {
    let sig_start = item.sig_start.widen_to::<usize>();
    let body_open = item.body_open.widen_to::<usize>();
    let body_close = item.body_close.widen_to::<usize>();

    let mut locals = Locals { text, stack: Vec::with_capacity(32), active: Map::new() };
    let mut using_stack = Vec::<UsingAllocFrame>::with_capacity(4);
    let mut loops = Vec::<LoopFrame>::with_capacity(8);
    let mut pushes = PushWalk::new();
    let check_pushes = item.suppress_mask & SUPPRESS_INTERLEAVED == 0;
    let mut reservations = Vec::<(u32, usize)>::new();
    parse_fn_signature(
        text, toks, match_pos, sig_start, body_open, config, &mut locals, &mut using_stack,
    );

    let mut brace_depth = 1u32;
    let mut effective_loop_depth = 0u32;
    let mut non_const_loop_depth = 0u32;
    let mut pending_loop: Option<(Span, bool, bool)> = None;
    let mut pending_binding = None;
    let mut conditional_binding = None;
    let mut pending_with_alloc = None;
    let mut exits = Vec::<u32>::with_capacity(4);

    let mut i = body_open + 1;
    // Bounded: advances `i` strictly across the function body tokens.
    while i < body_close {
        let tok = toks[i];

        if let Some(close) = comptime_block(text, toks, match_pos, i) {
            i = close + 1;
            continue;
        }
        // An attribute may contain arbitrary tokens, including calls and loops.
        if tok.kind == TokenKind::Pound {
            let open = i + 1 + usize::from(toks.get(i + 1).is_some_and(|t| t.kind == TokenKind::Bang));
            if toks.get(open).is_some_and(|t| t.kind == TokenKind::OpenBracket) {
                if let Some(close) = match_delim(match_pos, open) {
                    i = close + 1;
                    continue;
                }
            }
        }
        // Skip nested items (`fn`, `mod`, `impl`, `trait`, `macro_rules!`) so nested items are
        // analyzed independently without leaking their loops/calls into the outer function.
        if tok.kind == TokenKind::Ident
            && matches!(tok_str(text, tok), "fn" | "mod" | "impl" | "trait" | "macro_rules")
        {
            if let Some(skip_end) = skip_nested_item(text, toks, match_pos, i, body_close) {
                i = skip_end + 1;
                continue;
            }
        }

        if check_pushes && non_const_loop_depth != 0 {
            pushes.token(text, toks, match_pos, i, branches);
        }
        match tok.kind() {
            K::P(b'{') => {
                brace_depth = brace_depth.saturating_add(1);
                if let Some((_, binding)) = conditional_binding.filter(|(open, _)| *open == i) {
                    locals.push(binding);
                    conditional_binding = None;
                }
                if let Some((header_span, is_small_const, header_proof)) =
                    pending_loop.filter(|(header, _, _)| tok.start >= header.end)
                {
                    pending_loop = None;
                    if let Some(binding) = pending_binding.take() {
                        locals.push(binding);
                    }
                    let body_first_proof =
                        toks.get(i + 1).is_some_and(|next| next.proof_before);
                    let line_proof = has_proof_on_line(proof_lines, tok.line);
                    let has_proof = header_proof || body_first_proof || line_proof;
                    if !is_small_const {
                        non_const_loop_depth = non_const_loop_depth.saturating_add(1);
                        if check_pushes {
                            pushes.enter();
                        }
                    }
                    if !is_small_const && !has_proof {
                        effective_loop_depth = effective_loop_depth.saturating_add(1);
                        if let Some(declared) = item.max_complexity.filter(|class| {
                            item.suppress_mask & SUPPRESS_MAX_COMPLEXITY == 0
                                && effective_loop_depth > class.max_loop_depth()
                        }) {
                            out.push(ComplexityFinding {
                                kind: ComplexityLintKind::MaxComplexityDepth,
                                range: header_span,
                                fn_name: item.name_span,
                                observed: effective_loop_depth,
                                limit: declared.max_loop_depth(),
                            });
                        }
                    }
                    let repeating = if is_small_const {
                        loops.last().and_then(|frame| frame.repeating)
                    } else {
                        Some(loops.len())
                    };
                    loops.push(LoopFrame {
                        header_span,
                        repeating,
                        body_open: i,
                        body_brace_depth: brace_depth,
                        is_small_const,
                        has_proof,
                    });
                }
                // A break in a bounded inner loop still repeats with the outer loop.
                if loops.last().is_some_and(|frame| !frame.is_small_const)
                    && exits_iteration(text, toks, match_pos, continues, i)
                {
                    exits.push(brace_depth);
                }
                if let Some(group_id) = pending_with_alloc.take() {
                    using_stack.push(UsingAllocFrame { brace_depth, group_id });
                }
            }
            K::P(b'}') => {
                // Close any loop frame bound to this brace depth and finalize its bump-push check.
                if exits.last() == Some(&brace_depth) {
                    let _ = exits.pop();
                }
                if let Some(&top) = loops.last().filter(|top| top.body_brace_depth == brace_depth) {
                    let _ = loops.pop();
                    if !top.is_small_const {
                        non_const_loop_depth = non_const_loop_depth.saturating_sub(1);
                    }
                    if !top.is_small_const && !top.has_proof {
                        effective_loop_depth = effective_loop_depth.saturating_sub(1);
                    }
                    if check_pushes && !top.is_small_const {
                        let parent = loops.last().and_then(|frame| frame.repeating)
                            .and_then(|idx| loops.get(idx)).map(|frame| frame.body_open);
                        pushes.leave(top, parent, item, out);
                    }
                }
                if using_stack.last().is_some_and(|u| u.brace_depth == brace_depth) {
                    let _ = using_stack.pop();
                }
                while reservations.last().is_some_and(|r| r.0 == brace_depth) {
                    if let Some((_, idx)) = reservations.pop() {
                        locals.stack[idx].reserved_at = None;
                    }
                }
                locals.leave(brace_depth);
                brace_depth = brace_depth.saturating_sub(1);
                if let Some(bound) = length_fact_after_block(
                    text, toks, match_pos, i, brace_depth, config.small_const_loop_bound, &locals,
                ) {
                    locals.push(bound);
                }
            }
            K::P(b';') => {
                if let Some(bound) = asserted_size(
                    text, toks, match_pos, i, brace_depth, config.small_const_loop_bound, &locals,
                ) {
                    locals.push(bound);
                }
                // A semicolon inside the iterator (e.g. [x; N]) is part of the for header.
                if pending_loop.is_some_and(|(header, _, _)| tok.start >= header.end) {
                    pending_loop = None;
                    pending_binding = None;
                }
                pending_with_alloc = None;
            }
            K::Ident => {
                let word = tok_str(text, tok);
                match word {
                    // The arms in `while x.match { ... } { ... }` and
                    // `while x |> match { ... } { ... }` belong to the condition.
                    "match" if toks.get(i + 1).is_some_and(|t| t.kind == TokenKind::OpenBrace) => {
                        if let Some((header, _, _)) = pending_loop.as_mut() {
                            if let Some(close) = match_delim(match_pos, i + 1).and_then(|at| toks.get(at)) {
                                header.end = header.end.max(close.end);
                            }
                        }
                    }
                    "const" if i + 6 < body_close && toks[i + 1].kind == TokenKind::Ident
                        && toks[i + 2].kind == TokenKind::Colon
                        && is_ident(text, toks[i + 3], "usize")
                        && toks[i + 4].kind == TokenKind::Eq
                        && toks[i + 6].kind == TokenKind::Semi =>
                    {
                        let kind = if small_count(text, toks[i + 5], config.small_const_loop_bound, &locals) {
                            LocalKind::SmallCount
                        } else {
                            LocalKind::Other
                        };
                        locals.push(LocalVar::new(toks[i + 1], i, brace_depth, kind));
                    }
                    "let" if matches!(tok_str(text, toks[i - 1]), "if" | "while") => {
                        // A conditional binding is invisible in its initializer and after its block.
                        let mut pat = i + 1;
                        while pat < body_close && matches!(tok_str(text, toks[pat]), "ref" | "mut" | "&") {
                            pat += 1;
                        }
                        if pat + 1 < body_close && toks[pat + 1].kind == TokenKind::Eq
                            && locals.lookup(tok_str(text, toks[pat])).is_some()
                        {
                            if let Some(open) = block_after(toks, match_pos, pat + 2, body_close) {
                                conditional_binding = Some((open, LocalVar::new(
                                    toks[pat], i, brace_depth.saturating_add(1), LocalKind::Other,
                                )));
                            }
                        }
                    }
                    "let" => {
                        parse_let_binding(
                            text, toks, match_pos, i, body_close, brace_depth, config, &mut locals,
                        );
                    }
                    "region" if i + 1 < body_close && toks[i + 1].kind == TokenKind::Ident => {
                        locals.push(LocalVar::new(
                            toks[i + 1], i, brace_depth, LocalKind::Bump(tok.start),
                        ));
                    }
                    "with" if i + 3 < body_close
                        && is_ident(text, toks[i + 1], "alloc")
                        && toks[i + 2].kind == TokenKind::Eq =>
                    {
                        // Even an unknown or heap provider shadows an enclosing bump.
                        if let Some(end) = block_after(toks, match_pos, i + 3, body_close) {
                            pending_with_alloc = Some(resolve_alloc_expr(
                                text, toks, i + 3, end, &locals,
                            ));
                        }
                    }
                    "for" => {
                        // Distinguish `for x in iter {` from `for<'a>` HRTBs.
                        if toks.get(i + 1).is_some_and(|t| t.kind == TokenKind::Lt) {
                            i += 1;
                            continue;
                        }
                        if let Some((header_end, is_small_const)) =
                            analyze_for_header(text, toks, match_pos, i, body_close, config, &locals)
                        {
                            // A loop binding shadows its namesake only inside the body.
                            let mut pat = i + 1;
                            while pat < header_end && matches!(tok_str(text, toks[pat]), "&" | "mut" | "ref") {
                                pat += 1;
                            }
                            if pat < header_end && is_ident(text, toks[pat + 1], "in")
                                && locals.lookup(tok_str(text, toks[pat])).is_some()
                            {
                                pending_binding = Some(LocalVar::new(
                                    toks[pat], i, brace_depth.saturating_add(1), LocalKind::Other,
                                ));
                            }
                            let header_proof = tok.proof_before
                                || has_proof_on_line(proof_lines, tok.line);
                            pending_loop = Some((
                                Span::new(tok.start, toks[header_end].end),
                                is_small_const,
                                header_proof,
                            ));
                        }
                    }
                    "while" => {
                        let header_proof =
                            tok.proof_before || has_proof_on_line(proof_lines, tok.line);
                        pending_loop = Some((Span::new(tok.start, tok.end), false, header_proof));
                    }
                    "loop" => {
                        if toks.get(i + 1).is_some_and(|t| t.kind == TokenKind::OpenBrace) {
                            let header_proof =
                                tok.proof_before || has_proof_on_line(proof_lines, tok.line);
                            pending_loop =
                                Some((Span::new(tok.start, tok.end), false, header_proof));
                        }
                    }
                    _ => {}
                }

                // Check method calls (`.method(...)`) for:
                // - dominating `.reserve` / `.reserve_exact` on local bump collections
                // - growing `.push` inside loops (interleaved-bump-vec-push)
                // - `O(N)` collection operations inside non-constant loops (quadratic-loop-op)
                if i > body_open && toks[i - 1].kind == TokenKind::Dot {
                    handle_method_call(
                        text,
                        toks,
                        match_pos,
                        config.small_const_loop_bound,
                        i,
                        body_open,
                        brace_depth,
                        non_const_loop_depth,
                        item,
                        &mut locals,
                        loops.as_slice(),
                        exits.last().copied(),
                        using_stack.last().and_then(|u| u.group_id),
                        &mut reservations,
                        &mut pushes.seen,
                        out,
                    );
                }

                // Check call sites for `#[blaze::max_complexity(...)]` callee violations.
                if let Some(declared) = item.max_complexity
                    .filter(|_| item.suppress_mask & SUPPRESS_MAX_COMPLEXITY == 0)
                {
                    check_callee_complexity(
                        text,
                        toks,
                        match_pos,
                        proof_lines,
                        callees,
                        i,
                        body_open,
                        effective_loop_depth,
                        declared,
                        item,
                        out,
                    );
                }
            }
            K::P(_) | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other => {}
        }

        i += 1;
    }

    reservations.free();
    pushes.free();
    loops.free();
    using_stack.free();
    locals.stack.free();
    locals.active.free();
    exits.free();
}

#[inline]
fn has_proof_on_line(proof_lines: &[u32], line: u32) -> bool {
    proof_lines.binary_search(&line).is_ok()
}

/// If `toks[i]` starts a nested `fn`/`mod`/`impl`/`trait`/`macro_rules!` item with a `{ ... }`
/// body inside `body_close`, returns the index of its closing `}`.
fn skip_nested_item(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    i: usize,
    body_close: usize,
) -> Option<usize> {
    let w = tok_str(text, toks[i]);
    if w == "macro_rules" {
        if i + 3 < body_close && toks[i + 1].kind == TokenKind::Bang {
            return match_delim(match_pos, i + 3).filter(|&end| end > i + 3 && end < body_close);
        }
        return None;
    }
    if w == "fn" {
        // Must be `fn <ident>` (not `fn(...)` function pointer type).
        if i + 1 >= body_close
            || !matches!(toks[i + 1].kind, TokenKind::Ident | TokenKind::RawIdent)
        {
            return None;
        }
    }
    if w == "mod" && (i + 1 >= body_close || toks[i + 1].kind != TokenKind::Ident) {
        return None;
    }
    let open = item_body_open(text, toks, match_pos, i, body_close)?;
    match_delim(match_pos, open).filter(|&end| end < body_close)
}

// ---------------------------------------------------------------------------
// Function signature & `let` binding classification
// ---------------------------------------------------------------------------

// Alloc is erased: Heap::alloc and Bump::alloc have identical return types.
// Only a concrete provider, a region or an alias of one supplies bump evidence.
fn named_kind(name: &str, origin: u32) -> LocalKind {
    match name {
        "Frame" | "Arena" | "ArenaLocal" | "Bump" | "BumpAlloc" | "TaskFrame" => LocalKind::Bump(origin),
        "String" => LocalKind::String,
        "VecDeque" => LocalKind::Deque,
        "VecIdx" => LocalKind::LinearSeq,
        _ if is_linear_seq_type_name(name) => LocalKind::LinearSeq,
        _ => LocalKind::Other,
    }
}

fn parse_fn_signature(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    mut at: usize,
    body_open: usize,
    config: ComplexityConfig,
    locals: &mut Locals<'_>,
    using_stack: &mut Vec<UsingAllocFrame>,
) using alloc: Alloc<'_> {
    if at < body_open && toks[at].kind == TokenKind::Lt {
        at = skip_angle_group(toks, at, body_open);
    }
    if at >= body_open || toks[at].kind != TokenKind::OpenParen {
        return;
    }
    let Some(close) = match_delim(match_pos, at) else { return };
    let mut using = false;
    let mut end = close;
    at += 1;
    loop {
        while at < end {
            while at + 1 < end && toks[at].kind == TokenKind::Pound
                && toks[at + 1].kind == TokenKind::OpenBracket
            {
                let Some(last) = match_delim(match_pos, at + 1) else { return };
                at = last + 1;
            }
            if at < end && is_ident(text, toks[at], "mut") {
                at += 1;
            }
            let comma = find_top_level_comma(toks, match_pos, at, end);
            if at + 2 < comma && toks[at].kind == TokenKind::Ident
                && toks[at + 1].kind == TokenKind::Colon
            {
                let kind = classify_type_tokens(text, toks, match_pos, at + 2, comma, config, locals);
                if using && is_ident(text, toks[at], "alloc") {
                    let group_id = match kind {
                        LocalKind::Bump(id) => Some(id),
                        LocalKind::LinearSeq | LocalKind::Deque | LocalKind::String
                        | LocalKind::Bounded | LocalKind::SmallCount | LocalKind::CheckedCount
                        | LocalKind::Array(_) | LocalKind::Other => None,
                    };
                    using_stack.push(UsingAllocFrame { brace_depth: 0, group_id });
                }
                if kind != LocalKind::Other {
                    locals.push(LocalVar::new(toks[at], at, 0, kind));
                }
            }
            at = comma + 1;
        }
        if using {
            break;
        }
        at = close + 1;
        while at < body_open && !is_ident(text, toks[at], "using") {
            at += 1;
        }
        if at >= body_open {
            break;
        }
        using = true;
        at += 1;
        end = body_open;
        if at < body_open && matches!(toks[at].kind, TokenKind::OpenParen | TokenKind::OpenBrace) {
            end = match_delim(match_pos, at).unwrap_or(body_open);
            at += 1;
        }
    }
}

fn compound_gt(toks: &[Tok], at: usize) -> bool {
    let Some(prev) = at.checked_sub(1).and_then(|i| toks.get(i)) else { return false };
    matches!(prev.kind, TokenKind::Or | TokenKind::Eq | TokenKind::Minus)
        && toks.get(at).is_some_and(|t| prev.end == t.start)
}

fn after_angles(toks: &[Tok], open_lt: usize, limit: usize) -> Option<usize> {
    toks.get(open_lt).map(|t| crate::index(t.angle))
        .filter(|&close| open_lt < close && close < limit)
        .map(|close| close + 1)
}

fn skip_angle_group(toks: &[Tok], open_lt: usize, limit: usize) -> usize {
    after_angles(toks, open_lt, limit).unwrap_or(limit)
}

fn find_top_level_comma(toks: &[Tok], match_pos: &[u32], start: usize, end: usize) -> usize {
    let mut k = start;
    let mut angle = 0u32;
    // Bounded: jumps over matched delimiters in O(1).
    while k < end {
        let kind = toks[k].kind;
        if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            if let Some(close) = match_delim(match_pos, k) {
                k = close;
            }
        } else if kind == TokenKind::Lt {
            angle = angle.saturating_add(1);
        } else if kind == TokenKind::Gt && !compound_gt(toks, k) {
            angle = angle.saturating_sub(1);
        } else if kind == TokenKind::Comma && angle == 0 {
            return k;
        }
        k += 1;
    }
    end
}

fn last_path_segment_at<'t>(text: &'t str, toks: &[Tok], mut at: usize, limit: usize) -> Option<&'t str> {
    // Strip leading `&`, lifetimes, `mut`, `uniq`, `dyn`.
    while at < limit && (matches!(toks[at].kind, TokenKind::And | TokenKind::Lifetime { .. } | TokenKind::RawLifetime)
        || toks[at].kind == TokenKind::Ident && matches!(tok_str(text, toks[at]), "mut" | "uniq" | "dyn" | "impl"))
    {
        at += 1;
    }
    if at < limit && is_double_colon(toks, at) {
        at += 2;
    }
    let mut last: Option<&'t str> = None;
    while at < limit && toks[at].kind == TokenKind::Ident {
        last = Some(tok_str(text, toks[at]));
        at += 1;
        if at + 1 < limit && is_double_colon(toks, at) {
            at += 2;
        } else {
            break;
        }
    }
    last
}

fn small_count(text: &str, tok: Tok, limit: u64, locals: &Locals<'_>) -> bool {
    if tok.kind == TokenKind::Ident {
        return locals.lookup(tok_str(text, tok))
            .is_some_and(|idx| matches!(locals.stack[idx].kind, LocalKind::SmallCount | LocalKind::CheckedCount));
    }
    uint_token(text, tok).is_some_and(|n| n <= limit)
}

fn len_call(text: &str, toks: &[Tok]) -> bool {
    toks.len() == 5 && toks[0].kind == TokenKind::Ident && toks[1].kind == TokenKind::Dot
        && is_ident(text, toks[2], "len") && toks[3].kind == TokenKind::OpenParen
        && toks[4].kind == TokenKind::CloseParen
}

fn starts_statement(toks: &[Tok], at: usize) -> bool {
    at > 0 && matches!(toks[at - 1].kind, TokenKind::OpenBrace | TokenKind::Semi | TokenKind::CloseBrace)
}

// A named size may be imported or generic: its spelling alone says nothing
// about its value. Keep a const assertion in its containing block, and an
// ordinary assertion only for a slice that cannot change length.
fn asserted_size(
    text: &str, toks: &[Tok], match_pos: &[u32], semi: usize, depth: u32,
    limit: u64, locals: &Locals<'_>,
) -> Option<LocalVar> {
    if semi == 0 || toks[semi - 1].kind != TokenKind::CloseParen {
        return None;
    }
    let open = match_delim(match_pos, semi - 1)?;
    if open < 3 || !is_ident(text, toks[open - 2], "assert") || toks[open - 1].kind != TokenKind::Bang
        || !starts_statement(toks, open - 2)
    {
        return None;
    }
    let [lhs @ .., lt, eq, bound] = &toks[open + 1..semi - 1] else { return None };
    if lt.kind != TokenKind::Lt || eq.kind != TokenKind::Eq || !small_count(text, *bound, limit, locals) {
        return None;
    }
    if open >= 5 && is_ident(text, toks[open - 4], "const") && starts_statement(toks, open - 4)
        && match_delim(match_pos, open - 3) == Some(semi + 1)
    {
        let kind = if lhs.len() == 1 && lhs[0].kind == TokenKind::Ident {
            LocalKind::CheckedCount
        } else if len_call(text, lhs) {
            LocalKind::Bounded
        } else {
            return None;
        };
        return Some(LocalVar::new(lhs[0], open, depth.saturating_sub(1), kind));
    }
    if len_call(text, lhs) {
        return bounded_slice_param(text, toks, lhs[0], depth, locals);
    }
    None
}

fn length_fact_after_block(
    text: &str, toks: &[Tok], match_pos: &[u32], close: usize, depth: u32,
    limit: u64, locals: &Locals<'_>,
) -> Option<LocalVar> {
    let open = match_delim(match_pos, close)?;
    // An immutable slice parameter cannot grow after a rejecting length
    // guard. Never apply this argument to a growable vector or a mut binding.
    if open < 9 || !starts_statement(toks, open - 8)
        || !is_ident(text, toks[open - 8], "if") || !len_call(text, &toks[open - 7..open - 2])
        || toks[open - 2].kind != TokenKind::Gt || !small_count(text, toks[open - 1], limit, locals)
        || !is_ident(text, toks[open + 1], "return")
    {
        return None;
    }
    bounded_slice_param(text, toks, toks[open - 7], depth, locals)
}

fn bounded_slice_param(
    text: &str, toks: &[Tok], name: Tok, depth: u32, locals: &Locals<'_>,
) -> Option<LocalVar> {
    let var = locals.stack[locals.lookup(tok_str(text, name))?];
    let decl = var.decl_tok;
    if var.scope_depth != 0 || var.kind != LocalKind::LinearSeq || decl == 0 || decl + 3 >= toks.len()
        || is_ident(text, toks[decl - 1], "mut") || toks[decl + 2].kind != TokenKind::And
        || toks[decl + 3].kind != TokenKind::OpenBracket
    {
        return None;
    }
    Some(LocalVar::new(name, decl, depth, LocalKind::Bounded))
}

fn sequence_kind(text: &str, toks: &[Tok], kind: LocalKind, locals: &Locals<'_>) -> LocalKind {
    match kind {
        LocalKind::Array(count) => {
            // A function-local const of the same name does not establish
            // a bound on an array parameter declared outside its scope.
            let name = tok_str(text, toks[count]);
            if let Some(idx) = locals.lookup(name) {
                if locals.stack[idx].kind == LocalKind::CheckedCount
                    && locals.stack[idx].previous.is_none()
                {
                    return LocalKind::Bounded;
                }
            }
            LocalKind::LinearSeq
        }
        LocalKind::LinearSeq | LocalKind::Deque | LocalKind::String | LocalKind::Bounded
        | LocalKind::SmallCount | LocalKind::CheckedCount | LocalKind::Bump(_) | LocalKind::Other => kind,
    }
}

fn classify_type_tokens(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    mut at: usize,
    limit: usize,
    config: ComplexityConfig,
    locals: &Locals<'_>,
) -> LocalKind {
    while at < limit && (matches!(toks[at].kind, TokenKind::And | TokenKind::Lifetime { .. } | TokenKind::RawLifetime)
        || toks[at].kind == TokenKind::Ident && matches!(tok_str(text, toks[at]), "mut" | "uniq"))
    {
        at += 1;
    }
    if at >= limit {
        return LocalKind::Other;
    }
    // Only a proven small array is exempt from linear scans.
    if toks[at].kind == TokenKind::OpenBracket {
        if let Some(close) = match_delim(match_pos, at) {
            let mut k = at + 1;
            let mut depth = 0u32;
            while k < close {
                let kind = toks[k].kind;
                if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                    depth = depth.saturating_add(1);
                } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
                    depth = depth.saturating_sub(1);
                } else if kind == TokenKind::Semi && depth == 0 {
                    return if k + 2 == close
                        && small_count(text, toks[k + 1], config.small_const_loop_bound, locals)
                    {
                        LocalKind::Bounded
                    } else if k + 2 == close && toks[k + 1].kind == TokenKind::Ident {
                        LocalKind::Array(k + 1)
                    } else {
                        LocalKind::LinearSeq
                    };
                }
                k += 1;
            }
            return LocalKind::LinearSeq;
        }
        return LocalKind::Other;
    }
    let name = last_path_segment_at(text, toks, at, limit);
    if name == Some("FixedVec") && limit >= at + 6 && toks[limit - 1].kind == TokenKind::Gt
        && toks[limit - 3].kind == TokenKind::Comma
        && small_count(text, toks[limit - 2], config.small_const_loop_bound, locals)
    {
        return LocalKind::Bounded;
    }
    name.map_or(LocalKind::Other, |name| named_kind(name, toks[at].start))
}

fn parse_let_binding(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    let_idx: usize,
    body_close: usize,
    brace_depth: u32,
    config: ComplexityConfig,
    locals: &mut Locals<'_>,
) using alloc: Alloc<'_> {
    let mut at = let_idx + 1;
    if at < body_close && is_ident(text, toks[at], "mut") {
        at += 1;
    }
    if at >= body_close || toks[at].kind != TokenKind::Ident || is_ident(text, toks[at], "_") {
        return;
    }
    let name = toks[at];
    at += 1;
    let mut annotation = None;
    let mut region = None;
    if at < body_close && toks[at].kind == TokenKind::Colon && !is_double_colon(toks, at) {
        at += 1;
        let start = at;
        while at < body_close {
            let kind = toks[at].kind;
            if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                let Some(close) = match_delim(match_pos, at) else { return };
                at = close + 1;
            } else if kind == TokenKind::Lt {
                at = skip_angle_group(toks, at, body_close);
            } else if matches!(kind, TokenKind::Eq | TokenKind::Semi | TokenKind::CloseBrace) {
                break;
            } else if is_ident(text, toks[at], "in") {
                region = Some(resolve_alloc_expr(text, toks, at + 1, at + 2, locals));
                at += 2;
                break;
            } else {
                at += 1;
            }
        }
        annotation = Some(classify_type_tokens(text, toks, match_pos, start, at, config, locals));
    }
    if at >= body_close || !matches!(toks[at].kind, TokenKind::Eq | TokenKind::Semi) {
        return;
    }
    let mut var = LocalVar::new(name, let_idx, brace_depth, annotation.unwrap_or(LocalKind::Other));
    if toks[at].kind == TokenKind::Eq {
        let start = at + 1;
        let end = find_stmt_semi(toks, match_pos, start, body_close);
        let (init_kind, ty, ctor, args) = parse_ctor_call(text, toks, start, end);
        let call = args.and_then(|open| match_delim(match_pos, open).map(|close| (open, close)));
        if let Some(id) = resolve_alloc_expr(text, toks, start, end, locals) {
            var.kind = LocalKind::Bump(id);
        } else if let (Some(method), Some((open, close))) = (ctor, call) {
            // Frame::new and try_with_capacity return a Result. Peel only
            // direct extraction, never assume an arbitrary method preserves type.
            let extracted = (close + 2 == end && toks[close + 1].kind == TokenKind::Question)
                || (close + 4 < end && toks[close + 1].kind == TokenKind::Dot
                    && matches!(tok_str(text, toks[close + 2]), "unwrap" | "expect")
                    && match_delim(match_pos, close + 3) == Some(end - 1));
            if close + 1 == end || extracted {
                var.kind = annotation.unwrap_or(init_kind);
                let vec_ctor = matches!(ty, Some("Vec" | "VecIdx" | "CompactVec" | "SmallVec"))
                    || (ty == Some("Default") && var.kind == LocalKind::LinearSeq);
                let path = if is_double_colon(toks, start) { start + 2 } else { start };
                let heap_path = matches!(tok_str(text, toks[path]), "std" | "alloc");
                if vec_ctor && !heap_path && var.kind == LocalKind::LinearSeq {
                    let first = find_top_level_comma(toks, match_pos, open + 1, close);
                    let zero = is_single_zero_arg(text, toks, open + 1, first);
                    var.growth = match method {
                        "new" | "default" => Growth::Ambient,
                        "with_capacity" | "try_with_capacity" if zero => Growth::Ambient,
                        "new_in" | "new_in_frame" => resolve_alloc_expr(
                            text, toks, open + 1, first, locals,
                        ).map_or(Growth::Unknown, Growth::Explicit),
                        "with_capacity_in" | "try_with_capacity_in" if zero => resolve_alloc_expr(
                            text, toks, first + 1, close, locals,
                        ).map_or(Growth::Unknown, Growth::Explicit),
                        _ => Growth::Unknown,
                    };
                    if let Some(id) = region {
                        if matches!(var.growth, Growth::Ambient) {
                            var.growth = id.map_or(Growth::Unknown, Growth::Explicit);
                        }
                    }
                }
            }
        } else if start < end && toks[start].kind == TokenKind::OpenBracket
            && match_delim(match_pos, start) == Some(end - 1)
        {
            var.kind = if small_array(text, toks, match_pos, start, end - 1, config.small_const_loop_bound)
                || (end >= start + 5 && toks[end - 3].kind == TokenKind::Semi
                    && small_count(text, toks[end - 2], config.small_const_loop_bound, locals))
            {
                LocalKind::Bounded
            } else {
                LocalKind::LinearSeq
            };
        } else if ty == Some("Vec") && start + 1 < end && toks[start + 1].kind == TokenKind::Bang {
            var.kind = annotation.unwrap_or(LocalKind::LinearSeq);
        } else if start + 5 == end && toks[start + 1].kind == TokenKind::Dot
            && matches!(tok_str(text, toks[start + 2]), "as_slice" | "as_mut_slice")
            && toks[start + 3].kind == TokenKind::OpenParen && toks[start + 4].kind == TokenKind::CloseParen
        {
            if let Some(idx) = locals.lookup(tok_str(text, toks[start])) {
                if locals.stack[idx].kind == LocalKind::LinearSeq {
                    // The view can be new each iteration while its backing storage persists.
                    var.kind = LocalKind::LinearSeq;
                    var.decl_tok = locals.stack[idx].decl_tok;
                }
            }
        }
    }
    // Retain an unknown binding only when it shadows a tracked receiver.
    if var.kind != LocalKind::Other
        || locals.lookup(tok_str(text, name)).is_some()
    {
        locals.push(var);
    }
}

fn find_stmt_semi(toks: &[Tok], match_pos: &[u32], start: usize, limit: usize) -> usize {
    let mut k = start;
    // Bounded: jumps over matched delimiters in O(1).
    while k < limit {
        if matches!(toks[k].kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            if let Some(close) = match_delim(match_pos, k) {
                k = close;
            }
        } else if toks[k].kind == TokenKind::Semi {
            return k;
        }
        k += 1;
    }
    limit
}

fn is_single_zero_arg(text: &str, toks: &[Tok], start: usize, end: usize) -> bool {
    start + 1 == end && is_zero_int_tok(text, toks[start])
}

fn resolve_alloc_expr(
    text: &str,
    toks: &[Tok],
    mut start: usize,
    mut end: usize,
    locals: &Locals<'_>,
) -> Option<u32> {
    if end > toks.len() {
        return None;
    }
    while end >= start + 4
        && toks[end - 1].kind == TokenKind::CloseParen
        && toks[end - 2].kind == TokenKind::OpenParen
        && matches!(tok_str(text, toks[end - 3]), "alloc" | "as_alloc" | "bump" | "handle")
        && toks[end - 4].kind == TokenKind::Dot
    {
        end -= 4;
    }
    // Taking a handle does not create a new arena. Track both an alias
    // and a direct `with alloc = Alloc::of(frame)` at the growth site.
    if end >= start + 7 && toks[end - 1].kind == TokenKind::CloseParen {
        let (_, ty, method, open) = parse_ctor_call(text, toks, start, end);
        if matches!((ty, method), (Some("Erased"), Some("new")) | (Some("Bump" | "Alloc"), Some("of"))) {
            start = open? + 1;
            end -= 1;
        }
    }
    while start < end && (toks[start].kind == TokenKind::And
        || matches!(tok_str(text, toks[start]), "mut" | "uniq"))
    {
        start += 1;
    }
    if start + 1 != end || toks[start].kind != TokenKind::Ident {
        return None;
    }
    let idx = locals.lookup(tok_str(text, toks[start]))?;
    let LocalKind::Bump(id) = locals.stack[idx].kind else { return None };
    Some(id)
}

/// Parses a constructor expression such as `blaze_own::cap::Vec::<u8>::new()` or
/// `Vec::with_capacity(n)` or `vec![...]`.
fn parse_ctor_call<'t>(
    text: &'t str,
    toks: &[Tok],
    mut at: usize,
    limit: usize,
) -> (LocalKind, Option<&'t str>, Option<&'t str>, Option<usize>) {
    if at < limit && is_double_colon(toks, at) {
        at += 2;
    }
    if at >= limit {
        return (LocalKind::Other, None, None, None);
    }
    if toks[at].kind == TokenKind::Ident
        && matches!(tok_str(text, toks[at]), "vec" | "vec_in")
        && at + 1 < limit
        && toks[at + 1].kind == TokenKind::Bang
    {
        return (LocalKind::LinearSeq, Some("Vec"), None, None);
    }
    let mut prev_seg: Option<&'t str> = None;
    let mut type_seg: Option<&'t str> = None;
    let mut ctor_seg: Option<&'t str> = None;
    let mut open_paren: Option<usize> = None;

    // Bounded: walks full `a::b::Type::<T>::ctor::<U>(...)` paths cleanly, including lowercase
    // module path segments like `blaze_own::cap::Vec::new()`.
    while at < limit && toks[at].kind == TokenKind::Ident {
        let seg = tok_str(text, toks[at]);
        at += 1;
        // Skip optional turbofish `::<...>` after this segment.
        let mut after_seg = at;
        if after_seg + 2 < limit
            && is_double_colon(toks, after_seg)
            && toks[after_seg + 2].kind == TokenKind::Lt
        {
            after_seg = skip_angle_group(toks, after_seg + 2, limit);
        }
        // If directly followed by `(`, `seg` is the constructor/function name and `prev_seg` is
        // the owning type (e.g. `Vec` in `blaze_own::cap::Vec::new()`).
        if after_seg < limit && toks[after_seg].kind == TokenKind::OpenParen {
            type_seg = prev_seg;
            ctor_seg = Some(seg);
            open_paren = Some(after_seg);
            break;
        }
        prev_seg = Some(seg);
        type_seg = Some(seg);
        at = after_seg;
        if at + 1 < limit && is_double_colon(toks, at) {
            at += 2;
        } else {
            break;
        }
    }

    let kind = type_seg.map_or(LocalKind::Other, |ty| named_kind(ty, toks[at - 1].start));
    (kind, type_seg, ctor_seg, open_paren)
}

// ---------------------------------------------------------------------------
// Check 1 & 2 helpers: loop headers, bump pushes, quadratic operations
// ---------------------------------------------------------------------------

/// Parses a `for <pat> in <iter> {` header. Returns `(last_header_tok, is_small_const)`.
fn analyze_for_header(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    for_idx: usize,
    body_close: usize,
    config: ComplexityConfig,
    locals: &Locals<'_>,
) -> Option<(usize, bool)> {
    let mut k = for_idx + 1;
    let mut in_idx: Option<usize> = None;
    let mut brace_idx: Option<usize> = None;
    // Bounded: scans tokens from `for` to the loop body `{`.
    while k < body_close {
        let tok = *toks.get(k)?;
        let kind = tok.kind;
        if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket) {
            k = match_delim(match_pos, k)?;
        } else if matches!(kind, TokenKind::Semi | TokenKind::CloseBrace)
            || is_ident(text, tok, "for") && !toks.get(k + 1).is_some_and(|t| t.kind == TokenKind::Lt)
        {
            return None;
        } else if in_idx.is_none() && is_ident(text, tok, "in") {
            in_idx = Some(k);
        } else if let Some(close) = comptime_block(text, toks, match_pos, k) {
            k = close;
        } else if kind == TokenKind::OpenBrace {
            if k.checked_sub(1).and_then(|at| toks.get(at)).is_some_and(|&t| is_ident(text, t, "match")) {
                k = match_delim(match_pos, k)?;
            } else {
                brace_idx = Some(k);
                break;
            }
        }
        k += 1;
    }
    let in_at = in_idx?;
    let brace_at = brace_idx?;
    let iter_start = in_at + 1;
    let iter_end = brace_at;
    // Reflection unrolls one copy per field. Calls in each copy still execute,
    // including any work repeated by an enclosing runtime loop.
    let is_small_const = for_idx.checked_sub(1).and_then(|at| toks.get(at))
        .is_some_and(|&t| is_ident(text, t, "inline"))
        || is_small_const_iter(text, toks, match_pos, iter_start, iter_end, config, locals);
    Some((brace_at.saturating_sub(1), is_small_const))
}

/// True when the `for` iterator expression is a small constant range (`0..32`, `0u8..=28u8`,
/// `(0..8).rev()`) or small inline array literal (`[a, b, c]`) with trip count
/// `<= config.small_const_loop_bound`.
fn is_small_const_iter(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    mut start: usize,
    mut end: usize,
    config: ComplexityConfig,
    locals: &Locals<'_>,
) -> bool {
    // Walk the chain once. Only trust take/zip after reaching an iterator
    // constructor, so unrelated methods with those names cannot hide a scan.
    let mut pending_cap = None;
    while start < end {
        if toks[start].kind == TokenKind::OpenParen && match_delim(match_pos, start) == Some(end - 1) {
            start += 1;
            end -= 1;
        } else if end >= start + 4 && toks[end - 4].kind == TokenKind::Dot
            && toks[end - 2].kind == TokenKind::OpenParen
            && toks[end - 1].kind == TokenKind::CloseParen
        {
            let method = tok_str(text, toks[end - 3]);
            if matches!(method, "iter" | "iter_mut" | "into_iter") {
                if pending_cap == Some(true) {
                    return true;
                }
                pending_cap = None;
            } else if !matches!(method, "rev" | "copied" | "cloned" | "enumerate") {
                break;
            }
            end -= 4;
        } else if end >= start + 5 && toks[end - 1].kind == TokenKind::CloseParen {
            let Some(open) = match_delim(match_pos, end - 1) else { break };
            if open < start + 3 || toks[open - 2].kind != TokenKind::Dot {
                break;
            }
            let adapter = tok_str(text, toks[open - 1]);
            if !matches!(adapter, "take" | "zip") {
                break;
            }
            // Both adapters cap the left input. A dynamic take count (or
            // unbounded zip partner) cannot enlarge a fixed-size receiver.
            let mut arg = &toks[open + 1..end - 1];
            if arg.last().is_some_and(|t| t.kind == TokenKind::Comma) {
                arg = &arg[..arg.len() - 1];
            }
            if arg.is_empty() {
                break;
            }
            if adapter == "zip" && arg[0].kind == TokenKind::And {
                arg = &arg[1..];
                if arg.first().is_some_and(|t| is_ident(text, *t, "mut")) {
                    arg = &arg[1..];
                }
            }
            let bounded_arg = if let [value] = arg {
                if adapter == "take" {
                    small_count(text, *value, config.small_const_loop_bound, locals)
                } else {
                    value.kind == TokenKind::Ident && locals.lookup(tok_str(text, *value))
                        .is_some_and(|idx| sequence_kind(text, toks, locals.stack[idx].kind, locals) == LocalKind::Bounded)
                }
            } else {
                false
            };
            pending_cap = Some(bounded_arg || pending_cap == Some(true));
            end = open - 2;
        } else {
            break;
        }
    }
    if pending_cap.is_some() || start >= end {
        return false;
    }
    let mut arr_start = if toks[start].kind == TokenKind::And { start + 1 } else { start };
    if arr_start < end && is_ident(text, toks[arr_start], "mut") {
        arr_start += 1;
    }
    if arr_start + 1 == end && toks[arr_start].kind == TokenKind::Ident {
        return locals.lookup(tok_str(text, toks[arr_start]))
            .is_some_and(|idx| sequence_kind(text, toks, locals.stack[idx].kind, locals) == LocalKind::Bounded);
    }
    if arr_start < end && toks[arr_start].kind == TokenKind::OpenBracket
        && match_delim(match_pos, arr_start) == Some(end - 1)
    {
        return small_array(text, toks, match_pos, arr_start, end - 1, config.small_const_loop_bound);
    }
    let range_end = end;
    // Match `<int> . . <int>` (4 tokens) or `<int> . . = <int>` (5 tokens).
    if range_end == start + 4
        && toks[start + 1].kind == TokenKind::Dot
        && toks[start + 2].kind == TokenKind::Dot
        && toks[start + 1].end == toks[start + 2].start
    {
        if let (Some(lo), Some(hi)) = (
            uint_token(text, toks[start]),
            uint_token(text, toks[start + 3]),
        ) {
            return hi.saturating_sub(lo) <= config.small_const_loop_bound;
        }
        return is_zero_int_tok(text, toks[start])
            && small_count(text, toks[start + 3], config.small_const_loop_bound, locals);
    }
    if range_end == start + 5
        && toks[start + 1].kind == TokenKind::Dot
        && toks[start + 2].kind == TokenKind::Dot
        && toks[start + 3].kind == TokenKind::Eq
        && toks[start + 1].end == toks[start + 2].start
        && toks[start + 2].end == toks[start + 3].start
    {
        if let (Some(lo), Some(hi)) = (
            uint_token(text, toks[start]),
            uint_token(text, toks[start + 4]),
        ) {
            // Compare the distance directly. A full inclusive u64 range has 2^64 trips.
            return hi < lo || hi - lo < config.small_const_loop_bound;
        }
    }

    false
}

fn block_after(toks: &[Tok], match_pos: &[u32], mut at: usize, limit: usize) -> Option<usize> {
    while at < limit {
        let kind = toks[at].kind;
        if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket) {
            at = match_delim(match_pos, at)?;
        } else if kind == TokenKind::OpenBrace {
            return Some(at);
        } else if matches!(kind, TokenKind::CloseBrace | TokenKind::Semi) {
            return None;
        }
        at += 1;
    }
    None
}

// Only a direct exit in this block makes its work one-shot. A scan in
// `if xs.contains(x) { break; }` is still on the loop's repeating path.
fn exits_iteration(
    text: &str, toks: &[Tok], match_pos: &[u32], continues: &[usize], open: usize,
) -> bool {
    let Some(end) = match_delim(match_pos, open) else { return false };
    let mut at = open + 1;
    while at < end {
        let kind = toks[at].kind;
        if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            let Some(close) = match_delim(match_pos, at) else { return false };
            at = close;
        } else if kind == TokenKind::Ident && matches!(tok_str(text, toks[at]), "break" | "return")
            && (at == open + 1 || matches!(toks[at - 1].kind, TokenKind::Semi | TokenKind::CloseBrace))
        {
            // An earlier continue can bypass the exit on a repeating path.
            let first = continues.partition_point(|&pos| pos <= open);
            return !continues.get(first).is_some_and(|&pos| pos < at);
        }
        at += 1;
    }
    false
}

fn direct_local(text: &str, toks: &[Tok], dot: usize, locals: &Locals<'_>) -> Option<usize> {
    let receiver = dot.checked_sub(1)?;
    if toks[receiver].kind != TokenKind::Ident
        || (receiver > 0 && matches!(toks[receiver - 1].kind, TokenKind::Dot | TokenKind::Colon))
    {
        return None;
    }
    locals.lookup(tok_str(text, toks[receiver]))
}

fn handle_method_call(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    small_bound: u64,
    method_idx: usize,
    body_open: usize,
    brace_depth: u32,
    non_const_loop_depth: u32,
    item: FnItem<'_>,
    locals: &mut Locals<'_>,
    loops: &[LoopFrame],
    exit_depth: Option<u32>,
    ambient: Option<u32>,
    reservations: &mut Vec<(u32, usize)>,
    loop_pushes: &mut PushPaths,
    out: &mut Vec<ComplexityFinding>,
) using alloc: Alloc<'_> {
    let method = tok_str(text, toks[method_idx]);
    let reserve = matches!(method, "reserve" | "reserve_exact" | "try_reserve" | "try_reserve_exact" | "reserve_in");
    let shift_insert = matches!(method, "insert_shift" | "try_insert_shift"
        | "insert_slice_shift" | "try_insert_slice_shift");
    let growth = shift_insert || matches!(method, "push" | "try_push" | "push_in" | "extend"
        | "extend_from_slice" | "try_extend_from_slice" | "extend_from_iter" | "try_extend_from_iter"
        | "append" | "insert");
    let shift = shift_insert || matches!(method, "remove_shift" | "scan_for");
    let position = matches!(method, "position" | "rposition");
    let search = position || matches!(method, "find" | "any");
    let quadratic = shift || search || matches!(method, "insert" | "remove" | "contains");
    if !reserve && !growth && !quadratic {
        return;
    }
    let mut open = method_idx + 1;
    let body_close = item.body_close.widen_to::<usize>();
    if open + 2 < body_close && is_double_colon(toks, open) && toks[open + 2].kind == TokenKind::Lt {
        open = skip_angle_group(toks, open + 2, body_close);
    }
    if open >= body_close || toks[open].kind != TokenKind::OpenParen {
        return;
    }
    let Some(close) = match_delim(match_pos, open) else { return };
    // `x |> v.push()` supplies the sole argument just as `v.push(x)` does.
    let piped_receiver = method_idx.checked_sub(4).is_some_and(|at| is_pipe(toks, at));
    if open + 1 == close && !piped_receiver {
        return;
    }
    let dot = method_idx - 1;
    if reserve {
        if let Some(idx) = direct_local(text, toks, dot, locals) {
            let first = find_top_level_comma(toks, match_pos, open + 1, close);
            let zero = if piped_receiver && open + 1 == close {
                method_idx.checked_sub(5).and_then(|at| toks.get(at)).is_some_and(|&t| is_zero_int_tok(text, t))
            } else {
                is_single_zero_arg(text, toks, open + 1, first)
            };
            if let Some(local) = locals.stack.get_mut(idx).filter(|v| v.reserved_at.is_none() && !zero) {
                local.reserved_at = Some(brace_depth);
                reservations.push((brace_depth, idx));
            }
        }
        return;
    }
    if non_const_loop_depth == 0 {
        return;
    }
    let Some(frame) = loops.last().and_then(|top| top.repeating).and_then(|idx| loops.get(idx)) else { return };
    if exit_depth.is_some_and(|depth| depth >= frame.body_brace_depth) && non_const_loop_depth == 1 {
        return;
    }
    // Insertions may both grow a vector and shift its existing elements.
    let receiver = if growth { direct_local(text, toks, dot, locals) } else { None };
    if let Some(lv) = receiver.map(|idx| locals.stack[idx]).filter(|lv| {
        lv.decl_tok < frame.body_open
            && !lv.reserved_at.is_some_and(|depth| depth < frame.body_brace_depth)
    }) {
        let group = match lv.growth {
            Growth::Unknown => None,
            Growth::Explicit(group) => Some(group),
            Growth::Ambient => ambient,
        };
        if let Some(group) = group.filter(|_| item.suppress_mask & SUPPRESS_INTERLEAVED == 0) {
            loop_pushes.record(group, lv.decl_tok);
        }
    }
    if !quadratic || item.suppress_mask & SUPPRESS_QUADRATIC != 0 {
        return;
    }
    // These APIs explicitly promise a shift or scan, even on a field receiver.
    if shift {
        if direct_local(text, toks, dot, locals).is_some_and(|idx| {
            sequence_kind(text, toks, locals.stack[idx].kind, locals) == LocalKind::Bounded
        }) {
            return;
        }
        out.push(ComplexityFinding {
            kind: ComplexityLintKind::QuadraticLoopOp,
            range: Span::new(toks[method_idx].start, toks[close].end),
            fn_name: item.name_span,
            observed: non_const_loop_depth,
            limit: 0,
        });
        return;
    }
    let root = if search {
        let Some(root) = preceding_iter_chain_dot(text, toks, match_pos, dot, position) else { return };
        root
    } else {
        dot
    };
    if root <= body_open {
        return;
    }
    // Require evidence of a linear receiver. Unknown fields, method results
    // and destructured bindings have no type information in this token pass.
    let mut base = root;
    let mut literal = false;
    if root >= body_open + 5 && toks[root - 1].kind == TokenKind::CloseParen
        && toks[root - 2].kind == TokenKind::OpenParen
        && matches!(tok_str(text, toks[root - 3]), "as_slice" | "as_mut_slice")
        && toks[root - 4].kind == TokenKind::Dot
    {
        base -= 4;
    } else if toks[root - 1].kind == TokenKind::CloseBracket {
        let Some(left) = match_delim(match_pos, root - 1) else { return };
        if left > body_open && toks[left - 1].kind == TokenKind::Ident
            && !matches!(tok_str(text, toks[left - 1]), "if" | "return" | "match" | "while")
        {
            // A prefix has at most the upper endpoint's length. An open
            // suffix, an inclusive endpoint or arithmetic needs more proof.
            if root == left + 5 && toks[left + 1].kind == TokenKind::Dot
                && toks[left + 2].kind == TokenKind::Dot
                && small_count(text, toks[left + 3], small_bound, locals)
            {
                return;
            }
            if !toks[left + 1..root - 1].windows(2)
                .any(|p| p[0].kind == TokenKind::Dot && p[1].kind == TokenKind::Dot)
            {
                return;
            }
            base = left;
        } else {
            if left <= body_open || matches!(toks[left - 1].kind, TokenKind::CloseParen | TokenKind::CloseBracket)
                || receiver_is_small_array(text, toks, match_pos, root, small_bound)
            {
                return;
            }
            literal = true;
        }
    }
    let kind = if literal {
        LocalKind::LinearSeq
    } else {
        let Some(idx) = receiver.or_else(|| direct_local(text, toks, base, locals)) else { return };
        if locals.stack[idx].decl_tok >= frame.body_open {
            return;
        }
        // The RHS in `if v.len() >= LIMIT || v.iter().any(...)` runs
        // only for a short vector. Require adjacency and the same binding:
        // no intervening expression can have grown the collection.
        if base >= 12 && is_ident(text, toks[base - 12], "if")
            && len_call(text, &toks[base - 11..base - 6])
            && toks[base - 6].kind == TokenKind::Gt && toks[base - 5].kind == TokenKind::Eq
            && small_count(text, toks[base - 4], small_bound, locals)
            && toks[base - 3].kind == TokenKind::Or && toks[base - 2].kind == TokenKind::Or
            && tok_str(text, toks[base - 11]) == tok_str(text, toks[base - 1])
        {
            return;
        }
        sequence_kind(text, toks, locals.stack[idx].kind, locals)
    };
    if matches!(method, "insert" | "remove") {
        if !matches!(kind, LocalKind::LinearSeq | LocalKind::String) {
            return;
        }
        let first = find_top_level_comma(toks, match_pos, open + 1, close);
        if !is_single_zero_arg(text, toks, open + 1, first)
            || (method == "insert" && first + 1 >= close)
            || (method == "remove" && first + 1 < close)
        {
            return;
        }
    } else if !matches!(kind, LocalKind::LinearSeq | LocalKind::Deque) {
        return;
    }
    let start = if position { method_idx } else { root + 1 };
    out.push(ComplexityFinding {
        kind: ComplexityLintKind::QuadraticLoopOp,
        range: Span::new(toks[start].start, toks[close].end),
        fn_name: item.name_span,
        observed: non_const_loop_depth,
        limit: 0,
    });
}

// Each allocator maps to all reachable receiver declarations. Keep their
// reverse order too: crossing a loop boundary retires only declarations
// inside the parent. A receiver pair is retired or reported at most once.
struct PushPaths {
    groups: BTreeMap<u32, BTreeSet<usize>>,
    declarations: BTreeSet<(usize, u32)>,
    interleaved: BTreeSet<u32>,
}

#[derive(Clone, Copy)]
enum Join {
    Sequence,
    Alternatives,
}

impl PushPaths {
    fn new() -> Self {
        Self { groups: BTreeMap::new(), declarations: BTreeSet::new(), interleaved: BTreeSet::new() }
    }

    fn record(&mut self, group: u32, var: usize) using alloc: Alloc<'_> {
        if let Some(vars) = self.groups.get_mut(&group) {
            let _was_new = vars.insert(var);
            if vars.len() > 1 {
                let _was_new = self.interleaved.insert(group);
            }
        } else {
            let mut vars = BTreeSet::new();
            let _was_new = vars.insert(var);
            let _previous = self.groups.insert(group, vars);
        }
        let _was_new = self.declarations.insert((var, group));
    }

    // Both joins commute. Fold the smaller set of (declaration, allocator)
    // pairs into the larger to bound total moves by O(pushes log pushes).
    fn merge(&mut self, mut other: Self, join: Join) using alloc: Alloc<'_> {
        if self.declarations.len() < other.declarations.len() {
            core::mem::swap(self, &mut other);
        }
        for &pair in other.declarations.iter() {
            let _was_new = self.declarations.insert(pair);
        }
        for &group in other.interleaved.iter() {
            let _was_new = self.interleaved.insert(group);
        }
        while let Some((group, incoming)) = other.groups.pop_last() {
            if let Some(vars) = self.groups.get_mut(&group) {
                for &var in incoming.iter() {
                    let _was_new = vars.insert(var);
                }
                incoming.free();
                // Both sides contain this group. In sequence, two possible
                // receivers suffice to choose different ones across the join.
                if matches!(join, Join::Sequence) && vars.len() > 1 {
                    let _was_new = self.interleaved.insert(group);
                }
            } else {
                let _previous = self.groups.insert(group, incoming);
            }
        }
        other.free();
    }

    fn retire(&mut self, parent_open: usize) using alloc: Alloc<'_> {
        while let Some(&(var, group)) = self.declarations.last() {
            if var < parent_open {
                break;
            }
            let _ = self.declarations.pop_last();
            if let Some(vars) = self.groups.get_mut(&group) {
                let _removed = vars.remove(&var);
                if vars.is_empty() {
                    if let Some(empty) = self.groups.remove(&group) {
                        empty.free();
                    }
                }
            }
        }
    }

    fn free(mut self) using alloc: Alloc<'_> {
        while let Some((_, vars)) = self.groups.pop_last() {
            vars.free();
        }
        self.groups.free();
        self.declarations.free();
        self.interleaved.free();
    }
}

struct Fork {
    before: PushPaths,
    arms: PushPaths,
    split: Option<usize>,
    end: usize,
}

// For each suffix, index the next block's close and its whole else-chain
// join. Delimiter jumps skip parenthesized and bracketed conditions.
fn index_branch_ends(
    text: &str, toks: &[Tok], match_pos: &[u32], ends: &mut Vec<(usize, usize)>,
) using alloc: Alloc<'_> {
    let end = toks.len();
    ends.resize(end + 1, (0, 0));
    for i in (0..end).rev() {
        let following = ends[i + 1];
        let pair = if toks[i].kind == TokenKind::OpenBrace {
            if let Some(close) = match_delim(match_pos, i).filter(|&at| i < at && at < end) {
                let join = if close + 1 < end && is_ident(text, toks[close + 1], "else") {
                    ends[close + 2].1.max(close)
                } else {
                    close
                };
                (close, join)
            } else {
                (0, 0)
            }
        } else if matches!(toks[i].kind, TokenKind::OpenParen | TokenKind::OpenBracket) {
            match match_delim(match_pos, i).filter(|&at| i < at && at < end) {
                Some(close) => ends[close + 1],
                None => (0, 0),
            }
        } else if matches!(toks[i].kind, TokenKind::CloseBrace | TokenKind::Semi) {
            (0, 0)
        } else {
            following
        };
        ends[i] = pair;
    }
}

// Process branch events in the same source walk as pushes. Each repeating
// loop owns its own paths until close, then folds the unreported remainder
// into its parent at that exact point in the parent's branch.
struct PushWalk {
    seen: PushPaths,
    forks: Vec<Fork>,
    outer: Vec<(PushPaths, usize)>,
}

impl PushWalk {
    fn new() -> Self {
        Self { seen: PushPaths::new(), forks: Vec::new(), outer: Vec::new() }
    }

    fn enter(&mut self) using alloc: Alloc<'_> {
        let before = core::mem::replace(&mut self.seen, PushPaths::new());
        self.outer.push((before, self.forks.len()));
    }

    fn token(
        &mut self,
        text: &str,
        toks: &[Tok],
        match_pos: &[u32],
        i: usize,
        ends: &mut Vec<(usize, usize)>,
    ) using alloc: Alloc<'_> {
        let is_match = is_ident(text, toks[i], "match");
        let has_else = toks[i].kind == TokenKind::OpenBrace
            && match_delim(match_pos, i).and_then(|close| toks.get(close + 1))
                .is_some_and(|&next| is_ident(text, next, "else"));
        if is_match || has_else {
            if ends.is_empty() {
                index_branch_ends(text, toks, match_pos, ends);
            }
            let (close, join) = ends[i];
            let split = if has_else && join > close {
                Some((Some(close), join))
            } else if is_match && close > i {
                Some((None, close))
            } else {
                None
            };
            if let Some((split, end)) = split {
                let before = core::mem::replace(&mut self.seen, PushPaths::new());
                self.forks.push(Fork { before, arms: PushPaths::new(), split, end });
            }
        }
        let floor = self.outer.last().map_or(0, |entry| entry.1);
        if self.forks.len() <= floor {
            return;
        }
        if let Some(fork) = self.forks.last_mut() {
            let arrow = toks[i].kind == TokenKind::Eq
                && toks.get(i + 1).is_some_and(|t| t.kind == TokenKind::Gt);
            if fork.split == Some(i) || (fork.split.is_none() && arrow) {
                let arm = core::mem::replace(&mut self.seen, PushPaths::new());
                fork.arms.merge(arm, Join::Alternatives);
            }
        }
        while self.forks.len() > floor && self.forks.last().is_some_and(|fork| fork.end == i) {
            if let Some(fork) = self.forks.pop() {
                self.seen.merge(fork.arms, Join::Alternatives);
                self.seen.merge(fork.before, Join::Sequence);
            }
        }
    }

    fn leave(
        &mut self,
        frame: LoopFrame,
        parent: Option<usize>,
        item: FnItem<'_>,
        out: &mut Vec<ComplexityFinding>,
    ) using alloc: Alloc<'_> {
        let Some((before, floor)) = self.outer.pop() else { return };
        // Malformed, overlapping delimiters cannot prove mutual exclusion.
        while self.forks.len() > floor {
            if let Some(fork) = self.forks.pop() {
                self.seen.merge(fork.arms, Join::Sequence);
                self.seen.merge(fork.before, Join::Sequence);
            }
        }
        let mut child = core::mem::replace(&mut self.seen, before);
        while let Some(group) = child.interleaved.pop_first() {
            if let Some(vars) = child.groups.remove(&group) {
                out.push(ComplexityFinding {
                    kind: ComplexityLintKind::InterleavedBumpVecPush,
                    range: frame.header_span,
                    fn_name: item.name_span,
                    observed: u32::try_from(vars.len()).unwrap_or(u32::MAX),
                    limit: 1,
                });
                for &var in vars.iter() {
                    let _removed = child.declarations.remove(&(var, group));
                }
                vars.free();
            }
        }
        if let Some(open) = parent {
            child.retire(open);
            self.seen.merge(child, Join::Sequence);
        } else {
            child.free();
        }
    }

    fn free(mut self) using alloc: Alloc<'_> {
        while let Some((paths, _)) = self.outer.pop() {
            paths.free();
        }
        while let Some(fork) = self.forks.pop() {
            fork.before.free();
            fork.arms.free();
        }
        self.outer.free();
        self.forks.free();
        self.seen.free();
    }
}

// ---------------------------------------------------------------------------
// Check 3 helper: callee complexity verification
// ---------------------------------------------------------------------------

enum CallOwner<'t> {
    Exact(Owner<'t>),
    Qualified(&'t str),
}

/// Resolve `Type::<T>`, `<Type<T>>` and `<T as Trait>` before `::method`.
fn qualifier<'t>(
    text: &'t str,
    toks: &[Tok],
    match_pos: &[u32],
    mut at: usize,
    body_open: usize,
    caller: Owner<'t>,
) -> Option<CallOwner<'t>> {
    let path = |name: &'t str| match name {
        "Self" => CallOwner::Exact(caller),
        "self" | "super" | "crate" => CallOwner::Exact(Owner::Free),
        _ => CallOwner::Qualified(name),
    };
    if toks[at].kind == TokenKind::Gt {
        let end = at;
        let mut trait_start = None;
        let open = crate::index(toks.get(at)?.angle);
        if open <= body_open || open >= at {
            return None;
        }
        // Skip nested groups by link. Only a top-level `as` names the trait.
        while at > open + 1 {
            at -= 1;
            let tok = *toks.get(at)?;
            let kind = tok.kind;
            if is_ident(text, tok, "as") {
                trait_start = Some(at + 1);
            } else if kind == TokenKind::Gt && !compound_gt(toks, at) {
                let inner = crate::index(tok.angle);
                if inner <= open || inner >= at {
                    return None;
                }
                at = inner;
            } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
                at = match_delim(match_pos, at)?;
            } else if kind == TokenKind::Semi {
                return None;
            }
        }
        at = open;
        if at < 3 || !is_double_colon(toks, at - 2) {
            if let Some(start) = trait_start {
                let trait_name = last_path_segment_at(text, toks, start, end)?;
                let ty = last_path_segment_at(text, toks, at + 1, start - 1);
                return Some(match ty {
                    Some(ty) => {
                        let ty = if ty == "Self" {
                            match caller {
                                Owner::Method(name) => name,
                                Owner::Free | Owner::Module(_) | Owner::TraitImpl { .. } | Owner::AnyMethod => ty,
                            }
                        } else {
                            ty
                        };
                        CallOwner::Exact(Owner::TraitImpl { ty, trait_name })
                    }
                    None => CallOwner::Qualified(trait_name),
                });
            }
            return last_path_segment_at(text, toks, at + 1, end).map(path);
        }
        at -= 3;
    }
    Some(path(tok_str(text, toks[at])))
}

fn lookup_callee_complexity(
    callees: &[CalleeEntry<'_>],
    name: &str,
    owner: CallOwner<'_>,
) -> Option<ComplexityClass> {
    // Both CAS maintenance entry points map the full store, even in parallel.
    if matches!(name, "map_all_for_maintenance" | "map_all_par_for_maintenance") {
        return Some(ComplexityClass::ON);
    }
    // All keys, including the conservative maximum for unknown dot receivers,
    // have a single lower bound. Free functions never match dot calls.
    let exact = |owner| {
        let key = (name, owner);
        let idx = callees.partition_point(|e| (e.name, e.owner) < key);
        let entry = callees.get(idx)?;
        ((entry.name, entry.owner) == key).then_some(entry.class)
    };
    match owner {
        CallOwner::Exact(key @ Owner::TraitImpl { trait_name, .. }) => {
            exact(key).or_else(|| exact(Owner::Method(trait_name)))
        }
        CallOwner::Exact(owner) => exact(owner),
        CallOwner::Qualified(path) => exact(Owner::Method(path)).or_else(|| exact(Owner::Module(path))),
    }
}

// A bare path stage is a call too. Only walk backwards from the end of
// a path, so even a long sequence of `::` segments is traversed once.
fn bare_pipe_stage(toks: &[Tok], mut start: usize, after: usize) -> bool {
    if !is_pipe(toks, after) && !toks.get(after).is_some_and(|t| matches!(t.kind,
        TokenKind::Semi | TokenKind::Comma | TokenKind::CloseParen | TokenKind::CloseBrace
        | TokenKind::CloseBracket | TokenKind::OpenBrace))
    {
        return false;
    }
    while let Some(prev) = start.checked_sub(3) {
        if !is_double_colon(toks, prev + 1) || !toks.get(prev).is_some_and(|t| t.kind == TokenKind::Ident) {
            break;
        }
        start = prev;
    }
    start.checked_sub(2).is_some_and(|at| is_pipe(toks, at))
}

fn check_callee_complexity(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    proof_lines: &[u32],
    callees: &[CalleeEntry<'_>],
    ident_idx: usize,
    body_open: usize,
    effective_loop_depth: u32,
    declared: ComplexityClass,
    item: FnItem<'_>,
    out: &mut Vec<ComplexityFinding>,
) using alloc: Alloc<'_> {
    let tok = toks[ident_idx];
    let name = tok_str(text, tok);
    // Reject keywords and macro invocations.
    if matches!(
        name,
        "if" | "while" | "for" | "match" | "loop" | "return" | "let" | "in" | "fn" | "struct" | "enum"
    ) {
        return;
    }
    // Verify this identifier is actually called (`ident(...)` or `ident::<...>(...)`).
    let mut paren_idx = ident_idx + 1;
    let body_close = item.body_close.widen_to::<usize>();
    if paren_idx + 2 < body_close
        && is_double_colon(toks, paren_idx)
        && toks[paren_idx + 2].kind == TokenKind::Lt
    {
        let Some(after) = after_angles(toks, paren_idx + 2, body_close) else { return };
        paren_idx = after;
    }
    // Reject `fn name(` declaration headers just in case.
    if ident_idx > body_open && is_ident(text, toks[ident_idx - 1], "fn") {
        return;
    }
    let end = if toks.get(paren_idx).is_some_and(|t| t.kind == TokenKind::OpenParen) {
        match match_delim(match_pos, paren_idx).and_then(|k| toks.get(k)) {
            Some(close) => close.end,
            None => return,
        }
    } else if bare_pipe_stage(toks, ident_idx, paren_idx) {
        paren_idx.checked_sub(1).and_then(|at| toks.get(at)).map_or(tok.end, |last| last.end)
    } else {
        return;
    };

    let fn_name = item.name_span;
    let owner = if ident_idx >= 3 && is_double_colon(toks, ident_idx - 2) {
        let Some(owner) = qualifier(text, toks, match_pos, ident_idx - 3, body_open, item.owner)
        else { return };
        owner
    } else if ident_idx >= 2 && toks[ident_idx - 1].kind == TokenKind::Dot {
        if is_ident(text, toks[ident_idx - 2], "self") {
            CallOwner::Exact(item.owner)
        } else {
            CallOwner::Exact(Owner::AnyMethod)
        }
    } else {
        CallOwner::Exact(Owner::Free)
    };
    let Some(callee_class) = lookup_callee_complexity(callees, name, owner) else {
        return;
    };

    // Rule A: caller cannot call a callee whose declared complexity strictly exceeds caller's
    // (e.g. `O(1)` calling `O(N)` or `map_all_for_maintenance`, or `O(N)` calling `O(N log N)`).
    if callee_class > declared {
        out.push(ComplexityFinding {
            kind: ComplexityLintKind::MaxComplexityCall,
            range: Span::new(tok.start, end),
            fn_name,
            observed: callee_class.rank(),
            limit: declared.rank(),
        });
        return;
    }

    // Rule B: calling an `O(N)` / `O(N log N)` callee inside a non-constant unproved loop makes
    // the caller at least `O(N²)`, violating `O(N)` / `O(N log N)` unless proved on the call line.
    if effective_loop_depth >= 1
        && callee_class >= ComplexityClass::ON
        && !tok.proof_before
        && !has_proof_on_line(proof_lines, tok.line)
    {
        out.push(ComplexityFinding {
            kind: ComplexityLintKind::MaxComplexityCall,
            range: Span::new(tok.start, end),
            fn_name,
            observed: callee_class.rank().saturating_add(effective_loop_depth),
            limit: declared.rank(),
        });
    }
}

// ---------------------------------------------------------------------------
// Unit tests: positive & negative fixtures for all 3 checks + engine/policy
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use bstd::int::Int as _;

    use super::{
        ComplexityClass, ComplexityConfig, ComplexityFinding, ComplexityLintKind,
        analyze_complexity, analyze_complexity_with, is_core_compiler_crate_path,
        parse_max_complexity_attr, text_slice,
    };
    use crate::rules::tests::Rows;
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Span, Step, TestBits, Unit, lint, show_message};

    fn run(src: &str) -> Rows<ComplexityFinding> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let found = analyze_complexity(src);
            let out = Rows::from_iter(found.iter().copied());
            found.free();
            out
        }
    }

    #[test]
    fn runtime_complexity_excludes_comptime_and_preserves_unrolled_work() {
        let nested = run("comptime fn make() -> type {
            fn inner(xs: &[u8]) -> Ty<{1}> { for x in xs { xs.contains(x); } }
            T
        }");
        assert_eq!(nested.len(), 1, "{nested:?}");
        let src = "
            #[blaze::reflect] struct Input { field: u8 }
            #[blaze::max_complexity(O(1))]
            pub comptime fn shape(xs: &[u8]) -> type {
                for x in xs { xs.contains(x); }
                Input
            }
            #[blaze::max_complexity(O(N))]
            fn runtime(xs: &[u8]) -> usize using alloc: Alloc<'_> {
                comptime { for x in xs { xs.contains(x); } }
                inline for f in fields_of::<Input>() { xs.contains(&0); }
                for x in xs.match { _ => xs } {
                    #[attr(xs.contains(x))] let y = x;
                    comptime { xs.contains(y); }
                    inline for f in fields_of::<Input>() { y |> xs.contains(); }
                }
                xs.len()
            }";
        let found = run(src);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found.first().is_some_and(|f| f.kind == ComplexityLintKind::QuadraticLoopOp
            && text_slice(src, f.fn_name) == "runtime" && text_slice(src, f.range) == "contains()"));
        let found = run("fn f(xs: &[u8]) {
            while next() |> match { Some(_) => true, None => false } { xs.contains(&0); }
        }");
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found.first().is_some_and(|f| f.kind == ComplexityLintKind::QuadraticLoopOp));
    }

    #[test]
    fn pipe_stages_respect_contracts_and_match_arm_exclusivity() {
        let calls = "
            #[blaze::max_complexity(O(N))] fn slow(x: usize) -> usize { x }
            mod helpers { #[blaze::max_complexity(O(N))] fn scan<T>(x: T) -> T { x } }
            #[blaze::max_complexity(O(1))] fn fast(x: usize) {
                let f = slow;
                let g = helpers::scan::<usize>;
                comptime { x |> slow; }
                x |> slow |> helpers::scan::<usize> |> slow(_);
            }";
        let found = run(calls);
        assert_eq!(found.len(), 3, "{found:?}");
        for (f, target) in found.iter().zip(["slow", "scan::<usize>", "slow(_)"]) {
            assert_eq!(f.kind, ComplexityLintKind::MaxComplexityCall);
            assert_eq!(text_slice(calls, f.range), target);
        }
        let pushes = "
            fn f(xs: &[u8]) using alloc: Bump<'_> {
                let mut a = Vec::new(); let mut b = Vec::new();
                for &x in xs { x.match { 0 => x |> a.push(), _ => x |> b.push() } }
                0 |> a.reserve();
                for &x in xs { x |> a.push(); x |> b.push(); }
            }";
        let found = run(pushes);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found.first().is_some_and(|f| f.kind == ComplexityLintKind::InterleavedBumpVecPush));
    }

    #[test]
    fn nested_and_incomplete_turbofish_do_not_hide_later_calls() {
        use core::fmt::Write as _;
        let mut src = blaze_own::FixedString::<32768>::new();
        assert!(src.write_str("#[blaze::max_complexity(O(1))] fn fast() { ").is_ok());
        for _ in 0..2048 {
            assert!(src.write_str("X::<").is_ok());
        }
        assert!(src.write_str("fn() -> usize").is_ok());
        for _ in 0..2048 {
            assert!(src.write_str(">").is_ok());
        }
        assert!(src.write_str("(); ").is_ok());
        for _ in 0..2048 {
            assert!(src.write_str("x::<").is_ok());
        }
        assert!(src.write_str("; x |> map_all_for_maintenance::<fn() -> usize>; }").is_ok());
        let found = run(src.as_str());
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found.first().is_some_and(|f| f.kind == ComplexityLintKind::MaxComplexityCall));
    }

    #[test]
    fn malformed_tokens_do_not_rewind_or_cross_function_boundaries() {
        for src in [
            "fn f() { macro_rules! x }",
            "fn f() { (macro_rules! x) }",
            "fn f() { let x: Vec in }",
            "fn f() { for in { .position(x); [].iter().find(x); } }",
            "fn f(xs: &[u8]) { loop { xs.contains::< } fn g<T>() {}",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
        for src in [
            "#[blaze::max_complexity] fn f() {}",
            "#[blaze::max_complexity(O(1)) extra] fn f() {}",
        ] {
            let found = run(src);
            assert_eq!(found.len(), 1, "{src}");
            assert_eq!(found[0].kind, ComplexityLintKind::MaxComplexityMalformed);
        }
    }

    #[test]
    fn signature_groups_do_not_hide_loops_or_leak_nested_bodies() {
        let src = "fn outer(xs: &[u8]) {
            fn inner(xs: &[u8]) using { alloc: Bump<'_> } -> usize / {block} {
                let mut a = Vec::new(); let mut b = Vec::new();
                for &x in xs { a.push(x); b.push(x); xs.contains(&x); }
                a.len()
            }
        }
        fn pure<const N: usize>(ys: &[u8]) -> bool using {} where const { N > 0 } {
            for y in ys { ys.contains(y); }
            false
        }
        fn named(zs: &[u8]) -> types::using {
            for z in zs { zs.contains(z); }
            result
        }
        fn contextual(zs: &[u8]) -> types::comptime {
            for z in zs { zs.contains(z); }
            result
        }";
        let found = run(src);
        assert_eq!(found.len(), 5, "{found:?}");
        assert_eq!(found[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        for (finding, owner) in found.iter().zip(["inner", "inner", "pure", "named", "contextual"]) {
            assert_eq!(text_slice(src, finding.fn_name), owner);
        }
    }

    #[test]
    fn growing_insertions_are_also_checked_for_shifts() {
        let src = "fn f(xs: &[u32]) using alloc: Bump<'_> {
            let mut a = Vec::new(); let mut b = Vec::new();
            for &x in xs { a.extend_from_slice(xs); b.insert_shift(0, x); obj.rows.scan_for(x); }
        }";
        let found = run(src);
        assert_eq!(found.len(), 3, "{found:?}");
        assert_eq!(found[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        assert_eq!(text_slice(src, found[1].range), "insert_shift(0, x)");
        assert_eq!(text_slice(src, found[2].range), "scan_for(x)");
    }

    #[test]
    fn bounded_inner_break_and_conditional_shadow_do_not_hide_repeated_scans() {
        let src = "fn f(xs: &[u32], ys: &[u32; 65], zs: &[u32; N]) {
            let large = [0; 65];
            for x in xs {
                if let ys = sink { ys.contains(x); }
                for i in 0..2 { ys.contains(x); break; }
                zs.iter().find(pred);
                large.contains(x);
            }
        }";
        let found = run(src);
        assert_eq!(found.len(), 3, "{found:?}");
        assert!(found.iter().all(|f| f.kind == ComplexityLintKind::QuadraticLoopOp));
        assert!(Span::new(0, found[0].range.start).of(src).ends_with("0..2 { ys."));
    }

    // ---- 1. interleaved-bump-vec-push (insert_prologue_epilogue 4.2 GiB bug) ----

    #[test]
    fn interleaved_bump_vec_push_catches_insert_prologue_epilogue_bug() {
        let src = concat!(
            "fn insert_prologue_epilogue(old_insts: &[u32]) using alloc: Bump<'_> {\n",
            "    let mut new_insts = Vec::new();\n",
            "    let mut new_spans = Vec::new();\n",
            "    for &inst in old_insts {\n",
            "        new_insts.push(inst);\n",
            "        new_spans.push(inst + 1);\n",
            "    }\n",
            "}\n",
        );
        let findings = run(src);
        assert_eq!(findings.len(), 1, "expected 1 interleaved-bump-vec-push finding: {findings:?}");
        assert_eq!(findings[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        assert_eq!(findings[0].observed, 2);
        assert_eq!(findings[0].limit, 1);
        assert_eq!(text_slice(src, findings[0].fn_name), "insert_prologue_epilogue");
    }

    #[test]
    fn interleaved_bump_vec_push_catches_using_alloc_and_frame_alias() {
        let using_src = concat!(
            "fn emit_mir(insts: &[u32]) using alloc: Bump<'_> {\n",
            "    let mut a = Vec::new();\n",
            "    let mut b = Vec::new();\n",
            "    let mut c = Vec::new();\n",
            "    for &x in insts {\n",
            "        a.push(x);\n",
            "        b.push(x);\n",
            "        c.push(x);\n",
            "    }\n",
            "}\n",
        );
        let f1 = run(using_src);
        assert_eq!(f1.len(), 1, "{f1:?}");
        assert_eq!(f1[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        assert_eq!(f1[0].observed, 3);

        let alias_src = concat!(
            "fn emit_frame(insts: &[u32], frame: &Frame) {\n",
            "    let alloc = Alloc::of(frame);\n",
            "    let mut a = Vec::new();\n",
            "    let mut b = Vec::new();\n",
            "    for &x in insts {\n",
            "        with alloc = Alloc::of(frame) { a.push(x); }\n",
            "        with alloc = alloc { b.extend_from_iter([x]); }\n",
            "    }\n",
            "}\n",
        );
        let f2 = run(alias_src);
        assert_eq!(f2.len(), 1, "{f2:?}");
        assert_eq!(f2[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        assert_eq!(f2[0].observed, 2);

        // `with_capacity(0)` does NOT preallocate!
        let zero_cap_src = concat!(
            "fn zero_cap(insts: &[u32]) using alloc: Bump<'_> {\n",
            "    let mut a = blaze_own::cap::Vec::with_capacity(0);\n",
            "    let mut b = blaze_own::cap::Vec::<u32>::with_capacity(0usize);\n",
            "    for &x in insts {\n",
            "        if x > 0 { let mut tmp = Vec::new(); tmp.push(x); }\n",
            "        a.push(x);\n",
            "        b.push(x);\n",
            "    }\n",
            "}\n",
        );
        let f3 = run(zero_cap_src);
        assert_eq!(f3.len(), 1, "{f3:?}");
        assert_eq!(f3[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
    }

    #[test]
    fn interleaved_bump_vec_push_negative_cases() {
        // 1. Fixed `insert_prologue_epilogue`: both preallocated with `with_capacity`.
        let fixed = concat!(
            "fn insert_prologue_epilogue(old_insts: &[u32]) using alloc: Bump<'_> {\n",
            "    let mut new_insts = Vec::with_capacity(old_insts.len() + 16);\n",
            "    let mut new_spans = Vec::with_capacity(old_insts.len() + 16);\n",
            "    for &inst in old_insts {\n",
            "        new_insts.push(inst);\n",
            "        new_spans.push(inst + 1);\n",
            "    }\n",
            "}\n",
        );
        assert!(run(fixed).is_empty(), "preallocated vecs must pass");

        // 2. Dominating `.reserve(...)` before the loop.
        let reserved = concat!(
            "fn with_reserve(items: &[u32]) using alloc: Bump<'_> {\n",
            "    let mut a = Vec::new();\n",
            "    let mut b = Vec::new();\n",
            "    a.reserve(items.len());\n",
            "    b.reserve_exact(items.len());\n",
            "    for &x in items { a.push(x); b.push(x); }\n",
            "}\n",
        );
        assert!(run(reserved).is_empty(), "dominating reserve must pass");

        // 3. Only ONE un-preallocated vec grows (stays at bump tip and grows in place).
        let single_grow = concat!(
            "fn one_growing(items: &[u32]) using alloc: Bump<'_> {\n",
            "    let mut a = Vec::with_capacity(items.len());\n",
            "    let mut b = Vec::new();\n",
            "    for &x in items { a.push(x); b.push(x); }\n",
            "}\n",
        );
        assert!(run(single_grow).is_empty(), "single growing bump vec must pass");

        // 4. Two distinct bump arenas (`frame_a` and `frame_b`).
        let distinct_arenas = concat!(
            "fn two_arenas(items: &[u32], frame_a: &Frame, frame_b: &Frame) {\n",
            "    let mut a = Vec::new();\n",
            "    let mut b = Vec::new();\n",
            "    for &x in items {\n",
            "        with alloc = Alloc::of(frame_a) { a.push(x); }\n",
            "        with alloc = Alloc::of(frame_b) { b.push(x); }\n",
            "    }\n",
            "}\n",
        );
        assert!(run(distinct_arenas).is_empty(), "distinct arenas must pass");

        // 5. Non-bump `Heap` allocator.
        let heap_alloc = concat!(
            "fn on_heap(items: &[u32], heap: &Heap) {\n",
            "    let mut a = Vec::new();\n",
            "    let mut b = Vec::new();\n",
            "    with alloc = heap.alloc() { for &x in items { a.push(x); b.push(x); } }\n",
            "}\n",
        );
        assert!(run(heap_alloc).is_empty(), "Heap allocator must pass");
    }

    #[test]
    fn cap_vec_uses_the_allocator_in_scope_at_growth() {
        let src = "fn f(xs: &[u32], frame: &Frame) {
            let mut a = Vec::new();
            let mut b = Vec::<u32>::new();
            for &x in xs {
                with alloc = Alloc::of(frame) { a.push(x); b.push(x); }
            }
        }";
        let found = run(src);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        assert_eq!(found[0].observed, 2);

        // Alloc is erased. Both Heap and Bump can provide it.
        for clean in [
            "fn f(xs: &[u32]) using alloc: Alloc<'_> {
                let mut a = Vec::new(); let mut b = Vec::new();
                for &x in xs { a.push(x); b.push(x); }
            }",
            "fn f(xs: &[u32], alloc: Alloc<'_>) {
                let mut a = Vec::new(); let mut b = Vec::new();
                with alloc = alloc { for &x in xs { a.push(x); b.push(x); } }
            }",
            "fn f(xs: &[u32], frame: &Frame, heap: &Heap) {
                with alloc = Alloc::of(frame) {
                    let mut a = Vec::new(); let mut b = Vec::new();
                    for &x in xs {
                        a.push(x);
                        with alloc = heap.alloc() { b.push(x); }
                    }
                }
            }",
            "fn f(xs: &[u32], left: &Arena, right: &Arena) {
                let mut a = Vec::new(); let mut b = Vec::new();
                for &x in xs {
                    with alloc = left.alloc() { a.push(x); }
                    with alloc = right.alloc() { b.push(x); }
                }
            }",
            "fn f(xs: &[u32]) using alloc: Bump<'_> {
                let mut a = Vec::with_capacity(xs.len()); let mut b = Vec::new();
                for &x in xs { a.push(x); b.push(x); }
            }",
        ] {
            assert!(run(clean).is_empty(), "{clean}");
        }
    }

    #[test]
    fn frame_handles_keep_their_origin_and_reservations_are_scoped() {
        let src = "fn f(xs: &[u32]) {
            let frame = Frame::new(tag)?;
            let erased = blaze_own::Erased::new(&frame);
            let mut a = Vec::new();
            let mut b = Vec::new();
            with alloc = erased.handle() {
                if flag { a.reserve(xs.len()); }
                b.reserve(0);
                for &x in xs {
                    if flag { a.push(x); } else if other { b.push(x); }
                }
                for &x in xs { a.push(x); b.push(x); }
                a.reserve(xs.len());
                for &x in xs { a.push(x); b.push(x); }
            }
        }";
        let found = run(src);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        let after = found[0].range.end.widen_to::<usize>();
        assert!(src[after..].starts_with(" { a.push(x); b.push(x); }"));
    }

    #[test]
    fn inner_vector_does_not_persist_across_outer_iterations() {
        let src = "fn f(xs: &[u32], frame: &Frame) {
            with alloc = Alloc::of(frame) {
                let mut a = Vec::new();
                for &x in xs {
                    let mut local = Vec::new();
                    for &y in xs { local.push(y); }
                    a.push(x);
                }
            }
        }";
        assert!(run(src).is_empty());
    }

    #[test]
    fn nested_pushes_retire_locals_and_preserve_outer_branches() {
        let src = "fn f(xs: &[u32]) using alloc: Bump<'_> {
            let mut a = Vec::new(); let mut b = Vec::new(); let mut c = Vec::new();
            for &x in xs {
                if flag { for &y in xs { a.push(y); } } else { b.push(x); }
            }
            for &x in xs {
                let mut local = Vec::new();
                for &y in xs {
                    if flag { a.push(y); } else if other { b.push(y); } else { local.push(y); }
                }
                c.push(x);
            }
            for &x in xs {
                for &y in xs { a.push(y); b.push(y); }
                c.push(x);
            }
        }";
        let found = run(src);
        assert_eq!(found.len(), 2, "{found:?}");
        assert_eq!(found[0].observed, 3);
        assert_eq!(found[1].observed, 2);
    }

    #[test]
    fn joins_preserve_allocator_identity_and_exclusive_arms() {
        let src = "fn f(xs: &[u32], left: &Frame, right: &Frame) {
            let mut a = Vec::new(); let mut b = Vec::new();
            let mut c = Vec::new(); let mut d = Vec::new();
            for &x in xs {
                if x == 0 {
                    with alloc = Alloc::of(left) { a.push(x); }
                    with alloc = Alloc::of(right) { c.push(x); }
                } else if flag(x) {
                    with alloc = Alloc::of(left) { b.push(x); }
                } else {
                    with alloc = Alloc::of(right) { d.push(x); }
                }
                with alloc = Alloc::of(right) { c.push(x); }
            }
        }";
        let found = run(src);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        assert_eq!(found[0].observed, 2);
    }

    #[test]
    fn only_distinct_persistent_vec_pushes_on_one_path_count() {
        let src = "fn f(xs: &[u32]) using alloc: Bump<'_> {
            let mut a = Vec::new(); let mut b = Vec::new();
            let mut s = String::new(); let mut p = PathBuf::new();
            let mut m = Map::new(); let mut log = Log::new();
            for &x in xs { a.push(x); a.push(x); }
            for &x in xs {
                a.push(x); s.push('x'); s.push_str(\"abc\"); p.push(\"dir\");
                m.insert(x, x); log.push(x);
            }
            for &x in xs {
                let mut b = Vec::new(); a.push(x); b.push(x);
            }
            for &x in xs { if x == 0 { a.push(x); } else { b.push(x); } }
            for &x in xs { match x { 0 => a.push(x), _ => b.push(x) } }
            for &x in xs { match x { 0 => { a.push(x); } _ => { b.push(x); } } }
            for x in 0..4 { a.push(x); b.push(x); }
        }";
        let found = run(src);
        assert!(found.is_empty(), "{found:?}");

        for bad in [
            "fn f(xs: &[u32]) using alloc: Bump<'_> {
                let mut a = Vec::new(); let mut b = Vec::new();
                for &x in xs { if x == 0 { a.push(x); b.push(x); } else { a.push(x); } }
            }",
            "fn f(xs: &[u32]) using alloc: Bump<'_> {
                let mut a = Vec::new(); let mut b = Vec::new();
                for &x in xs { match x { 0 => a.push(x), _ => {} } b.push(x); }
            }",
        ] {
            let found = run(bad);
            assert_eq!(found.len(), 1, "{bad}: {found:?}");
            assert_eq!(found[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        }
    }

    // ---- 2. quadratic-loop-op ----

    #[test]
    fn quadratic_loop_op_catches_all_linear_ops_in_loops() {
        let src = concat!(
            "fn bad_ops(items: &[u32], out: &mut Vec<u32>, live: &[u32]) {\n",
            "    for &x in items {\n",
            "        out.insert_shift(0, x);\n",
            "        if !out.contains(&x) { out.push(x); }\n",
            "        let _p = out.position(|v| v == x);\n",
            "        let _f = live.iter().find(|&&v| v == x);\n",
            "    }\n",
            "    while !out.is_empty() {\n",
            "        let _ = out.remove(0);\n",
            "    }\n",
            "}\n",
        );
        let findings = run(src);
        let quads = Rows::from_iter(findings.iter().filter(|f| f.kind == ComplexityLintKind::QuadraticLoopOp));
        assert_eq!(quads.len(), 5, "expected 5 quadratic-loop-op findings: {quads:?}");
        assert!(text_slice(src, quads[0].range).starts_with("insert_shift("));
        assert!(text_slice(src, quads[1].range).starts_with("contains("));
        assert!(text_slice(src, quads[2].range).starts_with("position("));
        assert!(text_slice(src, quads[3].range).starts_with("iter().find("));
        assert!(text_slice(src, quads[4].range).starts_with("remove(0)"));
    }

    #[test]
    fn quadratic_loop_op_negative_cases() {
        let clean = concat!(
            "fn clean_ops(items: &[u32], seen: &mut HashSet<u32>, paths: &[&str], out: &mut Vec<u32>) {\n",
            "    let _once = out.iter().find(|&&x| x == 42);\n",
            "    let _once_pos = out.iter().position(|&x| x == 42);\n",
            "    for &x in items {\n",
            "        if !seen.contains(&x) {\n",
            "            seen.insert(x);\n",
            "        }\n",
            "        if [1, 2, 3].contains(&x) {}\n",
            "        if (0..10).contains(&x) {}\n",
            "        if [1, 2, 3].iter().find(|&&v| v == x).is_some() {}\n",
            "        out.remove_swap(0);\n",
            "    }\n",
            "    for &path in paths {\n",
            "        if path.contains(\"tests\") {}\n",
            "    }\n",
            "    for i in 0..4 {\n",
            "        let _ = out.contains(&i);\n",
            "    }\n",
            "}\n",
        );
        let findings = run(clean);
        assert!(findings.is_empty(), "expected 0 findings on clean code, got: {findings:?}");
    }

    #[test]
    fn quadratic_requires_a_linear_receiver_even_for_iterator_adapters() {
        let src = "fn f(xs: &[u32], sink: &impl LocalCasRecordSink, bits: &BitSet,
                        opt: Option<u32>, cursor: Cursor, text: &str, obj: Obj,
                        ids: &mut Map<u32, u32>, log: &[u32]) {
            let mut keys = Set::new();
            for &x in xs {
                sink.contains(&x); bits.contains(x); keys.contains(&x); keys.insert(x);
                ids.insert(0, x); ids.remove(0); opt.iter().find(pred);
                cursor.position(x); cursor.remove(0); cursor.insert(0, x);
                text.contains(pattern); text.find(pattern);
                obj.log.contains(&x); obj.log.iter().position(pred);
                unresolved.contains(&x); unresolved.iter().any(pred);
                let log = Custom::new(); log.contains(&x);
                let mut scratch = Vec::new(); scratch.push(x); scratch.contains(&x);
            }
        }";
        let found = run(src);
        assert!(found.is_empty(), "{found:?}");
    }

    #[test]
    fn quadratic_uses_typed_and_inferred_sequences_regardless_of_name() {
        let src = "fn f(xs: &[u32], queue: &VecDeque<u32>, text: &mut String) {
            let mut seen = blaze_own::cap::Vec::<u32>::new();
            for &x in xs {
                if !seen.contains(&x) { seen.push(x); }
                seen.insert(0, x);
                queue.iter().position(pred);
                xs.iter().any(pred);
                text.insert(0, 'x');
                text.remove(0);
            }
        }";
        let found = run(src);
        let calls = [
            "contains(&x)",
            "insert(0, x)",
            "position(pred)",
            "iter().any(pred)",
            "insert(0, 'x')",
            "remove(0)",
        ];
        assert_eq!(found.len(), calls.len(), "{found:?}");
        for (finding, call) in found.iter().zip(calls) {
            assert_eq!(finding.kind, ComplexityLintKind::QuadraticLoopOp);
            assert_eq!(text_slice(src, finding.range), call);
        }
    }

    #[test]
    fn bounded_iterators_and_shadowing_do_not_hide_later_slice_scans() {
        let src = "fn f(xs: &[u32], ys: &Vec<u32>, fixed: &[u32; 4]) {
            let small = [0, 1];
            for x in small.iter().rev() { ys.contains(x); }
            for x in fixed { xs.contains(x); }
            for ys in sinks { ys.contains(key); }
            for &x in xs {
                ys.as_slice().contains(&x);
                xs[x..].iter().position(pred);
                let view = ys.as_slice();
                view.iter().find(pred);
            }
        }";
        let found = run(src);
        assert_eq!(found.len(), 3, "{found:?}");
        assert_eq!(text_slice(src, found[0].range), "contains(&x)");
        assert_eq!(text_slice(src, found[1].range), "position(pred)");
        assert_eq!(text_slice(src, found[2].range), "iter().find(pred)");
    }

    #[test]
    fn checked_sizes_bound_arrays_ranges_and_prefixes_only_in_scope() {
        let src = "fn f<const N: usize>(xs: &[u32], out: &mut [u32; N], ys: &[u32]) {
            const { assert!(N <= 64); }
            const K: usize = 8;
            let mut top = [None; N];
            let fixed: FixedVec<u32, K> = FixedVec::new();
            for x in xs {
                out[..count].contains(x);
                top.iter().position(pred);
                fixed.as_slice().contains(x);
                ys[..K].contains(x);
                ys[..65].contains(x);
                ys[K..].contains(x);
                if ys.len() >= K || ys.iter().any(pred) { continue; }
                if xs.len() >= K || ys.iter().any(pred) { continue; }
            }
            for i in 0..N { xs.contains(&i); }
            {
                const { assert!(TABLE.len() <= 64); }
                for x in TABLE { xs.contains(x); }
            }
            for x in TABLE { xs.contains(x); }
        }";
        let found = run(src);
        assert_eq!(found.len(), 4, "{found:?}");
        for (f, prefix) in found.iter().zip(["ys[..65].", "ys[K..].", "xs.len() >= K || ys.", "xs."]) {
            assert_eq!(f.kind, ComplexityLintKind::QuadraticLoopOp);
            assert!(Span::new(0, f.range.start).of(src).ends_with(prefix));
        }
    }

    #[test]
    fn shadowed_names_and_unchecked_bounds_do_not_exempt_scans() {
        let src = "fn f(xs: &[u8; WIDTH], ys: &[u8]) {
            const WIDTH: usize = 4;
            const { assert!(WIDTH <= 64); }
            const { assert!(LIMIT <= 65); }
            let full = [0; LIMIT];
            debug_assert!(ys.len() <= 8);
            for x in input {
                xs.contains(x);
                ys.contains(x);
                full.contains(x);
            }
        }";
        let found = run(src);
        assert_eq!(found.len(), 3, "{found:?}");
    }

    #[test]
    fn only_dominating_checks_on_stable_slices_prove_a_length() {
        let src = "fn f(xs: &[u8], words: &[u8], fixed: &[u8], mut changed: &[u8], v: &mut Vec<u8>) {
            const { assert!(LIMIT <= 64); }
            if words.len() > LIMIT { return; }
            assert!(fixed.len() <= 8);
            if flag { assert!(xs.len() <= 8); }
            assert!(changed.len() <= 8);
            changed = xs;
            if v.len() > 8 { return; }
            for x in xs {
                words.iter().find(pred);
                fixed.contains(x);
                xs.contains(x);
                changed.contains(x);
                v.push(*x);
                v.contains(x);
            }
        }";
        let found = run(src);
        assert_eq!(found.len(), 3, "{found:?}");
        for (f, prefix) in found.iter().zip(["xs.", "changed.", "v."]) {
            assert!(Span::new(0, f.range.start).of(src).ends_with(prefix));
        }
    }

    #[test]
    fn bounded_zip_and_take_limit_both_scans_and_bump_growth() {
        let src = "fn f(xs: &[u32], fixed: [u32; 5]) using alloc: Bump<'_> {
            let mut a = Vec::new(); let mut b = Vec::new();
            let mut given = [false; 5];
            for (slot, s) in given.iter_mut().zip(fixed) {
                *slot = xs.iter().any(|&x| x == s);
            }
            for (i, x) in fixed.iter().zip(xs) { xs.contains(x); }
            for (x, i) in xs.iter().zip(fixed) { a.push(x); b.push(x); }
            for x in xs.iter().take(64) { a.push(x); b.push(x); }
            for x in xs.iter().take(65) { a.push(x); b.push(x); }
            for (i, x) in xs.iter().zip(xs) { xs.contains(x); }
        }";
        let found = run(src);
        assert_eq!(found.len(), 2, "{found:?}");
        assert_eq!(found[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        assert_eq!(found[1].kind, ComplexityLintKind::QuadraticLoopOp);
    }

    #[test]
    fn chained_adapters_preserve_any_small_bound() {
        let src = "fn f(xs: &[u32], fixed: [u32; 5], n: usize) {
            for (_, x) in fixed.iter().take(n).zip(xs) { xs.contains(x); }
            for (x, _) in xs.iter().take(4).zip(xs).take(n) { xs.contains(x); }
            for (x, _) in xs.iter().zip(&fixed).take(n) { xs.contains(x); }
            for (x, _) in xs.iter().take(n).zip(xs) { xs.contains(x); }
        }";
        let found = run(src);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].kind, ComplexityLintKind::QuadraticLoopOp);
        assert!(Span::new(0, found[0].range.start).of(src).ends_with("xs.iter().take(n).zip(xs) { xs."));
    }

    #[test]
    fn take_and_zip_keep_the_smaller_bound_with_borrows_and_trailing_commas() {
        let src = "fn f(xs: &[u32], fixed: [u32; 5], n: usize) {
            for x in fixed.iter().take(n / 2) { xs.contains(x); }
            for x in xs.iter().take(64,) { xs.contains(x); }
            for (x, _) in xs.iter().zip(&fixed,) { xs.contains(x); }
            for x in xs.iter().take(n) { xs.contains(x); }
            for (x, _) in xs.iter().zip(xs,) { xs.contains(x); }
        }";
        let found = run(src);
        assert_eq!(found.len(), 2, "{found:?}");
        for (finding, prefix) in found.iter().zip(["take(n) { xs.", "zip(xs,) { xs."]) {
            assert_eq!(finding.kind, ComplexityLintKind::QuadraticLoopOp);
            assert!(Span::new(0, finding.range.start).of(src).ends_with(prefix));
        }
    }

    #[test]
    fn quadratic_distinguishes_once_only_work_from_a_repeated_exit_test() {
        let src = "fn f(xs: &[u32], ys: &mut Vec<u32>) {
            for x in [1, 2, 3].iter() { ys.contains(x); }
            for x in (0..8).rev() { ys.contains(&x); }
            for &x in xs { if x == 0 { ys.remove(0); break; } }
            for &x in xs { if ys.contains(&x) { break; } }
        }";
        let found = run(src);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(text_slice(src, found[0].range), "contains(&x)");
        assert!(Span::new(0, found[0].range.start).of(src).ends_with("if ys."));
    }

    #[test]
    fn quadratic_checks_iterator_roots_arguments_and_shift() {
        let bad = "fn f(ys: &mut Vec<u32>) { for x in xs {
            ys.try_insert_shift(0, x);
            ys.iter().rev().copied().enumerate().find(pred);
            ys.iter().cloned().rposition(pred);
        } }";
        let findings = run(bad);
        assert_eq!(findings.len(), 3, "{findings:?}");
        assert_eq!(text_slice(bad, findings[1].range), "iter().rev().copied().enumerate().find(pred)");
        let clean = "fn f(ys: &mut Vec<u32>, ids: &mut Vec<u32>) { for x in xs {
            cursor.position(); cursor.rposition(); ys.iter().position(); ys.iter().rposition();
            ys.iter(arg).find(pred); ys.iter().rev(arg).find(pred);
            ys.iter().rev(arg).copied().position(pred); ys.iter(arg).rposition(pred);
            ys.iter().copied(arg).any(pred); ys.iter().cloned(arg).find(pred);
            ys.iter().enumerate(arg).find(pred); text.rfind('a');
            ys.iter().find_map(pred); ys.iter().all(pred); ys.iter().rev().rfind(pred);
            ids.insert(0); ids.insert(0,);
        } }";
        assert!(run(clean).is_empty());
    }

    #[test]
    fn inclusive_range_and_array_receivers_respect_custom_bound() {
        let src = "fn f(ys: &mut Vec<u32>) {
            for x in 0..=18446744073709551615u64 { ys.remove(0); }
            for x in xs { [0; 3].iter().find(pred); [0; 3].contains(x); [0; 2].contains(x); }
        }";
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let findings = analyze_complexity_with(src, ComplexityConfig { small_const_loop_bound: 2 });
            assert_eq!(findings.len(), 3);
            findings.free();
        }
    }

    #[test]
    fn nested_shadows_restore_receiver_and_alias() {
        let src = "fn f(xs: &Vec<u8>) {
            let ys = xs.as_slice();
            {
                let xs = unrelated();
                let ys = unrelated();
                { let xs = [0; 3]; loop { xs.contains(&x); } }
                loop { xs.contains(&x); ys.contains(&x); }
            }
            loop { for i in 0..2 { for j in 0..2 { xs.contains(&x); ys.contains(&x); } } }
        }";
        let found = run(src);
        assert_eq!(found.len(), 2, "{found:?}");
        let Some(outer) = src.rfind("loop") else { panic!("missing outer loop") };
        assert!(found.iter().all(|finding| finding.range.start.widen_to::<usize>() >= outer));
    }

    #[test]
    fn repeated_array_size_must_be_proven_small() {
        let bad = "fn f(ys: &mut Vec<u32>) {
            for x in [0; 65] { ys.remove(0); }
            for x in &[value(); N] { ys.remove(0); }
            for x in [0; 1 + 1] { ys.remove(0); }
            for x in xs { [0; N].iter().find(pred); [0; 65].contains(x); }
        }";
        let findings = run(bad);
        assert_eq!(findings.len(), 5, "{findings:?}");
        let clean = "fn f(ys: &mut Vec<u32>) {
            for x in [0; 64usize] { ys.remove(0); }
            for x in &[value(); 0x40] { ys.remove(0); }
            for x in [[0; N], [1; N]] { ys.remove(0); }
            for x in xs { [0; 64].iter().find(pred); }
        }";
        assert!(run(clean).is_empty());
    }

    #[test]
    fn linear_advice_triggers_for_each_new_method_in_isolation() {
        let rules = RuleSet::only(&[Rule::LinearInLoop]);
        let alloc = blaze_own::testing::heap().alloc();
        for (text, expected) in [
            ("fn f() { loop { ys.try_insert_shift(0, x); } }", 1),
            ("fn f() { loop { ys.iter().rev().rfind(pred); } }", 1),
            ("fn f() { loop { text.rfind('x'); ys.iter().rev(x).rfind(pred); } }", 0),
            ("fn f() { loop { ids.insert(0,); } }", 0),
            ("fn f() { let ids = blaze_own::cap::BTreeMap::new(); loop { ids.insert(0, x); } }", 0),
            ("fn f() { loop { ys.iter().rev(x).rev().rev().rev().rev().rev().any(pred); } }", 0),
            ("fn f() { loop { ys.iter().rev().rev().rev().rev().rev().any(pred); } }", 1),
            ("fn f() { loop { ys.iter().copied().find_map(pred); } }", 1),
            ("fn f() { loop { ys.into_iter().enumerate().all(pred); } }", 1),
            ("fn f() { loop { ys.iter().position(); ys.iter().rposition(); } }", 0),
            ("fn f() { loop { ys.iter().rev(x).find(pred); ys.iter(x).any(pred); } }", 0),
            ("fn f() { loop { [0; 64].iter().all(pred); [0; N].iter().all(pred); } }", 1),
            ("fn f(lookup: &Map<K, V>) { loop { lookup.insert(0, v); } }", 0),
            ("fn f(xs: &SmallVec<T>) { loop { xs.contains(x); } }", 1),
            ("fn f(xs: &[u8]) { fn g(xs: &Map<K, V>) {} loop { xs.contains(x); } }", 1),
            ("fn f(xs: &[u8]) {} fn g(xs: &Map<K,V>, a: &[u8], b: &[u8], c: &[u8], d: &[u8]) {
                loop { xs.insert(0, x); }
            }", 0),
        ] {
            let mut out = Findings::new_in(alloc);
            let unit = Unit { text, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
            if let Err(error) = lint(&rules, &unit, alloc, &mut out) {
                panic!("lint failed for {text}: {error:?}");
            }
            assert_eq!(out.list.len(), expected, "{text}");
        }
    }

    // ---- 3. max-complexity-attr ----

    #[test]
    fn max_complexity_attr_parser() {
        assert_eq!(parse_max_complexity_attr("O(1)"), Some(ComplexityClass::O1));
        assert_eq!(parse_max_complexity_attr(" O( 1 ) "), Some(ComplexityClass::O1));
        assert_eq!(parse_max_complexity_attr("O(N)"), Some(ComplexityClass::ON));
        assert_eq!(parse_max_complexity_attr("O(n)"), Some(ComplexityClass::ON));
        assert_eq!(parse_max_complexity_attr("O(N log N)"), Some(ComplexityClass::ONLogN));
        assert_eq!(parse_max_complexity_attr("O(N * log N)"), Some(ComplexityClass::ONLogN));
        assert_eq!(parse_max_complexity_attr("O(n*logn)"), Some(ComplexityClass::ONLogN));
        for bad in ["O(*1*)", "O(*N)", "O(N*)", "O(N ** log N)", "O(N log*N)"] {
            assert_eq!(parse_max_complexity_attr(bad), None, "{bad}");
        }
        assert_eq!(parse_max_complexity_attr("O(N^2)"), None);
        assert_eq!(parse_max_complexity_attr(""), None);
    }

    #[test]
    fn identifiers_are_not_constant_range_bounds() {
        let found = run("#[blaze::max_complexity(O(1))] fn f(_1: usize) {
            for i in 0.._1 {} for j in _1..=2 {} for k in 0..1_0 {}
        }");
        assert_eq!(found.len(), 2, "{found:?}");
        assert!(found.iter().all(|f| f.kind == ComplexityLintKind::MaxComplexityDepth));
    }

    #[test]
    fn max_complexity_catches_mra_fast_triple_nested_loop() {
        let src = concat!(
            "#[blaze::max_complexity(O(N))]\n",
            "fn mra_fast_assign(blocks: &[u32], vals: &[u32], regs: &[u32]) {\n",
            "    for &b in blocks {\n",
            "        for &v in vals {\n",
            "            for &r in regs {\n",
            "                touch(b, v, r);\n",
            "            }\n",
            "        }\n",
            "    }\n",
            "}\n",
        );
        let findings = run(src);
        assert_eq!(findings.len(), 2, "expected depth-2 and depth-3 violations: {findings:?}");
        assert_eq!(findings[0].kind, ComplexityLintKind::MaxComplexityDepth);
        assert_eq!(findings[0].observed, 2);
        assert_eq!(findings[0].limit, 1);
        assert_eq!(findings[1].kind, ComplexityLintKind::MaxComplexityDepth);
        assert_eq!(findings[1].observed, 3);
        assert_eq!(findings[1].limit, 1);
    }

    #[test]
    fn max_complexity_allows_complexity_proof_and_small_const_loops() {
        let proved = concat!(
            "#[blaze::max_complexity(O(N))]\n",
            "fn mra_fast_single_pass(blocks: &[u32], block_insts: &[&[u32]]) {\n",
            "    for &b in blocks {\n",
            "        // complexity-proof: sum of per-block insts equals total N across the function\n",
            "        for &inst in block_insts[b as usize] {\n",
            "            for reg in 0u8..32u8 {\n",
            "                touch(inst, reg);\n",
            "            }\n",
            "        }\n",
            "    }\n",
            "}\n",
        );
        let findings = run(proved);
        assert!(findings.is_empty(), "proved + constant-bounded loops must pass: {findings:?}");
    }

    #[test]
    fn max_complexity_o1_boot_forbids_map_all_for_maintenance_and_on_callees() {
        let src = concat!(
            "#[blaze::max_complexity(O(1))]\n",
            "fn boot_open_store(store: &mut Store, par: &P) {\n",
            "    store.map_all_for_maintenance();\n",
            "    store.map_all_par_for_maintenance(par);\n",
            "    scan_manifest(store);\n",
            "}\n",
            "\n",
            "#[blaze::max_complexity(O(N))]\n",
            "fn scan_manifest(store: &Store) {\n",
            "    for seg in store.segments() {\n",
            "        check(seg);\n",
            "    }\n",
            "}\n",
            "\n",
            "#[blaze::max_complexity(O(1))]\n",
            "fn boot_fast_path(store: &Store) {\n",
            "    open_header(store);\n",
            "    for lane in 0..8 {\n",
            "        prime(lane);\n",
            "    }\n",
            "}\n",
            "\n",
            "#[blaze::max_complexity(O(1))]\n",
            "fn open_header(store: &Store) {\n",
            "    let _ = store.magic();\n",
            "}\n",
        );
        let findings = run(src);
        let calls = ["map_all_for_maintenance()", "map_all_par_for_maintenance(par)", "scan_manifest(store)"];
        assert_eq!(findings.len(), calls.len(), "{findings:?}");
        for (finding, call) in findings.iter().zip(calls) {
            assert_eq!(finding.kind, ComplexityLintKind::MaxComplexityCall);
            assert_eq!(text_slice(src, finding.fn_name), "boot_open_store");
            assert_eq!(text_slice(src, finding.range), call);
        }
    }

    #[test]
    fn max_complexity_distinguishes_impl_owners_and_recursion() {
        let src = r#"
            #![no_std]
            impl Manifest {
                #[blaze::max_complexity(O(N))]
                fn encode(&self, rows: &[u32]) {
                    for row in rows {
                        LostMark::encode();
                        Fast::encode();
                        Manifest::encode(self, rows);
                        Self::encode(self, rows);
                        self.encode(rows);
                    }
                }
            }
            impl LostMark {
                fn encode() {}
            }
            impl Fast {
                #[blaze::max_complexity(O(1))]
                fn encode() {}
            }
        "#;
        let findings = run(src);
        assert_eq!(findings.len(), 3, "{findings:?}");
        let calls = ["Manifest::", "Self::", "self."];
        for (finding, call) in findings.iter().zip(calls) {
            assert_eq!(finding.kind, ComplexityLintKind::MaxComplexityCall);
            assert!(Span::new(0, finding.range.start).of(src).ends_with(call));
        }
    }

    #[test]
    fn max_complexity_resolves_modules_generic_types_and_trait_defaults() {
        let src = r#"
            pub(crate) mod helpers {
                #[blaze::max_complexity(O(N))]
                pub fn scan() {}
            }
            use helpers::scan;
            impl<T> Store<T> {
                #[blaze::max_complexity(O(N))]
                fn read() {}
            }
            pub trait Walk {
                #[blaze::max_complexity(O(N))]
                fn walk(&self) {}
                #[blaze::max_complexity(O(1))]
                fn boot(&self) {
                    helpers::scan();
                    scan();
                    Store::<Option<u8>>::read();
                    <Store<u8>>::read();
                    self.walk();
                    Self::walk(self);
                    <Self as Walk>::walk(self);
                    Other::scan();
                    Other::<u8>::read();
                    Other::walk();
                }
            }
        "#;
        let findings = run(src);
        let calls = ["scan()", "scan()", "read()", "read()", "walk()", "walk(self)", "walk(self)"];
        assert_eq!(findings.len(), calls.len(), "{findings:?}");
        for (finding, call) in findings.iter().zip(calls) {
            assert_eq!(finding.kind, ComplexityLintKind::MaxComplexityCall);
            assert_eq!(text_slice(src, finding.range), call);
        }
    }

    #[test]
    fn max_complexity_resolves_explicit_trait_impl_before_default() {
        let src = r#"
            trait Read {
                #[blaze::max_complexity(O(1))]
                fn read() {}
            }
            impl Read for A {
                #[blaze::max_complexity(O(N))]
                fn read() {}
            }
            impl Read for B {}
            #[blaze::max_complexity(O(1))]
            fn boot() {
                <A as Read>::read();
                <B as Read>::read();
            }
        "#;
        let findings = run(src);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].kind, ComplexityLintKind::MaxComplexityCall);
        assert!(Span::new(0, findings[0].range.start).of(src).ends_with("<A as Read>::"));
    }

    #[test]
    fn max_complexity_unknown_receiver_uses_method_maximum_only() {
        let src = r#"
            impl A {
                #[blaze::max_complexity(O(N))]
                fn scan(&self) {}
            }
            impl B {
                #[blaze::max_complexity(O(N))]
                fn scan(&self) {}
                #[blaze::max_complexity(O(N))]
                fn load(input: &self::A) {}
            }
            #[blaze::max_complexity(O(N))]
            fn collect() {}
            #[blaze::max_complexity(O(1))]
            fn boot(a: &A) {
                a.scan();
                a.collect();
                a.load();
            }
        "#;
        let findings = run(src);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].kind, ComplexityLintKind::MaxComplexityCall);
        assert_eq!(text_slice(src, findings[0].range), "scan()");
    }

    #[test]
    fn max_complexity_o1_rejects_non_const_loop_and_malformed_attr() {
        let src = concat!(
            "#[blaze::max_complexity(O(1))]\n",
            "fn bad_o1_loop(xs: &[u32]) {\n",
            "    for &x in xs { touch(x); }\n",
            "}\n",
            "#[blaze::max_complexity(O(N^2))]\n",
            "fn bad_attr() {}\n",
        );
        let findings = run(src);
        assert_eq!(findings.len(), 2, "{findings:?}");
        assert_eq!(findings[0].kind, ComplexityLintKind::MaxComplexityDepth);
        assert_eq!(findings[0].observed, 1);
        assert_eq!(findings[0].limit, 0);
        assert_eq!(findings[1].kind, ComplexityLintKind::MaxComplexityMalformed);
    }

    #[test]
    fn deny_rules_filter_ambiguous_calls_through_the_engine() {
        let text = "fn f(xs: &[u32], keys: &Set<u32>, frame: &Frame) using alloc: Alloc<'_> {
            let mut a = Vec::new(); let mut b = Vec::new();
            for &x in xs { keys.contains(&x); a.push(x); b.push(x); }
            for &x in xs { xs.contains(&x); }
            let mut c = Vec::new(); let mut d = Vec::new();
            with alloc = Alloc::of(frame) { for &x in xs { c.push(x); d.push(x); } }
        }";
        let alloc = blaze_own::testing::heap().alloc();
        let unit = Unit { text, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
        for rule in [Rule::QuadraticLoopOp, Rule::InterleavedBumpVecPush] {
            let mut out = Findings::new_in(alloc);
            if let Err(error) = lint(&RuleSet::only(&[rule]), &unit, alloc, &mut out) {
                panic!("lint failed for {rule:?}: {error:?}");
            }
            assert_eq!(out.list.len(), 1, "{rule:?}");
            assert_eq!(out.list[0].rule(), rule);
        }
    }

    #[test]
    fn engine_wiring_and_deny_by_default_policy() {
        for (rule, name, lint_name) in [
            (Rule::InterleavedBumpVecPush, "interleaved-bump-vec-push", "interleaved_bump_vec_push"),
            (Rule::QuadraticLoopOp, "quadratic-loop-op", "quadratic_loop_op"),
            (Rule::MaxComplexityAttr, "max-complexity-attr", "max_complexity_attr"),
        ] {
            assert_eq!(rule.name(), name);
            assert_eq!(rule.lint(), Some(lint_name));
            assert_eq!(Rule::from_name(name), Some(rule));
            assert_eq!(Rule::from_lint(lint_name), Some(rule));
            assert!(Step::Edition.rules().runs(rule));
            assert!(Step::Strict.rules().runs(rule));
            for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
                assert_eq!(step.levels().of(rule), Level::Error);
            }
            let marks = RootMarks::read("#![deny(blaze::max_complexity_attr)]\n");
            assert_eq!(marks.levels(Step::Rust.levels()).of(rule), Level::Error);
        }

        assert!(is_core_compiler_crate_path("crates/blaze-emit/src/opt/misel.rs"));
        assert!(is_core_compiler_crate_path("crates/blaze-scope/src/lib.rs"));
        assert!(is_core_compiler_crate_path("crates/blaze-surface/src/lib.rs"));
        assert!(is_core_compiler_crate_path("crates/blaze-lex/src/lexer.rs"));
        assert!(is_core_compiler_crate_path("crates/blaze-cas/src/plain/driven.rs"));
        assert!(!is_core_compiler_crate_path("examples/hello/src/main.rs"));

        // End-to-end check through `blaze_lint::lint` + `show_message`.
        let src = concat!(
            "#[blaze::max_complexity(O(1))]\n",
            "fn boot(s: &mut Store) { s.map_all_for_maintenance(); }\n",
        );
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text: src, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
        let rules = RuleSet::only(&Rule::COMPLEXITY_DENY);
        if let Err(error) = lint(&rules, &unit, alloc, &mut out) {
            panic!("lint failed: {error:?}");
        }
        assert_eq!(out.list.len(), 1);
        assert_eq!(out.list[0].rule(), Rule::MaxComplexityAttr);
        let mut msg = blaze_own::FixedString::<2048>::new();
        show_message(&rules, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("max_complexity"), "unexpected message: {}", msg.as_str());
    }
}
