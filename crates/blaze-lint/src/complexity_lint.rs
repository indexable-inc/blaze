//! Compile-time complexity & bump-arena leak lint pass (`blaze-lint`).
//!
//! Catches three high-impact compiler slowdown classes statically at compile time:
//! 1. **`interleaved-bump-vec-push`** (`blaze::interleaved_bump_vec_push`, deny-by-default):
//!    detects loops pushing into `>= 2` distinct collections backed by the same bump `Frame` /
//!    `Arena` / `Bump` / `Alloc` without dominating `with_capacity` / `reserve` (the exact
//!    `insert_prologue_epilogue` 4.2 GiB geometric bump-arena leak).
//! 2. **`quadratic-loop-op`** (`blaze::quadratic_loop_op`, deny-by-default):
//!    detects `O(N)` collection operations (`insert_shift`, `remove_shift`, `insert(0, ..)`,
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

use blaze_hash::fnv1a_64;
use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_own::{Alloc, cap::Vec};
use bstd::int::Int as _;

use crate::engine::{Cand, K, Plan, Tok as EngineTok};
use crate::{Arg, Cost, Rule, RuleSet, Span, Template};

/// Sentinel in delimiter-matching tables for non-delimiter or unmatched tokens.
const NO_MATCH: u32 = u32::MAX;

/// Workspace-relative crate path prefixes for Blaze's core compiler crates where complexity &
/// bump-arena leak lints are enforced as hard deny-by-default errors.
pub const CORE_COMPILER_CRATES: [&str; 17] = [
    "crates/blaze-emit/",
    "crates/blaze-lir/",
    "crates/blaze-mir/",
    "crates/blaze-typeck/",
    "crates/blaze-zir/",
    "crates/blaze-cas/",
    "crates/blaze-cli/",
    "crates/blaze-drive/",
    "crates/blaze-lint/",
    "crates/blaze-parse/",
    "crates/blaze-resolve/",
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
    if inner.is_empty() {
        return None;
    }
    let mut parts = [""; 4];
    let mut count = 0usize;
    let bytes = inner.as_bytes();
    let mut i = 0usize;
    // Bounded: advances `i` monotonically over `bytes.len()`.
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() || b == b'*' {
            i += 1;
            continue;
        }
        if !b.is_ascii_alphanumeric() {
            return None;
        }
        let start = i;
        while i < bytes.len() && bytes[i].is_ascii_alphanumeric() {
            i += 1;
        }
        if count >= parts.len() {
            return None;
        }
        parts[count] = &inner[start..i];
        count += 1;
    }
    match count {
        1 if parts[0] == "1" => Some(ComplexityClass::O1),
        1 if parts[0].eq_ignore_ascii_case("n") => Some(ComplexityClass::ON),
        2 if parts[0].eq_ignore_ascii_case("n") && parts[1].eq_ignore_ascii_case("logn") => {
            Some(ComplexityClass::ONLogN)
        }
        3 if parts[0].eq_ignore_ascii_case("n")
            && parts[1].eq_ignore_ascii_case("log")
            && parts[2].eq_ignore_ascii_case("n") =>
        {
            Some(ComplexityClass::ONLogN)
        }
        _ => None,
    }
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
    let mut has_trigger = false;
    let mut hole_count = 0usize;
    let mut idx = 0usize;
    // Bounded: single linear scan over pre-lexed engine tokens.
    while idx < engine_toks.len() {
        let tok = engine_toks[idx];
        match tok.k {
            K::Hole => hole_count += 1,
            K::Ident if !has_trigger => {
                let s = text_slice(text, Span::new(tok.start, tok.end));
                if matches!(s, "for" | "while" | "loop" | "max_complexity") {
                    has_trigger = true;
                }
            }
            _ => {}
        }
        idx += 1;
    }
    if !has_trigger {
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

    let findings = analyze_complexity_with(text, ComplexityConfig::DEFAULT);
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

    let mut fi = 0usize;
    // Bounded: one iteration per finding emitted.
    while fi < findings.len() {
        let f = findings[fi];
        let rule = f.kind.rule();
        if rules.runs(rule) && !pos_in_sorted_holes(hole_spans.as_slice(), f.range.start) {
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
fn pos_in_sorted_holes(holes: &[Span], pos: u32) -> bool {
    if holes.is_empty() {
        return false;
    }
    let idx = holes.partition_point(|h| h.end <= pos);
    matches!(holes.get(idx), Some(h) if h.start <= pos && pos < h.end)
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
    MapOrSet,
    StringLike,
    Other,
}

#[derive(Clone, Copy)]
struct BumpSource {
    name_hash: u64,
    name_span: Span,
    group_id: u32,
    is_bump: bool,
    scope_depth: u32,
}

#[derive(Clone, Copy)]
struct LocalVar {
    name_hash: u64,
    name_span: Span,
    decl_tok: u32,
    scope_depth: u32,
    active: bool,
    kind: LocalKind,
    /// Bump allocator group if this variable is a growable collection backed by a bump arena.
    bump_group: Option<u32>,
    /// True once initialized with non-zero `with_capacity*` or dominated by `.reserve*`.
    preallocated: bool,
    /// Brace depth of the dominating preallocation (used for scope validity).
    prealloc_depth: u32,
}

#[derive(Clone, Copy)]
struct LoopFrame {
    header_span: Span,
    body_open: u32,
    enclosing_brace_depth: u32,
    body_brace_depth: u32,
    is_small_const: bool,
    has_proof: bool,
    /// Index into `loop_pushes` where this loop's pushes begin.
    pushes_start: u32,
    /// Bitset of bump groups already flagged in a nested child loop (suppresses duplicate noise
    /// on the outer loop unless the outer loop introduces additional un-preallocated collections).
    child_reported_groups: u64,
}

#[derive(Clone, Copy)]
struct LoopPush {
    var_idx: u32,
    bump_group: u32,
}

#[derive(Clone, Copy)]
struct UsingAllocFrame {
    brace_depth: u32,
    group_id: u32,
}

/// Known cross-crate `O(N)` full-store / maintenance operations that must never be invoked from
/// an `O(1)` function (such as lazy store open / boot paths).
const KNOWN_LINEAR_CALLEES: [&str; 6] = [
    "map_all_for_maintenance",
    "map_all_for_maintenance_par",
    "verify_all_segments",
    "scrub_all_segments",
    "scan_all_segments",
    "full_gc_sweep",
];

#[inline]
fn text_slice(text: &str, span: Span) -> &str {
    let start = usize::try_from(span.start).unwrap_or(usize::MAX);
    let end = usize::try_from(span.end).unwrap_or(usize::MAX);
    text.get(start..end).unwrap_or("")
}

#[inline]
fn tok_str<'t>(text: &'t str, tok: Tok) -> &'t str {
    text_slice(text, Span::new(tok.start, tok.end))
}

#[inline]
fn is_ident(text: &str, tok: Tok, name: &str) -> bool {
    tok.kind == TokenKind::Ident && tok_str(text, tok) == name
}

#[inline]
fn is_double_colon(toks: &[Tok], at: usize) -> bool {
    match (toks.get(at), toks.get(at + 1)) {
        (Some(a), Some(b)) => {
            a.kind == TokenKind::Colon && b.kind == TokenKind::Colon && a.end == b.start
        }
        _ => false,
    }
}

#[inline]
fn match_delim(match_pos: &[u32], idx: usize) -> Option<usize> {
    let m = *match_pos.get(idx)?;
    if m == NO_MATCH {
        None
    } else {
        usize::try_from(m).ok()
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

/// Parses an unsigned integer literal (decimal/hex/octal/binary, with optional `_` and Rust
/// integer type suffix) into `u64`.
fn parse_uint_lit(raw: &str) -> Option<u64> {
    let stripped = raw
        .strip_suffix("usize")
        .or_else(|| raw.strip_suffix("isize"))
        .or_else(|| raw.strip_suffix("u128"))
        .or_else(|| raw.strip_suffix("i128"))
        .or_else(|| raw.strip_suffix("u64"))
        .or_else(|| raw.strip_suffix("i64"))
        .or_else(|| raw.strip_suffix("u32"))
        .or_else(|| raw.strip_suffix("i32"))
        .or_else(|| raw.strip_suffix("u16"))
        .or_else(|| raw.strip_suffix("i16"))
        .or_else(|| raw.strip_suffix("u8"))
        .or_else(|| raw.strip_suffix("i8"))
        .unwrap_or(raw);
    let (radix, digits) = if let Some(h) = stripped.strip_prefix("0x").or_else(|| stripped.strip_prefix("0X")) {
        (16u64, h)
    } else if let Some(b) = stripped.strip_prefix("0b").or_else(|| stripped.strip_prefix("0B")) {
        (2u64, b)
    } else if let Some(o) = stripped.strip_prefix("0o").or_else(|| stripped.strip_prefix("0O")) {
        (8u64, o)
    } else {
        (10u64, stripped)
    };
    let mut val = 0u64;
    let mut saw_digit = false;
    for b in digits.bytes() {
        if b == b'_' {
            continue;
        }
        let d = match b {
            b'0'..=b'9' => u64::from(b - b'0'),
            b'a'..=b'f' if radix == 16 => u64::from(b - b'a' + 10),
            b'A'..=b'F' if radix == 16 => u64::from(b - b'A' + 10),
            _ => return None,
        };
        if d >= radix {
            return None;
        }
        val = val.checked_mul(radix)?.checked_add(d)?;
        saw_digit = true;
    }
    saw_digit.then_some(val)
}

#[inline]
fn is_zero_int_tok(text: &str, tok: Tok) -> bool {
    matches!(tok.kind, TokenKind::Literal { kind: LiteralKind::Int { .. }, .. })
        && parse_uint_lit(tok_str(text, tok)) == Some(0)
}

/// Analyzes `text` for bump-arena interleaved pushes, quadratic loop operations, and
/// `#[blaze::max_complexity(...)]` violations under `config`.
///
/// Free the returned vector with the same `using alloc: Alloc<'_>` capability.
pub fn analyze_complexity_with(
    text: &str,
    config: ComplexityConfig,
) -> Vec<ComplexityFinding> using alloc: Alloc<'_> {
    let mut out = Vec::<ComplexityFinding>::new();
    if text.is_empty() || u32::try_from(text.len()).is_err() {
        return out;
    }

    // Preallocate token/delimiter/proof buffers cleanly so we never interleave bump pushes.
    let est_toks = (text.len() / 4).max(32);
    let mut toks = Vec::<Tok>::with_capacity(est_toks);
    let mut proof_lines = Vec::<u32>::with_capacity(16);

    let mut pos = 0u32;
    let mut line = 1u32;
    let mut pending_proof = false;
    for raw in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let len_u32 = raw.len;
        let end = pos.saturating_add(len_u32);
        pos = end;
        let tok_line = line;
        let slice = text_slice(text, Span::new(start, end));
        for b in slice.bytes() {
            if b == b'\n' {
                line = line.saturating_add(1);
            }
        }
        match raw.kind {
            TokenKind::Whitespace => continue,
            TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => {
                if comment_has_complexity_proof(slice) {
                    pending_proof = true;
                    if proof_lines.last().copied() != Some(tok_line) {
                        proof_lines.push(tok_line);
                    }
                }
                continue;
            }
            _ => {}
        }
        toks.push(Tok { kind: raw.kind, start, end, line: tok_line, proof_before: pending_proof });
        pending_proof = false;
    }

    // Build O(1) matching delimiter table for `()`, `[]`, `{}`.
    let n = toks.len();
    let mut match_pos = Vec::<u32>::with_capacity(n);
    let mut init_i = 0usize;
    // Bounded: one entry per token.
    while init_i < n {
        match_pos.push(NO_MATCH);
        init_i += 1;
    }
    let mut delim_stack = Vec::<(u32, TokenKind)>::with_capacity(64);
    let mut ti = 0usize;
    // Bounded: single linear pass over tokens.
    while ti < n {
        let k = toks[ti].kind;
        match k {
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                if let Ok(idx_u32) = u32::try_from(ti) {
                    delim_stack.push((idx_u32, k));
                }
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                let want = match k {
                    TokenKind::CloseParen => TokenKind::OpenParen,
                    TokenKind::CloseBracket => TokenKind::OpenBracket,
                    _ => TokenKind::OpenBrace,
                };
                if let Some(&(open_u32, open_k)) = delim_stack.last()
                    && open_k == want
                {
                    let _ = delim_stack.pop();
                    let open_idx = open_u32.widen_to::<usize>();
                    if let Ok(close_u32) = u32::try_from(ti) {
                        match_pos[open_idx] = close_u32;
                        match_pos[ti] = open_u32;
                    }
                }
            }
            _ => {}
        }
        ti += 1;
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
    let mut fi = 0usize;
    // Bounded: one pass per discovered function.
    while fi < fns.len() {
        analyze_function(
            text,
            toks.as_slice(),
            match_pos.as_slice(),
            proof_lines.as_slice(),
            callees.as_slice(),
            fns[fi],
            config,
            &mut out,
        );
        fi += 1;
    }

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
        if at < end && toks[at].kind == TokenKind::OpenParen
            && let Some(close) = match_delim(match_pos, at)
        {
            at = close + 1;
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
            if let Some(trait_name) = last_path_segment_at(text, toks, at, i)
                && let Some(ty) = last_path_segment_at(text, toks, i + 1, end)
            {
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
        match toks[i].kind {
            TokenKind::OpenBrace => {
                owners.push(block_owner(text, toks, match_pos, header, i));
                header = i + 1;
            }
            TokenKind::CloseBrace => {
                let _ = owners.pop();
                header = i + 1;
            }
            TokenKind::Semi => header = i + 1,
            TokenKind::Pound => {
                let inner = i + 1 < n && toks[i + 1].kind == TokenKind::Bang;
                let open = i + 1 + usize::from(inner);
                if open < n && toks[open].kind == TokenKind::OpenBracket
                    && let Some(close) = match_delim(match_pos, open)
                {
                    i = close + 1;
                    header = i;
                    continue;
                }
            }
            _ => {}
        }
        // Skip `macro_rules! name { ... }` blocks completely.
        if is_ident(text, toks[i], "macro_rules")
            && i + 3 < n
            && toks[i + 1].kind == TokenKind::Bang
        {
            if let Some(body_end) = match_delim(match_pos, i + 3) {
                i = body_end + 1;
                header = i;
                continue;
            }
        }
        if is_ident(text, toks[i], "fn")
            && i + 1 < n
            && matches!(toks[i + 1].kind, TokenKind::Ident | TokenKind::RawIdent)
        {
            // Reject function-pointer types (`fn(...) -> ...`) where `fn` is followed by `(`.
            let name_tok = toks[i + 1];
            let name_span = Span::new(name_tok.start, name_tok.end);
            // Scan signature forward to `{` or `;`.
            let mut j = i + 2;
            let mut pdepth = 0u32;
            let mut body_open: Option<usize> = None;
            // Bounded: walks function signature tokens.
            while j < n {
                match toks[j].kind {
                    TokenKind::OpenParen | TokenKind::OpenBracket => {
                        pdepth = pdepth.saturating_add(1);
                    }
                    TokenKind::CloseParen | TokenKind::CloseBracket => {
                        pdepth = pdepth.saturating_sub(1);
                    }
                    TokenKind::Semi if pdepth == 0 => break,
                    TokenKind::OpenBrace if pdepth == 0 => {
                        // Skip `where const { ... }` blocks inside a signature.
                        if j > 0 && is_ident(text, toks[j - 1], "const") {
                            if let Some(close) = match_delim(match_pos, j) {
                                j = close + 1;
                                continue;
                            }
                        }
                        body_open = Some(j);
                        break;
                    }
                    _ => {}
                }
                j += 1;
            }

            if let Some(open_idx) = body_open
                && let Some(close_idx) = match_delim(match_pos, open_idx)
            {
                let block = owners.last().copied().unwrap_or(Owner::Free);
                let owner = match block {
                    Owner::TraitImpl { ty, .. } => Owner::Method(ty),
                    other => other,
                };
                let (max_complexity, suppress_mask) =
                    scan_fn_outer_attrs(text, toks, match_pos, i, name_span, out);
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

/// Walks backward from `fn_idx` over visibility/qualifiers (`pub`, `pub(...)`, `const`, `async`,
/// `unsafe`, `default`, `extern "..."`) and reads every attached outer attribute `#[...]`.
fn scan_fn_outer_attrs(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    fn_idx: usize,
    fn_name: Span,
    out: &mut Vec<ComplexityFinding>,
) -> (Option<ComplexityClass>, u8) using alloc: Alloc<'_> {
    let mut cur = fn_idx;
    // 1. Step backward over item qualifiers (`pub`, `pub(crate)`, `const`, `async`, `unsafe`,
    // `default`, `extern`, `extern "C"`).
    // Bounded: strictly decrements `cur`.
    while cur > 0 {
        let prev = toks[cur - 1];
        if prev.kind == TokenKind::CloseParen
            && let Some(open) = match_delim(match_pos, cur - 1)
            && open > 0
            && is_ident(text, toks[open - 1], "pub")
        {
            cur = open - 1;
            continue;
        }
        if matches!(prev.kind, TokenKind::Literal { kind: LiteralKind::Str { .. }, .. })
            && cur >= 2
            && is_ident(text, toks[cur - 2], "extern")
        {
            cur -= 2;
            continue;
        }
        if prev.kind == TokenKind::Ident
            && matches!(
                tok_str(text, prev),
                "pub" | "const" | "async" | "unsafe" | "default" | "extern"
            )
        {
            cur -= 1;
            continue;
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
        if open_b + 5 < close_b
            && is_ident(text, toks[open_b + 1], "blaze")
            && is_double_colon(toks, open_b + 2)
            && is_ident(text, toks[open_b + 4], "max_complexity")
        {
            if toks[open_b + 5].kind == TokenKind::OpenParen
                && let Some(arg_close) = match_delim(match_pos, open_b + 5)
                && arg_close < close_b
            {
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
            && let Some(arg_close) = match_delim(match_pos, open_b + 2)
        {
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

    (max_complexity, suppress_mask)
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
    item: FnItem<'_>,
    config: ComplexityConfig,
    out: &mut Vec<ComplexityFinding>,
) using alloc: Alloc<'_> {
    let sig_start = item.sig_start.widen_to::<usize>();
    let body_open = item.body_open.widen_to::<usize>();
    let body_close = item.body_close.widen_to::<usize>();

    let mut bump_sources = Vec::<BumpSource>::with_capacity(8);
    let mut locals = Vec::<LocalVar>::with_capacity(32);
    let mut using_stack = Vec::<UsingAllocFrame>::with_capacity(4);
    let mut loops = Vec::<LoopFrame>::with_capacity(8);
    let mut loop_pushes = Vec::<LoopPush>::with_capacity(32);
    let mut next_group_id = 1u32;

    // Seed bump allocator sources and typed sequence/map parameters from the function signature.
    parse_fn_signature(
        text,
        toks,
        match_pos,
        sig_start,
        body_open,
        &mut bump_sources,
        &mut locals,
        &mut using_stack,
        &mut next_group_id,
    );

    let mut brace_depth = 1u32;
    let mut effective_loop_depth = 0u32;
    let mut non_const_loop_depth = 0u32;
    let mut pending_loop: Option<(Span, bool, bool)> = None;
    let mut pending_with_alloc: Option<u32> = None;

    let mut i = body_open + 1;
    // Bounded: advances `i` strictly across the function body tokens.
    while i < body_close {
        let tok = toks[i];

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

        match tok.kind {
            TokenKind::OpenBrace => {
                let enclosing_depth = brace_depth;
                brace_depth = brace_depth.saturating_add(1);
                if let Some((header_span, is_small_const, header_proof)) = pending_loop.take() {
                    let body_first_proof =
                        toks.get(i + 1).is_some_and(|next| next.proof_before);
                    let line_proof = has_proof_on_line(proof_lines, tok.line);
                    let has_proof = header_proof || body_first_proof || line_proof;
                    let pushes_start = u32::try_from(loop_pushes.len()).unwrap_or(u32::MAX);
                    if !is_small_const {
                        non_const_loop_depth = non_const_loop_depth.saturating_add(1);
                    }
                    if !is_small_const && !has_proof {
                        effective_loop_depth = effective_loop_depth.saturating_add(1);
                        if (item.suppress_mask & SUPPRESS_MAX_COMPLEXITY) == 0
                            && let Some(declared) = item.max_complexity
                            && effective_loop_depth > declared.max_loop_depth()
                        {
                            out.push(ComplexityFinding {
                                kind: ComplexityLintKind::MaxComplexityDepth,
                                range: header_span,
                                fn_name: item.name_span,
                                observed: effective_loop_depth,
                                limit: declared.max_loop_depth(),
                            });
                        }
                    }
                    loops.push(LoopFrame {
                        header_span,
                        body_open: u32::try_from(i).unwrap_or(u32::MAX),
                        enclosing_brace_depth: enclosing_depth,
                        body_brace_depth: brace_depth,
                        is_small_const,
                        has_proof,
                        pushes_start,
                        child_reported_groups: 0,
                    });
                }
                if let Some(group_id) = pending_with_alloc.take() {
                    using_stack.push(UsingAllocFrame { brace_depth, group_id });
                }
            }
            TokenKind::CloseBrace => {
                // Close any loop frame bound to this brace depth and finalize its bump-push check.
                if let Some(&top) = loops.last()
                    && top.body_brace_depth == brace_depth
                {
                    let _ = loops.pop();
                    if !top.is_small_const {
                        non_const_loop_depth = non_const_loop_depth.saturating_sub(1);
                    }
                    if !top.is_small_const && !top.has_proof {
                        effective_loop_depth = effective_loop_depth.saturating_sub(1);
                    }
                    let reported = finalize_loop_bump_pushes(
                        top,
                        locals.as_slice(),
                        loop_pushes.as_slice(),
                        item,
                        out,
                    );
                    if let Some(parent) = loops.last_mut() {
                        parent.child_reported_groups |= top.child_reported_groups | reported;
                    } else {
                        loop_pushes.clear();
                    }
                }
                if let Some(&top_using) = using_stack.last()
                    && top_using.brace_depth == brace_depth
                {
                    let _ = using_stack.pop();
                }
                // Deactivate locals declared at this brace depth without popping so `LoopPush.var_idx`
                // indices remain stable across sibling blocks for the entire function.
                let mut li = locals.len();
                while li > 0 {
                    li -= 1;
                    if locals[li].scope_depth >= brace_depth {
                        locals[li].active = false;
                    } else if locals[li].active {
                        break;
                    }
                }
                while let Some(&bs) = bump_sources.last() {
                    if bs.scope_depth >= brace_depth {
                        let _ = bump_sources.pop();
                    } else {
                        break;
                    }
                }
                brace_depth = brace_depth.saturating_sub(1);
            }
            TokenKind::Semi => {
                pending_loop = None;
                pending_with_alloc = None;
            }
            TokenKind::Ident => {
                let word = tok_str(text, tok);
                match word {
                    "let" => {
                        parse_let_binding(
                            text,
                            toks,
                            match_pos,
                            i,
                            body_close,
                            brace_depth,
                            using_stack.last().map(|u| u.group_id),
                            &mut bump_sources,
                            &mut locals,
                            &mut next_group_id,
                        );
                    }
                    "region" => {
                        // `region tmp = Arena::new();` introduces a local bump arena source.
                        if i + 1 < body_close && toks[i + 1].kind == TokenKind::Ident {
                            let name_span = Span::new(toks[i + 1].start, toks[i + 1].end);
                            let name = text_slice(text, name_span);
                            let gid = next_group_id;
                            next_group_id = next_group_id.saturating_add(1);
                            bump_sources.push(BumpSource {
                                name_hash: fnv1a_64(name.as_bytes()),
                                name_span,
                                group_id: gid,
                                is_bump: true,
                                scope_depth: brace_depth,
                            });
                        }
                    }
                    "with" => {
                        // `with alloc = <expr> { ... }`
                        if i + 3 < body_close
                            && is_ident(text, toks[i + 1], "alloc")
                            && toks[i + 2].kind == TokenKind::Eq
                        {
                            if let Some(gid) = resolve_alloc_expr(
                                text,
                                toks,
                                match_pos,
                                i + 3,
                                body_close,
                                bump_sources.as_slice(),
                                &mut next_group_id,
                            ) {
                                pending_with_alloc = Some(gid);
                            }
                        }
                    }
                    "for" => {
                        // Distinguish `for x in iter {` from `for<'a>` HRTBs.
                        if !toks.get(i + 1).is_some_and(|t| t.kind == TokenKind::Lt)
                            && let Some((header_end, is_small_const)) =
                                analyze_for_header(text, toks, match_pos, i, body_close, config)
                        {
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
                // - growing `.push` / `.extend*` inside loops (interleaved-bump-vec-push)
                // - `O(N)` collection operations inside non-constant loops (quadratic-loop-op)
                if i > body_open && toks[i - 1].kind == TokenKind::Dot {
                    handle_method_call(
                        text,
                        toks,
                        match_pos,
                        i,
                        body_open,
                        brace_depth,
                        non_const_loop_depth,
                        item,
                        locals.as_mut_slice(),
                        !loops.is_empty(),
                        &mut loop_pushes,
                        out,
                    );
                }

                // Check call sites for `#[blaze::max_complexity(...)]` callee violations.
                if (item.suppress_mask & SUPPRESS_MAX_COMPLEXITY) == 0
                    && let Some(declared) = item.max_complexity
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
            _ => {}
        }

        i += 1;
    }

    loop_pushes.free();
    loops.free();
    using_stack.free();
    locals.free();
    bump_sources.free();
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
            return match_delim(match_pos, i + 3);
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
    let mut j = i + 1;
    let mut pdepth = 0u32;
    // Bounded: scans nested item header up to `{` or `;`.
    while j < body_close {
        match toks[j].kind {
            TokenKind::OpenParen | TokenKind::OpenBracket => pdepth = pdepth.saturating_add(1),
            TokenKind::CloseParen | TokenKind::CloseBracket => pdepth = pdepth.saturating_sub(1),
            TokenKind::Semi if pdepth == 0 => return None,
            TokenKind::OpenBrace if pdepth == 0 => {
                if j > 0 && is_ident(text, toks[j - 1], "const") {
                    if let Some(close) = match_delim(match_pos, j) {
                        j = close + 1;
                        continue;
                    }
                }
                return match_delim(match_pos, j).filter(|&end| end < body_close);
            }
            _ => {}
        }
        j += 1;
    }
    None
}

// ---------------------------------------------------------------------------
// Function signature & `let` binding classification
// ---------------------------------------------------------------------------

fn is_bump_type_name(name: &str) -> bool {
    matches!(name, "Frame" | "Arena" | "Bump" | "BumpAlloc" | "TaskFrame" | "Scratch" | "Alloc")
}

fn is_non_bump_alloc_name(name: &str) -> bool {
    matches!(name, "Heap" | "SystemHeap" | "Global" | "Pool" | "Slab" | "heap" | "global")
}

fn is_growable_collection_type(name: &str) -> bool {
    matches!(
        name,
        "Vec"
            | "AVec"
            | "FrameVec"
            | "UnmanagedVec"
            | "CompactVec"
            | "SmallVec"
            | "String"
            | "AString"
            | "FrameString"
            | "Soa"
            | "FrameSoa"
            | "UnmanagedSoa"
            | "Map"
            | "Set"
            | "OrderMap"
            | "OrderSet"
            | "HashMap"
            | "HashSet"
            | "ByHash"
            | "BTreeMap"
            | "VecDeque"
            | "ADeque"
            | "Buckets"
            | "Lists"
    )
}

fn is_explicit_bump_collection_type(name: &str) -> bool {
    matches!(name, "FrameVec" | "FrameString" | "FrameSoa")
}

fn is_linear_seq_type_name(name: &str) -> bool {
    matches!(
        name,
        "Vec"
            | "AVec"
            | "StdVec"
            | "FrameVec"
            | "UnmanagedVec"
            | "CompactVec"
            | "SmallVec"
            | "FixedVec"
            | "VecDeque"
            | "ADeque"
    )
}

fn is_map_or_set_type_name(name: &str) -> bool {
    matches!(
        name,
        "HashMap"
            | "BTreeMap"
            | "IndexMap"
            | "ByHash"
            | "SharedMap"
            | "FxHashMap"
            | "AHashMap"
            | "DashMap"
            | "SlotMap"
            | "Slab"
            | "Map"
            | "OrderMap"
            | "FlatMap"
            | "GenMap"
            | "HashSet"
            | "BTreeSet"
            | "IndexSet"
            | "ByHashSet"
            | "FxHashSet"
            | "AHashSet"
            | "Set"
            | "OrderSet"
            | "FlatSet"
            | "BitSet"
            | "DenseSet"
            | "SmallSet"
            | "LintSet"
            | "RuleSet"
    )
}

fn is_string_type_name(name: &str) -> bool {
    matches!(name, "str" | "String" | "AString" | "FrameString" | "CompactString" | "Path" | "PathBuf")
}

fn is_map_or_set_var_name(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "maps"
            | "set"
            | "sets"
            | "memo"
            | "cache"
            | "table"
            | "seen"
            | "visited"
            | "bitset"
            | "mask"
            | "bits"
    ) || name.ends_with("_map")
        || name.ends_with("_set")
        || name.ends_with("_memo")
        || name.ends_with("_cache")
        || name.ends_with("_table")
        || name.ends_with("_mask")
        || name.ends_with("_bits")
        || name.ends_with("_bitset")
}

fn is_string_var_name(name: &str) -> bool {
    matches!(
        name,
        "s" | "str" | "text" | "line" | "msg" | "path" | "name" | "src" | "haystack" | "input"
    ) || name.ends_with("_str")
        || name.ends_with("_text")
        || name.ends_with("_path")
        || name.ends_with("_name")
}

fn parse_fn_signature(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    sig_start: usize,
    body_open: usize,
    bump_sources: &mut Vec<BumpSource>,
    locals: &mut Vec<LocalVar>,
    using_stack: &mut Vec<UsingAllocFrame>,
    next_group_id: &mut u32,
) using alloc: Alloc<'_> {
    // 1. Find parameter list `(...)` (skipping leading `<...>` generic params).
    let mut at = sig_start;
    if at < body_open && toks[at].kind == TokenKind::Lt {
        at = skip_angle_group(toks, at, body_open);
    }
    if at < body_open && toks[at].kind == TokenKind::OpenParen {
        if let Some(params_close) = match_delim(match_pos, at) {
            parse_param_list(
                text,
                toks,
                match_pos,
                at + 1,
                params_close,
                bump_sources,
                locals,
                next_group_id,
            );
            at = params_close + 1;
        }
    }

    // 2. Scan the rest of the signature for `using alloc: Alloc<'_>` / `using (alloc: ...)`.
    // Bounded: walks tokens between `)` and `{`.
    while at < body_open {
        if is_ident(text, toks[at], "using") {
            let mut u = at + 1;
            let u_end = if u < body_open && toks[u].kind == TokenKind::OpenParen {
                match_delim(match_pos, u).unwrap_or(body_open)
            } else {
                body_open
            };
            if u < body_open && toks[u].kind == TokenKind::OpenParen {
                u += 1;
            }
            // Scan capability bindings `<name>: <Type>` inside `using`.
            while u + 2 < u_end {
                if toks[u].kind == TokenKind::Ident && toks[u + 1].kind == TokenKind::Colon {
                    let cap_span = Span::new(toks[u].start, toks[u].end);
                    let cap_name = text_slice(text, cap_span);
                    let ty_name = last_path_segment_at(text, toks, u + 2, u_end);
                    let is_bump = ty_name.is_some_and(is_bump_type_name)
                        || (cap_name == "alloc" && !ty_name.is_some_and(is_non_bump_alloc_name));
                    if is_bump {
                        let gid = *next_group_id;
                        *next_group_id = next_group_id.saturating_add(1);
                        bump_sources.push(BumpSource {
                            name_hash: fnv1a_64(cap_name.as_bytes()),
                            name_span: cap_span,
                            group_id: gid,
                            is_bump: true,
                            scope_depth: 0,
                        });
                        using_stack.push(UsingAllocFrame { brace_depth: 0, group_id: gid });
                    }
                }
                u += 1;
            }
            break;
        }
        at += 1;
    }
}

fn parse_param_list(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    start: usize,
    end: usize,
    bump_sources: &mut Vec<BumpSource>,
    locals: &mut Vec<LocalVar>,
    next_group_id: &mut u32,
) using alloc: Alloc<'_> {
    let mut i = start;
    // Bounded: walks parameters separated by top-level `,`.
    while i < end {
        if i < end && is_ident(text, toks[i], "mut") {
            i += 1;
        }
        if i + 2 < end && toks[i].kind == TokenKind::Ident && toks[i + 1].kind == TokenKind::Colon {
            let name_span = Span::new(toks[i].start, toks[i].end);
            let name = text_slice(text, name_span);
            let ty_start = i + 2;
            let ty_end = find_top_level_comma(toks, match_pos, ty_start, end);
            let ty_seg = last_path_segment_at(text, toks, ty_start, ty_end);
            if let Some(seg) = ty_seg {
                if is_bump_type_name(seg) {
                    let gid = *next_group_id;
                    *next_group_id = next_group_id.saturating_add(1);
                    bump_sources.push(BumpSource {
                        name_hash: fnv1a_64(name.as_bytes()),
                        name_span,
                        group_id: gid,
                        is_bump: true,
                        scope_depth: 0,
                    });
                } else if is_non_bump_alloc_name(seg) {
                    let gid = *next_group_id;
                    *next_group_id = next_group_id.saturating_add(1);
                    bump_sources.push(BumpSource {
                        name_hash: fnv1a_64(name.as_bytes()),
                        name_span,
                        group_id: gid,
                        is_bump: false,
                        scope_depth: 0,
                    });
                }
            }
            let kind = classify_type_tokens(text, toks, match_pos, ty_start, ty_end);
            if kind != LocalKind::Other {
                locals.push(LocalVar {
                    name_hash: fnv1a_64(name.as_bytes()),
                    name_span,
                    decl_tok: 0,
                    scope_depth: 0,
                    active: true,
                    kind,
                    bump_group: None,
                    preallocated: true,
                    prealloc_depth: 0,
                });
            }
            i = if ty_end < end { ty_end + 1 } else { end };
            continue;
        }
        i = find_top_level_comma(toks, match_pos, i, end);
        if i < end {
            i += 1;
        }
    }
}

fn skip_angle_group(toks: &[Tok], open_lt: usize, limit: usize) -> usize {
    let mut depth = 0u32;
    let mut k = open_lt;
    // Bounded: scans angle brackets up to `limit`.
    while k < limit {
        match toks[k].kind {
            TokenKind::Lt => depth = depth.saturating_add(1),
            TokenKind::Gt => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return k + 1;
                }
            }
            _ => {}
        }
        k += 1;
    }
    limit
}

fn find_top_level_comma(toks: &[Tok], match_pos: &[u32], start: usize, end: usize) -> usize {
    let mut k = start;
    let mut angle = 0u32;
    // Bounded: jumps over matched delimiters in O(1).
    while k < end {
        match toks[k].kind {
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                if let Some(close) = match_delim(match_pos, k) {
                    k = close + 1;
                    continue;
                }
            }
            TokenKind::Lt => angle = angle.saturating_add(1),
            TokenKind::Gt => angle = angle.saturating_sub(1),
            TokenKind::Comma if angle == 0 => return k,
            _ => {}
        }
        k += 1;
    }
    end
}

fn last_path_segment_at<'t>(text: &'t str, toks: &[Tok], mut at: usize, limit: usize) -> Option<&'t str> {
    // Strip leading `&`, lifetimes, `mut`, `uniq`, `dyn`.
    while at < limit {
        match toks[at].kind {
            TokenKind::And | TokenKind::Lifetime { .. } | TokenKind::RawLifetime => at += 1,
            TokenKind::Ident
                if matches!(tok_str(text, toks[at]), "mut" | "uniq" | "dyn" | "impl") =>
            {
                at += 1;
            }
            _ => break,
        }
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

fn classify_type_tokens(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    mut at: usize,
    limit: usize,
) -> LocalKind {
    while at < limit {
        match toks[at].kind {
            TokenKind::And | TokenKind::Lifetime { .. } | TokenKind::RawLifetime => at += 1,
            TokenKind::Ident if matches!(tok_str(text, toks[at]), "mut" | "uniq") => at += 1,
            _ => break,
        }
    }
    if at >= limit {
        return LocalKind::Other;
    }
    // Unsized slice `&[T]` (no top-level `;` inside `[..]` — fixed arrays `[T; N]` are O(1)).
    if toks[at].kind == TokenKind::OpenBracket {
        if let Some(close) = match_delim(match_pos, at) {
            let mut k = at + 1;
            let mut depth = 0u32;
            while k < close {
                match toks[k].kind {
                    TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                        depth = depth.saturating_add(1);
                    }
                    TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                        depth = depth.saturating_sub(1);
                    }
                    TokenKind::Semi if depth == 0 => return LocalKind::Other,
                    _ => {}
                }
                k += 1;
            }
            return LocalKind::LinearSeq;
        }
        return LocalKind::Other;
    }
    match last_path_segment_at(text, toks, at, limit) {
        Some(seg) if is_linear_seq_type_name(seg) => LocalKind::LinearSeq,
        Some(seg) if is_map_or_set_type_name(seg) => LocalKind::MapOrSet,
        Some(seg) if is_string_type_name(seg) => LocalKind::StringLike,
        _ => LocalKind::Other,
    }
}

fn parse_let_binding(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    let_idx: usize,
    body_close: usize,
    brace_depth: u32,
    active_using_alloc: Option<u32>,
    bump_sources: &mut Vec<BumpSource>,
    locals: &mut Vec<LocalVar>,
    next_group_id: &mut u32,
) using alloc: Alloc<'_> {
    let mut at = let_idx + 1;
    if at < body_close && is_ident(text, toks[at], "mut") {
        at += 1;
    }
    if at >= body_close || toks[at].kind != TokenKind::Ident {
        return;
    }
    let name_span = Span::new(toks[at].start, toks[at].end);
    let name = text_slice(text, name_span);
    at += 1;

    // Optional `: Type`.
    let mut ty_kind = LocalKind::Other;
    let mut ty_type_name: Option<&str> = None;
    if at < body_close && toks[at].kind == TokenKind::Colon {
        let ty_start = at + 1;
        let mut k = ty_start;
        let mut depth = 0u32;
        let mut angle = 0u32;
        while k < body_close {
            match toks[k].kind {
                TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                    depth = depth.saturating_add(1);
                }
                TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                    depth = depth.saturating_sub(1);
                }
                TokenKind::Lt => angle = angle.saturating_add(1),
                TokenKind::Gt => angle = angle.saturating_sub(1),
                TokenKind::Eq | TokenKind::Semi if depth == 0 && angle == 0 => break,
                _ => {}
            }
            k += 1;
        }
        ty_kind = classify_type_tokens(text, toks, match_pos, ty_start, k);
        ty_type_name = last_path_segment_at(text, toks, ty_start, k);
        at = k;
    }

    if at >= body_close || toks[at].kind != TokenKind::Eq {
        if ty_kind != LocalKind::Other {
            locals.push(LocalVar {
                name_hash: fnv1a_64(name.as_bytes()),
                name_span,
                decl_tok: u32::try_from(let_idx).unwrap_or(u32::MAX),
                scope_depth: brace_depth,
                active: true,
                kind: ty_kind,
                bump_group: None,
                preallocated: true,
                prealloc_depth: brace_depth,
            });
        }
        return;
    }
    let init_start = at + 1;
    let init_end = find_stmt_semi(toks, match_pos, init_start, body_close);

    // Check if this `let` creates or aliases a bump allocator (`let frame = Frame::new(...)`,
    // `let alloc = frame.alloc()`, `let heap = Heap::new()`).
    if check_bump_source_init(
        text,
        toks,
        match_pos,
        name_span,
        ty_type_name,
        init_start,
        init_end,
        brace_depth,
        bump_sources,
        next_group_id,
    ) {
        return;
    }

    // Classify collection constructor on the RHS.
    let (init_kind, init_type_name, ctor_name, args_open) =
        parse_ctor_call(text, toks, match_pos, init_start, init_end);

    let effective_kind = if ty_kind != LocalKind::Other { ty_kind } else { init_kind };
    let effective_type = match init_type_name {
        Some("Default") | None => ty_type_name,
        some => some,
    };

    let mut bump_group: Option<u32> = None;
    let mut preallocated = false;

    if let Some(ctor) = ctor_name
        && let Some(open_p) = args_open
        && let Some(close_p) = match_delim(match_pos, open_p)
    {
        let is_collection = effective_type.is_some_and(is_growable_collection_type)
            || matches!(effective_kind, LocalKind::LinearSeq | LocalKind::MapOrSet | LocalKind::StringLike);
        if is_collection {
            match ctor {
                "new_in" | "new_in_frame" => {
                    bump_group = resolve_alloc_expr(
                        text,
                        toks,
                        match_pos,
                        open_p + 1,
                        close_p,
                        bump_sources.as_slice(),
                        next_group_id,
                    );
                    if bump_group.is_none()
                        && effective_type.is_some_and(is_explicit_bump_collection_type)
                    {
                        bump_group = Some(0);
                    }
                    preallocated = false;
                }
                "with_capacity_in" | "try_with_capacity_in" => {
                    let comma = find_top_level_comma(toks, match_pos, open_p + 1, close_p);
                    preallocated = !is_single_zero_arg(text, toks, open_p + 1, comma);
                    if comma + 1 < close_p {
                        bump_group = resolve_alloc_expr(
                            text,
                            toks,
                            match_pos,
                            comma + 1,
                            close_p,
                            bump_sources.as_slice(),
                            next_group_id,
                        );
                    }
                }
                "with_capacity" | "try_with_capacity" => {
                    preallocated = !is_single_zero_arg(text, toks, open_p + 1, close_p);
                    if let Some(gid) = active_using_alloc {
                        bump_group = Some(gid);
                    } else if effective_type.is_some_and(is_explicit_bump_collection_type) {
                        bump_group = Some(0);
                    }
                }
                "new" | "default" => {
                    preallocated = false;
                    if let Some(gid) = active_using_alloc {
                        bump_group = Some(gid);
                    } else if effective_type.is_some_and(is_explicit_bump_collection_type) {
                        bump_group = Some(0);
                    }
                }
                "from_slice_in" | "from_elem_in" | "from_slice" | "from_elem" => {
                    preallocated = true;
                    if let Some(gid) = active_using_alloc {
                        bump_group = Some(gid);
                    }
                }
                _ => {}
            }
        }
    }

    if effective_kind != LocalKind::Other || bump_group.is_some() {
        locals.push(LocalVar {
            name_hash: fnv1a_64(name.as_bytes()),
            name_span,
            decl_tok: u32::try_from(let_idx).unwrap_or(u32::MAX),
            scope_depth: brace_depth,
            active: true,
            kind: effective_kind,
            bump_group,
            preallocated,
            prealloc_depth: brace_depth,
        });
    }
}

fn find_stmt_semi(toks: &[Tok], match_pos: &[u32], start: usize, limit: usize) -> usize {
    let mut k = start;
    // Bounded: jumps over matched delimiters in O(1).
    while k < limit {
        match toks[k].kind {
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                if let Some(close) = match_delim(match_pos, k) {
                    k = close + 1;
                    continue;
                }
            }
            TokenKind::Semi => return k,
            _ => {}
        }
        k += 1;
    }
    limit
}

fn is_single_zero_arg(text: &str, toks: &[Tok], start: usize, end: usize) -> bool {
    start + 1 == end && is_zero_int_tok(text, toks[start])
}

fn check_bump_source_init(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    name_span: Span,
    ty_type_name: Option<&str>,
    init_start: usize,
    init_end: usize,
    brace_depth: u32,
    bump_sources: &mut Vec<BumpSource>,
    next_group_id: &mut u32,
) -> bool using alloc: Alloc<'_> {
    let name = text_slice(text, name_span);
    let name_hash = fnv1a_64(name.as_bytes());
    if let Some(ty) = ty_type_name {
        if is_non_bump_alloc_name(ty) {
            let gid = *next_group_id;
            *next_group_id = next_group_id.saturating_add(1);
            bump_sources.push(BumpSource {
                name_hash,
                name_span,
                group_id: gid,
                is_bump: false,
                scope_depth: brace_depth,
            });
            return true;
        }
    }

    // Check `let frame = Frame::new(...)` / `Arena::new(...)` / `Bump::new(...)` / `Heap::new(...)`.
    let (_, ctor_ty, ctor_fn, _) = parse_ctor_call(text, toks, match_pos, init_start, init_end);
    if let Some(ty) = ctor_ty {
        if is_non_bump_alloc_name(ty) {
            let gid = *next_group_id;
            *next_group_id = next_group_id.saturating_add(1);
            bump_sources.push(BumpSource {
                name_hash,
                name_span,
                group_id: gid,
                is_bump: false,
                scope_depth: brace_depth,
            });
            return true;
        }
        if is_bump_type_name(ty) && ctor_fn.is_some() {
            let gid = *next_group_id;
            *next_group_id = next_group_id.saturating_add(1);
            bump_sources.push(BumpSource {
                name_hash,
                name_span,
                group_id: gid,
                is_bump: true,
                scope_depth: brace_depth,
            });
            return true;
        }
    }

    // Check alias: `let alloc = frame.alloc();` / `let a = arena.bump();` / `let a = alloc;`.
    if init_start < init_end {
        let is_alloc_alias_expr = toks[init_start..init_end]
            .iter()
            .any(|t| is_ident(text, *t, "alloc") || is_ident(text, *t, "as_alloc") || is_ident(text, *t, "bump"))
            || ty_type_name.is_some_and(is_bump_type_name);
        if is_alloc_alias_expr {
            if let Some(src_gid) = resolve_alloc_expr(
                text,
                toks,
                match_pos,
                init_start,
                init_end,
                bump_sources.as_slice(),
                next_group_id,
            ) {
                bump_sources.push(BumpSource {
                    name_hash,
                    name_span,
                    group_id: src_gid,
                    is_bump: true,
                    scope_depth: brace_depth,
                });
                return true;
            }
            if is_non_bump_expr(text, toks, init_start, init_end, bump_sources.as_slice()) {
                let gid = *next_group_id;
                *next_group_id = next_group_id.saturating_add(1);
                bump_sources.push(BumpSource {
                    name_hash,
                    name_span,
                    group_id: gid,
                    is_bump: false,
                    scope_depth: brace_depth,
                });
                return true;
            }
        }
    }

    false
}

fn is_non_bump_expr(
    text: &str,
    toks: &[Tok],
    mut start: usize,
    end: usize,
    bump_sources: &[BumpSource],
) -> bool {
    while start < end
        && (toks[start].kind == TokenKind::And
            || (toks[start].kind == TokenKind::Ident
                && matches!(tok_str(text, toks[start]), "mut" | "uniq")))
    {
        start += 1;
    }
    if start >= end || toks[start].kind != TokenKind::Ident {
        return false;
    }
    let root = tok_str(text, toks[start]);
    if is_non_bump_alloc_name(root) {
        return true;
    }
    let h = fnv1a_64(root.as_bytes());
    let mut k = bump_sources.len();
    while k > 0 {
        k -= 1;
        let bs = bump_sources[k];
        if bs.name_hash == h && text_slice(text, bs.name_span) == root {
            return !bs.is_bump;
        }
    }
    false
}

/// Resolves an allocator argument expression (such as `alloc`, `frame.alloc()`, `&arena`,
/// `cx.frame.alloc()`) to a canonical bump-arena group ID, returning `None` for known non-bump
/// allocators (`Heap`, `Global`, `SystemHeap`, etc.).
fn resolve_alloc_expr(
    text: &str,
    toks: &[Tok],
    _match_pos: &[u32],
    mut start: usize,
    mut end: usize,
    bump_sources: &[BumpSource],
    next_group_id: &mut u32,
) -> Option<u32> {
    // Strip leading `&`, `mut`, `uniq`.
    while start < end
        && (toks[start].kind == TokenKind::And
            || (toks[start].kind == TokenKind::Ident
                && matches!(tok_str(text, toks[start]), "mut" | "uniq")))
    {
        start += 1;
    }
    // Strip trailing `.alloc()` / `.as_alloc()` / `.bump()` / `.handle()`.
    while end >= start + 4
        && toks[end - 1].kind == TokenKind::CloseParen
        && toks[end - 2].kind == TokenKind::OpenParen
        && toks[end - 3].kind == TokenKind::Ident
        && matches!(tok_str(text, toks[end - 3]), "alloc" | "as_alloc" | "bump" | "handle")
        && toks[end - 4].kind == TokenKind::Dot
    {
        end -= 4;
    }
    if start >= end {
        return None;
    }
    // Check single-identifier root against declared `bump_sources` first.
    if start + 1 == end && toks[start].kind == TokenKind::Ident {
        let name = tok_str(text, toks[start]);
        if is_non_bump_alloc_name(name) {
            return None;
        }
        let h = fnv1a_64(name.as_bytes());
        let mut k = bump_sources.len();
        while k > 0 {
            k -= 1;
            let bs = bump_sources[k];
            if bs.name_hash == h && text_slice(text, bs.name_span) == name {
                return bs.is_bump.then_some(bs.group_id);
            }
        }
        if matches!(name, "alloc" | "frame" | "arena" | "bump" | "scratch")
            || name.ends_with("_frame")
            || name.ends_with("_arena")
            || name.ends_with("_bump")
        {
            // Derive a deterministic group ID from the root name hash (high bit set so it never
            // collides with sequential declared group IDs).
            let gid = (u32::try_from(h & 0x3FFF_FFFF).unwrap_or(1)) | 0x4000_0000;
            return Some(gid);
        }
        return None;
    }

    // Dotted path such as `cx.frame` or `self.arena`: check if any segment names a bump arena
    // and none names a non-bump heap.
    let mut saw_bump_seg = false;
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    let mut k = start;
    while k < end {
        if toks[k].kind == TokenKind::Ident {
            let seg = tok_str(text, toks[k]);
            if is_non_bump_alloc_name(seg) {
                return None;
            }
            if matches!(seg, "frame" | "arena" | "bump" | "scratch" | "alloc")
                || seg.ends_with("_frame")
                || seg.ends_with("_arena")
                || seg.ends_with("_bump")
            {
                saw_bump_seg = true;
            }
            hash ^= fnv1a_64(seg.as_bytes());
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        k += 1;
    }
    if saw_bump_seg {
        let _ = next_group_id;
        let gid = (u32::try_from(hash & 0x3FFF_FFFF).unwrap_or(1)) | 0x4000_0000;
        return Some(gid);
    }
    None
}

/// Parses a constructor expression such as `blaze_own::AVec::<u8>::new_in(alloc)` or
/// `Vec::with_capacity(n)` or `vec![...]`.
fn parse_ctor_call<'t>(
    text: &'t str,
    toks: &[Tok],
    _match_pos: &[u32],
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
        // the owning type (e.g. `Vec` in `blaze_own::cap::Vec::new_in(...)`).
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

    let kind = match type_seg {
        Some(s) if is_linear_seq_type_name(s) => LocalKind::LinearSeq,
        Some(s) if is_map_or_set_type_name(s) => LocalKind::MapOrSet,
        Some(s) if is_string_type_name(s) => LocalKind::StringLike,
        _ => LocalKind::Other,
    };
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
) -> Option<(usize, bool)> {
    let mut k = for_idx + 1;
    let mut in_idx: Option<usize> = None;
    let mut pdepth = 0u32;
    let mut brace_idx: Option<usize> = None;
    // Bounded: scans tokens from `for` to the loop body `{`.
    while k < body_close {
        match toks[k].kind {
            TokenKind::OpenParen | TokenKind::OpenBracket => pdepth = pdepth.saturating_add(1),
            TokenKind::CloseParen | TokenKind::CloseBracket => pdepth = pdepth.saturating_sub(1),
            TokenKind::Semi if pdepth == 0 => return None,
            TokenKind::Ident if pdepth == 0 && in_idx.is_none() && tok_str(text, toks[k]) == "in" => {
                in_idx = Some(k);
            }
            TokenKind::OpenBrace if pdepth == 0 => {
                brace_idx = Some(k);
                break;
            }
            _ => {}
        }
        k += 1;
    }
    let in_at = in_idx?;
    let brace_at = brace_idx?;
    let iter_start = in_at + 1;
    let iter_end = brace_at;
    let is_small_const = is_small_const_iter(text, toks, match_pos, iter_start, iter_end, config);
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
) -> bool {
    // Strip wrapping parens `((0..16))`.
    while start + 1 < end
        && toks[start].kind == TokenKind::OpenParen
        && match_delim(match_pos, start) == Some(end - 1)
    {
        start += 1;
        end -= 1;
    }
    if start >= end {
        return false;
    }

    // Inline array literal `[a, b, c]` or `&[a, b, c]`.
    let arr_start = if toks[start].kind == TokenKind::And { start + 1 } else { start };
    if arr_start < end
        && toks[arr_start].kind == TokenKind::OpenBracket
        && match_delim(match_pos, arr_start) == Some(end - 1)
    {
        let mut count = 0u64;
        let mut has_elem = false;
        let mut k = arr_start + 1;
        while k + 1 < end {
            match toks[k].kind {
                TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                    has_elem = true;
                    if let Some(close) = match_delim(match_pos, k) {
                        k = close + 1;
                        continue;
                    }
                }
                TokenKind::Comma => {
                    if has_elem {
                        count = count.saturating_add(1);
                        has_elem = false;
                    }
                }
                _ => {
                    has_elem = true;
                }
            }
            k += 1;
        }
        if has_elem {
            count = count.saturating_add(1);
        }
        return count <= config.small_const_loop_bound;
    }

    // Constant range `<lo>..<hi>` or `<lo>..=<hi>` (with optional `.rev()`).
    let range_end = if end >= start + 4
        && toks[end - 1].kind == TokenKind::CloseParen
        && toks[end - 2].kind == TokenKind::OpenParen
        && is_ident(text, toks[end - 3], "rev")
        && toks[end - 4].kind == TokenKind::Dot
    {
        let mut r_end = end - 4;
        if start + 1 < r_end
            && toks[start].kind == TokenKind::OpenParen
            && match_delim(match_pos, start) == Some(r_end - 1)
        {
            start += 1;
            r_end -= 1;
        }
        r_end
    } else {
        end
    };

    // Match `<int> . . <int>` (4 tokens) or `<int> . . = <int>` (5 tokens).
    if range_end == start + 4
        && toks[start + 1].kind == TokenKind::Dot
        && toks[start + 2].kind == TokenKind::Dot
        && toks[start + 1].end == toks[start + 2].start
    {
        if let (Some(lo), Some(hi)) = (
            parse_uint_lit(tok_str(text, toks[start])),
            parse_uint_lit(tok_str(text, toks[start + 3])),
        ) {
            return hi.saturating_sub(lo) <= config.small_const_loop_bound;
        }
    }
    if range_end == start + 5
        && toks[start + 1].kind == TokenKind::Dot
        && toks[start + 2].kind == TokenKind::Dot
        && toks[start + 3].kind == TokenKind::Eq
        && toks[start + 1].end == toks[start + 2].start
        && toks[start + 2].end == toks[start + 3].start
    {
        if let (Some(lo), Some(hi)) = (
            parse_uint_lit(tok_str(text, toks[start])),
            parse_uint_lit(tok_str(text, toks[start + 4])),
        ) {
            let trips = if hi >= lo { hi - lo + 1 } else { 0 };
            return trips <= config.small_const_loop_bound;
        }
    }

    false
}

fn find_local_idx(text: &str, locals: &[LocalVar], name: &str) -> Option<usize> {
    let h = fnv1a_64(name.as_bytes());
    let mut k = locals.len();
    while k > 0 {
        k -= 1;
        let lv = locals[k];
        if lv.active && lv.name_hash == h && text_slice(text, lv.name_span) == name {
            return Some(k);
        }
    }
    None
}

fn handle_method_call(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    method_idx: usize,
    body_open: usize,
    brace_depth: u32,
    non_const_loop_depth: u32,
    item: FnItem<'_>,
    locals: &mut [LocalVar],
    in_any_loop: bool,
    loop_pushes: &mut Vec<LoopPush>,
    out: &mut Vec<ComplexityFinding>,
) using alloc: Alloc<'_> {
    let method = tok_str(text, toks[method_idx]);
    // Locate call `(` (allowing turbofish `::<...>`).
    let mut paren_idx = method_idx + 1;
    if paren_idx + 2 < toks.len()
        && is_double_colon(toks, paren_idx)
        && toks[paren_idx + 2].kind == TokenKind::Lt
    {
        paren_idx = skip_angle_group(toks, paren_idx + 2, toks.len());
    }
    if paren_idx >= toks.len() || toks[paren_idx].kind != TokenKind::OpenParen {
        return;
    }
    let Some(close_paren) = match_delim(match_pos, paren_idx) else { return };
    let dot_idx = method_idx - 1;

    // 1. Dominating `.reserve(...)` / `.reserve_exact(...)` / `.try_reserve*(...)` on a local
    //    bump collection before a loop marks it preallocated.
    if matches!(method, "reserve" | "reserve_exact" | "try_reserve" | "try_reserve_exact" | "reserve_in")
        && dot_idx > body_open
        && toks[dot_idx - 1].kind == TokenKind::Ident
        && !is_single_zero_arg(text, toks, paren_idx + 1, close_paren)
    {
        let recv_name = tok_str(text, toks[dot_idx - 1]);
        if let Some(lidx) = find_local_idx(text, locals, recv_name)
            && !in_any_loop
        {
            locals[lidx].preallocated = true;
            locals[lidx].prealloc_depth = brace_depth;
        }
    }

    // 2. Interleaved bump-arena growth check inside loops.
    if in_any_loop
        && matches!(
            method,
            "push"
                | "try_push"
                | "push_in"
                | "push_str"
                | "extend"
                | "extend_from_slice"
                | "append"
                | "insert"
                | "insert_shift"
        )
        && dot_idx > body_open
        && toks[dot_idx - 1].kind == TokenKind::Ident
    {
        // Only direct local variable receiver `<var>.push(...)` (not `self.a.push`).
        let is_direct_local =
            dot_idx < body_open + 2 || toks[dot_idx - 2].kind != TokenKind::Dot;
        if is_direct_local {
            let recv_name = tok_str(text, toks[dot_idx - 1]);
            if let Some(lidx) = find_local_idx(text, locals, recv_name) {
                let lv = locals[lidx];
                if let Some(gid) = lv.bump_group {
                    if let Ok(var_u32) = u32::try_from(lidx) {
                        loop_pushes.push(LoopPush { var_idx: var_u32, bump_group: gid });
                    }
                }
            }
        }
    }

    // 3. Quadratic `O(N)` collection operations inside a non-constant loop.
    if non_const_loop_depth == 0 || (item.suppress_mask & SUPPRESS_QUADRATIC) != 0 {
        return;
    }

    // 3a. Always-linear shifts (`insert_shift`, `remove_shift`, `insert_slice_shift`,
    //     `try_insert_slice_shift`) and `scan_for`.
    if matches!(
        method,
        "insert_shift" | "remove_shift" | "insert_slice_shift" | "try_insert_slice_shift" | "scan_for"
    ) {
        out.push(ComplexityFinding {
            kind: ComplexityLintKind::QuadraticLoopOp,
            range: Span::new(toks[method_idx].start, toks[close_paren].end),
            fn_name: item.name_span,
            observed: non_const_loop_depth,
            limit: 0,
        });
        return;
    }

    // 3b. `.remove(0)` or `.insert(0, ...)` on non-Map/Set receivers.
    if method == "remove" && is_single_zero_arg(text, toks, paren_idx + 1, close_paren) {
        if !receiver_is_map_or_set(text, toks, dot_idx, body_open, locals) {
            out.push(ComplexityFinding {
                kind: ComplexityLintKind::QuadraticLoopOp,
                range: Span::new(toks[method_idx].start, toks[close_paren].end),
                fn_name: item.name_span,
                observed: non_const_loop_depth,
                limit: 0,
            });
        }
        return;
    }
    if method == "insert" {
        let first_comma = find_top_level_comma(toks, match_pos, paren_idx + 1, close_paren);
        if is_single_zero_arg(text, toks, paren_idx + 1, first_comma)
            && !receiver_is_map_or_set(text, toks, dot_idx, body_open, locals)
        {
            out.push(ComplexityFinding {
                kind: ComplexityLintKind::QuadraticLoopOp,
                range: Span::new(toks[method_idx].start, toks[close_paren].end),
                fn_name: item.name_span,
                observed: non_const_loop_depth,
                limit: 0,
            });
        }
        return;
    }

    // 3c. `.contains(...)` on non-Map/Set, non-Range, non-ArrayLit, non-String receivers.
    if method == "contains" {
        if receiver_is_array_literal(text, toks, match_pos, dot_idx)
            || receiver_is_range_or_str_lit(text, toks, match_pos, dot_idx)
            || arg_is_str_or_char_lit(toks, paren_idx + 1, close_paren)
            || receiver_is_map_or_set(text, toks, dot_idx, body_open, locals)
            || receiver_is_string_like(text, toks, dot_idx, body_open, locals)
        {
            return;
        }
        out.push(ComplexityFinding {
            kind: ComplexityLintKind::QuadraticLoopOp,
            range: Span::new(toks[method_idx].start, toks[close_paren].end),
            fn_name: item.name_span,
            observed: non_const_loop_depth,
            limit: 0,
        });
        return;
    }

    // 3d. Direct `.position(...)` or `.rposition(...)` (not on inline array literals).
    if matches!(method, "position" | "rposition") {
        if !chain_root_is_array_literal(text, toks, match_pos, dot_idx) {
            out.push(ComplexityFinding {
                kind: ComplexityLintKind::QuadraticLoopOp,
                range: Span::new(toks[method_idx].start, toks[close_paren].end),
                fn_name: item.name_span,
                observed: non_const_loop_depth,
                limit: 0,
            });
        }
        return;
    }

    // 3e. `.iter().find(...)` / `.iter().any(...)` / `.iter_mut().find(...)` /
    //     `.into_iter().find(...)` / `.iter().rev().find(...)`.
    if matches!(method, "find" | "any") {
        if let Some(iter_dot) = preceding_iter_chain_dot(text, toks, match_pos, dot_idx)
            && !receiver_is_array_literal(text, toks, match_pos, iter_dot)
        {
            out.push(ComplexityFinding {
                kind: ComplexityLintKind::QuadraticLoopOp,
                range: Span::new(toks[iter_dot + 1].start, toks[close_paren].end),
                fn_name: item.name_span,
                observed: non_const_loop_depth,
                limit: 0,
            });
        }
    }
}

/// Finalizes `interleaved-bump-vec-push` when closing a loop frame.
/// Returns a bitmask of bump group indices reported by this loop (so enclosing loops avoid
/// duplicate findings for the exact same bump arena unless they add more distinct collections).
fn finalize_loop_bump_pushes(
    frame: LoopFrame,
    locals: &[LocalVar],
    loop_pushes: &[LoopPush],
    item: FnItem<'_>,
    out: &mut Vec<ComplexityFinding>,
) -> u64 using alloc: Alloc<'_> {
    if (item.suppress_mask & SUPPRESS_INTERLEAVED) != 0 {
        return 0;
    }
    let start = frame.pushes_start.widen_to::<usize>();
    if start >= loop_pushes.len() {
        return 0;
    }

    // Collect distinct `(bump_group, var_idx)` pairs for un-preallocated collections declared
    // OUTSIDE this loop (`decl_tok < frame.body_open`).
    let mut pairs = Vec::<(u32, u32)>::with_capacity(loop_pushes.len() - start);
    let mut k = start;
    // Bounded: single linear scan over this loop's recorded pushes.
    while k < loop_pushes.len() {
        let p = loop_pushes[k];
        let v_idx = p.var_idx.widen_to::<usize>();
        if let Some(&lv) = locals.get(v_idx) {
            let dominates_loop = lv.preallocated && lv.prealloc_depth <= frame.enclosing_brace_depth;
            if lv.decl_tok < frame.body_open && !dominates_loop {
                pairs.push((p.bump_group, p.var_idx));
            }
        }
        k += 1;
    }
    if pairs.len() < 2 {
        pairs.free();
        return 0;
    }

    pairs.sort_unstable();
    let mut reported_mask = 0u64;
    let mut idx = 0usize;
    // Bounded: walks sorted `(group, var_idx)` runs once.
    while idx < pairs.len() {
        let gid = pairs[idx].0;
        let mut distinct_vars = 1u32;
        let mut prev_var = pairs[idx].1;
        idx += 1;
        while idx < pairs.len() && pairs[idx].0 == gid {
            if pairs[idx].1 != prev_var {
                distinct_vars = distinct_vars.saturating_add(1);
                prev_var = pairs[idx].1;
            }
            idx += 1;
        }
        let bit = 1u64 << (gid & 63);
        if distinct_vars >= 2 && (frame.child_reported_groups & bit) == 0 {
            out.push(ComplexityFinding {
                kind: ComplexityLintKind::InterleavedBumpVecPush,
                range: frame.header_span,
                fn_name: item.name_span,
                observed: distinct_vars,
                limit: 1,
            });
            reported_mask |= bit;
        }
    }

    pairs.free();
    reported_mask
}

fn receiver_is_map_or_set(
    text: &str,
    toks: &[Tok],
    dot_idx: usize,
    body_open: usize,
    locals: &[LocalVar],
) -> bool {
    if dot_idx <= body_open || toks[dot_idx - 1].kind != TokenKind::Ident {
        return false;
    }
    let name = tok_str(text, toks[dot_idx - 1]);
    if let Some(lidx) = find_local_idx(text, locals, name) {
        return locals[lidx].kind == LocalKind::MapOrSet;
    }
    is_map_or_set_var_name(name)
}

fn receiver_is_string_like(
    text: &str,
    toks: &[Tok],
    dot_idx: usize,
    body_open: usize,
    locals: &[LocalVar],
) -> bool {
    if dot_idx <= body_open || toks[dot_idx - 1].kind != TokenKind::Ident {
        return false;
    }
    let name = tok_str(text, toks[dot_idx - 1]);
    if let Some(lidx) = find_local_idx(text, locals, name) {
        return locals[lidx].kind == LocalKind::StringLike;
    }
    is_string_var_name(name)
}

fn arg_is_str_or_char_lit(toks: &[Tok], start: usize, end: usize) -> bool {
    if start + 1 != end {
        return false;
    }
    matches!(
        toks[start].kind,
        TokenKind::Literal {
            kind: LiteralKind::Str { .. }
                | LiteralKind::RawStr { .. }
                | LiteralKind::ByteStr { .. }
                | LiteralKind::RawByteStr { .. }
                | LiteralKind::Char { .. }
                | LiteralKind::Byte { .. },
            ..
        }
    )
}

fn receiver_is_range_or_str_lit(
    _text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    dot_idx: usize,
) -> bool {
    let Some(prev_idx) = dot_idx.checked_sub(1) else { return false };
    match toks[prev_idx].kind {
        TokenKind::Literal {
            kind: LiteralKind::Str { .. } | LiteralKind::RawStr { .. } | LiteralKind::ByteStr { .. },
            ..
        } => true,
        TokenKind::CloseParen => {
            if let Some(open) = match_delim(match_pos, prev_idx) {
                let mut k = open + 1;
                while k + 1 < prev_idx {
                    if toks[k].kind == TokenKind::Dot
                        && toks[k + 1].kind == TokenKind::Dot
                        && toks[k].end == toks[k + 1].start
                    {
                        return true;
                    }
                    k += 1;
                }
            }
            false
        }
        _ => false,
    }
}

fn receiver_is_array_literal(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    dot_idx: usize,
) -> bool {
    let Some(close_b) = dot_idx.checked_sub(1) else { return false };
    if toks[close_b].kind != TokenKind::CloseBracket {
        return false;
    }
    let Some(open_b) = match_delim(match_pos, close_b) else { return false };
    let Some(prev_idx) = open_b.checked_sub(1) else { return true };
    let prev = toks[prev_idx];
    match prev.kind {
        TokenKind::RawIdent
        | TokenKind::Literal { .. }
        | TokenKind::CloseParen
        | TokenKind::CloseBracket
        | TokenKind::CloseBrace => false,
        TokenKind::Ident => matches!(
            tok_str(text, prev),
            "return"
                | "break"
                | "in"
                | "if"
                | "else"
                | "while"
                | "match"
                | "let"
                | "mut"
                | "ref"
                | "uniq"
                | "const"
                | "static"
        ),
        _ => true,
    }
}

fn chain_root_is_array_literal(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    dot_idx: usize,
) -> bool {
    if receiver_is_array_literal(text, toks, match_pos, dot_idx) {
        return true;
    }
    if let Some(iter_dot) = preceding_iter_chain_dot(text, toks, match_pos, dot_idx) {
        return receiver_is_array_literal(text, toks, match_pos, iter_dot);
    }
    false
}

/// If `toks[..dot_idx]` ends in `.iter()`, `.iter_mut()`, `.into_iter()`, or `.iter().rev()`,
/// returns the index of the leading `.` token before `iter`/`iter_mut`/`into_iter`.
fn preceding_iter_chain_dot(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    mut dot_idx: usize,
) -> Option<usize> {
    // Optionally peel `.rev()` / `.copied()` / `.cloned()` / `.enumerate()`.
    let mut hops = 0u8;
    // Bounded: at most 4 chained zero-arg iterator adapters.
    while hops < 4 {
        let close_p = dot_idx.checked_sub(1)?;
        if toks[close_p].kind != TokenKind::CloseParen {
            return None;
        }
        let open_p = match_delim(match_pos, close_p)?;
        let name_idx = open_p.checked_sub(1)?;
        let prev_dot = name_idx.checked_sub(1)?;
        if toks[prev_dot].kind != TokenKind::Dot || toks[name_idx].kind != TokenKind::Ident {
            return None;
        }
        let name = tok_str(text, toks[name_idx]);
        if matches!(name, "iter" | "iter_mut" | "into_iter") {
            return Some(prev_dot);
        }
        if matches!(name, "rev" | "copied" | "cloned" | "enumerate") {
            dot_idx = prev_dot;
            hops += 1;
            continue;
        }
        return None;
    }
    None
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
        let mut depth = 1usize;
        // Strictly backwards within this statement, skipping matched groups.
        while at > body_open && depth != 0 {
            at -= 1;
            match toks[at].kind {
                TokenKind::Ident if depth == 1 && is_ident(text, toks[at], "as") => trait_start = Some(at + 1),
                TokenKind::Gt if at > 0 && toks[at - 1].kind == TokenKind::Minus => {}
                TokenKind::Gt => depth += 1,
                TokenKind::Lt => depth -= 1,
                TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                    at = match_delim(match_pos, at)?;
                }
                TokenKind::Semi => return None,
                _ => {}
            }
        }
        if depth != 0 {
            return None;
        }
        if at < 3 || !is_double_colon(toks, at - 2) {
            if let Some(start) = trait_start {
                let trait_name = last_path_segment_at(text, toks, start, end)?;
                let ty = last_path_segment_at(text, toks, at + 1, start - 1);
                return Some(match (ty, caller) {
                    (Some("Self"), Owner::Method(ty)) | (Some(ty), _) => {
                        CallOwner::Exact(Owner::TraitImpl { ty, trait_name })
                    }
                    (None, _) => CallOwner::Qualified(trait_name),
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
    // 1. Check built-in known `O(N)` full-store / maintenance operations first.
    let mut k = 0usize;
    // Bounded: fixed 6-entry constant table.
    while k < KNOWN_LINEAR_CALLEES.len() {
        if KNOWN_LINEAR_CALLEES[k] == name {
            return Some(ComplexityClass::ON);
        }
        k += 1;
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
    if paren_idx + 2 < toks.len()
        && is_double_colon(toks, paren_idx)
        && toks[paren_idx + 2].kind == TokenKind::Lt
    {
        paren_idx = skip_angle_group(toks, paren_idx + 2, toks.len());
    }
    if paren_idx >= toks.len() || toks[paren_idx].kind != TokenKind::OpenParen {
        return;
    }
    // Reject `fn name(` declaration headers just in case.
    if ident_idx > body_open && is_ident(text, toks[ident_idx - 1], "fn") {
        return;
    }
    let Some(close_paren) = match_delim(match_pos, paren_idx) else { return };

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
            range: Span::new(tok.start, toks[close_paren].end),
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
            range: Span::new(tok.start, toks[close_paren].end),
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
    use super::*;
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, TestBits, Unit, lint, show_message};

    fn run(src: &str) -> alloc::vec::Vec<ComplexityFinding> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = alloc::vec::Vec::new();
        with alloc = alloc {
            let found = analyze_complexity(src);
            out.extend_from_slice(found.as_slice());
            found.free();
        }
        out
    }

    // ---- 1. interleaved-bump-vec-push (insert_prologue_epilogue 4.2 GiB bug) ----

    #[test]
    fn interleaved_bump_vec_push_catches_insert_prologue_epilogue_bug() {
        let src = concat!(
            "fn insert_prologue_epilogue<'a>(old_insts: &[u32], alloc: Alloc<'a>) {\n",
            "    let mut new_insts = Vec::new_in(alloc);\n",
            "    let mut new_spans = Vec::new_in(alloc);\n",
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
            "fn emit_mir(insts: &[u32]) using alloc: Alloc<'_> {\n",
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
            "    let alloc = frame.alloc();\n",
            "    let mut a = AVec::new_in(frame.alloc());\n",
            "    let mut b = AVec::new_in(alloc);\n",
            "    for &x in insts {\n",
            "        a.push(x);\n",
            "        b.push(x);\n",
            "    }\n",
            "}\n",
        );
        let f2 = run(alias_src);
        assert_eq!(f2.len(), 1, "{f2:?}");
        assert_eq!(f2[0].kind, ComplexityLintKind::InterleavedBumpVecPush);
        assert_eq!(f2[0].observed, 2);

        // `with_capacity_in(0, alloc)` does NOT preallocate!
        let zero_cap_src = concat!(
            "fn zero_cap(insts: &[u32], alloc: Alloc<'_>) {\n",
            "    let mut a = blaze_own::cap::Vec::with_capacity_in(0, alloc);\n",
            "    let mut b = blaze_own::cap::Vec::<u32>::with_capacity_in(0usize, alloc);\n",
            "    for &x in insts {\n",
            "        if x > 0 { let mut tmp = Vec::new_in(alloc); tmp.push(x); }\n",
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
        // 1. Fixed `insert_prologue_epilogue`: both preallocated with `with_capacity_in`.
        let fixed = concat!(
            "fn insert_prologue_epilogue<'a>(old_insts: &[u32], alloc: Alloc<'a>) {\n",
            "    let mut new_insts = Vec::with_capacity_in(old_insts.len() + 16, alloc);\n",
            "    let mut new_spans = Vec::with_capacity_in(old_insts.len() + 16, alloc);\n",
            "    for &inst in old_insts {\n",
            "        new_insts.push(inst);\n",
            "        new_spans.push(inst + 1);\n",
            "    }\n",
            "}\n",
        );
        assert!(run(fixed).is_empty(), "preallocated vecs must pass");

        // 2. Dominating `.reserve(...)` before the loop.
        let reserved = concat!(
            "fn with_reserve(items: &[u32], alloc: Alloc<'_>) {\n",
            "    let mut a = Vec::new_in(alloc);\n",
            "    let mut b = Vec::new_in(alloc);\n",
            "    a.reserve(items.len());\n",
            "    b.reserve_exact(items.len());\n",
            "    for &x in items { a.push(x); b.push(x); }\n",
            "}\n",
        );
        assert!(run(reserved).is_empty(), "dominating reserve must pass");

        // 3. Only ONE un-preallocated vec grows (stays at bump tip and grows in place).
        let single_grow = concat!(
            "fn one_growing(items: &[u32], alloc: Alloc<'_>) {\n",
            "    let mut a = Vec::with_capacity_in(items.len(), alloc);\n",
            "    let mut b = Vec::new_in(alloc);\n",
            "    for &x in items { a.push(x); b.push(x); }\n",
            "}\n",
        );
        assert!(run(single_grow).is_empty(), "single growing bump vec must pass");

        // 4. Two distinct bump arenas (`frame_a` and `frame_b`).
        let distinct_arenas = concat!(
            "fn two_arenas(items: &[u32], frame_a: &Frame, frame_b: &Frame) {\n",
            "    let mut a = AVec::new_in(frame_a.alloc());\n",
            "    let mut b = AVec::new_in(frame_b.alloc());\n",
            "    for &x in items { a.push(x); b.push(x); }\n",
            "}\n",
        );
        assert!(run(distinct_arenas).is_empty(), "distinct arenas must pass");

        // 5. Non-bump `Heap` allocator.
        let heap_alloc = concat!(
            "fn on_heap(items: &[u32], heap: &Heap) {\n",
            "    let mut a = Vec::new_in(heap.alloc());\n",
            "    let mut b = Vec::new_in(heap.alloc());\n",
            "    for &x in items { a.push(x); b.push(x); }\n",
            "}\n",
        );
        assert!(run(heap_alloc).is_empty(), "Heap allocator must pass");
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
        let quads: alloc::vec::Vec<_> = findings
            .iter()
            .filter(|f| f.kind == ComplexityLintKind::QuadraticLoopOp)
            .collect();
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

    // ---- 3. max-complexity-attr ----

    #[test]
    fn max_complexity_attr_parser() {
        assert_eq!(parse_max_complexity_attr("O(1)"), Some(ComplexityClass::O1));
        assert_eq!(parse_max_complexity_attr(" O( 1 ) "), Some(ComplexityClass::O1));
        assert_eq!(parse_max_complexity_attr("O(N)"), Some(ComplexityClass::ON));
        assert_eq!(parse_max_complexity_attr("O(n)"), Some(ComplexityClass::ON));
        assert_eq!(parse_max_complexity_attr("O(N log N)"), Some(ComplexityClass::ONLogN));
        assert_eq!(parse_max_complexity_attr("O(N * log N)"), Some(ComplexityClass::ONLogN));
        assert_eq!(parse_max_complexity_attr("O(N^2)"), None);
        assert_eq!(parse_max_complexity_attr(""), None);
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
            "fn boot_open_store(store: &mut Store) {\n",
            "    store.map_all_for_maintenance();\n",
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
        assert_eq!(findings.len(), 2, "expected 2 O(1) callee violations: {findings:?}");
        assert_eq!(findings[0].kind, ComplexityLintKind::MaxComplexityCall);
        assert_eq!(text_slice(src, findings[0].fn_name), "boot_open_store");
        assert!(text_slice(src, findings[0].range).contains("map_all_for_maintenance"));
        assert_eq!(findings[1].kind, ComplexityLintKind::MaxComplexityCall);
        assert_eq!(text_slice(src, findings[1].fn_name), "boot_open_store");
        assert!(text_slice(src, findings[1].range).contains("scan_manifest"));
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
        lint(&rules, &unit, alloc, &mut out).expect("lint ok");
        assert_eq!(out.list.len(), 1);
        assert_eq!(out.list[0].rule(), Rule::MaxComplexityAttr);
        let mut msg = blaze_own::FixedString::<2048>::new();
        show_message(&rules, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("max_complexity"), "unexpected message: {}", msg.as_str());
    }
}
