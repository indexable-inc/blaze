//! Compile-time Regular-Language DFA, Boolean-Algebra Exhaustiveness/Shadowing Prover, and
//! Single-Pass Multi-Arm Matcher for Blaze `re"..."` patterns.
//!
//! Built directly on [`blaze_regex::parse::Ast`] (Rule 30: zero duplicate regex parser) with
//! pure `#![no_std]`, zero `unsafe`, zero recursion, and explicit caller-named allocators + state
//! budgets.
//!
//! # Capabilities
//!
//! 1. **Exact char-interval minterm partitioning** over the full Unicode scalar domain
//!    (`'\0'..=char::MAX`, mapped contiguously across the UTF-16 surrogate gap).
//! 2. **Iterative Thompson NFA -> Subset-Construction Minimal Complete DFA** with bounded state
//!    budgets (`RegexDfaLimits::max_dfa_states`) so exponential blowups fail cleanly with a typed
//!    diagnostic instead of OOMing or hanging.
//! 3. **Exact Boolean-algebra decision procedures** ([`check_regex_match`]):
//!    - **Dead / shadowed arm detection**: arm `k` is dead iff
//!      `L(R_k) ⊆ ⋃_{i < k} L(R_i)` (`L(R_k) \ U_{<k} = ∅`), producing an exact shortest concrete
//!      witness string (e.g. `".tar.gz"` shadowed by `re".*\.gz"`).
//!    - **Exhaustiveness proving**: checks `Σ* ⊆ ⋃_i L(R_i)` by searching the complete union DFA
//!      for any reachable non-accepting state, producing the shortest concrete counterexample string
//!      when non-exhaustive (and proving `re".*"` or `re"" | re".+"` 100% exhaustive without `_`).
//! 4. **Single-pass combined Multi-Arm DFA** ([`CompiledMultiDfa`]) with exact first-match
//!    priority, an automatic **reverse-trie suffix fast path** ([`ReverseSuffixTrie`]) for
//!    `re".*<literal>"` dispatch tables, and named capture extraction (`(?<name>...)` -> `&str`).

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{AllocFailure, String, Vec};
use blaze_regex::parse::{AnchorKind, Ast, CharRange, Node, NodeId, ParseOptions, parse_pattern};
use blaze_regex::{Regex, RegexError, RegexLimits};

/// Sentinel indicating no arm accepts at a DFA / trie state.
pub const NO_ARM: u16 = u16::MAX;

/// Total number of valid Unicode scalar values (`0..0xD800` + `0xE000..=0x10FFFF`).
const UNICODE_SCALAR_COUNT: u32 = 0x10_F800;
const SURROGATE_START: u32 = 0xD800;
const SURROGATE_LEN: u32 = 0x800;

/// Explicit compile-time budgets for the regex DFA engine.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegexDfaLimits {
    /// Underlying parser / PikeVM budgets.
    pub regex: RegexLimits,
    /// Maximum number of NFA states per arm or combined automaton.
    pub max_nfa_states: usize,
    /// Maximum number of DFA states during subset construction or product operations.
    pub max_dfa_states: usize,
    /// Maximum number of disjoint character equivalence classes (minterms).
    pub max_minterms: usize,
}

impl RegexDfaLimits {
    /// Shipped default compile-time budgets.
    pub const SHIPPED: Self = Self {
        regex: RegexLimits::USUAL,
        max_nfa_states: 2_048,
        max_dfa_states: 4_096,
        max_minterms: 512,
    };
}

/// One regex match arm input passed to [`check_regex_match`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegexArm<'a> {
    /// Raw regex pattern text (contents inside `re"..."` / `re#"..."#`).
    pub pattern: &'a str,
}

/// Why compiling or verifying a set of `re"..."` arms failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegexDfaError {
    pub kind: RegexDfaErrorKind,
}

/// Typed compile-time failure modes for `re"..."` pattern checking.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegexDfaErrorKind {
    /// Parsing arm `arm` failed (including non-regular backreferences and lookaround).
    Parse { arm: usize, error: RegexError },
    /// An anchor inside arm `arm` cannot be faithfully represented in a full-string DFA.
    UnsupportedAnchor { arm: usize, kind: AnchorKind },
    /// Too many arms (exceeds `u16::MAX - 1`).
    TooManyArms { count: usize },
    /// NFA state count exceeded [`RegexDfaLimits::max_nfa_states`].
    NfaStateBudgetExceeded { arm: Option<usize>, limit: usize },
    /// DFA state count exceeded [`RegexDfaLimits::max_dfa_states`] (guards exponential blowup).
    DfaStateBudgetExceeded { arm: Option<usize>, limit: usize },
    /// Distinct minterm equivalence classes exceeded [`RegexDfaLimits::max_minterms`].
    TooManyMinterms { count: usize, limit: usize },
    /// Caller allocator refused an allocation.
    Alloc(AllocFailure),
}

impl RegexDfaError {
    #[inline]
    const fn new(kind: RegexDfaErrorKind) -> Self {
        Self { kind }
    }

    #[inline]
    const fn alloc(err: AllocFailure) -> Self {
        Self { kind: RegexDfaErrorKind::Alloc(err) }
    }
}

impl fmt::Display for RegexDfaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            RegexDfaErrorKind::Parse { arm, error } => {
                write!(f, "regex arm {arm}: {error}")
            }
            RegexDfaErrorKind::UnsupportedAnchor { arm, kind } => {
                write!(
                    f,
                    "regex arm {arm}: anchor `{kind:?}` is not supported in full-string `re\"...\"` patterns"
                )
            }
            RegexDfaErrorKind::TooManyArms { count } => {
                write!(f, "regex match has {count} arms, exceeding maximum supported count")
            }
            RegexDfaErrorKind::NfaStateBudgetExceeded { arm: Some(arm), limit } => {
                write!(f, "regex arm {arm}: NFA exceeded compile-time state budget ({limit})")
            }
            RegexDfaErrorKind::NfaStateBudgetExceeded { arm: None, limit } => {
                write!(f, "combined regex match NFA exceeded compile-time state budget ({limit})")
            }
            RegexDfaErrorKind::DfaStateBudgetExceeded { arm: Some(arm), limit } => {
                write!(
                    f,
                    "regex arm {arm}: DFA subset construction exceeded state budget ({limit})"
                )
            }
            RegexDfaErrorKind::DfaStateBudgetExceeded { arm: None, limit } => {
                write!(
                    f,
                    "regex match DFA analysis exceeded compile-time state budget ({limit})"
                )
            }
            RegexDfaErrorKind::TooManyMinterms { count, limit } => {
                write!(
                    f,
                    "regex match uses {count} distinct character classes, exceeding limit ({limit})"
                )
            }
            RegexDfaErrorKind::Alloc(err) => {
                write!(f, "regex DFA allocation failed ({err})")
            }
        }
    }
}

impl core::error::Error for RegexDfaError {}

/// Test-only planted bugs for verifying the exhaustiveness oracle (Rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegexDfaPlant {
    None,
    /// Skip the complement non-accepting check, falsely claiming every match is exhaustive.
    SkipComplementCheck,
}

/// A dead / unreachable regex match arm proven by exact DFA language inclusion.
#[derive(Debug)]
pub struct DeadArm<A: Allocator> {
    /// 0-based index of the dead arm.
    pub arm_index: usize,
    /// Earliest prior arm (`< arm_index`) matching `witness`, or `None` if `L(R_k) = ∅`.
    pub shadowed_by: Option<usize>,
    /// Concrete shortest string in `L(R_k)` demonstrating shadowing (matches both `shadowed_by`
    /// and `arm_index`), or `None` if `L(R_k) = ∅`.
    pub witness: Option<String<A>>,
}

/// A named `&str` binding declared by `(?<name>...)` inside one regex arm.
#[derive(Debug)]
pub struct CaptureBinding<A: Allocator> {
    /// Binding identifier name (`ver`, `rest`, ...).
    pub name: String<A>,
    /// 1-based capturing group index in the arm's PikeVM regex.
    pub group: usize,
}

/// All named capture bindings extracted from one regex arm.
#[derive(Debug)]
pub struct ArmCaptures<A: Allocator> {
    pub arm_index: usize,
    pub bindings: Vec<CaptureBinding<A>, A>,
}

/// Full compile-time analysis and compiled single-pass matcher produced by [`check_regex_match`].
#[derive(Debug)]
pub struct RegexMatchReport<A: Allocator> {
    /// All dead / shadowed arms in source order.
    pub dead_arms: Vec<DeadArm<A>, A>,
    /// `true` iff `has_wildcard` or `Σ* ⊆ ⋃_i L(R_i)`.
    pub exhaustive: bool,
    /// When `!exhaustive`, a shortest concrete string not matched by any arm.
    pub missing_witness: Option<String<A>>,
    /// Exact named `&str` capture bindings declared by each arm.
    pub arm_captures: Vec<ArmCaptures<A>, A>,
    /// Compiled single-pass multi-arm DFA (+ optional reverse-trie suffix fast path).
    pub compiled: CompiledMultiDfa<A>,
}

/// Result of matching an input string and extracting any named captures for the winning arm.
#[derive(Debug)]
pub struct MatchedArm<'t, A: Allocator> {
    /// 0-based index of the first matching arm.
    pub arm_index: usize,
    /// Extracted `(binding_name, matched_slice)` pairs in declaration order (`None` when an
    /// optional capture group did not participate, vs `Some("")` for an empty match).
    pub captures: Vec<(&'t str, Option<&'t str>), A>,
}

// ============================================================================
// Unicode Dense Scalar Mapping & Minterm Partition Table
// ============================================================================

#[inline]
fn scalar_to_dense(ch: char) -> u32 {
    let cp = u32::from(ch);
    if cp < SURROGATE_START { cp } else { cp.saturating_sub(SURROGATE_LEN) }
}

#[inline]
fn dense_to_scalar(d: u32) -> Option<char> {
    let cp = if d < SURROGATE_START { d } else { d.checked_add(SURROGATE_LEN)? };
    char::from_u32(cp)
}

/// Inclusive contiguous range in dense Unicode scalar space (`0..UNICODE_SCALAR_COUNT`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct DenseRange {
    lo: u32,
    hi: u32,
    rep: char,
}

/// Disjoint, sorted partition of all Unicode scalars into equivalence classes (minterms).
#[derive(Debug)]
pub struct MintermTable<A: Allocator> {
    ranges: Vec<DenseRange, A>,
    ascii_class: [u16; 128],
}

impl<A: Allocator> MintermTable<A> {
    /// Number of equivalence classes `K`.
    #[inline]
    pub fn len(&self) -> usize {
        self.ranges.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    /// Map a Unicode scalar `ch` to its minterm equivalence class index `0..K`.
    #[inline]
    pub fn classify(&self, ch: char) -> usize {
        let cp = u32::from(ch);
        if let Ok(ascii) = usize::try_from(cp)
            && let Some(&cls) = self.ascii_class.get(ascii)
        {
            return usize::from(cls);
        }
        let dense = scalar_to_dense(ch);
        let slice = self.ranges.as_slice();
        let mut lo = 0usize;
        let mut hi = slice.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let Some(r) = slice.get(mid) else {
                break;
            };
            if dense < r.lo {
                hi = mid;
            } else if dense > r.hi {
                lo = mid + 1;
            } else {
                return mid;
            }
        }
        0
    }

    /// Canonical human-readable representative character for minterm `class`.
    #[inline]
    pub fn rep_char(&self, class: usize) -> char {
        self.ranges.get(class).map_or('?', |r| r.rep)
    }

    /// Direct ASCII byte (`0..128`) -> minterm class lookup table for AIR lowering.
    #[inline]
    pub fn ascii_classes(&self) -> &[u16; 128] {
        &self.ascii_class
    }

    /// Dense Unicode scalar range `(lo, hi)` (inclusive) for minterm `class`.
    #[inline]
    pub fn dense_range(&self, class: usize) -> Option<(u32, u32)> {
        self.ranges.get(class).map(|r| (r.lo, r.hi))
    }

    /// If every non-ASCII Unicode scalar (`>= 0x80`) maps to one single minterm class, returns
    /// `Some(class)`; otherwise `None`.
    pub fn non_ascii_uniform_class(&self) -> Option<u16> {
        let mut found: Option<u16> = None;
        for (cls_idx, r) in self.ranges.as_slice().iter().enumerate() {
            if r.hi < 128 {
                continue;
            }
            let cls = u16::try_from(cls_idx).ok()?;
            match found {
                None => found = Some(cls),
                Some(prev) if prev == cls => {}
                Some(_) => return None,
            }
        }
        found
    }

    fn build(
        asts: &[Ast<A>],
        limits: RegexDfaLimits,
        alloc: A,
    ) -> Result<Self, RegexDfaError>
    where
        A: Copy,
    {
        let mut splits: Vec<u32, A> = Vec::new_in(alloc);
        splits.try_push(0).map_err(|r| RegexDfaError::alloc(r.why))?;
        splits.try_push(UNICODE_SCALAR_COUNT).map_err(|r| RegexDfaError::alloc(r.why))?;

        for ast in asts {
            for &node in ast.nodes.as_slice() {
                match node {
                    Node::Literal { ch, case_insensitive } => {
                        push_char_split(&mut splits, ch)?;
                        if case_insensitive {
                            let lo = ch.to_ascii_lowercase();
                            let up = ch.to_ascii_uppercase();
                            if lo != ch {
                                push_char_split(&mut splits, lo)?;
                            }
                            if up != ch {
                                push_char_split(&mut splits, up)?;
                            }
                        }
                    }
                    Node::AnyChar { dot_all } => {
                        if !dot_all {
                            push_char_split(&mut splits, '\n')?;
                        }
                    }
                    Node::Class { range_start, range_len, .. } => {
                        let start = usize::try_from(range_start).unwrap_or(0);
                        let len = usize::try_from(range_len).unwrap_or(0);
                        let end = start.saturating_add(len);
                        if let Some(slice) = ast.ranges.as_slice().get(start..end) {
                            for &cr in slice {
                                let lo = scalar_to_dense(cr.start);
                                let hi_excl = scalar_to_dense(cr.end).saturating_add(1);
                                splits.try_push(lo).map_err(|r| RegexDfaError::alloc(r.why))?;
                                splits
                                    .try_push(hi_excl.min(UNICODE_SCALAR_COUNT))
                                    .map_err(|r| RegexDfaError::alloc(r.why))?;
                            }
                        }
                    }
                    Node::Empty
                    | Node::Anchor(_)
                    | Node::Concat { .. }
                    | Node::Alt { .. }
                    | Node::Capture { .. }
                    | Node::Repeat { .. } => {}
                }
            }
        }

        splits.as_mut_slice().sort_unstable();
        let mut unique_len = 0usize;
        for i in 0..splits.len() {
            let Some(&val) = splits.get(i) else {
                break;
            };
            if unique_len == 0 || splits.get(unique_len.saturating_sub(1)) != Some(&val) {
                if let Some(slot) = splits.get_mut(unique_len) {
                    *slot = val;
                }
                unique_len = unique_len.saturating_add(1);
            }
        }
        splits.truncate(unique_len);

        let num_classes = splits.len().saturating_sub(1);
        if num_classes == 0 || num_classes > limits.max_minterms {
            return Err(RegexDfaError::new(RegexDfaErrorKind::TooManyMinterms {
                count: num_classes,
                limit: limits.max_minterms,
            }));
        }

        let mut ranges: Vec<DenseRange, A> =
            Vec::try_with_capacity_in(num_classes, alloc).map_err(RegexDfaError::alloc)?;
        for i in 0..num_classes {
            let lo = splits.get(i).copied().unwrap_or(0);
            let hi_excl = splits.get(i + 1).copied().unwrap_or(UNICODE_SCALAR_COUNT);
            let hi = hi_excl.saturating_sub(1);
            let rep = pick_representative(lo, hi);
            ranges.try_push(DenseRange { lo, hi, rep }).map_err(|r| RegexDfaError::alloc(r.why))?;
        }

        let mut ascii_class = [0u16; 128];
        for (cls_idx, r) in ranges.as_slice().iter().enumerate() {
            if r.lo >= 128 {
                break;
            }
            let hi_ascii = r.hi.min(127);
            let cls_u16 = u16::try_from(cls_idx).unwrap_or(0);
            let start = usize::try_from(r.lo).unwrap_or(0);
            let end = usize::try_from(hi_ascii).unwrap_or(0);
            for slot in ascii_class.get_mut(start..=end).unwrap_or(&mut []) {
                *slot = cls_u16;
            }
        }

        Ok(Self { ranges, ascii_class })
    }
}

fn push_char_split<A: Allocator>(
    splits: &mut Vec<u32, A>,
    ch: char,
) -> Result<(), RegexDfaError> {
    let d = scalar_to_dense(ch);
    splits.try_push(d).map_err(|r| RegexDfaError::alloc(r.why))?;
    splits
        .try_push(d.saturating_add(1).min(UNICODE_SCALAR_COUNT))
        .map_err(|r| RegexDfaError::alloc(r.why))?;
    Ok(())
}

/// Choose a clean, readable representative scalar from dense interval `[lo, hi]`.
fn pick_representative(lo: u32, hi: u32) -> char {
    const PREFERRED: &[char] = &['!', 'a', '0', '_', '/', '.', '-', ' '];
    for &ch in PREFERRED {
        let d = scalar_to_dense(ch);
        if d >= lo && d <= hi {
            return ch;
        }
    }
    let print_lo = lo.max(0x21);
    let print_hi = hi.min(0x7E);
    if print_lo <= print_hi
        && let Some(c) = dense_to_scalar(print_lo)
    {
        return c;
    }
    dense_to_scalar(lo).unwrap_or('\0')
}

// ============================================================================
// Minterm Thompson NFA (Iterative, Bounded, Zero Recursion)
// ============================================================================

#[derive(Clone, Copy, Debug)]
enum NfaInst {
    Step { bitset_word_start: u32, next: u32 },
    Split { a: u32, b: u32 },
    Eps { next: u32 },
    Accept { arm: u16 },
}

struct MintermNfa<A: Allocator> {
    states: Vec<NfaInst, A>,
    /// Flat array of minterm bitsets (`words_per_class` words per `Step` instruction).
    class_words: Vec<u64, A>,
    words_per_class: usize,
    start: u32,
}

#[derive(Clone, Copy)]
enum NfaBuildFrame {
    Emit { node: NodeId, next: u32 },
    ConcatStep { children_start: u32, remaining: u32 },
    AltFinish { count: u32 },
    RepeatOptWrap { inner: NodeId, remaining_opt: u32, exit: u32, remaining_min: u32 },
    RepeatReqStep { inner: NodeId, remaining_min: u32 },
    RepeatLoopFinish { split: u32, exit: u32, inner: NodeId, remaining_min: u32, return_split: bool },
}

fn compile_minterm_nfa<A: Allocator + Copy>(
    ast: &Ast<A>,
    arm_tag: u16,
    arm_for_err: Option<usize>,
    minterms: &MintermTable<A>,
    limits: RegexDfaLimits,
    alloc: A,
) -> Result<MintermNfa<A>, RegexDfaError> {
    let words_per_class = minterms.len().saturating_add(63) / 64;
    let mut states: Vec<NfaInst, A> = Vec::new_in(alloc);
    let mut class_words: Vec<u64, A> = Vec::new_in(alloc);

    let root = strip_outer_anchors(ast, arm_for_err.unwrap_or(0))?;
    let start = emit_ast_into_nfa(
        ast,
        root,
        arm_tag,
        arm_for_err,
        minterms,
        words_per_class,
        limits.max_nfa_states,
        &mut states,
        &mut class_words,
        alloc,
    )?;

    Ok(MintermNfa { states, class_words, words_per_class, start })
}

fn compile_combined_minterm_nfa<A: Allocator + Copy>(
    asts: &[Ast<A>],
    minterms: &MintermTable<A>,
    limits: RegexDfaLimits,
    alloc: A,
) -> Result<MintermNfa<A>, RegexDfaError> {
    let words_per_class = minterms.len().saturating_add(63) / 64;
    let mut states: Vec<NfaInst, A> = Vec::new_in(alloc);
    let mut class_words: Vec<u64, A> = Vec::new_in(alloc);
    let mut arm_starts: Vec<u32, A> = Vec::new_in(alloc);

    for (arm_idx, ast) in asts.iter().enumerate() {
        let arm_tag = u16::try_from(arm_idx)
            .map_err(|_| RegexDfaError::new(RegexDfaErrorKind::TooManyArms { count: asts.len() }))?;
        if arm_tag == NO_ARM {
            return Err(RegexDfaError::new(RegexDfaErrorKind::TooManyArms { count: asts.len() }));
        }
        let root = strip_outer_anchors(ast, arm_idx)?;
        let entry = emit_ast_into_nfa(
            ast,
            root,
            arm_tag,
            Some(arm_idx),
            minterms,
            words_per_class,
            limits.max_nfa_states,
            &mut states,
            &mut class_words,
            alloc,
        )?;
        arm_starts.try_push(entry).map_err(|r| RegexDfaError::alloc(r.why))?;
    }

    let start = if arm_starts.is_empty() {
        // Empty union: a single Step with an all-zero bitset (dead state).
        let bitset_word_start =
            u32::try_from(class_words.len()).unwrap_or(0);
        for _ in 0..words_per_class {
            class_words.try_push(0).map_err(|r| RegexDfaError::alloc(r.why))?;
        }
        push_nfa_state(
            &mut states,
            NfaInst::Step { bitset_word_start, next: 0 },
            None,
            limits.max_nfa_states,
        )?
    } else {
        let mut tail = arm_starts.pop().unwrap_or(0);
        while let Some(head) = arm_starts.pop() {
            tail = push_nfa_state(
                &mut states,
                NfaInst::Split { a: head, b: tail },
                None,
                limits.max_nfa_states,
            )?;
        }
        tail
    };

    Ok(MintermNfa { states, class_words, words_per_class, start })
}

/// Validates that any `StartText`/`EndText` anchors appear only at the outer ends of a top-level
/// sequence (where full-string matching already anchors `^...$`).
fn strip_outer_anchors<A: Allocator>(
    ast: &Ast<A>,
    arm_idx: usize,
) -> Result<NodeId, RegexDfaError> {
    let root = ast.root;
    let Some(node) = ast_node(ast, root) else {
        return Ok(root);
    };
    match node {
        Node::Anchor(AnchorKind::StartText | AnchorKind::EndText) => Ok(root),
        Node::Anchor(other) => {
            Err(RegexDfaError::new(RegexDfaErrorKind::UnsupportedAnchor { arm: arm_idx, kind: other }))
        }
        _ => Ok(root),
    }
}

#[expect(clippy::too_many_arguments, reason = "each arm supplies its own AST and budget while sharing the NFA state and class buffers")]
fn emit_ast_into_nfa<A: Allocator + Copy>(
    ast: &Ast<A>,
    root: NodeId,
    arm_tag: u16,
    arm_for_err: Option<usize>,
    minterms: &MintermTable<A>,
    words_per_class: usize,
    max_states: usize,
    states: &mut Vec<NfaInst, A>,
    class_words: &mut Vec<u64, A>,
    alloc: A,
) -> Result<u32, RegexDfaError> {
    let mut frames: Vec<NfaBuildFrame, A> = Vec::new_in(alloc);
    let mut results: Vec<u32, A> = Vec::new_in(alloc);

    let accept = push_nfa_state(states, NfaInst::Accept { arm: arm_tag }, arm_for_err, max_states)?;
    frames
        .try_push(NfaBuildFrame::Emit { node: root, next: accept })
        .map_err(|r| RegexDfaError::alloc(r.why))?;

    // Guard against adversarial nested empty repeats like `(?:){1000}{1000}{1000}` that pop
    // exponentially many compile frames without adding NFA states.
    let max_compile_steps = max_states.saturating_mul(16).max(1_024);
    let mut compile_steps = 0usize;

    while let Some(frame) = frames.pop() {
        compile_steps = compile_steps.saturating_add(1);
        if compile_steps > max_compile_steps {
            return Err(RegexDfaError::new(RegexDfaErrorKind::NfaStateBudgetExceeded {
                arm: arm_for_err,
                limit: max_states,
            }));
        }
        match frame {
            NfaBuildFrame::Emit { node, next } => {
                let Some(ast_n) = ast_node(ast, node) else {
                    results.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                    continue;
                };
                match ast_n {
                    Node::Empty => {
                        results.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                    Node::Anchor(AnchorKind::StartText | AnchorKind::EndText) => {
                        // Top-level `^`/`$` on a full-string pattern are accepted only at
                        // start/end of a sequence; for simplicity reject non-trivial mid-pattern
                        // anchors if not at root/concat edge, or treat as epsilon only at outer
                        // edges. Here we allow `StartText` only if this node is root or first
                        // child of root concat, and `EndText` only if root or last child of root
                        // concat.
                        let is_outer = is_outer_anchor(ast, node);
                        if !is_outer {
                            let kind = match ast_n {
                                Node::Anchor(k) => k,
                                _ => AnchorKind::StartText,
                            };
                            return Err(RegexDfaError::new(
                                RegexDfaErrorKind::UnsupportedAnchor {
                                    arm: arm_for_err.unwrap_or(0),
                                    kind,
                                },
                            ));
                        }
                        results.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                    Node::Anchor(kind) => {
                        return Err(RegexDfaError::new(RegexDfaErrorKind::UnsupportedAnchor {
                            arm: arm_for_err.unwrap_or(0),
                            kind,
                        }));
                    }
                    Node::Literal { ch, case_insensitive } => {
                        let start_w = push_zero_bitset(class_words, words_per_class)?;
                        set_minterm_bit(class_words, start_w, minterms.classify(ch));
                        if case_insensitive {
                            set_minterm_bit(
                                class_words,
                                start_w,
                                minterms.classify(ch.to_ascii_lowercase()),
                            );
                            set_minterm_bit(
                                class_words,
                                start_w,
                                minterms.classify(ch.to_ascii_uppercase()),
                            );
                        }
                        let s = push_nfa_state(
                            states,
                            NfaInst::Step { bitset_word_start: start_w, next },
                            arm_for_err,
                            max_states,
                        )?;
                        results.try_push(s).map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                    Node::AnyChar { dot_all } => {
                        let start_w = push_zero_bitset(class_words, words_per_class)?;
                        let nl_class = minterms.classify('\n');
                        for c in 0..minterms.len() {
                            if dot_all || c != nl_class {
                                set_minterm_bit(class_words, start_w, c);
                            }
                        }
                        let s = push_nfa_state(
                            states,
                            NfaInst::Step { bitset_word_start: start_w, next },
                            arm_for_err,
                            max_states,
                        )?;
                        results.try_push(s).map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                    Node::Class { range_start, range_len, negated } => {
                        let start_w = push_zero_bitset(class_words, words_per_class)?;
                        let r_start = usize::try_from(range_start).unwrap_or(0);
                        let r_len = usize::try_from(range_len).unwrap_or(0);
                        let r_slice = ast
                            .ranges
                            .as_slice()
                            .get(r_start..r_start.saturating_add(r_len))
                            .unwrap_or(&[]);
                        for (c_idx, dr) in minterms.ranges.as_slice().iter().enumerate() {
                            let rep = dr.rep;
                            let in_ranges = class_contains(r_slice, rep);
                            if in_ranges ^ negated {
                                set_minterm_bit(class_words, start_w, c_idx);
                            }
                        }
                        let s = push_nfa_state(
                            states,
                            NfaInst::Step { bitset_word_start: start_w, next },
                            arm_for_err,
                            max_states,
                        )?;
                        results.try_push(s).map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                    Node::Capture { inner, .. } => {
                        frames
                            .try_push(NfaBuildFrame::Emit { node: inner, next })
                            .map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                    Node::Concat { children_start, children_len } => {
                        if children_len == 0 {
                            results.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                        } else {
                            let last_idx = children_len.saturating_sub(1);
                            let last_child = ast_child(ast, children_start, last_idx);
                            if last_idx > 0 {
                                frames
                                    .try_push(NfaBuildFrame::ConcatStep {
                                        children_start,
                                        remaining: last_idx,
                                    })
                                    .map_err(|r| RegexDfaError::alloc(r.why))?;
                            }
                            frames
                                .try_push(NfaBuildFrame::Emit { node: last_child, next })
                                .map_err(|r| RegexDfaError::alloc(r.why))?;
                        }
                    }
                    Node::Alt { children_start, children_len } => {
                        if children_len == 0 {
                            results.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                        } else if children_len == 1 {
                            let child = ast_child(ast, children_start, 0);
                            frames
                                .try_push(NfaBuildFrame::Emit { node: child, next })
                                .map_err(|r| RegexDfaError::alloc(r.why))?;
                        } else {
                            frames
                                .try_push(NfaBuildFrame::AltFinish { count: children_len })
                                .map_err(|r| RegexDfaError::alloc(r.why))?;
                            for idx in (0..children_len).rev() {
                                let child = ast_child(ast, children_start, idx);
                                frames
                                    .try_push(NfaBuildFrame::Emit { node: child, next })
                                    .map_err(|r| RegexDfaError::alloc(r.why))?;
                            }
                        }
                    }
                    Node::Repeat { inner, min, max, .. } => match max {
                        None => {
                            let split = push_nfa_state(
                                states,
                                NfaInst::Split { a: next, b: next },
                                arm_for_err,
                                max_states,
                            )?;
                            let (remaining_min, return_split) = if min == 0 {
                                (0, true)
                            } else {
                                (min.saturating_sub(1), false)
                            };
                            frames
                                .try_push(NfaBuildFrame::RepeatLoopFinish {
                                    split,
                                    exit: next,
                                    inner,
                                    remaining_min,
                                    return_split,
                                })
                                .map_err(|r| RegexDfaError::alloc(r.why))?;
                            frames
                                .try_push(NfaBuildFrame::Emit { node: inner, next: split })
                                .map_err(|r| RegexDfaError::alloc(r.why))?;
                        }
                        Some(max_val) => {
                            let opt = max_val.saturating_sub(min);
                            if opt > 0 {
                                frames
                                    .try_push(NfaBuildFrame::RepeatOptWrap {
                                        inner,
                                        remaining_opt: opt.saturating_sub(1),
                                        exit: next,
                                        remaining_min: min,
                                    })
                                    .map_err(|r| RegexDfaError::alloc(r.why))?;
                                frames
                                    .try_push(NfaBuildFrame::Emit { node: inner, next })
                                    .map_err(|r| RegexDfaError::alloc(r.why))?;
                            } else if min > 0 {
                                frames
                                    .try_push(NfaBuildFrame::RepeatReqStep {
                                        inner,
                                        remaining_min: min.saturating_sub(1),
                                    })
                                    .map_err(|r| RegexDfaError::alloc(r.why))?;
                                frames
                                    .try_push(NfaBuildFrame::Emit { node: inner, next })
                                    .map_err(|r| RegexDfaError::alloc(r.why))?;
                            } else {
                                results.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                            }
                        }
                    },
                }
            }
            NfaBuildFrame::ConcatStep { children_start, remaining } => {
                let tail_entry = results.pop().unwrap_or(accept);
                let prev_idx = remaining.saturating_sub(1);
                let prev_child = ast_child(ast, children_start, prev_idx);
                if prev_idx > 0 {
                    frames
                        .try_push(NfaBuildFrame::ConcatStep {
                            children_start,
                            remaining: prev_idx,
                        })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                }
                frames
                    .try_push(NfaBuildFrame::Emit { node: prev_child, next: tail_entry })
                    .map_err(|r| RegexDfaError::alloc(r.why))?;
            }
            NfaBuildFrame::AltFinish { count } => {
                let mut tail = results.pop().unwrap_or(accept);
                for _ in 1..count {
                    let head = results.pop().unwrap_or(accept);
                    tail = push_nfa_state(
                        states,
                        NfaInst::Split { a: head, b: tail },
                        arm_for_err,
                        max_states,
                    )?;
                }
                results.try_push(tail).map_err(|r| RegexDfaError::alloc(r.why))?;
            }
            NfaBuildFrame::RepeatOptWrap { inner, remaining_opt, exit, remaining_min } => {
                let copy_entry = results.pop().unwrap_or(accept);
                let split = push_nfa_state(
                    states,
                    NfaInst::Split { a: copy_entry, b: exit },
                    arm_for_err,
                    max_states,
                )?;
                if remaining_opt > 0 {
                    frames
                        .try_push(NfaBuildFrame::RepeatOptWrap {
                            inner,
                            remaining_opt: remaining_opt.saturating_sub(1),
                            exit,
                            remaining_min,
                        })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                    frames
                        .try_push(NfaBuildFrame::Emit { node: inner, next: split })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                } else if remaining_min > 0 {
                    frames
                        .try_push(NfaBuildFrame::RepeatReqStep {
                            inner,
                            remaining_min: remaining_min.saturating_sub(1),
                        })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                    frames
                        .try_push(NfaBuildFrame::Emit { node: inner, next: split })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                } else {
                    results.try_push(split).map_err(|r| RegexDfaError::alloc(r.why))?;
                }
            }
            NfaBuildFrame::RepeatReqStep { inner, remaining_min } => {
                let tail_entry = results.pop().unwrap_or(accept);
                if remaining_min > 0 {
                    frames
                        .try_push(NfaBuildFrame::RepeatReqStep {
                            inner,
                            remaining_min: remaining_min.saturating_sub(1),
                        })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                    frames
                        .try_push(NfaBuildFrame::Emit { node: inner, next: tail_entry })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                } else {
                    results.try_push(tail_entry).map_err(|r| RegexDfaError::alloc(r.why))?;
                }
            }
            NfaBuildFrame::RepeatLoopFinish {
                split,
                exit,
                inner,
                remaining_min,
                return_split,
            } => {
                let inner_entry = results.pop().unwrap_or(accept);
                if let Ok(idx) = usize::try_from(split)
                    && let Some(slot) = states.get_mut(idx)
                {
                    *slot = NfaInst::Split { a: inner_entry, b: exit };
                }
                let loop_entry = if return_split { split } else { inner_entry };
                if remaining_min > 0 {
                    frames
                        .try_push(NfaBuildFrame::RepeatReqStep {
                            inner,
                            remaining_min: remaining_min.saturating_sub(1),
                        })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                    frames
                        .try_push(NfaBuildFrame::Emit { node: inner, next: loop_entry })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                } else {
                    results.try_push(loop_entry).map_err(|r| RegexDfaError::alloc(r.why))?;
                }
            }
        }
    }

    Ok(results.pop().unwrap_or(accept))
}

fn is_outer_anchor<A: Allocator>(ast: &Ast<A>, target: NodeId) -> bool {
    if ast.root == target {
        return true;
    }
    let Some(Node::Concat { children_start, children_len }) = ast_node(ast, ast.root) else {
        return false;
    };
    if children_len == 0 {
        return false;
    }
    let first = ast_child(ast, children_start, 0);
    let last = ast_child(ast, children_start, children_len.saturating_sub(1));
    match ast_node(ast, target) {
        Some(Node::Anchor(AnchorKind::StartText)) => target == first,
        Some(Node::Anchor(AnchorKind::EndText)) => target == last,
        _ => false,
    }
}

fn push_nfa_state<A: Allocator>(
    states: &mut Vec<NfaInst, A>,
    inst: NfaInst,
    arm: Option<usize>,
    limit: usize,
) -> Result<u32, RegexDfaError> {
    if states.len() >= limit {
        return Err(RegexDfaError::new(RegexDfaErrorKind::NfaStateBudgetExceeded { arm, limit }));
    }
    let id = u32::try_from(states.len())
        .map_err(|_| RegexDfaError::new(RegexDfaErrorKind::NfaStateBudgetExceeded { arm, limit }))?;
    states.try_push(inst).map_err(|r| RegexDfaError::alloc(r.why))?;
    Ok(id)
}

fn push_zero_bitset<A: Allocator>(
    words: &mut Vec<u64, A>,
    words_per_class: usize,
) -> Result<u32, RegexDfaError> {
    let start = u32::try_from(words.len())
        .map_err(|_| RegexDfaError::new(RegexDfaErrorKind::TooManyMinterms { count: words.len(), limit: usize::try_from(u32::MAX).unwrap_or(usize::MAX) }))?;
    for _ in 0..words_per_class {
        words.try_push(0).map_err(|r| RegexDfaError::alloc(r.why))?;
    }
    Ok(start)
}

#[inline]
fn set_minterm_bit<A: Allocator>(words: &mut Vec<u64, A>, start_word: u32, class: usize) {
    let word_idx = usize::try_from(start_word).unwrap_or(0).saturating_add(class >> 6);
    let bit = 1u64 << (class & 63);
    if let Some(w) = words.get_mut(word_idx) {
        *w |= bit;
    }
}

#[inline]
fn test_minterm_bit(words: &[u64], start_word: u32, class: usize) -> bool {
    let word_idx = usize::try_from(start_word).unwrap_or(0).saturating_add(class >> 6);
    let bit = 1u64 << (class & 63);
    words.get(word_idx).is_some_and(|w| (*w & bit) != 0)
}

#[inline]
fn ast_node<A: Allocator>(ast: &Ast<A>, id: NodeId) -> Option<Node> {
    let idx = usize::try_from(id.0).ok()?;
    ast.nodes.get(idx).copied()
}

#[inline]
fn ast_child<A: Allocator>(ast: &Ast<A>, start: u32, offset: u32) -> NodeId {
    let Some(sum) = start.checked_add(offset) else {
        return NodeId(0);
    };
    let Ok(idx) = usize::try_from(sum) else {
        return NodeId(0);
    };
    ast.children.get(idx).copied().unwrap_or(NodeId(0))
}

fn class_contains(ranges: &[CharRange], ch: char) -> bool {
    for r in ranges {
        if ch < r.start {
            return false;
        }
        if ch <= r.end {
            return true;
        }
    }
    false
}

// ============================================================================
// Complete Minimal DFA, Subset Construction, Minimization & Boolean Algebra
// ============================================================================

/// A complete DFA over `num_classes` minterms: every `(state, class)` pair has an explicit target.
#[derive(Debug)]
pub struct CompleteDfa<A: Allocator> {
    num_states: usize,
    num_classes: usize,
    start: u32,
    transitions: Vec<u32, A>,
    /// Winning arm index (`0..m`) or [`NO_ARM`] for non-accepting states.
    accept: Vec<u16, A>,
}

impl<A: Allocator> CompleteDfa<A> {
    /// Number of states in this DFA.
    #[inline]
    pub fn state_count(&self) -> usize {
        self.num_states
    }

    /// Number of minterm columns in this DFA.
    #[inline]
    pub fn class_count(&self) -> usize {
        self.num_classes
    }

    /// Start state index of this DFA.
    #[inline]
    pub fn start_state(&self) -> u32 {
        self.start
    }

    /// Next DFA state from `(state, class)`.
    #[inline]
    pub fn transition(&self, state: usize, class: usize) -> Option<u32> {
        if state >= self.num_states || class >= self.num_classes {
            return None;
        }
        let idx = state.checked_mul(self.num_classes)?.checked_add(class)?;
        self.transitions.get(idx).copied()
    }

    /// Winning arm index at `state`, or [`NO_ARM`] if non-accepting.
    #[inline]
    pub fn accept_arm(&self, state: usize) -> u16 {
        self.accept.get(state).copied().unwrap_or(NO_ARM)
    }

    /// Returns `true` iff `state` is a non-accepting absorbing sink (every class transitions to
    /// `state` itself), allowing generated matchers to fail immediately upon entering it.
    pub fn is_dead_sink(&self, state: usize) -> bool {
        if self.accept_arm(state) != NO_ARM {
            return false;
        }
        let Ok(st_u32) = u32::try_from(state) else { return false };
        (0..self.num_classes).all(|cls| self.transition(state, cls) == Some(st_u32))
    }

    /// Execute the DFA in a single linear pass over `input`, returning the winning arm index or
    /// `None` if rejected.
    pub fn match_arm(&self, input: &str, minterms: &MintermTable<A>) -> Option<usize> {
        let mut state = usize::try_from(self.start).ok()?;
        let stride = self.num_classes;
        for ch in input.chars() {
            let cls = minterms.classify(ch);
            let idx = state.checked_mul(stride)?.checked_add(cls)?;
            state = usize::try_from(*self.transitions.get(idx)?).ok()?;
        }
        let tag = *self.accept.get(state)?;
        if tag == NO_ARM { None } else { Some(usize::from(tag)) }
    }

    /// Build the 1-state complete DFA accepting the empty language `∅`.
    fn empty_language(num_classes: usize, alloc: A) -> Result<Self, RegexDfaError>
    where
        A: Copy,
    {
        let mut transitions =
            Vec::try_with_capacity_in(num_classes, alloc).map_err(RegexDfaError::alloc)?;
        for _ in 0..num_classes {
            transitions.try_push(0).map_err(|r| RegexDfaError::alloc(r.why))?;
        }
        let mut accept = Vec::try_with_capacity_in(1, alloc).map_err(RegexDfaError::alloc)?;
        accept.try_push(NO_ARM).map_err(|r| RegexDfaError::alloc(r.why))?;
        Ok(Self { num_states: 1, num_classes, start: 0, transitions, accept })
    }
}

/// Subset construction from a [`MintermNfa`] to a complete [`CompleteDfa`] with bounded states.
fn subset_construct<A: Allocator + Copy>(
    nfa: &MintermNfa<A>,
    num_classes: usize,
    arm_for_err: Option<usize>,
    max_dfa_states: usize,
    alloc: A,
) -> Result<CompleteDfa<A>, RegexDfaError> {
    let nfa_len = nfa.states.len();
    let nfa_words = nfa_len.saturating_add(63) / 64;
    let nfa_words = nfa_words.max(1);

    // Flat storage of discovered DFA subsets (`dfa_state * nfa_words .. +nfa_words`).
    let mut subsets: Vec<u64, A> = Vec::new_in(alloc);
    let mut transitions: Vec<u32, A> = Vec::new_in(alloc);
    let mut accept: Vec<u16, A> = Vec::new_in(alloc);

    // Open-addressed hash table mapping subset -> dfa_state_id (u32::MAX = empty).
    let mut table_cap = 64usize;
    let mut table = try_fill_u32(table_cap, u32::MAX, alloc)?;

    let mut work_set = try_fill_u64(nfa_words, 0, alloc)?;
    let mut eps_stack: Vec<u32, A> = Vec::new_in(alloc);

    // Start state = epsilon-closure({nfa.start}).
    eps_closure(nfa, &[nfa.start], work_set.as_mut_slice(), &mut eps_stack)?;
    let start_id = intern_subset(
        work_set.as_slice(),
        nfa,
        nfa_words,
        &mut subsets,
        &mut accept,
        &mut table,
        &mut table_cap,
        arm_for_err,
        max_dfa_states,
        alloc,
    )?;

    let mut next_seeds: Vec<u32, A> = Vec::new_in(alloc);
    let mut dfa_idx = 0usize;

    while dfa_idx < accept.len() {
        let base_word = dfa_idx.saturating_mul(nfa_words);
        for cls in 0..num_classes {
            next_seeds.clear();
            for w_off in 0..nfa_words {
                let mut word = subsets.get(base_word.saturating_add(w_off)).copied().unwrap_or(0);
                while word != 0 {
                    let tz = usize::try_from(word.trailing_zeros()).unwrap_or(0);
                    let nfa_st = w_off.saturating_mul(64).saturating_add(tz);
                    word &= word.wrapping_sub(1);
                    if let Some(NfaInst::Step { bitset_word_start, next }) =
                        nfa.states.get(nfa_st).copied()
                        && test_minterm_bit(nfa.class_words.as_slice(), bitset_word_start, cls)
                    {
                        next_seeds.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                }
            }

            for w in work_set.as_mut_slice() {
                *w = 0;
            }
            eps_closure(nfa, next_seeds.as_slice(), work_set.as_mut_slice(), &mut eps_stack)?;
            let target = intern_subset(
                work_set.as_slice(),
                nfa,
                nfa_words,
                &mut subsets,
                &mut accept,
                &mut table,
                &mut table_cap,
                arm_for_err,
                max_dfa_states,
                alloc,
            )?;
            transitions.try_push(target).map_err(|r| RegexDfaError::alloc(r.why))?;
        }
        dfa_idx = dfa_idx.saturating_add(1);
    }

    Ok(CompleteDfa {
        num_states: accept.len(),
        num_classes,
        start: start_id,
        transitions,
        accept,
    })
}

fn eps_closure<A: Allocator>(
    nfa: &MintermNfa<A>,
    seeds: &[u32],
    out_bits: &mut [u64],
    stack: &mut Vec<u32, A>,
) -> Result<(), RegexDfaError> {
    stack.clear();
    for &s in seeds {
        let idx = usize::try_from(s).unwrap_or(0);
        let word_idx = idx >> 6;
        let bit = 1u64 << (idx & 63);
        if let Some(w) = out_bits.get_mut(word_idx)
            && (*w & bit) == 0
        {
            *w |= bit;
            stack.try_push(s).map_err(|r| RegexDfaError::alloc(r.why))?;
        }
    }

    while let Some(st) = stack.pop() {
        let idx = usize::try_from(st).unwrap_or(0);
        let Some(inst) = nfa.states.get(idx).copied() else {
            continue;
        };
        match inst {
            NfaInst::Split { a, b } => {
                for next in [a, b] {
                    let ni = usize::try_from(next).unwrap_or(0);
                    let w_idx = ni >> 6;
                    let bit = 1u64 << (ni & 63);
                    if let Some(w) = out_bits.get_mut(w_idx)
                        && (*w & bit) == 0
                    {
                        *w |= bit;
                        stack.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                }
            }
            NfaInst::Eps { next } => {
                let ni = usize::try_from(next).unwrap_or(0);
                let w_idx = ni >> 6;
                let bit = 1u64 << (ni & 63);
                if let Some(w) = out_bits.get_mut(w_idx)
                    && (*w & bit) == 0
                {
                    *w |= bit;
                    stack.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                }
            }
            NfaInst::Step { .. } | NfaInst::Accept { .. } => {}
        }
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "subset interning borrows the NFA and updates separate packed subset, accept and hash tables")]
fn intern_subset<A: Allocator + Copy>(
    bits: &[u64],
    nfa: &MintermNfa<A>,
    nfa_words: usize,
    subsets: &mut Vec<u64, A>,
    accept: &mut Vec<u16, A>,
    table: &mut Vec<u32, A>,
    table_cap: &mut usize,
    arm_for_err: Option<usize>,
    max_dfa_states: usize,
    alloc: A,
) -> Result<u32, RegexDfaError> {
    if accept.len().saturating_mul(10) >= table_cap.saturating_mul(7) {
        let new_cap = table_cap.saturating_mul(2).max(64);
        let mut new_table = try_fill_u32(new_cap, u32::MAX, alloc)?;
        let mask = new_cap.saturating_sub(1);
        for st in 0..accept.len() {
            let base = st.saturating_mul(nfa_words);
            let slice = subsets.as_slice().get(base..base.saturating_add(nfa_words)).unwrap_or(&[]);
            let mut slot = usize::try_from(hash_words(slice) & u64::try_from(mask).unwrap_or(0))
                .unwrap_or(0);
            loop {
                if new_table.get(slot).copied() == Some(u32::MAX) {
                    if let Some(cell) = new_table.get_mut(slot) {
                        *cell = u32::try_from(st).unwrap_or(0);
                    }
                    break;
                }
                slot = (slot.saturating_add(1)) & mask;
            }
        }
        *table = new_table;
        *table_cap = new_cap;
    }

    let mask = table_cap.saturating_sub(1);
    let h = hash_words(bits);
    let mut slot = usize::try_from(h & u64::try_from(mask).unwrap_or(0)).unwrap_or(0);
    loop {
        let entry = table.get(slot).copied().unwrap_or(u32::MAX);
        if entry == u32::MAX {
            break;
        }
        let existing_idx = usize::try_from(entry).unwrap_or(0);
        let base = existing_idx.saturating_mul(nfa_words);
        if subsets.as_slice().get(base..base.saturating_add(nfa_words)) == Some(bits) {
            return Ok(entry);
        }
        slot = (slot.saturating_add(1)) & mask;
    }

    if accept.len() >= max_dfa_states {
        return Err(RegexDfaError::new(RegexDfaErrorKind::DfaStateBudgetExceeded {
            arm: arm_for_err,
            limit: max_dfa_states,
        }));
    }

    let id = u32::try_from(accept.len()).map_err(|_| {
        RegexDfaError::new(RegexDfaErrorKind::DfaStateBudgetExceeded {
            arm: arm_for_err,
            limit: max_dfa_states,
        })
    })?;

    // Determine winning (minimum) accepting arm tag in this subset.
    let mut winner = NO_ARM;
    for (w_off, &word_val) in bits.iter().enumerate() {
        let mut word = word_val;
        while word != 0 {
            let tz = usize::try_from(word.trailing_zeros()).unwrap_or(0);
            let nfa_st = w_off.saturating_mul(64).saturating_add(tz);
            word &= word.wrapping_sub(1);
            if let Some(NfaInst::Accept { arm }) = nfa.states.get(nfa_st).copied()
                && arm < winner
            {
                winner = arm;
            }
        }
    }

    subsets.try_extend_from_slice(bits).map_err(RegexDfaError::alloc)?;
    accept.try_push(winner).map_err(|r| RegexDfaError::alloc(r.why))?;
    if let Some(cell) = table.get_mut(slot) {
        *cell = id;
    }
    Ok(id)
}

#[inline]
fn hash_words(words: &[u64]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &w in words {
        h ^= w;
        h = h.wrapping_mul(0x0000_0100_0000_01b3u64);
    }
    h ^ (h >> 33)
}

/// Partition-refinement minimization of a complete DFA (preserves distinct `accept` arm tags).
fn minimize_dfa<A: Allocator + Copy>(
    dfa: &CompleteDfa<A>,
    alloc: A,
) -> Result<CompleteDfa<A>, RegexDfaError> {
    let n = dfa.num_states;
    let k = dfa.num_classes;
    if n <= 1 {
        let mut transitions =
            Vec::try_with_capacity_in(dfa.transitions.len(), alloc).map_err(RegexDfaError::alloc)?;
        transitions
            .try_extend_from_slice(dfa.transitions.as_slice())
            .map_err(RegexDfaError::alloc)?;
        let mut accept =
            Vec::try_with_capacity_in(dfa.accept.len(), alloc).map_err(RegexDfaError::alloc)?;
        accept.try_extend_from_slice(dfa.accept.as_slice()).map_err(RegexDfaError::alloc)?;
        return Ok(CompleteDfa { num_states: n, num_classes: k, start: dfa.start, transitions, accept });
    }

    // Arm tags already identify equivalence classes, even when sparse. Refinement
    // assigns dense ids. A split within any old class requires another pass.
    let mut class_of = try_fill_u32(n, 0, alloc)?;
    for (state, class) in class_of.as_mut_slice().iter_mut().enumerate() {
        *class = u32::from(dfa.accept_arm(state));
    }
    let mut order = Vec::try_with_capacity_in(n, alloc).map_err(RegexDfaError::alloc)?;
    for s in 0..n {
        order.try_push(u32::try_from(s).unwrap_or(0)).map_err(|r| RegexDfaError::alloc(r.why))?;
    }
    let mut next_class = try_fill_u32(n, 0, alloc)?;

    let num_parts = loop {
        // Sort states by `(class_of[s], [class_of[delta(s, 0)], ..., class_of[delta(s, k-1)]])`.
        let class_slice = class_of.as_slice();
        let trans_slice = dfa.transitions.as_slice();
        order.as_mut_slice().sort_unstable_by(|&a_u32, &b_u32| {
            let a = usize::try_from(a_u32).unwrap_or(0);
            let b = usize::try_from(b_u32).unwrap_or(0);
            let ca = class_slice.get(a).copied().unwrap_or(0);
            let cb = class_slice.get(b).copied().unwrap_or(0);
            if ca != cb {
                return ca.cmp(&cb);
            }
            let base_a = a.saturating_mul(k);
            let base_b = b.saturating_mul(k);
            for c in 0..k {
                let ta = usize::try_from(
                    trans_slice.get(base_a.saturating_add(c)).copied().unwrap_or(0),
                )
                .unwrap_or(0);
                let tb = usize::try_from(
                    trans_slice.get(base_b.saturating_add(c)).copied().unwrap_or(0),
                )
                .unwrap_or(0);
                let cta = class_slice.get(ta).copied().unwrap_or(0);
                let ctb = class_slice.get(tb).copied().unwrap_or(0);
                if cta != ctb {
                    return cta.cmp(&ctb);
                }
            }
            core::cmp::Ordering::Equal
        });

        let mut split = false;
        let mut new_parts = 0usize;
        for pos in 0..n {
            let cur = usize::try_from(order.get(pos).copied().unwrap_or(0)).unwrap_or(0);
            if pos > 0 {
                let prev = usize::try_from(order.get(pos - 1).copied().unwrap_or(0)).unwrap_or(0);
                let same = class_of.get(cur) == class_of.get(prev)
                    && (0..k).all(|c| {
                        let tc = usize::try_from(
                            dfa.transitions.get(cur.saturating_mul(k).saturating_add(c)).copied().unwrap_or(0),
                        )
                        .unwrap_or(0);
                        let tp = usize::try_from(
                            dfa.transitions.get(prev.saturating_mul(k).saturating_add(c)).copied().unwrap_or(0),
                        )
                        .unwrap_or(0);
                        class_of.get(tc) == class_of.get(tp)
                    });
                if !same {
                    split |= class_of.get(cur) == class_of.get(prev);
                    new_parts = new_parts.saturating_add(1);
                }
            }
            if let Some(cell) = next_class.get_mut(cur) {
                *cell = u32::try_from(new_parts).unwrap_or(0);
            }
        }
        new_parts = new_parts.saturating_add(1);
        core::mem::swap(&mut class_of, &mut next_class);
        if !split {
            break new_parts;
        }
    };

    // Reorder partitions so the start state's block is state 0.
    let start_idx = usize::try_from(dfa.start).unwrap_or(0);
    let start_part = usize::try_from(class_of.get(start_idx).copied().unwrap_or(0)).unwrap_or(0);
    let mut remap = try_fill_u32(num_parts, 0, alloc)?;
    let mut rep_state = try_fill_u32(num_parts, u32::MAX, alloc)?;
    for p in 0..num_parts {
        let mapped = if p == start_part {
            0
        } else if p < start_part {
            p.saturating_add(1)
        } else {
            p
        };
        if let Some(cell) = remap.get_mut(p) {
            *cell = u32::try_from(mapped).unwrap_or(0);
        }
    }
    for s in 0..n {
        let p = usize::try_from(class_of.get(s).copied().unwrap_or(0)).unwrap_or(0);
        let np = usize::try_from(remap.get(p).copied().unwrap_or(0)).unwrap_or(0);
        if rep_state.get(np).copied() == Some(u32::MAX)
            && let Some(cell) = rep_state.get_mut(np)
        {
            *cell = u32::try_from(s).unwrap_or(0);
        }
    }

    let mut min_trans =
        Vec::try_with_capacity_in(num_parts.saturating_mul(k), alloc).map_err(RegexDfaError::alloc)?;
    let mut min_accept =
        Vec::try_with_capacity_in(num_parts, alloc).map_err(RegexDfaError::alloc)?;
    for np in 0..num_parts {
        let rep = usize::try_from(rep_state.get(np).copied().unwrap_or(0)).unwrap_or(0);
        min_accept
            .try_push(dfa.accept.get(rep).copied().unwrap_or(NO_ARM))
            .map_err(|r| RegexDfaError::alloc(r.why))?;
        let base = rep.saturating_mul(k);
        for c in 0..k {
            let tgt = usize::try_from(
                dfa.transitions.get(base.saturating_add(c)).copied().unwrap_or(0),
            )
            .unwrap_or(0);
            let tgt_part = usize::try_from(class_of.get(tgt).copied().unwrap_or(0)).unwrap_or(0);
            let mapped_tgt = remap.get(tgt_part).copied().unwrap_or(0);
            min_trans.try_push(mapped_tgt).map_err(|r| RegexDfaError::alloc(r.why))?;
        }
    }

    Ok(CompleteDfa {
        num_states: num_parts,
        num_classes: k,
        start: 0,
        transitions: min_trans,
        accept: min_accept,
    })
}

#[derive(Clone, Copy)]
enum ProductMode {
    Union,
    Difference,
}

/// Exact product construction (`Union` or `Difference`) of two complete DFAs over identical
/// minterms, exploring only reachable state pairs within `max_dfa_states`.
fn product_dfa<A: Allocator + Copy>(
    a: &CompleteDfa<A>,
    b: &CompleteDfa<A>,
    mode: ProductMode,
    max_dfa_states: usize,
    alloc: A,
) -> Result<CompleteDfa<A>, RegexDfaError> {
    let k = a.num_classes;
    let mut pairs: Vec<(u32, u32), A> = Vec::new_in(alloc);
    let mut transitions: Vec<u32, A> = Vec::new_in(alloc);
    let mut accept: Vec<u16, A> = Vec::new_in(alloc);

    let mut table_cap = 64usize;
    let mut table = try_fill_u32(table_cap, u32::MAX, alloc)?;

    let start_id = intern_pair(
        (a.start, b.start),
        a,
        b,
        mode,
        &mut pairs,
        &mut accept,
        &mut table,
        &mut table_cap,
        max_dfa_states,
        alloc,
    )?;

    let mut idx = 0usize;
    while idx < pairs.len() {
        let (sa, sb) = pairs.get(idx).copied().unwrap_or((0, 0));
        let base_a = usize::try_from(sa).unwrap_or(0).saturating_mul(k);
        let base_b = usize::try_from(sb).unwrap_or(0).saturating_mul(k);
        for c in 0..k {
            let na = a.transitions.get(base_a.saturating_add(c)).copied().unwrap_or(0);
            let nb = b.transitions.get(base_b.saturating_add(c)).copied().unwrap_or(0);
            let tgt = intern_pair(
                (na, nb),
                a,
                b,
                mode,
                &mut pairs,
                &mut accept,
                &mut table,
                &mut table_cap,
                max_dfa_states,
                alloc,
            )?;
            transitions.try_push(tgt).map_err(|r| RegexDfaError::alloc(r.why))?;
        }
        idx = idx.saturating_add(1);
    }

    Ok(CompleteDfa {
        num_states: pairs.len(),
        num_classes: k,
        start: start_id,
        transitions,
        accept,
    })
}

#[expect(clippy::too_many_arguments, reason = "product construction borrows both DFAs and updates the pair, accept and hash tables in place")]
fn intern_pair<A: Allocator + Copy>(
    pair: (u32, u32),
    a: &CompleteDfa<A>,
    b: &CompleteDfa<A>,
    mode: ProductMode,
    pairs: &mut Vec<(u32, u32), A>,
    accept: &mut Vec<u16, A>,
    table: &mut Vec<u32, A>,
    table_cap: &mut usize,
    max_dfa_states: usize,
    alloc: A,
) -> Result<u32, RegexDfaError> {
    if pairs.len().saturating_mul(10) >= table_cap.saturating_mul(7) {
        let new_cap = table_cap.saturating_mul(2).max(64);
        let mut new_table = try_fill_u32(new_cap, u32::MAX, alloc)?;
        let mask = new_cap.saturating_sub(1);
        for (i, &p) in pairs.as_slice().iter().enumerate() {
            let mut slot =
                usize::try_from(hash_pair(p) & u64::try_from(mask).unwrap_or(0)).unwrap_or(0);
            loop {
                if new_table.get(slot).copied() == Some(u32::MAX) {
                    if let Some(cell) = new_table.get_mut(slot) {
                        *cell = u32::try_from(i).unwrap_or(0);
                    }
                    break;
                }
                slot = (slot.saturating_add(1)) & mask;
            }
        }
        *table = new_table;
        *table_cap = new_cap;
    }

    let mask = table_cap.saturating_sub(1);
    let mut slot =
        usize::try_from(hash_pair(pair) & u64::try_from(mask).unwrap_or(0)).unwrap_or(0);
    loop {
        let entry = table.get(slot).copied().unwrap_or(u32::MAX);
        if entry == u32::MAX {
            break;
        }
        let ei = usize::try_from(entry).unwrap_or(0);
        if pairs.get(ei).copied() == Some(pair) {
            return Ok(entry);
        }
        slot = (slot.saturating_add(1)) & mask;
    }

    if pairs.len() >= max_dfa_states {
        return Err(RegexDfaError::new(RegexDfaErrorKind::DfaStateBudgetExceeded {
            arm: None,
            limit: max_dfa_states,
        }));
    }

    let id = u32::try_from(pairs.len()).map_err(|_| {
        RegexDfaError::new(RegexDfaErrorKind::DfaStateBudgetExceeded {
            arm: None,
            limit: max_dfa_states,
        })
    })?;

    let a_acc = a.accept.get(usize::try_from(pair.0).unwrap_or(0)).copied().unwrap_or(NO_ARM) != NO_ARM;
    let b_acc = b.accept.get(usize::try_from(pair.1).unwrap_or(0)).copied().unwrap_or(NO_ARM) != NO_ARM;
    let is_acc = match mode {
        ProductMode::Union => a_acc || b_acc,
        ProductMode::Difference => a_acc && !b_acc,
    };

    pairs.try_push(pair).map_err(|r| RegexDfaError::alloc(r.why))?;
    accept.try_push(if is_acc { 0 } else { NO_ARM }).map_err(|r| RegexDfaError::alloc(r.why))?;
    if let Some(cell) = table.get_mut(slot) {
        *cell = id;
    }
    Ok(id)
}

#[inline]
fn hash_pair(p: (u32, u32)) -> u64 {
    let key = (u64::from(p.0) << 32) | u64::from(p.1);
    let h = key.wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
    h ^ (h >> 32)
}

/// BFS for a shortest concrete string reaching a state with `(accept != NO_ARM) == want_accepting`.
fn shortest_witness<A: Allocator + Copy>(
    dfa: &CompleteDfa<A>,
    want_accepting: bool,
    minterms: &MintermTable<A>,
    alloc: A,
) -> Result<Option<String<A>>, RegexDfaError> {
    let n = dfa.num_states;
    let k = dfa.num_classes;
    let start = usize::try_from(dfa.start).unwrap_or(0);
    if start >= n {
        return Ok(None);
    }

    let start_acc = dfa.accept.get(start).copied().unwrap_or(NO_ARM) != NO_ARM;
    if start_acc == want_accepting {
        return Ok(Some(String::new_in(alloc)));
    }

    let mut parent = try_fill_u32(n, u32::MAX, alloc)?;
    let mut edge_class = try_fill_u32(n, 0, alloc)?;
    let mut visited = try_fill_u8(n, 0, alloc)?;
    let mut queue: Vec<u32, A> = Vec::try_with_capacity_in(n, alloc).map_err(RegexDfaError::alloc)?;

    if let Some(v) = visited.get_mut(start) {
        *v = 1;
    }
    queue.try_push(dfa.start).map_err(|r| RegexDfaError::alloc(r.why))?;

    let mut head = 0usize;
    let mut found: Option<usize> = None;

    while head < queue.len() {
        let cur = usize::try_from(queue.get(head).copied().unwrap_or(0)).unwrap_or(0);
        head = head.saturating_add(1);
        let base = cur.saturating_mul(k);
        for c in 0..k {
            let next_u32 = dfa.transitions.get(base.saturating_add(c)).copied().unwrap_or(0);
            let next = usize::try_from(next_u32).unwrap_or(0);
            if visited.get(next).copied().unwrap_or(1) != 0 {
                continue;
            }
            if let Some(v) = visited.get_mut(next) {
                *v = 1;
            }
            if let Some(p) = parent.get_mut(next) {
                *p = u32::try_from(cur).unwrap_or(0);
            }
            if let Some(ec) = edge_class.get_mut(next) {
                *ec = u32::try_from(c).unwrap_or(0);
            }
            let next_acc = dfa.accept.get(next).copied().unwrap_or(NO_ARM) != NO_ARM;
            if next_acc == want_accepting {
                found = Some(next);
                break;
            }
            queue.try_push(next_u32).map_err(|r| RegexDfaError::alloc(r.why))?;
        }
        if found.is_some() {
            break;
        }
    }

    let Some(goal) = found else {
        return Ok(None);
    };

    let mut rev_chars: Vec<char, A> = Vec::new_in(alloc);
    let mut cur = goal;
    while cur != start {
        let cls = usize::try_from(edge_class.get(cur).copied().unwrap_or(0)).unwrap_or(0);
        rev_chars.try_push(minterms.rep_char(cls)).map_err(|r| RegexDfaError::alloc(r.why))?;
        cur = usize::try_from(parent.get(cur).copied().unwrap_or(0)).unwrap_or(start);
    }

    let mut out = String::new_in(alloc);
    while let Some(ch) = rev_chars.pop() {
        out.try_push(ch).map_err(RegexDfaError::alloc)?;
    }
    Ok(Some(out))
}

// ============================================================================
// Reverse-Trie Suffix Fast Path (`re".*<literal>"` arms)
// ============================================================================

#[derive(Clone, Copy, Debug)]
struct TrieNode {
    best_arm: u16,
    edges_start: u32,
    edges_len: u16,
}

/// One sorted byte edge in a [`ReverseSuffixTrie`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TrieEdge {
    pub byte: u8,
    pub next: u32,
}

/// Compact reverse-byte trie for pure suffix regex sets (`re".*<literal>"`).
///
/// Walks `input.as_bytes()` backwards from the end in `O(max_suffix_len)` time while preserving
/// exact first-match arm priority across overlapping suffixes (e.g. `.tar.gz` vs `.gz`).
#[derive(Debug)]
pub struct ReverseSuffixTrie<A: Allocator> {
    nodes: Vec<TrieNode, A>,
    edges: Vec<TrieEdge, A>,
}

impl<A: Allocator> ReverseSuffixTrie<A> {
    /// Match `input` in `O(max_suffix_len)` backwards steps from the end of `input`.
    pub fn match_arm(&self, input: &str) -> Option<usize> {
        let mut node_idx = 0usize;
        let mut best = self.nodes.first()?.best_arm;
        for &b in input.as_bytes().iter().rev() {
            let node = self.nodes.get(node_idx)?;
            let start = usize::try_from(node.edges_start).ok()?;
            let len = usize::from(node.edges_len);
            let slice = self.edges.as_slice().get(start..start.saturating_add(len))?;
            let Ok(found) = slice.binary_search_by_key(&b, |e| e.byte) else {
                break;
            };
            let Some(edge) = slice.get(found) else {
                break;
            };
            node_idx = usize::try_from(edge.next).ok()?;
            let next_best = self.nodes.get(node_idx)?.best_arm;
            if next_best < best {
                best = next_best;
            }
        }
        if best == NO_ARM { None } else { Some(usize::from(best)) }
    }

    /// Number of nodes in the reverse suffix trie.
    #[inline]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Winning arm index accepting at `node`, or [`NO_ARM`].
    #[inline]
    pub fn node_best_arm(&self, node: usize) -> u16 {
        self.nodes.get(node).map_or(NO_ARM, |n| n.best_arm)
    }

    /// Sorted outgoing backwards-byte edges from `node`.
    #[inline]
    pub fn node_edges(&self, node: usize) -> &[TrieEdge] {
        let Some(n) = self.nodes.get(node) else { return &[] };
        let start = n.edges_start as usize;
        let end = start.saturating_add(usize::from(n.edges_len));
        self.edges.as_slice().get(start..end).unwrap_or(&[])
    }
}

/// If EVERY arm AST is a pure `.*<literal>` suffix pattern (case-sensitive, dot-all), compile a
/// [`ReverseSuffixTrie`]; otherwise return `Ok(None)`.
fn try_build_reverse_suffix_trie<A: Allocator + Copy>(
    asts: &[Ast<A>],
    alloc: A,
) -> Result<Option<ReverseSuffixTrie<A>>, RegexDfaError> {
    if asts.is_empty() {
        return Ok(None);
    }
    let mut suffixes: Vec<String<A>, A> = Vec::new_in(alloc);
    for ast in asts {
        let Some(lit) = extract_pure_suffix_literal(ast, alloc)? else {
            return Ok(None);
        };
        suffixes.try_push(lit).map_err(|r| RegexDfaError::alloc(r.why))?;
    }

    // Build dynamic trie nodes first, then flatten edges contiguously sorted by byte.
    let mut best_arms: Vec<u16, A> = Vec::new_in(alloc);
    let mut adj: Vec<Vec<TrieEdge, A>, A> = Vec::new_in(alloc);
    best_arms.try_push(NO_ARM).map_err(|r| RegexDfaError::alloc(r.why))?;
    adj.try_push(Vec::new_in(alloc)).map_err(|r| RegexDfaError::alloc(r.why))?;

    for (arm_idx, suffix) in suffixes.as_slice().iter().enumerate() {
        let arm_u16 = u16::try_from(arm_idx).unwrap_or(NO_ARM);
        let mut cur = 0usize;
        for &b in suffix.as_str().as_bytes().iter().rev() {
            let existing = adj
                .get(cur)
                .and_then(|list| list.as_slice().iter().find(|e| e.byte == b).map(|e| e.next));
            if let Some(next) = existing {
                cur = usize::try_from(next).unwrap_or(0);
            } else {
                let new_id = u32::try_from(best_arms.len()).unwrap_or(0);
                best_arms.try_push(NO_ARM).map_err(|r| RegexDfaError::alloc(r.why))?;
                adj.try_push(Vec::new_in(alloc)).map_err(|r| RegexDfaError::alloc(r.why))?;
                if let Some(list) = adj.get_mut(cur) {
                    list.try_push(TrieEdge { byte: b, next: new_id })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                }
                cur = usize::try_from(new_id).unwrap_or(0);
            }
        }
        if let Some(slot) = best_arms.get_mut(cur)
            && arm_u16 < *slot
        {
            *slot = arm_u16;
        }
    }

    let mut nodes: Vec<TrieNode, A> =
        Vec::try_with_capacity_in(best_arms.len(), alloc).map_err(RegexDfaError::alloc)?;
    let mut edges: Vec<TrieEdge, A> = Vec::new_in(alloc);
    for idx in 0..best_arms.len() {
        let best_arm = best_arms.get(idx).copied().unwrap_or(NO_ARM);
        let edges_start = u32::try_from(edges.len()).unwrap_or(0);
        if let Some(list) = adj.get_mut(idx) {
            list.as_mut_slice().sort_unstable_by_key(|e| e.byte);
            let edges_len = u16::try_from(list.len()).unwrap_or(0);
            edges.try_extend_from_slice(list.as_slice()).map_err(RegexDfaError::alloc)?;
            nodes
                .try_push(TrieNode { best_arm, edges_start, edges_len })
                .map_err(|r| RegexDfaError::alloc(r.why))?;
        }
    }

    Ok(Some(ReverseSuffixTrie { nodes, edges }))
}

/// Returns `Some(literal)` if `ast` is strictly `.*<literal>` (case-sensitive literals, dot-all).
fn extract_pure_suffix_literal<A: Allocator + Copy>(
    ast: &Ast<A>,
    alloc: A,
) -> Result<Option<String<A>>, RegexDfaError> {
    if !ast.named_captures.is_empty() {
        return Ok(None);
    }
    let Some(Node::Concat { children_start, children_len }) = ast_node(ast, ast.root) else {
        return Ok(None);
    };
    if children_len < 2 {
        return Ok(None);
    }
    let first = ast_child(ast, children_start, 0);
    let Some(Node::Repeat { inner, min: 0, max: None, .. }) = ast_node(ast, first) else {
        return Ok(None);
    };
    if !matches!(ast_node(ast, inner), Some(Node::AnyChar { dot_all: true })) {
        return Ok(None);
    }
    let mut lit = String::new_in(alloc);
    for idx in 1..children_len {
        let child = ast_child(ast, children_start, idx);
        match ast_node(ast, child) {
            Some(Node::Literal { ch, case_insensitive: false }) => {
                lit.try_push(ch).map_err(RegexDfaError::alloc)?;
            }
            _ => return Ok(None),
        }
    }
    if lit.is_empty() {
        return Ok(None);
    }
    Ok(Some(lit))
}

// ============================================================================
// Single-Pass Compiled Multi-Arm DFA + Capture Extraction
// ============================================================================

/// Compiled single-pass multi-arm regex dispatcher ready for `body_lower` / runtime execution.
#[derive(Debug)]
pub struct CompiledMultiDfa<A: Allocator> {
    minterms: MintermTable<A>,
    dfa: CompleteDfa<A>,
    suffix_fast_path: Option<ReverseSuffixTrie<A>>,
    /// Per-arm PikeVM regex compiled only for arms that declare named captures `(?<name>...)`.
    capture_extractors: Vec<Option<Regex<A>>, A>,
    max_steps: usize,
}

impl<A: Allocator> CompiledMultiDfa<A> {
    /// Borrow the underlying minimal complete combined DFA.
    #[inline]
    pub fn dfa(&self) -> &CompleteDfa<A> {
        &self.dfa
    }

    /// Borrow the shared Unicode minterm table.
    #[inline]
    pub fn minterms(&self) -> &MintermTable<A> {
        &self.minterms
    }

    /// Borrow the reverse-trie suffix fast path if all arms were pure `re".*<literal>"` patterns.
    #[inline]
    pub fn suffix_fast_path(&self) -> Option<&ReverseSuffixTrie<A>> {
        self.suffix_fast_path.as_ref()
    }

    /// Execute the compiled matcher in a single linear pass, returning the winning (lowest-index)
    /// arm matching the entire `input`, or `None`.
    pub fn match_arm(&self, input: &str) -> Option<usize> {
        if let Some(trie) = &self.suffix_fast_path {
            return trie.match_arm(input);
        }
        self.dfa.match_arm(input, &self.minterms)
    }

    /// Execute the single-pass DFA and extract all named `&str` captures for the winning arm.
    pub fn match_and_capture<'t, S: Allocator + Copy>(
        &'t self,
        input: &'t str,
        scratch: S,
    ) -> Result<Option<MatchedArm<'t, S>>, RegexDfaError> {
        let Some(arm_index) = self.match_arm(input) else {
            return Ok(None);
        };
        let mut captures: Vec<(&'t str, Option<&'t str>), S> = Vec::new_in(scratch);
        if let Some(Some(re)) = self.capture_extractors.get(arm_index)
            && let Some(caps) = re
                .captures_full(input, self.max_steps, scratch)
                .map_err(|error| RegexDfaError::new(RegexDfaErrorKind::Parse { arm: arm_index, error }))?
        {
            for &nc in re.named_captures() {
                let name = re.capture_name(nc);
                let grp = usize::try_from(nc.group).unwrap_or(0);
                let val = caps.group_str(input, grp);
                captures.try_push((name, val)).map_err(|r| RegexDfaError::alloc(r.why))?;
            }
        }
        Ok(Some(MatchedArm { arm_index, captures }))
    }
}

// ============================================================================
// Public Entry Point: Exact Exhaustiveness + Shadowing + Multi-Arm Compiler
// ============================================================================

/// Analyze a sequence of `re"..."` match arms for dead/shadowed arms, exact exhaustiveness,
/// named `&str` capture bindings, and compile a single-pass [`CompiledMultiDfa`].
pub fn check_regex_match<A: Allocator + Copy>(
    arms: &[RegexArm<'_>],
    has_wildcard: bool,
    limits: RegexDfaLimits,
    alloc: A,
) -> Result<RegexMatchReport<A>, RegexDfaError> {
    check_regex_match_planted(arms, has_wildcard, limits, alloc, RegexDfaPlant::None)
}

/// Same as [`check_regex_match`], with an explicit [`RegexDfaPlant`] for oracle verification.
pub fn check_regex_match_planted<A: Allocator + Copy>(
    arms: &[RegexArm<'_>],
    has_wildcard: bool,
    limits: RegexDfaLimits,
    alloc: A,
    plant: RegexDfaPlant,
) -> Result<RegexMatchReport<A>, RegexDfaError> {
    if arms.len() >= usize::from(NO_ARM) {
        return Err(RegexDfaError::new(RegexDfaErrorKind::TooManyArms { count: arms.len() }));
    }

    // 1. Parse every arm once using `blaze_regex::parse` with `ParseOptions::DOT_ALL`.
    let mut asts: Vec<Ast<A>, A> =
        Vec::try_with_capacity_in(arms.len(), alloc).map_err(RegexDfaError::alloc)?;
    let mut arm_captures: Vec<ArmCaptures<A>, A> =
        Vec::try_with_capacity_in(arms.len(), alloc).map_err(RegexDfaError::alloc)?;
    let mut capture_extractors: Vec<Option<Regex<A>>, A> =
        Vec::try_with_capacity_in(arms.len(), alloc).map_err(RegexDfaError::alloc)?;

    for (arm_idx, arm) in arms.iter().enumerate() {
        let ast = parse_pattern(arm.pattern, limits.regex, ParseOptions::DOT_ALL, alloc)
            .map_err(|error| RegexDfaError::new(RegexDfaErrorKind::Parse { arm: arm_idx, error }))?;

        let mut bindings: Vec<CaptureBinding<A>, A> = Vec::new_in(alloc);
        for &nc in ast.named_captures.as_slice() {
            let mut name = String::new_in(alloc);
            name.try_push_str(ast.capture_name(nc)).map_err(RegexDfaError::alloc)?;
            let group = usize::try_from(nc.group).unwrap_or(0);
            bindings.try_push(CaptureBinding { name, group }).map_err(|r| RegexDfaError::alloc(r.why))?;
        }

        let extractor = if bindings.is_empty() {
            None
        } else {
            let re = Regex::compile_with_options(
                arm.pattern,
                limits.regex,
                ParseOptions::DOT_ALL,
                alloc,
            )
            .map_err(|error| RegexDfaError::new(RegexDfaErrorKind::Parse { arm: arm_idx, error }))?;
            Some(re)
        };

        arm_captures
            .try_push(ArmCaptures { arm_index: arm_idx, bindings })
            .map_err(|r| RegexDfaError::alloc(r.why))?;
        capture_extractors.try_push(extractor).map_err(|r| RegexDfaError::alloc(r.why))?;
        asts.try_push(ast).map_err(|r| RegexDfaError::alloc(r.why))?;
    }

    // 2. Partition Unicode scalars into minimal disjoint equivalence classes across all arms.
    let minterms = MintermTable::build(asts.as_slice(), limits, alloc)?;
    let num_classes = minterms.len();

    // 3. Compile each arm to its minimal complete DFA and check exact shadowing/inclusion.
    let mut union_dfa = CompleteDfa::empty_language(num_classes, alloc)?;
    let mut dead_arms: Vec<DeadArm<A>, A> = Vec::new_in(alloc);

    for (arm_idx, ast) in asts.as_slice().iter().enumerate() {
        let nfa = compile_minterm_nfa(ast, 0, Some(arm_idx), &minterms, limits, alloc)?;
        let raw_dfa = subset_construct(&nfa, num_classes, Some(arm_idx), limits.max_dfa_states, alloc)?;
        let arm_dfa = minimize_dfa(&raw_dfa, alloc)?;

        // Arm `k` is dead iff `L(R_k) \ U_{<k} == ∅`.
        let diff = product_dfa(&arm_dfa, &union_dfa, ProductMode::Difference, limits.max_dfa_states, alloc)?;
        let uncovered = shortest_witness(&diff, true, &minterms, alloc)?;
        if uncovered.is_none() {
            let witness = shortest_witness(&arm_dfa, true, &minterms, alloc)?;
            dead_arms
                .try_push(DeadArm { arm_index: arm_idx, shadowed_by: None, witness })
                .map_err(|r| RegexDfaError::alloc(r.why))?;
        } else {
            let next_union =
                product_dfa(&union_dfa, &arm_dfa, ProductMode::Union, limits.max_dfa_states, alloc)?;
            union_dfa = minimize_dfa(&next_union, alloc)?;
        }
    }

    // 4. Exact exhaustiveness check: `Σ* ⊆ U` iff no non-accepting state is reachable in `U`.
    let (exhaustive, missing_witness) = if has_wildcard {
        (true, None)
    } else if plant == RegexDfaPlant::SkipComplementCheck {
        (true, None)
    } else {
        let missing = shortest_witness(&union_dfa, false, &minterms, alloc)?;
        (missing.is_none(), missing)
    };

    // 5. Compile single-pass combined Multi-Arm DFA + optional reverse-trie suffix fast path.
    let combined_nfa = compile_combined_minterm_nfa(asts.as_slice(), &minterms, limits, alloc)?;
    let combined_raw =
        subset_construct(&combined_nfa, num_classes, None, limits.max_dfa_states, alloc)?;
    let combined_dfa = minimize_dfa(&combined_raw, alloc)?;
    // A dead arm’s witness is covered by an earlier arm. The combined DFA
    // already records the first matching arm for every accepting state.
    for dead in dead_arms.as_mut_slice() {
        dead.shadowed_by = dead.witness.as_ref().and_then(|w| combined_dfa.match_arm(w.as_str(), &minterms));
    }
    let suffix_fast_path = try_build_reverse_suffix_trie(asts.as_slice(), alloc)?;

    let compiled = CompiledMultiDfa {
        minterms,
        dfa: combined_dfa,
        suffix_fast_path,
        capture_extractors,
        max_steps: limits.regex.most_steps,
    };

    Ok(RegexMatchReport { dead_arms, exhaustive, missing_witness, arm_captures, compiled })
}

// ============================================================================
// Small Allocation Helpers
// ============================================================================

fn try_fill_u32<A: Allocator>(len: usize, val: u32, alloc: A) -> Result<Vec<u32, A>, RegexDfaError> {
    let mut out = Vec::try_with_capacity_in(len, alloc).map_err(RegexDfaError::alloc)?;
    for _ in 0..len {
        out.try_push(val).map_err(|r| RegexDfaError::alloc(r.why))?;
    }
    Ok(out)
}

fn try_fill_u64<A: Allocator>(len: usize, val: u64, alloc: A) -> Result<Vec<u64, A>, RegexDfaError> {
    let mut out = Vec::try_with_capacity_in(len, alloc).map_err(RegexDfaError::alloc)?;
    for _ in 0..len {
        out.try_push(val).map_err(|r| RegexDfaError::alloc(r.why))?;
    }
    Ok(out)
}

fn try_fill_u8<A: Allocator>(len: usize, val: u8, alloc: A) -> Result<Vec<u8, A>, RegexDfaError> {
    let mut out = Vec::try_with_capacity_in(len, alloc).map_err(RegexDfaError::alloc)?;
    for _ in 0..len {
        out.try_push(val).map_err(|r| RegexDfaError::alloc(r.why))?;
    }
    Ok(out)
}

// ============================================================================
// Comprehensive Unit Tests + Planted-Bug Control
// ============================================================================

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_regex::RegexErrorKind;

    use super::*;

    #[test]
    fn shadowed_arm_reports_concrete_witness_matching_both() {
        let h = heap();
        let a = h.alloc();
        let arms = [RegexArm { pattern: r".*\.gz" }, RegexArm { pattern: r".*\.tar\.gz" }];

        let report =
            check_regex_match(&arms, true, RegexDfaLimits::SHIPPED, a).expect("check_regex_match");
        assert_eq!(report.dead_arms.len(), 1, "arm 1 must be flagged as dead/shadowed");
        let dead = &report.dead_arms[0];
        assert_eq!(dead.arm_index, 1);
        assert_eq!(dead.shadowed_by, Some(0));
        let witness = dead.witness.as_ref().expect("concrete witness string").as_str();
        assert_eq!(witness, ".tar.gz");

        // Verify the concrete witness matches BOTH arm 0 and arm 1.
        let r0 = Regex::compile_with_options(
            arms[0].pattern,
            RegexLimits::USUAL,
            ParseOptions::DOT_ALL,
            a,
        )
        .expect("r0");
        let r1 = Regex::compile_with_options(
            arms[1].pattern,
            RegexLimits::USUAL,
            ParseOptions::DOT_ALL,
            a,
        )
        .expect("r1");
        assert!(r0.is_full_match(witness, RegexLimits::USUAL.most_steps, a).expect("m0"));
        assert!(r1.is_full_match(witness, RegexLimits::USUAL.most_steps, a).expect("m1"));
    }

    #[test]
    fn shadow_witness_keeps_first_winner_across_gaps_in_arm_tags() {
        let h = heap();
        let arms = [
            RegexArm { pattern: "a" },
            RegexArm { pattern: "a" },
            RegexArm { pattern: "[bc]" },
            RegexArm { pattern: "[cd]" },
            RegexArm { pattern: "c" },
        ];
        let report = check_regex_match(&arms, true, RegexDfaLimits::SHIPPED, h.alloc()).expect("check");
        assert_eq!(report.dead_arms.len(), 2);
        assert_eq!(report.dead_arms[0].shadowed_by, Some(0));
        assert_eq!(report.dead_arms[1].arm_index, 4);
        assert_eq!(report.dead_arms[1].shadowed_by, Some(2));
        assert_eq!(report.compiled.match_arm("d"), Some(3));
    }

    #[test]
    fn valid_specificity_order_has_zero_dead_arms_and_uses_suffix_fast_path() {
        let h = heap();
        let a = h.alloc();
        let arms = [
            RegexArm { pattern: r".*\.tar\.gz" },
            RegexArm { pattern: r".*\.gz" },
            RegexArm { pattern: r".*\.bzex01" },
        ];

        let report =
            check_regex_match(&arms, true, RegexDfaLimits::SHIPPED, a).expect("check_regex_match");
        assert!(report.dead_arms.is_empty(), "valid order must have 0 dead arms");
        assert!(report.exhaustive);
        assert!(
            report.compiled.suffix_fast_path().is_some(),
            "pure suffix arms must activate the reverse-trie suffix fast path"
        );

        // Verify exact first-match priority on both the fast path AND the full combined DFA.
        let cases = [
            ("archive.tar.gz", Some(0)),
            (".tar.gz", Some(0)),
            ("notes.gz", Some(1)),
            ("bundle.bzex01", Some(2)),
            ("readme.txt", None),
        ];
        for (input, expected) in cases {
            assert_eq!(report.compiled.match_arm(input), expected, "fast path input={input:?}");
            assert_eq!(
                report.compiled.dfa().match_arm(input, report.compiled.minterms()),
                expected,
                "combined DFA input={input:?}"
            );
        }
    }

    #[test]
    fn exhaustiveness_proves_complete_sets_and_emits_counterexamples() {
        let h = heap();
        let a = h.alloc();

        // Non-exhaustive without `_`: `re"[a-z]+"` + `re"[0-9]+"`.
        let incomplete = [RegexArm { pattern: "[a-z]+" }, RegexArm { pattern: "[0-9]+" }];
        let rep = check_regex_match(&incomplete, false, RegexDfaLimits::SHIPPED, a).expect("check");
        assert!(!rep.exhaustive);
        let witness = rep.missing_witness.as_ref().expect("counterexample witness").as_str();
        assert_eq!(witness, "", "shortest uncovered string must be empty string");
        assert_eq!(rep.compiled.match_arm(witness), None);

        // Add `re""` -> still missing non-alphanumeric single char like `"!"`.
        let still_incomplete = [
            RegexArm { pattern: "" },
            RegexArm { pattern: "[a-z]+" },
            RegexArm { pattern: "[0-9]+" },
        ];
        let rep2 = check_regex_match(&still_incomplete, false, RegexDfaLimits::SHIPPED, a)
            .expect("check");
        assert!(!rep2.exhaustive);
        let w2 = rep2.missing_witness.as_ref().expect("counterexample witness").as_str();
        assert_eq!(w2.chars().count(), 1);
        assert_eq!(rep2.compiled.match_arm(w2), None, "witness must not match any arm");

        // `re".*"` alone proves 100% exhaustive with NO `_` arm!
        let star = [RegexArm { pattern: ".*" }];
        let rep_star = check_regex_match(&star, false, RegexDfaLimits::SHIPPED, a).expect("star");
        assert!(rep_star.exhaustive);
        assert!(rep_star.missing_witness.is_none());

        // `re""` + `re".+"` proves 100% exhaustive with NO `_` arm!
        let split_all = [RegexArm { pattern: "" }, RegexArm { pattern: ".+" }];
        let rep_split =
            check_regex_match(&split_all, false, RegexDfaLimits::SHIPPED, a).expect("split");
        assert!(rep_split.exhaustive);
        assert!(rep_split.missing_witness.is_none());
        assert!(rep_split.dead_arms.is_empty());
    }

    #[test]
    fn named_captures_extract_exact_str_bindings() {
        let h = heap();
        let a = h.alloc();
        let arms = [
            RegexArm { pattern: r"/v(?<ver>[0-9]+)/(?<rest>.*)" },
            RegexArm { pattern: r"/health" },
        ];

        let report = check_regex_match(&arms, true, RegexDfaLimits::SHIPPED, a).expect("check");
        assert!(report.dead_arms.is_empty());
        assert_eq!(report.arm_captures[0].bindings.len(), 2);
        assert_eq!(report.arm_captures[0].bindings[0].name.as_str(), "ver");
        assert_eq!(report.arm_captures[0].bindings[1].name.as_str(), "rest");
        assert!(report.arm_captures[1].bindings.is_empty());

        let matched = report
            .compiled
            .match_and_capture("/v2/users/42", a)
            .expect("match_and_capture")
            .expect("matched arm 0");
        assert_eq!(matched.arm_index, 0);
        assert_eq!(
            matched.captures.as_slice(),
            &[("ver", Some("2")), ("rest", Some("users/42"))]
        );

        let health = report
            .compiled
            .match_and_capture("/health", a)
            .expect("health")
            .expect("matched arm 1");
        assert_eq!(health.arm_index, 1);
        assert!(health.captures.is_empty());

        // Optional non-participating capture (`None`) vs empty capture (`Some("")`).
        let opt_arms = [
            RegexArm { pattern: r"(?<x>a)?b" },
            RegexArm { pattern: r"(?<y>a*)c" },
        ];
        let opt_rep = check_regex_match(&opt_arms, true, RegexDfaLimits::SHIPPED, a).expect("opt");
        let m_absent = opt_rep.compiled.match_and_capture("b", a).expect("b").expect("arm 0");
        assert_eq!(m_absent.captures.as_slice(), &[("x", None)]);
        let m_empty = opt_rep.compiled.match_and_capture("c", a).expect("c").expect("arm 1");
        assert_eq!(m_empty.captures.as_slice(), &[("y", Some(""))]);
    }

    #[test]
    fn combined_single_pass_dfa_respects_exact_first_match_priority() {
        let h = heap();
        let a = h.alloc();
        let arms = [
            RegexArm { pattern: r"[0-9]{4}-[0-9]{2}-[0-9]{2}" },
            RegexArm { pattern: r"[0-9-]+" },
            RegexArm { pattern: r"[^/]+" },
        ];

        let report = check_regex_match(&arms, true, RegexDfaLimits::SHIPPED, a).expect("check");
        assert!(report.dead_arms.is_empty());
        assert_eq!(report.compiled.match_arm("2026-12-09"), Some(0));
        assert_eq!(report.compiled.match_arm("123-456"), Some(1));
        assert_eq!(report.compiled.match_arm("hello-world"), Some(2));
        assert_eq!(report.compiled.match_arm("a/b"), None);
    }

    #[test]
    fn rejects_non_regular_constructs_and_bounds_exponential_dfa_blowup() {
        let h = heap();
        let a = h.alloc();

        let err_backref =
            check_regex_match(&[RegexArm { pattern: r"([a-z]+)-\1" }], true, RegexDfaLimits::SHIPPED, a)
                .expect_err("backreference must fail");
        assert!(matches!(
            err_backref.kind,
            RegexDfaErrorKind::Parse {
                arm: 0,
                error: RegexError { kind: RegexErrorKind::BackreferenceNotRegular, .. }
            }
        ));

        let err_look =
            check_regex_match(&[RegexArm { pattern: r"(?=foo)foobar" }], true, RegexDfaLimits::SHIPPED, a)
                .expect_err("lookaround must fail");
        assert!(matches!(
            err_look.kind,
            RegexDfaErrorKind::Parse {
                arm: 0,
                error: RegexError { kind: RegexErrorKind::LookaroundNotRegular, .. }
            }
        ));

        // Exponential DFA blowup `.*a.{12}` under a tight state budget must fail cleanly.
        let tight = RegexDfaLimits { max_dfa_states: 32, ..RegexDfaLimits::SHIPPED };
        let err_blowup = check_regex_match(&[RegexArm { pattern: ".*a.{12}" }], true, tight, a)
            .expect_err("exponential blowup must hit state budget");
        assert!(matches!(
            err_blowup.kind,
            RegexDfaErrorKind::DfaStateBudgetExceeded { limit: 32, .. }
        ));

        // Nested empty repeats `(?:){100}{100}{100}` must hit compile-step budget cleanly.
        let err_empty_rep = check_regex_match(
            &[RegexArm { pattern: "(?:){100}{100}{100}" }],
            true,
            RegexDfaLimits::SHIPPED,
            a,
        )
        .expect_err("nested empty repeats must hit NFA compile budget");
        assert!(matches!(
            err_empty_rep.kind,
            RegexDfaErrorKind::NfaStateBudgetExceeded { arm: Some(0), .. }
        ));
    }

    #[test]
    fn planted_bug_skip_complement_check_is_caught_by_oracle() {
        let h = heap();
        let a = h.alloc();
        let oracle = |plant: RegexDfaPlant| -> bool {
            let arms = [RegexArm { pattern: "[a-z]+" }, RegexArm { pattern: "[0-9]+" }];
            let rep = check_regex_match_planted(&arms, false, RegexDfaLimits::SHIPPED, a, plant)
                .expect("check");
            // Oracle property: without `_`, `"[a-z]+" | "[0-9]+"` is NOT exhaustive, and the
            // reported witness MUST fail to match every arm.
            if rep.exhaustive {
                return false;
            }
            let Some(w) = rep.missing_witness.as_ref() else {
                return false;
            };
            rep.compiled.match_arm(w.as_str()).is_none()
        };

        assert!(oracle(RegexDfaPlant::None), "real engine must satisfy exhaustiveness oracle");
        assert!(
            !oracle(RegexDfaPlant::SkipComplementCheck),
            "oracle must catch planted SkipComplementCheck bug"
        );
    }
}
