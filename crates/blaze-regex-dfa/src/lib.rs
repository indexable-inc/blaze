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

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_own::blaze_int::idx as wide;
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, String, replace_linear, swap_linear};
use blaze_regex::parse::{AnchorKind, Ast, CharRange, Node, NodeId, ParseOptions, parse_pattern};
use blaze_regex::{Regex, RegexError, RegexLimits};

/// Sentinel indicating no arm accepts at a DFA / trie state.
pub const NO_ARM: u16 = u16::MAX;

/// Total number of valid Unicode scalar values (`0..0xD800` + `0xE000..=0x10FFFF`).
const UNICODE_SCALAR_COUNT: u32 = 0x10_F800;
const SURROGATE_START: u32 = 0xD800;
const SURROGATE_LEN: u32 = 0x800;

// Absolute ceilings apply even to callers supplying usize::MAX. Together
// these bound NFA class words to 2 MiB and retained subset rows to 16 MiB.
const MAX_NFA_STATES: usize = 8_192;
const MAX_DFA_STATES: usize = 16_384;
const MAX_MINTERMS: usize = 2_048;
const MAX_TRANSITIONS: usize = 2_097_152;
const MAX_PATTERN_BYTES: usize = 1 << 20;
const MAX_CAPTURE_STATES: usize = 1 << 16;
const MAX_WITNESS_CHARS: usize = 1 << 20;
const MAX_SUBSET_WORK: usize = 1 << 28;

/// Explicit compile-time budgets for the regex DFA engine.
/// Effective limits never exceed 8192 NFA states, 16384 DFA states, 2048
/// classes or 2097152 transitions. Patterns share 1 MiB of source, capture
/// extractors share 65536 states and witnesses share 1048576 scalars.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegexDfaLimits {
    /// Underlying parser / PikeVM budgets, capped at [`RegexLimits::USUAL`]
    /// except for repetition counts, which may reach 8192.
    pub regex: RegexLimits,
    /// Maximum combined NFA states, including accepts and arm splits.
    /// Also bounds retained AST entries and expansion frames (16x, minimum 1024 each).
    pub max_nfa_states: usize,
    /// Maximum states in subset construction or nodes in the optional suffix index.
    /// Subset construction separately caps total work at 2^28 units across
    /// bitset words, active instructions, closure visits and hash collisions.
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

    fn bounded(mut self) -> Self {
        self.max_nfa_states = self.max_nfa_states.min(MAX_NFA_STATES);
        self.max_dfa_states = self.max_dfa_states.min(MAX_DFA_STATES);
        self.max_minterms = self.max_minterms.min(MAX_MINTERMS);
        let regex = &mut self.regex;
        regex.most_pattern_bytes = regex.most_pattern_bytes.min(RegexLimits::USUAL.most_pattern_bytes);
        regex.most_states = regex.most_states.min(RegexLimits::USUAL.most_states);
        regex.most_captures = regex.most_captures.min(RegexLimits::USUAL.most_captures);
        regex.most_repeat = regex.most_repeat.min(MAX_NFA_STATES);
        regex.most_steps = regex.most_steps.min(RegexLimits::USUAL.most_steps);
        self
    }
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
    /// NFA construction exceeded a source, expansion or state budget.
    NfaStateBudgetExceeded { arm: Option<usize>, limit: usize },
    /// DFA analysis exceeded a state, transition or work budget.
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
    fn index<T>(self, value: Result<T, core::num::TryFromIntError>) -> Result<T, Self> {
        // TryFromIntError carries no data. Report the owning arm and budget instead.
        value.or(Err(self))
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
                write!(f, "regex arm {arm}: NFA exceeded compile-time budget ({limit})")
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

/// Read-only rows retained by a compiled matcher or its analysis report.
/// The compiler grows these through the erased handle of `storage`. Keep the
/// original provider with the completed rows so they can outlive that handle.
#[derive(Debug)]
pub struct DfaTable<T, A: Allocator> {
    rows: CapVec<T>,
    storage: A,
}

impl<T, A: Allocator> DfaTable<T, A> {
    fn new(storage: A) -> Self {
        Self { rows: CapVec::new(), storage }
    }

    fn with_capacity(count: usize, storage: A) -> Result<Self, RegexDfaError> using alloc: Alloc<'_> {
        let rows = CapVec::try_with_capacity(count).map_err(RegexDfaError::alloc)?;
        Ok(Self { rows, storage })
    }

    /// All rows in compilation order.
    pub fn as_slice(&self) -> &[T] {
        self.rows.as_slice()
    }

    /// Number of initialized rows.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Whether this table has no rows.
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Borrow a row by its zero-based index.
    pub fn get(&self, index: usize) -> Option<&T> {
        self.rows.get(index)
    }
}

impl<T, A: Allocator> Drop for DfaTable<T, A> {
    fn drop(&mut self) {
        replace_linear(&mut self.rows, CapVec::new()).drop_with_fn(&self.storage, drop);
    }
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
    pub bindings: DfaTable<CaptureBinding<A>, A>,
}

/// Full compile-time analysis and compiled single-pass matcher produced by [`check_regex_match`].
#[derive(Debug)]
pub struct RegexMatchReport<A: Allocator> {
    /// All dead / shadowed arms in source order.
    pub dead_arms: DfaTable<DeadArm<A>, A>,
    /// `true` iff `has_wildcard` or `Σ* ⊆ ⋃_i L(R_i)`.
    pub exhaustive: bool,
    /// When `!exhaustive`, a shortest concrete string not matched by any arm.
    pub missing_witness: Option<String<A>>,
    /// Exact named `&str` capture bindings declared by each arm.
    pub arm_captures: DfaTable<ArmCaptures<A>, A>,
    /// Compiled single-pass multi-arm DFA (+ optional reverse-trie suffix fast path).
    pub compiled: CompiledMultiDfa<A>,
}

/// Result of matching an input string and extracting any named captures for the winning arm.
#[blaze::linear]
#[derive(Debug)]
pub struct MatchedArm<'t> {
    /// 0-based index of the first matching arm.
    pub arm_index: usize,
    /// Extracted `(binding_name, matched_slice)` pairs in declaration order (`None` when an
    /// optional capture group did not participate, vs `Some("")` for an empty match).
    pub captures: CapVec<(&'t str, Option<&'t str>)>,
}

impl DropWith<Alloc<'_>> for MatchedArm<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.captures.drop_with(alloc);
    }
}

// ============================================================================
// Unicode Dense Scalar Mapping & Minterm Partition Table
// ============================================================================

#[inline]
fn scalar_to_dense(ch: char) -> u32 {
    let cp = u32::from(ch);
    if cp < SURROGATE_START { cp } else { cp - SURROGATE_LEN }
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
    ranges: DfaTable<DenseRange, A>,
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
        if let Some(&cls) = self.ascii_class.get(wide(cp)) {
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
        // The ranges partition scalar space in order. A uniform tail either
        // includes U+007F or starts in the very next class at U+0080.
        let lo = self.ranges.as_slice().last()?.lo;
        if lo > 0x80 {
            return None;
        }
        self.ascii_class.last()?.checked_add(u16::from(lo == 0x80))
    }

    fn build(
        asts: &[Ast<A>],
        limits: RegexDfaLimits,
        output: A,
    ) -> Result<Self, RegexDfaError>
    using alloc: Alloc<'_>
    where
        A: Copy,
    {
        let mut splits = scratch(CapVec::new(), alloc);
        splits.try_push(0).map_err(|r| RegexDfaError::alloc(r.why))?;
        splits.try_push(UNICODE_SCALAR_COUNT).map_err(|r| RegexDfaError::alloc(r.why))?;

        for (arm, ast) in asts.iter().enumerate() {
            for (node_idx, &node) in ast.nodes.as_slice().iter().enumerate() {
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
                        for cr in class_ranges(ast, range_start, range_len, arm, limits.max_nfa_states)? {
                            // char::MAX maps to UNICODE_SCALAR_COUNT - 1.
                            splits.try_push(scalar_to_dense(cr.start))
                                .map_err(|r| RegexDfaError::alloc(r.why))?;
                            splits.try_push(scalar_to_dense(cr.end).strict_add(1))
                                .map_err(|r| RegexDfaError::alloc(r.why))?;
                        }
                    }
                    Node::Empty
                    | Node::Concat { .. }
                    | Node::Alt { .. }
                    | Node::Capture { .. }
                    | Node::Repeat { .. } => {}
                    Node::Anchor(kind) => validate_anchor(ast, node_idx, kind, arm)?,
                }
            }
        }

        splits.as_mut_slice().sort_unstable();
        splits.dedup();
        // Both distinct domain endpoints were inserted before the walk.
        let num_classes = splits.len().saturating_sub(1);
        let error = RegexDfaError::new(RegexDfaErrorKind::TooManyMinterms {
            count: num_classes,
            limit: limits.max_minterms,
        });
        if num_classes == 0 || num_classes > limits.max_minterms {
            return Err(error);
        }

        let mut ranges: DfaTable<DenseRange, A> = DfaTable::with_capacity(num_classes, output)?;
        for pair in splits.as_slice().windows(2) {
            let &[lo, end] = pair else { return Err(error) };
            let hi = end.checked_sub(1).ok_or(error)?;
            let rep = pick_representative(lo, hi).ok_or(error)?;
            ranges.rows.try_push(DenseRange { lo, hi, rep }).map_err(|r| RegexDfaError::alloc(r.why))?;
        }

        // Each ASCII interval contains at least one distinct ASCII scalar.
        let mut ascii_class = [0u16; 128];
        let mut cls = 0u16;
        for (byte, entry) in (0u8..128).zip(ascii_class.iter_mut()) {
            if u32::from(byte) > ranges.get(usize::from(cls)).ok_or(error)?.hi {
                cls = cls.checked_add(1).ok_or(error)?;
            }
            *entry = cls;
        }

        Ok(Self { ranges, ascii_class })
    }
}

fn push_char_split(
    splits: &mut CapVec<u32>,
    ch: char,
) -> Result<(), RegexDfaError> using alloc: Alloc<'_> {
    // The largest dense scalar is UNICODE_SCALAR_COUNT - 1.
    let d = scalar_to_dense(ch);
    splits.try_push(d).map_err(|r| RegexDfaError::alloc(r.why))?;
    splits
        .try_push(d.strict_add(1))
        .map_err(|r| RegexDfaError::alloc(r.why))?;
    Ok(())
}

/// Choose a clean, readable representative scalar from dense interval `[lo, hi]`.
fn pick_representative(lo: u32, hi: u32) -> Option<char> {
    const PREFERRED: &[char] = &['!', 'a', '0', '_', '/', '.', '-', ' '];
    for &ch in PREFERRED {
        let d = scalar_to_dense(ch);
        if d >= lo && d <= hi {
            return Some(ch);
        }
    }
    let print_lo = lo.max(0x21);
    let print_hi = hi.min(0x7E);
    dense_to_scalar(if print_lo <= print_hi { print_lo } else { lo })
}

// ============================================================================
// Minterm Thompson NFA (Iterative, Bounded, Zero Recursion)
// ============================================================================

#[derive(Clone, Copy, Debug)]
enum NfaInst {
    Step { bitset_word_start: usize, next: u32 },
    Split { a: u32, b: u32 },
    Accept { arm: u16 },
}

#[blaze::linear]
struct MintermNfa {
    states: CapVec<NfaInst>,
    /// Flat array of minterm bitsets (`words_per_class` words per `Step` instruction).
    class_words: CapVec<u64>,
    words_per_class: usize,
    start: u32,
}

impl DropWith<Alloc<'_>> for MintermNfa {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        (self.states, self.class_words).drop_with(alloc);
    }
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

fn nfa_limit(arm: Option<usize>, limit: usize) -> RegexDfaError {
    RegexDfaError::new(RegexDfaErrorKind::NfaStateBudgetExceeded { arm, limit })
}

fn class_ranges<A: Allocator>(
    ast: &Ast<A>,
    start: u32,
    len: u32,
    arm: usize,
    limit: usize,
) -> Result<&[CharRange], RegexDfaError> {
    let error = nfa_limit(Some(arm), limit);
    let start = error.index(usize::try_from(start))?;
    let len = error.index(usize::try_from(len))?;
    let end = start.checked_add(len).ok_or(error)?;
    ast.ranges.as_slice().get(start..end).ok_or(error)
}

#[blaze::pure]
fn bitset_words(bits: usize) -> usize {
    bits.div_ceil(64)
}

fn compile_combined_minterm_nfa<A: Allocator + Copy>(
    asts: &[Ast<A>],
    minterms: &MintermTable<A>,
    limits: RegexDfaLimits,
) -> Result<MintermNfa, RegexDfaError> using alloc: Alloc<'_> {
    let words_per_class = bitset_words(minterms.len());
    let mut states = scratch(CapVec::new(), alloc);
    let mut class_words = scratch(CapVec::new(), alloc);
    let mut remaining = compile_budget(limits);
    let mut start = None;

    for (arm_idx, ast) in asts.iter().enumerate() {
        let overflow = RegexDfaError::new(RegexDfaErrorKind::TooManyArms { count: asts.len() });
        let arm_tag = overflow.index(u16::try_from(arm_idx))?;
        if arm_tag == NO_ARM {
            return Err(overflow);
        }

        let entry = emit_ast_into_nfa(
            ast,
            &mut remaining,
            arm_tag,
            arm_idx,
            minterms,
            words_per_class,
            limits.max_nfa_states,
            &mut states,
            &mut class_words,
        )?;
        start = Some(match start {
            None => entry,
            Some(tail) => push_nfa_state(
                &mut states,
                NfaInst::Split { a: entry, b: tail },
                None,
                limits.max_nfa_states,
            )?,
        });
    }

    // No start instruction for an empty union. Subset construction seeds
    // the empty set directly, so it needs only one rejecting DFA state.
    let start = start.unwrap_or(0);
    Ok(MintermNfa {
        states: LinearGuard::dismiss(states),
        class_words: LinearGuard::dismiss(class_words),
        words_per_class,
        start,
    })
}

// Share the expansion allowance across arms, including repeats of empty groups.
fn compile_budget(limits: RegexDfaLimits) -> usize {
    limits.max_nfa_states.saturating_mul(16).max(1_024)
}

// Check even nodes under {0}, which the Thompson emitter never visits.
fn validate_anchor<A: Allocator>(
    ast: &Ast<A>,
    index: usize,
    kind: AnchorKind,
    arm: usize,
) -> Result<(), RegexDfaError> {
    let error = RegexDfaError::new(RegexDfaErrorKind::UnsupportedAnchor { arm, kind });
    let target = NodeId(error.index(u32::try_from(index))?);
    let at_start = match kind {
        AnchorKind::StartText => true,
        AnchorKind::EndText => false,
        AnchorKind::StartLine | AnchorKind::EndLine
        | AnchorKind::WordBoundary | AnchorKind::NonWordBoundary => return Err(error),
    };
    if target == ast.root {
        return Ok(());
    }
    let Some(Node::Concat { children_start, children_len }) = ast_node(ast, ast.root) else {
        return Err(error);
    };
    let offset = if at_start { 0 } else { children_len.checked_sub(1).ok_or(error)? };
    if ast_child(ast, children_start, offset) != Some(target) {
        return Err(error);
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "each arm supplies its own AST and budget while sharing the NFA state and class buffers")]
fn emit_ast_into_nfa<A: Allocator + Copy>(
    ast: &Ast<A>,
    fuel: &mut usize,
    arm_tag: u16,
    arm: usize,
    minterms: &MintermTable<A>,
    words_per_class: usize,
    max_states: usize,
    states: &mut CapVec<NfaInst>,
    class_words: &mut CapVec<u64>,
) -> Result<u32, RegexDfaError> using alloc: Alloc<'_> {
    let mut frames = scratch(CapVec::new(), alloc);
    let mut results = scratch(CapVec::new(), alloc);

    let arm_for_err = Some(arm);
    let error = nfa_limit(arm_for_err, max_states);
    let accept = push_nfa_state(states, NfaInst::Accept { arm: arm_tag }, arm_for_err, max_states)?;
    frames
        .try_push(NfaBuildFrame::Emit { node: ast.root, next: accept })
        .map_err(|r| RegexDfaError::alloc(r.why))?;

    while let Some(frame) = frames.pop() {
        *fuel = fuel.checked_sub(1).ok_or(error)?;
        // Every pending frame still needs a visit, even if it emits no states.
        if frames.len() > *fuel {
            return Err(error);
        }
        match frame {
            NfaBuildFrame::Emit { node, next } => {
                match ast_node(ast, node).ok_or(error)? {
                    // All anchors were validated before emission.
                    Node::Empty | Node::Anchor(_) => {
                        results.try_push(next).map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                    Node::Literal { ch, case_insensitive } => {
                        let (start_w, row) = push_zero_bitset(class_words, words_per_class)?;
                        set_minterm_bit(row, minterms.classify(ch), error)?;
                        if case_insensitive {
                            set_minterm_bit(row, minterms.classify(ch.to_ascii_lowercase()), error)?;
                            set_minterm_bit(row, minterms.classify(ch.to_ascii_uppercase()), error)?;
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
                        let (start_w, row) = push_zero_bitset(class_words, words_per_class)?;
                        let nl_class = minterms.classify('\n');
                        for c in 0..minterms.len() {
                            if dot_all || c != nl_class {
                                set_minterm_bit(row, c, error)?;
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
                        let (start_w, row) = push_zero_bitset(class_words, words_per_class)?;
                        let r_slice = class_ranges(ast, range_start, range_len, arm, max_states)?;
                        for (c_idx, dr) in minterms.ranges.as_slice().iter().enumerate() {
                            let rep = dr.rep;
                            let in_ranges = class_contains(r_slice, rep);
                            if in_ranges ^ negated {
                                set_minterm_bit(row, c_idx, error)?;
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
                            let last_child = ast_child(ast, children_start, last_idx).ok_or(error)?;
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
                            let child = ast_child(ast, children_start, 0).ok_or(error)?;
                            frames
                                .try_push(NfaBuildFrame::Emit { node: child, next })
                                .map_err(|r| RegexDfaError::alloc(r.why))?;
                        } else {
                            let splits = error.index(usize::try_from(children_len - 1))?;
                            let pending = splits.checked_add(2).ok_or(error)?;
                            if splits > max_states.checked_sub(states.len()).ok_or(error)?
                                || pending > fuel.checked_sub(frames.len()).ok_or(error)?
                            {
                                return Err(error);
                            }
                            frames.try_reserve(pending).map_err(RegexDfaError::alloc)?;
                            frames
                                .try_push(NfaBuildFrame::AltFinish { count: children_len })
                                .map_err(|r| RegexDfaError::alloc(r.why))?;
                            for idx in (0..children_len).rev() {
                                let child = ast_child(ast, children_start, idx).ok_or(error)?;
                                frames
                                    .try_push(NfaBuildFrame::Emit { node: child, next })
                                    .map_err(|r| RegexDfaError::alloc(r.why))?;
                            }
                        }
                    }
                    Node::Repeat { inner, min, max, .. } => match max {
                        None => {
                            if error.index(usize::try_from(min))? > *fuel {
                                return Err(error);
                            }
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
                            let opt = max_val.checked_sub(min).ok_or(error)?;
                            if error.index(usize::try_from(max_val))? > *fuel {
                                return Err(error);
                            }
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
                let tail_entry = results.pop().ok_or(error)?;
                let prev_idx = remaining.saturating_sub(1);
                let prev_child = ast_child(ast, children_start, prev_idx).ok_or(error)?;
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
                let mut tail = results.pop().ok_or(error)?;
                for _ in 1..count {
                    let head = results.pop().ok_or(error)?;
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
                let copy_entry = results.pop().ok_or(error)?;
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
                let tail_entry = results.pop().ok_or(error)?;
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
                let inner_entry = results.pop().ok_or(error)?;
                let idx = error.index(usize::try_from(split))?;
                *states.get_mut(idx).ok_or(error)? = NfaInst::Split { a: inner_entry, b: exit };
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

    if results.len() != 1 {
        return Err(error);
    }
    results.pop().ok_or(error)
}

fn push_nfa_state(
    states: &mut CapVec<NfaInst>,
    inst: NfaInst,
    arm: Option<usize>,
    limit: usize,
) -> Result<u32, RegexDfaError> using alloc: Alloc<'_> {
    if states.len() >= limit {
        return Err(RegexDfaError::new(RegexDfaErrorKind::NfaStateBudgetExceeded { arm, limit }));
    }
    let id = nfa_limit(arm, limit).index(u32::try_from(states.len()))?;
    states.try_push(inst).map_err(|r| RegexDfaError::alloc(r.why))?;
    Ok(id)
}

fn push_zero_bitset<'a>(
    words: &'a mut CapVec<u64>,
    words_per_class: usize,
) -> Result<(usize, &'a mut [u64]), RegexDfaError> using alloc: Alloc<'_> {
    let start = words.len();
    let error = nfa_limit(None, MAX_NFA_STATES);
    if words_per_class > bitset_words(MAX_MINTERMS)
        || start.checked_div(words_per_class).ok_or(error)? >= MAX_NFA_STATES
    {
        return Err(error);
    }
    words.try_reserve(words_per_class).map_err(RegexDfaError::alloc)?;
    for _ in 0..words_per_class {
        words.try_push(0).map_err(|r| RegexDfaError::alloc(r.why))?;
    }
    Ok((start, words.as_mut_slice().get_mut(start..).ok_or(error)?))
}

#[inline]
fn set_minterm_bit(row: &mut [u64], class: usize, error: RegexDfaError) -> Result<(), RegexDfaError> {
    *row.get_mut(class >> 6).ok_or(error)? |= 1u64 << (class & 63);
    Ok(())
}

#[inline]
fn ast_node<A: Allocator>(ast: &Ast<A>, id: NodeId) -> Option<Node> {
    let idx = wide(id.0);
    ast.nodes.get(idx).copied()
}

#[inline]
fn ast_child<A: Allocator>(ast: &Ast<A>, start: u32, offset: u32) -> Option<NodeId> {
    let idx = wide(start.checked_add(offset)?);
    ast.children.get(idx).copied()
}

fn class_contains(ranges: &[CharRange], ch: char) -> bool {
    // The parser sorts and merges class ranges after ASCII case folding.
    let i = ranges.partition_point(|r| r.end < ch);
    ranges.get(i).is_some_and(|r| r.start <= ch)
}

// ============================================================================
// Complete Minimal DFA, Subset Construction, Minimization & Boolean Algebra
// ============================================================================

/// A complete DFA with an explicit target for every `(state, class)` pair.
#[derive(Debug)]
pub struct CompleteDfa<A: Allocator> {
    num_states: usize,
    minterms: MintermTable<A>,
    start: u32,
    transitions: DfaTable<u32, A>,
    /// Winning arm index (`0..m`) or [`NO_ARM`] for non-accepting states.
    accept: DfaTable<u16, A>,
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
        self.minterms.len()
    }

    /// Start state index of this DFA.
    #[inline]
    pub fn start_state(&self) -> u32 {
        self.start
    }

    /// Next DFA state from `(state, class)`.
    #[inline]
    pub fn transition(&self, state: usize, class: usize) -> Option<u32> {
        if state >= self.num_states || class >= self.class_count() {
            return None;
        }
        let idx = state.checked_mul(self.class_count())?.checked_add(class)?;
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
        (0..self.class_count()).all(|cls| self.transition(state, cls) == Some(st_u32))
    }

    /// Execute the DFA in a single linear pass over `input`, returning the winning arm index or
    /// `None` if rejected or if `minterms` partitions Unicode differently.
    pub fn match_arm(&self, input: &str, minterms: &MintermTable<A>) -> Option<usize> {
        let mut state = wide(self.start);
        if !core::ptr::eq(minterms, &self.minterms)
            && minterms.ranges.as_slice() != self.minterms.ranges.as_slice()
        {
            return None;
        }
        for ch in input.chars() {
            state = wide(self.transition(state, self.minterms.classify(ch))?);
        }
        let tag = *self.accept.get(state)?;
        if tag == NO_ARM { None } else { Some(usize::from(tag)) }
    }
}

fn dfa_limit(limit: usize) -> RegexDfaError {
    RegexDfaError::new(RegexDfaErrorKind::DfaStateBudgetExceeded { arm: None, limit })
}

#[derive(Clone, Copy, Default)]
struct ArmReach {
    first: Option<usize>,
    wins: bool,
}

// Subsets are interned in BFS order. Their discovery edges form a shortest-path
// tree, including paths to losing accept tags that minimization would discard.
#[blaze::linear]
struct Discovery<A: Allocator> {
    dfa: CompleteDfa<A>,
    parents: CapVec<(usize, char)>,
    arms: CapVec<ArmReach>,
}

impl<A: Allocator> Discovery<A> {
    #[blaze::consumes]
    fn into_dfa(self, alloc: Alloc<'_>) -> CompleteDfa<A> {
        (self.parents, self.arms).drop_with(alloc);
        self.dfa
    }

    fn witness(
        &self,
        mut state: usize,
        remaining: &mut usize,
        output: A,
    ) -> Result<String<A>, RegexDfaError>
    using alloc: Alloc<'_>
    where
        A: Copy,
    {
        let error = dfa_limit(self.dfa.num_states);
        let mut reversed = scratch(CapVec::new(), alloc);
        while state != 0 {
            *remaining = remaining.checked_sub(1).ok_or(error)?;
            let &(parent, ch) = self.parents.get(state).ok_or(error)?;
            if parent >= state {
                return Err(error);
            }
            reversed.try_push(ch).map_err(|r| RegexDfaError::alloc(r.why))?;
            state = parent;
        }
        let mut out = String::new_in(output);
        while let Some(ch) = reversed.pop() {
            out.try_push(ch).map_err(RegexDfaError::alloc)?;
        }
        Ok(out)
    }
}

#[blaze::linear]
struct Subsets {
    words: CapVec<u64>,
    slots: CapVec<u32>,
    limit: usize,
}

impl DropWith<Alloc<'_>> for Subsets {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        (self.words, self.slots).drop_with(alloc);
    }
}

impl Subsets {
    fn intern(&mut self, bits: &[u64], fuel: &mut usize) -> Result<u32, RegexDfaError> using alloc: Alloc<'_> {
        let error = dfa_limit(self.limit);
        let count = self.words.len().checked_div(bits.len()).ok_or(error)?;
        // Always keep a vacant slot. Grow by powers of two without saturating
        // the mask, and reserve u32::MAX exclusively for vacant entries.
        if count >= self.slots.len() / 2 {
            let capacity = self.slots.len().checked_mul(2).ok_or(error)?;
            let mut slots = scratch(CapVec::try_from_elem(u32::MAX, capacity).map_err(RegexDfaError::alloc)?, alloc);
            for (id, row) in self.words.as_slice().chunks_exact(bits.len()).enumerate() {
                let mut slot = hash_slot(row, capacity)?;
                while *slots.get(slot).ok_or(error)? != u32::MAX {
                    *fuel = fuel.checked_sub(1).ok_or(error)?;
                    slot = next_slot(slot, capacity);
                }
                *slots.get_mut(slot).ok_or(error)? = error.index(u32::try_from(id))?;
            }
            // The guard now owns the old table and frees it on block exit.
            swap_linear(&mut self.slots, &mut *slots);
        }
        let capacity = self.slots.len();
        let mut slot = hash_slot(bits, capacity)?;
        for _ in 0..capacity {
            let id = *self.slots.get(slot).ok_or(error)?;
            if id == u32::MAX {
                if count >= self.limit {
                    return Err(error);
                }
                let id = error.index(u32::try_from(count))?;
                if id == u32::MAX {
                    return Err(error);
                }
                self.words.try_extend_from_slice(bits).map_err(RegexDfaError::alloc)?;
                *self.slots.get_mut(slot).ok_or(error)? = id;
                return Ok(id);
            }
            let row = error.index(usize::try_from(id))?;
            let base = row.checked_mul(bits.len()).ok_or(error)?;
            if self.words.as_slice().get(base..).and_then(|tail| tail.get(..bits.len())) == Some(bits) {
                return Ok(id);
            }
            // Bound the cost of adversarial collision chains.
            *fuel = fuel.checked_sub(bits.len()).ok_or(error)?;
            slot = next_slot(slot, capacity);
        }
        Err(error)
    }
}

// hash_slot requires a nonzero power of two and produces an index
// below capacity. Masking maintains that bound for every linear probe.
fn next_slot(slot: usize, capacity: usize) -> usize {
    slot.strict_add(1) & capacity.strict_sub(1)
}

fn hash_slot(bits: &[u64], capacity: usize) -> Result<usize, RegexDfaError> {
    if !capacity.is_power_of_two() {
        return Err(dfa_limit(capacity));
    }
    let mask = dfa_limit(capacity).index(u64::try_from(capacity.strict_sub(1)))?;
    dfa_limit(capacity).index(usize::try_from(hash_words(bits) & mask))
}

fn subset_construct<A: Allocator + Copy>(
    nfa: &MintermNfa,
    minterms: MintermTable<A>,
    arm_count: usize,
    limit: usize,
    output: A,
) -> Result<Discovery<A>, RegexDfaError> using alloc: Alloc<'_> {
    let error = dfa_limit(limit);
    let width = bitset_words(nfa.states.len()).max(1);
    let k = minterms.len();
    if k == 0 || k > MAX_MINTERMS || nfa.states.len() > MAX_NFA_STATES
        || nfa.words_per_class != bitset_words(k)
    {
        return Err(error);
    }
    // Reserve only for discovered rows, but reject before interning a row
    // that could never fit in the complete transition rectangle.
    let limit = limit.min(MAX_DFA_STATES).min(MAX_TRANSITIONS.checked_div(k).ok_or(error)?);
    let slots = CapVec::try_from_elem(u32::MAX, 64).map_err(RegexDfaError::alloc)?;
    let mut subsets = scratch(Subsets { words: CapVec::new(), slots, limit }, alloc);
    let mut bits = scratch(CapVec::try_from_elem(0u64, width).map_err(RegexDfaError::alloc)?, alloc);
    let mut stack = scratch(CapVec::new(), alloc);
    let mut steps = scratch(CapVec::new(), alloc);
    let mut parents = scratch(CapVec::new(), alloc);
    let mut transitions = DfaTable::new(output);
    let mut accept = DfaTable::new(output);
    let mut arms = scratch(CapVec::try_with_capacity(arm_count).map_err(RegexDfaError::alloc)?, alloc);
    for _ in 0..arm_count {
        arms.try_push(ArmReach::default()).map_err(|r| RegexDfaError::alloc(r.why))?;
    }

    // A tight state limit says nothing about how many NFA instructions
    // are active per cell. Bound actual work independently of that limit.
    let mut fuel = MAX_SUBSET_WORK;
    if !nfa.states.is_empty() {
        enqueue(nfa.start, bits.as_mut_slice(), &mut stack, error)?;
    }
    eps_closure(nfa, bits.as_mut_slice(), &mut stack, &mut fuel, error)?;
    let start = subsets.intern(bits.as_slice(), &mut fuel)?;
    parents.try_push((0usize, '\0')).map_err(|r| RegexDfaError::alloc(r.why))?;

    while accept.len() < parents.len() {
        let state = accept.len();
        let base = state.checked_mul(width).ok_or(error)?;
        let row = subsets.words.as_slice().get(base..).and_then(|tail| tail.get(..width)).ok_or(error)?;
        steps.clear();
        let mut winner = NO_ARM;
        for (i, &value) in row.iter().enumerate() {
            let mut word = value;
            while word != 0 {
                let offset = error.index(usize::try_from(word.trailing_zeros()))?;
                let idx = i.checked_mul(64).and_then(|base| base.checked_add(offset)).ok_or(error)?;
                word &= word.strict_sub(1);
                match *nfa.states.get(idx).ok_or(error)? {
                    NfaInst::Accept { arm } => {
                        let reach = arms.get_mut(usize::from(arm)).ok_or(error)?;
                        if reach.first.is_none() {
                            reach.first = Some(state);
                        }
                        winner = winner.min(arm);
                    }
                    NfaInst::Step { bitset_word_start, next } => {
                        let row = nfa.class_words.as_slice().get(bitset_word_start..)
                            .and_then(|tail| tail.get(..nfa.words_per_class)).ok_or(error)?;
                        steps.try_push((row, next))
                            .map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                    NfaInst::Split { .. } => {}
                }
            }
        }
        if winner != NO_ARM {
            arms.get_mut(usize::from(winner)).ok_or(error)?.wins = true;
        }
        accept.rows.try_push(winner).map_err(|r| RegexDfaError::alloc(r.why))?;
        transitions.rows.try_reserve(k).map_err(RegexDfaError::alloc)?;
        for class in 0..k {
            // Even an empty subset must clear and hash a full row.
            fuel = fuel.checked_sub(width).and_then(|f| f.checked_sub(steps.len())).ok_or(error)?;
            bits.as_mut_slice().fill(0);
            for &(row, next) in steps.as_slice() {
                let word = *row.get(class >> 6).ok_or(error)?;
                if word & (1u64 << (class & 63)) != 0 {
                    enqueue(next, bits.as_mut_slice(), &mut stack, error)?;
                }
            }
            eps_closure(nfa, bits.as_mut_slice(), &mut stack, &mut fuel, error)?;
            let target = subsets.intern(bits.as_slice(), &mut fuel)?;
            if error.index(usize::try_from(target))? == parents.len() {
                parents.try_push((state, minterms.rep_char(class)))
                    .map_err(|r| RegexDfaError::alloc(r.why))?;
            }
            transitions.rows.try_push(target).map_err(|r| RegexDfaError::alloc(r.why))?;
        }
    }
    let dfa = CompleteDfa { num_states: accept.len(), minterms, start, transitions, accept };
    Ok(Discovery {
        dfa,
        parents: LinearGuard::dismiss(parents),
        arms: LinearGuard::dismiss(arms),
    })
}

// Mark on enqueue, so epsilon cycles cannot grow the stack past nfa.states.len().
fn enqueue(
    state: u32,
    bits: &mut [u64],
    stack: &mut CapVec<u32>,
    error: RegexDfaError,
) -> Result<(), RegexDfaError> using alloc: Alloc<'_> {
    let idx = error.index(usize::try_from(state))?;
    let word = bits.get_mut(idx >> 6).ok_or(error)?;
    let bit = 1u64 << (idx & 63);
    if *word & bit == 0 {
        *word |= bit;
        stack.try_push(state).map_err(|r| RegexDfaError::alloc(r.why))?;
    }
    Ok(())
}

fn eps_closure(
    nfa: &MintermNfa,
    bits: &mut [u64],
    stack: &mut CapVec<u32>,
    fuel: &mut usize,
    error: RegexDfaError,
) -> Result<(), RegexDfaError> using alloc: Alloc<'_> {
    while let Some(state) = stack.pop() {
        *fuel = fuel.checked_sub(1).ok_or(error)?;
        let idx = error.index(usize::try_from(state))?;
        if let NfaInst::Split { a, b } = *nfa.states.get(idx).ok_or(error)? {
            enqueue(a, bits, stack, error)?;
            enqueue(b, bits, stack, error)?;
        }
    }
    Ok(())
}

#[inline]
fn hash_words(words: &[u64]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &w in words {
        h ^= w;
        h = h.wrapping_mul(0x0000_0100_0000_01b3u64);
    }
    // Avalanche high bits before masking a power-of-two table.
    h = (h ^ (h >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd);
    h = (h ^ (h >> 33)).wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    h ^ (h >> 33)
}

#[derive(Clone, Copy)]
struct Block {
    start: usize,
    end: usize,
    marked: usize,
}

/// Hopcroft refinement. Each initial tag block and each newly split smaller
/// half is a pending splitter exactly once. A pending larger half keeps its
/// original index. Each state thus participates in O(log n) splitter scans.
fn minimize_dfa<A: Allocator + Copy>(
    dfa: CompleteDfa<A>,
    output: A,
) -> Result<CompleteDfa<A>, RegexDfaError> using alloc: Alloc<'_> {
    let n = dfa.num_states;
    let k = dfa.class_count();
    let error = dfa_limit(n);
    let cells = n.checked_mul(k).ok_or(error)?;
    let start_state = error.index(usize::try_from(dfa.start))?;
    if n > MAX_DFA_STATES || start_state >= n || k == 0 || k > MAX_MINTERMS
        || cells > MAX_TRANSITIONS || cells != dfa.transitions.len() || n != dfa.accept.len()
    {
        return Err(error);
    }
    let mut order = scratch(CapVec::try_with_capacity(n).map_err(RegexDfaError::alloc)?, alloc);
    for state in 0..n {
        order.try_push(state).map_err(|r| RegexDfaError::alloc(r.why))?;
    }
    order.as_mut_slice().sort_unstable_by_key(|&state| (dfa.accept_arm(state), state));
    let mut position = scratch(CapVec::try_from_elem(0usize, n).map_err(RegexDfaError::alloc)?, alloc);
    let mut owner = scratch(CapVec::try_from_elem(0usize, n).map_err(RegexDfaError::alloc)?, alloc);
    let mut blocks = scratch(CapVec::<Block>::new(), alloc);
    let mut previous = None;
    for (pos, &state) in order.as_slice().iter().enumerate() {
        let tag = *dfa.accept.get(state).ok_or(error)?;
        if previous != Some(tag) {
            blocks.try_push(Block { start: pos, end: pos, marked: 0 })
                .map_err(|r| RegexDfaError::alloc(r.why))?;
            previous = Some(tag);
        }
        let id = blocks.len().checked_sub(1).ok_or(error)?;
        blocks.get_mut(id).ok_or(error)?.end = pos.strict_add(1);
        *owner.get_mut(state).ok_or(error)? = id;
        *position.get_mut(state).ok_or(error)? = pos;
    }
    if blocks.len() == n {
        let count = error.index(u32::try_from(n))?;
        if dfa.transitions.as_slice().iter().any(|&target| target >= count) {
            return Err(error);
        }
        return Ok(dfa);
    }

    // For each class, link all sources with the same target. The checked
    // rectangle above bounds both source and destination indices.
    let mut heads = scratch(CapVec::try_from_elem(u32::MAX, cells).map_err(RegexDfaError::alloc)?, alloc);
    let mut links = scratch(CapVec::try_from_elem(u32::MAX, cells).map_err(RegexDfaError::alloc)?, alloc);
    for (cell, &target) in dfa.transitions.as_slice().iter().enumerate() {
        let dest = error.index(usize::try_from(target))?;
        if dest >= n {
            return Err(error);
        }
        let index = dest.strict_mul(k).strict_add(cell.checked_rem(k).ok_or(error)?);
        let head = heads.get_mut(index).ok_or(error)?;
        *links.get_mut(cell).ok_or(error)? = *head;
        *head = error.index(u32::try_from(cell.checked_div(k).ok_or(error)?))?;
    }
    let mut touched = scratch(CapVec::new(), alloc);
    let mut splitter = scratch(CapVec::new(), alloc);
    let mut cursor = 0;
    while cursor < blocks.len() && blocks.len() < n {
        let block = *blocks.get(cursor).ok_or(error)?;
        cursor = cursor.strict_add(1);
        // An earlier column can split this very block. Freeze its members.
        splitter.clear();
        splitter.try_extend_from_slice(order.as_slice().get(block.start..block.end).ok_or(error)?)
            .map_err(RegexDfaError::alloc)?;
        for class in 0..k {
            for &target in splitter.as_slice() {
                let mut source = *heads.get(target.strict_mul(k).strict_add(class)).ok_or(error)?;
                while source != u32::MAX {
                    let state = error.index(usize::try_from(source))?;
                    source = *links.get(state.strict_mul(k).strict_add(class)).ok_or(error)?;
                    let id = *owner.get(state).ok_or(error)?;
                    let part = blocks.get_mut(id).ok_or(error)?;
                    if part.marked == 0 {
                        touched.try_push(id).map_err(|r| RegexDfaError::alloc(r.why))?;
                    }
                    // Determinism visits each source at most once per column.
                    let front = part.start.checked_add(part.marked).ok_or(error)?;
                    let pos = *position.get(state).ok_or(error)?;
                    if front > pos || pos >= part.end {
                        return Err(error);
                    }
                    let displaced = *order.get(front).ok_or(error)?;
                    *position.get_mut(displaced).ok_or(error)? = pos;
                    *position.get_mut(state).ok_or(error)? = front;
                    *order.get_mut(front).ok_or(error)? = state;
                    *order.get_mut(pos).ok_or(error)? = displaced;
                    part.marked = part.marked.strict_add(1);
                }
            }
            while let Some(id) = touched.pop() {
                let part = blocks.get_mut(id).ok_or(error)?;
                let Block { start, end, marked } = *part;
                part.marked = 0;
                let mid = start.checked_add(marked).ok_or(error)?;
                if mid < end {
                    let (lo, hi) = if marked <= end.strict_sub(mid) {
                        part.start = mid;
                        (start, mid)
                    } else {
                        part.end = mid;
                        (mid, end)
                    };
                    for &state in order.as_slice().get(lo..hi).ok_or(error)? {
                        *owner.get_mut(state).ok_or(error)? = blocks.len();
                    }
                    blocks.try_push(Block { start: lo, end: hi, marked: 0 })
                        .map_err(|r| RegexDfaError::alloc(r.why))?;
                }
            }
        }
    }
    if blocks.len() == n {
        return Ok(dfa);
    }

    // Emit the start block first and swap its old number with zero.
    let start = *owner.get(start_state).ok_or(error)?;
    let remap = |id: usize| if id == start { 0 } else if id == 0 { start } else { id };
    let count = blocks.len();
    let mut transitions = DfaTable::with_capacity(count.checked_mul(k).ok_or(error)?, output)?;
    let mut accept = DfaTable::with_capacity(count, output)?;
    for id in 0..count {
        let block = blocks.get(remap(id)).ok_or(error)?;
        let rep = *order.get(block.start).ok_or(error)?;
        let tag = *dfa.accept.get(rep).ok_or(error)?;
        accept.rows.try_push(tag).map_err(|r| RegexDfaError::alloc(r.why))?;
        for class in 0..k {
            let next = dfa.transition(rep, class).ok_or(error)?;
            let target = error.index(usize::try_from(next))?;
            let mapped = error.index(u32::try_from(remap(*owner.get(target).ok_or(error)?)))?;
            transitions.rows.try_push(mapped).map_err(|r| RegexDfaError::alloc(r.why))?;
        }
    }
    Ok(CompleteDfa { num_states: count, minterms: dfa.minterms, start: 0, transitions, accept })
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
    nodes: DfaTable<TrieNode, A>,
    edges: DfaTable<TrieEdge, A>,
}

impl<A: Allocator> ReverseSuffixTrie<A> {
    /// Match `input` in `O(max_suffix_len)` backwards steps from the end of `input`.
    pub fn match_arm(&self, input: &str) -> Option<usize> {
        let mut node_idx = 0usize;
        let mut best = self.nodes.as_slice().first()?.best_arm;
        for &b in input.as_bytes().iter().rev() {
            let node = self.nodes.get(node_idx)?;
            let start = wide(node.edges_start);
            let len = usize::from(node.edges_len);
            let slice = self.edges.as_slice().get(start..start.checked_add(len)?)?;
            let Ok(found) = slice.binary_search_by_key(&b, |e| e.byte) else {
                break;
            };
            let Some(edge) = slice.get(found) else {
                break;
            };
            node_idx = wide(edge.next);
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
        let start = wide(n.edges_start);
        let end = start.saturating_add(usize::from(n.edges_len));
        self.edges.as_slice().get(start..end).unwrap_or(&[])
    }
}

fn push_edge_list(
    rows: &mut CapVec<CapVec<TrieEdge>>,
) -> Result<(), RegexDfaError> using alloc: Alloc<'_> {
    if let Err(refused) = rows.try_push(CapVec::new()) {
        refused.value.drop_with(alloc);
        return Err(RegexDfaError::alloc(refused.why));
    }
    Ok(())
}

/// Index pure dot-all suffixes when their reverse-byte trie fits the DFA budget.
fn try_build_reverse_suffix_trie<A: Allocator + Copy>(
    asts: &[Ast<A>],
    limits: RegexDfaLimits,
    output: A,
) -> Result<Option<ReverseSuffixTrie<A>>, RegexDfaError> using alloc: Alloc<'_> {
    if asts.is_empty() {
        return Ok(None);
    }
    let limit = limits.max_dfa_states;
    let error = dfa_limit(limit);
    // Build dynamic trie nodes first, then flatten edges contiguously sorted by byte.
    let mut best_arms = scratch(CapVec::new(), alloc);
    let mut adj = LinearGuard::new(CapVec::<CapVec<TrieEdge>>::new(), move |rows| {
        rows.drop_with_alloc_elems(alloc);
    });
    best_arms.try_push(NO_ARM).map_err(|r| RegexDfaError::alloc(r.why))?;
    push_edge_list(&mut adj)?;

    let mut suffix = scratch(CapString::new(), alloc);
    for (arm_idx, ast) in asts.iter().enumerate() {
        if !extract_pure_suffix_literal(ast, &mut suffix)? {
            return Ok(None);
        }
        let arm_u16 = error.index(u16::try_from(arm_idx))?;
        let mut cur = 0usize;
        for &b in suffix.as_str().as_bytes().iter().rev() {
            let existing = adj
                .get(cur)
                .and_then(|list| list.as_slice().iter().find(|e| e.byte == b).map(|e| e.next));
            if let Some(next) = existing {
                cur = error.index(usize::try_from(next))?;
            } else {
                // This is an optional index. A multibyte suffix may need
                // more byte nodes than the complete scalar DFA has states.
                if best_arms.len() >= limit {
                    return Ok(None);
                }
                let new_id = error.index(u32::try_from(best_arms.len()))?;
                best_arms.try_push(NO_ARM).map_err(|r| RegexDfaError::alloc(r.why))?;
                push_edge_list(&mut adj)?;
                adj.get_mut(cur).ok_or(error)?.try_push(TrieEdge { byte: b, next: new_id })
                    .map_err(|r| RegexDfaError::alloc(r.why))?;
                cur = error.index(usize::try_from(new_id))?;
            }
        }
        let slot = best_arms.get_mut(cur).ok_or(error)?;
        *slot = (*slot).min(arm_u16);
    }

    let mut nodes: DfaTable<TrieNode, A> = DfaTable::with_capacity(best_arms.len(), output)?;
    let mut edges = DfaTable::with_capacity(best_arms.len().checked_sub(1).ok_or(error)?, output)?;
    for (idx, list) in adj.as_mut_slice().iter_mut().enumerate() {
        let best_arm = *best_arms.get(idx).ok_or(error)?;
        let edges_start = error.index(u32::try_from(edges.len()))?;
        list.as_mut_slice().sort_unstable_by_key(|e| e.byte);
        let edges_len = error.index(u16::try_from(list.len()))?;
        edges.rows.try_extend_from_slice(list.as_slice()).map_err(RegexDfaError::alloc)?;
        nodes.rows.try_push(TrieNode { best_arm, edges_start, edges_len })
            .map_err(|r| RegexDfaError::alloc(r.why))?;
    }

    Ok(Some(ReverseSuffixTrie { nodes, edges }))
}

/// Fill reusable UTF-8 scratch for a case-sensitive dot-all `.*<literal>` suffix.
fn extract_pure_suffix_literal<A: Allocator + Copy>(
    ast: &Ast<A>,
    suffix: &mut CapString,
) -> Result<bool, RegexDfaError> using alloc: Alloc<'_> {
    suffix.clear();
    if !ast.named_captures.is_empty() {
        return Ok(false);
    }
    let Some(Node::Concat { children_start, children_len }) = ast_node(ast, ast.root) else {
        return Ok(false);
    };
    if children_len < 2 {
        return Ok(false);
    }
    let Some(first) = ast_child(ast, children_start, 0) else { return Ok(false) };
    let Some(Node::Repeat { inner, min: 0, max: None, .. }) = ast_node(ast, first) else {
        return Ok(false);
    };
    if !matches!(ast_node(ast, inner), Some(Node::AnyChar { dot_all: true })) {
        return Ok(false);
    }
    for idx in 1..children_len {
        let Some(child) = ast_child(ast, children_start, idx) else { return Ok(false) };
        let Some(Node::Literal { ch, case_insensitive: false }) = ast_node(ast, child) else {
            return Ok(false);
        };
        suffix.try_push(ch).map_err(RegexDfaError::alloc)?;
    }
    Ok(true)
}

// ============================================================================
// Single-Pass Compiled Multi-Arm DFA + Capture Extraction
// ============================================================================

/// Compiled single-pass multi-arm regex dispatcher ready for `body_lower` / runtime execution.
#[derive(Debug)]
pub struct CompiledMultiDfa<A: Allocator> {
    dfa: CompleteDfa<A>,
    suffix_fast_path: Option<ReverseSuffixTrie<A>>,
    /// Per-arm PikeVM regex compiled only for arms that declare named captures `(?<name>...)`.
    capture_extractors: DfaTable<Option<Regex<A>>, A>,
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
        &self.dfa.minterms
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
        self.dfa.match_arm(input, self.minterms())
    }

    /// Execute the single-pass DFA and extract all named `&str` captures for the winning arm.
    /// Release the result with the same allocator used for the match.
    pub fn match_and_capture<'t>(
        &'t self,
        input: &'t str,
    ) -> Result<Option<MatchedArm<'t>>, RegexDfaError> using alloc: Alloc<'_> {
        let Some(arm_index) = self.match_arm(input) else {
            return Ok(None);
        };
        let mut captures = scratch(CapVec::new(), alloc);
        if let Some(re) = self.capture_extractors.get(arm_index).and_then(Option::as_ref) {
            let Some(caps) = re.captures_full(input, self.max_steps, alloc)
                .map_err(|error| regex_error(arm_index, error))?
            else {
                return Ok(None);
            };
            for &nc in re.named_captures() {
                let name = re.capture_name(nc);
                let grp = nfa_limit(Some(arm_index), usize::MAX).index(usize::try_from(nc.group))?;
                let val = caps.group_str(input, grp);
                captures.try_push((name, val)).map_err(|r| RegexDfaError::alloc(r.why))?;
            }
        }
        Ok(Some(MatchedArm { arm_index, captures: LinearGuard::dismiss(captures) }))
    }
}

// ============================================================================
// Public Entry Point: Exact Exhaustiveness + Shadowing + Multi-Arm Compiler
// ============================================================================

fn regex_error(arm: usize, error: RegexError) -> RegexDfaError {
    if let blaze_regex::RegexErrorKind::PatternTooLarge { limit, .. } = error.kind {
        return nfa_limit(Some(arm), limit);
    }
    if let blaze_regex::RegexErrorKind::Alloc(why) = error.kind {
        return RegexDfaError::alloc(why);
    }
    RegexDfaError::new(RegexDfaErrorKind::Parse { arm, error })
}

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
    // Returned tables keep the caller's allocator type. All temporary tables
    // share a single capability whose provider lives through their teardown.
    let output = alloc;
    let erased = Erased::new(output);
    with alloc = erased.handle() {
        check_in(arms, has_wildcard, limits, output, plant)
    }
}

fn check_in<A: Allocator + Copy>(
    arms: &[RegexArm<'_>],
    has_wildcard: bool,
    limits: RegexDfaLimits,
    output: A,
    plant: RegexDfaPlant,
) -> Result<RegexMatchReport<A>, RegexDfaError> using alloc: Alloc<'_> {
    if arms.len() >= usize::from(NO_ARM) {
        return Err(RegexDfaError::new(RegexDfaErrorKind::TooManyArms { count: arms.len() }));
    }

    let limits = limits.bounded();
    // Each arm needs one accept and all but one need a joining split.
    if arms.len() > limits.max_nfa_states / 2 + limits.max_nfa_states % 2 {
        return Err(nfa_limit(None, limits.max_nfa_states));
    }
    if limits.max_dfa_states == 0 {
        return Err(dfa_limit(0));
    }
    if limits.max_minterms == 0 {
        return Err(RegexDfaError::new(RegexDfaErrorKind::TooManyMinterms { count: 1, limit: 0 }));
    }

    let mut retained = compile_budget(limits);
    let mut pattern_bytes = MAX_PATTERN_BYTES;
    let mut asts = scratch(CapVec::try_with_capacity(arms.len()).map_err(RegexDfaError::alloc)?, alloc);
    for (arm_idx, arm) in arms.iter().enumerate() {
        // Charge raw input before parsing, including redundant parentheses
        // and capture names which need not contribute any consuming states.
        pattern_bytes = pattern_bytes.checked_sub(arm.pattern.len())
            .ok_or_else(|| nfa_limit(Some(arm_idx), MAX_PATTERN_BYTES))?;
        let ast = parse_pattern(arm.pattern, limits.regex, ParseOptions::DOT_ALL, output)
            .map_err(|error| regex_error(arm_idx, error))?;
        // Bound retained ASTs and split points even under zero repeats.
        retained = retained.checked_sub(ast.nodes.len())
            .and_then(|left| left.checked_sub(ast.ranges.len()))
            .ok_or_else(|| nfa_limit(Some(arm_idx), limits.max_nfa_states))?;
        asts.try_push(ast).map_err(|r| RegexDfaError::alloc(r.why))?;
    }

    let minterms = MintermTable::build(asts.as_slice(), limits, output)?;
    let discovery = {
        let nfa = compile_combined_minterm_nfa(asts.as_slice(), &minterms, limits)?;
        let nfa = scratch(nfa, alloc);
        subset_construct(&nfa, minterms, arms.len(), limits.max_dfa_states, output)?
    };

    let discovery = LinearGuard::new(discovery, move |d| drop(d.into_dfa(alloc)));

    // An arm is live iff it wins at a reachable subset. The first subset
    // containing its accept tag supplies a shortest witness even if it loses.
    let mut dead_arms = DfaTable::new(output);
    let mut witness_chars = MAX_WITNESS_CHARS;
    for (arm_index, reach) in discovery.arms.as_slice().iter().enumerate() {
        if !reach.wins {
            let (shadowed_by, witness) = match reach.first {
                None => (None, None),
                Some(state) => {
                    let winner = usize::from(discovery.dfa.accept_arm(state));
                    if winner >= arm_index {
                        return Err(dfa_limit(limits.max_dfa_states));
                    }
                    (Some(winner), Some(discovery.witness(state, &mut witness_chars, output)?))
                }
            };
            dead_arms.rows.try_push(DeadArm { arm_index, shadowed_by, witness })
                .map_err(|r| RegexDfaError::alloc(r.why))?;
        }
    }
    let missing_witness = if has_wildcard || plant == RegexDfaPlant::SkipComplementCheck {
        None
    } else {
        discovery.dfa.accept.as_slice().iter().position(|&tag| tag == NO_ARM)
            .map(|state| discovery.witness(state, &mut witness_chars, output)).transpose()?
    };
    let exhaustive = missing_witness.is_none();
    let combined_dfa = minimize_dfa(LinearGuard::dismiss(discovery).into_dfa(alloc), output)?;
    let suffix_fast_path = try_build_reverse_suffix_trie(asts.as_slice(), limits, output)?;

    // Only build capture extractors after the combined automaton fits.
    let mut arm_captures = DfaTable::with_capacity(arms.len(), output)?;
    let mut capture_extractors = DfaTable::with_capacity(arms.len(), output)?;
    let mut capture_states = MAX_CAPTURE_STATES;
    for (arm_idx, (arm, ast)) in arms.iter().zip(asts.as_slice()).enumerate() {
        let mut bindings: DfaTable<CaptureBinding<A>, A> = DfaTable::new(output);
        for &nc in ast.named_captures.as_slice() {
            let name = String::try_from_str_in(ast.capture_name(nc), output)
                .map_err(RegexDfaError::alloc)?;
            let group = nfa_limit(Some(arm_idx), limits.max_nfa_states).index(usize::try_from(nc.group))?;
            bindings.rows.try_push(CaptureBinding { name, group }).map_err(|r| RegexDfaError::alloc(r.why))?;
        }

        let extractor = if bindings.is_empty() {
            None
        } else {
            let mut regex_limits = limits.regex;
            regex_limits.most_states = regex_limits.most_states.min(capture_states);
            let re = Regex::compile_with_options(
                arm.pattern,
                regex_limits,
                ParseOptions::DOT_ALL,
                output,
            )
            .map_err(|error| regex_error(arm_idx, error))?;
            capture_states = capture_states.checked_sub(re.state_count())
                .ok_or_else(|| nfa_limit(Some(arm_idx), MAX_CAPTURE_STATES))?;
            Some(re)
        };

        arm_captures.rows
            .try_push(ArmCaptures { arm_index: arm_idx, bindings })
            .map_err(|r| RegexDfaError::alloc(r.why))?;
        capture_extractors.rows.try_push(extractor).map_err(|r| RegexDfaError::alloc(r.why))?;
    }

    let compiled = CompiledMultiDfa {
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

fn scratch<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> LinearGuard<T, impl FnOnce(T)> {
    LinearGuard::new(value, move |value| value.drop_with(alloc))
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
    fn scratch_is_released_at_every_allocation_failure() {
        use blaze_own::testing::{TestHeap, every_failure};

        // Cross the initial subset hash table's growth threshold, build the
        // reverse trie, and reconstruct both shadowing and missing witnesses.
        let arms = [
            RegexArm { pattern: ".*z" },
            RegexArm { pattern: ".*aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaz" },
        ];
        let events = every_failure(&TestHeap, |alloc| {
            check_regex_match(&arms, false, RegexDfaLimits::SHIPPED, alloc).map(drop)
        }).expect("every refusal propagates and releases all buffers");
        assert!(events > 0);
    }

    #[test]
    fn nested_report_tables_release_partial_capture_bindings_on_refusal() {
        use blaze_own::testing::{TestHeap, every_failure};

        let arms = [
            RegexArm { pattern: "(?<first>a)(?<second>b)" },
            RegexArm { pattern: "(?<shadowed>ab)" },
        ];
        let events = every_failure(&TestHeap, |provider| {
            let report = check_regex_match(&arms, false, RegexDfaLimits::SHIPPED, provider)?;
            assert_eq!(report.dead_arms.len(), 1);
            assert_eq!(report.arm_captures.len(), 2);
            assert_eq!(report.compiled.match_arm("ab"), Some(0));
            Ok::<(), RegexDfaError>(())
        }).expect("release nested binding tables, names, witnesses and extractors");
        assert!(events > 0);
    }

    #[test]
    fn shadowed_arm_reports_concrete_witness_matching_both() {
        let h = heap();
        let a = h.alloc();
        let arms = [RegexArm { pattern: r".*\.gz" }, RegexArm { pattern: r".*\.tar\.gz" }];

        let report =
            check_regex_match(&arms, true, RegexDfaLimits::SHIPPED, a).expect("check_regex_match");
        assert_eq!(report.dead_arms.len(), 1, "arm 1 must be flagged as dead/shadowed");
        let dead = &report.dead_arms.as_slice()[0];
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
        assert_eq!(report.dead_arms.as_slice()[0].shadowed_by, Some(0));
        assert_eq!(report.dead_arms.as_slice()[1].arm_index, 4);
        assert_eq!(report.dead_arms.as_slice()[1].shadowed_by, Some(2));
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
            RegexArm { pattern: ".*λ" },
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
            ("suffixλ", Some(3)),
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
        let captures = report.arm_captures.as_slice();
        let bindings = captures[0].bindings.as_slice();
        assert_eq!(bindings.len(), 2);
        assert_eq!(bindings[0].name.as_str(), "ver");
        assert_eq!(bindings[1].name.as_str(), "rest");
        assert!(captures[1].bindings.is_empty());

        let matched = with alloc = a { report.compiled.match_and_capture("/v2/users/42") }
            .expect("match_and_capture")
            .expect("matched arm 0");
        let matched = scratch(matched, a);
        assert_eq!(matched.arm_index, 0);
        assert_eq!(
            matched.captures.as_slice(),
            &[("ver", Some("2")), ("rest", Some("users/42"))]
        );

        let health = with alloc = a { report.compiled.match_and_capture("/health") }
            .expect("health")
            .expect("matched arm 1");
        let health = scratch(health, a);
        assert_eq!(health.arm_index, 1);
        assert!(health.captures.is_empty());

        // Optional non-participating capture (`None`) vs empty capture (`Some("")`).
        let opt_arms = [
            RegexArm { pattern: r"(?<x>a)?b" },
            RegexArm { pattern: r"(?<y>a*)c" },
        ];
        let opt_rep = check_regex_match(&opt_arms, true, RegexDfaLimits::SHIPPED, a).expect("opt");
        let m_absent = with alloc = a { opt_rep.compiled.match_and_capture("b") }
            .expect("b").expect("arm 0");
        let m_absent = scratch(m_absent, a);
        assert_eq!(m_absent.captures.as_slice(), &[("x", None)]);
        let m_empty = with alloc = a { opt_rep.compiled.match_and_capture("c") }
            .expect("c").expect("arm 1");
        let m_empty = scratch(m_empty, a);
        assert_eq!(m_empty.captures.as_slice(), &[("y", Some(""))]);
    }

    #[test]
    fn capture_allocation_refusal_releases_partial_matches() {
        use blaze_own::testing::{TestHeap, every_failure};

        let arms = [RegexArm { pattern: "(?<a>a)(?<b>b)(?<c>c)(?<d>d)(?<e>e)" }];
        let report = check_regex_match(&arms, true, RegexDfaLimits::SHIPPED, heap().alloc())
            .expect("compile named groups");
        let events = every_failure(&TestHeap, |provider| {
            let erased = Erased::new(provider);
            let alloc = erased.handle();
            let matched = with alloc = alloc { report.compiled.match_and_capture("abcde") }?
                .expect("the pattern matches the entire input");
            let matched = scratch(matched, alloc);
            assert_eq!(matched.captures.len(), 5);
            Ok::<(), RegexDfaError>(())
        }).expect("release VM and capture storage on every refusal");
        assert!(events > 0);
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

        // Nested empty repeats `(?:(?:(?:){100}){100}){100}` must hit compile-step budget cleanly.
        let err_empty_rep = check_regex_match(
            &[RegexArm { pattern: "(?:(?:(?:){100}){100}){100}" }],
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
    fn pattern_byte_limits_are_budget_errors() {
        let a = heap().alloc();
        let mut limits = RegexDfaLimits::SHIPPED;
        let mut pattern = scratch(CapString::new(), a);
        with alloc = a {
            pattern.try_push_str("(?<").expect("group");
            for _ in 0..limits.regex.most_pattern_bytes - 6 {
                pattern.try_push('x').expect("name");
            }
            pattern.try_push_str(">a)").expect("body");
        }
        let arms = [RegexArm { pattern: pattern.as_str() }; 17];
        let err = check_regex_match(&arms, true, limits, a).expect_err("shared byte limit");
        assert_eq!(err.kind, RegexDfaErrorKind::NfaStateBudgetExceeded {
            arm: Some(16), limit: MAX_PATTERN_BYTES,
        });
        limits.regex.most_pattern_bytes = 1;
        let err = check_regex_match(&arms[..1], true, limits, a).expect_err("per-arm byte limit");
        assert_eq!(err.kind, RegexDfaErrorKind::NfaStateBudgetExceeded {
            arm: Some(0), limit: 1,
        });
    }

    #[test]
    fn dense_transitions_fit_exact_state_limits() {
        let a = heap().alloc();
        // The prefix starts a new suffix candidate at every position.
        // The DFA tracks the trailing run length, capped at 128.
        let arms = [RegexArm { pattern: ".*[acegikmoqsuwy]{128}" }];
        let limits = RegexDfaLimits {
            max_nfa_states: 131,
            max_dfa_states: 129,
            ..RegexDfaLimits::SHIPPED
        };
        let report = check_regex_match(&arms, true, limits, a).expect("dense subsets");
        assert_eq!(report.compiled.dfa().state_count(), 129);
        let run = [b'a'; 128];
        let input = core::str::from_utf8(&run).expect("ASCII");
        assert_eq!(report.compiled.match_arm(input), Some(0));
        assert_eq!(report.compiled.match_arm(&input[1..]), None);
    }

    #[test]
    fn equal_column_counts_do_not_imply_equal_partitions() {
        let a = heap().alloc();
        let limits = RegexDfaLimits::SHIPPED;
        let left = check_regex_match(&[RegexArm { pattern: "a" }], true, limits, a).expect("a");
        let right = check_regex_match(&[RegexArm { pattern: "b" }], true, limits, a).expect("b");
        let dfa = left.compiled.dfa();
        assert_eq!(dfa.class_count(), right.compiled.minterms().len());
        assert_eq!(dfa.match_arm("a", left.compiled.minterms()), Some(0));
        assert_eq!(dfa.match_arm("b", right.compiled.minterms()), None);
    }

    #[test]
    fn non_ascii_tail_can_share_or_follow_the_last_ascii_class() {
        for (pattern, uniform) in [("a", true), ("\u{7f}", true), ("λ", false)] {
            let arms = [RegexArm { pattern }];
            let report = check_regex_match(&arms, true, RegexDfaLimits::SHIPPED, heap().alloc())
                .expect("compile scalar split");
            let table = report.compiled.minterms();
            assert_eq!(
                table.non_ascii_uniform_class().map(usize::from),
                uniform.then(|| table.classify('\u{80}')),
            );
        }
    }

    #[test]
    fn combined_discovery_preserves_losing_tags_before_minimization() {
        let a = heap().alloc();
        let arms = [
            RegexArm { pattern: "a+" },
            RegexArm { pattern: "b+" },
            RegexArm { pattern: "aa|bb" },
            RegexArm { pattern: "(?:a?)*" },
        ];
        let report = check_regex_match(&arms, false, RegexDfaLimits::SHIPPED, a).expect("analysis");
        assert_eq!(report.dead_arms.len(), 1);
        let dead = &report.dead_arms.as_slice()[0];
        assert_eq!(dead.arm_index, 2);
        assert_eq!(dead.shadowed_by, Some(0));
        assert_eq!(dead.witness.as_ref().expect("covered").as_str(), "aa");
        assert_eq!(report.compiled.dfa().state_count(), 4);
        for input in ["", "a", "aa", "aaa", "b", "bb", "bbb", "ab", "\n"] {
            let mut expected = None;
            for (index, arm) in arms.iter().enumerate() {
                let re = Regex::compile_with_options(
                    arm.pattern, RegexLimits::USUAL, ParseOptions::DOT_ALL, a,
                ).expect("reference");
                if re.is_full_match(input, RegexLimits::USUAL.most_steps, a).expect("full match") {
                    expected = Some(index);
                    break;
                }
            }
            assert_eq!(report.compiled.match_arm(input), expected, "{input:?}");
        }
    }

    #[test]
    fn scalar_boundaries_negation_and_empty_language() {
        let a = heap().alloc();
        let arms = [
            RegexArm { pattern: "[^\0-\u{10ffff}]" },
            RegexArm { pattern: "[\u{d7ff}-\u{e000}]" },
            RegexArm { pattern: "\u{10ffff}" },
            RegexArm { pattern: "\u{10ffff}" },
            RegexArm { pattern: "\0" },
        ];
        let report = check_regex_match(&arms, false, RegexDfaLimits::SHIPPED, a).expect("scalars");
        assert_eq!(report.dead_arms.len(), 2);
        assert_eq!(report.dead_arms.as_slice()[0].arm_index, 0);
        assert!(report.dead_arms.as_slice()[0].witness.is_none());
        assert_eq!(report.dead_arms.as_slice()[0].shadowed_by, None);
        assert_eq!(report.dead_arms.as_slice()[1].shadowed_by, Some(2));
        assert_eq!(report.dead_arms.as_slice()[1].witness.as_ref().expect("max").as_str(), "\u{10ffff}");
        let compiled = &report.compiled;
        assert_eq!(compiled.match_arm("\0"), Some(4));
        assert_eq!(compiled.match_arm("\u{d7fe}"), None);
        assert_eq!(compiled.match_arm("\u{d7ff}"), Some(1));
        assert_eq!(compiled.match_arm("\u{e000}"), Some(1));
        assert_eq!(compiled.match_arm("\u{e001}"), None);
        let table = compiled.minterms();
        for class in 0..table.len() {
            assert_eq!(table.classify(table.rep_char(class)), class);
        }
    }

    #[test]
    fn full_string_flags_and_anchor_validation() {
        let a = heap().alloc();
        let arms = [
            RegexArm { pattern: "^(?i:a[^b])$" },
            RegexArm { pattern: "(?-s:.)" },
            RegexArm { pattern: "." },
        ];
        let report = check_regex_match(&arms, false, RegexDfaLimits::SHIPPED, a).expect("flags");
        assert_eq!(report.compiled.match_arm("Ac"), Some(0));
        assert_eq!(report.compiled.match_arm("aB"), None);
        assert_eq!(report.compiled.match_arm("\r"), Some(1));
        assert_eq!(report.compiled.match_arm("\n"), Some(2));
        for pattern in ["a^", "$a", "(?m:^)", "(?m:$)", r"\b", r"\B", r"(?:\b){0}"] {
            let err = check_regex_match(&[RegexArm { pattern }], true, RegexDfaLimits::SHIPPED, a)
                .expect_err("unsupported anchor");
            assert!(matches!(err.kind, RegexDfaErrorKind::UnsupportedAnchor { arm: 0, .. }));
        }
    }

    #[test]
    fn tight_budgets_cover_empty_union_and_optional_byte_trie() {
        let a = heap().alloc();
        let one = RegexDfaLimits { max_dfa_states: 1, ..RegexDfaLimits::SHIPPED };
        let empty_limits = RegexDfaLimits { max_nfa_states: 0, ..one };
        let empty = check_regex_match(&[], false, empty_limits, a).expect("one rejecting state");
        assert!(empty.compiled.dfa().is_dead_sink(0));
        assert_eq!(empty.missing_witness.as_ref().expect("missing").as_str(), "");
        let tight = RegexDfaLimits { max_dfa_states: 2, ..one };
        let arms = [RegexArm { pattern: ".*\u{10ffff}" }];
        let report = check_regex_match(&arms, false, tight, a).expect("two scalar states");
        assert!(report.compiled.suffix_fast_path().is_none());
        assert_eq!(report.compiled.match_arm("a\n\u{10ffff}"), Some(0));
        assert_eq!(report.compiled.match_arm("\u{10ffff}a"), None);
        let limits = RegexDfaLimits { max_nfa_states: 2, ..one };
        let err = check_regex_match(&[RegexArm { pattern: "" }; 2], false, limits, a)
            .expect_err("joining split exceeds cap");
        assert!(matches!(err.kind, RegexDfaErrorKind::NfaStateBudgetExceeded { .. }));
        let limits = RegexDfaLimits { max_minterms: 1, ..one };
        let err = check_regex_match(&arms, false, limits, a).expect_err("two classes");
        assert!(matches!(err.kind, RegexDfaErrorKind::TooManyMinterms { .. }));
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
