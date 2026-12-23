//! Pure `#![no_std]` linear-time Thompson NFA / PikeVM regular expression engine and AST.
//!
//! Each search visits `O(n * m)` states (where `n` is the input length and `m` is the
//! compiled NFA state count) — never catastrophic backtracking — with explicit compile-time
//! ([`RegexLimits`]) and match-time (`max_steps`) budgets and caller-named allocators.
//! Captures copy the requested slots per live thread. Multi-match operations share one
//! step budget across searches. Irregular failed suffixes can require repeated scans,
//! so the effective budget is `min(max_steps, 32 * (text.len() + 1) * state_count)`.
//! Exhaustion returns [`RegexErrorKind::StepLimitExceeded`] with that effective limit.
//!
//! # Supported syntax
//!
//! - Literals, `.` (any char except `\n`, or any char under `(?s)` / [`ParseOptions::DOT_ALL`]),
//!   and escapes (`\d`, `\D`, `\w`, `\W`, `\s`, `\S`, `\n`, `\r`, `\t`, `\f`, `\v`, `\0`, `\\`,
//!   `\xHH`, `\x{H...}`, and escaped ASCII punctuation).
//! - Zero-width anchors: `^`, `$`, `\A`, `\z`, `\b`, `\B` (`^` and `$` become line-aware under
//!   `(?m)`).
//! - Character classes `[a-z0-9_]`, negated classes `[^...]`, ranges, and shorthands inside
//!   classes.
//! - Alternation `a|b`, capturing groups `(...)`, named capturing groups `(?<name>...)` /
//!   `(?P<name>...)`, non-capturing groups `(?:...)`, and inline flags `(?i)`, `(?s)`, `(?m)`,
//!   negated forms `(?-i)`, and scoped flag groups `(?i:...)`.
//! - Greedy and lazy quantifiers (`*`, `+`, `?`, `*?`, `+?`, `??`) and bounded counted
//!   repetitions (`{m}`, `{m,}`, `{m,n}`, and lazy `{m,n}?`).
//! - Strictly rejects non-regular constructs (backreferences `\1`..`\9` and lookaround `(?=...)`,
//!   `(?!...)`, `(?<=...)`, `(?<!...)`) with dedicated typed errors.
//!
//! # Construction & execution
//!
//! Both the parser and the Thompson NFA compiler / PikeVM epsilon-closure are 100% iterative
//! (zero recursion), zero-`unsafe`, and panic-free.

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

use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, cap, replace_linear};

mod nfa;
pub mod parse;
#[cfg(test)]
mod tests;

use nfa::{Nfa, PikeVmScratch};
pub use parse::{NamedCapture, ParseOptions};

// Bound speculative reservations only. Fallible pushes grow larger buffers as needed.
const INITIAL_ITEMS: usize = 4096;

// Even with permissive caller budgets, bound the flat AST, expansion and
// per-thread capture storage.
const MAX_PATTERN_BYTES: usize = 256 * 1024;
const MAX_GROUP_DEPTH: usize = 256;
const MAX_STATES: usize = 256 * 1024;
const MAX_THREAD_SLOTS: usize = 4 * 1024 * 1024;

/// Explicit compile-time and default execution limits for [`Regex`].
///
/// The parser also caps patterns at 256 KiB and open parentheses at 256.
/// Compilation permits at most 262,144 states and 4,194,304 capture slots
/// per PikeVM thread list (two slots per group, including group 0, per state).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegexLimits {
    /// Maximum pattern length in bytes.
    pub most_pattern_bytes: usize,
    /// Maximum number of Thompson NFA states produced during compilation.
    pub most_states: usize,
    /// Maximum number of explicit capturing groups `(...)` (group 0 is always present).
    pub most_captures: usize,
    /// Maximum repetition bound in `{m}`, `{m,}`, or `{m,n}`, capped at `u32::MAX`.
    pub most_repeat: usize,
    /// Default step budget for matching operations.
    pub most_steps: usize,
}

impl RegexLimits {
    /// Generous default limits suitable for general text matching (64 KiB pattern, 16,384 states,
    /// 64 capturing groups, 1,000 max repeat count, 10,000,000 steps).
    pub const USUAL: Self = Self {
        most_pattern_bytes: 64 * 1024,
        most_states: 16_384,
        most_captures: 64,
        most_repeat: 1_000,
        most_steps: 10_000_000,
    };

    /// Alias matching `blaze_json::Limits::SHIPPED` and `bstd::diff::ParsePatchLimits::SHIPPED`.
    pub const SHIPPED: Self = Self::USUAL;
}

/// Why compiling or executing a [`Regex`] failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegexError {
    /// Byte offset in the pattern (for compile errors) or text (for match errors).
    pub offset: usize,
    /// Specific syntactic, budget, or allocation failure.
    pub kind: RegexErrorKind,
}

/// Specific reason a [`Regex`] compile or match call failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegexErrorKind {
    /// Pattern byte length exceeded the effective byte limit.
    PatternTooLarge { bytes: usize, limit: usize },
    /// Too many simultaneously open parenthesized groups.
    NestingTooDeep { limit: usize },
    /// Opening `(` had no matching `)`.
    UnclosedGroup,
    /// Encountered `)` without an open group.
    UnexpectedCloseParen,
    /// Opening `[` had no matching `]`.
    UnclosedClass,
    /// Character class range `start-end` had `start > end` or used a shorthand as an endpoint.
    InvalidClassRange { start: char, end: char },
    /// Unrecognized, truncated, or invalid escape sequence.
    InvalidEscape,
    /// Non-regular backreference (`\1`..`\9`), rejected by linear-time / DFA regular engines.
    BackreferenceNotRegular,
    /// Non-regular lookahead or lookbehind (`(?=...)`, `(?!...)`, `(?<=...)`, `(?<!...)`).
    LookaroundNotRegular,
    /// Empty, malformed, or unterminated named capture group (`(?<name>...)`).
    InvalidCaptureName,
    /// Duplicate named capture group name within the same pattern.
    DuplicateCaptureName,
    /// Quantifier had nothing repeatable before it or malformed `{m,n}` syntax.
    InvalidQuantifier,
    /// Unrecognized or malformed inline flag group `(?...)`.
    InvalidFlag,
    /// Compiled NFA exceeded the effective state limit.
    TooManyStates { limit: usize },
    /// Explicit capturing group count exceeded `RegexLimits::most_captures`.
    TooManyCaptures { limit: usize },
    /// Counted repetition `{m,n}` exceeded the effective repeat limit.
    RepeatTooLarge { count: usize, limit: usize },
    /// PikeVM exhausted the effective step budget, including any multi-search ceiling.
    StepLimitExceeded { steps: usize, limit: usize },
    /// The caller's allocator refused an allocation.
    Alloc(AllocFailure),
}

impl RegexError {
    #[inline]
    pub(crate) const fn new(offset: usize, kind: RegexErrorKind) -> Self {
        Self { offset, kind }
    }

    #[inline]
    pub(crate) const fn alloc(err: AllocFailure) -> Self {
        Self { offset: 0, kind: RegexErrorKind::Alloc(err) }
    }
}

impl fmt::Display for RegexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            RegexErrorKind::PatternTooLarge { bytes, limit } => {
                write!(f, "bstd::regex: pattern size {bytes} bytes exceeds limit {limit}")
            }
            RegexErrorKind::NestingTooDeep { limit } => {
                write!(f, "bstd::regex: byte {}: group nesting exceeds limit {limit}", self.offset)
            }
            RegexErrorKind::UnclosedGroup => {
                write!(f, "bstd::regex: byte {}: unclosed group `(`", self.offset)
            }
            RegexErrorKind::UnexpectedCloseParen => {
                write!(f, "bstd::regex: byte {}: unexpected closing `)`", self.offset)
            }
            RegexErrorKind::UnclosedClass => {
                write!(f, "bstd::regex: byte {}: unclosed character class `[`", self.offset)
            }
            RegexErrorKind::InvalidClassRange { start, end } => {
                write!(
                    f,
                    "bstd::regex: byte {}: invalid character class range `{start}-{end}`",
                    self.offset
                )
            }
            RegexErrorKind::InvalidEscape => {
                write!(f, "bstd::regex: byte {}: invalid escape sequence", self.offset)
            }
            RegexErrorKind::BackreferenceNotRegular => {
                write!(
                    f,
                    "bstd::regex: byte {}: backreferences (`\\1`..`\\9`) are non-regular and not supported",
                    self.offset
                )
            }
            RegexErrorKind::LookaroundNotRegular => {
                write!(
                    f,
                    "bstd::regex: byte {}: lookaround assertions (`(?=...)`, `(?!...)`, `(?<=...)`, `(?<!...)`) are non-regular and not supported",
                    self.offset
                )
            }
            RegexErrorKind::InvalidCaptureName => {
                write!(
                    f,
                    "bstd::regex: byte {}: invalid or unterminated capture group name in `(?<name>...)`",
                    self.offset
                )
            }
            RegexErrorKind::DuplicateCaptureName => {
                write!(
                    f,
                    "bstd::regex: byte {}: duplicate capture group name",
                    self.offset
                )
            }
            RegexErrorKind::InvalidQuantifier => {
                write!(f, "bstd::regex: byte {}: invalid quantifier", self.offset)
            }
            RegexErrorKind::InvalidFlag => {
                write!(f, "bstd::regex: byte {}: invalid inline flag", self.offset)
            }
            RegexErrorKind::TooManyStates { limit } => {
                write!(
                    f,
                    "bstd::regex: byte {}: compiled NFA exceeded state limit ({limit})",
                    self.offset
                )
            }
            RegexErrorKind::TooManyCaptures { limit } => {
                write!(
                    f,
                    "bstd::regex: byte {}: capturing group count exceeded limit ({limit})",
                    self.offset
                )
            }
            RegexErrorKind::RepeatTooLarge { count, limit } => {
                write!(
                    f,
                    "bstd::regex: byte {}: repetition count {count} exceeds limit {limit}",
                    self.offset
                )
            }
            RegexErrorKind::StepLimitExceeded { steps, limit } => {
                write!(
                    f,
                    "bstd::regex: byte {}: match exceeded step budget ({steps} / {limit})",
                    self.offset
                )
            }
            RegexErrorKind::Alloc(err) => {
                write!(f, "bstd::regex: allocation failed ({err})")
            }
        }
    }
}

impl core::error::Error for RegexError {}

/// Byte span of a match in the searched text (`start..end`, guaranteed UTF-8 char boundaries).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Match {
    /// Inclusive start byte offset.
    pub start: usize,
    /// Exclusive end byte offset.
    pub end: usize,
}

impl Match {
    /// Borrow the matched slice from `text`.
    #[inline]
    pub fn as_str<'t>(&self, text: &'t str) -> &'t str {
        text.get(self.start..self.end).unwrap_or("")
    }

    /// Length of the match in bytes.
    #[inline]
    pub const fn len(&self) -> usize {
        self.end.saturating_sub(self.start)
    }

    /// Whether this match is zero-length.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.start == self.end
    }
}

/// Captured group spans from a single regex match (group `0` is always the full match).
pub struct Captures<A: Allocator> {
    storage: A,
    groups: cap::Vec<Option<Match>>,
}

impl<A: Allocator + fmt::Debug> fmt::Debug for Captures<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Captures").field("groups", &self.groups).finish()
    }
}

impl<A: Allocator> Drop for Captures<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.groups, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

impl<A: Allocator> Captures<A> {
    /// Return the matched byte span for capturing group `group` (`0` = full match).
    #[inline]
    pub fn get(&self, group: usize) -> Option<Match> {
        self.groups.get(group).copied().flatten()
    }

    /// Return the matched slice of `text` for capturing group `group` (`0` = full match).
    #[inline]
    pub fn group_str<'t>(&self, text: &'t str, group: usize) -> Option<&'t str> {
        let m = self.get(group)?;
        text.get(m.start..m.end)
    }

    /// Total number of capturing groups (including group `0`).
    #[inline]
    pub fn len(&self) -> usize {
        self.groups.len()
    }

    /// Whether there are zero capture slots.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }
}

/// Test-only planted bugs for verifying property-test oracles (`blaze_sim::control`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum RegexPlant {
    None,
    /// Swap greedy and lazy split branch priority during NFA compilation.
    InvertGreediness,
    /// Ignore `(?i)` case-insensitivity during parsing.
    IgnoreCaseFlag,
}

/// A compiled linear-time Thompson NFA regular expression.
#[derive(Debug)]
pub struct Regex<A: Allocator> {
    nfa: Nfa<A>,
    named_captures: cap::Vec<NamedCapture>,
    capture_names: cap::String,
}

impl<A: Allocator> Drop for Regex<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let erased = Erased::new(&self.nfa.storage);
        replace_linear(&mut self.named_captures, cap::Vec::new()).drop_with(erased.handle());
        replace_linear(&mut self.capture_names, cap::String::new()).drop_with(erased.handle());
    }
}

impl<A: Allocator> Regex<A> {
    /// Compile `pattern` into a Thompson NFA under explicit `limits` in allocator `alloc`.
    pub fn compile(pattern: &str, limits: RegexLimits, alloc: A) -> Result<Self, RegexError>
    where
        A: Copy,
    {
        Self::compile_with_options(pattern, limits, ParseOptions::DEFAULT, alloc)
    }

    /// Compile `pattern` with explicit [`ParseOptions`] (e.g. [`ParseOptions::DOT_ALL`] for
    /// full-string pattern matching).
    pub fn compile_with_options(
        pattern: &str,
        limits: RegexLimits,
        options: ParseOptions,
        alloc: A,
    ) -> Result<Self, RegexError>
    where
        A: Copy,
    {
        Self::compile_planted_with_options(pattern, limits, options, alloc, RegexPlant::None)
    }

    #[cfg(test)]
    pub(crate) fn compile_planted(
        pattern: &str,
        limits: RegexLimits,
        alloc: A,
        plant: RegexPlant,
    ) -> Result<Self, RegexError>
    where
        A: Copy,
    {
        Self::compile_planted_with_options(pattern, limits, ParseOptions::DEFAULT, alloc, plant)
    }

    fn compile_planted_with_options(
        pattern: &str,
        limits: RegexLimits,
        options: ParseOptions,
        storage: A,
        plant: RegexPlant,
    ) -> Result<Self, RegexError>
    where
        A: Copy,
    {
        let mut ast = parse::parse_pattern_internal(pattern, limits, options, storage, plant)?;
        let erased = Erased::new(&storage);
        with alloc = erased.handle() {
            let nfa = nfa::compile_ast(&mut ast, limits, storage, plant)?;
            Ok(Self {
                nfa,
                named_captures: cap::Vec::try_from_slice(ast.named_captures.as_slice())
                    .map_err(RegexError::alloc)?,
                capture_names: replace_linear(&mut ast.capture_names, cap::String::new()),
            })
        }
    }

    /// Number of states in the compiled NFA.
    #[inline]
    pub fn state_count(&self) -> usize {
        self.nfa.state_count()
    }

    /// Total number of capturing groups (including group `0`).
    #[inline]
    pub fn capture_count(&self) -> usize {
        self.nfa.num_groups()
    }

    /// Return all named capture descriptors `(group_index, name)` in declaration order.
    #[inline]
    pub fn named_captures(&self) -> &[NamedCapture] {
        self.named_captures.as_slice()
    }

    /// Borrow the name string of a [`NamedCapture`] descriptor belonging to `self`.
    #[inline]
    pub fn capture_name(&self, cap: NamedCapture) -> &str {
        let start = usize::try_from(cap.name_start).unwrap_or(0);
        let len = usize::try_from(cap.name_len).unwrap_or(0);
        let end = start.saturating_add(len);
        self.capture_names.as_str().get(start..end).unwrap_or("")
    }

    /// Look up the 1-based capturing group index for `name`, if declared via `(?<name>...)`.
    pub fn capture_index(&self, name: &str) -> Option<usize> {
        for &cap in self.named_captures.as_slice() {
            if self.capture_name(cap) == name {
                let Ok(index) = usize::try_from(cap.group) else { return None };
                return Some(index);
            }
        }
        None
    }

    /// Return `true` if `self` matches anywhere in `text` within `max_steps` PikeVM steps.
    pub fn is_match<S: Allocator + Copy>(
        &self,
        text: &str,
        max_steps: usize,
        scratch: S,
    ) -> Result<bool, RegexError> {
        let mut vm = PikeVmScratch::new(self.nfa.state_count(), 0, scratch)?;
        let mut remaining = max_steps;
        let matched = self.nfa.search_from(text, 0, &mut vm, &mut remaining, max_steps)?;
        Ok(matched)
    }

    /// Return `true` if `self` matches the entire string `text` (`0..text.len()`).
    pub fn is_full_match<S: Allocator + Copy>(
        &self,
        text: &str,
        max_steps: usize,
        scratch: S,
    ) -> Result<bool, RegexError> {
        let mut vm = PikeVmScratch::new(self.nfa.state_count(), 0, scratch)?;
        let mut remaining = max_steps;
        let matched = self.nfa.match_full(text, &mut vm, &mut remaining, max_steps)?;
        Ok(matched)
    }

    /// Find the leftmost-first match in `text` within `max_steps` PikeVM steps.
    pub fn find<S: Allocator + Copy>(
        &self,
        text: &str,
        max_steps: usize,
        scratch: S,
    ) -> Result<Option<Match>, RegexError> {
        let mut vm = PikeVmScratch::new(self.nfa.state_count(), 2, scratch)?;
        let mut remaining = max_steps;
        if !self.nfa.search_from(text, 0, &mut vm, &mut remaining, max_steps)? {
            return Ok(None);
        }
        Ok(vm.match_zero())
    }

    // At each boundary one pass charges a position and a seed, at most one
    // thread and one consuming edge per state, and at most two epsilon edges
    // per visited state. Allow several passes for overlapping failed suffixes.
    fn scan_limit(&self, text: &str, max_steps: usize) -> usize {
        let boundaries = text.len().saturating_add(1);
        max_steps.min(boundaries.saturating_mul(self.state_count()).saturating_mul(32))
    }

    /// Find all non-overlapping leftmost-first matches in `text`.
    /// The scan shares the smaller of `max_steps` and `32 * (text.len() + 1) * state_count`.
    pub fn find_all(
        &self,
        text: &str,
        max_steps: usize,
    ) -> Result<cap::Vec<Match>, RegexError> using alloc: Alloc<'_> {
        let max_steps = self.scan_limit(text, max_steps);
        let mut vm = PikeVmScratch::for_scan(self.nfa.state_count(), 2, alloc)?;
        let mut out = LinearGuard::new(cap::Vec::<Match>::new(), move |v| v.drop_with(alloc));
        let mut remaining = max_steps;
        let mut search_pos = 0usize;

        while search_pos <= text.len() {
            if !self.nfa.search_from(text, search_pos, &mut vm, &mut remaining, max_steps)? {
                break;
            }
            let Some(m) = vm.match_zero() else {
                break;
            };
            out.try_push(m).map_err(|r| RegexError::alloc(r.why))?;
            if m.end > m.start {
                search_pos = m.end;
            } else if let Some(next_pos) = next_char_boundary(text, m.end) {
                search_pos = next_pos;
            } else {
                break;
            }
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Find the leftmost-first match and all capturing group spans in `text`.
    pub fn captures<S: Allocator + Copy>(
        &self,
        text: &str,
        max_steps: usize,
        alloc: S,
    ) -> Result<Option<Captures<S>>, RegexError> {
        let slots = self.nfa.num_slots();
        let mut vm = PikeVmScratch::new(self.nfa.state_count(), slots, alloc)?;
        let mut remaining = max_steps;
        if !self.nfa.search_from(text, 0, &mut vm, &mut remaining, max_steps)? {
            return Ok(None);
        }
        vm.extract_groups(self.nfa.num_groups(), alloc).map(Some)
    }

    /// Match the entire string `text` (`0..text.len()`) and return all capturing group spans.
    pub fn captures_full<S: Allocator + Copy>(
        &self,
        text: &str,
        max_steps: usize,
        alloc: S,
    ) -> Result<Option<Captures<S>>, RegexError> {
        let slots = self.nfa.num_slots();
        let mut vm = PikeVmScratch::new(self.nfa.state_count(), slots, alloc)?;
        let mut remaining = max_steps;
        if !self.nfa.match_full(text, &mut vm, &mut remaining, max_steps)? {
            return Ok(None);
        }
        vm.extract_groups(self.nfa.num_groups(), alloc).map(Some)
    }

    /// Replace every non-overlapping match in `text` with `replacement`.
    /// Uses the same shared step ceiling as [`Self::find_all`].
    ///
    /// Supports capture-group expansion in `replacement`: `$0`, `$N`, `${N}`, and `$$` (literal
    /// `$`). An unescaped `$` not followed by digits, `{digits}`, or `$` is emitted literally.
    pub fn replace_all(
        &self,
        text: &str,
        replacement: &str,
        max_steps: usize,
    ) -> Result<cap::String, RegexError> using alloc: Alloc<'_> {
        let uses_captures = replacement.as_bytes().contains(&b'$');
        let slots = if uses_captures { self.nfa.num_slots() } else { 2 };
        let max_steps = self.scan_limit(text, max_steps);
        let mut vm = PikeVmScratch::for_scan(self.nfa.state_count(), slots, alloc)?;
        let mut out = LinearGuard::new(
            cap::String::try_with_capacity(text.len().min(INITIAL_ITEMS)).map_err(RegexError::alloc)?,
            move |v| v.drop_with(alloc),
        );
        let mut remaining = max_steps;
        let mut search_pos = 0usize;
        let mut last_copied = 0usize;

        while search_pos <= text.len() {
            if !self.nfa.search_from(text, search_pos, &mut vm, &mut remaining, max_steps)? {
                break;
            }
            let Some(m) = vm.match_zero() else {
                break;
            };
            if let Some(prefix) = text.get(last_copied..m.start) {
                out.try_push_str(prefix).map_err(RegexError::alloc)?;
            }
            if uses_captures {
                expand_replacement(
                    text,
                    replacement,
                    vm.best_slots(),
                    self.nfa.num_groups(),
                    &mut out,
                )?;
            } else {
                out.try_push_str(replacement).map_err(RegexError::alloc)?;
            }
            last_copied = m.end;
            if m.end > m.start {
                search_pos = m.end;
            } else if let Some(next_pos) = next_char_boundary(text, m.end) {
                search_pos = next_pos;
            } else {
                break;
            }
        }
        if let Some(tail) = text.get(last_copied..) {
            out.try_push_str(tail).map_err(RegexError::alloc)?;
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Split `text` on every non-overlapping match, returning borrowed slices of `text`.
    /// Uses the same shared step ceiling as [`Self::find_all`].
    pub fn split<'t>(
        &self,
        text: &'t str,
        max_steps: usize,
    ) -> Result<cap::Vec<&'t str>, RegexError> using alloc: Alloc<'_> {
        let max_steps = self.scan_limit(text, max_steps);
        let mut vm = PikeVmScratch::for_scan(self.nfa.state_count(), 2, alloc)?;
        let mut out = LinearGuard::new(cap::Vec::<&'t str>::new(), move |v| v.drop_with(alloc));
        let mut remaining = max_steps;
        let mut search_pos = 0usize;
        let mut last_end = 0usize;

        while search_pos <= text.len() {
            if !self.nfa.search_from(text, search_pos, &mut vm, &mut remaining, max_steps)? {
                break;
            }
            let Some(m) = vm.match_zero() else {
                break;
            };
            let piece = text.get(last_end..m.start).unwrap_or("");
            out.try_push(piece).map_err(|r| RegexError::alloc(r.why))?;
            last_end = m.end;
            if m.end > m.start {
                search_pos = m.end;
            } else if let Some(next_pos) = next_char_boundary(text, m.end) {
                search_pos = next_pos;
            } else {
                break;
            }
        }
        let tail = text.get(last_end..).unwrap_or("");
        out.try_push(tail).map_err(|r| RegexError::alloc(r.why))?;
        Ok(LinearGuard::dismiss(out))
    }
}

/// Return the next UTF-8 character boundary strictly after `pos`, or `None` at end of `text`.
#[inline]
fn next_char_boundary(text: &str, pos: usize) -> Option<usize> {
    let rest = text.get(pos..)?;
    let ch = rest.chars().next()?;
    pos.checked_add(ch.len_utf8())
}

/// Expand `$0`, `$N`, `${N}`, and `$$` in `replacement` using captured `slots`.
fn expand_replacement(
    text: &str,
    replacement: &str,
    slots: &[Option<usize>],
    num_groups: usize,
    out: &mut cap::String,
) -> Result<(), RegexError> using alloc: Alloc<'_> {
    let bytes = replacement.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let Some(&b) = bytes.get(i) else {
            break;
        };
        if b != b'$' {
            let start = i;
            i = i.saturating_add(1);
            while let Some(&next_b) = bytes.get(i) {
                if next_b == b'$' {
                    break;
                }
                i = i.saturating_add(1);
            }
            if let Some(lit) = replacement.get(start..i) {
                out.try_push_str(lit).map_err(RegexError::alloc)?;
            }
            continue;
        }
        // Found `$` at `i`.
        match bytes.get(i.saturating_add(1)).copied() {
            Some(b'$') => {
                out.try_push('$').map_err(RegexError::alloc)?;
                i = i.saturating_add(2);
            }
            Some(b'{') => {
                let mut j = i.saturating_add(2);
                let digit_start = j;
                let mut group = 0usize;
                let mut overflow = false;
                while let Some(&d) = bytes.get(j) {
                    if !d.is_ascii_digit() {
                        break;
                    }
                    let digit = usize::from(d.saturating_sub(b'0'));
                    match group.checked_mul(10).and_then(|g| g.checked_add(digit)) {
                        Some(v) => group = v,
                        None => overflow = true,
                    }
                    j = j.saturating_add(1);
                }
                if j > digit_start && bytes.get(j).copied() == Some(b'}') {
                    if !overflow {
                        push_group_span(text, slots, num_groups, group, out)?;
                    }
                    i = j.saturating_add(1);
                } else {
                    out.try_push('$').map_err(RegexError::alloc)?;
                    i = i.saturating_add(1);
                }
            }
            Some(d) if d.is_ascii_digit() => {
                let mut j = i.saturating_add(1);
                let mut group = 0usize;
                let mut overflow = false;
                while let Some(&ch_b) = bytes.get(j) {
                    if !ch_b.is_ascii_digit() {
                        break;
                    }
                    let digit = usize::from(ch_b.saturating_sub(b'0'));
                    match group.checked_mul(10).and_then(|g| g.checked_add(digit)) {
                        Some(v) => group = v,
                        None => overflow = true,
                    }
                    j = j.saturating_add(1);
                }
                if !overflow {
                    push_group_span(text, slots, num_groups, group, out)?;
                }
                i = j;
            }
            Some(_) | None => {
                out.try_push('$').map_err(RegexError::alloc)?;
                i = i.saturating_add(1);
            }
        }
    }
    Ok(())
}

fn push_group_span(
    text: &str,
    slots: &[Option<usize>],
    num_groups: usize,
    group: usize,
    out: &mut cap::String,
) -> Result<(), RegexError> using alloc: Alloc<'_> {
    if group >= num_groups {
        return Ok(());
    }
    let Some(start_slot) = group.checked_mul(2) else {
        return Ok(());
    };
    let Some(end_slot) = start_slot.checked_add(1) else {
        return Ok(());
    };
    if let (Some(Some(s)), Some(Some(e))) = (slots.get(start_slot), slots.get(end_slot)) {
        if let Some(slice) = text.get(*s..*e) {
            out.try_push_str(slice).map_err(RegexError::alloc)?;
        }
    }
    Ok(())
}
