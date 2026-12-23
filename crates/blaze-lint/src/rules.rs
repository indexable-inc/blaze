//! Rules that live in a file of their own (`rules/<name>.rs`): the hook every new token rule
//! uses, so that rules added at the same time by different people touch different files.
//!
//! A module rule is one [`Module`] value: its [`Rule`] and [`Template`] (each one line in
//! lib.rs's enums), its names, version, the test code it skips, and its kinds of finding with
//! their messages. [`MODULES`] lists them; everything else
//! (`Rule::ALL`, `Rule::name`, `Rule::lint`, `Rule::version`, `Rule::exempt`,
//! `Template::rule`, `Template::kind`, the message, the test filter, the cost count) reads the
//! row. The engine dispatches token events to the rule during its walk. Rules read the unit's
//! [`View`] and report through a [`Sink`].
//!
//! # Adding one (the whole registration)
//!
//! 1. `src/rules/<name>.rs` holding `pub(crate) const RULE: Module = Module { .. };` and its
//!    tests (`#[cfg(test)] mod tests`, using [`tests::found`]).
//! 2. lib.rs: the next free id after the last row of `enum Rule` (`MyRule = 60,` after
//!    `SuspendInSansIo = 59`), and in `enum Template` the same id plus [`TEMPLATE_BASE`]
//!    (`MyRule = 1060,`). Lanes that add rules at once take ids in the order they commit.
//! 3. Here: `mod <name>;` and `&<name>::RULE,` at the end of [`MODULES`] (rows in id order).
//! 4. For a streaming rule, add its template to [`STREAM_TEMPLATES`] and dispatch it in
//!    [`Stream::token`]. The template list enables the walk and allocates the finding buckets.
//! 5. Select the steps and default levels in `lib.rs`. Register the tool lint
//!    `blaze::<lint>` in blaze-lint-defs `lints.rs`, its group in `names.rs`, and update
//!    the registration tests and count.
//!
//! A per-file mark a rule reads (`#![blaze::host_glue]`) is one row of [`FILE_MARKS`]: the
//! file's own top is read by `RootMarks` (a crate root's file mark marks only the root file:
//! `RootMarks::inherited` drops it, while the root's lint levels reach every file), carried in
//! [`Scope::marks`] and so in every unit's key.

use blaze_own::{Alloc, cap::Vec};
use blaze_zir::{Edition, SyntaxKind};
use edition::BlazeEdition;

use crate::engine::{Cand, K, Plan, Tok};
use crate::sequences::{
    SAW_DIGEST, SAW_DURATION, SAW_QUERY, SAW_ROOT_CTOR, W_AS, W_ENUM, W_FN, W_FOR, W_IF,
    W_LOOP, W_MATCH, W_STRUCT, W_UNSAFE, W_WHILE,
};
use crate::{Arg, LintError, Rule, RuleMask, RuleSet, Scope, Span, Template, TestBits};

pub(crate) mod alloc_in_loop;
pub(crate) mod aos_hot_traversal;
pub(crate) mod assert_instead_of_refinement;
mod blaze_edition_as_cast;
mod blaze_edition_deref_impl;
mod blaze_edition_forget;
mod blaze_edition_macro_rules;
mod blaze_edition_manual_future;
mod blaze_edition_proc_macro;
pub(crate) mod bool_state_across_try;
pub(crate) mod duplicate_container;
pub(crate) mod branch_divergent_inner_loop;
pub(crate) mod capability_shadowed;
pub(crate) mod chained_str_match;
pub(crate) mod clone_in_loop;
pub(crate) mod collect_then_iter;
pub(crate) mod compile_in_loop;
pub(crate) mod core_assert_eq;
pub(crate) mod discarded_error;
pub(crate) mod dyn_dispatch_in_hot_loop;
pub(crate) mod fail_open_budget_break;
pub(crate) mod fmt_idiom;
pub(crate) mod freestanding_bound;
pub(crate) mod func_scan;
pub(crate) mod host_target_fact;
pub(crate) mod impure_combinator_capture;
pub(crate) mod incomplete_key_hash_destructure;
pub(crate) mod indexed_slice_loop;
pub(crate) mod lossy_io_in_digest;
pub(crate) mod lossy_map_err;
pub(crate) mod manual_any_all_find;
pub(crate) mod manual_cap_threading;
pub(crate) mod manual_fold_reduce;
pub(crate) mod manual_map_filter_push;
pub(crate) mod manual_option_result_combinator;
pub(crate) mod manual_state_machine;
pub(crate) mod manual_wire_codec;
pub(crate) mod nested_linear_scan;
mod unchecked_align_round;
mod branded_alloc_new;
pub(crate) mod unchecked_slice_copy_cast;
pub(crate) mod unchecked_symbol_underscore_strip;
pub(crate) mod transmute_lifetime_extend;
pub(crate) mod unchecked_nan_partial_cmp_sort;
pub(crate) mod unbounded_with_capacity;
pub(crate) mod stage0_unsupported_std;
pub(crate) mod unordered_map_iter_in_codegen;
mod unwrap_expect_in_prod;
mod unchecked_index_in_prod;
mod forbid_unsafe_by_default;
mod ignored_fallible_result;
mod unused_non_unit_return;
mod legacy_vec_in_blaze_edition;
mod glob_import;
mod legacy_effect_attr;
mod reversed_syntax_sugar;
mod ambiguous_positional_args;
mod unchecked_int_arith;
mod legacy_container_wrapper;
mod async_await_in_edition;
mod legacy_proof_syntax;
pub(crate) mod ad_hoc_const_or_safe_prefix;
pub(crate) mod no_expect_many_args;
pub(crate) mod non_linear_transfer;
pub(crate) mod parallel_buckets;
pub(crate) mod parallel_maps;
pub(crate) mod path_by_spelling;
pub(crate) mod pointer_chasing_collection;
pub(crate) mod prefer_bstd_battery;
pub(crate) mod prefer_expect_over_allow;
pub(crate) mod query_option;
pub(crate) mod raw_key_bytes;
pub(crate) mod raw_thread_math;
pub(crate) mod scope_track;
pub(crate) mod sequential_float_accum;
pub(crate) mod shared_lock;
pub(crate) mod silent_store_error_drop;
pub(crate) mod string_dispatch;
pub(crate) mod swallowed_error_cause;
pub(crate) mod temp_vec_between_loops;
pub(crate) mod thread_bound_cache;
pub(crate) mod verified_by_construction;
pub(crate) mod zip_truncating;

/// A module rule's template is its rule's id plus this: one template a module rule, its kinds
/// told apart by the finding's first argument ([`Sink::report`]).
pub const TEMPLATE_BASE: u16 = 1000;

/// Every module rule, in id order. [`Rule::ALL`] fills the intervening built-in ids.
pub(crate) const MODULES: &[&Module] = &[
    &discarded_error::RULE,
    &path_by_spelling::RULE,
    &host_target_fact::RULE,
    &capability_shadowed::RULE,
    &core_assert_eq::RULE,
    &query_option::RULE,
    &thread_bound_cache::RULE,
    &freestanding_bound::RULE,
    &raw_key_bytes::RULE,
    &fmt_idiom::RULE,
    &string_dispatch::RULE,
    &parallel_maps::RULE,
    &parallel_buckets::RULE,
    &no_expect_many_args::RULE,
    &shared_lock::RULE,
    &alloc_in_loop::RULE,
    &pointer_chasing_collection::RULE,
    &clone_in_loop::RULE,
    &indexed_slice_loop::RULE,
    &zip_truncating::RULE,
    &compile_in_loop::RULE,
    &collect_then_iter::RULE,
    &prefer_bstd_battery::RULE,
    &sequential_float_accum::RULE,
    &assert_instead_of_refinement::RULE,
    &raw_thread_math::RULE,
    &branch_divergent_inner_loop::RULE,
    &dyn_dispatch_in_hot_loop::RULE,
    &aos_hot_traversal::RULE,
    &verified_by_construction::RULE,
    &manual_wire_codec::RULE,
    &manual_state_machine::RULE,
    &manual_cap_threading::RULE,
    &non_linear_transfer::RULE,
    &manual_any_all_find::RULE,
    &manual_map_filter_push::RULE,
    &manual_fold_reduce::RULE,
    &temp_vec_between_loops::RULE,
    &impure_combinator_capture::RULE,
    &manual_option_result_combinator::RULE,
    &prefer_expect_over_allow::RULE,
    &swallowed_error_cause::RULE,
    &blaze_edition_forget::RULE,
    &blaze_edition_proc_macro::RULE,
    &blaze_edition_macro_rules::RULE,
    &blaze_edition_deref_impl::RULE,
    &blaze_edition_manual_future::RULE,
    &blaze_edition_as_cast::RULE,
    &duplicate_container::RULE,
    &chained_str_match::RULE,
    &crate::redundant_auto_derive::RULE,
    &silent_store_error_drop::RULE,
    &incomplete_key_hash_destructure::RULE,
    &blaze_edition_proc_macro::FN_LIKE,
    &fail_open_budget_break::RULE,
    &bool_state_across_try::RULE,
    &lossy_io_in_digest::RULE,
    &nested_linear_scan::RULE,
    &unchecked_align_round::RULE,
    &branded_alloc_new::RULE,
    &unchecked_slice_copy_cast::RULE,
    &unchecked_symbol_underscore_strip::RULE,
    &transmute_lifetime_extend::RULE,
    &unchecked_nan_partial_cmp_sort::RULE,
    &unbounded_with_capacity::RULE,
    &stage0_unsupported_std::RULE,
    &unordered_map_iter_in_codegen::RULE,
    &unwrap_expect_in_prod::RULE,
    &unchecked_index_in_prod::RULE,
    &forbid_unsafe_by_default::RULE,
    &blaze_edition_proc_macro::NO_MACROS,
    &lossy_map_err::RULE,
    &ignored_fallible_result::RULE,
    &unused_non_unit_return::RULE,
    &legacy_vec_in_blaze_edition::RULE,
    &glob_import::RULE,
    &legacy_effect_attr::RULE,
    &reversed_syntax_sugar::RULE,
    &ambiguous_positional_args::RULE,
    &unchecked_int_arith::RULE,
    &legacy_container_wrapper::RULE,
    &async_await_in_edition::RULE,
    &legacy_proof_syntax::RULE,
    &ad_hoc_const_or_safe_prefix::RULE,
];

/// Precomputed bitmask of every module rule in [`RuleSet::enabled`].
const MODULE_RULES_MASK: RuleMask = {
    let mut mask = RuleMask::EMPTY;
    let mut i = 0;
    while i < MODULES.len() {
        mask = mask.union(MODULES[i].rule.bit());
        i += 1;
    }
    mask
};

/// One kind of finding of a module rule: its name (what `blaze-findings/1` and the tests call
/// it) and the words of its message, printed after the finding's text.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Kind {
    pub(crate) name: &'static str,
    pub(crate) message: &'static str,
}

/// A rule that lives in a file of its own.
pub(crate) struct Module {
    pub(crate) rule: Rule,
    /// `Template::<Same>`, numbered `TEMPLATE_BASE + rule id`.
    pub(crate) template: Template,
    /// What configuration names it (`lints-add = ["path-by-spelling"]`).
    pub(crate) name: &'static str,
    /// Its tool lint, without `blaze::` (`#![deny(blaze::path_by_spelling)]`).
    pub(crate) lint: &'static str,
    /// Raised whenever what it finds changes (joins `RuleSet::id`).
    pub(crate) version: u16,
    /// The test code a site in is not reported in.
    pub(crate) exempt: TestBits,
    /// Its kinds, by the index [`Sink::report`] is given.
    pub(crate) kinds: &'static [Kind],
}

/// The module rule of `rule`, if it is one.
pub(crate) const fn module(rule: Rule) -> Option<&'static Module> {
    let mut at = 0;
    // Bounded: one turn per module rule.
    while at < MODULES.len() {
        if MODULES[at].rule.id() == rule.id() {
            return Some(MODULES[at]);
        }
        at += 1;
    }
    None
}

/// The module rule whose template is `template`, if one is.
pub(crate) const fn by_template(template: Template) -> Option<&'static Module> {
    let mut at = 0;
    // Bounded: one turn per module rule.
    while at < MODULES.len() {
        if MODULES[at].template.id() == template.id() {
            return Some(MODULES[at]);
        }
        at += 1;
    }
    None
}

// Each row's template is its rule's id plus the base: what `Template::rule` reads back.
const _: () = {
    let mut at = 0;
    // Bounded: one turn per module rule.
    while at < MODULES.len() {
        assert!(at == 0 || MODULES[at - 1].rule.id() < MODULES[at].rule.id(), "module rules are in ascending id order");
        assert!(MODULES[at].template.id() == TEMPLATE_BASE + MODULES[at].rule.id(), "a module rule's template is its id plus TEMPLATE_BASE");
        assert!(!MODULES[at].kinds.is_empty(), "a module rule has a kind");
        at += 1;
    }
};

/// A per-file mark: `#![blaze::<name>]`, or `#![blaze::<name> = "<why>"]` when it takes a
/// reason (a mark that takes one and is written without a reason that says something marks
/// nothing). The escape hatch of a module rule, named and counted (`rg 'blaze::<name>'`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct FileMark {
    pub(crate) name: &'static str,
    pub(crate) reason: bool,
}

/// The file marks, a bit each in [`FileMarks`] by index.
pub(crate) const FILE_MARKS: [FileMark; 4] = [
    // A file whose string tables are spellings the language itself defines (keywords, the
    // built-in attributes' names, `cfg` keys): `path-by-spelling` does not report in it.
    FileMark { name: "spelling_table", reason: true },
    // A file that selects the HOST's system calls (blaze's own IO): `host-target-fact` does
    // not report its `cfg(target_*)`.
    FileMark { name: "host_glue", reason: false },
    // A file that makes root allocators by design (the scheduler's task frames):
    // `freestanding-bound` does not report its root constructors.
    FileMark { name: "bound_root", reason: true },
    // A canonical wire-codec implementation file (`blaze-format-core`): `manual-wire-codec` does
    // not report its primitive endianness decoders.
    FileMark { name: "wire_codec_impl", reason: false },
];

/// The bit of `#![blaze::spelling_table = ".."]`.
pub(crate) const SPELLING_TABLE: FileMarks = FileMarks(1 << 0);
/// The bit of `#![blaze::host_glue]`.
pub(crate) const HOST_GLUE: FileMarks = FileMarks(1 << 1);
/// The bit of `#![blaze::bound_root = ".."]`.
pub(crate) const BOUND_ROOT: FileMarks = FileMarks(1 << 2);
/// The bit of `#![blaze::wire_codec_impl]`.
pub(crate) const WIRE_CODEC_IMPL: FileMarks = FileMarks(1 << 3);

const TRUST_BIT: usize = 31;
/// A local trust grant inherited by a split child, distinct from a proof.
pub(crate) const INHERITED_LOCAL_TRUST: FileMarks = FileMarks(1u32 << TRUST_BIT);

// Suppressions on a parent item must survive when a nested item becomes its own
// unit. FileMarks already participates in the child's ScopeKey.
// Prepend new rows to preserve existing bit positions below the trust bit.
const SAFETY_SUPPRESSIONS: [Rule; 20] = [
    Rule::AsyncAwaitInEdition,
    Rule::LegacyProofSyntax,
    Rule::AdHocConstOrSafePrefix,
    Rule::GlobImport,
    Rule::LegacyEffectAttr,
    Rule::ReversedSyntaxSugar,
    Rule::AmbiguousPositionalArgs,
    Rule::UncheckedIntArith,
    Rule::LegacyContainerWrapper,
    Rule::LegacyVecInBlazeEdition,
    Rule::BlazeEditionAsCast,
    Rule::UnwrapExpectInProd,
    Rule::UncheckedIndexInProd,
    Rule::ForbidUnsafeByDefault,
    Rule::PreferExpectOverAllow,
    Rule::ProcMacroFnLike,
    Rule::NoMacrosInBlazeEdition,
    Rule::LossyMapErr,
    Rule::IgnoredFallibleResult,
    Rule::UnusedNonUnitReturn,
];
const SAFETY_START: usize = TRUST_BIT - SAFETY_SUPPRESSIONS.len();
const _: () = {
    assert!(FILE_MARKS.len() <= SAFETY_START, "file marks overlap inherited suppressions");
    let required = RuleSet::DEFAULT_DENY_MASK.union(Rule::ProcMacroFnLike.bit());
    let mapped = RuleSet::only(&SAFETY_SUPPRESSIONS).enabled_bits();
    assert!(required.without(mapped).is_empty() && mapped.without(required).is_empty());
};

pub(crate) const fn inherited_safety(mask: RuleMask) -> FileMarks {
    let mut bits = 0u32;
    let mut at = 0;
    while at < SAFETY_SUPPRESSIONS.len() {
        if mask.contains(SAFETY_SUPPRESSIONS[at]) {
            bits |= 1u32 << (SAFETY_START + at);
        }
        at += 1;
    }
    FileMarks(bits)
}

/// Which [`FILE_MARKS`] a file's own top carries, a bit each (never its crate root's: an
/// escape hatch does not spread).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct FileMarks(pub u32);

impl FileMarks {
    pub const NONE: FileMarks = FileMarks(0);

    #[inline]
    pub const fn has(self, mark: FileMarks) -> bool {
        self.0 & mark.0 == mark.0
    }

    #[inline]
    pub const fn union(self, other: FileMarks) -> FileMarks {
        FileMarks(self.0 | other.0)
    }

    /// The mark named `name` (after `blaze::`), and whether it takes a reason.
    pub(crate) fn named(name: &str) -> Option<(FileMarks, bool)> {
        FILE_MARKS.iter().position(|mark| mark.name == name).map(|at| (FileMarks(1u32 << at), FILE_MARKS[at].reason))
    }
}

/// What a module rule reads of one unit: the tokens of the one lex (whitespace and comments
/// left out; a child item is one [`K::Hole`] token), the precomputed O(1) delimiter match table,
/// whether any `allow`/`expect` attribute occurred in the unit, and the unit's scope.
/// Rules can retain names from the source without retaining a borrow of the token buffers.
pub(crate) struct View<'u, 't> {
    pub(crate) text: &'u str,
    pub(crate) toks: &'t [Tok],
    pub(crate) match_pos: &'t [u32],
    pub(crate) saw_allow_attr: bool,
    /// Local suppression mask per token. Empty when no recognized lint is suppressed.
    pub(crate) local_allows: &'t [RuleMask],
    pub(crate) scope: Scope,
}

impl<'u, 't> View<'u, 't> {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.toks.len()
    }

    #[inline]
    pub(crate) fn tok(&self, i: usize) -> Option<Tok> {
        self.toks.get(i).copied()
    }

    #[inline]
    pub(crate) fn kind(&self, i: usize) -> Option<K> {
        self.toks.get(i).map(|t| t.k)
    }

    /// The text of token `i` (empty past the end).
    #[inline]
    pub(crate) fn str_at(&self, i: usize) -> &'u str {
        match self.toks.get(i) {
            Some(t) => self.text.get(crate::index(t.start)..crate::index(t.end)).unwrap_or(""),
            None => "",
        }
    }

    /// The identifier at `i` (not a raw one, not a keyword told apart: `fn` is an identifier).
    #[inline]
    pub(crate) fn ident(&self, i: usize) -> Option<&'u str> {
        (self.kind(i) == Some(K::Ident)).then(|| self.str_at(i))
    }

    /// An identifier as a path segment, including raw identifier spellings.
    pub(crate) fn path_ident(&self, i: usize) -> Option<&'u str> {
        match self.kind(i) {
            Some(K::Ident) => Some(self.str_at(i)),
            Some(K::Raw) => self.str_at(i).strip_prefix("r#").or_else(|| self.str_at(i).strip_prefix("k#")),
            Some(K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other) | None => None,
        }
    }

    /// True if the path segment at `i` follows a preceding segment's `::`.
    pub(crate) fn has_path_prefix(&self, i: usize) -> bool {
        if i < 3 || !self.colons(i - 2) {
            return false;
        }
        let previous = i - 3;
        if self.punct(previous, b'>') {
            // A generic or qualified path ends in `>`. Both `->` and `=>` start a
            // fresh type or expression, so a following `::` is absolute.
            return previous == 0 || !self.touching(previous - 1)
                || !matches!(self.kind(previous - 1), Some(K::P(b'-' | b'=' | b'|')));
        }
        if let Some(tok) = self.toks.get(previous).filter(|t| matches!(t.k, K::P(b')' | b']'))) {
            // An attribute can precede a statement starting with an absolute path.
            return !tok.in_attr();
        }
        self.path_ident(previous).is_some() && !matches!(
            self.ident(previous),
            Some("as" | "break" | "dyn" | "for" | "if" | "impl" | "in" | "let" | "match" | "mut" | "return"
                | "use" | "while" | "yield")
        )
    }

    #[inline]
    pub(crate) fn is_ident(&self, i: usize, word: &str) -> bool {
        self.ident(i) == Some(word)
    }

    /// Token `i` is the one-character punctuation `b`.
    #[inline]
    pub(crate) fn punct(&self, i: usize, b: u8) -> bool {
        matches!(self.toks.get(i), Some(t) if t.k == K::P(b))
    }

    /// Tokens `i` and `i + 1` touch (`==`, `::`, `=>` are two tokens each).
    #[inline]
    pub(crate) fn touching(&self, i: usize) -> bool {
        let Some(a) = self.toks.get(i) else { return false };
        self.toks.get(i + 1).is_some_and(|b| a.end == b.start)
    }

    /// The two-character operator `a b` at `i` (`==`: `b'=', b'='`), its tokens touching.
    #[inline]
    pub(crate) fn pair(&self, i: usize, a: u8, b: u8) -> bool {
        self.punct(i, a) && self.punct(i + 1, b) && self.touching(i)
    }

    /// Only a known type ending makes `>` or `!` finish a left operand.
    /// In `x > &&y` and `!&&y`, the double borrow starts an operand.
    fn after_value(&self, i: usize, type_end: usize) -> bool {
        i > 0 && (matches!(self.kind(i - 1),
            Some(K::Ident | K::Raw | K::Lit | K::Int | K::Float | K::P(b')' | b']' | b'}' | b'?'))
        ) || (i == type_end && matches!(self.kind(i - 1), Some(K::P(b'>' | b'!')))))
    }

    #[inline]
    pub(crate) fn after_pipe(&self, i: usize) -> bool {
        i >= 2 && self.pair(i - 2, b'|', b'>')
    }

    /// `::` at `i`.
    #[inline]
    pub(crate) fn colons(&self, i: usize) -> bool {
        self.pair(i, b':', b':')
    }

    /// The bracket that closes the one at `open` (`(`, `[`, `{`), resolved in O(1) from
    /// `match_pos` built during the single lex pass.
    #[inline]
    pub(crate) fn closing(&self, open: usize) -> Option<usize> {
        let tok = self.toks.get(open)?;
        if !matches!(tok.k, K::P(b'(' | b'[' | b'{')) {
            return None;
        }
        let m = *self.match_pos.get(open)?;
        if m != crate::engine::NO_MATCH_POS { Some(crate::index(m)) } else { None }
    }

    /// The bracket that opens the one that closes at `close`, resolved in O(1) from `match_pos`.
    #[inline]
    pub(crate) fn opening(&self, close: usize) -> Option<usize> {
        let tok = self.toks.get(close)?;
        if !matches!(tok.k, K::P(b')' | b']' | b'}')) {
            return None;
        }
        let m = *self.match_pos.get(close)?;
        if m != crate::engine::NO_MATCH_POS { Some(crate::index(m)) } else { None }
    }

    /// Inclusive last receiver token for `.match` and `|> match`. In the
    /// latter case a nonempty arrowless block is a prefix scrutinee.
    fn match_receiver_end(&self, at: usize) -> Option<usize> {
        if !self.is_ident(at, "match") || !self.punct(at + 1, b'{') {
            return None;
        }
        let close = self.closing(at + 1)?;
        if scope_track::is_method_at(self, at) {
            return at.checked_sub(2);
        }
        let last = at.checked_sub(3)?;
        if !self.pair(last + 1, b'|', b'>') {
            return None;
        }
        (if at + 2 == close {
            !self.punct(close + 1, b'{')
        } else {
            string_dispatch::find_top_level_arrow(self, at + 2, close).is_some()
        }).then_some(last)
    }

    /// A pipe consumes the whole left operand. A trailing field, call or
    /// binding in a comparison does not determine that operand's type.
    fn direct_pipe_input(&self, last: usize) -> bool {
        self.pipe_input_start(last).is_some()
    }

    fn pipe_input_start(&self, mut last: usize) -> Option<usize> {
        // Each step removes a suffix or moves to the previous path segment.
        loop {
            if self.punct(last, b'?') && last > 0 {
                last -= 1;
                continue;
            }
            // After peeling a call or a path suffix, step over the entire
            // turbofish. A comparison or pipe has no matching `name::<`.
            if self.punct(last, b'>') {
                last = discarded_error::segment_before(self, last + 1)?;
            }
            if let Some(open) = self.opening(last) {
                last = open;
                if last > 0 && !self.grouping_paren(last) && self.punct(last, b'(') {
                    last -= 1;
                    continue;
                }
            }
            if last >= 2 && self.punct(last - 1, b'.') {
                last -= 2;
            } else if last >= 3 && self.colons(last - 2) {
                last -= 3;
            } else {
                break;
            }
        }
        (self.grouping_paren(last)
            && !(last >= 2 && self.touching(last - 2) && self.punct(last - 1, b'=')
                && matches!(self.str_at(last - 2), "=" | "!" | "<" | ">"))).then_some(last)
    }

    /// Whether the context before `(` starts a grouped expression or tuple.
    /// Only `=>` qualifies among trailing `>` tokens: a turbofish can introduce a call.
    fn grouping_paren(&self, open: usize) -> bool {
        open == 0
            || matches!(self.str_at(open - 1), "(" | "[" | "{" | "," | ";" | "=" | "|")
            || (open >= 2 && self.pair(open - 2, b'=', b'>'))
            || matches!(self.ident(open - 1), Some("in" | "return" | "match" | "if" | "while"))
    }

    /// The contents of the plain string literal at `i` (`"text"`), when it holds no escape;
    /// none for any other token (a raw, byte or C string, a character, a suffixed literal).
    pub(crate) fn plain_string(&self, i: usize) -> Option<&'u str> {
        let t = self.toks.get(i)?;
        if t.k != K::Lit {
            return None;
        }
        let inner = self.str_at(i).strip_prefix('"')?.strip_suffix('"')?;
        if inner.contains('\\') || inner.contains('"') {
            return None;
        }
        Some(inner)
    }

    /// The range of tokens `from..=to`.
    #[inline]
    pub(crate) fn span(&self, from: usize, to: usize) -> Span {
        match (self.toks.get(from), self.toks.get(to)) {
            (Some(a), Some(b)) => Span::new(a.start, b.end),
            (None, _) | (Some(_), None) => Span::new(0, 0),
        }
    }

    /// The file marks the unit's file carries.
    #[inline]
    pub(crate) fn marked(&self, mark: FileMarks) -> bool {
        self.scope.marks.has(mark)
    }

    #[inline]
    fn safety_allowed(&self, i: usize, rule: Rule) -> bool {
        let mark = inherited_safety(rule.bit());
        (mark != FileMarks::NONE && self.marked(mark))
            || self.local_allows.get(i).is_some_and(|mask| mask.contains(rule))
    }

    /// A suppressed policy leaves the mandatory language gate responsible for this site.
    fn macro_policy_at(&self, rules: &RuleSet, i: usize) -> bool {
        rules.macro_policy(self.scope.blaze_edition) && !self.safety_allowed(i, Rule::NoMacrosInBlazeEdition)
    }
}

/// Where a module rule's findings go: candidates of its one template, filtered by test code
/// with the rest at the pass's end.
pub(crate) struct Sink<'s, 'a> {
    pub(crate) refused: &'s mut Option<blaze_own::AllocFailure>,
    pub(crate) cands: &'s mut Vec<Cand>,
    pub(crate) alloc: Alloc<'a>,
    pub(crate) template: Template,
}

impl Sink<'_, '_> {
    /// Keep the first scratch or output refusal until the enclosing pass returns it.
    pub(crate) fn record<T, U>(&mut self, result: Result<T, blaze_own::Refused<U>>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(error) => {
                self.refused.get_or_insert(error.why);
                None
            }
        }
    }

    /// A finding of kind `kind` (an index of the rule's [`Module::kinds`]) at `range`.
    pub(crate) fn report(&mut self, range: Span, kind: u8) {
        self.report_arg(range, u32::from(kind));
    }

    /// A finding carrying a typed `u32` payload (e.g. a registry row index) at `range`.
    pub(crate) fn report_arg(&mut self, range: Span, arg: u32) {
        if self.refused.is_none() {
            let cand = Cand { template: self.template, range, arg: Some(Arg::Int(arg)), plan: Plan::None };
            with alloc = self.alloc {
                let result = self.cands.try_push(cand);
                let _ = self.record(result);
            }
        }
    }
}

/// Charge each enabled module rule once per unit, independently of token events.
pub(crate) fn record_cost(rules: &RuleSet, scope: Scope, cost: &mut crate::Cost) {
    let mut enabled = rules.enabled_bits().intersect(MODULE_RULES_MASK);
    if !scope.blaze_edition {
        enabled = enabled.without(RuleSet::BLAZE_EDITION_ONLY_MASK);
    }
    while let Some(id) = enabled.pop_first() {
        let slot = &mut cost.0[usize::from(id) - 1];
        *slot = slot.saturating_add(1);
    }
}

#[derive(Clone, Copy, Default)]
struct MacroMask {
    textual: u32,
    scoped: u32,
}

struct LocalMacros {
    set: MacroSet,
    masks: Vec<MacroMask>,
    exported: u32,
    extern_root_shadows: u32,
}

/// Only a single segment can be an identity import. Keep the last segment
/// even for longer paths because a grouped `self` binds that name.
#[derive(Clone, Copy, Default)]
struct ImportPath<'u> {
    root: Option<&'u str>,
    absolute: bool,
    leaf: Option<&'u str>,
    qualified: bool,
}

/// Walk a use tree or the single path of an extern crate declaration.
/// Group braces save prefixes without introducing a binding scope.
fn each_import<'u>(
    view: &View<'u, '_>, mut i: usize, mut visit: impl FnMut(ImportPath<'u>, Option<&'u str>),
) -> usize {
    let mut groups = [ImportPath::default(); 128];
    let mut depth: usize = 0;
    let mut path = ImportPath::default();
    while let Some(token) = view.tok(i) {
        if token.in_attr() || view.punct(i, b'*') {
            // Attributes and wildcards introduce no explicit binding.
        } else if view.punct(i, b'{') {
            // Cap use trees at 128 nested braces. Skip a deeper subtree
            // as a unit so its closing brace cannot pop an outer prefix.
            if let Some(slot) = groups.get_mut(depth) {
                *slot = path;
                depth += 1;
            } else {
                let Some(close) = view.closing(i) else { break };
                i = close;
            }
        } else if view.punct(i, b'}') || view.punct(i, b',') {
            let Some(parent) = depth.checked_sub(1) else { break };
            let Some(&prefix) = groups.get(parent) else { break };
            path = prefix;
            if view.punct(i, b'}') {
                depth = parent;
            }
        } else if view.colons(i) {
            if path.root.is_none() {
                path.absolute = true;
            }
            i += 1;
        } else if let Some(name) = view.path_ident(i) {
            if !view.is_ident(i, "self") || view.colons(i + 1) {
                if path.root.is_none() {
                    path.root = Some(name);
                }
                path.qualified = path.leaf.is_some();
                path.leaf = Some(name);
            }
            if !view.colons(i + 1) {
                let binding = if view.is_ident(i + 1, "as") {
                    i += 2;
                    view.path_ident(i)
                } else {
                    path.leaf
                };
                if !matches!(view.kind(i + 1), Some(K::P(b',' | b'}' | b';'))) {
                    break;
                }
                visit(path, binding);
            }
        } else {
            break;
        }
        i += 1;
    }
    i
}

impl LocalMacros {
    fn ensure(
        slot: &mut Option<Self>,
        view: &View<'_, '_>,
        set: MacroSet,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        if slot.is_none() {
            let local = macro_masks(view, set)?;
            if let Some(previous) = blaze_own::replace_linear(slot, Some(local)) {
                previous.free();
            }
        }
        Ok(())
    }

    /// Leading `::` bypasses local items but still resolves extern crate aliases.
    fn library_root(&self, root_bit: u32, absolute: bool, local: u32) -> bool {
        root_bit != 0 && root_bit & self.extern_root_shadows == 0 && (absolute || root_bit & local == 0)
    }

    fn record_import(
        &mut self,
        view: &View<'_, '_>,
        scope: (usize, u32),
        i: usize,
    ) -> Result<(usize, u32), LintError> using alloc: Alloc<'_> {
        let (start, inherited) = scope;
        let mut dependencies = 0;
        let is_extern = i > 0 && view.is_ident(i - 1, "crate");
        let mut bindings = Ok(());
        let i = each_import(view, i, |path, binding| {
            if bindings.is_err() {
                return;
            }
            let mut scoped = 0;
            if path.qualified || path.leaf != binding {
                scoped = self.set.root_bit(binding);
                if is_extern && start == 0 {
                    self.extern_root_shadows |= scoped;
                }
            }
            let macro_bit = self.set.bit(binding);
            if !is_extern && macro_bit != 0 {
                let root_bit = self.set.root_bit(path.root);
                let local = inherited | self.at(start);
                if self.library_root(root_bit, path.absolute, local)
                    && self.set.canonical_import(path, binding)
                {
                    dependencies |= root_bit;
                    // Importing quote::quote binds the macro, not the crate root.
                    if scoped == root_bit {
                        scoped = 0;
                    }
                } else {
                    // Tokens cannot distinguish value and macro imports from
                    // another crate. Treat explicit bindings as opaque, including
                    // core::stringify renamed to assert and a shadowed core::assert.
                    scoped |= macro_bit;
                }
            }
            with alloc = alloc { bindings = self.bind(view, start, MacroMask { textual: 0, scoped }); }
        });
        bindings?;
        Ok((i, dependencies))
    }

    fn record(&mut self, view: &View<'_, '_>, i: usize, block: Option<usize>) -> Result<(), LintError> using alloc: Alloc<'_> {
        let bit = self.set.bit(view.path_ident(i + 1));
        let item = if view.punct(i, b'!') { i.saturating_sub(1) } else { i };
        if bit == 0 || disabled_cfg(view, item) {
            return Ok(());
        }
        // An exported matcher also lives at the crate root, even when its
        // defining module closes before the call.
        let exported = view.punct(i, b'!') && i > 0 && macro_attr(view, i - 1, "macro_export");
        if exported {
            self.exported |= bit;
        }
        // Module items can be referenced before their declaration. Ordinary
        // textual matchers and block-local declarations start at the definition.
        let module_item = block.map_or(true, |open| module_open(view, open))
            && (view.is_ident(i, "macro") || exported);
        let start = if module_item { block.map_or(0, |open| open + 1) } else { i };
        self.bind(view, start, MacroMask { textual: bit, scoped: 0 })
    }

    fn bind(&mut self, view: &View<'_, '_>, start: usize, bits: MacroMask) -> Result<(), LintError> using alloc: Alloc<'_> {
        if bits.textual == 0 && bits.scoped == 0 {
            return Ok(());
        }
        if self.masks.is_empty() {
            self.masks.try_resize(view.len(), MacroMask::default())?;
        }
        if let Some(mask) = self.masks.get_mut(start) {
            mask.textual |= bits.textual;
            mask.scoped |= bits.scoped;
        }
        Ok(())
    }

    fn at(&self, i: usize) -> u32 {
        self.exported | self.masks.get(i).map_or(0, |mask| mask.textual | mask.scoped)
    }

    fn free(self) using alloc: Alloc<'_> {
        self.masks.free();
    }
}

fn module_open(view: &View<'_, '_>, i: usize) -> bool {
    i >= 2 && view.punct(i, b'{') && view.is_ident(i - 2, "mod") && view.path_ident(i - 1).is_some()
}

fn macro_attr(view: &View<'_, '_>, item: usize, name: &str) -> bool {
    any_item_attr(view, item, |head, _| view.is_ident(head, name))
}

fn disabled_cfg(view: &View<'_, '_>, item: usize) -> bool {
    any_item_attr(view, item, |head, _| disabled_cfg_attr(view, head))
}

/// Only literal false and the empty disjunction are unconditionally disabled.
fn disabled_cfg_attr(view: &View<'_, '_>, head: usize) -> bool {
    if !view.is_ident(head, "cfg") || !view.punct(head + 1, b'(') {
        return false;
    }
    let end = if view.is_ident(head + 2, "false") {
        head + 3
    } else if view.is_ident(head + 2, "any") && view.punct(head + 3, b'(') && view.punct(head + 4, b')') {
        head + 5
    } else {
        return false;
    };
    view.punct(end + usize::from(view.punct(end, b',')), b')')
}

fn block_has_disabled_inner_cfg(view: &View<'_, '_>, open_brace: usize) -> bool {
    let mut at = open_brace + 1;
    while view.punct(at, b'#') && view.punct(at + 1, b'!') && view.punct(at + 2, b'[') {
        let Some(close) = view.closing(at + 2) else { break };
        if disabled_cfg_attr(view, at + 3) {
            return true;
        }
        at = close + 1;
    }
    false
}

/// Expressions can also occur inside evaluated macro arguments, where item
/// keywords alone do not introduce bindings.
fn disabled_cfg_stmt_end(view: &View<'_, '_>, at: usize) -> Option<usize> {
    let word = view.ident(at)?;
    if !matches!(word, "let" | "if" | "while" | "for" | "loop" | "match") || !disabled_cfg(view, at) {
        return None;
    }
    if word == "let" {
        return func_scan::find_stmt_semi(view, at + 1, view.len());
    }
    let mut header = at;
    loop {
        let end = view.closing(find_loop_body_open(view, header + 1)?)?;
        if word != "if" || !view.is_ident(end + 1, "else") {
            return Some(end);
        }
        header = end + 2;
        if !view.is_ident(header, "if") {
            return if view.punct(header, b'{') { view.closing(header) } else { None };
        }
    }
}

/// Check the declaration keyword so qualifiers need only one backward walk.
fn disabled_item_end(view: &View<'_, '_>, at: usize) -> Option<usize> {
    let word = view.ident(at)?;
    // Inner attributes govern the module's name in its parent as well.
    if word == "mod" && module_open(view, at + 2) {
        let brace = at + 2;
        return if disabled_cfg(view, at) || block_has_disabled_inner_cfg(view, brace) {
            view.closing(brace)
        } else {
            None
        };
    }
    if !matches!(word, "fn" | "impl" | "trait" | "mod" | "const" | "static" | "struct"
        | "enum" | "union" | "type" | "use" | "extern")
        || !disabled_cfg(view, at)
    {
        return None;
    }
    match word {
        // Leave modified functions and block expressions to their own delimiters.
        "const" if view.punct(at + 1, b'{') || modified_fn(view, at).is_some() => None,
        "extern" if !view.is_ident(at + 1, "crate") => {
            let brace = at + 1 + usize::from(view.kind(at + 1) == Some(K::Lit));
            if view.punct(brace, b'{') { view.closing(brace) } else { None }
        }
        "fn" | "impl" | "trait" | "mod" => nested_item_end(view, at),
        "struct" | "enum" | "union" => {
            let end = item_terminator(view, at + 1, false)?;
            if view.punct(end, b';') { Some(end) } else { view.closing(end) }
        }
        "const" | "static" | "type" | "use" | "extern" => func_scan::find_stmt_semi(view, at + 1, view.len()),
        _ => None,
    }
}

fn any_item_attr(view: &View<'_, '_>, mut item: usize, matches_attr: impl Fn(usize, usize) -> bool) -> bool {
    if view.is_ident(item, "fn") {
        while item > 0 {
            let prev = item - 1;
            if view.is_ident(prev, "extern") || view.ident(prev).is_some_and(crate::engine::is_fn_modifier) {
                item = prev;
            } else if prev > 0 && view.kind(prev) == Some(K::Lit) && view.is_ident(prev - 1, "extern") {
                item = prev - 1;
            } else {
                break;
            }
        }
    } else if view.punct(item, b'{') || matches!(view.ident(item), Some("while" | "for" | "loop")) {
        while item > 0 && matches!(view.ident(item - 1), Some("unsafe" | "async" | "move" | "const" | "try")) {
            item -= 1;
        }
        if item >= 2 && view.punct(item - 1, b':') && view.kind(item - 2) == Some(K::Life) {
            item -= 2;
        }
    } else if matches!(view.ident(item), Some("impl" | "trait" | "extern" | "static")) {
        while item > 0 && matches!(view.ident(item - 1), Some("default" | "unsafe")) {
            item -= 1;
        }
    }
    if item > 0 && view.punct(item - 1, b')') {
        if let Some(open) = view.opening(item - 1).filter(|&open| open > 0 && view.is_ident(open - 1, "pub")) {
            item = open;
        }
    }
    if item > 0 && view.is_ident(item - 1, "pub") {
        item -= 1;
    }
    while item > 0 && view.punct(item - 1, b']') {
        let Some(open) = view.opening(item - 1).filter(|&open| open > 0 && view.punct(open - 1, b'#')) else {
            break;
        };
        if matches_attr(open + 1, item - 1) {
            return true;
        }
        item = open - 1;
    }
    false
}

/// Return the roots on which evaluated macro imports depend.
fn collect_macro_bindings(
    view: &View<'_, '_>,
    local: &mut LocalMacros,
    blocks: &mut Vec<(usize, u32, usize)>,
) -> Result<u32, LintError> using alloc: Alloc<'_> {
    let mut dependencies = 0;
    let mut args_until = 0;
    let mut i = 0;
    while i < view.len() {
        let block = blocks.last().map(|&(open, ..)| open);
        let start = block.map_or(0, |open| open + 1);
        let inherited = blocks.last().map_or(0, |&(_, mask, _)| mask);
        if view.tok(i).is_some_and(|tok| tok.in_attr()) {
            i += 1;
        } else if let Some(end) = macro_definition_end(view, i) {
            if i >= args_until {
                local.record(view, i, block)?;
            }
            i = end + 1;
        } else if let Some(end) = macro_input_end(view, i) {
            if MacroSet::Evaluated.bit(view.path_ident(i - 1)) != 0 {
                // Skip the invocation delimiter, even for dbg!{...}. Only
                // blocks inside its expressions can introduce local items.
                args_until = args_until.max(end + 1);
                i += 2;
            } else {
                if i >= args_until && view.is_ident(i - 1, "macro_rules") {
                    local.record(view, i, block)?;
                }
                i = end + 1;
            }
        } else if let Some(end) = disabled_cfg_stmt_end(view, i) {
            i = end + 1;
        } else if i < args_until && !view.punct(i, b'{') {
            i += 1;
        } else if let Some(end) = disabled_item_end(view, i) {
            i = end + 1;
        } else if (view.is_ident(i, "use") && !view.punct(i + 1, b'<'))
            || (view.is_ident(i, "extern") && view.is_ident(i + 1, "crate"))
        {
            let source = if view.is_ident(i, "use") { i + 1 } else { i + 2 };
            let (end, roots) = local.record_import(view, (start, inherited), source)?;
            dependencies |= roots;
            i = end;
        } else {
            if matches!(view.ident(i), Some("mod" | "struct" | "enum" | "trait" | "type" | "union")) {
                let scoped = local.set.root_bit(view.path_ident(i + 1));
                local.bind(view, start, MacroMask { textual: 0, scoped })?;
            }
            if view.punct(i, b'{') {
                if block_has_disabled_inner_cfg(view, i) || disabled_cfg(view, i) {
                    if let Some(close) = view.closing(i) {
                        i = close + 1;
                        continue;
                    }
                }
                let visible = if module_open(view, i) { 0 } else { inherited | local.at(start) };
                blocks.try_push((i, visible, args_until))?;
                args_until = 0;
            } else if view.punct(i, b'}') {
                if let Some((_, _, outer_args_until)) = blocks.pop() {
                    args_until = outer_args_until;
                }
            }
            i += 1;
        }
    }
    Ok(dependencies)
}

fn local_macro_masks(view: &View<'_, '_>) -> Result<LocalMacros, LintError> using alloc: Alloc<'_> {
    macro_masks(view, MacroSet::Evaluated)
}

fn macro_masks(view: &View<'_, '_>, set: MacroSet) -> Result<LocalMacros, LintError> using alloc: Alloc<'_> {
    let mut local = LocalMacros { set, masks: Vec::new(), exported: 0, extern_root_shadows: 0 };
    let mut blocks = Vec::new();
    let mut bindings = collect_macro_bindings(view, &mut local, &mut blocks);
    // Items bind even before their declaration. Revisit dependent imports
    // only if a root they trusted was shadowed somewhere in this unit.
    if let Ok(roots) = bindings {
        if roots != 0 && local.masks.iter().any(|mask| mask.scoped & roots != 0) {
            blocks.clear();
            bindings = collect_macro_bindings(view, &mut local, &mut blocks);
        }
    }
    blocks.free();
    if let Err(error) = bindings {
        local.free();
        return Err(error);
    }
    // A brace saves the inherited mask. Restore it when leaving the block,
    // except for modules explicitly extending textual scope into their parent.
    let mut active = MacroMask::default();
    for at in 0..local.masks.len() {
        if view.punct(at, b'}') {
            if let Some(open) = view.opening(at) {
                if let Some(parent) = local.masks.get(open) {
                    active.scoped = parent.scoped;
                    if !module_open(view, open) || !macro_attr(view, open - 2, "macro_use") {
                        active.textual = parent.textual;
                    }
                }
            }
        }
        if let Some(mask) = local.masks.get_mut(at) {
            active.textual |= mask.textual;
            active.scoped |= mask.scoped;
            *mask = active;
        }
        // A child module inherits textual matchers but has its own imports.
        if module_open(view, at) {
            active.scoped = 0;
        }
    }
    Ok(local)
}

/// Walk unit-wide signatures and expressions without interpreting quoted tokens.
fn code_tokens<'a>(view: &'a View<'_, '_>, local: &'a LocalMacros) -> impl Iterator<Item = usize> + 'a {
    let mut next = 0;
    core::iter::from_fn(move || {
        while next < view.len() {
            let i = next;
            next += 1;
            if view.tok(i)?.in_attr() {
                continue;
            }
            if let Some(end) = quoted_input_end(view, i, local).or_else(|| macro_definition_end(view, i)) {
                next = end + 1;
            } else {
                return Some(i);
            }
        }
        None
    })
}

/// Root is zero. Each inline module starts a fresh namespace at the token
/// after its opening brace. The brace itself records the parent for the pop.
fn module_scopes(v: &View<'_, '_>, scopes: &mut Vec<usize>) -> Result<(), LintError> using alloc: Alloc<'_> {
    scopes.clear();
    scopes.try_reserve(v.len())?;
    let mut module = 0;
    for i in 0..v.len() {
        if v.punct(i, b'}') {
            if let Some(parent) = v.opening(i).filter(|&open| open + 1 == module).and_then(|open| scopes.get(open)) {
                module = *parent;
            }
        }
        scopes.try_push(module)?;
        if module_open(v, i) {
            module = i + 1;
        }
    }
    Ok(())
}

/// Publish only complete edits that fit the fix column.
fn replacement(buf: &mut Vec<u8>, range: Span, pieces: &[&str]) -> Result<Plan, LintError> using alloc: Alloc<'_> {
    Ok(buffered_text(buf, pieces)?.map_or(Plan::None, |text| Plan::ReplaceBuf { range, text }))
}

pub(crate) fn buffered_text(
    buf: &mut Vec<u8>, pieces: &[&str],
) -> Result<Option<crate::Run>, blaze_own::AllocFailure> using alloc: Alloc<'_> {
    let Ok(from) = u32::try_from(buf.len()) else { return Ok(None) };
    let mut to = from;
    for piece in pieces {
        let Ok(len) = u32::try_from(piece.len()) else { return Ok(None) };
        let Some(end) = to.checked_add(len) else { return Ok(None) };
        to = end;
    }
    buf.try_reserve(crate::index(to - from))?;
    for piece in pieces {
        buf.try_extend_from_slice(piece.as_bytes())?;
    }
    Ok(Some(crate::Run { from, to }))
}

pub(crate) fn primitive_integer(name: &str) -> bool {
    matches!(name, "usize" | "isize" | "u8" | "i8" | "u16" | "i16" | "u32" | "i32" |
        "u64" | "i64" | "u128" | "i128")
}

pub(crate) fn edition_unit(
    rules: &RuleSet, view: &View<'_, '_>, cands: &mut Vec<Cand>, fix_buf: &mut Vec<u8>,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    if rules.runs(Rule::AmbiguousPositionalArgs) {
        ambiguous_positional_args::check(view, cands, fix_buf)?;
    }
    if rules.runs(Rule::UncheckedIntArith) {
        unchecked_int_arith::check(view, cands)?;
    }
    Ok(())
}

pub(crate) use legacy_container_wrapper::Locals as WrapperLocals;

/// Dispatches the Blaze edition rules during the normal item walk.
pub(crate) fn edition_token(
    rules: &RuleSet,
    view: &View<'_, '_>,
    cands: &mut Vec<Cand>,
    fix_buf: &mut Vec<u8>,
    i: usize,
    in_use: bool,
    wrappers: &WrapperLocals,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    let Some(tok) = view.tok(i) else { return Ok(()) };
    if tok.in_attr() {
        return Ok(());
    }
    if rules.runs(Rule::LegacyEffectAttr) && (tok.k == K::P(b'#') || tok.word() == W_FN) {
        legacy_effect_attr::check_at(view, cands, fix_buf, i)?;
    }
    if rules.runs(Rule::ReversedSyntaxSugar) {
        reversed_syntax_sugar::check_at(view, cands, i)?;
    }
    if matches!(tok.k, K::Ident | K::Raw) {
        if rules.runs(Rule::GlobImport) && view.is_ident(i, "use") {
            glob_import::check_at(view, cands, i)?;
        }
        if rules.runs(Rule::LegacyContainerWrapper) {
            legacy_container_wrapper::check_at(view, cands, i, in_use, wrappers)?;
        }
    }
    let mut refused = None;
    let mut sink = Sink { refused: &mut refused, cands, template: Template::BlazeEditionProcMacro, alloc };
    if tok.k == K::P(b'#') && rules.runs(Rule::BlazeEditionProcMacro) && !view.macro_policy_at(rules, i) {
        blaze_edition_proc_macro::check_at(view, &mut sink, i);
    }
    match view.path_ident(i) {
        Some("mem") if rules.runs(Rule::BlazeEditionForget) => {
            sink.template = Template::BlazeEditionForget;
            blaze_edition_forget::check_at(view, &mut sink, i, in_use);
        }
        Some("proc_macro") if rules.runs(Rule::BlazeEditionProcMacro) => {
            blaze_edition_proc_macro::check_at(view, &mut sink, i);
        }
        Some("macro_rules") if rules.runs(Rule::BlazeEditionMacroRules) && !view.macro_policy_at(rules, i) => {
            sink.template = Template::BlazeEditionMacroRules;
            blaze_edition_macro_rules::check_at(view, &mut sink, i);
        }
        Some("impl") if tok.k == K::Ident => {
            if let Some(trait_name) = implemented_trait(view, i) {
                if rules.runs(Rule::BlazeEditionDerefImpl) {
                    sink.template = Template::BlazeEditionDerefImpl;
                    blaze_edition_deref_impl::check_at(view, &mut sink, i, trait_name);
                }
                if rules.runs(Rule::BlazeEditionManualFuture) {
                    sink.template = Template::BlazeEditionManualFuture;
                    blaze_edition_manual_future::check_impl(view, &mut sink, i, trait_name);
                }
            }
        }
        Some("Pin" | "fn") if rules.runs(Rule::BlazeEditionManualFuture) => {
            sink.template = Template::BlazeEditionManualFuture;
            blaze_edition_manual_future::check_at(view, &mut sink, i);
        }
        Some("struct") if tok.k == K::Ident && rules.runs(Rule::RedundantAutoDerive) => {
            crate::redundant_auto_derive::check_at(view, cands, fix_buf, i)?;
        }
        Some(_) | None => {}
    }
    refused.map_or(Ok(()), |why| Err(LintError::Refused(why)))
}

/// Returns the final trait segment in a trait impl header. An inherent impl, a bound in its
/// generic parameters, or a return-position `impl Trait` has no trait segment followed by `for`.
fn implemented_trait(view: &View<'_, '_>, start: usize) -> Option<usize> {
    let mut at = start + 1;
    if view.punct(at, b'<') {
        at = scope_track::matching_angle_close(view, at)? + 1;
    }
    if view.is_ident(at, "const") {
        at += 1;
    }
    if view.punct(at, b'!') {
        at += 1;
    }
    let (name, end) = path_end(view, at)?;
    view.is_ident(end, "for").then_some(name)
}

/// Returns the last segment and first token past an identifier path, including generic arguments.
pub(crate) fn path_end(view: &View<'_, '_>, mut at: usize) -> Option<(usize, usize)> {
    if view.colons(at) {
        at += 2;
    }
    // Bounded: each turn consumes a segment and any arguments following it.
    loop {
        view.path_ident(at)?;
        let name = at;
        at += 1;
        if view.colons(at) && view.punct(at + 2, b'<') {
            at += 2;
        }
        if view.punct(at, b'<') {
            at = scope_track::matching_angle_close(view, at)? + 1;
        }
        if !view.colons(at) {
            return Some((name, at));
        }
        at += 2;
    }
}

const STREAM_TEMPLATES: [Template; 44] = [
    Template::QueryOption,
    Template::RawKeyBytes,
    Template::FreestandingBound,
    Template::SequentialFloatAccum,
    Template::AssertInsteadOfRefinement,
    Template::RawThreadMath,
    Template::BranchDivergentInnerLoop,
    Template::DynDispatchInHotLoop,
    Template::AosHotTraversal,
    Template::VerifiedByConstruction,
    Template::ManualWireCodec,
    Template::ManualStateMachine,
    Template::ManualCapThreading,
    Template::NonLinearTransfer,
    Template::ManualAnyAllFind,
    Template::ManualMapFilterPush,
    Template::ManualFoldReduce,
    Template::TempVecBetweenLoops,
    Template::ImpureCombinatorCapture,
    Template::ManualOptionResultCombinator,
    Template::PreferExpectOverAllow,
    Template::DuplicateContainer,
    Template::ChainedStrMatch,
    Template::FailOpenBudgetBreak,
    Template::BoolStateAcrossTry,
    Template::LossyIoInDigest,
    Template::NestedLinearScan,
    Template::UncheckedAlignRound,
    Template::BrandedAllocNew,
    Template::UncheckedSliceCopyCast,
    Template::UncheckedSymbolUnderscoreStrip,
    Template::TransmuteLifetimeExtend,
    Template::UncheckedNanPartialCmpSort,
    Template::UnboundedWithCapacity,
    Template::Stage0UnsupportedStd,
    Template::UnorderedMapIterInCodegen,
    Template::UnwrapExpectInProd,
    Template::UncheckedIndexInProd,
    Template::ForbidUnsafeByDefault,
    Template::ProcMacroFnLike,
    Template::NoMacrosInBlazeEdition,
    Template::IgnoredFallibleResult,
    Template::UnusedNonUnitReturn,
    Template::LegacyVecInBlazeEdition,
];

pub(crate) const STREAM_MASK: RuleMask = {
    let mut mask = RuleMask::EMPTY;
    let mut i = 0;
    while i < STREAM_TEMPLATES.len() {
        let bit = STREAM_TEMPLATES[i].rule().bit();
        assert!(mask.intersect(bit).is_empty(), "a streaming rule has exactly one bucket");
        mask = mask.union(bit);
        i += 1;
    }
    mask
};

/// Retains the rules' emission order while their token events interleave.
pub(crate) struct StreamFindings {
    refused: Option<blaze_own::AllocFailure>,
    by_rule: [Vec<Cand>; STREAM_TEMPLATES.len()],
}

impl StreamFindings {
    fn new() -> Self {
        Self { refused: None, by_rule: [const { Vec::new() }; STREAM_TEMPLATES.len()] }
    }

    #[inline]
    pub(crate) fn sink<'a, const ID: u16>(&mut self, alloc: Alloc<'a>) -> Sink<'_, 'a> {
        // Resolve the bucket at compile time. An unregistered template fails
        // at its call site. The array and lookup share the same length.
        let (bucket, template) = const {
            let mut rest: &[Template] = &STREAM_TEMPLATES;
            loop {
                let [head, tail @ ..] = rest else { panic!("unregistered streaming template") };
                if head.id() == ID {
                    break (STREAM_TEMPLATES.len() - rest.len(), *head);
                }
                rest = tail;
            }
        };
        Sink { refused: &mut self.refused, cands: &mut self.by_rule[bucket], alloc, template }
    }

    fn finish(self, cands: &mut Vec<Cand>) -> Result<(), LintError> using alloc: Alloc<'_> {
        let mut result = self.refused.map_or(Ok(()), Err);
        for findings in self.by_rule {
            if result.is_ok() {
                result = cands.try_extend_from_slice(&findings);
            }
            findings.free();
        }
        result.map_err(LintError::Refused)
    }
}

pub(crate) struct Stream<'u> {
    saw: u64,
    findings: StreamFindings,
    query: query_option::Stream,
    keys: raw_key_bytes::Stream,
    waits: freestanding_bound::Stream,
    float_accum: sequential_float_accum::Stream<'u>,
    thread_math: raw_thread_math::Stream,
    branches: branch_divergent_inner_loop::Stream,
    dynamic: dyn_dispatch_in_hot_loop::Stream<'u>,
    aos: aos_hot_traversal::Stream<'u>,
    verification: verified_by_construction::Stream,
    capabilities: manual_cap_threading::Stream,
    functional: func_scan::Stream<'u>,
    pub(crate) symbols: unchecked_symbol_underscore_strip::Context<'u>,
    transmutes: transmute_lifetime_extend::Stream<'u>,
    scans: Option<nested_linear_scan::Stream<'u>>,
    macro_skip_until: usize,
    local_macros: Option<LocalMacros>,
    pub(crate) quoted_until: usize,
    state_skip_until: usize,
    attr_skip_until: usize,
}

// Keep quoting consistent when any of these checks runs alone.
const QUOTE_READERS: RuleMask = RuleSet::BLAZE_EDITION_ONLY_MASK
    .union(func_scan::RULES)
    .union(Rule::Stops.bit())
    .union(Rule::ChainedStrMatch.bit())
    .union(Rule::ProcMacroDef.bit())
    .union(Rule::ProcMacroFnLike.bit())
    .union(Rule::DiscardedError.bit())
    .union(Rule::SilentStoreErrorDrop.bit())
    .union(Rule::LossyMapErr.bit())
    .union(Rule::SwallowedErrorCause.bit());

impl<'u> Stream<'u> {
    pub(crate) const fn enabled(rules: &RuleSet) -> bool {
        rules.runs_any(STREAM_MASK.union(QUOTE_READERS))
    }

    pub(crate) fn new(saw: u64) -> Self using alloc: Alloc<'_> {
        Self {
            saw,
            findings: StreamFindings::new(),
            query: query_option::Stream::new(),
            keys: raw_key_bytes::Stream::new(),
            waits: freestanding_bound::Stream::new(),
            float_accum: sequential_float_accum::Stream::new(),
            thread_math: raw_thread_math::Stream::new(),
            branches: branch_divergent_inner_loop::Stream::new(),
            dynamic: dyn_dispatch_in_hot_loop::Stream::new(),
            aos: aos_hot_traversal::Stream::new(),
            verification: verified_by_construction::Stream::new(),
            capabilities: manual_cap_threading::Stream::new(),
            functional: func_scan::Stream::new(),
            symbols: unchecked_symbol_underscore_strip::Context::new(),
            transmutes: transmute_lifetime_extend::Stream::new(),
            scans: None,
            macro_skip_until: 0,
            local_macros: None,
            quoted_until: 0,
            state_skip_until: 0,
            attr_skip_until: 0,
        }
    }

    pub(crate) fn token(&mut self, rules: &RuleSet, view: &View<'u, '_>, cands: &mut Vec<Cand>, i: usize, in_use: bool) -> Result<(), LintError>
    using alloc: Alloc<'_> {
        let Some(tok) = view.tok(i) else { return Ok(()) };
        let word = tok.word();
        if (view.scope.query || self.saw & SAW_QUERY != 0) && rules.runs(Rule::QueryOption) {
            self.query.token(view, &mut self.findings.sink::<{ Template::QueryOption.id() }>(alloc), cands, i);
        }
        if self.saw & SAW_DIGEST != 0 && rules.runs(Rule::RawKeyBytes) {
            self.keys.token(view, &mut self.findings.sink::<{ Template::RawKeyBytes.id() }>(alloc), i);
        }
        if self.saw & (SAW_DURATION | SAW_ROOT_CTOR) != 0 && rules.runs(Rule::FreestandingBound) {
            self.waits.token(view, &mut self.findings.sink::<{ Template::FreestandingBound.id() }>(alloc), i);
        }
        if rules.runs(Rule::SequentialFloatAccum) {
            self.float_accum.token(view, &mut self.findings.sink::<{ Template::SequentialFloatAccum.id() }>(alloc), i);
        }
        if tok.k == K::Ident && word == W_FN && rules.runs(Rule::AssertInsteadOfRefinement) {
            assert_instead_of_refinement::check_at(view, &mut self.findings.sink::<{ Template::AssertInsteadOfRefinement.id() }>(alloc), i);
        }
        if i >= self.macro_skip_until {
            if let Some(end) = macro_input_end(view, i).or_else(|| macro_definition_end(view, i)) {
                self.macro_skip_until = end + 1;
            }
        }
        // These migrations only inspect source outside all macro inputs.
        if i >= self.macro_skip_until && !tok.in_attr() && tok.k == K::Ident {
            if rules.runs(Rule::AsyncAwaitInEdition) {
                async_await_in_edition::check_at(view, cands, i)?;
            }
            if rules.runs(Rule::LegacyProofSyntax) {
                legacy_proof_syntax::check_at(view, cands, i)?;
            }
            if rules.runs(Rule::AdHocConstOrSafePrefix) {
                ad_hoc_const_or_safe_prefix::check_at(view, cands, i)?;
            }
        }
        if i >= self.macro_skip_until && tok.k == K::Ident && word == W_FN
            && !tok.in_attr() && !tok.after_dot() && !tok.after_colons()
        {
            if rules.runs(Rule::UnboundedWithCapacity) && view.scope.statics & crate::allowed::ALLOW_CAPACITY == 0 {
                unbounded_with_capacity::check_fn(view, &mut self.findings.sink::<{ Template::UnboundedWithCapacity.id() }>(alloc), i);
            }
            if rules.runs(Rule::UnorderedMapIterInCodegen) && view.scope.statics & crate::allowed::ALLOW_UNORDERED == 0 {
                unordered_map_iter_in_codegen::check_fn(
                    view, &mut self.findings.sink::<{ Template::UnorderedMapIterInCodegen.id() }>(alloc), i,
                );
            }
            if rules.runs(Rule::UncheckedSliceCopyCast) {
                unchecked_slice_copy_cast::check_fn(view, &mut self.findings.sink::<{ Template::UncheckedSliceCopyCast.id() }>(alloc), i);
            }
            if rules.runs(Rule::FailOpenBudgetBreak) {
                fail_open_budget_break::check_fn(view, &mut self.findings.sink::<{ Template::FailOpenBudgetBreak.id() }>(alloc), i)?;
            }
            if rules.runs(Rule::BoolStateAcrossTry) {
                bool_state_across_try::check_fn(view, &mut self.findings.sink::<{ Template::BoolStateAcrossTry.id() }>(alloc), i);
            }
            if rules.runs(Rule::LossyIoInDigest) {
                lossy_io_in_digest::check_fn(view, &mut self.findings.sink::<{ Template::LossyIoInDigest.id() }>(alloc), i);
            }
        }
        let stage0 = rules.runs(Rule::Stage0UnsupportedStd) && view.scope.statics & crate::allowed::ALLOW_STAGE0 == 0;
        let safety = view.scope.blaze_edition && rules.runs_any(RuleSet::SAFETY_MASK);
        let ignored = rules.runs(Rule::IgnoredFallibleResult);
        if i >= self.quoted_until && !tok.in_attr() {
            if (tok.k == K::P(b'#') || view.is_ident(i, "macro_rules")) && view.macro_policy_at(rules, i) {
                if tok.k == K::P(b'#') {
                    blaze_edition_proc_macro::check_at(view, &mut self.findings.sink::<{ Template::NoMacrosInBlazeEdition.id() }>(alloc), i);
                } else {
                    blaze_edition_macro_rules::check_at(view, &mut self.findings.sink::<{ Template::NoMacrosInBlazeEdition.id() }>(alloc), i);
                }
            } else if tok.k == K::P(b'#') && rules.runs(Rule::ProcMacroFnLike)
                && !rules.macro_policy(view.scope.blaze_edition)
                && !(view.scope.blaze_edition && rules.runs(Rule::BlazeEditionProcMacro))
                && view.punct(i + 1, b'[') && view.is_ident(i + 2, "proc_macro") && view.punct(i + 3, b']')
                && !view.safety_allowed(i, Rule::ProcMacroFnLike)
            {
                self.findings.sink::<{ Template::ProcMacroFnLike.id() }>(alloc).report(view.span(i, i + 3), 0);
            }
            if safety && i >= self.macro_skip_until && tok.k == K::P(b';') && rules.runs(Rule::UnusedNonUnitReturn)
                && BlazeEdition::LATEST.is_blaze_safe_by_default()
            {
                if let Some(start) = unused_non_unit_return::statement(view, i) {
                    if !view.safety_allowed(start, Rule::UnusedNonUnitReturn) {
                        self.findings.sink::<{ Template::UnusedNonUnitReturn.id() }>(alloc).report(view.span(start, i - 1), 0);
                    }
                }
            }
        }
        if i >= self.quoted_until && !tok.in_attr() && (stage0 || ignored || rules.runs_any(QUOTE_READERS)) {
            let quoted = if tok.k == K::P(b'!') {
                LocalMacros::ensure(&mut self.local_macros, view, MacroSet::Evaluated)?;
                self.local_macros.as_ref().and_then(|local| quoted_input_end(view, i, local))
            } else {
                None
            };
            if let Some(end) = quoted {
                self.quoted_until = end + 1;
            } else if let Some(end) = macro_definition_end(view, i) {
                if view.macro_policy_at(rules, i) {
                    self.findings.sink::<{ Template::NoMacrosInBlazeEdition.id() }>(alloc).report(view.span(i, i + 1), 0);
                }
                self.quoted_until = end + 1;
            } else if stage0 && (tok.after_dot() || tok.after_colons() || view.after_pipe(i)) && stage0_unsupported_std::is_call(view, i) {
                self.findings.sink::<{ Template::Stage0UnsupportedStd.id() }>(alloc).report(view.span(i, i), 0);
            }
            if ignored && i >= self.quoted_until && word == crate::sequences::W_LET && tok.k == K::Ident
                && !view.safety_allowed(i, Rule::IgnoredFallibleResult) && ignored_fallible_result::check_at(view, i)
            {
                self.findings.sink::<{ Template::IgnoredFallibleResult.id() }>(alloc).report(view.span(i, i + 1), 0);
            }
            if safety && i >= self.quoted_until {
                if word == W_AS && tok.k == K::Ident && rules.runs(Rule::BlazeEditionAsCast)
                    && BlazeEdition::LATEST.is_blaze_safe_by_default() && !view.safety_allowed(i, Rule::BlazeEditionAsCast)
                {
                    let mut sink = Sink { refused: &mut self.findings.refused, cands, template: Template::BlazeEditionAsCast, alloc };
                    blaze_edition_as_cast::check_at(view, &mut sink, i, in_use);
                }
                if word == W_UNSAFE && BlazeEdition::LATEST.forbids_unsafe_by_default()
                    && rules.runs(Rule::ForbidUnsafeByDefault) && forbid_unsafe_by_default::is_site(view, i)
                    && !view.safety_allowed(i, Rule::ForbidUnsafeByDefault)
                {
                    self.findings.sink::<{ Template::ForbidUnsafeByDefault.id() }>(alloc).report(view.span(i, i), 0);
                }
                if BlazeEdition::LATEST.denies_prod_panics() {
                    if rules.runs(Rule::UnwrapExpectInProd)
                        && unwrap_expect_in_prod::is_call(view, i) && !view.safety_allowed(i, Rule::UnwrapExpectInProd)
                    {
                        self.findings.sink::<{ Template::UnwrapExpectInProd.id() }>(alloc).report(view.span(i, i), 0);
                    }
                    if tok.k == K::P(b'[') && rules.runs(Rule::UncheckedIndexInProd)
                        && !view.safety_allowed(i, Rule::UncheckedIndexInProd)
                    {
                        unchecked_index_in_prod::check_at(view, &mut self.findings.sink::<{ Template::UncheckedIndexInProd.id() }>(alloc), i);
                    }
                }
            }
        }
        if i >= self.macro_skip_until && tok.k == K::P(b'&') && rules.runs(Rule::UncheckedAlignRound) {
            unchecked_align_round::check_at(view, &mut self.findings.sink::<{ Template::UncheckedAlignRound.id() }>(alloc), i);
        }
        if i >= self.macro_skip_until && i >= self.attr_skip_until
            && matches!(tok.k, K::Ident | K::Raw) && !tok.in_attr() && !tok.after_dot()
            && view.scope.statics & crate::allowed::BLAZE_OWN == 0
            && rules.runs(Rule::BrandedAllocNew) && view.path_ident(i) == Some("BrandedAlloc")
        {
            branded_alloc_new::check_at(view, &mut self.findings.sink::<{ Template::BrandedAllocNew.id() }>(alloc), i);
        }
        if i >= self.macro_skip_until && rules.runs(Rule::UncheckedSymbolUnderscoreStrip)
            && view.scope.statics & crate::allowed::ALLOW_SYMBOL_STRIP == 0 && !tok.in_attr()
        {
            self.symbols.observe(view, i);
            if (tok.after_dot() || tok.after_colons() || view.after_pipe(i)) && i >= self.attr_skip_until
                && matches!(view.path_ident(i), Some("strip_prefix" | "trim_start_matches"))
            {
                self.symbols.check_at(
                    view, &mut self.findings.sink::<{ Template::UncheckedSymbolUnderscoreStrip.id() }>(alloc), i,
                );
            }
        }
        if i >= self.macro_skip_until && rules.runs(Rule::TransmuteLifetimeExtend)
            && view.scope.statics & crate::allowed::ALLOW_TRANSMUTE == 0
            && self.transmutes.candidate(view, i)
        {
            self.transmutes.check_at(
                view, &mut self.findings.sink::<{ Template::TransmuteLifetimeExtend.id() }>(alloc), i,
            );
        }
        if i >= self.macro_skip_until && i >= self.attr_skip_until && (tok.after_dot() || view.after_pipe(i)) && !tok.in_attr()
            && rules.runs(Rule::UncheckedNanPartialCmpSort)
            && view.scope.statics & crate::allowed::ALLOW_PARTIAL_SORT == 0
            && matches!(view.path_ident(i), Some("sort_by" | "sort_unstable_by"))
        {
            unchecked_nan_partial_cmp_sort::check_at(
                view, &mut self.findings.sink::<{ Template::UncheckedNanPartialCmpSort.id() }>(alloc), i,
            );
        }
        if i >= self.macro_skip_until && rules.runs(Rule::NestedLinearScan) {
            self.scans.get_or_insert_with(nested_linear_scan::Stream::new).token(view, i);
        }
        if rules.runs(Rule::RawThreadMath) {
            self.thread_math.token(view, &mut self.findings.sink::<{ Template::RawThreadMath.id() }>(alloc), i);
        }
        if rules.runs(Rule::BranchDivergentInnerLoop) {
            self.branches.token(view, &mut self.findings.sink::<{ Template::BranchDivergentInnerLoop.id() }>(alloc), i);
        }
        if rules.runs(Rule::DynDispatchInHotLoop) {
            self.dynamic.token(view, &mut self.findings.sink::<{ Template::DynDispatchInHotLoop.id() }>(alloc), i);
        }
        if rules.runs(Rule::AosHotTraversal) {
            self.aos.token(view, &mut self.findings.sink::<{ Template::AosHotTraversal.id() }>(alloc), i);
        }
        if rules.runs(Rule::VerifiedByConstruction) {
            self.verification.token(view, &mut self.findings.sink::<{ Template::VerifiedByConstruction.id() }>(alloc), i);
        }
        // The lexer marks every name after `as`. Only imports introduce an alias there.
        if matches!(tok.k, K::Ident | K::Raw) && !tok.after_dot()
            && (!tok.is_decl_name() || (!in_use && i > 0 && view.is_ident(i - 1, "as")))
        {
            // The edition diagnostic owns matching uses when both rules run.
            if safety && rules.runs(Rule::LegacyVecInBlazeEdition) && BlazeEdition::LATEST.is_blaze_safe_by_default()
                && i >= self.quoted_until && !tok.in_attr()
                && view.scope.statics & crate::allowed::BLAZE_OWN == 0
                && legacy_vec_in_blaze_edition::is_site(view, i, in_use)
                && !view.safety_allowed(i, Rule::LegacyVecInBlazeEdition)
            {
                // The wrapper rule provides a migration for this exact path. Keep
                // the edition diagnostic when that migration rule is suppressed.
                if !rules.runs(Rule::LegacyContainerWrapper) || !legacy_container_wrapper::owns_vec(view, i) {
                    self.findings.sink::<{ Template::LegacyVecInBlazeEdition.id() }>(alloc).report(view.span(i, i), 0);
                }
            } else if rules.runs(Rule::DuplicateContainer) {
                duplicate_container::check_at(view, &mut self.findings.sink::<{ Template::DuplicateContainer.id() }>(alloc), i);
            }
        }
        if i >= self.quoted_until && !tok.in_attr() && tok.k == K::Ident && word == W_IF
            && rules.runs(Rule::ChainedStrMatch)
        {
            chained_str_match::check_at(view, &mut self.findings.sink::<{ Template::ChainedStrMatch.id() }>(alloc), i);
        }
        if tok.k == K::Ident {
            if rules.runs(Rule::ManualWireCodec) && view.colons(i + 1) {
                manual_wire_codec::check_at(view, &mut self.findings.sink::<{ Template::ManualWireCodec.id() }>(alloc), i);
            }
            if matches!(word, W_ENUM | W_MATCH) && rules.runs(Rule::ManualStateMachine) {
                manual_state_machine::check_at(view, &mut self.findings.sink::<{ Template::ManualStateMachine.id() }>(alloc), i, &mut self.state_skip_until);
            }
            if word == W_STRUCT && rules.runs(Rule::NonLinearTransfer) {
                non_linear_transfer::check_at(view, &mut self.findings.sink::<{ Template::NonLinearTransfer.id() }>(alloc), i);
            }
        }
        if view.scope.sans_io && rules.runs(Rule::ManualCapThreading) {
            self.capabilities.token(view, &mut self.findings.sink::<{ Template::ManualCapThreading.id() }>(alloc), i);
        }
        if i >= self.quoted_until {
            self.functional.token(view, i, rules, &mut self.findings, alloc);
        }
        if tok.k == K::P(b'#') && view.saw_allow_attr && rules.runs(Rule::PreferExpectOverAllow)
            && !view.marked(inherited_safety(Rule::PreferExpectOverAllow.bit()))
        {
            prefer_expect_over_allow::check_at(view, &mut self.findings.sink::<{ Template::PreferExpectOverAllow.id() }>(alloc), i, &mut self.attr_skip_until);
        }
        self.findings.refused.map_or(Ok(()), |why| Err(LintError::Refused(why)))
    }

    pub(crate) fn finish(mut self, cands: &mut Vec<Cand>) -> Result<(), LintError> using alloc: Alloc<'_> {
        if let Some(local) = self.local_macros {
            local.free();
        }
        self.float_accum.finish(alloc);
        self.thread_math.finish(alloc);
        self.branches.finish(alloc);
        self.dynamic.finish(alloc);
        self.aos.finish(alloc);
        self.verification.finish(alloc);
        self.capabilities.finish(alloc);
        self.symbols.finish(alloc);
        self.transmutes.finish(alloc);
        if let Some(scans) = self.scans {
            scans.finish(&mut self.findings.sink::<{ Template::NestedLinearScan.id() }>(alloc));
        }
        self.findings.finish(cands)
    }
}

/// True when the `fn` at `fn_idx` carries an outer attribute matching `#[gpu::<name>]`
/// (or `#[blaze::gpu::<name>]`, with optional `(...)` arguments) for any `name` in `attr_names`.
pub(crate) fn fn_has_gpu_attr(view: &View<'_, '_>, fn_idx: usize, attr_names: &[&str]) -> bool {
    any_item_attr(view, fn_idx, |head, close| attr_is_gpu(view, head, close, attr_names))
}

fn attr_is_gpu(view: &View<'_, '_>, mut k: usize, close: usize, attr_names: &[&str]) -> bool {
    if k + 2 < close && view.is_ident(k, "blaze") && view.colons(k + 1) {
        k += 3;
    }
    if k + 3 < close
        && view.is_ident(k, "gpu")
        && view.colons(k + 1)
        && view.ident(k + 3).is_some_and(|name| attr_names.contains(&name))
    {
        let after = k + 4;
        return after == close || view.punct(after, b'(');
    }
    false
}

/// For a `fn <name>` declaration at `fn_idx` with a body, returns
/// `(params_open, params_close, body_open, body_close)`. Returns `None` for function pointer types
/// (`fn(u32)`), trait/extern declarations ending in `;`, or malformed tokens.
pub(crate) fn find_fn_parts(view: &View<'_, '_>, fn_idx: usize) -> Option<(usize, usize, usize, usize)> {
    if view.path_ident(fn_idx + 1).is_none() {
        return None;
    }
    let (params_open, params_close) = parameter_list(view, fn_idx + 2)?;
    let body = item_terminator(view, params_close + 1, true)?;
    Some((params_open, params_close, body, view.closing(body)?))
}

/// Declaration names exclude path keywords even when escaped. Only `r#`
/// escapes a keyword. The token stream also gives `k#` the raw token kind.
pub(crate) fn decl_ident<'u>(view: &View<'u, '_>, at: usize) -> Option<&'u str> {
    let name = view.path_ident(at)?;
    if matches!(name, "" | "_" | "crate" | "self" | "Self" | "super") {
        return None;
    }
    if view.kind(at) == Some(K::Raw) {
        return view.str_at(at).strip_prefix("r#");
    }
    SyntaxKind::from_keyword(name, Edition::Edition2024).is_none().then_some(name)
}

/// Mirror Parser::is_fn_after_modifiers, then require a named declaration
/// with balanced parameters to exclude function pointer types.
fn modified_fn(view: &View<'_, '_>, modifier: usize) -> Option<usize> {
    let mut at = modifier + 1;
    // A second copy of the initiating modifier starts a new probe. Each
    // token can therefore be visited once per initiating keyword.
    while at < view.len() {
        let word = view.ident(at)?;
        if view.is_ident(modifier, word) {
            return None;
        }
        if word == "fn" {
            decl_ident(view, at + 1)?;
            parameter_list(view, at + 2)?;
            return Some(at);
        }
        if word == "extern" {
            at += 1;
            if view.kind(at) == Some(K::Lit) {
                let abi = view.str_at(at);
                if abi.starts_with('b') {
                    return None;
                }
                fmt_idiom::string_or_bytes_content(abi)?;
                at += 1;
            }
        } else if crate::engine::is_fn_modifier(word) {
            at += 1;
        } else {
            return None;
        }
    }
    None
}

fn parameter_list(view: &View<'_, '_>, mut cur: usize) -> Option<(usize, usize)> {
    if view.punct(cur, b'<') {
        cur = scope_track::matching_angle_close(view, cur)? + 1;
    }
    if !view.punct(cur, b'(') {
        return None;
    }
    Some((cur, view.closing(cur)?))
}

/// Malformed runs of item or loop keywords can restart discovery at every
/// token. Charge one step per outer token, including an entire delimited
/// group. Never use a partial header as evidence of a body.
const MAX_HEADER_STEPS: usize = 4096;

/// Shared by the engine, complexity analysis and duplicate detection. A
/// contextual keyword after `->` or `::` can name the return type instead.
pub(crate) fn signature_group(function: bool, prev: &str, type_name: bool) -> bool {
    prev == "/"
        || !type_name && (matches!(prev, "const" | "comptime") || function && prev == "using")
}

/// First body brace or declaration semicolon. Discovery and nested-item
/// skipping must agree even when a type or a capability list contains braces.
pub(crate) fn item_terminator(view: &View<'_, '_>, mut j: usize, function: bool) -> Option<usize> {
    let mut predicate = false;
    while j < view.len() {
        // A bare comparison in an unparenthesized contract is not a generic.
        if function && matches!(view.ident(j), Some("requires" | "ensures")) {
            predicate = true;
        }
        // Function pointers and impl Trait can occur in a header, but
        // `impl<` starts a fresh item even after a predicate comma.
        let type_position = j > 0 && (matches!(view.kind(j - 1), Some(K::P(b'<' | b',' | b'=' | b':' | b'&')))
            || view.kind(j - 1) == Some(K::Life) || matches!(view.ident(j - 1), Some("mut" | "const" | "uniq"))
            || (j >= 2 && view.pair(j - 2, b'-', b'>')));
        if matches!(view.ident(j), Some("trait" | "struct" | "enum" | "mod" | "static" | "pub" | "macro"))
            || (view.is_ident(j, "impl") && (!type_position || view.punct(j + 1, b'<')))
            || (view.is_ident(j, "use") && !view.punct(j + 1, b'<'))
            || (view.is_ident(j, "type") && !type_position && decl_ident(view, j + 1).is_some())
            || (matches!(view.ident(j), Some("fn" | "law" | "quotient" | "machine" | "union"))
                && decl_ident(view, j + 1).is_some())
            || (view.is_ident(j, "const") && decl_ident(view, j + 1).is_some()
                && view.punct(j + 2, b':') && !view.colons(j + 2))
        {
            return None;
        }
        if view.punct(j, b'(') || view.punct(j, b'[') {
            j = view.closing(j)?;
        } else if view.punct(j, b'<') && (!predicate || (j >= 2 && view.colons(j - 2))) {
            // The index already groups effect rows and braced const defaults.
            j = scope_track::matching_angle_close(view, j)?;
        } else if !predicate && view.punct(j, b'>') && !view.after_pipe(j + 1)
            && !(j > 0 && (view.pair(j - 1, b'-', b'>') || view.pair(j - 1, b'=', b'>')))
        {
            // A nested impl probe must stop at its parent's closing angle.
            return None;
        } else if matches!(view.kind(j), Some(K::P(b')' | b']' | b'}') | K::Hole)) {
            return None;
        } else if view.punct(j, b';') {
            return Some(j);
        } else if view.punct(j, b'{') {
            let close = view.closing(j)?;
            let next = view.str_at(close + 1);
            let record_return = function && j >= 2 && view.pair(j - 2, b'-', b'>')
                && matches!(next, "{" | "where" | "/" | "using" | "requires" | "ensures" | ";");
            let type_name = j >= 3 && (view.colons(j - 3) || view.pair(j - 3, b'-', b'>'));
            let group = j > 0 && signature_group(function, view.str_at(j - 1), type_name);
            let type_macro = j >= 2 && view.punct(j - 1, b'!') && view.path_ident(j - 2).is_some();
            // An effect list precedes the body, predicates or a trait terminator.
            // In a diverging signature the brace after the never type is the body.
            let legacy_row = j >= 2 && !type_name && view.punct(j - 1, b'!')
                && matches!(next, "," | "+" | "{" | ";" | "where" | "using" | "requires" | "ensures");
            if !record_return && !group && !type_macro && !legacy_row {
                return Some(j);
            }
            j = close;
        }
        j += 1;
    }
    None
}

/// Skip cast targets whose braces or final `>` or `!` could be read as expression syntax.
fn cast_target_close(view: &View<'_, '_>, at: usize) -> Option<usize> {
    if !view.is_ident(at, "as") {
        return None;
    }
    let mut ty = at + 1;
    let mut in_dyn = false;
    // Each turn consumes a prefix, a callable signature or a complete bound.
    loop {
        if view.punct(ty, b'&') {
            ty += 1 + usize::from(view.kind(ty + 1) == Some(K::Life));
            // Both modifiers remain path names before `<` or `::`. In type
            // position, each `&` in `&&T` starts a reference.
            let modifier = matches!(view.ident(ty), Some("uniq" | "out")) && {
                let next = ty + 1;
                decl_ident(view, next).is_some()
                    // Only at_out_type extends TYPE_FIRST with structural records.
                    || (view.is_ident(ty, "out") && view.punct(next, b'{'))
                    || matches!(view.ident(next), Some(
                        "_" | "self" | "Self" | "super" | "crate" | "fn" | "type"
                        | "unsafe" | "extern" | "for" | "impl" | "dyn"
                    ))
                    || matches!(view.kind(next), Some(K::P(b'(' | b'[' | b'*' | b'&')))
            };
            ty += usize::from(view.is_ident(ty, "mut") || modifier);
            continue;
        }
        if view.punct(ty, b'*') && matches!(view.ident(ty + 1), Some("const" | "mut")) {
            ty += 2;
            continue;
        }
        if view.punct(ty, b'{') {
            return view.closing(ty);
        }
        if view.is_ident(ty, "dyn") {
            in_dyn = true;
            ty += 1;
        }
        if view.is_ident(ty, "for") {
            ty = scope_track::matching_angle_close(view, ty + 1)? + 1;
        }
        ty += usize::from(view.is_ident(ty, "unsafe"));
        if view.is_ident(ty, "extern") {
            ty += 1 + usize::from(view.kind(ty + 1) == Some(K::Lit));
        }
        let end = if view.is_ident(ty, "fn") {
            let (_, params) = parameter_list(view, ty + 1)?;
            params + 1
        } else if view.punct(ty, b'(') {
            view.closing(ty)? + 1
        } else if view.punct(ty, b'!') || (in_dyn && view.kind(ty) == Some(K::Life)) {
            ty + 1
        } else {
            if view.punct(ty, b'<') {
                let close = scope_track::matching_angle_close(view, ty)?;
                if !view.colons(close + 1) {
                    return None;
                }
                ty = close + 3;
            }
            let (_, path) = path_end(view, ty)?;
            if view.punct(path, b'(') { view.closing(path)? + 1 } else { path }
        };
        if view.punct(end - 1, b')') && view.pair(end, b'-', b'>') {
            ty = end + 2;
        } else if in_dyn && view.punct(end, b'+') {
            ty = end + 1;
        } else {
            return (view.punct(end - 1, b'>') || view.punct(end - 1, b'!')).then_some(end - 1);
        }
    }
}

fn expects_block_operand(view: &View<'_, '_>, prev: usize) -> bool {
    matches!(view.str_at(prev),
        "=" | "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<" | "!"
        | "in" | "let" | "return" | "break" | "yield" | "if" | "while" | "for"
        | "match" | "move" | "async" | "unsafe" | "const" | "mut" | "else" | "comptime"
    )
}

/// Find the body of a loop, conditional or match, skipping grouped operands.
pub(crate) fn find_loop_body_open(view: &View<'_, '_>, start: usize) -> Option<usize> {
    let mut j = start;
    let mut nested_headers = 0usize;
    let mut type_close = None;
    let mut in_let_pattern = false;
    for _ in 0..MAX_HEADER_STEPS {
        let tok = view.tok(j)?;
        if (matches!(tok.word(), W_IF | W_LOOP | W_MATCH | W_WHILE)
            || (tok.word() == W_FOR && func_scan::is_for_loop_start(view, j)))
            && !tok.after_dot() && !view.after_pipe(j)
        {
            // Each nested header owns one body. An `else if` starts another
            // header, while a plain `else` block is an operand below.
            nested_headers += 1;
        } else if view.punct(j, b'(') || view.punct(j, b'[') || (in_let_pattern && view.punct(j, b'{')) {
            j = view.closing(j)?;
        } else if view.pair(j, b'=', b'>')
            || matches!(view.kind(j), Some(K::P(b';' | b')' | b']' | b'}') | K::Hole))
        {
            // A match guard's `if` ends at the arrow and owns no following block.
            return None;
        } else if view.colons(j) && view.punct(j + 2, b'<') {
            j = scope_track::matching_angle_close(view, j + 2)?;
            type_close = Some(j);
        } else if in_let_pattern {
            // Only a standalone `=` ends the pattern, including all its `|` alternatives.
            if view.punct(j, b'=') && !view.pair(j, b'=', b'=')
                && !(j > 0 && view.touching(j - 1)
                    && matches!(view.kind(j - 1), Some(K::P(b'=' | b'!' | b'<' | b'>' | b'.'))))
            {
                in_let_pattern = false;
            }
        } else if view.is_ident(j, "let")
            && ((j > 0 && matches!(view.ident(j - 1), Some("if" | "while")))
                || (j >= 2 && view.pair(j - 2, b'&', b'&')))
        {
            in_let_pattern = true;
        } else if let Some(end) = cast_target_close(view, j) {
            j = end;
            type_close = Some(end);
        } else if let Some(end) = macro_input_end(view, j) {
            j = end;
        } else if let Some(open) = capability_shadowed::prefixed_block_open(view, j) {
            j = view.closing(open)?;
        } else if view.punct(j, b'{') {
            let close = view.closing(j)?;
            // A label belongs to the block expression, never to a header body.
            if j >= 2 && view.punct(j - 1, b':') && view.kind(j - 2) == Some(K::Life) {
                j = close + 1;
                continue;
            }
            // Like expr_no_struct in the parser, end both `..` and `..=`
            // before a bare brace, regardless of what follows the block.
            let after_range = (j >= 2 && view.pair(j - 2, b'.', b'.'))
                || (j >= 3 && view.pair(j - 3, b'.', b'.') && view.pair(j - 2, b'.', b'='));
            if !after_range {
                let next = close + 1;
                // Struct patterns and block-valued conditions precede the actual body.
                let equality = view.pair(next, b'=', b'=');
                let pattern = view.is_ident(next, "in")
                    || (view.punct(next, b'=') && !equality && !view.pair(next, b'=', b'>'));
                let struct_literal = equality
                    && view.path_ident(j + 1).is_some() && view.punct(j + 2, b':') && !view.colons(j + 2);
                // Require both an operand position and a continuation of the header.
                // A call or index can instead be a separate statement after
                // the body. Check what follows its closing delimiter.
                let tail = if matches!(view.kind(next), Some(K::P(b'(' | b'['))) {
                    view.closing(next)? + 1
                } else {
                    next
                };
                let continues = matches!(view.kind(tail),
                    Some(K::P(b'{' | b'[' | b'(' | b'.' | b'?' | b'<' | b'>' | b'+' | b'-'
                        | b'*' | b'/' | b'%' | b'&' | b'|' | b'^'))
                ) || view.pair(tail, b'!', b'=') || view.pair(tail, b'=', b'=') || view.is_ident(tail, "as");
                let operand = continues && j.checked_sub(1).is_some_and(|prev| {
                    type_close != Some(prev)
                        && (expects_block_operand(view, prev) || view.punct(prev, b'>'))
                });
                if pattern || struct_literal || operand {
                    j = next;
                    continue;
                }
            }
            if nested_headers == 0 {
                return Some(j);
            }
            nested_headers -= 1;
            j = close;
        }
        j += 1;
    }
    None
}

/// Declarative `macro name(pattern) { ... }` and `macro name { ... }`
/// definitions quote tokens just as `macro_rules!` does, but have no bang.
fn macro_definition_end(v: &View<'_, '_>, i: usize) -> Option<usize> {
    if !v.is_ident(i, "macro") || v.path_ident(i + 1).is_none() {
        return None;
    }
    let mut body = i + 2;
    if v.punct(body, b'(') {
        body = v.closing(body)? + 1;
    }
    if v.punct(body, b'{') { v.closing(body) } else { None }
}

/// Macro input may quote arbitrary tokens. Return its inclusive end at the bang,
/// distinguishing a macro path from a keyword followed by unary negation.
pub(crate) fn macro_input_end(v: &View<'_, '_>, bang: usize) -> Option<usize> {
    if !v.punct(bang, b'!') || bang == 0 {
        return None;
    }
    // decl_ident uses Rust 2024 keywords, but Rust 2018 and 2021 allow gen! paths.
    let rust_gen = !v.scope.blaze_edition && v.is_ident(bang - 1, "gen");
    if !rust_gen && decl_ident(v, bang - 1).is_none() {
        return None;
    }
    let named = v.is_ident(bang - 1, "macro_rules") && v.path_ident(bang + 1).is_some();
    v.closing(bang + 1 + usize::from(named))
}

// The upper bits of each scope mask track the type namespace independently
// from the expression macros in the low bits.
const LIBRARY_ROOTS: &[&str] = &["std", "core", "alloc", "bstd", "blaze_std"];

fn library_bit(name: Option<&str>) -> u32 {
    name.and_then(|name| LIBRARY_ROOTS.iter().position(|&root| root == name)).map_or(0, |at| 1u32 << (31 - at))
}

/// Only the evaluated set controls descent into macro inputs for other rules.
#[derive(Clone, Copy)]
enum MacroSet {
    Evaluated,
    Formatting,
    Tokens,
}

const COMMON: &[&str] = &[
    "assert", "assert_eq", "assert_ne", "debug_assert", "debug_assert_eq", "debug_assert_ne",
    "format", "format_args", "write", "writeln", "print", "println", "eprint", "eprintln",
    "panic",
];
const EVALUATED: &[&str] = &["dbg", "vec"];
const FORMATTING: &[&str] = &["unreachable", "todo", "unimplemented"];
const TOKENS: &[&str] = &[
    "quote", "quote_spanned", "stringify", "concat", "include_str", "include_bytes",
    "env", "option_env", "file", "line", "column", "module_path", "cfg",
];
const _: () = assert!(COMMON.len() + EVALUATED.len() + LIBRARY_ROOTS.len() <= 32);
const _: () = assert!(COMMON.len() + FORMATTING.len() + LIBRARY_ROOTS.len() <= 32);
const _: () = assert!(TOKENS.len() + LIBRARY_ROOTS.len() + 1 <= 32);

impl MacroSet {
    fn bit(self, name: Option<&str>) -> u32 {
        let (names, extra): (&[&str], &[&str]) = match self {
            Self::Evaluated => (COMMON, EVALUATED),
            Self::Formatting => (COMMON, FORMATTING),
            Self::Tokens => (TOKENS, &[]),
        };
        name.and_then(|name| names.iter().chain(extra).position(|&candidate| candidate == name))
            .map_or(0, |at| 1u32 << at)
    }

    fn root_bit(self, name: Option<&str>) -> u32 {
        if matches!(self, Self::Tokens) && name == Some("quote") {
            return 1u32 << (31 - LIBRARY_ROOTS.len());
        }
        library_bit(name)
    }

    fn canonical_import(self, path: ImportPath<'_>, binding: Option<&str>) -> bool {
        match self {
            Self::Evaluated => self.bit(path.leaf) != 0,
            Self::Formatting | Self::Tokens => path.leaf == binding && builtin_macro_root(path.root, binding),
        }
    }
}

fn builtin_macro_root(root: Option<&str>, name: Option<&str>) -> bool {
    if matches!(name, Some("quote" | "quote_spanned")) {
        root == Some("quote")
    } else {
        matches!(root, Some("std" | "core")) || (root == Some("alloc") && name == Some("format"))
    }
}

/// Descend into evaluated arguments, checking nested invocations independently
/// so that a quoted input inside an assertion stays opaque.
fn quoted_input_end(view: &View<'_, '_>, bang: usize, macros: &LocalMacros) -> Option<usize> {
    let end = macro_input_end(view, bang)?;
    (!known_macro(view, bang, macros)).then_some(end)
}

fn known_macro(view: &View<'_, '_>, bang: usize, macros: &LocalMacros) -> bool {
    let leaf = view.path_ident(bang - 1);
    let bit = macros.set.bit(leaf);
    if bit == 0 {
        return false;
    }
    // Only known library paths bypass local shadowing. A crate-root
    // re-export of vec may instead name a local or exported matcher.
    let local = macros.at(bang);
    let name = bang - 1;
    if view.has_path_prefix(name) {
        let library_root = |root: usize| {
            let absolute = root >= 2 && view.colons(root - 2);
            macros.library_root(macros.set.root_bit(view.path_ident(root)), absolute, local)
        };
        let parent = name - 3;
        if matches!(macros.set, MacroSet::Formatting | MacroSet::Tokens) {
            return !view.has_path_prefix(parent) && builtin_macro_root(view.path_ident(parent), leaf)
                && library_root(parent);
        }
        return if view.has_path_prefix(parent) {
            let root = parent - 3;
            !view.has_path_prefix(root)
                && library_root(root)
                && matches!(view.path_ident(root), Some("bstd" | "blaze_std"))
                && view.path_ident(parent) == Some("test")
                && matches!(leaf, Some("assert_eq" | "assert_ne"))
        } else {
            library_root(parent)
                || (view.is_ident(parent, "crate") && leaf == Some("vec") && bit & local == 0)
        };
    }
    bit & local == 0 && view.tok(name).is_some_and(|tok| !tok.after_colons())
}

/// Generator expressions put the optional `gen` before the capture mode.
fn after_capture_modifiers(v: &View<'_, '_>, start: usize) -> usize {
    let mut capture = start;
    if v.is_ident(start, "async") {
        capture += 1 + usize::from(v.is_ident(start + 1, "gen"));
    }
    capture + usize::from(v.is_ident(capture, "move"))
}

/// First token after a closure's parameter pipes. Require expression position
/// so bitwise and logical OR leave the following operand visible.
fn closure_body_start(v: &View<'_, '_>, i: usize, limit: usize) -> Option<usize> {
    if i >= limit || !v.punct(i, b'|') {
        return None;
    }
    if i > 0
        && !matches!(v.kind(i - 1), Some(K::P(b'(' | b'[' | b'{' | b',' | b';' | b'=' | b':' | b'&')))
        && !(i >= 2 && v.punct(i - 2, b'&') && v.is_ident(i - 1, "mut"))
        && !matches!(v.ident(i - 1), Some("move" | "async" | "return" | "break"))
        && !(i >= 2 && v.is_ident(i - 2, "async") && v.is_ident(i - 1, "gen"))
        && !(i >= 2 && v.kind(i - 1) == Some(K::Life) && v.is_ident(i - 2, "break"))
        && !(i >= 2 && v.pair(i - 2, b'=', b'>'))
    {
        return None;
    }
    Some(func_scan::closure_close(v, i, limit)? + 1)
}

/// Argument and arm scanners must skip every header in a chain of closures.
/// Otherwise a comma in the second parameter list looks like a separator.
fn closure_expression_start(v: &View<'_, '_>, i: usize, limit: usize) -> Option<usize> {
    let body = closure_body_start(v, i, limit)?;
    nested_closure_start(v, body, limit)
}

fn nested_closure_start(v: &View<'_, '_>, mut body: usize, limit: usize) -> Option<usize> {
    while body < limit {
        let pipe = after_capture_modifiers(v, body);
        if !v.punct(pipe, b'|') {
            break;
        }
        body = func_scan::closure_close(v, pipe, limit)? + 1;
    }
    if v.pair(body, b'-', b'>') {
        body = item_terminator(v, body + 2, true)?;
        if !v.punct(body, b'{') {
            return None;
        }
    }
    (body < limit).then_some(body)
}

/// Inclusive end of a closure starting at its first pipe, before the exclusive
/// `limit`. Its control flow belongs to a different invocation.
pub(crate) fn closure_end(v: &View<'_, '_>, i: usize, limit: usize) -> Option<usize> {
    let body = closure_body_start(v, i, limit)?;
    closure_body_end(v, body, limit, None, scope_track::BlockContext::ClosureBody)
}

/// Walkers that visit every pipe (including nested closures) share a separator
/// per delimiter depth. A scan skips whole groups, so a token is scanned for a
/// separator only at its own depth, once even in a chain of expression closures.
struct ClosureBounds {
    next: usize,
    body: Option<usize>,
    // Exclusive group end and inclusive end of the current expression.
    groups: Vec<(usize, Option<usize>)>,
}

impl ClosureBounds {
    fn new() -> Self {
        Self { next: 0, body: None, groups: Vec::new() }
    }

    fn free(self) using alloc: Alloc<'_> {
        self.groups.free();
    }

    /// Called in increasing token order. A pipe immediately after a parameter
    /// list opens a nested closure even without an intervening `move`.
    fn at(&mut self, v: &View<'_, '_>, i: usize, limit: usize) -> Result<Option<(usize, usize)>, LintError> using alloc: Alloc<'_> {
        if !v.punct(i, b'|') || self.body.is_some_and(|body| i < body) {
            return Ok(None);
        }
        let body = if self.body == Some(i) {
            func_scan::closure_close(v, i, limit).map(|close| close + 1)
        } else {
            closure_body_start(v, i, limit)
        };
        let Some(body) = body else { return Ok(None) };
        self.body = Some(body);
        while self.groups.last().is_some_and(|&(close, _)| close <= i) {
            let _ = self.groups.pop();
        }
        if self.groups.is_empty() {
            self.groups.try_push((v.len(), None))?;
        }
        while self.next < i {
            if let Some(close) = v.closing(self.next) {
                if close < i {
                    self.next = close + 1;
                    continue;
                }
                self.groups.try_push((close, None))?;
            }
            self.next += 1;
        }
        let Some((close, cached)) = self.groups.last_mut() else { return Ok(None) };
        let bound = limit.min(*close);
        if body >= bound {
            return Ok(None);
        }
        // An incomplete header or generic list cannot prove the binding has
        // expired. Suppress edits to that name through the enclosing group and
        // cache this outcome too, so malformed chains never retry the suffix.
        let last = closure_body_end(v, body, bound, *cached, scope_track::BlockContext::ClosureBody)
            .unwrap_or(bound - 1);
        *cached = Some(last);
        Ok(Some((body, last)))
    }
}

fn closure_body_end(
    v: &View<'_, '_>, body: usize, limit: usize, cached: Option<usize>, context: scope_track::BlockContext,
) -> Option<usize> {
    if let Some(last) = cached.filter(|&last| body <= last && last < limit) {
        return Some(last);
    }
    let start = nested_closure_start(v, body, limit)?;
    let mut j = start;
    if v.punct(start, b'{') {
        let close = v.closing(start).filter(|&end| end < limit)?;
        j = close + 1;
        if j >= limit || !scope_track::continues_after_block(v, j, context) {
            return Some(close);
        }
    }
    // An expression closure ends at the first outer separator or closing delimiter.
    while j < limit && !matches!(v.kind(j), Some(K::P(b',' | b';' | b')' | b']' | b'}'))) {
        if v.punct(start, b'{') {
            if let Some(end) = scope_track::standalone_match_end(v, j) {
                return (end < limit).then_some(end);
            }
        }
        if v.colons(j) && v.punct(j + 2, b'<') {
            j = scope_track::matching_angle_close(v, j + 2)? + 1;
        } else if let Some(nested) = closure_body_start(v, j, limit) {
            j = nested_closure_start(v, nested, limit)?;
        } else {
            j = v.closing(j).unwrap_or(j) + 1;
        }
    }
    (start < j && j <= limit).then_some(j - 1)
}

/// If token `i` starts a nested item (`fn <name>`, `impl`, `trait`, `mod`), returns the closing
/// token index (`}` or `;`) of that item so callers scanning an enclosing body skip over it
/// (`whole == split` parity).
pub(crate) fn nested_item_end(view: &View<'_, '_>, i: usize) -> Option<usize> {
    let tok = view.tok(i)?;
    if tok.in_attr() || tok.after_dot() || tok.after_colons() {
        return None;
    }
    match view.ident(i)? {
        "fn" => {
            if view.path_ident(i + 1).is_none() {
                return None;
            }
        }
        "macro" => return macro_definition_end(view, i),
        "impl" | "trait" | "mod" => {}
        _ => return None,
    }
    let end = item_terminator(view, i + 1, view.is_ident(i, "fn"))?;
    if view.punct(end, b';') { Some(end) } else { view.closing(end) }
}

/// The message of a module rule's finding: its text, then its kind's words.
pub(crate) fn show<P: blaze_text::Put + ?Sized>(module: &Module, range: &str, args: &[Arg], out: &mut P) {
    use blaze_text::Writes;
    let kind = match args.first() {
        Some(Arg::Int(at)) => module.kinds.get(crate::index(*at)),
        Some(Arg::Span(_) | Arg::Text(_)) | None => None,
    };
    out.str("`").str(range).str("`: ").str(kind.map_or("?", |kind| kind.message));
}

/// The kind name of a module rule's finding, from its first argument.
pub fn kind_of(template: Template, args: &[Arg]) -> Option<&'static str> {
    if template == Template::PreferBstdBattery {
        return Some("prefer-bstd-battery");
    }
    let module = by_template(template)?;
    match args.first() {
        Some(Arg::Int(at)) => module.kinds.get(crate::index(*at)).map(|kind| kind.name),
        Some(Arg::Span(_) | Arg::Text(_)) | None => None,
    }
}

/// Helpers for a module rule's tests.
#[cfg(test)]
pub(crate) mod tests {
    use core::ops::{Deref, DerefMut};

    use blaze_own::{FixedString, FixedVec};

    use crate::{Finding, Findings, Rule, RuleSet, Scope, TestBits, Unit, lint, show_message};

    /// A file's root scope, not test code.
    pub(crate) const FILE: Scope = Scope::file(TestBits::NONE, false, false);

    #[test]
    fn macro_mask_refusals_reach_the_unit_rule() {
        use crate::engine::{K, NO_MATCH_POS, Tok};
        use crate::sequences::NO_WORD;

        let empty = blaze_own::Inline::<0>::new();
        let storage = blaze_own::Erased::new(&empty);
        let rules = RuleSet::only(&[Rule::AmbiguousPositionalArgs]);
        // The import needs a mask without any blocks. The brace needs only the block stack.
        let import = [
            Tok::new(0, 3, K::Ident, NO_WORD, 0),
            Tok::new(4, 10, K::Ident, NO_WORD, 0),
            Tok::new(10, 11, K::P(b';'), NO_WORD, 0),
        ];
        let block = [Tok::new(0, 1, K::P(b'{'), NO_WORD, 0)];
        for (text, toks) in [("use assert;", import.as_slice()), ("{", block.as_slice())] {
            let view = super::View {
                text, toks, match_pos: &[NO_MATCH_POS; 3], saw_allow_attr: false,
                local_allows: &[], scope: FILE.in_blaze_edition(),
            };
            with alloc = storage.handle() {
                let mut cands = blaze_own::cap::Vec::new();
                let mut fixes = blaze_own::cap::Vec::new();
                let result = super::edition_unit(&rules, &view, &mut cands, &mut fixes);
                cands.free();
                fixes.free();
                assert!(matches!(result, Err(crate::LintError::Refused(blaze_own::AllocFailure::Refused { .. }))));
            }
        }
    }

    #[test]
    fn nested_closure_bindings_expire_at_their_own_argument_boundaries() {
        let text = "fn f(offset: u32, len: u32) {}
            fn g() {
                pass(|f| |a,b| f(a,b), f(1,2));
                let xs = [|f| move |a,b| pair::<A,B>(f(a,b)), f(3,4)];
                let h = |f| pass(|g| g(0), f(5,6));
                f(7,8);
            }";
        let rule = Rule::AmbiguousPositionalArgs;
        assert_eq!(found(rule, text, FILE.in_blaze_edition()), [
            (rule.name(), "1"), (rule.name(), "2"), (rule.name(), "3"),
            (rule.name(), "4"), (rule.name(), "7"), (rule.name(), "8"),
        ]);
    }

    #[test]
    fn unit_rules_visit_only_evaluated_macro_arguments() {
        let text = "fn f(offset: u32, len: u32) {}
            macro_rules ! named { () => { f(1, 2) } }
            macro_rules ! { f(3, 4) }
            fn g() { vec![quote! { f(5, 6) }, f(7, 8)] }";
        let rule = Rule::AmbiguousPositionalArgs;
        assert_eq!(found(rule, text, FILE.in_blaze_edition()), [(rule.name(), "7"), (rule.name(), "8")]);
    }

    #[test]
    fn rust_2021_gen_quotes_input_but_mut_does_not_hide_negation() {
        let rust = "gen! { fn f() { x.unwrap (); } } fn g() { y.expect (msg); }";
        let stops = found(Rule::Stops, rust, FILE);
        assert_eq!(stops.len(), 1);
        assert_eq!(stops.first().map(|row| row.1), Some("expect"));
        let blaze = "fn f() { let _ = &mut !(future.await); }";
        assert_eq!(found(Rule::AsyncAwaitInEdition, blaze, FILE.in_blaze_edition()), [("postfix-await", ".await")]);
    }

    #[test]
    fn edition_migrations_ignore_macro_inputs_and_resume_at_siblings() {
        let scope = FILE.in_blaze_edition();
        let text = "external::assert! { async fn f() { x.await } spec fn g() {} law a(): true; struct SafeA; }
            assert!(async { y.await }, law b(): true; struct SafeB;);
            vec![custom! { async fn h() {} law c(): true; fn const_new() {} }];
            async fn real() {} trait T { law real(): true; } struct SafeReal;";
        assert_eq!(found(Rule::AsyncAwaitInEdition, text, scope), [("async-fn", "async fn")]);
        assert_eq!(found(Rule::LegacyProofSyntax, text, scope), [("legacy-law", "law real")]);
        assert_eq!(found(Rule::AdHocConstOrSafePrefix, text, scope), [("safe-type", "SafeReal")]);
    }

    #[test]
    fn only_library_paths_evaluate_qualified_expression_macros() {
        let rule = Rule::AmbiguousPositionalArgs;
        let text = "fn f(offset: u32, len: u32) {}
            fn g() { external::assert!(f(1, 2)); crate::std::vec![f(3, 4)];
                     core::assert!(f(5, 6)); assert!(f(7, 8)); }";
        assert_eq!(found(rule, text, FILE.in_blaze_edition()), [
            (rule.name(), "5"), (rule.name(), "6"), (rule.name(), "7"), (rule.name(), "8"),
        ]);
    }

    #[test]
    fn local_macro_matchers_hide_calls_only_for_their_own_name() {
        let rule = Rule::AmbiguousPositionalArgs;
        let text = "macro_rules ! vec { ($($t:tt)*) => {}; }
            fn f(offset: u8, len: u8) {}
            fn g() { vec![f(1, 2)]; }";
        assert!(found(rule, text, FILE.in_blaze_edition()).is_empty());
        let text = "fn f(offset: u8, len: u8) {}
            fn g() { vec![dbg!(f(1, 2)), f(3, 4)]; }
            macro dbg { ($($t:tt)*) => {} }";
        assert_eq!(found(rule, text, FILE.in_blaze_edition()), [(rule.name(), "3"), (rule.name(), "4")]);
    }

    #[test]
    fn attribute_before_absolute_path_is_not_a_qualifier() {
        let text = "fn f() { #[cfg(unix)] ::core::mem::forget(x); }";
        assert_eq!(found(Rule::BlazeEditionForget, text, FILE.in_blaze_edition()).len(), 1);
    }

    #[test]
    fn signature_groups_do_not_steal_function_bodies() {
        let rule = Rule::BoolStateAcrossTry;
        for text in [
            "fn f(&mut self) / {block} { self.x = true; a()?; self.x = false; }",
            "fn f(&mut self) -> Result<T<{1 + 2}>, E> { self.x = true; a()?; self.x = false; }",
            "fn f(&mut self) -> Foo<T, {1}> where T: Copy, { self.x = true; a()?; self.x = false; }",
            "fn f(&mut self) -> ty!{} requires i < n { self.x = true; a()?; self.x = false; }",
        ] {
            assert_eq!(found(rule, text, FILE), [("bool-across-try", "self.x = true")], "{text}");
        }
        none(rule, &[
            "fn f(&mut self) { self.x = true; fn g() using {} { a()?; } self.x = false; }",
            "fn f(&mut self) { self.x = true; fn g() -> T<{1}> { a()?; } self.x = false; }",
            "pub macro make() { fn f(&mut self) { self.x = true; a()?; self.x = false; } }",
            "fn f(&mut self) { self.x = true; macro make { () => { a()?; } } self.x = false; }",
        ]);
    }

    #[test]
    fn deep_postfix_matches_and_unfinished_headers() {
        use core::fmt::Write;

        let mut matches = FixedString::<32768>::new();
        for _ in 0..512 {
            assert!(matches.write_str("x.match { Some(x) => ").is_ok());
        }
        assert!(matches.write_str("Some(x)").is_ok());
        for _ in 0..512 {
            assert!(matches.write_str(", None => None }").is_ok());
        }
        assert_eq!(kinds(Rule::ManualOptionResultCombinator, matches.as_str()), ["manual-option-map"]);

        let mut incomplete = FixedString::<8192>::new();
        for _ in 0..2048 {
            assert!(incomplete.write_str("if ").is_ok());
        }
        none(Rule::ChainedStrMatch, &[incomplete.as_str()]);
    }

    #[test]
    fn loop_headers_can_contain_braces() {
        for text in [
            "fn f() { for T { x } in xs { x |> clone; } }",
            "fn f() { for T { x } in match y { A => xs.clone() } { x |> clone; } }",
            "fn f() { for x in { xs.clone() } { x |> clone; } }",
            "fn f() { for x in unsafe { xs.clone() } { x |> clone; } }",
            "fn f() { for x in iter!{} { x |> clone; } }",
        ] {
            assert_eq!(found(Rule::CloneInLoop, text, FILE), [("clone-in-loop", "clone")], "{text}");
        }
        for text in [
            "fn f() -> Result<()> { for T { x } in xs { if fuel == 0 { break; } } Ok(()) }",
            "fn f() -> Result<()> { for x in match y { A => xs } { if fuel == 0 { break; } } Ok(()) }",
            "fn f() -> Result<()> { for x in iter!{} { if fuel == 0 { break; } } Ok(()) }",
            "fn f() -> Result<()> { while ready::<{1}>() { if fuel == 0 { break; } } Ok(()) }",
            "fn f() -> Result<()> { while { ready() } { if fuel == 0 { break; } } Ok(()) }",
        ] {
            assert_eq!(found(Rule::FailOpenBudgetBreak, text, FILE), [("fail-open-break", "break")], "{text}");
        }
    }

    /// Ordered findings from a small rule fixture. Overflow fails the test.
    #[derive(Debug)]
    pub(crate) struct Rows<T>(FixedVec<T, 64>);

    impl<T> Rows<T> {
        pub(crate) fn new() -> Self {
            Self(FixedVec::new())
        }

        pub(crate) fn from_iter(rows: impl IntoIterator<Item = T>) -> Self {
            let mut fixed = FixedVec::new();
            assert!(fixed.try_extend(rows).is_ok(), "too many findings for a rule fixture");
            Self(fixed)
        }

        pub(crate) fn push(&mut self, row: T) {
            assert!(self.0.push(row).is_ok(), "too many findings for a rule fixture");
        }
    }

    impl<T> Deref for Rows<T> {
        type Target = [T];

        fn deref(&self) -> &[T] {
            self.0.as_slice()
        }
    }

    impl<T> DerefMut for Rows<T> {
        fn deref_mut(&mut self) -> &mut [T] {
            self.0.as_mut_slice()
        }
    }

    impl<T: PartialEq, const N: usize> PartialEq<[T; N]> for Rows<T> {
        fn eq(&self, expected: &[T; N]) -> bool {
            self.0.as_slice() == expected
        }
    }

    pub(crate) fn message(rules: &RuleSet, text: &str, out: &Findings<'_>, finding: &Finding) -> FixedString<1024> {
        let mut message = FixedString::new();
        show_message(rules, text, out, finding, &mut message);
        assert!(!message.is_refused(), "diagnostic needs {} bytes", message.needed());
        message
    }

    /// What `rule` alone finds in `text` linted as one unit in `scope`: each finding's kind
    /// name and the text of its range.
    pub(crate) fn found<'t>(rule: Rule, text: &'t str, scope: Scope) -> Rows<(&'static str, &'t str)> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope };
        match lint(&RuleSet::only(&[rule]), &unit, alloc, &mut out) {
            Ok(_) => Rows::from_iter(out.list.iter().map(|finding| {
                (super::kind_of(finding.template, out.args_of(finding)).unwrap_or("?"), finding.range.of(text))
            })),
            Err(error) => panic!("lint refused {text:?}: {error:?}"),
        }
    }

    pub(crate) fn assert_fix(rule: Rule, text: &str, expected: &str) {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope: FILE.in_blaze_edition() };
        let rules = RuleSet::only(&[rule]);
        let Ok(_) = lint(&rules, &unit, alloc, &mut out) else { panic!("lint refused {text:?}") };
        assert!(!out.list.is_empty());
        for finding in out.list.iter() {
            let rendered = message(&rules, text, &out, finding);
            assert!(rendered.as_str().contains(finding.range.of(text)));
            assert!(!rendered.as_str().ends_with(": ?"));
        }
        let Ok(fixed) = crate::apply_all(text, &out, alloc) else { panic!("invalid fix for {text:?}") };
        assert_eq!(fixed.as_str(), expected);
        with alloc = alloc { fixed.free(); }
    }

    /// The kind names `rule` finds in `text` (a file's root scope).
    pub(crate) fn kinds(rule: Rule, text: &str) -> Rows<&'static str> {
        Rows::from_iter(found(rule, text, FILE).iter().map(|&(kind, _)| kind))
    }

    /// `rule` finds nothing in each of `texts`: the accepted controls.
    pub(crate) fn none(rule: Rule, texts: &[&str]) {
        for text in texts {
            let hits = kinds(rule, text);
            assert!(hits.is_empty(), "{} fired on {text:?}: {hits:?}", rule.name());
        }
    }
}
