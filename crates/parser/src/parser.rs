//! See [`Parser`].

use std::borrow::Cow;

use crate::{
    Edition, Message,
    SyntaxKind::{self, EOF, ERROR},
    TokenSet,
    event::Events,
    input::Tokens,
    sink::{EventSink, Sink},
};

/// `Parser` struct provides the low-level API for
/// navigating through the stream of tokens and
/// constructing the parse tree. The actual parsing
/// happens in the [`grammar`](super::grammar) module.
///
/// What it makes is not a real tree: each step (a node opened, a token taken, a node
/// finished as a kind) goes to its [`Sink`], `S`. With the [`EventSink`] that is a flat stream
/// of events of the form "start expression, consume number literal, finish expression"; see
/// `Event` docs for more.
pub(crate) struct Parser<'t, S: Sink = EventSink> {
    /// The tokens, an [`crate::Input`]'s or a token tree's words where they lie.
    inp: Tokens<'t>,
    pos: usize,
    /// First non-modifier after the last scan. Recovery can revisit every suffix.
    modifier_end: usize,
    /// Where every step of the parse goes.
    sink: S,
    /// Compact bitset of `{` tokens closed by a `}` ([`Parser::curly_closes`]), shared by chunk workers.
    closed_curlies: Option<Cow<'t, [u64]>>,
    /// The last group scanned for `with(...)`. Its end is `paren_base + paren_closes.len()`.
    paren_base: usize,
    paren_closes: Vec<usize>,
    /// Nodes started and errors made since the last token was consumed. A loop that consumes
    /// nothing still starts a node or makes an error each turn (or asks to bump at `EOF`), so
    /// counting those, and not every kind test, catches it.
    steps: u32,
    /// Current syntactic recursion depth, bounded by [`PARSER_DEPTH_LIMIT`] via
    /// [`Parser::with_depth`] and [`Parser::with_depth_or`].
    depth: u16,
    flags: ParserFlags,
}

// On 64-bit targets Tokens (24), three positions (24), EventSink (56),
// optional Cow (24) and Vec (24) occupy 152 bytes. Steps (4), depth (2)
// and all eleven flags (2) fill the remaining eight bytes.
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Parser<'static>>() == 160);

#[derive(Clone, Copy, Default)]
struct ParserFlags(u16);

impl ParserFlags {
    /// Missing delimiters share one diagnostic until the cursor moves.
    const UNWIND_REPORTED: Self = Self(1 << 0);
    /// Whether `fn` bodies are skipped as lazy nodes ([`crate::outline`]).
    const OUTLINE: Self = Self(1 << 1);
    /// Whether a path type followed by the contextual `is` is a bare pattern type `T is PAT`
    /// (`#![blaze::pattern_types]`, docs/plan/design/edition.md, section 8). True for a
    /// whole file or expansion, where `T is` was never valid; false for a macro fragment
    /// (`$t:ty`), so a `macro_rules!` matcher takes exactly the tokens it took before.
    const BARE_PATTERN_TYPES: Self = Self(1 << 2);
    /// Whether a type here may be an error union `A | B` (`#![blaze::error_unions]`): whether
    /// some token of the input has the extension, off while a type is read where Rust lets a
    /// `|` follow one (a closure's parameters, after `as`)
    /// ([`Parser::with_unions`]). The `|` itself must have it ([`Parser::union_bar_gate`]).
    const UNIONS: Self = Self(1 << 3);
    /// Suppress recursion within a member without losing the enclosing delimiter policy.
    const UNION_MEMBER: Self = Self(1 << 4);
    /// Whether the type being read is the base of a `builtin#pattern_type(T is PAT)`
    /// (`core::pattern_type!`), outside any delimiter within it: there the `is` after a path is
    /// the builtin's own, never a bare pattern type's, so `u8 is 1..` and `*const T is !null`
    /// are read as rustc reads them ([`Parser::with_pattern_base`]).
    const PATTERN_BASE: Self = Self(1 << 5);
    /// Whether an `IDENT_PAT` or `WILDCARD_PAT` may carry a union member type ascription
    /// (`Err(e: FsError)`, `Err(_: Stopped)`, `match e { x: FsError => .. }` under
    /// `#![blaze::error_unions]`). Enabled inside `match` arms and nested pattern delimiters
    /// (tuples, tuple structs, slices, parens); false at top-level `let`, `fn`, and closure
    /// parameter bindings where `:` belongs to the surrounding item.
    const TYPED_PATS: Self = Self(1 << 6);
    /// Whether the type being parsed is the outer return type of a `fn` or `fn(...)` pointer
    /// right after `->`, outside any delimiter: there `! {Alloc}` / `! E` belongs to the
    /// enclosing function's effect row, not a `MACRO_TYPE` (`Parser::with_ret_type`).
    const RET_TYPE: Self = Self(1 << 7);
    /// A slash after an undelimited cast target belongs to the surrounding expression.
    const IN_CAST: Self = Self(1 << 8);
    /// A bare refinement can end at the enclosing generic argument's `>`.
    const GENERIC_CLOSER: Self = Self(1 << 9);
    /// Whether inside `comptime for <ident> in <expr> { ... }` blocks in an `impl`,
    /// enabling checked identifier interpolation (`{f.name}`, `set_{f.name}`) strictly inside
    /// `comptime for` associated items.
    const IN_COMPTIME_FOR: Self = Self(1 << 10);

    fn has(self, flag: Self) -> bool {
        self.0 & flag.0 != 0
    }

    fn set(&mut self, flag: Self, on: bool) {
        if on {
            self.0 |= flag.0;
        } else {
            self.0 &= !flag.0;
        }
    }

    fn replace(&mut self, flag: Self, on: bool) -> bool {
        let before = self.has(flag);
        self.set(flag, on);
        before
    }
}

/// Lookahead shared by successive Rust 2015 trait parameters in a single list.
#[derive(Default)]
pub(crate) struct TraitParamScan {
    boundary: usize,
    #[cfg(test)]
    scans: usize,
}

/// A reverse scan needs only the number of unpaired closes to the right.
pub(super) fn closed_curlies(inp: Tokens<'_>) -> Vec<u64> {
    let mut closed = vec![0u64; blaze_ids::bits::words_for(inp.len())];
    let mut available = 0usize;
    for at in (0..inp.len()).rev() {
        let kind = inp.kind(at);
        if kind == EOF {
            available = 0;
        } else if kind == SyntaxKind::R_CURLY {
            available += 1;
        } else if kind == SyntaxKind::L_CURLY {
            if inp.contextual_kind(at) != SyntaxKind::LAZY_BODY {
                if available == 0 {
                    continue;
                }
                available -= 1;
            }
            closed[at >> 6] |= 1u64 << (at & 63);
        }
    }
    closed
}

const PARSER_STEP_LIMIT: usize = if cfg!(debug_assertions) { 150_000 } else { 15_000_000 };

/// Maximum syntactic nesting depth before the parser stops recursing and emits an error.
///
/// Iterative constructs (`else if` chains, `#[cfg]`/`#[cfg_attr]`, macro token trees, left-
/// associative binary chains, postfix chains, `|` patterns/unions) use O(1) stack and do not
/// count against this limit. 256 levels of true nesting covers real Rust code (twice rustc's
/// default `#![recursion_limit]`) while staying safely within a 2 MiB debug thread stack.
const PARSER_DEPTH_LIMIT: u16 = 256;

impl<'t> Parser<'t> {
    pub(super) fn new(inp: impl Into<Tokens<'t>>) -> Parser<'t> {
        let inp = inp.into();
        Parser::with_sink(inp, false, EventSink::for_tokens(inp.len()))
    }

    /// A parser for a macro fragment: a bare `T is PAT` is not taken as a type
    /// ([`Parser::bare_pattern_types`]).
    pub(super) fn new_fragment(inp: impl Into<Tokens<'t>>) -> Parser<'t> {
        let mut parser = Parser::new(inp);
        parser.flags.set(ParserFlags::BARE_PATTERN_TYPES, false);
        parser
    }

    pub(super) fn new_outline(inp: impl Into<Tokens<'t>>) -> Parser<'t> {
        let mut parser = Parser::new(inp);
        parser.flags.set(ParserFlags::OUTLINE, true);
        parser
    }

    /// Start at a token in the original input. In particular, lookbehind, lookahead
    /// and extension gates still address the whole file.
    pub(super) fn chunk(
        inp: Tokens<'t>,
        outline: bool,
        pos: usize,
        sink: EventSink,
        closed: Option<&'t [u64]>,
    ) -> Self {
        Parser {
            pos,
            closed_curlies: closed.map(Cow::Borrowed),
            ..Parser::with_sink(inp, outline, sink)
        }
    }

    pub(super) fn flush(&mut self, drive: &mut impl crate::event::EventDrive) {
        self.sink.flush(drive);
    }

    pub(crate) fn finish(self) -> (crate::scratch::Lent<Events>, Vec<Message>) {
        self.sink.into_parts()
    }
}

impl<'t, S: Sink> Parser<'t, S> {
    /// A parser of `inp` whose steps go to `sink`; `outline` is whether `fn` bodies are
    /// skipped as lazy nodes ([`crate::outline`]).
    pub(super) fn with_sink(inp: Tokens<'t>, outline: bool, sink: S) -> Parser<'t, S> {
        let mut flags = ParserFlags::default();
        flags.set(ParserFlags::OUTLINE, outline);
        flags.set(ParserFlags::BARE_PATTERN_TYPES, true);
        flags.set(ParserFlags::UNIONS, inp.any_extensions().error_unions());
        Parser {
            inp,
            pos: 0,
            modifier_end: 0,
            sink,
            steps: 0,
            depth: 0,
            flags,
            closed_curlies: None,
            paren_base: 0,
            paren_closes: Vec::new(),
        }
    }

    /// Restore only the scoped mode. Cursor progress can change UNWIND_REPORTED.
    fn with_flag<R>(
        &mut self,
        flag: ParserFlags,
        on: bool,
        parse: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let before = self.flags.replace(flag, on);
        let result = parse(self);
        self.flags.set(flag, before);
        result
    }

    /// The parse done: its sink.
    pub(super) fn into_sink(self) -> S {
        self.sink
    }

    /// The index of the next token, as a [`Sink`] is told it.
    #[inline]
    fn at_token(&self) -> u32 {
        // A single source fits in u32. A concatenation can be larger; advance
        // reports the first unrepresentable position and never wraps it to zero.
        u32::try_from(self.pos).unwrap_or(u32::MAX)
    }

    #[inline]
    fn advance(&mut self, count: usize) {
        // The grammar matched each raw token or a complete lazy block before
        // recording it. Even the end position fits alongside the EOF padding.
        let previous = self.pos;
        self.pos += count;
        if count != 0 {
            self.flags.set(ParserFlags::UNWIND_REPORTED, false);
        }
        debug_assert!(self.pos <= self.inp.len(), "a bump past the end of the input");
        self.steps = 0;
        if previous <= crate::wide(u32::MAX) && self.pos > crate::wide(u32::MAX) {
            self.sink.error("parser token position exceeds u32".into(), u32::MAX);
        }
    }

    /// Whether a bare `T is PAT` is a type here (`#![blaze::pattern_types]`).
    pub(crate) fn bare_pattern_types(&self) -> bool {
        self.flags.has(ParserFlags::BARE_PATTERN_TYPES)
            && !self.flags.has(ParserFlags::PATTERN_BASE)
    }

    /// Leave `is PAT` for the enclosing raw pointer or `builtin#pattern_type`.
    /// Opening a delimiter ([`Parser::with_unions`] with `true`) restores nested refinements.
    pub(crate) fn with_pattern_base(&mut self, parse: impl FnOnce(&mut Parser<'t, S>)) {
        self.with_flag(ParserFlags::PATTERN_BASE, true, parse);
    }

    /// Whether a type parsed here may be an error union `A | B`.
    pub(crate) fn unions(&self) -> bool {
        self.flags.has(ParserFlags::UNIONS) && !self.flags.has(ParserFlags::UNION_MEMBER)
    }

    pub(crate) fn with_union_member(&mut self, parse: impl FnOnce(&mut Parser<'t, S>)) {
        self.with_flag(ParserFlags::UNION_MEMBER, true, parse);
    }

    pub(crate) fn blaze_enabled_at(&self, offset: usize) -> bool {
        let pos = self.pos.saturating_add(offset);
        pos < self.inp.len() && !self.inp.extensions_at(pos).is_none()
    }

    /// Whether the token at this offset, the `|` after a type, is of a crate that says
    /// `#![blaze::error_unions]`: only then does it go on with an error union. A `|` another
    /// crate wrote (a macro's own, expanded here) ends the type, as in Rust.
    pub(crate) fn union_bar_gate(&self, offset: usize) -> bool {
        let pos = self.pos.saturating_add(offset);
        pos < self.inp.len() && self.inp.extensions_at(pos).error_unions()
    }

    /// Whether the current token, a `{`, is of a crate that says `#![blaze::records]`: only then
    /// does the grammar read it as a record type, value or pattern
    /// (docs/plan/design/records.md). A `{` another crate wrote (a macro's own, expanded
        /// here) is Rust's.
    pub(crate) fn records_gate(&self) -> bool {
        self.inp.extensions_at(self.pos).records()
    }

    /// Whether the current token is of a crate that says `#![blaze::compute]`: only then does the
    /// grammar read pure parallel comprehensions (`for [i: N] { ... }`), algebraic reductions
    /// (`sum[k: K](...)`), and multi-index tensor accesses (`a[i, k]`).
    pub(crate) fn compute_enabled(&self) -> bool {
        self.inp.extensions_at(self.pos).compute()
    }

    /// Whether the current token is of a crate that says `#![blaze::numeric]`: only then does the
    /// grammar read lexical numeric contracts (`with numeric(...) { ... }`).
    pub(crate) fn numeric_enabled(&self) -> bool {
        self.inp.extensions_at(self.pos).numeric()
    }

    /// Whether the current token belongs to a Blaze edition / extension-enabled file (never
    /// enabled on plain Rust `edition = "2015"`..`"2024"` with [`Extensions::NONE`]).
    pub(crate) fn blaze_comptime_enabled(&self) -> bool {
        self.blaze_enabled_at(0)
    }

    pub(crate) fn verification_enabled(&self) -> bool {
        self.inp.verification().is_enabled()
    }

    /// Whether the current token is a raw-by-default regex literal (`re"..."` / `re#"..."#`).
    pub(crate) fn at_regex_string(&self) -> bool {
        self.inp.contextual_kind(self.pos) == SyntaxKind::REGEX_STRING
    }

    /// Whether `re"..."` / `re#"..."#` regex pattern literals are enabled at the current token
    /// (Blaze editions / extension-enabled files; never enabled on plain Rust `2015`..`2024`).
    pub(crate) fn regex_pat_gate(&self) -> bool {
        !self.inp.extensions_at(self.pos).is_none()
    }

    /// Whether the parser is currently inside a `comptime for` block of an `impl`.
    pub(crate) fn in_comptime_for(&self) -> bool {
        self.flags.has(ParserFlags::IN_COMPTIME_FOR)
    }

    /// Runs `parse` inside a `comptime for` associated-item block, enabling checked identifier
    /// interpolation (`{f.name}`, `set_{f.name}`) for associated item names inside it.
    pub(crate) fn with_comptime_for(&mut self, parse: impl FnOnce(&mut Parser<'t, S>)) {
        self.with_flag(ParserFlags::IN_COMPTIME_FOR, true, parse);
    }

    /// Temporarily leaves `comptime for` item-header context (e.g. while parsing a `fn` body) so
    /// inner local items never parse as interpolated associated-item names.
    pub(crate) fn without_comptime_for(&mut self, parse: impl FnOnce(&mut Parser<'t, S>)) {
        self.with_flag(ParserFlags::IN_COMPTIME_FOR, false, parse);
    }

    /// Whether a typed binding pattern (`e: FsError`, `_: Stopped`) is permitted here under
    /// `#![blaze::error_unions]`.
    pub(crate) fn typed_pat_gate(&self) -> bool {
        self.flags.has(ParserFlags::TYPED_PATS) && self.inp.extensions_at(self.pos).error_unions()
    }

    /// Runs `parse` with typed binding patterns allowed or disallowed, then restores the prior
    /// setting.
    pub(crate) fn with_typed_pats(&mut self, allowed: bool, parse: impl FnOnce(&mut Parser<'t, S>)) {
        self.with_flag(ParserFlags::TYPED_PATS, allowed, parse);
    }

    /// Runs `parse` with error unions allowed (`true`, inside a delimiter: only when some
    /// token of the input has the extension) or not (`false`), then puts back what was allowed
    /// before. Inside a delimiter a type is also no longer the base of a
    /// `builtin#pattern_type` ([`Parser::with_pattern_base`]): `Foo<E is E::A>` there is a bare
    /// pattern type again.
    pub(crate) fn with_unions(&mut self, allowed: bool, parse: impl FnOnce(&mut Parser<'t, S>)) {
        let before = self.flags;
        if allowed {
            self.flags.set(ParserFlags::PATTERN_BASE, false);
            self.flags.set(ParserFlags::RET_TYPE, false);
            self.flags.set(ParserFlags::IN_CAST, false);
            self.flags.set(ParserFlags::GENERIC_CLOSER, false);
        }
        self.flags.set(ParserFlags::UNIONS, allowed && self.inp.any_extensions().error_unions());
        self.flags.set(ParserFlags::UNION_MEMBER, false);
        parse(self);
        let reported = self.flags.has(ParserFlags::UNWIND_REPORTED);
        self.flags = before;
        self.flags.set(ParserFlags::UNWIND_REPORTED, reported);
    }

    pub(crate) fn in_cast(&self) -> bool {
        self.flags.has(ParserFlags::IN_CAST)
    }

    pub(crate) fn with_cast_type(&mut self, parse: impl FnOnce(&mut Parser<'t, S>)) {
        self.with_flag(ParserFlags::IN_CAST, true, parse);
    }

    pub(crate) fn without_cast_type<R>(&mut self, parse: impl FnOnce(&mut Parser<'t, S>) -> R) -> R {
        self.with_flag(ParserFlags::IN_CAST, false, parse)
    }

    pub(crate) fn generic_closer(&self) -> bool {
        self.flags.has(ParserFlags::GENERIC_CLOSER)
    }

    pub(crate) fn with_generic_closer(
        &mut self,
        enabled: bool,
        parse: impl FnOnce(&mut Parser<'t, S>),
    ) {
        self.with_flag(ParserFlags::GENERIC_CLOSER, enabled, parse);
    }

    pub(crate) fn in_ret_type(&self) -> bool {
        self.flags.has(ParserFlags::RET_TYPE)
    }

    /// Runs `parse` on the outer return type of a `fn` or `fn(...)` pointer right after `->`:
    /// until a delimiter opens, a spaced `! {Effects}` can be a Blaze effect row.
    pub(crate) fn with_ret_type(&mut self, parse: impl FnOnce(&mut Parser<'t, S>)) {
        let member = self.flags.replace(ParserFlags::UNION_MEMBER, false);
        self.with_flag(ParserFlags::RET_TYPE, true, parse);
        self.flags.set(ParserFlags::UNION_MEMBER, member);
    }

    /// Whether `!` at `self.pos` starts a Blaze 2040 effect row (`! E`, `! {Alloc, Fs}`, `! {}`)
    /// rather than a Rust `MACRO_TYPE` (`m!{u8}`, `m!(u8)`).
    pub(crate) fn at_ret_effect_bang(&self) -> bool {
        if self.pos >= self.inp.len() || self.inp.kind(self.pos) != SyntaxKind::BANG {
            return false;
        }
        if self.inp.is_joint(self.pos) && self.peek_kind(1) == SyntaxKind::EQ {
            return false;
        }
        if self.peek_kind(1) == SyntaxKind::IDENT {
            return true;
        }
        if !self.in_ret_type() || self.peek_kind(1) != SyntaxKind::L_CURLY {
            return false;
        }
        if self.pos > 0 && self.inp.kind(self.pos - 1) == SyntaxKind::R_ANGLE {
            return true;
        }
        // After a bare path even an empty row is a valid Rust macro token tree.
        !self.inp.extensions_at(self.pos).is_none()
            && !self.inp.is_joint(self.pos)
            && self.is_braced_effect_row(1)
    }

    /// Check the entire row before committing to a non-macro parse. A tail can
    /// stand alone, follow the last name with `|`, or follow a comma with `..`.
    fn is_braced_effect_row(&self, brace_offset: usize) -> bool {
        let mut offset = brace_offset + 1;
        while self.peek_kind(offset) == SyntaxKind::IDENT {
            offset += 1;
            if self.peek_kind(offset) != SyntaxKind::COMMA {
                break;
            }
            offset += 1;
        }
        if self.peek_kind(offset) == SyntaxKind::R_CURLY {
            return true;
        }
        if self.peek_kind(offset) == SyntaxKind::PIPE {
            offset += 1;
        } else if self.peek_kind(offset) == SyntaxKind::DOT
            && self.inp.is_joint(self.pos + offset)
            && self.peek_kind(offset + 1) == SyntaxKind::DOT
            && (offset == brace_offset + 1 || self.peek_kind(offset - 1) == SyntaxKind::COMMA)
        {
            offset += 2;
        } else {
            return false;
        }
        if self.peek_kind(offset) != SyntaxKind::IDENT {
            return false;
        }
        offset += 1;
        if self.peek_kind(offset) == SyntaxKind::COMMA {
            offset += 1;
        }
        self.peek_kind(offset) == SyntaxKind::R_CURLY
    }

    /// In an outline, the number of tokens of the `fn` body at the current `{` when it can be
    /// left unparsed ([`crate::outline::lazy_block_len`]). A body the lexer made one
    /// [`SyntaxKind::LAZY_BODY`] token ([`crate::LexedStr::new_outline`]; a `{` whose contextual
    /// kind says so) has no tokens to parse: it is that one token, lazy in any parse.
    pub(crate) fn lazy_body(&self) -> Option<u32> {
        if self.inp.kind(self.pos) == SyntaxKind::L_CURLY
            && self.inp.contextual_kind(self.pos) == SyntaxKind::LAZY_BODY
        {
            return Some(1);
        }
        if !self.flags.has(ParserFlags::OUTLINE) {
            return None;
        }
        crate::outline::lazy_block_len(self.inp, self.pos)
    }

    /// Skips the next `n_input_tokens` tokens as one lazy node of `kind`.
    pub(crate) fn bump_lazy(&mut self, kind: SyntaxKind, n_input_tokens: u32) {
        let at = self.at_token();
        self.sink.lazy(kind, n_input_tokens, at);
        self.advance(crate::wide(n_input_tokens));
    }

    /// Runs `parse` with every body in it parsed, in an outline too.
    pub(crate) fn in_full(&mut self, parse: impl FnOnce(&mut Parser<'t, S>)) {
        self.with_flag(ParserFlags::OUTLINE, false, parse);
    }

    /// Whether the sink has all it reads of this parse ([`Sink::satisfied`]).
    #[inline]
    pub(crate) fn satisfied(&self) -> bool {
        self.sink.satisfied()
    }

    /// Returns the kind of the current token.
    /// If parser has already reached the end of input,
    /// the special `EOF` kind is returned.
    pub(crate) fn current(&self) -> SyntaxKind {
        self.nth(0)
    }

    /// Lookahead operation: returns the kind of the next nth
    /// token.
    pub(crate) fn nth(&self, n: usize) -> SyntaxKind {
        if n <= 3 { self.inp.kind(self.pos + n) } else { self.peek_kind(n) }
    }

    /// Lookahead for a Rust 2015 trait method parameter (`Flavor::TraitFn2015`): whether the
    /// current parameter is a `PAT: TYPE` (such as `ref x: T`, `(a, b): (T, U)`, `[a, b]:
    /// [T; 2]`, or `S { a }: S`) rather than an anonymous bare `TYPE`.
    ///
    /// Cache the first top-level colon or delimiter for this list. Recovery at a missing
    /// comma can then classify each remaining suffix without looking past it again.
    /// A bare type in a parameter list never has a single `:` (not `::`) at delimiter depth 0
    /// before `,` or `)`. Angle depth is tracked only outside `()`, `[]`, `{}` so `<` in an
    /// array length expression cannot mask a following `:`; `->` and `=>` are skipped together
    /// so their `>` does not close an angle pair.
    pub(crate) fn trait2015_param_is_pattern(&self, scan: &mut TraitParamScan) -> bool {
        if self.inp.kind(self.pos) == SyntaxKind::REF_KW {
            return true;
        }
        if self.pos < scan.boundary {
            return self.inp.kind(scan.boundary) == SyntaxKind::COLON;
        }
        #[cfg(test)]
        {
            scan.scans += 1;
        }
        scan.boundary = self.colon_or_boundary();
        self.inp.kind(scan.boundary) == SyntaxKind::COLON
    }

    /// A trailing alias predicate may start like a type (`where x < N`). Only a
    /// top-level bound colon identifies a generic predicate (`where Foo<A, B>: Copy`).
    pub(crate) fn at_alias_refinement(&self) -> bool {
        self.at(SyntaxKind::WHERE_KW)
            && self.blaze_enabled_at(0)
            && (self.nth(1) == SyntaxKind::PIPE
                || (!matches!(self.nth(1),
                        SyntaxKind::LIFETIME_IDENT | SyntaxKind::FOR_KW | SyntaxKind::CONST_KW
                        | SyntaxKind::SEMICOLON | EOF)
                    && self.inp.kind(self.colon_or_boundary()) != SyntaxKind::COLON))
    }

    fn colon_or_boundary(&self) -> usize {
        let limit = self.inp.len();
        let mut pos = self.pos;
        let (mut paren, mut brack, mut brace, mut angle) = (0usize, 0usize, 0usize, 0usize);
        while pos < limit {
            let kind = self.inp.kind(pos);
            // An unclosed angle in one malformed method must not cause a scan
            // through every later method. Real delimiters cannot cross these ends.
            let outside = paren == 0 && brack == 0 && brace == 0;
            if kind == EOF
                || (kind == SyntaxKind::R_PAREN && paren == 0)
                || (kind == SyntaxKind::R_BRACK && brack == 0)
                || (kind == SyntaxKind::R_CURLY && brace == 0)
                || (kind == SyntaxKind::SEMICOLON && outside)
            {
                break;
            }
            if outside && angle == 0 {
                if kind == SyntaxKind::COLON {
                    if self.inp.is_joint(pos) && self.inp.kind(pos + 1) == SyntaxKind::COLON {
                        pos += 2;
                        continue;
                    }
                    break;
                }
                if kind == SyntaxKind::COMMA {
                    break;
                }
            }
            if kind == SyntaxKind::L_PAREN {
                paren += 1;
            } else if kind == SyntaxKind::R_PAREN {
                paren = paren.saturating_sub(1);
            } else if kind == SyntaxKind::L_BRACK {
                brack += 1;
            } else if kind == SyntaxKind::R_BRACK {
                brack = brack.saturating_sub(1);
            } else if kind == SyntaxKind::L_CURLY {
                brace += 1;
            } else if kind == SyntaxKind::R_CURLY {
                brace = brace.saturating_sub(1);
            } else if matches!(kind, SyntaxKind::MINUS | SyntaxKind::EQ) && self.inp.is_joint(pos)
                && self.inp.kind(pos + 1) == SyntaxKind::R_ANGLE
            {
                pos += 2;
                continue;
            } else if outside {
                if kind == SyntaxKind::L_ANGLE {
                    angle += 1;
                } else if kind == SyntaxKind::R_ANGLE {
                    angle = angle.saturating_sub(1);
                }
            }
            pos += 1;
        }
        pos
    }

    pub(crate) fn contextual_fn_modifier(&self, n: usize) -> Option<(SyntaxKind, crate::FnQualifier)> {
        if self.inp.kind(self.pos + n) != SyntaxKind::IDENT {
            return None;
        }
        let kind = self.inp.contextual_kind(self.pos + n);
        let qualifier = crate::FnQualifier::from_kind(kind)?;
        (qualifier.is_verification()
            || matches!(qualifier, crate::FnQualifier::Pure | crate::FnQualifier::Comptime))
            .then_some((kind, qualifier))
    }

    /// Look past Rust and contextual modifiers for a function. The cursor only moves
    /// forward, so overlapping scans reuse the end of the same modifier run.
    pub(crate) fn is_fn_after_modifiers(&mut self, start_offset: usize) -> bool {
        let limit = self.inp.len();
        let mut pos = (self.pos + start_offset).max(self.modifier_end);
        while pos < limit {
            let kind = self.inp.kind(pos);
            if kind == SyntaxKind::EXTERN_KW {
                pos += 1;
                if pos < limit && self.inp.kind(pos) == SyntaxKind::STRING {
                    pos += 1;
                }
            } else if kind == SyntaxKind::UNSAFE_KW && !self.inp.extensions_at(pos).is_none()
                && self.inp.kind(pos + 1) == SyntaxKind::L_PAREN {
                pos += 2;
                while pos < limit && matches!(self.inp.kind(pos),
                    SyntaxKind::IDENT | SyntaxKind::PIPE | SyntaxKind::COMMA)
                {
                    pos += 1;
                }
                if self.inp.kind(pos) != SyntaxKind::R_PAREN {
                    return false;
                }
                pos += 1;
            } else if crate::FnQualifier::from_kind(kind).is_some()
                || (kind == SyntaxKind::IDENT
                    && crate::FnQualifier::from_kind(self.inp.contextual_kind(pos)).is_some())
            {
                pos += 1;
            } else {
                break;
            }
        }
        self.modifier_end = pos;
        pos < limit && self.inp.kind(pos) == SyntaxKind::FN_KW
    }

    /// Scans a bounded prefix field-view brace list `{a, mut b}` / `{.. - b}` / `{}` starting at
    /// `self.pos + brace_offset` and returns the offset relative to `self.pos` immediately after
    /// the matching `}`. Rejects record types (`{ a: u8 }`) immediately on `:`.
    pub(crate) fn prefix_view_end(&self, brace_offset: usize) -> Option<usize> {
        let limit = self.inp.len();
        let start = self.pos.checked_add(brace_offset)?;
        if start >= limit || self.inp.kind(start) != SyntaxKind::L_CURLY {
            return None;
        }
        let mut pos = start + 1;
        for _ in 0..256 {
            if pos >= limit {
                return None;
            }
            let kind = self.inp.kind(pos);
            if kind == SyntaxKind::R_CURLY {
                return Some((pos + 1) - self.pos);
            }
            if matches!(
                kind,
                SyntaxKind::IDENT
                    | SyntaxKind::INT_NUMBER
                    | SyntaxKind::MUT_KW
                    | SyntaxKind::COMMA
                    | SyntaxKind::MINUS
            ) || (kind == SyntaxKind::FLOAT_NUMBER && !self.inp.extensions_at(pos).is_none()) {
                pos += 1;
            } else if kind == SyntaxKind::DOT && pos + 1 < limit && self.inp.is_joint(pos)
                && self.inp.kind(pos + 1) == SyntaxKind::DOT
            {
                pos += 2;
            } else if kind == SyntaxKind::DOT && !self.inp.extensions_at(pos).is_none() {
                pos += 1;
            } else {
                return None;
            }
        }
        None
    }

    /// Reuse a read-only grammar predicate at a later token with its own extension marks.
    pub(crate) fn test_at(&mut self, offset: usize, predicate: impl FnOnce(&Self) -> bool) -> bool {
        let pos = self.pos.saturating_add(offset);
        if pos >= self.inp.len() {
            return false;
        }
        let saved = core::mem::replace(&mut self.pos, pos);
        let result = predicate(self);
        self.pos = saved;
        result
    }

    /// Bounded token kind lookup at `self.pos + offset` (returns `EOF` past input end).
    pub(crate) fn peek_kind(&self, offset: usize) -> SyntaxKind {
        let pos = self.pos.saturating_add(offset);
        if pos < self.inp.len() { self.inp.kind(pos) } else { EOF }
    }

    /// Whether `self.pos + offset` is an isolated `self` (not followed by `::`).
    pub(crate) fn is_isolated_self_at(&self, offset: usize) -> bool {
        let pos = self.pos.saturating_add(offset);
        let limit = self.inp.len();
        if pos >= limit || self.inp.kind(pos) != SyntaxKind::SELF_KW {
            return false;
        }
        !(pos + 2 < limit
            && self.inp.kind(pos + 1) == SyntaxKind::COLON
            && self.inp.is_joint(pos + 1)
            && self.inp.kind(pos + 2) == SyntaxKind::COLON)
    }

    /// Whether `self.pos + offset` is `<ident_or_wild> :` (single `:`, not `::`).
    pub(crate) fn is_name_before_colon_at(&self, offset: usize) -> bool {
        let pos = self.pos.saturating_add(offset);
        let limit = self.inp.len();
        if pos.saturating_add(1) >= limit {
            return false;
        }
        let name = self.inp.kind(pos);
        if !(name.is_any_identifier() || name == SyntaxKind::UNDERSCORE) {
            return false;
        }
        if self.inp.kind(pos + 1) != SyntaxKind::COLON {
            return false;
        }
        !(pos + 2 < limit
            && self.inp.is_joint(pos + 1)
            && self.inp.kind(pos + 2) == SyntaxKind::COLON)
    }

    /// Look past a parenthesized group without rescanning nested `with` calls.
    pub(crate) fn after_paren(&mut self, offset: usize) -> SyntaxKind {
        let open = self.pos.saturating_add(offset);
        if open < self.paren_base
            || open >= self.inp.len()
            || self.inp.kind(open) != SyntaxKind::L_PAREN
        {
            return EOF;
        }
        if open - self.paren_base >= self.paren_closes.len() {
            // Queries move forward. Each scan ends at the outer close or EOF, so
            // all nested answers are final and a disjoint group can reuse the buffer.
            self.paren_base = open;
            self.paren_closes.clear();
            // Pending openers link backwards through their slots. Only a matched
            // opener points forward, even when the group runs into EOF.
            self.paren_closes.push(open);
            let mut top = open;
            for i in open + 1..self.inp.len() {
                let kind = self.inp.kind(i);
                if kind == EOF {
                    break;
                }
                self.paren_closes.push(top);
                if kind == SyntaxKind::L_PAREN {
                    top = i;
                } else if kind == SyntaxKind::R_PAREN {
                    let previous = core::mem::replace(&mut self.paren_closes[top - open], i);
                    if top == open {
                        break;
                    }
                    top = previous;
                }
            }
        }
        let close = self.paren_closes[open - self.paren_base];
        if close > open { self.inp.kind(close + 1) } else { EOF }
    }

    /// The index of the current token, for [`Parser::curly_closes`].
    pub(crate) fn token_index(&self) -> usize {
        self.pos
    }

    /// Whether a `}` closes the `{` at token `open` before the input ends, each `}` closing the
    /// nearest `{` before it not yet closed, as rustc's token trees pair them.
    pub(crate) fn curly_closes(&mut self, open: usize) -> bool {
        let inp = self.inp;
        if open >= inp.len() {
            return false;
        }
        let closed = self
            .closed_curlies
            .get_or_insert_with(|| -> Cow<'t, [u64]> { Cow::Owned(closed_curlies(inp)) });
        let word = match *closed {
            Cow::Borrowed(bits) => bits[open >> 6],
            Cow::Owned(ref bits) => bits[open >> 6],
        };
        (word >> (open & 63)) & 1 != 0
    }

    /// Counts one step that consumed no token, and panics when there have been too many: the
    /// grammar is in a loop that makes no progress.
    #[inline]
    fn step(&mut self) {
        assert!(crate::wide(self.steps) < PARSER_STEP_LIMIT, "the parser seems stuck");
        self.steps += 1;
    }

    /// Runs `parse` one recursion level deeper, returning `Some(result)` while below
    /// [`PARSER_DEPTH_LIMIT`], or `None` without calling `parse` once the limit is reached.
    #[inline]
    pub(crate) fn with_depth<R>(
        &mut self,
        parse: impl FnOnce(&mut Parser<'t, S>) -> R,
    ) -> Option<R> {
        if self.depth >= PARSER_DEPTH_LIMIT {
            return None;
        }
        self.depth += 1;
        let out = parse(self);
        self.depth -= 1;
        Some(out)
    }

    /// Runs `parse` one recursion level deeper, or runs `on_limit` if [`PARSER_DEPTH_LIMIT`] has
    /// been reached. Passes `state` (such as an owned [`Marker`]) linearly to whichever branch
    /// runs.
    #[inline]
    pub(crate) fn with_depth_or<T, R>(
        &mut self,
        state: T,
        parse: impl FnOnce(&mut Parser<'t, S>, T) -> R,
        on_limit: impl FnOnce(&mut Parser<'t, S>, T) -> R,
    ) -> R {
        if self.depth >= PARSER_DEPTH_LIMIT {
            return on_limit(self, state);
        }
        self.depth += 1;
        let out = parse(self, state);
        self.depth -= 1;
        out
    }

    /// Whether the current token starts a fragment a macro transcribed, which goes on no
    /// expression before it.
    pub(crate) fn at_fragment_start(&self) -> bool {
        self.inp.is_fragment_start(self.pos)
    }

    /// Checks if the current token is `kind`.
    pub(crate) fn at(&self, kind: SyntaxKind) -> bool {
        self.nth_at(0, kind)
    }

    // EOF never occurs inside a composite. Recognition and consumption use the same parts.
    fn composite(kind: SyntaxKind) -> [SyntaxKind; 3] {
        static PARTS: [[SyntaxKind; 3]; SyntaxKind::__LAST.index() + 1] = {
            let mut parts = [[EOF; 3]; SyntaxKind::__LAST.index() + 1];
            parts[SyntaxKind::MINUSEQ.index()] = [SyntaxKind::MINUS, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::THIN_ARROW.index()] = [SyntaxKind::MINUS, SyntaxKind::R_ANGLE, EOF];
            parts[SyntaxKind::COLON2.index()] = [SyntaxKind::COLON, SyntaxKind::COLON, EOF];
            parts[SyntaxKind::NEQ.index()] = [SyntaxKind::BANG, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::DOT2.index()] = [SyntaxKind::DOT, SyntaxKind::DOT, EOF];
            parts[SyntaxKind::STAREQ.index()] = [SyntaxKind::STAR, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::SLASHEQ.index()] = [SyntaxKind::SLASH, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::AMP2.index()] = [SyntaxKind::AMP, SyntaxKind::AMP, EOF];
            parts[SyntaxKind::AMPEQ.index()] = [SyntaxKind::AMP, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::PERCENTEQ.index()] = [SyntaxKind::PERCENT, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::CARETEQ.index()] = [SyntaxKind::CARET, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::PLUSEQ.index()] = [SyntaxKind::PLUS, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::SHL.index()] = [SyntaxKind::L_ANGLE, SyntaxKind::L_ANGLE, EOF];
            parts[SyntaxKind::LTEQ.index()] = [SyntaxKind::L_ANGLE, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::EQ2.index()] = [SyntaxKind::EQ, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::FAT_ARROW.index()] = [SyntaxKind::EQ, SyntaxKind::R_ANGLE, EOF];
            parts[SyntaxKind::GTEQ.index()] = [SyntaxKind::R_ANGLE, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::SHR.index()] = [SyntaxKind::R_ANGLE, SyntaxKind::R_ANGLE, EOF];
            parts[SyntaxKind::PIPEEQ.index()] = [SyntaxKind::PIPE, SyntaxKind::EQ, EOF];
            parts[SyntaxKind::PIPE2.index()] = [SyntaxKind::PIPE, SyntaxKind::PIPE, EOF];
            parts[SyntaxKind::PIPE_GT.index()] = [SyntaxKind::PIPE, SyntaxKind::R_ANGLE, EOF];
            parts[SyntaxKind::DOT3.index()] = [SyntaxKind::DOT, SyntaxKind::DOT, SyntaxKind::DOT];
            parts[SyntaxKind::DOT2EQ.index()] = [SyntaxKind::DOT, SyntaxKind::DOT, SyntaxKind::EQ];
            parts[SyntaxKind::SHLEQ.index()] =
                [SyntaxKind::L_ANGLE, SyntaxKind::L_ANGLE, SyntaxKind::EQ];
            parts[SyntaxKind::SHREQ.index()] =
                [SyntaxKind::R_ANGLE, SyntaxKind::R_ANGLE, SyntaxKind::EQ];
            parts
        };
        PARTS[kind.index()]
    }

    pub(crate) fn nth_at(&self, n: usize, kind: SyntaxKind) -> bool {
        let [first, second, third] = Self::composite(kind);
        if first == EOF {
            return self.nth(n) == kind;
        }
        if third != EOF {
            return self.at_composite3(n, first, second, third);
        }
        self.at_composite2(n, first, second)
    }

    /// Consume the next token if `kind` matches.
    pub(crate) fn eat(&mut self, kind: SyntaxKind) -> bool {
        if kind == EOF || !self.at(kind) {
            return false;
        }
        let [first, _, third] = Self::composite(kind);
        let n_raw_tokens = if first == EOF { 1 } else if third == EOF { 2 } else { 3 };
        self.do_bump(kind, n_raw_tokens);
        true
    }

    pub(crate) fn eat_contextual_kw(&mut self, kind: SyntaxKind) -> bool {
        if !self.at_contextual_kw(kind) {
            return false;
        }
        self.bump_remap(kind);
        true
    }

    /// This consumes the next token as an identifier, even if it is a strict keyword.
    pub(crate) fn bump_remap_any_ident(&mut self) {
        assert!(self.current().is_any_identifier());
        self.bump_remap(SyntaxKind::IDENT);
    }

    fn at_composite2(&self, n: usize, k1: SyntaxKind, k2: SyntaxKind) -> bool {
        self.nth(n) == k1
            && self.inp.kind(self.pos + n + 1) == k2
            && self.inp.is_joint(self.pos + n)
    }

    fn at_composite3(&self, n: usize, k1: SyntaxKind, k2: SyntaxKind, k3: SyntaxKind) -> bool {
        self.nth(n) == k1
            && self.inp.kind(self.pos + n + 1) == k2
            && self.inp.kind(self.pos + n + 2) == k3
            && self.inp.is_joint(self.pos + n)
            && self.inp.is_joint(self.pos + n + 1)
    }

    /// Checks if the current token is in `kinds`.
    pub(crate) fn at_ts(&self, kinds: TokenSet) -> bool {
        kinds.contains(self.current())
    }

    /// Checks if the current token is contextual keyword `kw`.
    pub(crate) fn at_contextual_kw(&self, kw: SyntaxKind) -> bool {
        self.inp.contextual_kind(self.pos) == kw
    }

    /// Checks if the nth token is contextual keyword `kw`.
    pub(crate) fn nth_at_contextual_kw(&self, n: usize, kw: SyntaxKind) -> bool {
        self.inp.contextual_kind(self.pos + n) == kw
    }

    /// Starts a new node in the syntax tree. All nodes and tokens
    /// consumed between the `start` and the corresponding `Marker::complete`
    /// belong to the same node.
    pub(crate) fn start(&mut self) -> Marker {
        self.step();
        let at = self.at_token();
        Marker::new(self.sink.start(at))
    }

    /// Starts a node that will be completed as `kind`, a list whose children are items,
    /// variants or fields ([`Sink::start_list`]): never abandoned, never preceded.
    pub(crate) fn start_list(&mut self, kind: SyntaxKind) -> Marker {
        self.step();
        let at = self.at_token();
        Marker::new(self.sink.start_list(kind, at))
    }

    /// Consume the next token. Panics if the parser isn't currently at `kind`.
    pub(crate) fn bump(&mut self, kind: SyntaxKind) {
        assert!(self.eat(kind));
    }

    /// Advances the parser by one token
    pub(crate) fn bump_any(&mut self) {
        let kind = self.nth(0);
        if kind == EOF {
            self.step();
            return;
        }
        self.do_bump(kind, 1);
    }

    /// A tuple projection lexed as `0.` supplies the dot before the next field.
    pub(crate) fn float_ends_in_dot(&self) -> bool {
        self.at(SyntaxKind::FLOAT_NUMBER) && !self.inp.is_joint(self.pos)
    }

    /// Advances the parser by one token
    pub(crate) fn split_float(&mut self, mut marker: Marker) -> (bool, Marker) {
        assert!(self.at(SyntaxKind::FLOAT_NUMBER));
        // `<something>.0.1`: a node is opened around `marker`'s, which ends inside the token;
        // `<something>. 0. 1`: the return value makes the caller emulate a dot.
        // The sink splits the token ([`Sink::split_float`]).
        let ends_in_dot = self.float_ends_in_dot();
        if !ends_in_dot {
            // The node opened around `marker`'s is a step, as every started node is.
            self.step();
        }
        // Emit any position-limit error before the split. The event driver
        // consumes the field's Finish immediately after FloatSplitHack.
        let at = self.at_token();
        self.advance(1);
        marker.pos = self.sink.split_float(marker.pos, ends_in_dot, at);
        (ends_in_dot, marker)
    }

    /// Advances the parser by one token, remapping its kind.
    /// This is useful to create contextual keywords from
    /// identifiers. For example, the lexer creates a `union`
    /// *identifier* token, but the parser remaps it to the
    /// `union` keyword, and keyword is what ends up in the
    /// final tree.
    pub(crate) fn bump_remap(&mut self, kind: SyntaxKind) {
        if self.nth(0) == EOF {
            self.step();
            return;
        }
        self.do_bump(kind, 1);
    }

    /// Emit error with the `message`
    /// FIXME: this should be much more fancy and support
    /// structured errors with spans and notes, like rustc
    /// does.
    ///
    /// A failed [`Parser::expect_token`] and every path of [`Parser::err_recover`] come through
    /// here, so each counts as a step.
    /// A fixed message is kept borrowed; only a formatted one is an owned `String`.
    pub(crate) fn error<T: Into<Message>>(&mut self, message: T) {
        self.step();
        let at = self.at_token();
        self.sink.error(message.into(), at);
    }

    /// A token tree missing only its root closer at EOF has its own diagnostic,
    /// independent of an enclosing attribute's bracket. Keep flat and nested
    /// trees alike when their inner delimiters were all balanced.
    pub(crate) fn close_token_tree_root(&mut self, kind: SyntaxKind) {
        if self.at(EOF) && !self.flags.has(ParserFlags::UNWIND_REPORTED) {
            self.expect_token(kind);
        } else {
            self.unwind_closer(kind);
        }
    }

    /// Each call retires a marker. Only the innermost missing closer at a
    /// given token counts as an error, even when an outer delimiter matches.
    pub(crate) fn unwind_closer(&mut self, kind: SyntaxKind) {
        if self.eat(kind) || self.flags.has(ParserFlags::UNWIND_REPORTED) {
            return;
        }
        self.flags.set(ParserFlags::UNWIND_REPORTED, true);
        self.error(format!("expected {kind:?}"));
    }

    /// Consume the next token if it is `kind` or emit an error
    /// otherwise.
    pub(crate) fn expect_token(&mut self, kind: SyntaxKind) -> bool {
        if self.eat(kind) {
            return true;
        }
        self.error(format!("expected {kind:?}")); // alloc: a syntax error, an error path
        false
    }

    /// Create an error node and consume the next token.
    /// A `{` some `}` closes is taken with everything up to that `}`, each pair inside it in a
    /// node of its own, so every pair of braces is the first and last child of one node.
    pub(crate) fn err_and_bump(&mut self, message: &'static str) {
        let m = self.start();
        self.error(message);
        // An outline lexer can give us a whole balanced body as one token.
        // Its closing brace is inside the token, even on a recovery path.
        if self.at(SyntaxKind::L_CURLY) && self.at_contextual_kw(SyntaxKind::LAZY_BODY) {
            self.bump_lazy(SyntaxKind::BLOCK_EXPR, 1);
        } else if self.at(SyntaxKind::L_CURLY) && self.curly_closes(self.pos) {
            // Every `{` after a closed one is closed before it: a stack pairs them.
            let mut inner = Vec::new(); // alloc: an error path, one marker a nested pair
            self.bump_any();
            loop {
                if self.at(SyntaxKind::L_CURLY) && self.at_contextual_kw(SyntaxKind::LAZY_BODY) {
                    self.bump_lazy(SyntaxKind::BLOCK_EXPR, 1);
                } else if self.at(SyntaxKind::L_CURLY) {
                    inner.push(self.start());
                    self.bump_any();
                } else if self.at(SyntaxKind::R_CURLY) {
                    self.bump_any();
                    match inner.pop() {
                        Some(pair) => {
                            pair.complete(self, ERROR);
                        }
                        None => break,
                    }
                } else {
                    self.bump_any();
                }
            }
        } else {
            self.bump_any();
        }
        m.complete(self, ERROR);
    }

    /// Create an error node and consume the next token unless it is in the recovery set.
    ///
    /// Returns true if recovery kicked in.
    pub(crate) fn err_recover(&mut self, message: &'static str, recovery: TokenSet) -> bool {
        if matches!(self.current(), SyntaxKind::L_CURLY | SyntaxKind::R_CURLY) {
            self.error(message);
            return true;
        }

        if self.at_ts(recovery) {
            self.error(message);
            return true;
        }

        let m = self.start();
        self.error(message);
        self.bump_any();
        m.complete(self, ERROR);
        false
    }

    fn do_bump(&mut self, kind: SyntaxKind, n_raw_tokens: u8) {
        self.sink.token(kind, n_raw_tokens);
        self.advance(usize::from(n_raw_tokens));
    }

    pub(crate) fn current_edition(&self) -> Edition {
        self.inp.edition(self.pos)
    }

    /// Whether token `n` from here, a `uniq`, is of a crate that says `#![blaze::uniq]`
    /// ([`crate::Extensions::uniq`]): only then does `grammar/uniq.rs` take it as a keyword.
    /// Asked of the `uniq` itself, so one a macro of another crate wrote keeps that crate's
    /// reading wherever it is expanded.
    pub(crate) fn uniq_gate(&self, n: usize) -> bool {
        self.inp.extensions_at(self.pos + n).uniq()
    }
}

/// See [`Parser::start`].
pub(crate) struct Marker {
    pos: u32,
    /// Completed, abandoned or taken by `extend_to` or `split_float`: dropping it is fine.
    done: bool,
}

impl Drop for Marker {
    #[inline]
    fn drop(&mut self) {
        if !self.done && !std::thread::panicking() {
            panic!("Marker must be either completed or abandoned");
        }
    }
}

impl Marker {
    fn new(pos: u32) -> Marker {
        Marker { pos, done: false }
    }

    /// Disarms the drop check and hands back the marker's event index so an iterative grammar
    /// loop can store pending markers in a flat `u32` scratch stack.
    pub(crate) fn into_raw(mut self) -> u32 {
        self.done = true;
        self.pos
    }

    /// Reconstructs a live [`Marker`] from an index returned by [`Marker::into_raw`].
    pub(crate) fn from_raw(pos: u32) -> Marker {
        Marker::new(pos)
    }

    /// Finishes the syntax tree node and assigns `kind` to it,
    /// and mark the create a `CompletedMarker` for possible future
    /// operation like `.precede()` to deal with forward_parent.
    pub(crate) fn complete<S: Sink>(mut self, p: &mut Parser<'_, S>, kind: SyntaxKind) -> CompletedMarker {
        self.done = true;
        let at = p.at_token();
        let done = p.sink.complete(self.pos, kind, at);
        CompletedMarker::new(done.start, done.end, kind)
    }

    /// Abandons the syntax tree node. All its children
    /// are attached to its parent instead.
    pub(crate) fn abandon<S: Sink>(mut self, p: &mut Parser<'_, S>) {
        self.done = true;
        p.sink.abandon(self.pos, p.at_token());
    }
}

pub(crate) struct CompletedMarker {
    start_pos: u32,
    end_pos: u32,
    kind: SyntaxKind,
}

impl CompletedMarker {
    fn new(start_pos: u32, end_pos: u32, kind: SyntaxKind) -> Self {
        CompletedMarker { start_pos, end_pos, kind }
    }

    /// This method allows to create a new node which starts
    /// *before* the current one. That is, parser could start
    /// node `A`, then complete it, and then after parsing the
    /// whole `A`, decide that it should have started some node
    /// `B` before starting `A`. `precede` allows to do exactly
    /// that. See also docs about
    /// [`Event::Start::forward_parent`](crate::event::Event::Start::forward_parent).
    ///
    /// Given completed events `[START, FINISH]` and its corresponding
    /// `CompletedMarker(pos: 0, _)`.
    /// Append a new `START` events as `[START, FINISH, NEWSTART]`,
    /// then mark `NEWSTART` as `START`'s parent with saving its relative
    /// distance to `NEWSTART` into forward_parent(=2 in this case);
    pub(crate) fn precede<S: Sink>(self, p: &mut Parser<'_, S>) -> Marker {
        p.step();
        let at = p.at_token();
        Marker::new(p.sink.precede(self.start_pos, at))
    }

    /// Extends this completed marker *to the left* up to `m`.
    pub(crate) fn extend_to<S: Sink>(mut self, p: &mut Parser<'_, S>, mut m: Marker) -> CompletedMarker {
            m.done = true;
            self.start_pos = p.sink.extend_to(self.start_pos, m.pos);
            self
        }

    pub(crate) fn kind(&self) -> SyntaxKind {
        self.kind
    }

    pub(crate) fn last_token<S: Sink>(&self, p: &Parser<'_, S>) -> Option<SyntaxKind> {
        p.sink.last_token(self.end_pos, p.inp)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        EOF, ERROR, Edition, EventSink, PARSER_STEP_LIMIT, Parser, SyntaxKind, TokenSet, Tokens,
        TraitParamScan,
    };
    use crate::Input;

    fn input(kinds: &[SyntaxKind]) -> Input {
        let mut input = Input::with_capacity(kinds.len());
        for &kind in kinds {
            input.push(kind, Edition::CURRENT);
        }
        input
    }

    #[test]
    fn paren_lookahead_indexes_only_the_requested_group() {
        let tokens = input(&[
            SyntaxKind::COMMA,
            SyntaxKind::IDENT,
            SyntaxKind::L_PAREN,
            SyntaxKind::L_PAREN,
            SyntaxKind::R_PAREN,
            SyntaxKind::R_PAREN,
            SyntaxKind::COMMA,
            SyntaxKind::IDENT, SyntaxKind::L_PAREN, SyntaxKind::R_PAREN, SyntaxKind::L_CURLY,
        ]);
        let mut p = Parser::chunk((&tokens).into(), false, 1, EventSink::for_tokens(10), None);
        assert_eq!(p.paren_closes.capacity(), 0);
        assert_eq!(p.after_paren(1), SyntaxKind::COMMA);
        assert_eq!(p.paren_base, 2);
        assert_eq!(p.paren_closes.len(), 4);
        assert_eq!(p.after_paren(2), SyntaxKind::R_PAREN);
        assert_eq!(p.paren_base, 2);
        assert_eq!(p.after_paren(7), SyntaxKind::L_CURLY);
        assert_eq!(p.paren_base, 8);
        assert_eq!(p.paren_closes.len(), 2);
    }

    #[test]
    fn unfinished_parens_keep_completed_inner_matches() {
        let tokens = input(&[
            SyntaxKind::L_PAREN,
            SyntaxKind::L_PAREN,
            SyntaxKind::L_PAREN,
            SyntaxKind::R_PAREN,
            SyntaxKind::COMMA
        ]);
        let mut p = Parser::new(&tokens);
        assert_eq!(p.after_paren(0), EOF);
        assert_eq!(p.after_paren(1), EOF);
        assert_eq!(p.after_paren(2), SyntaxKind::COMMA);
    }

    #[test]
    fn nested_comptime_blocks_restore_the_enclosing_mode() {
        let tokens = input(&[]);
        let mut p = Parser::new(&tokens);
        p.with_comptime_for(|p| {
            p.with_comptime_for(|p| assert!(p.in_comptime_for()));
            assert!(p.in_comptime_for());
            p.without_comptime_for(|p| assert!(!p.in_comptime_for()));
            assert!(p.in_comptime_for());
        });
        assert!(!p.in_comptime_for());
    }

    #[test]
    fn missing_closers_share_one_step_per_position() {
        let tokens = input(&[SyntaxKind::R_BRACK, SyntaxKind::R_CURLY]);
        let mut p = Parser::new(&tokens);
        for closer in [SyntaxKind::R_BRACK, SyntaxKind::R_CURLY] {
            p.unwind_closer(SyntaxKind::R_PAREN);
            p.unwind_closer(SyntaxKind::R_PAREN);
            assert_eq!(p.steps, 1);
            p.unwind_closer(closer);
            assert_eq!(p.steps, 0);
        }
        assert!(p.at(EOF));
        assert_eq!(p.finish().1.len(), 2);
    }

    #[test]
    fn unclosed_generic_does_not_scan_later_trait_methods() {
        let tokens = input(&[
            SyntaxKind::IDENT,
            SyntaxKind::L_ANGLE,
            SyntaxKind::IDENT,
            SyntaxKind::R_PAREN,
            SyntaxKind::SEMICOLON,
            SyntaxKind::FN_KW,
            SyntaxKind::IDENT,
            SyntaxKind::L_PAREN,
            SyntaxKind::IDENT,
            SyntaxKind::COLON,
        ]);
        let parser = Parser::new(&tokens);
        let mut scan = TraitParamScan::default();
        assert!(!parser.trait2015_param_is_pattern(&mut scan));
        assert_eq!(scan.boundary, 3);
    }

    #[test]
    fn missing_commas_share_one_scan_per_trait_parameter_range() {
        let tokens = input(&[
            SyntaxKind::IDENT, SyntaxKind::IDENT, SyntaxKind::COMMA,
            SyntaxKind::IDENT, SyntaxKind::IDENT, SyntaxKind::COLON,
        ]);
        let mut parser = Parser::new(&tokens);
        let mut scan = TraitParamScan::default();
        for pattern in [false, true] {
            for _ in 0..2 {
                assert_eq!(parser.trait2015_param_is_pattern(&mut scan), pattern);
                parser.bump_any();
            }
            parser.bump_any();
        }
        assert_eq!(scan.scans, 2);
    }

    #[test]
    fn recovery_skips_self_closed_bodies_without_waiting_for_another_brace() {
        let mut words = [Tokens::EOF_WORD; 5 + Tokens::PAD];
        let body = crate::word(SyntaxKind::L_CURLY, SyntaxKind::LAZY_BODY, Edition::CURRENT);
        words[0] = body;
        words[1] = crate::word(SyntaxKind::L_CURLY, EOF, Edition::CURRENT);
        words[2] = body;
        words[3] = crate::word(SyntaxKind::R_CURLY, EOF, Edition::CURRENT);
        words[4] = crate::word(SyntaxKind::SEMICOLON, EOF, Edition::CURRENT);
        let mut parser = Parser::new_outline(Tokens::new(&words, false));
        parser.err_and_bump("bad body");
        assert_eq!(parser.token_index(), 1);
        parser.err_and_bump("bad group");
        assert_eq!(parser.token_index(), 4);

        let Some(tree) =
            crate::grammar::reparser::<EventSink>(
                SyntaxKind::TOKEN_TREE,
                Some(SyntaxKind::L_CURLY),
                None
            )
        else {
            panic!("braced token tree reparser");
        };
        let mut parser = Parser::new_outline(Tokens::new(&words, false));
        tree(&mut parser);
        assert_eq!(parser.token_index(), 1);
        tree(&mut parser);
        assert_eq!(parser.token_index(), 4);
        assert!(parser.at(SyntaxKind::SEMICOLON));
        assert!(parser.finish().1.is_empty());

        // Input::push also accepts an explicit EOF. A close after it cannot
        // be reached by bump_any, so it must not certify the open before it.
        let tokens = input(&[SyntaxKind::L_CURLY, EOF, SyntaxKind::R_CURLY]);
        let mut parser = Parser::new(&tokens);
        parser.err_and_bump("unfinished group");
        assert_eq!(parser.token_index(), 1);
    }

    #[test]
    #[should_panic(expected = "Marker must be either completed or abandoned")]
    fn a_marker_dropped_unfinished_panics() {
        let input = input(&[SyntaxKind::SEMICOLON]);
        let mut p = Parser::new(&input);
        let _m = p.start();
    }

    #[test]
    fn a_finished_marker_drops_quietly() {
        let input = input(&[SyntaxKind::SEMICOLON, SyntaxKind::SEMICOLON]);
        let mut p = Parser::new(&input);
        let m = p.start();
        p.bump(SyntaxKind::SEMICOLON);
        let done = m.complete(&mut p, ERROR);
        p.start().abandon(&mut p);
        let m = done.precede(&mut p);
        let outer = p.start();
        p.bump(SyntaxKind::SEMICOLON);
        outer.complete(&mut p, ERROR).extend_to(&mut p, m);
        assert_eq!(p.finish().0.len(), 7);
    }

    #[test]
    fn kind_tests_are_not_steps() {
        let input = input(&[SyntaxKind::SEMICOLON]);
        let p = Parser::new(&input);
        for _ in 0..=PARSER_STEP_LIMIT {
            assert_eq!(p.current(), SyntaxKind::SEMICOLON);
            assert!(p.nth_at(1, EOF));
        }
    }

    #[test]
    #[should_panic(expected = "the parser seems stuck")]
    fn starting_nodes_without_consuming_a_token_is_stuck() {
        let input = input(&[SyntaxKind::SEMICOLON]);
        let mut p = Parser::new(&input);
        loop {
            p.start().abandon(&mut p);
        }
    }

    #[test]
    #[should_panic(expected = "the parser seems stuck")]
    fn bumping_at_eof_is_stuck() {
        let input = input(&[]);
        let mut p = Parser::new(&input);
        loop {
            p.bump_any();
        }
    }

    #[test]
    #[should_panic(expected = "the parser seems stuck")]
    fn failing_to_expect_is_stuck() {
        let input = input(&[SyntaxKind::SEMICOLON]);
        let mut p = Parser::new(&input);
        let Ok(limit) = u32::try_from(PARSER_STEP_LIMIT) else {
            panic!("parser step limit exceeds u32");
        };
        p.steps = limit - 1;
        assert!(!p.expect_token(SyntaxKind::COMMA));
        p.expect_token(SyntaxKind::COMMA);
    }

    #[test]
    #[should_panic(expected = "the parser seems stuck")]
    fn recovering_at_the_recovery_set_is_stuck() {
        let input = input(&[SyntaxKind::SEMICOLON]);
        let mut p = Parser::new(&input);
        let Ok(limit) = u32::try_from(PARSER_STEP_LIMIT) else {
            panic!("parser step limit exceeds u32");
        };
        p.steps = limit - 1;
        assert!(p.err_recover("x", TokenSet::new(&[SyntaxKind::SEMICOLON])));
        p.err_recover("x", TokenSet::new(&[SyntaxKind::SEMICOLON]));
    }

    #[test]
    fn a_consumed_token_resets_the_count() {
        let input = input(&[SyntaxKind::SEMICOLON, SyntaxKind::SEMICOLON]);
        let mut p = Parser::new(&input);
        for _ in 0..2 {
            for _ in 1..PARSER_STEP_LIMIT {
                p.start().abandon(&mut p);
            }
            p.bump(SyntaxKind::SEMICOLON);
        }
        assert_eq!(p.current(), EOF);
    }
}
