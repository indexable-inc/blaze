//! The parser's steps to the machine's events: each step's tokens found in the lexer's
//! (trivia skipped), given as one token of the step's kind over their range, shifted by
//! `base` (where the parsed text starts in the item), so every range is the item's. A body's
//! macro call, when the feed has an expander, is expanded where it closes and its
//! expansion's parse fed next, its words' ranges those [`Machine::append_expansion`] gave.

use blaze_expand::origin_column::OriginsRef;
use blaze_own::{Alloc, cap::Vec};
use blaze_surface::Range;
use parser::{LexedStr, OutlineStep, Output, Reparser, Step, SyntaxKind, Tokens};

use crate::record::opaque::{ENDS_IN_DOT, FLOAT_SPLIT, OpaqueEvent, PARSE_ERROR};
use crate::scratch::{Guarded, guard, vector};
use crate::{MacroPlace, RangeU32, ZirFile, ZirInst, ZirTag, ZirView, inst_flags};
use super::expand::{BodyCall, BodyOut, EXPANSION_BUDGET, EXPANSION_DEPTH, Expand, Expansion, LocalMacro};
use super::form::Why;
use super::machine::{Machine, Mode};
use super::{Cfg, Need, ValueNames, ZirBody};

/// Where the feed is in the lexer's tokens.
struct Cursor<'l, 't> {
    lexed: &'l LexedStr<'t>,
    pos: usize,
    offset: u32,
    base: u32,
}

impl Cursor<'_, '_> {
    fn len(&self, at: usize) -> u32 {
        u32::try_from(self.lexed.text_len(at)).expect("a token of an item under 4 GiB")
    }

    fn skip_trivia(&mut self) {
        while self.pos < self.lexed.len() && self.lexed.kind(self.pos).is_trivia() {
            self.offset += self.len(self.pos);
            self.pos += 1;
        }
    }

    /// Takes `n` input tokens (a composite token is several, joint): their range.
    fn take(&mut self, n: u32) -> Range {
        self.skip_trivia();
        let start = self.offset;
        for i in 0..n {
            if i > 0 {
                self.skip_trivia();
            }
            assert!(self.pos < self.lexed.len(), "the parser took a token past the lexer's last");
            self.offset += self.len(self.pos);
            self.pos += 1;
        }
        Range::new(self.base + start, self.base + self.offset)
    }
}

/// Feeds `output`, the parse of `lexed`, to `m`. A macro call met is kept as a macro call
/// node: this feed has no expander (an expanding feed's own nested ones, `format_args!`'s
/// arguments, are not expanded either).
pub(crate) fn feed(m: &mut Machine<'_, '_, '_, '_>, lexed: &LexedStr<'_>, output: &Output, base: u32) {
    run(m, output, lexed_toks(lexed, base), None);
}

/// The lexer's tokens of `lexed` from its first, their ranges shifted by `base`.
fn lexed_toks<'l, 't, 's>(lexed: &'l LexedStr<'t>, base: u32) -> Toks<'l, 't, 's> {
    assert!(u32::try_from(lexed.as_str().len()).is_ok(), "an item of over 4 GiB: ranges are u32 pairs");
    Toks::Lexed(Cursor { lexed, pos: 0, offset: 0, base })
}

/// Feeds `output`, the parse of an item macro's expansion read as words (`ranges`, each
/// word's range in the machine's text), to `m`, each body macro call in it expanded through
/// `expand` when there is one: the expansion's `$crate` and its other words are read as the
/// expander wrote them, never lexed again from text.
pub(crate) fn feed_words<'s>(m: &mut Machine<'_, '_, '_, 's>, output: &Output, ranges: &[Range], expand: Option<&mut dyn Expand>) {
    m.expanding = expand.is_some();
    run(m, output, Toks::Supplied { ranges, pos: 0 }, expand);
    m.expanding = false;
}

/// Feeds `output`, the parse of a text's input words, to `m`: `ranges` is each word's range in
/// the text (the column [`parser::LexedStr::each_input_token`] gives beside the words), `end` the
/// text's length. A step takes its range from the column in one step, never walking the trivia
/// between its tokens; what it takes is [`Cursor::take`]'s on the same text (a take of no token
/// is where the next token starts, or the text's end past the last).
pub(crate) fn feed_input<'s>(m: &mut Machine<'_, '_, '_, 's>, output: &Output, ranges: Guarded<'s, Vec<Range>>, end: u32) {
    run(m, output, Toks::Input { ranges, pos: 0, end }, None);
}

/// Feeds `output`, the parse of `lexed`, to `m`, expanding each body macro call through
/// `expand` and feeding its expansion's parse in place: one stack of the parses open, the
/// item's at the bottom, never a recursion.
pub(crate) fn feed_expanding(
    m: &mut Machine<'_, '_, '_, '_>,
    lexed: &LexedStr<'_>,
    output: &Output,
    base: u32,
    expand: &mut dyn Expand,
) {
    m.expanding = true;
    run(m, output, lexed_toks(lexed, base), Some(expand));
    m.expanding = false;
}

/// The tokens a parse's steps take: the lexer's of a text, or an expansion's words.
enum Toks<'l, 't, 'a> {
    Lexed(Cursor<'l, 't>),
    /// The base parse borrows its caller's words for the duration of the feed.
    Supplied { ranges: &'l [Range], pos: usize },
    /// A nested expansion owns its ranges until its level closes.
    Words { ranges: Guarded<'a, Vec<Range>>, pos: usize },
    /// A text's input words' ranges ([`feed_input`]), the next word, and the text's length.
    Input { ranges: Guarded<'a, Vec<Range>>, pos: usize, end: u32 },
    Zir(ZirTokens<'t>),
}

impl Toks<'_, '_, '_> {
    fn take(&mut self, n: u32) -> Range {
        match self {
            Toks::Lexed(cursor) => cursor.take(n),
            Toks::Supplied { ranges, pos } => take_words(ranges, pos, n),
            Toks::Words { ranges, pos } => take_words(ranges, pos, n),
            Toks::Input { ranges, pos, end } => {
                let n = n as usize;
                assert!(*pos + n <= ranges.len(), "the parser took a token past the lexer's last");
                let range = match n {
                    0 => ranges.get(*pos).map_or(Range::new(*end, *end), |r| Range::new(r.start, r.start)),
                    _ => Range::new(ranges[*pos].start, ranges[*pos + n - 1].end),
                };
                *pos += n;
                range
            }
            Toks::Zir(cursor) => cursor.take(n),
        }
    }
}

fn take_words(ranges: &[Range], pos: &mut usize, n: u32) -> Range {
    let n = n as usize;
    assert!(*pos + n <= ranges.len(), "the parser took a word past an expansion's last");
    let range = match n {
        0 => ranges.get(*pos).map_or(Range::new(0, 0), |r| Range::new(r.start, r.start)),
        _ => Range::new(ranges[*pos].start, ranges[*pos + n - 1].end),
    };
    *pos += n;
    range
}

struct Level<'l, 't, 'a> {
    // The caller's next closing node ends in its own text, even when
    // there is no intervening token after a nested expansion.
    caller_end: u32,
    output: Output,
    at: usize,
    toks: Toks<'l, 't, 'a>,
}

// Both machine stacks use cap::Vec::push under the scratch allocator, which reserves
// on growth. Feed each event once, including lazy replays and nested expansions.
fn run<'s>(m: &mut Machine<'_, '_, '_, 's>, output: &Output, mut toks: Toks<'_, '_, 's>, expand: Option<&mut dyn Expand>) {
    let mut at = 0;
    run_events(m, expand, |m| {
        let Some((step, next)) = output.step(at) else { return false };
        at = next;
        apply(m, step, &mut toks);
        true
    });
}

fn run_events<'s>(
    m: &mut Machine<'_, '_, '_, 's>,
    mut expand: Option<&mut dyn Expand>,
    mut base: impl FnMut(&mut Machine<'_, '_, '_, 's>) -> bool,
) {
    let scratch = m.scratch_allocator();
    let alloc = m.allocator();
    let mut levels = vector::<Level<'_, '_, 's>>(scratch);
    // The public BodyCall borrows a contiguous stack. Keep its prefix across
    // calls, borrowing item text directly. Marks and generated names need
    // stable storage because expansion appends can move the machine's buffers.
    let mut starts = vector::<u32>(scratch);
    let mut bytes = vector::<u8>(scratch);
    if expand.is_some() && !m.out.buffers.0.mark_starts.is_empty() {
        with alloc = scratch {
            starts.extend_from_slice(&m.out.buffers.0.mark_starts);
            bytes.extend_from_slice(&m.out.buffers.0.mark_bytes);
        }
    }
    let generated = guard(blaze_own::cap::SharedSegs::new(), scratch);
    let mut locals = vector::<LocalMacro<'_>>(scratch);
    // The calls this body has run, every nesting counted: past the budget, a call is refused.
    let mut spent = 0u32;
    loop {
        if let Some(Level { output, at, toks, caller_end }) = levels.last_mut() {
            let Some((step, next)) = output.step(*at) else {
                m.last_end = *caller_end;
                levels.pop();
                continue;
            };
            *at = next;
            apply(m, step, toks);
        } else if !base(m) {
            break;
        }
        // Observe pops even between calls. A later sibling may reuse the
        // same stack depth for a different definition.
        if locals.len() > m.local_macro_count() {
            locals.truncate(m.local_macro_count());
        }
        let Some(request) = m.take_request() else { continue };
        let Some(expand) = expand.as_deref_mut() else {
            m.unexpanded(request, Why::Kind);
            continue;
        };
        if levels.len() >= EXPANSION_DEPTH as usize {
            m.unexpanded(request, Why::TooDeep);
            continue;
        }
        if spent >= EXPANSION_BUDGET {
            m.unexpanded(request, Why::TooMany);
            continue;
        }
        spent += 1;
        let mut out = BodyOut::new_in(alloc);
        // The body's cfg set answers the call's `cfg!`; it is back before the next step.
        let cfg = m.lend_cfg();
        while locals.len() < m.local_macro_count() {
            let added = m.local_macro(locals.len(), &generated, &starts, &bytes);
            with alloc = scratch { locals.push(added) };
        }
        let call = BodyCall {
            path: request.path_range.of(m.text()),
            path_mark: m.mark_at(request.path_range.start),
            input: m.call_input(&request),
            input_marks: m.input_marks(&request),
            range: request.range,
            written: m.written_call(request.range),
            fragment: request.fragment,
            edition: m.edition,
            locals: &locals,
            expansions: m.expansions(),
        };
        let local = super::by_name::local_index(call.path, call.path_mark, call.locals);
        let expansion = with alloc = alloc { expand.expand_body(call, &mut *cfg, &mut out) };
        m.return_cfg(cfg);
        match expansion {
            Expansion::Expanded => {
                let mut ranges = m.append_expansion(&request, local, &out);
                if request.fragment == blaze_expand::Fragment::Expr && out.non_local {
                    strip_trailing_expr_semis(&mut out.words.parser, &mut ranges);
                }
                let tokens = parser::Tokens::new(&out.words.parser.words, true)
                    .with_verification(m.verification());
                let output = request.fragment.entry().parse(tokens);
                with alloc = scratch {
                    levels.reserve(1);
                    levels.push(Level { caller_end: m.last_end, output, at: 0, toks: Toks::Words { ranges, pos: 0 } });
                }
            }
            Expansion::Unsupported => m.unexpanded(request, Why::NotExpanded),
            Expansion::Failed => m.unexpanded(request, Why::ExpansionFailed),
        }
    }
}

enum AttrToken {
    Doc,
    Pound,
    Open,
    Close,
    Other,
}

fn attr_token(word: u32) -> AttrToken {
    let kind = parser::word_kind(word);
    if kind == SyntaxKind::OUTER_DOC_COMMENT {
        AttrToken::Doc
    } else if kind == SyntaxKind::POUND {
        AttrToken::Pound
    } else if kind == SyntaxKind::L_BRACK {
        AttrToken::Open
    } else if kind == SyntaxKind::R_BRACK {
        AttrToken::Close
    } else {
        AttrToken::Other
    }
}

/// Skips leading outer attributes (`#[...]` and outer doc comments) in `words`, returning the
/// index of the first token after them, or `None` if an outer attribute has unclosed brackets.
fn skip_outer_attrs(words: &[u32]) -> Option<usize> {
    let mut i = 0;
    while let Some(&word) = words.get(i) {
        match attr_token(word) {
            AttrToken::Doc => i += 1,
            AttrToken::Pound if words.get(i + 1).is_some_and(|&next| matches!(attr_token(next), AttrToken::Open)) => {
                i += 2;
                let mut depth = 1usize;
                while depth > 0 {
                    let kind = attr_token(*words.get(i)?);
                    i += 1;
                    match kind {
                        AttrToken::Open => depth += 1,
                        AttrToken::Close => depth -= 1,
                        AttrToken::Doc | AttrToken::Pound | AttrToken::Other => {}
                    }
                }
            }
            AttrToken::Pound | AttrToken::Open | AttrToken::Close | AttrToken::Other => break,
        }
    }
    Some(i)
}

/// Strips a single trailing `;` from a non-local expression-position macro expansion
/// (`Fragment::Expr` where the defining crate differs from the body's crate), matching rustc's
/// `ensure_complete_parse`: another crate's macro triggers the warn-by-default
/// `semicolon_in_expressions_from_non_local_macros` lint (allowed in deps), while the crate's own
/// macro triggers the deny-by-default `semicolon_in_expressions_from_macros` lint and is NOT
/// stripped.
///
/// Refuses to strip when:
/// - fewer than 2 real words exist (a lone `;` must not become empty EOF, which `top::expr` would
///   abandon without `ERROR`),
/// - the token before the trailing `;` is also `;` (rustc rejects `1;;` as a hard error),
/// - nothing follows leading outer attributes (e.g. `#[allow(unused)] ;`), or
/// - the first token after leading outer attributes is `let` (`let x = 1;` must stay a syntax
///   error rather than parsing as `LET_EXPR`).
fn strip_trailing_expr_semis(parser: &mut blaze_expand::ParserWords<'_>, ranges: &mut Vec<Range>) {
    let words = &mut parser.words;
    let Some(real) = words.len().checked_sub(parser::Tokens::PAD) else {
        return;
    };
    if real < 2 || ranges.len() != real {
        return;
    }
    let trimmed = real - 1;
    let (Some(&last), Some(&prev)) = (words.get(trimmed), words.get(trimmed - 1)) else {
        return;
    };
    if parser::word_kind(last) != SyntaxKind::SEMICOLON || parser::word_kind(prev) == SyntaxKind::SEMICOLON {
        return;
    }
    let Some(body) = words.get(..trimmed) else {
        return;
    };
    let Some(after_attrs) = skip_outer_attrs(body) else {
        return;
    };
    let Some(&first) = body.get(after_attrs) else {
        return;
    };
    if parser::word_kind(first) == SyntaxKind::LET_KW {
        return;
    }
    if let Some(new_last) = words.get_mut(trimmed - 1) {
        *new_last &= !parser::JOINT;
    }
    let new_len = trimmed + parser::Tokens::PAD;
    if let Some(pad) = words.get_mut(trimmed..new_len) {
        pad.fill(parser::Tokens::EOF_WORD);
    }
    words.truncate(new_len);
    ranges.truncate(trimmed);
}

/// One step to the machine.
fn apply(m: &mut Machine<'_, '_, '_, '_>, step: OutlineStep<'_>, at: &mut Toks<'_, '_, '_>) {
    match step {
        OutlineStep::Step(Step::Token { kind, n_input_tokens }) => {
            let range = at.take(u32::from(n_input_tokens));
            m.token(kind, range);
        }
        // `x.0.1`: one float token, split into the inner field's name, the inner field's
        // exit, the dot and, past a second field, the outer field's name and exit.
        OutlineStep::Step(Step::FloatSplit { ends_in_dot }) => {
            let whole = at.take(1);
            float_split(m, whole, ends_in_dot);
        }
        OutlineStep::Step(Step::Enter { kind }) => m.enter(kind),
        OutlineStep::Step(Step::Exit) => m.exit(),
        OutlineStep::Step(Step::Error { .. }) => m.parse_error(),
        OutlineStep::Lazy { kind, n_input_tokens } => {
            let range = at.take(n_input_tokens);
            m.lazy(kind, range);
        }
    }
}

fn float_split(m: &mut Machine<'_, '_, '_, '_>, whole: Range, ends_in_dot: bool) {
    let text = whole.of(m.text());
    let left = text.find('.').map_or(text.len(), |i| i) as u32;
    let dot_start = whole.start + left;
    let dot = Range::new(dot_start, dot_start + u32::from(dot_start < whole.end));
    m.enter(SyntaxKind::NAME_REF);
    m.token(SyntaxKind::INT_NUMBER, Range::new(whole.start, dot.start));
    m.exit();
    m.exit();
    m.token(SyntaxKind::DOT, dot);
    if !ends_in_dot {
        m.enter(SyntaxKind::NAME_REF);
        m.token(SyntaxKind::INT_NUMBER, Range::new(dot.end, whole.end));
        m.exit();
        m.exit();
    }
}

/// Positions in the raw token column, rebased to the outer item, including when
/// the enclosing instruction belongs to a nested item.
struct ZirTokens<'z> {
    ranges: &'z [RangeU32],
    raw: &'z [u32],
    at: usize,
    base: u32,
    end: u32,
}

impl ZirTokens<'_> {
    fn take(&mut self, n: u32) -> Range {
        let next = self.at + n as usize;
        let start = self.ranges.get(self.at).map_or(self.end, |r| r.start);
        let end = if n == 0 { start } else { self.ranges[next - 1].end };
        self.at = next;
        Range::new(start - self.base, end - self.base)
    }
}

enum Replay<'z> {
    Opaque { events: core::slice::Iter<'z, u32>, tokens: ZirTokens<'z> },
    Lazy { output: Output, at: usize, tokens: Toks<'z, 'z, 'z> },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Close {
    at: usize,
    token_end: u32,
    kind: SyntaxKind,
}

struct ZirFeed<'z, 's> {
    zir: ZirView<'z>,
    base: u32,
    item: u32,
    at: usize,
    end: usize,
    mode: Mode,
    closes: Guarded<'s, Vec<Close>>,
    replay: Option<Replay<'z>>,
}

impl<'z> ZirFeed<'z, '_> {
    fn tokens(&self, range: RangeU32) -> ZirTokens<'z> {
        let ranges = &self.zir.token_ranges[range.as_range()];
        let end = ranges.last().map_or_else(
            || self.zir.token_ranges.get(range.start as usize).map_or(self.zir.source_len, |r| r.start),
            |r| r.end,
        );
        ZirTokens { ranges, raw: &self.zir.raw_tokens[range.as_range()], at: 0, base: self.base, end }
    }

    fn step(&mut self, m: &mut Machine<'_, '_, '_, '_>) -> bool {
        match self.replay.as_mut() {
            Some(Replay::Opaque { events, tokens }) => {
                if let Some(&word) = events.next() {
                    match OpaqueEvent::decode(word).expect("checked opaque parser event") {
                        OpaqueEvent::Enter(kind) => m.enter(kind),
                        OpaqueEvent::Token(kind, width) => m.token(kind, tokens.take(u32::from(width))),
                        OpaqueEvent::RawRun(len) => {
                            for _ in 0..len {
                                let kind = parser::word_kind(tokens.raw[tokens.at]);
                                m.token(kind, tokens.take(1));
                            }
                        }
                        OpaqueEvent::Exit => m.exit(),
                        OpaqueEvent::FloatSplit(ends_in_dot) => float_split(m, tokens.take(1), ends_in_dot),
                        OpaqueEvent::Error => m.parse_error(),
                    }
                } else {
                    self.replay = None;
                    m.exit();
                }
                return true;
            }
            Some(Replay::Lazy { output, at, tokens }) => {
                if let Some((step, next)) = output.step(*at) {
                    *at = next;
                    apply(m, step, tokens);
                    return true;
                }
                if let Toks::Zir(tokens) = tokens {
                    if tokens.at != tokens.ranges.len() {
                        m.parse_error();
                    }
                }
                self.replay = None;
            }
            None => {}
        }

        if self.closes.last().is_some_and(|close| close.at == self.at) {
            self.closes.pop();
            m.exit();
            return true;
        }
        if self.at == self.end {
            debug_assert!(self.closes.is_empty());
            return false;
        }
        let inst = self.at;
        self.at += 1;
        let tag = self.zir.tags[inst];
        let data = self.zir.data[inst];
        let span = self.zir.inst_tokens[inst];
        if tag == ZirTag::MacroCall as u8 {
            let call = self.zir.macro_call(ZirInst(inst as u32)).expect("checked macro payload");
            let kind = match call.place {
                MacroPlace::Attribute | MacroPlace::Derive => SyntaxKind::ATTR,
                MacroPlace::Item | MacroPlace::Statement | MacroPlace::Expression
                | MacroPlace::Pattern | MacroPlace::Type => SyntaxKind::MACRO_CALL,
            };
            let events = self.zir.macro_events(inst).expect("checked macro parser events").iter();
            m.enter(kind);
            self.replay = Some(Replay::Opaque { events, tokens: self.tokens(span) });
            return true;
        }

        let kind = SyntaxKind::from(data as u16);
        if self.zir.flags[inst] & inst_flags::TOKEN != 0 {
            let range = self.tokens(span).take(span.len());
            if data & FLOAT_SPLIT == 0 {
                m.token(kind, range);
            } else {
                let ends_in_dot = data & ENDS_IN_DOT != 0;
                for _ in 0..if ends_in_dot { 1 } else { 2 } {
                    assert_eq!(self.closes.pop(), Some(Close { at: self.at, token_end: span.end, kind: SyntaxKind::FIELD_EXPR }),
                        "a split ends its own field nodes");
                }
                float_split(m, range, ends_in_dot);
            }
        } else if data & PARSE_ERROR != 0 {
            m.parse_error();
        } else {
            let end = inst + (data >> 32) as usize;
            if tag == ZirTag::LazyBody as u8 {
                self.at = end;
                let mut tokens = self.tokens(span);
                if self.mode == Mode::Signature || self.zir.inst_item[inst] != self.item {
                    m.lazy(kind, tokens.take(span.len()));
                } else {
                    let scratch = m.scratch_allocator();
                    let words = with alloc = scratch {
                        let mut words = guard(Vec::<u32>::with_capacity(span.len() as usize + Tokens::PAD), scratch);
                        words.extend_from_slice(&self.zir.raw_tokens[span.as_range()]);
                        words.extend_from_slice(&[Tokens::EOF_WORD; Tokens::PAD]);
                        words
                    };
                    let input = Tokens::new(&words, true)
                        .with_extensions(self.zir.extensions)
                        .with_verification(m.verification());
                    let output = Reparser::for_node(kind, None, None).expect("a deferred block has a parser").parse(input);
                    self.replay = Some(Replay::Lazy { output, at: 0, tokens: Toks::Zir(tokens) });
                }
            } else if kind == SyntaxKind::TOKEN_TREE && end == self.at && !span.is_empty() {
                // The writer omits the children of macro definitions' token trees.
                // The machine consumes these as one skipped node holding the raw span.
                m.lazy(kind, self.tokens(span).take(span.len()));
            } else {
                with alloc = self.closes.alloc() {
                    self.closes.push(Close { at: end, token_end: span.end, kind });
                }
                m.enter(kind);
            }
        }
        true
    }
}

/// Verify the selected item's pre-order stream before exposing it to the machine.
/// The record checks rows independently. This stack also checks their nesting,
/// token ownership and implicit float exits, with scratch only for this item.
fn valid_item_events(zir: ZirView<'_>, start: usize, end: usize, ends: &mut Vec<Close>) -> bool using alloc: Alloc<'_> {
    let mut at = start;
    let mut token = zir.inst_tokens[start].start;
    let last = zir.inst_tokens[start].end;
    while at < end {
        while let Some(close) = ends.last() {
            if close.at > at { break; }
            if close.at != at || close.token_end != token { return false; }
            ends.pop();
        }
        let tag = zir.tags[at];
        let tokens = zir.inst_tokens[at];
        let data = zir.data[at];
        let limit = ends.last().map_or(end, |close| close.at);
        let token_limit = ends.last().map_or(last, |close| close.token_end);
        if tokens.start != token || tokens.end < token || tokens.end > token_limit {
            return false;
        }
        at += 1;
        if tag == ZirTag::MacroCall as u8 {
            token = tokens.end;
        } else if tag == ZirTag::Token as u8 {
            token = tokens.end;
            if data & FLOAT_SPLIT != 0 {
                for _ in 0..if data & ENDS_IN_DOT != 0 { 1 } else { 2 } {
                    if ends.pop() != Some(Close { at, token_end: token, kind: SyntaxKind::FIELD_EXPR }) {
                        return false;
                    }
                }
            }
        } else if data & PARSE_ERROR == 0 {
            let size = (data >> 32) as usize;
            let Some(close) = (at - 1).checked_add(size).filter(|&close| close >= at && close <= limit) else {
                return false;
            };
            let kind = SyntaxKind::from(data as u16);
            if tag == ZirTag::LazyBody as u8 || (kind == SyntaxKind::TOKEN_TREE && close == at) {
                token = tokens.end;
                at = close;
            } else {
                ends.push(Close { at: close, token_end: tokens.end, kind });
            }
        }
    }
    token == last && ends.iter().all(|close| close.at == end && close.token_end == last)
}

/// Feed an item straight from its pre-order instruction and raw token columns.
fn feed_zir_item(
    m: &mut Machine<'_, '_, '_, '_>, zir: ZirView<'_>, item: usize, mode: Mode, expand: Option<&mut dyn Expand>,
) {
    let start = zir.item_sig_range[item].start as usize;
    let size = if zir.tags[start] == ZirTag::MacroCall as u8 {
        1
    } else {
        // The root extent also includes any tokens after a nested body range.
        (zir.data[start] >> 32) as usize
    };
    let end = start + size;
    let scratch = m.scratch_allocator();
    let mut ends = vector::<Close>(scratch);
    let valid = with alloc = scratch { valid_item_events(zir, start, end, &mut ends) };
    if !valid {
        m.parse_error();
        return;
    }
    // Reuse the preflight's stack as the replay stack.
    ends.clear();
    let mut cursor = ZirFeed {
        zir, base: zir.item_file_starts[item], item: item as u32, at: start, end, mode,
        closes: ends,
        replay: None,
    };
    m.expanding = expand.is_some();
    run_events(m, expand, |m| cursor.step(m));
    m.expanding = false;
}

impl<'z> ZirView<'z> {
    /// Lower the designated signature directly from ZIR. Deferred function bodies
    /// contribute their span without being parsed. `item` must index this view.
    pub fn lower_item_signature<'a>(
        self, item: usize, cfg: &mut dyn Cfg, alloc: Alloc<'a>,
    ) -> Result<ZirBody<'a, 'z>, Need<'a>> {
        self.lower_item(item, Mode::Signature, cfg, None, None, None, alloc)
    }

    /// Lower a rendered item's signature with the origin column of this ZIR's source.
    pub fn lower_item_signature_marked<'a>(
        self, item: usize, origins: OriginsRef<'_>, cfg: &mut dyn Cfg, alloc: Alloc<'a>,
    ) -> Result<ZirBody<'a, 'z>, Need<'a>> {
        self.lower_item(item, Mode::Signature, cfg, None, None, Some(origins), alloc)
    }

    /// Lower the designated item directly from ZIR. A deferred block is parsed
    /// once from its existing token words. `item` must index this view.
    pub fn lower_item_body<'a>(
        self, item: usize, cfg: &mut dyn Cfg, values: &mut dyn ValueNames, alloc: Alloc<'a>,
    ) -> Result<ZirBody<'a, 'z>, Need<'a>> {
        self.lower_item(item, Mode::Body, cfg, Some(values), None, None, alloc)
    }

    /// As [Self::lower_item_body], with body macros expanded in event order.
    pub fn lower_item_body_expanding<'a>(
        self, item: usize, cfg: &mut dyn Cfg, values: &mut dyn ValueNames,
        expand: &mut dyn Expand, alloc: Alloc<'a>,
    ) -> Result<ZirBody<'a, 'z>, Need<'a>> {
        expand.begin_body();
        self.lower_item(item, Mode::Body, cfg, Some(values), Some(expand), None, alloc)
    }

    /// Lower a rendered body with the origin column in this ZIR's byte coordinates.
    /// This retains the renderer's marks, including marks for rewritten `$crate` tokens.
    pub fn lower_item_body_expanding_marked<'a>(
        self, item: usize, origins: OriginsRef<'_>, cfg: &mut dyn Cfg, values: &mut dyn ValueNames,
        expand: &mut dyn Expand, alloc: Alloc<'a>,
    ) -> Result<ZirBody<'a, 'z>, Need<'a>> {
        expand.begin_body();
        self.lower_item(item, Mode::Body, cfg, Some(values), Some(expand), Some(origins), alloc)
    }

    fn lower_item<'a, 'c>(
        self, item: usize, mode: Mode, cfg: &'c mut dyn Cfg, values: Option<&'c mut dyn ValueNames>,
        expand: Option<&mut dyn Expand>, origins: Option<OriginsRef<'_>>, alloc: Alloc<'a>,
    ) -> Result<ZirBody<'a, 'z>, Need<'a>> {
        let text = self.item_source_text(item).expect("item indexes the ZIR directory");
        let edition = match self.edition {
            parser::Edition::Edition2015 => super::Edition::E2015,
            parser::Edition::Edition2018 => super::Edition::E2018,
            parser::Edition::Edition2021 => super::Edition::E2021,
            parser::Edition::Edition2024 => super::Edition::E2024,
        };
        let mut m = Machine::new(text, mode, edition, cfg, values, alloc);
        // The item slice has lost the file's leading attributes. Replay the
        // same grammar that produced the slab, including in nested expansions.
        m.out.head[super::view::head::VERIFICATION] = u32::from(self.verification.is_enabled());
        if let Some(origins) = origins {
            let range = self.item_source_range(item).expect("item indexes the ZIR directory");
            m.mark_item_words(super::mark_site::marks_in(origins, range.start, range.end));
        }
        feed_zir_item(&mut m, self, item, mode, expand);
        m.finish()
    }
}

impl ZirFile {
    /// Lower an item signature through the file's borrowed ZIR columns.
    pub fn lower_item_signature<'a>(
        &self, item: usize, cfg: &mut dyn Cfg, alloc: Alloc<'a>,
    ) -> Result<ZirBody<'a, '_>, Need<'a>> {
        self.view().lower_item_signature(item, cfg, alloc)
    }

    /// Lower an item body through the file's borrowed ZIR columns.
    pub fn lower_item_body<'a>(
        &self, item: usize, cfg: &mut dyn Cfg, values: &mut dyn ValueNames, alloc: Alloc<'a>,
    ) -> Result<ZirBody<'a, '_>, Need<'a>> {
        self.view().lower_item_body(item, cfg, values, alloc)
    }

    /// Lower an item body through the file's borrowed ZIR columns, expanding body macros.
    pub fn lower_item_body_expanding<'a>(
        &self, item: usize, cfg: &mut dyn Cfg, values: &mut dyn ValueNames,
        expand: &mut dyn Expand, alloc: Alloc<'a>,
    ) -> Result<ZirBody<'a, '_>, Need<'a>> {
        self.view().lower_item_body_expanding(item, cfg, values, expand, alloc)
    }
}

#[cfg(test)]
pub(super) mod macro_tests {
    use blaze_expand::{
        DefAt, DefSite, ExpandCx, Export, HostError, IncludeAs, Included, LocalInner,
        MacroDefinition, Place, PlaceOf, ProcCall, Produced, TokenStream,
    };
    use blaze_own::Alloc;
    use blaze_surface::{ContentId, CrateItemKey};
    use crate::body::{
        Edition, Expr, ExprId, NoModule, Pat, PatId, TestCfg, ZirBody, by_name::ByName,
        lower_body_expanding,
    };

    pub(crate) struct NoHost;

    impl ExpandCx for NoHost {
        fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
            panic!("unexpected environment read")
        }

        fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
            panic!("unexpected cfg query")
        }

        fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
            panic!("unexpected include")
        }

        fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
            panic!("unexpected position query")
        }

        fn run_proc_macro<'a>(
            &self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>,
        ) -> Result<Produced<'a>, HostError> {
            panic!("unexpected proc macro")
        }
    }

    pub(crate) fn def_at() -> DefAt {
        DefAt {
            site: DefSite { krate: CrateItemKey(ContentId([7; 32])), module: None },
            edition: Edition::E2024,
            export: Export::Local,
            local_inner: LocalInner::No,
            transparency: None,
        }
    }

    fn lower(text: &str) -> ZirBody<'static, '_> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut expand = ByName::new(&[], def_at(), NoHost, alloc);
        let body = lower_body_expanding(
            text, Edition::E2024, &mut TestCfg, &mut NoModule, &mut expand, alloc,
        ).expect("local macro body");
        assert!(expand.findings().is_empty(), "{:?}", expand.findings());
        assert!(body.view().diags.is_empty(), "{:?}", body.view().diags);
        body
    }

    #[test]
    fn local_templates_capture_each_definition_even_with_raw_shadowing() {
        for text in [
            "fn f() {
                let x = 1; macro_rules! read { () => { x } } let _ = read!();
                let x = 2; macro_rules! read { () => { x } } let _ = read!();
            }",
            "fn f() {
                let x = 1; macro_rules! m { () => { x } } let _ = m!();
                let x = 2; macro_rules! r#m { () => { x + 0 } } let _ = m!();
            }",
        ] {
            let body = lower(text);
            let view = body.view();
            let mut bindings = (0..view.pats.len()).filter_map(|i| {
                let id = PatId(i as u32);
                let Pat::Bind { name, .. } = view.pat(id).unwrap() else { return None };
                (view.name_text(name).unwrap() == "x").then_some(id)
            });
            let first = bindings.next().unwrap();
            let second = bindings.next().unwrap();
            let captures = (0..view.exprs.len()).filter_map(|i| {
                let Expr::Local { pat, .. } = view.expr(ExprId(i as u32)).unwrap() else { return None };
                Some(pat)
            });
            assert!(captures.eq([first, second]), "{text}");
        }
    }

    #[test]
    fn visible_macros_follow_scope_pop_and_same_depth_replacement() {
        let body = lower("fn f() {
            macro_rules! m { () => { 1 } }
            let _ = m!();
            { macro_rules! m { () => { 2 } } let _ = (m!(), m!()); }
            { macro_rules! m { () => { 3 } } let _ = m!(); }
            let _ = m!();
        }");
        let view = body.view();
        let literals = (0..view.exprs.len()).filter_map(|i| {
            let id = ExprId(i as u32);
            let Expr::Lit(_) = view.expr(id).unwrap() else { return None };
            Some(view.text_at(view.expr_range(id).unwrap()).unwrap())
        });
        assert!(literals.eq(["1", "2", "2", "3", "1"]));
    }

    #[test]
    fn nested_macro_ends_restore_the_written_repeat_length() {
        let body = lower("fn f() {
            macro_rules! one { () => { 1 } }
            macro_rules! n { () => { 2 + one!() } }
            let _ = [0u8; 1 + n!()];
        }");
        let view = body.view();
        assert_eq!(view.expansion_calls().count(), 2);
        let len = (0..view.exprs.len()).find_map(|i| {
            let Expr::Repeat { len, .. } = view.expr(ExprId(i as u32)).unwrap() else { return None };
            Some(len)
        }).expect("repeat length");
        assert_eq!(view.text_at(view.expr_range(len).unwrap()).unwrap(), "1 + n!()");
    }
}
