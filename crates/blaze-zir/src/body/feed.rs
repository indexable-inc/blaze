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
use crate::lower::BindingStream;
use crate::scratch::{Guarded, guard, vector};
use crate::{MacroPlace, RangeU32, ZirFile, ZirInst, ZirTag, ZirView, inst_flags};
use super::expand::{BodyCall, BodyOut, EXPANSION_BUDGET, Expand, Expansion, LocalMacro};
use super::form::Why;
use super::machine::{Machine, Mode};
use super::{Cfg, Need, ValueNames, ZirBody, valid_word};

/// Where the feed is in the lexer's tokens.
struct Cursor<'l, 't> {
    lexed: &'l LexedStr<'t>,
    pos: usize,
    offset: u32,
    base: u32,
}

impl Cursor<'_, '_> {
    fn advance(&mut self) -> Option<()> {
        if self.pos >= self.lexed.len() {
            return None;
        }
        let len = u32::try_from(self.lexed.text_len(self.pos)).ok()?;
        self.offset = self.offset.checked_add(len)?;
        self.pos += 1;
        Some(())
    }

    fn skip_trivia(&mut self) -> Option<()> {
        while self.pos < self.lexed.len() && self.lexed.kind(self.pos).is_trivia() {
            self.advance()?;
        }
        Some(())
    }

    /// Takes `n` input tokens (a composite token is several, joint): their range.
    fn take(&mut self, n: u32) -> Option<Range> {
        self.skip_trivia()?;
        let start = self.offset;
        for i in 0..n {
            if i > 0 {
                self.skip_trivia()?;
            }
            self.advance()?;
        }
        Range::new(start, self.offset).checked_shifted(self.base)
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
    Toks::Lexed(Cursor { lexed, pos: 0, offset: 0, base })
}

/// Feeds `output`, the parse of an item macro's expansion, with its original word marks
/// and ranges in the machine's text, each body macro call in it expanded through
/// `expand` when there is one: the expansion's `$crate` and its other words are read as the
/// expander wrote them, never lexed again from text.
pub(crate) fn feed_words<'s>(
    m: &mut Machine<'_, '_, '_, 's>, output: &Output, item: super::ItemWords<'_>, expand: Option<&mut dyn Expand>,
) {
    let Ok(end) = u32::try_from(m.text().len()) else {
        m.parse_error();
        return;
    };
    m.expanding = expand.is_some();
    run(m, output, Toks::Supplied { item, pos: 0, end }, expand);
    m.expanding = false;
}

/// Feeds `output`, the parse of a text's input words, to `m`: `ranges` is each word's range in
/// the text (the column [`parser::LexedStr::each_input_token`] gives beside the words), `end` the
/// text's length. A step takes its range from the column in one step, never walking the trivia
/// between its tokens; what it takes is [`Cursor::take`]'s on the same text (a take of no token
/// is where the next token starts, or the text's end past the last).
pub(crate) fn feed_input<'s>(m: &mut Machine<'_, '_, '_, 's>, output: &Output, ranges: Guarded<'s, Vec<Range>>, end: u32) {
    run(m, output, Toks::Input { ranges, marked: None, pos: 0, end }, None);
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
    Supplied { item: super::ItemWords<'l>, pos: usize, end: u32 },
    /// Owned input or expansion words, with their own EOF even after nested appends.
    Input {
        ranges: Guarded<'a, Vec<Range>>,
        marked: Option<blaze_expand::GuardedVec<'l, u32>>,
        pos: usize,
        end: u32,
    },
    Zir(ZirTokens<'t>),
}

impl Toks<'_, '_, '_> {
    fn take(&mut self, n: u32) -> Option<Range> {
        match self {
            Toks::Lexed(cursor) => cursor.take(n),
            Toks::Supplied { item, pos, end } => take_words(item.ranges, pos, n, *end),
            Toks::Input { ranges, pos, end, .. } => take_words(ranges, pos, n, *end),
            Toks::Zir(cursor) => cursor.take(n),
        }
    }
}

fn take_words(ranges: &[Range], pos: &mut usize, n: u32, end: u32) -> Option<Range> {
    let next = pos.checked_add(usize::try_from(n).ok()?)?;
    let words = ranges.get(*pos..next)?;
    let start = ranges.get(*pos).map_or(end, |r| r.start);
    *pos = next;
    Some(Range::new(start, words.last().map_or(start, |r| r.end)))
}

struct Level<'l, 't, 'a> {
    // The caller's next closing node ends in its own text, even when
    // there is no intervening token after a nested expansion.
    caller_end: u32,
    output: Output,
    steps: BindingStream,
    toks: Toks<'l, 't, 'a>,
}

// Both machine stacks use cap::Vec::push under the scratch allocator, which reserves
// on growth. Feed each event once, including lazy replays and nested expansions.
fn run<'s>(m: &mut Machine<'_, '_, '_, 's>, output: &Output, mut toks: Toks<'_, '_, 's>, expand: Option<&mut dyn Expand>) {
    let mut steps = BindingStream::default();
    run_events(m, expand, |m| {
        let Some(step) = steps.next(output) else { return false };
        if apply(m, step, &mut toks).is_none() {
            m.parse_error();
            return false;
        }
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
        if let Some(Level { output, steps, toks, caller_end }) = levels.last_mut() {
            let Some(step) = steps.next(output) else {
                m.last_end = *caller_end;
                levels.pop();
                continue;
            };
            if apply(m, step, toks).is_none() {
                m.parse_error();
                return;
            }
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
        let cfg = m.lend_cfg();
        if u32::try_from(levels.len()).unwrap_or(u32::MAX) >= cfg.recursion_limit() {
            m.return_cfg(cfg);
            m.unexpanded(request, Why::TooDeep);
            continue;
        }
        if spent >= EXPANSION_BUDGET {
            m.return_cfg(cfg);
            m.unexpanded(request, Why::TooMany);
            continue;
        }
        spent += 1;
        let mut out = BodyOut::new_in(alloc);
        while locals.len() < m.local_macro_count() {
            let added = m.local_macro(locals.len(), &generated, &starts, &bytes);
            with alloc = scratch { locals.push(added) };
        }
        let Some(path) = request.path_range.get(m.text()) else {
            m.return_cfg(cfg);
            m.unexpanded(request, Why::ExpansionFailed);
            continue;
        };
        let call = BodyCall {
            path,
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
                let words = &out.words.parser.words;
                let Some(real) = words.len().checked_sub(Tokens::PAD) else {
                    m.unexpanded(request, Why::ExpansionFailed);
                    continue;
                };
                if real != out.words.words.len()
                    || !words.get(real..).is_some_and(|pad| pad.iter().all(|&word| word == Tokens::EOF_WORD))
                    || !words.iter().take(real).copied().all(valid_word)
                {
                    m.unexpanded(request, Why::ExpansionFailed);
                    continue;
                }
                let mut ranges = m.append_expansion(&request, local, &out);
                if ranges.len() != out.words.words.len() {
                    m.unexpanded(request, Why::ExpansionFailed);
                    continue;
                }
                if request.fragment == blaze_expand::Fragment::Expr && out.non_local {
                    strip_trailing_expr_semis(&mut out.words.parser, &mut ranges);
                }
                let mut adapted = crate::scratch::vector::<u32>(scratch);
                let tokens = crate::syntax::item_tokens(
                    &out.words.parser.words, true, m.extensions, &mut adapted,
                ).with_verification(m.verification());
                let has_marks = !tokens.marked().is_none();
                let output = request.fragment.entry().parse(tokens);
                let marked = has_marks.then_some(out.words.parser.words);
                let Ok(end) = u32::try_from(m.text().len()) else {
                    m.parse_error();
                    return;
                };
                with alloc = scratch {
                    levels.reserve(1);
                    let toks = Toks::Input { ranges, marked, pos: 0, end };
                    levels.push(Level { caller_end: m.last_end, output, steps: BindingStream::default(), toks });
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
/// - nothing follows leading outer attributes (e.g. `#[cfg(unix)] ;`), or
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
fn apply(m: &mut Machine<'_, '_, '_, '_>, step: OutlineStep<'_>, at: &mut Toks<'_, '_, '_>) -> Option<()> {
    match step {
        OutlineStep::Step(Step::Token { kind, n_input_tokens }) => {
            let word = if matches!(kind, SyntaxKind::SLASH | SyntaxKind::IDENT) {
                match &*at {
                    Toks::Supplied { item, pos, .. } => Some(*item.words.get(*pos)?),
                    Toks::Input { marked: Some(words), pos, .. } => Some(*words.get(*pos)?),
                    Toks::Zir(tokens) => Some(*tokens.raw.get(tokens.at)?),
                    Toks::Lexed(_) | Toks::Input { marked: None, .. } => None,
                }
            } else {
                None
            };
            let range = at.take(u32::from(n_input_tokens))?;
            range.get(m.text())?;
            m.token(kind, range, word);
        }
        // `x.0.1`: one float token, split into the inner field's name, the inner field's
        // exit, the dot and, past a second field, the outer field's name and exit.
        OutlineStep::Step(Step::FloatSplit { ends_in_dot }) => {
            let whole = at.take(1)?;
            float_split(m, whole, ends_in_dot)?;
        }
        OutlineStep::Step(Step::Enter { kind }) => m.enter(kind),
        OutlineStep::Step(Step::Exit) => m.exit(),
        OutlineStep::Step(Step::Error { .. }) => m.parse_error(),
        OutlineStep::Lazy { kind, n_input_tokens } => {
            let range = at.take(n_input_tokens)?;
            range.get(m.text())?;
            m.lazy(kind, range);
        }
    }
    Some(())
}

fn float_split(m: &mut Machine<'_, '_, '_, '_>, whole: Range, ends_in_dot: bool) -> Option<()> {
    let text = whole.get(m.text())?;
    let left = u32::try_from(text.find('.')?).ok()?;
    let dot_start = whole.start.checked_add(left)?;
    let dot = Range::new(dot_start, dot_start.checked_add(1)?);
    m.enter(SyntaxKind::NAME_REF);
    m.token(SyntaxKind::INT_NUMBER, Range::new(whole.start, dot.start), None);
    m.exit();
    m.exit();
    m.token(SyntaxKind::DOT, dot, None);
    if !ends_in_dot {
        m.enter(SyntaxKind::NAME_REF);
        m.token(SyntaxKind::INT_NUMBER, Range::new(dot.end, whole.end), None);
        m.exit();
        m.exit();
    }
    Some(())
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
    fn take(&mut self, n: u32) -> Option<Range> {
        let next = self.at.checked_add(usize::try_from(n).ok()?)?;
        let words = self.ranges.get(self.at..next)?;
        let start = self.ranges.get(self.at).map_or(self.end, |r| r.start);
        let end = words.last().map_or(start, |r| r.end);
        self.at = next;
        Some(Range::new(start.checked_sub(self.base)?, end.checked_sub(self.base)?))
    }
}

enum Replay<'z> {
    Opaque { events: core::slice::Iter<'z, u32>, tokens: ZirTokens<'z> },
    Lazy { output: Output, steps: BindingStream, tokens: Toks<'z, 'z, 'z> },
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

fn instruction_kind(data: u64) -> Option<SyntaxKind> {
    let kind = u16::try_from(data & 0xffff).ok()?;
    (kind < u16::from(SyntaxKind::__LAST)).then(|| SyntaxKind::from(kind))
}

impl<'z> ZirFeed<'z, '_> {
    fn tokens(&self, range: RangeU32) -> Option<ZirTokens<'z>> {
        let ranges = self.zir.token_ranges.get(range.as_range())?;
        let item = usize::try_from(self.item).ok()?;
        // An empty row at item EOF cannot borrow the next item's position.
        let end = if let Some(last) = ranges.last() {
            last.end
        } else if range.start == self.zir.item_tokens.get(item)?.end {
            self.zir.item_source_range(item)?.end
        } else {
            self.zir.token_ranges.get(usize::try_from(range.start).ok()?)?.start
        };
        Some(ZirTokens { ranges, raw: self.zir.raw_tokens.get(range.as_range())?, at: 0, base: self.base, end })
    }

    fn step(&mut self, m: &mut Machine<'_, '_, '_, '_>) -> Option<bool> {
        match self.replay.as_mut() {
            Some(Replay::Opaque { events, tokens }) => {
                if let Some(&word) = events.next() {
                    match OpaqueEvent::decode(word)? {
                        OpaqueEvent::Enter(kind) => m.enter(kind),
                        OpaqueEvent::Token(kind, width) => {
                            let word = tokens.raw.get(tokens.at).copied();
                            let range = tokens.take(u32::from(width))?;
                            range.get(m.text())?;
                            m.token(kind, range, word);
                        }
                        OpaqueEvent::RawRun(len) => {
                            for _ in 0..len {
                                let raw = *tokens.raw.get(tokens.at)?;
                                if !valid_word(raw) { return None; }
                                let range = tokens.take(1)?;
                                range.get(m.text())?;
                                m.token(parser::word_kind(raw), range, Some(raw));
                            }
                        }
                        OpaqueEvent::Exit => m.exit(),
                        OpaqueEvent::FloatSplit(ends_in_dot) => float_split(m, tokens.take(1)?, ends_in_dot)?,
                        OpaqueEvent::Error => m.parse_error(),
                    }
                } else {
                    if tokens.at != tokens.ranges.len() { return None; }
                    self.replay = None;
                    m.exit();
                }
                return Some(true);
            }
            Some(Replay::Lazy { output, steps, tokens }) => {
                if let Some(step) = steps.next(output) {
                    apply(m, step, tokens)?;
                    return Some(true);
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
            return Some(true);
        }
        if self.at == self.end {
            return self.closes.is_empty().then_some(false);
        }
        let inst = self.at;
        self.at = self.at.checked_add(1)?;
        let tag = ZirTag::from_byte(*self.zir.tags.get(inst)?)?;
        let data = *self.zir.data.get(inst)?;
        let span = *self.zir.inst_tokens.get(inst)?;
        if tag == ZirTag::MacroCall {
            let call = self.zir.macro_call(ZirInst(u32::try_from(inst).ok()?))?;
            let kind = match call.place {
                MacroPlace::Attribute | MacroPlace::Derive => SyntaxKind::ATTR,
                MacroPlace::Item | MacroPlace::Statement | MacroPlace::Expression
                | MacroPlace::Pattern | MacroPlace::Type => SyntaxKind::MACRO_CALL,
            };
            let events = self.zir.macro_events(inst)?.iter();
            m.enter(kind);
            self.replay = Some(Replay::Opaque { events, tokens: self.tokens(span)? });
            return Some(true);
        }

        let kind = instruction_kind(data)?;
        let width = span.end.checked_sub(span.start)?;
        if tag == ZirTag::Token {
            let mut tokens = self.tokens(span)?;
            let range = tokens.take(width)?;
            range.get(m.text())?;
            if data & FLOAT_SPLIT == 0 {
                m.token(kind, range, tokens.raw.first().copied());
            } else {
                let ends_in_dot = data & ENDS_IN_DOT != 0;
                for _ in 0..if ends_in_dot { 1 } else { 2 } {
                    let expected = Close { at: self.at, token_end: span.end, kind: SyntaxKind::FIELD_EXPR };
                    if self.closes.pop() != Some(expected) { return None; }
                }
                float_split(m, range, ends_in_dot)?;
            }
        } else if data & PARSE_ERROR != 0 {
            m.parse_error();
        } else {
            let end = inst.checked_add(usize::try_from(data >> 32).ok()?)?;
            if end < self.at || end > self.end { return None; }
            if tag == ZirTag::LazyBody {
                self.at = end;
                let mut tokens = self.tokens(span)?;
                if self.mode == Mode::Signature || *self.zir.inst_item.get(inst)? != self.item {
                    let range = tokens.take(width)?;
                    range.get(m.text())?;
                    m.lazy(kind, range);
                } else {
                    let scratch = m.scratch_allocator();
                    if kind != SyntaxKind::BLOCK_EXPR
                        || !tokens.raw.iter().copied().all(valid_word)
                        || parser::word_kind(*tokens.raw.first()?) != SyntaxKind::L_CURLY
                        || parser::word_kind(*tokens.raw.last()?) != SyntaxKind::R_CURLY
                    {
                        return None;
                    }
                    let capacity = tokens.raw.len().checked_add(Tokens::PAD)?;
                    core::alloc::Layout::array::<u32>(capacity).ok()?;
                    let words = with alloc = scratch {
                        let mut words = guard(Vec::<u32>::with_capacity(capacity.min(1024)), scratch);
                        words.extend_from_slice(tokens.raw);
                        words.extend_from_slice(&[Tokens::EOF_WORD; Tokens::PAD]);
                        words
                    };
                    let mut adapted = crate::scratch::vector::<u32>(scratch);
                    let comptime = self.zir.extensions != parser::Extensions::ALL_BLAZE
                        && crate::fingerprint::has_comptime_qualifier(self.zir, usize::try_from(self.item).ok()?);
                    let input = crate::syntax::metatype_tokens(
                        Tokens::new(&words, true), &words, true, self.zir.extensions, comptime, &mut adapted,
                    ).with_verification(m.verification());
                    let output = Reparser::for_node(kind, None, None)?.parse(input);
                    self.replay = Some(Replay::Lazy { output, steps: BindingStream::default(), tokens: Toks::Zir(tokens) });
                }
            } else if kind == SyntaxKind::TOKEN_TREE && end == self.at && !span.is_empty() {
                // The writer omits the children of macro definitions' token trees.
                // The machine consumes these as one skipped node holding the raw span.
                let range = self.tokens(span)?.take(width)?;
                range.get(m.text())?;
                m.lazy(kind, range);
            } else {
                with alloc = self.closes.alloc() {
                    self.closes.push(Close { at: end, token_end: span.end, kind });
                }
                m.enter(kind);
            }
        }
        Some(true)
    }
}

/// Verify the selected item's pre-order stream before exposing it to the machine.
/// The record checks rows independently. This stack also checks their nesting,
/// token ownership and implicit float exits, with scratch only for this item.
fn valid_item_events(zir: ZirView<'_>, start: usize, end: usize, ends: &mut Vec<Close>) -> bool using alloc: Alloc<'_> {
    let mut at = start;
    let Some(root) = zir.inst_tokens.get(start) else { return false };
    let mut token = root.start;
    let last = root.end;
    while at < end {
        while let Some(close) = ends.last() {
            if close.at > at { break; }
            if close.at != at || close.token_end != token { return false; }
            ends.pop();
        }
        let (Some(tag), Some(&flags), Some(&tokens), Some(&data)) = (
            zir.tags.get(at).copied().and_then(ZirTag::from_byte), zir.flags.get(at),
            zir.inst_tokens.get(at), zir.data.get(at),
        ) else { return false };
        // In-memory views can reach replay without passing through record validation.
        // Preflight and replay must agree on which rows consume tokens directly.
        if tag == ZirTag::Token {
            if flags != inst_flags::TOKEN || tokens.is_empty() { return false; }
        } else if flags & inst_flags::TOKEN != 0 {
            return false;
        }
        let limit = ends.last().map_or(end, |close| close.at);
        let token_limit = ends.last().map_or(last, |close| close.token_end);
        if tokens.start != token || tokens.end < token || tokens.end > token_limit {
            return false;
        }
        at += 1;
        if tag == ZirTag::MacroCall {
            token = tokens.end;
        } else if tag == ZirTag::Token {
            token = tokens.end;
            if data & FLOAT_SPLIT != 0 {
                for _ in 0..if data & ENDS_IN_DOT != 0 { 1 } else { 2 } {
                    if ends.pop() != Some(Close { at, token_end: token, kind: SyntaxKind::FIELD_EXPR }) {
                        return false;
                    }
                }
            }
        } else if data & PARSE_ERROR == 0 {
            let Ok(size) = usize::try_from(data >> 32) else { return false };
            let Some(close) = (at - 1).checked_add(size).filter(|&close| close >= at && close <= limit) else {
                return false;
            };
            let Some(kind) = instruction_kind(data) else { return false };
            if tag == ZirTag::LazyBody || (kind == SyntaxKind::TOKEN_TREE && close == at) {
                token = tokens.end;
                at = close;
            } else {
                if ends.len() >= super::machine::MAX_FRAME_DEPTH {
                    return false;
                }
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
    let (Some(sig), Some(&base), Ok(item_id)) = (
        zir.item_sig_range.get(item), zir.item_file_starts.get(item), u32::try_from(item),
    ) else {
        m.parse_error();
        return;
    };
    let Ok(start) = usize::try_from(sig.start) else {
        m.parse_error();
        return;
    };
    if zir.inst_tokens.get(start) != zir.item_tokens.get(item) {
        m.parse_error();
        return;
    }
    // The root extent also includes any tokens after a nested body range.
    let size = if zir.tags.get(start).copied().and_then(ZirTag::from_byte) == Some(ZirTag::MacroCall) {
        Some(1)
    } else {
        zir.data.get(start).and_then(|&data| usize::try_from(data >> 32).ok())
    };
    let Some(end) = size.and_then(|size| start.checked_add(size)).filter(|&end| end > start && end <= zir.tags.len()) else {
        m.parse_error();
        return;
    };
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
        zir, base, item: item_id, at: start, end, mode,
        closes: ends,
        replay: None,
    };
    m.expanding = expand.is_some();
    run_events(m, expand, |m| match cursor.step(m) {
        Some(progress) => progress,
        None => {
            m.parse_error();
            false
        }
    });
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
        let source = self.item_tokens.get(item)
            .filter(|tokens| tokens.start <= tokens.end)
            .and_then(|_| self.item_source_range(item))
            .and_then(|range| {
                let text = core::str::from_utf8(self.strings.get(range.as_range())?).ok()?;
                Some((range, text))
            });
        let edition = match self.edition {
            parser::Edition::Edition2015 => super::Edition::E2015,
            parser::Edition::Edition2018 => super::Edition::E2018,
            parser::Edition::Edition2021 => super::Edition::E2021,
            parser::Edition::Edition2024 => super::Edition::E2024,
        };
        // The item slice has lost the file's leading attributes. Replay the
        // same grammar that produced the slab, including in nested expansions.
        let Some((range, text)) = source else {
            let mut m = Machine::new_with_scratch(
                "", mode, edition, self.extensions, self.verification, cfg, values, alloc, alloc,
            );
            m.parse_error();
            return m.finish();
        };
        super::item_end(text, alloc)?;
        let mut m = Machine::new_with_scratch(
            text, mode, edition, self.extensions, self.verification, cfg, values, alloc, alloc,
        );
        if let Some(origins) = origins {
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
#[test]
fn item_preflight_rejects_unknown_tags_and_conflicting_token_flags() -> Result<(), &'static str> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut file = guard(with alloc = alloc { ZirFile::parse("fn f() {}") }.map_err(|_| "parse failed")?, alloc);
    let root = file.item_sig_range.first().ok_or("missing item")?.start;
    let start = usize::try_from(root).map_err(|_| "invalid item index")?;
    let size = usize::try_from(*file.data.get(start).ok_or("missing item data")? >> 32)
        .map_err(|_| "invalid item size")?;
    let end = start.checked_add(size).ok_or("invalid item extent")?;
    let valid = |file: &ZirFile| {
        let mut ends = vector::<Close>(alloc);
        with alloc = alloc { valid_item_events(file.view(), start, end, &mut ends) }
    };
    assert!(valid(&file));
    *file.flags.get_mut(start).ok_or("missing flags")? |= inst_flags::TOKEN;
    assert!(!valid(&file));
    *file.flags.get_mut(start).ok_or("missing flags")? &= !inst_flags::TOKEN;
    *file.tags.get_mut(start).ok_or("missing tag")? = u8::MAX;
    assert!(!valid(&file));
    Ok(())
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

    fn lower(text: &str) -> Result<ZirBody<'static, '_>, &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut expand = ByName::new(&[], def_at(), NoHost, alloc);
        let body = lower_body_expanding(
            text, Edition::E2024, &mut TestCfg, &mut NoModule, &mut expand, alloc,
        ).map_err(|_| "could not lower local macro body")?;
        assert!(expand.findings().is_empty(), "{:?}", expand.findings());
        assert!(body.view().diags.is_empty(), "{:?}", body.view().diags);
        Ok(body)
    }

    #[test]
    fn body_recursion_counts_the_empty_call_and_keeps_the_written_site() -> Result<(), &'static str> {
        use crate::body::{Cfg, CfgAnswer, Why};

        struct Limit(u32);
        impl Cfg for Limit {
            fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
                CfgAnswer::No
            }
            fn recursion_limit(&self) -> u32 {
                self.0
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let call = std::format!("count!({})", "a ".repeat(200));
        let text = std::format!("fn f() {{
            macro_rules! count {{
                () => {{ 0usize }};
                ($x:tt $($rest:tt)*) => {{ 1usize + count!($($rest)*) }};
            }}
            {call}
        }}");
        for limit in [0, 128, 200, 201, 512] {
            let mut expand = ByName::new(&[], def_at(), NoHost, alloc);
            let body = lower_body_expanding(
                &text, Edition::E2024, &mut Limit(limit), &mut NoModule, &mut expand, alloc,
            ).map_err(|_| "could not lower count!")?;
            let view = body.view();
            assert!(expand.findings().is_empty(), "{:?}", expand.findings());
            assert_eq!(view.expansion_calls().count(), usize::try_from(limit.min(201)).map_err(|_| "depth")?);
            let refusals = view.unhandled().filter(|u| u.why == Why::TooDeep).count();
            assert_eq!(refusals, usize::from(limit < 201));
            if let Some(last) = view.expansion_calls().last() {
                let site = view.site(last).map_err(|_| "missing count! call site")?;
                assert_eq!(site.get(&text), Some(call.as_str()));
            }
        }
        Ok(())
    }

    #[test]
    fn local_templates_capture_each_definition_even_with_raw_shadowing() -> Result<(), &'static str> {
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
            let body = lower(text)?;
            let view = body.view();
            let count = u32::try_from(view.pats.len()).map_err(|_| "too many patterns")?;
            let mut bindings = std::vec::Vec::new();
            for id in (0..count).map(PatId) {
                if let Pat::Bind { name, .. } = view.pat(id).map_err(|_| "invalid pattern")? {
                    if view.name_text(name).map_err(|_| "invalid binding name")? == "x" {
                        bindings.push(id);
                    }
                }
            }
            assert_eq!(bindings.len(), 2, "{text}");
            let mut expected = bindings.into_iter();
            let count = u32::try_from(view.exprs.len()).map_err(|_| "too many expressions")?;
            for id in (0..count).map(ExprId) {
                if let Expr::Local { pat, .. } = view.expr(id).map_err(|_| "invalid expression")? {
                    assert_eq!(Some(pat), expected.next(), "{text}");
                }
            }
            assert_eq!(expected.next(), None, "{text}");
        }
        Ok(())
    }

    #[test]
    fn visible_macros_follow_scope_pop_and_same_depth_replacement() -> Result<(), &'static str> {
        let body = lower("fn f() {
            macro_rules! m { () => { 1 } }
            let _ = m!();
            { macro_rules! m { () => { 2 } } let _ = (m!(), m!()); }
            { macro_rules! m { () => { 3 } } let _ = m!(); }
            let _ = m!();
        }")?;
        let view = body.view();
        let count = u32::try_from(view.exprs.len()).map_err(|_| "too many expressions")?;
        let mut expected = ["1", "2", "2", "3", "1"].into_iter();
        for id in (0..count).map(ExprId) {
            if let Expr::Lit(_) = view.expr(id).map_err(|_| "invalid expression")? {
                let range = view.expr_range(id).map_err(|_| "missing literal range")?;
                let literal = view.text_at(range).map_err(|_| "invalid literal range")?;
                assert_eq!(Some(literal), expected.next());
            }
        }
        assert_eq!(expected.next(), None);
        Ok(())
    }

    #[test]
    fn nested_macro_ends_restore_the_written_repeat_length() -> Result<(), &'static str> {
        let body = lower("fn f() {
            macro_rules! one { () => { 1 } }
            macro_rules! n { () => { 2 + one!() } }
            let _ = [0u8; 1 + n!()];
        }")?;
        let view = body.view();
        assert_eq!(view.expansion_calls().count(), 2);
        let count = u32::try_from(view.exprs.len()).map_err(|_| "too many expressions")?;
        for id in (0..count).map(ExprId) {
            if let Expr::Repeat { len, .. } = view.expr(id).map_err(|_| "invalid expression")? {
                let range = view.expr_range(len).map_err(|_| "missing repeat length range")?;
                assert_eq!(view.text_at(range).map_err(|_| "invalid repeat length range")?, "1 + n!()");
                return Ok(());
            }
        }
        Err("missing repeat length")
    }
}

#[cfg(test)]
pub(super) mod match_tests {
    use crate::body::{
        Arm, DiagKind, Edition, Expr, ExprId, List, MatchSource, MethodCall, NoModule, RowIdx, Stmt, StmtId,
        TestCfg, ZirBody, ZirBodyView, lower_body,
    };

    fn lower(src: &str) -> Result<ZirBody<'static, '_>, &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(|_| "could not lower body")
    }

    fn expr_text<'a>(view: &ZirBodyView<'a>, id: ExprId) -> Result<&'a str, &'static str> {
        let range = view.expr_range(id).map_err(|_| "missing expression range")?;
        view.text_at(range).map_err(|_| "invalid expression range")
    }

    fn tail(view: &ZirBodyView<'_>) -> Result<ExprId, &'static str> {
        assert!(view.diags.is_empty(), "{:?}", view.diags);
        let (root, _) = view.body().ok_or("missing body")?;
        let Expr::Block { tail: Some(tail), .. } = view.expr(root).map_err(|_| "invalid expr")? else {
            return Err("expected tail");
        };
        Ok(tail)
    }

    fn normal(view: &ZirBodyView<'_>, id: ExprId, full: &str, input: &str) -> Result<(ExprId, List), &'static str> {
        let Expr::Match { scrutinee, arms, source: MatchSource::Normal } = view.expr(id).map_err(|_| "invalid expr")? else {
            return Err("expected match");
        };
        assert_eq!(expr_text(view, id)?, full);
        assert_eq!(expr_text(view, scrutinee)?, input);
        Ok((scrutinee, arms))
    }

    #[test]
    fn match_forms_keep_expression_scrutinee_arm_and_body_ranges() -> Result<(), &'static str> {
        for full in [
            "match x { 0 => 1, _ => 2 }",
            "x.match { 0 => 1, _ => 2 }",
            "x |> match { 0 => 1, _ => 2 }",
            "#[outer] x.match { #![inner] 0 => 1, _ => 2 }",
        ] {
            let src = std::format!("fn f() {{ {full} }}");
            let body = lower(&src)?;
            let view = body.view();
            let (_, arms) = normal(&view, tail(&view)?, full, "x")?;
            assert_eq!(arms.len, 2);
            for (offset, arm_text, body_text) in [(0, "0 => 1,", "1"), (1, "_ => 2", "2")] {
                let row = arms.start.checked_add(offset).ok_or("arm offset overflow")?;
                let range = view.row_range(row).map_err(|_| "missing arm range")?;
                assert_eq!(view.text_at(range).map_err(|_| "invalid arm range")?, arm_text);
                let arm = Arm::decode(view.row(RowIdx(row)).map_err(|_| "invalid row")?).map_err(|_| "invalid arm")?;
                assert_eq!(expr_text(&view, arm.body)?, body_text);
            }
        }
        Ok(())
    }

    #[test]
    fn match_suffixes_chain_and_nest_in_arm_bodies() -> Result<(), &'static str> {
        let body = lower("fn f() { x.foo().match { Some(v) => v, None => 0 }.bar() }")?;
        let view = body.view();
        let Expr::MethodCall { row, .. } = view.expr(tail(&view)?).map_err(|_| "invalid expr")? else {
            return Err("expected .bar()");
        };
        let call = MethodCall::decode(view.row(row).map_err(|_| "invalid row")?).map_err(|_| "invalid method call")?;
        assert_eq!(view.name_text(call.name).map_err(|_| "invalid name text")?, "bar");
        let (input, arms) = normal(&view, call.receiver, "x.foo().match { Some(v) => v, None => 0 }", "x.foo()")?;
        assert!(matches!(view.expr(input), Ok(Expr::MethodCall { .. })));
        assert_eq!(arms.len, 2);

        let body = lower("fn f() { x.match { a => a.match { _ => 1 } }.match {} }")?;
        let view = body.view();
        let outer = "x.match { a => a.match { _ => 1 } }";
        let (id, arms) = normal(&view, tail(&view)?, "x.match { a => a.match { _ => 1 } }.match {}", outer)?;
        assert_eq!(arms.len, 0);
        let (_, arms) = normal(&view, id, outer, "x")?;
        let [row] = view.rows(arms).map_err(|_| "invalid rows")? else {
            return Err("expected one arm");
        };
        let arm = Arm::decode(*row).map_err(|_| "invalid arm")?;
        let (input, _) = normal(&view, arm.body, "a.match { _ => 1 }", "a")?;
        assert!(matches!(view.expr(input), Ok(Expr::Local { pat, .. }) if pat == arm.pat));
        Ok(())
    }

    pub(in crate::body) fn assert_hoisted_pipe(
        view: &ZirBodyView<'_>,
        block: ExprId,
        (input, stage): (&str, &str),
    ) -> Result<(), &'static str> {
        let Expr::Block { stmts, tail: Some(tail), .. } = view.expr(block).map_err(|_| "invalid pipe")? else {
            return Err("expected pipe block with tail");
        };
        let &[stmt] = view.ids(stmts).map_err(|_| "invalid pipe statements")? else {
            return Err("expected one pipe statement");
        };
        let Stmt::Let { pat, init: Some(init), else_: None, .. } =
            view.stmt(StmtId(stmt)).map_err(|_| "invalid let")? else {
            return Err("expected pipe binding");
        };
        let call_args = |id, name: &str| {
            let Expr::Call { callee, args } = view.expr(id).map_err(|_| "invalid call")? else {
                return Err("expected call");
            };
            assert!(matches!(view.expr(callee), Ok(Expr::Path(_))));
            assert_eq!(expr_text(view, callee)?, name);
            view.ids(args).map_err(|_| "invalid call arguments")
        };
        assert!(call_args(init, input)?.is_empty());
        assert_eq!(expr_text(view, init)?, std::format!("{input}()"));
        let &[arg] = call_args(tail, stage)? else {
            return Err("expected exactly one argument");
        };
        let local = ExprId(arg);
        assert!(matches!(view.expr(local), Ok(Expr::Local { pat: binding, .. }) if binding == pat));
        assert_eq!(expr_text(view, local)?, expr_text(view, init)?);
        Ok(())
    }

    #[test]
    fn pipe_match_keeps_the_call_and_guard_scrutinees_distinct() -> Result<(), &'static str> {
        let full = "input() |> f |> match { v if v.match { _ => true } => v, _ => 0 }";
        let src = std::format!("fn test() {{ {full} }}");
        let body = lower(&src)?;
        let view = body.view();
        let (input, arms) = normal(&view, tail(&view)?, full, "input() |> f")?;
        assert_hoisted_pipe(&view, input, ("input", "f"))?;
        let [first, _] = view.rows(arms).map_err(|_| "invalid arms")? else {
            return Err("expected two arms");
        };
        let arm = Arm::decode(*first).map_err(|_| "invalid guarded arm")?;
        let guard = arm.guard.ok_or("missing guard")?;
        let (local, _) = normal(&view, guard, "v.match { _ => true }", "v")?;
        for id in [local, arm.body] {
            assert!(matches!(view.expr(id), Ok(Expr::Local { pat, .. }) if pat == arm.pat));
        }
        Ok(())
    }

    #[test]
    fn match_condition_leaves_the_if_body_intact() -> Result<(), &'static str> {
        for cond_text in ["x.match { true => true, false => false }", "x |> match { true => true, false => false }"] {
            let src = std::format!("fn f() {{ if {cond_text} {{}} }}");
            let body = lower(&src)?;
            let view = body.view();
            let Expr::If { cond, then, else_: None } = view.expr(tail(&view)?).map_err(|_| "invalid expr")? else {
                return Err("expected if");
            };
            let (_, arms) = normal(&view, cond, cond_text, "x")?;
            assert_eq!(arms.len, 2);
            assert_eq!(expr_text(&view, then)?, "{}");
        }
        Ok(())
    }

    #[test]
    fn missing_match_arms_recover_at_semicolon() -> Result<(), &'static str> {
        let body = lower("fn f() { x.match; y.match { _ => 1 } }")?;
        let view = body.view();
        let mut diags = view.diags();
        let diag = diags.next().ok_or("missing syntax diagnostic")?.map_err(|_| "invalid diagnostic")?;
        assert_eq!(diag.kind, DiagKind::Syntax);
        assert!(diags.next().is_none());
        let (root, _) = view.body().ok_or("missing body")?;
        let Expr::Block { stmts, tail: Some(last), .. } = view.expr(root).map_err(|_| "invalid expr")? else {
            return Err("expected block");
        };
        let [stmt] = view.ids(stmts).map_err(|_| "invalid ids")? else {
            return Err("expected one statement");
        };
        let Stmt::Expr { expr, semi: true } = view.stmt(StmtId(*stmt)).map_err(|_| "invalid stmt")? else {
            return Err("expected statement");
        };
        assert_eq!(view.expr(expr).map_err(|_| "invalid expr")?, Expr::Missing);
        let missing = view.expr_range(expr).map_err(|_| "invalid expr range")?;
        assert_eq!(view.text_at(missing).map_err(|_| "invalid text at")?, "x.match");
        let end = missing.raw().end;
        assert_eq!(diag.range.raw(), crate::body::Range::new(end, end));
        normal(&view, last, "y.match { _ => 1 }", "y")?;
        Ok(())
    }
}
