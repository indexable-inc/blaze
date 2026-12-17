//! A borrowed view of the call. Delimiter validation indexes the groups once, and fragment
//! parses build parser words only for the windows they read.

use crate::atoms::wide;
use crate::frame::Frame;
use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use crate::guarded::{Guarded, guard};
use parser::{PrefixEntryPoint, Step, SyntaxKind, Tokens};

use super::{At, CallError, Def, DefTok, Engine, First, Msg, SITE};
use crate::{
    call::{Call, CallKind, Checked},
    error::{ExpandError, Stream, StreamError, Table},
    expansion::TokenOrigin,
    tokens::{Delim, Edition, Ident, LitKind, Raw, Spacing, Token, TokenKind, TokenStream, WholeText, parser_edition},
};

const JOINT_QUOTE: TokenKind = TokenKind::Punct { char: '\'', spacing: Spacing::Joint };

/// Where a token of the view is from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Src {
    Input(u32),
    Args(u32),
    /// The parentheses an `attr(..)` rule's input is put in.
    Made,
}

/// One row of matching metadata. The token itself stays in its original stream.
#[derive(Clone, Copy)]
struct Position {
    close: u32,
    suffix: u32,
}

fn record_pair(positions: &mut [Position], open: u32, close: u32) -> Option<()> {
    positions.get_mut(wide(open))?.close = close;
    positions.get_mut(wide(close))?.suffix = 0;
    Some(())
}

/// One level of the view: the tokens `at..end`, the inside of one group.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Level {
    pub(crate) at: u32,
    pub(crate) end: u32,
}

impl Level {
    pub(crate) fn is_empty(self) -> bool {
        self.at >= self.end
    }
}

/// The logical sequence is either the input alone, or `( args ) ( input )`. The four
/// parentheses have no source stream and carry the call site's edition.
pub(crate) struct View<'c, 'f> {
    _checked: Checked,
    input: &'c TokenStream<'c>,
    args: Option<&'c TokenStream<'c>>,
    input_start: u32,
    len: u32,
    pub(super) depth: usize,
    positions: Guarded<'f, CapVec<Position>>,
    site: Edition,
    /// The parser's words of the window a fragment is parsed in, then [`Tokens::PAD`] words
    /// `EOF`: made for the window's tokens alone, so a parse costs by the fragment's length,
    /// not the input's.
    window: Guarded<'f, CapVec<u32>>,
}

impl<'c, 'f> View<'c, 'f> {
    /// Derive both the layout and the streams to index from the same call.
    pub(crate) fn new_in(
        call: &Call<'c>,
        frame: &'f Frame,
    ) -> Result<View<'c, 'f>, ExpandError> {
        with alloc = Alloc::of(frame) {
            Self::new(call)
        }
    }

    fn new(
        call: &Call<'c>,
    ) -> Result<View<'c, 'f>, ExpandError> using alloc: Alloc<'f> {
        let input = call.input();
        let args = call.attr_args();
        // Each stream fits separately. A combined attribute view must fit as well.
        let total = match call.kind {
            CallKind::Attr { .. } => input.len().checked_add(4)
                .and_then(|n| n.checked_add(args.map_or(0, TokenStream::len))),
            CallKind::FnLike { .. } | CallKind::Derive { .. } => Some(input.len()),
        };
        let Some(len) = total.and_then(|n| u32::try_from(n).ok()) else {
            call.check()?;
            return Err(ExpandError::Stream {
                stream: None,
                error: StreamError::TooLarge { table: Table::Tokens },
            });
        };
        crate::limit::check_table::<Position>(0, wide(len), Table::Tokens)?;
        let input_start = (len - crate::tokens::index(input.len())).saturating_sub(1);
        let row = Position { close: super::NONE, suffix: 1 };
        let mut positions = guard(CapVec::from_elem(row, wide(len)), alloc);
        // Check the input first, even though the arguments precede it in the logical view.
        // Answers are validated in order too, but are never visible to the matcher.
        let mut invalid = None;
        let checked = call.check_groups(|stream, open, close| {
            let base = match stream {
                Stream::Input => input_start,
                Stream::AttrArgs => 1,
                Stream::Answer(_) => return,
                Stream::Def | Stream::Params | Stream::Produced => {
                    invalid = Some(ExpandError::Unbalanced { stream, token: open });
                    return;
                }
            };
            if record_pair(&mut positions.0, base + open, base + close).is_none() {
                invalid = Some(ExpandError::Unbalanced { stream, token: open });
            }
        })?;
        if let Some(error) = invalid {
            return Err(error);
        }
        if input_start != 0 {
            record_pair(&mut positions.0, 0, input_start - 2)
                .ok_or(ExpandError::Unbalanced { stream: Stream::AttrArgs, token: 0 })?;
            record_pair(&mut positions.0, input_start - 1, len - 1)
                .ok_or(ExpandError::Unbalanced { stream: Stream::Input, token: 0 })?;
        }
        // Non-close tokens count once. Subtracting two suffixes counts any nested level.
        let mut suffix = 0;
        let (mut depth, mut nesting) = (0usize, 0usize);
        for pos in positions.0.iter_mut().rev() {
            // Reverse order opens a level at a close and leaves it at the paired open.
            if pos.suffix == 0 {
                nesting += 1;
                depth = depth.max(nesting);
            } else if pos.close != super::NONE {
                nesting -= 1;
            }
            suffix += pos.suffix;
            pos.suffix = suffix;
        }
        Ok(View {
            _checked: checked,
            input,
            args,
            input_start,
            len,
            positions,
            depth,
            site: call.site.edition,
            window: guard(CapVec::new(), alloc),
        })
    }

    pub(crate) fn len(&self) -> u32 {
        self.len
    }

    pub(crate) fn remaining(&self, level: Level) -> usize {
        let suffix = |at: u32| {
            self.positions.0.get(wide(at)).map_or(0, |pos| pos.suffix)
        };
        if level.is_empty() { 0 } else { wide(suffix(level.at).saturating_sub(suffix(level.end))) }
    }

    fn src(&self, at: u32) -> Src {
        if self.input_start == 0 {
            Src::Input(at)
        } else if at >= self.input_start && at < self.len - 1 {
            Src::Input(at - self.input_start)
        } else if at > 0 && at < self.input_start - 2 {
            Src::Args(at - 1)
        } else {
            Src::Made
        }
    }

    /// The whole input: the top level.
    pub(crate) fn top(&self) -> Level {
        Level { at: 0, end: self.len() }
    }

    fn source(&self, at: u32) -> Option<(&'c TokenStream<'c>, &'c Token)> {
        let (stream, i) = match self.src(at) {
            Src::Input(i) => (self.input, i),
            Src::Args(i) => (self.args?, i),
            Src::Made => return None,
        };
        Some((stream, stream.tokens().get(wide(i))?))
    }

    pub(crate) fn kind(&self, at: u32) -> TokenKind {
        match self.source(at) {
            Some((_, token)) => token.kind,
            None if at >= self.len => TokenKind::Close(Delim::Invisible),
            None if at == 0 || at + 1 == self.input_start => TokenKind::Open(Delim::Paren),
            None => TokenKind::Close(Delim::Paren),
        }
    }

    /// The close of the group opened at `at`.
    pub(crate) fn close_of(&self, at: u32) -> u32 {
        self.positions.0.get(wide(at)).map_or(self.len, |pos| pos.close.min(self.len))
    }

    /// The inside of the group opened at `at`.
    pub(crate) fn inside(&self, at: u32) -> Level {
        Level { at: at.saturating_add(1), end: self.close_of(at) }
    }

    /// The token after the tree at `at`.
    pub(crate) fn after_tree(&self, at: u32) -> u32 {
        match self.kind(at) {
            TokenKind::Open(_) => self.close_of(at).saturating_add(1),
            TokenKind::Ident { .. } | TokenKind::Literal { .. }
            | TokenKind::Punct { .. } | TokenKind::Close(_) => at.saturating_add(1),
        }
    }

    pub(crate) fn text(&self, at: u32) -> &'c str {
        self.source(at).map_or("", |(stream, token)| stream.text_of(token))
    }

    /// The bytes a match compares.
    pub(crate) fn bytes(&self, at: u32) -> &'c [u8] {
        self.text(at).as_bytes()
    }

    /// The spelling a copy writes.
    pub(crate) fn whole(&self, at: u32) -> WholeText<'c> {
        WholeText::of(self.text(at))
    }

    pub(crate) fn edition(&self, at: u32) -> Edition {
        self.source(at).map_or(self.site, |(stream, token)| stream.edition_of(token.ctx))
    }

    /// The origin of the token at `at` where an output token or a diagnostic names it.
    pub(crate) fn origin(&self, at: u32) -> TokenOrigin {
        match self.src(at) {
            Src::Input(i) => TokenOrigin::Input(i),
            Src::Args(i) => TokenOrigin::AttrArgs(i),
            Src::Made => SITE,
        }
    }

    /// The source token's spacing, which a written token follows ([`super::transcribe`]).
    pub(crate) fn char(&self, at: u32) -> Option<char> {
        match self.kind(at) {
            TokenKind::Punct { char, .. } => Some(char),
            TokenKind::Ident { .. } | TokenKind::Literal { .. }
            | TokenKind::Open(_) | TokenKind::Close(_) => None,
        }
    }

    /// Whether `level`'s first tree can be the first of an arm whose first location is `first`.
    pub(crate) fn admits(&self, def: Def<'_>, first: First) -> bool {
        let top = self.top();
        match first {
            First::Any => true,
            First::Empty => top.is_empty(),
            First::Crate | First::Group(_) | First::Token(_) if top.is_empty() => false,
            First::Crate => {
                matches!(self.kind(0), TokenKind::Ident { .. }) && self.bytes(0) == b"$crate"
            }
            First::Group(delim) => self.kind(0) == TokenKind::Open(delim),
            First::Token(tok) => match (def.kind(tok), self.kind(0)) {
                (TokenKind::Ident { .. }, TokenKind::Ident { .. }) => {
                    Ident(def.text(tok)) == Ident(self.text(0))
                }
                (TokenKind::Literal { suffix_len: a, .. }, TokenKind::Literal { suffix_len: b, .. }) => {
                    Ident::literal(def.text(tok), a) == Ident::literal(self.text(0), b)
                }
                (TokenKind::Punct { char: a, .. }, TokenKind::Punct { char: b, .. }) => a == b,
                // An invisible group may hold what an earlier expansion matched.
                (_, TokenKind::Open(Delim::Invisible)) => true,
                (TokenKind::Open(_) | TokenKind::Close(_), _)
                | (_, TokenKind::Close(_) | TokenKind::Open(Delim::Paren | Delim::Bracket | Delim::Brace))
                | (TokenKind::Ident { .. }, TokenKind::Literal { .. } | TokenKind::Punct { .. })
                | (TokenKind::Literal { .. }, TokenKind::Ident { .. } | TokenKind::Punct { .. })
                | (TokenKind::Punct { .. }, TokenKind::Ident { .. } | TokenKind::Literal { .. }) => false,
            },
        }
    }

    /// How many tokens of punctuation from `at` glue into one, within `level`.
    pub(crate) fn glued(&self, at: u32, end: u32) -> u8 {
        super::glued_len(|i| (i < end).then(|| self.kind(i)), at)
    }

    pub(super) fn lifetime_at(&self, at: u32, end: u32) -> bool {
        end.saturating_sub(at) >= 2 && self.kind(at) == JOINT_QUOTE
            && matches!(self.kind(at + 1), TokenKind::Ident { .. })
    }

    /// The parser's words of the tokens `from..to` in `self.window`, padded: what [`words_of`]
    /// gives those tokens in the whole input ([`words_range`]).
    fn make_window(&mut self, from: u32, to: u32) {
        let alloc = self.window.1;
        with alloc = alloc {
            let mut storage = blaze_own::replace_linear(&mut self.window, guard(CapVec::new(), alloc));
            let window = &mut storage.0;
            window.clear();
            window.reserve(wide(to - from) + Tokens::PAD);
            words_range(from, to, self.len(), |at| (self.kind(at), self.text(at), self.edition(at)),
                |word| window.push(word), |_| {});
            for _ in 0..Tokens::PAD {
                window.push(Tokens::EOF_WORD);
            }
            self.window = storage;
        }
    }

    /// Whether the fragment at the start of `level` is its one token, by the grammar with no
    /// parse: a plain name (no keyword, contextual or strict, of its edition; not `_`; no
    /// lifetime) as an expression, type, path or pattern, or a literal as an expression or
    /// pattern, followed by nothing, `,` or `;`, which end each of them. What the parser gives
    /// for these, without its cost.
    fn one_token_fragment(&self, entry: PrefixEntryPoint, level: Level) -> bool {
        let at = level.at;
        if at >= level.end {
            return false;
        }
        let next = at + 1;
        // astlog-ignore: expand-hand-extent (the macro language: a separator of `$(..),*`)
        let ends = next == level.end || matches!(self.char(next), Some(',' | ';'));
        if !ends {
            return false;
        }
        match self.kind(at) {
            TokenKind::Ident { .. } => {
                let Ok(text) = core::str::from_utf8(self.bytes(at)) else { return false };
                let edition = parser_edition(self.edition(at));
                matches!(
                    entry,
                    PrefixEntryPoint::Expr
                        | PrefixEntryPoint::Ty
                        | PrefixEntryPoint::Path
                        | PrefixEntryPoint::Pat
                        | PrefixEntryPoint::PatTop
                ) && text != "_"
                    && !text.starts_with('\'')
                    && SyntaxKind::from_keyword(text, edition).is_none()
                    && SyntaxKind::from_contextual_keyword(text, edition).is_none()
            }
            TokenKind::Literal { kind, .. } => {
                kind != LitKind::Err
                    && matches!(
                        entry,
                        PrefixEntryPoint::Expr | PrefixEntryPoint::Pat | PrefixEntryPoint::PatTop
                    )
            }
            TokenKind::Open(_) | TokenKind::Close(_) | TokenKind::Punct { .. } => false,
        }
    }

    /// Parses a fragment of `entry` at the start of `level`: where the input goes on after it,
    /// and the first error, as mbe's `expect_fragment` gives them; and whether it [`Joins`].
    #[cfg(test)]
    pub(crate) fn parse_fragment(
        &mut self,
        engine: &mut Engine<'_, '_, 'f>,
        entry: PrefixEntryPoint,
        level: Level,
    ) -> (u32, Option<CallError>, Joins) {
        self.try_parse_fragment(engine, entry, level).expect("test fragment fits the matcher budget")
    }

    pub(super) fn try_parse_fragment(
        &mut self,
        engine: &mut Engine<'_, '_, 'f>,
        entry: PrefixEntryPoint,
        level: Level,
    ) -> Result<(u32, Option<CallError>, Joins), super::Bound> {
        if self.one_token_fragment(entry, level) {
            return Ok((level.at + 1, None, Joins::No));
        }
        // The parser reads the level's first tokens, a window doubled until it provably read
        // nothing past it: its position only moves forward, and it reads at most
        // `LOOKAHEAD - 1` tokens past it, so a parse that ended `LOOKAHEAD` words before the
        // window's end is the parse of the whole level, whatever the window (mbe's
        // `expect_fragment` doubles a window of trees by the same test). The window is of whole
        // trees (a fragment that is a few trees is parsed once), but a tree that would take it
        // past `cap` tokens is left out unless the parse before asked for it (`least`): a
        // large group after a short fragment is not read. Its words are made for it alone, so
        // a parse costs by the fragment's length, not by the trees after it or the input's.
        const FIRST_TREES: usize = 8;
        const FIRST_TOKENS: u32 = 16;
        let (mut trees, mut cap, mut least) = (FIRST_TREES, FIRST_TOKENS, 1usize);
        // A visibility, type, path or attribute's inside is short and often stands before a
        // large group it does not reach; an item, block, statement, expression or pattern
        // usually ends in its large group, so leaving that out would only add a parse.
        let short = matches!(
            entry,
            PrefixEntryPoint::Vis | PrefixEntryPoint::Ty | PrefixEntryPoint::Path | PrefixEntryPoint::MetaItem
        );
        let start = level.at;
        let first_counts =
            !level.is_empty() && self.kind(start) == TokenKind::Open(Delim::Invisible);
        let output = loop {
            let mut end = start;
            let mut taken = 0;
            while taken < trees && end < level.end {
                let next = self.after_tree(end);
                if short && taken >= least && next - start > cap {
                    break;
                }
                end = next;
                taken += 1;
            }
            let whole = end >= level.end;
            engine.budget.charge(u64::from(end - start))?;
            self.make_window(start, end);
            let tokens = Tokens::new(&self.window.0, true);
            let tokens = if first_counts { tokens } else { tokens.without_first_fragment() };
            let len = tokens.len();
            let output = entry.parse(tokens);
            if whole || consumed(&output) + LOOKAHEAD <= len {
                break output;
            }
            trees = trees.saturating_mul(2);
            cap = cap.saturating_mul(2);
            least = taken + 1;
        };
        let mut cursor = Cursor { at: start, end: level.end, depth: 0 };
        let mut error = None;
        // The fragment's node (the first entered), the node at depth 2 being read, the depth.
        let (mut root, mut second, mut depth) = (None, None, 0u32);
        let mut joins = Joins::No;
        for step in output.iter() {
            match step {
                Step::Enter { kind } => {
                    depth += 1;
                    match depth {
                        1 if root.is_none() => root = Some(kind),
                        2 => second = Some(kind),
                        _ => {}
                    }
                    // `A | B`, `| A`: an or-pattern is a list of `|`.
                    if depth == 1 && kind == SyntaxKind::OR_PAT {
                        joins = Joins::Yes;
                    }
                }
                Step::Exit => depth = depth.saturating_sub(1),
                Step::Token { kind, n_input_tokens } => {
                    // `A + B`, `dyn A + B`, `impl A + B`: a `+` of the type's bounds.
                    if depth == 2
                        && kind == SyntaxKind::PLUS
                        && second == Some(SyntaxKind::TYPE_BOUND_LIST)
                        && matches!(root, Some(SyntaxKind::DYN_TRAIT_TYPE | SyntaxKind::IMPL_TRAIT_TYPE))
                    {
                        joins = Joins::Yes;
                    }
                    for _ in 0..n_input_tokens {
                        cursor.skip_invisible(self);
                        // Count source tokens, even when recovery remaps the parser word.
                        if self.lifetime_at(cursor.at, cursor.end) {
                            cursor.bump_or_end(self);
                        }
                        cursor.bump_or_end(self);
                    }
                }
                Step::FloatSplit { ends_in_dot } => {
                    cursor.skip_invisible(self);
                    cursor.bump_or_end(self);
                    let exits = if ends_in_dot { 1 } else { 2 };
                    depth = depth.saturating_sub(exits);
                }
                Step::Error { msg } => {
                    if error.is_none() {
                        let at = cursor.tree_origin(self);
                        error = Some(CallError::Binding(at, engine.keep_text(msg)?));
                    }
                }
            }
        }
        cursor.leave_invisible(self);
        if error.is_none() && cursor.depth != 0 {
            let at = match level.is_empty() {
                true => SITE,
                false => self.origin(start),
            };
            error = Some(CallError::Binding(at, Msg::Static(expected_entry(entry))));
        }
        while cursor.depth != 0 {
            cursor.bump_or_end(self);
        }
        Ok((cursor.at, error, joins))
    }
}

/// Whether a fragment the parser read is a list that a parse of the output would join with
/// the tokens around it where it is put: an or-pattern (`A | B` in `&$p`) or a type of bounds
/// (`A + B` in `&$t`). rustc reads a fragment as one operand (its invisible group is one
/// token tree, parsed whole); the transcriber puts such a fragment in parentheses, as it does
/// an expression (`2 * $e` of `1 + 2` is `2 * (1 + 2)`: transcribe.rs `var`, mbe's), so every
/// parse of the output, a body's lowering and a derive's input alike, reads it whole.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Joins {
    No,
    Yes,
}

/// tt's buffer cursor over the flat tokens: `depth` groups entered within the level.
struct Cursor {
    at: u32,
    end: u32,
    depth: u32,
}

impl Cursor {
    fn at_group_end(&self, view: &View<'_, '_>) -> bool {
        self.depth > 0 && matches!(view.kind(self.at), TokenKind::Close(_))
    }

    fn bump_or_end(&mut self, view: &View<'_, '_>) {
        if self.at_group_end(view) {
            self.depth -= 1;
            self.at += 1;
            return;
        }
        if self.at >= self.end {
            return;
        }
        if matches!(view.kind(self.at), TokenKind::Open(_)) {
            self.depth += 1;
        }
        self.at += 1;
    }

    fn leave_invisible(&mut self, view: &View<'_, '_>) {
        while self.depth > 0 && view.kind(self.at) == TokenKind::Close(Delim::Invisible) {
            self.depth -= 1;
            self.at += 1;
        }
    }

    fn skip_invisible(&mut self, view: &View<'_, '_>) {
        loop {
            self.leave_invisible(view);
            if !self.at_group_end(view)
                && self.at < self.end
                && view.kind(self.at) == TokenKind::Open(Delim::Invisible)
            {
                self.depth += 1;
                self.at += 1;
            } else {
                break;
            }
        }
    }

    /// The origin of the tree at the cursor, or the call site at a group's or the level's end.
    fn tree_origin(&self, view: &View<'_, '_>) -> At {
        match self.at_group_end(view) || self.at >= self.end {
            true => SITE,
            false => view.origin(self.at),
        }
    }
}

/// Unconsumed words needed to prove a prefix parse never saw the window's end.
pub(crate) const LOOKAHEAD: usize = 6;

/// The parser's words a parse took.
pub(crate) fn consumed(output: &parser::Output) -> usize {
    output
        .iter()
        .map(|step| match step {
            Step::Token { n_input_tokens, .. } => usize::from(n_input_tokens),
            Step::FloatSplit { .. } => 1,
            Step::Enter { .. } | Step::Exit | Step::Error { .. } => 0,
        })
        .sum()
}

/// mbe's `expected {entry:?}`.
fn expected_entry(entry: PrefixEntryPoint) -> &'static str {
    match entry {
        PrefixEntryPoint::Vis => "expected Vis",
        PrefixEntryPoint::Block => "expected Block",
        PrefixEntryPoint::Stmt => "expected Stmt",
        PrefixEntryPoint::Pat => "expected Pat",
        PrefixEntryPoint::PatTop => "expected PatTop",
        PrefixEntryPoint::Ty => "expected Ty",
        PrefixEntryPoint::Expr => "expected Expr",
        PrefixEntryPoint::Path => "expected Path",
        PrefixEntryPoint::Item => "expected Item",
        PrefixEntryPoint::MetaItem => "expected MetaItem",
    }
}

/// The parser's words for `n` tokens, `token(at)` giving each one's kind, text and edition:
/// one word per parser token (a `'` and its name are one lifetime), an invisible group's
/// first word flagged [`parser::FRAGMENT`] and its delimiters none; `word_at[at]` the word
/// token `at` starts (one past the last at `n`), then [`Tokens::PAD`] words of `EOF`. The one
/// conversion of a token stream to the parser's input: the matcher's and a body's.
pub(crate) fn words_of<'s>(
    n: u32,
    token: impl Fn(u32) -> (TokenKind, &'s str, Edition),
    mut push_word: impl FnMut(u32),
    mut push_at: impl FnMut(u32),
) -> u32 {
    let len = words_range(0, n, n, token, &mut push_word, &mut push_at);
    push_at(len);
    for _ in 0..Tokens::PAD {
        push_word(Tokens::EOF_WORD);
    }
    len
}

/// [`words_of`] for the tokens `from..to` alone, appended to `words` with no padding: the same
/// words the whole conversion gives those tokens, looking one token either side for split
/// lifetimes, but for one flag: a word right after an invisible group
/// that ends at `from` is not flagged [`parser::FRAGMENT`] here (a reader of a window does not
/// count its first token's flag: `Tokens::without_first_fragment`).
fn words_range<'s>(
    from: u32,
    to: u32,
    n: u32,
    token: impl Fn(u32) -> (TokenKind, &'s str, Edition),
    mut push_word: impl FnMut(u32),
    mut push_at: impl FnMut(u32),
) -> u32 {
    let mut len = 0;
    let mut lifetime = from > 0 && from < to && matches!(token(from).0, TokenKind::Ident { .. })
        && token(from - 1).0 == JOINT_QUOTE;
    // Invisible delimiters take no space. Mark the next emitted word at the source.
    let mut fragment = 0;
    for at in from..to {
        push_at(len);
        let (kind, text, edition) = token(at);
        let edition = parser_edition(edition);
        let plain = |kind: SyntaxKind| parser::word(kind, SyntaxKind::EOF, edition);
        let word = match kind {
            TokenKind::Ident { .. } if lifetime => plain(SyntaxKind::LIFETIME_IDENT),
            TokenKind::Punct { char: '\'', .. } => {
                // Only a name can complete a lifetime. In particular, swallowing an
                // invisible opener here would erase its FRAGMENT bit and unpair its close.
                if kind == JOINT_QUOTE && at + 1 < n && matches!(token(at + 1).0, TokenKind::Ident { .. }) {
                    lifetime = true;
                    continue;
                }
                plain(SyntaxKind::ERROR)
            }
            TokenKind::Punct { char, spacing } => {
                let mut word = plain(SyntaxKind::from_char(char).unwrap_or(SyntaxKind::ERROR));
                if spacing == Spacing::Joint {
                    word |= parser::JOINT;
                }
                word
            }
            TokenKind::Ident { raw, .. } => {
                if text == "_" {
                    plain(SyntaxKind::UNDERSCORE)
                } else if raw == Raw::Yes {
                    plain(match text.starts_with('\'') {
                        true => SyntaxKind::LIFETIME_IDENT,
                        false => SyntaxKind::IDENT,
                    })
                } else if let Some(kind) = SyntaxKind::from_keyword(text, edition) {
                    plain(kind)
                } else if text.starts_with('\'') {
                    plain(SyntaxKind::LIFETIME_IDENT)
                } else {
                    let contextual =
                        SyntaxKind::from_contextual_keyword(text, edition).unwrap_or(SyntaxKind::IDENT);
                    parser::word(SyntaxKind::IDENT, contextual, edition)
                }
            }
            TokenKind::Literal { kind, suffix_len, .. } => {
                let syntax = literal_kind(kind);
                let mut word = plain(syntax);
                if syntax == SyntaxKind::FLOAT_NUMBER
                    && text.len().checked_sub(wide(suffix_len))
                        .and_then(|end| text.get(..end))
                        .map_or(false, |number| !number.ends_with('.'))
                {
                    word |= parser::JOINT;
                }
                word
            }
            TokenKind::Open(Delim::Paren) => plain(SyntaxKind::L_PAREN),
            TokenKind::Open(Delim::Brace) => plain(SyntaxKind::L_CURLY),
            TokenKind::Open(Delim::Bracket) => plain(SyntaxKind::L_BRACK),
            TokenKind::Open(Delim::Invisible) => {
                fragment = parser::FRAGMENT;
                continue;
            }
            TokenKind::Close(Delim::Paren) => plain(SyntaxKind::R_PAREN),
            TokenKind::Close(Delim::Brace) => plain(SyntaxKind::R_CURLY),
            TokenKind::Close(Delim::Bracket) => plain(SyntaxKind::R_BRACK),
            TokenKind::Close(Delim::Invisible) => continue,
        };
        lifetime = false;
        push_word(word | fragment);
        fragment = 0;
        len += 1;
    }
    len
}

fn literal_kind(kind: LitKind) -> SyntaxKind {
    match kind {
        LitKind::Byte => SyntaxKind::BYTE,
        LitKind::Char => SyntaxKind::CHAR,
        LitKind::Integer => SyntaxKind::INT_NUMBER,
        LitKind::Float => SyntaxKind::FLOAT_NUMBER,
        LitKind::Str | LitKind::StrRaw(_) | LitKind::DocStrRaw(_) => SyntaxKind::STRING,
        LitKind::ByteStr | LitKind::ByteStrRaw(_) => SyntaxKind::BYTE_STRING,
        LitKind::CStr | LitKind::CStrRaw(_) => SyntaxKind::C_STRING,
        LitKind::Err => SyntaxKind::ERROR,
    }
}

/// Whether two glued punctuations are the same characters.
pub(crate) fn same_puncts(view: &View<'_, '_>, at: u32, len: u8, def: Def<'_>, tok: DefTok, def_len: u8) -> bool {
    len == def_len && (0..u32::from(len)).all(|i| view.char(at + i) == Some(def.char(DefTok(tok.0 + i))))
}

#[cfg(test)]
mod tests {
    use blaze_id::{ContentId, CrateItemKey};

    use super::*;
    use crate::{CallSite, Ctx, DefAt, DefSite, Export, LocalInner, MacroDefinition, lex};

    #[test]
    fn attribute_segments_keep_stream_indices_and_count_each_non_close_once() {
        let alloc = blaze_own::testing::heap().alloc();
        let args = lex("[x]", Edition::E2021, alloc).expect("arguments lex");
        let item = lex("{y}", Edition::E2021, alloc).expect("item lexes");
        let site = CallSite::root(Edition::E2021);
        crate::frame::task(crate::frame::Tag::Expand, |frame| {
            let call = Call::attr(Some(&args), &item, site);
            let view = View::new_in(&call, frame).expect("balanced streams");
            assert_eq!(view.len(), 10);
            assert_eq!((view.close_of(0), view.close_of(1)), (4, 3));
            assert_eq!((view.close_of(5), view.close_of(6)), (9, 8));
            for at in [0, 4, 5, 9] {
                assert_eq!(view.origin(at), SITE);
                assert_eq!(view.edition(at), site.edition);
            }
            assert_eq!((view.text(2), view.origin(2)), ("x", TokenOrigin::AttrArgs(1)));
            assert_eq!((view.text(7), view.origin(7)), ("y", TokenOrigin::Input(1)));
            for at in 0..=view.len() {
                for end in at..=view.len() {
                    let n = (at..end).filter(|&i| !matches!(view.kind(i), TokenKind::Close(_))).count();
                    assert_eq!(view.remaining(Level { at, end }), n);
                }
            }
            let bare = Call::attr(None, &item, site);
            let bare = View::new_in(&bare, frame).expect("empty arguments");
            assert_eq!(bare.close_of(0), 1);
            assert_eq!(bare.origin(4), TokenOrigin::Input(1));
        });
    }

    #[test]
    fn validation_reports_the_input_before_the_earlier_argument_segment() {
        let alloc = blaze_own::testing::heap().alloc();
        let site = CallSite::root(Edition::E2021);
        let mut args = TokenStream::new_in(alloc);
        args.push(TokenKind::Close(Delim::Brace), "", site.ctx).expect("token fits");
        let mut item = TokenStream::new_in(alloc);
        item.push(TokenKind::Open(Delim::Bracket), "", site.ctx).expect("token fits");
        item.push(TokenKind::Close(Delim::Paren), "", site.ctx).expect("token fits");
        let call = Call::attr(Some(&args), &item, site);
        crate::frame::task(crate::frame::Tag::Expand, |frame| {
            assert_eq!(
                View::new_in(&call, frame).err(),
                Some(ExpandError::Unbalanced { stream: Stream::Input, token: 1 })
            );
        });
    }

    #[test]
    fn answers_are_checked_but_never_indexed_into_the_input() {
        let alloc = blaze_own::testing::heap().alloc();
        let site = CallSite::root(Edition::E2021);
        let input = TokenStream::new_in(alloc);
        let good = lex("([x])", site.edition, alloc).expect("answer lexes");
        let mut bad = TokenStream::new_in(alloc);
        bad.open(Delim::Brace, site.ctx).expect("token fits");
        let answers = [&good, &bad];
        let mut call = Call::fn_like(&input, site);
        call.eager.answers = &answers;
        crate::frame::task(crate::frame::Tag::Expand, |frame| {
            assert_eq!(
                View::new_in(&call, frame).err(),
                Some(ExpandError::Unbalanced { stream: Stream::Answer(1), token: 1 })
            );
        });
    }

    /// The Reference, "Macros By Example", "Transcribing": "When matching, no lookahead is
    /// performed; if the compiler cannot unambiguously determine how to parse the macro
    /// invocation one token at a time, then it is an error." A fragment is so decided by the
    /// tokens it starts at, and its cost is theirs: a `vis` of four tokens before 80,000 more
    /// makes the parser words of its first window (16 tokens), not the input's. Expected:
    /// "test rules::input::tests::a_fragment_costs_by_its_length_not_the_inputs ... ok"; with
    /// the first window made the whole input (`FIRST_TREES = usize::MAX`, `FIRST_TOKENS =
    /// u32::MAX`) it fails: "a `vis` of 4 tokens made 80004 parser words of an input of 80004
    /// tokens".
    #[test]
    fn a_fragment_costs_by_its_length_not_the_inputs() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut text = guard(CapVec::<u8>::new(), alloc);
        with alloc = alloc {
            text.0.extend_from_slice(b"pub(crate) ");
            for _ in 0..40_000 {
                text.0.extend_from_slice(b"x , ");
            }
        }
        let text = core::str::from_utf8(&text.0).expect("the text is ASCII");
        let input = lex(text, Edition::E2021, alloc).expect("the input lexes");
        let body = lex("() => {}", Edition::E2021, alloc).expect("the rules lex");
        let at = DefAt {
            site: DefSite { krate: CrateItemKey(ContentId([1; 32])), module: None },
            edition: Edition::E2021,
            export: Export::Exported,
            local_inner: LocalInner::No,
            transparency: None,
        };
        let def = MacroDefinition::rules(body, at);
        let program = super::super::compile(&def).expect("the rules compile");
        let site = CallSite { edition: Edition::E2021, panic_edition: Edition::E2021, ctx: Ctx::root(Edition::E2021) };
        let call = Call::fn_like(&input, site);
        crate::frame::task(crate::frame::Tag::Expand, |frame| {
            let mut engine = Engine::new_in(&program, Def::of(&def), frame);
            let mut view = View::new_in(&call, frame).expect("balanced input");
            let top = view.top();
            let (end, error, _) = view.parse_fragment(&mut engine, PrefixEntryPoint::Vis, top);
            assert_eq!((end, error.is_none()), (4, true), "`pub(crate)` is the `vis`");
            let made = view.window.0.len() - Tokens::PAD;
            assert!(made <= 16, "a `vis` of 4 tokens made {made} parser words of an input of {} tokens", view.len());
        });
    }

    /// A window's words are the whole conversion's words of its tokens, wherever it is cut:
    /// between a `'` and its name, after a run of `'`, inside an invisible group, after an
    /// empty one. The one difference allowed is the first word's fragment flag when the window
    /// does not start at an invisible group's open (its reader does not count it). Expected:
    /// "test rules::input::tests::a_windows_words_are_the_whole_conversions ... ok".
    #[test]
    fn a_windows_words_are_the_whole_conversions() {
        let punct = |char| TokenKind::Punct { char, spacing: Spacing::Alone };
        let joint = |char| TokenKind::Punct { char, spacing: Spacing::Joint };
        let ident = TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone };
        let (open, close) = (TokenKind::Open(Delim::Invisible), TokenKind::Close(Delim::Invisible));
        let toks: [(TokenKind, &str); 22] = [
            (joint('\''), ""),
            (ident, "a"),
            (punct('\''), ""),
            (punct('\''), ""),
            (ident, "x"),
            (open, ""),
            (close, ""),
            (ident, "y"),
            (open, ""),
            (ident, "z"),
            (close, ""),
            (TokenKind::Open(Delim::Paren), ""),
            (punct('\''), ""),
            (punct('\''), ""),
            (punct('\''), ""),
            (ident, "b"),
            (TokenKind::Close(Delim::Paren), ""),
            (ident, "fn"),
            (joint(':'), ""),
            (punct(':'), ""),
            (ident, "union"),
            (punct('\''), ""),
        ];
        let n = u32::try_from(toks.len()).expect("token count");
        let token = |at: u32| {
            let (kind, text) = toks[wide(at)];
            (kind, text, Edition::E2021)
        };
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut words = guard(CapVec::<u32>::new(), alloc);
            let mut offsets = guard(CapVec::<u32>::new(), alloc);
            let (whole, word_at) = (&mut words.0, &mut offsets.0);
            words_of(n, token, |word| whole.push(word), |at| word_at.push(at));
            assert_eq!(&word_at[..5], &[0, 0, 1, 2, 3], "only the joint quote shares its name's word");
            let mut windows = 0;
            for from in 0..n {
                for to in from..=n {
                    let mut window = guard(CapVec::<u32>::new(), alloc);
                    let window = &mut window.0;
                    words_range(from, to, n, token, |word| window.push(word), |_| {});
                    let mut expected = guard(CapVec::<u32>::new(), alloc);
                    let expected = &mut expected.0;
                    expected.extend_from_slice(&whole[wide(word_at[wide(from)])..wide(word_at[wide(to)])]);
                    if toks[wide(from)].0 != open {
                        if let Some(first) = window.first_mut() {
                            *first &= !parser::FRAGMENT;
                        }
                        if let Some(first) = expected.first_mut() {
                            *first &= !parser::FRAGMENT;
                        }
                    }
                    assert_eq!(&window[..], &expected[..], "the window {from}..{to}");
                    windows += 1;
                }
            }
            assert_eq!(windows, 22 * 23 / 2 + 22);
        }
    }
}
