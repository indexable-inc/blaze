//! Shortcuts that span lexer/parser abstraction.
//!
//! The way Rust works, parser doesn't necessary parse text, and you might
//! tokenize text without parsing it further. So, it makes sense to keep
//! abstract token parsing, and string tokenization as completely separate
//! layers.
//!
//! However, often you do parse text into syntax trees and the glue code for
//! that needs to live somewhere. Rather than putting it to lexer or parser, we
//! use a separate shortcuts module for that.

use core::mem;

use crate::{
    Edition, LexedStr, Message, OutlineStep, Step,
    SyntaxKind::{
        self, COMMENT, CONST, ENUM, ERROR, EXTERN_CRATE, FN, IMPL, MACRO_CALL, MACRO_DEF,
        MACRO_RULES, MODULE, RECORD_FIELD, STATIC, STRUCT, TRAIT, TUPLE_FIELD, TYPE_ALIAS, UNION,
        USE, VARIANT, WHITESPACE,
    },
    event::EventDrive,
};

/// Direct consumer of resolved CST steps with trivia interspersed, avoiding both an intermediate
/// [`crate::Output`] `u32` buffer and per-token `&str` slicing/verification when writing a sourced
/// flat syntax tree (`FlatTreeSink`).
pub trait TreeSink {
    fn start_node(&mut self, kind: SyntaxKind);
    fn finish_node(&mut self);
    /// A token of `kind` spanning `len` bytes starting at byte `offset` in the lexed text.
    fn token(&mut self, kind: SyntaxKind, offset: usize, len: usize);
    /// A lazy unparsed node of `kind` spanning `len` bytes starting at byte `offset`.
    fn lazy(&mut self, kind: SyntaxKind, offset: usize, len: usize);
    /// A syntax error at byte `pos` in the lexed text.
    fn error(&mut self, msg: Message, pos: usize);
}

#[derive(Debug)]
pub enum StrStep<'a> {
    Token { kind: SyntaxKind, text: &'a str },
    Enter { kind: SyntaxKind },
    Exit,
    Error { msg: &'a str, pos: usize },
}

/// A step of [`LexedStr::intersperse_trivia_outline`]: one of a full parse, or a node an
/// outline left unparsed.
#[derive(Debug)]
pub enum OutlineStrStep<'a> {
    Step(StrStep<'a>),
    /// A lazy node of `kind` over `text`, its tokens not parsed. It starts and ends with a token
    /// that is not trivia: the trivia around it are its parent's, as in a full parse.
    Lazy {
        kind: SyntaxKind,
        text: &'a str,
    },
}

/// Which tokens of a text are joint ([`crate::JOINT`]), from where each stands in it: the one
/// rule, whether the tokens come from the lexer ([`LexedStr::each_input_token`]) or from a
/// renderer that wrote the text and knows where each token is (ZIR's
/// `outline_tokens`). Fed in order: [`Joiner::gap`] wherever bytes that are no token's lie
/// before the next token (whitespace, a comment), [`Joiner::token`] for each token.
///
/// The rule, as the grammar reads it (`Tokens::is_joint`; a float's own mark picks the split
/// of `x.0.1`, expressions.rs `float_split`):
/// - a token that is neither an identifier nor a float is joint to the token before it when no
///   gap lies between it and the last token that could say so: [`Joins::before`];
/// - a float with a fraction (`1.0`, `1e3`: its text does not end in `.`) is marked itself
///   ([`Joins::own`]) and leaves what the next token reads as it was; a float that ends in `.`
///   (`1.`) clears it;
/// - an identifier marks nothing and leaves what the next token reads as it was.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Joiner {
    was_joint: bool,
}

/// What [`Joiner::token`] says of one token.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Joins {
    /// The token given before this one is joint to it: [`crate::JOINT`] goes in that token's
    /// word ([`crate::Input::was_joint`]).
    pub before: bool,
    /// This token's own word has [`crate::JOINT`]: a float with a fraction.
    pub own: bool,
}

impl Joins {
    /// `word`, this token's ([`crate::word`]), with its own mark.
    #[inline]
    pub const fn marked(self, word: u32) -> u32 {
        if self.own { word | crate::JOINT } else { word }
    }
}

impl Joiner {
    /// Before a text's first token.
    #[inline]
    pub const fn new() -> Joiner {
        Joiner { was_joint: false }
    }

    /// Bytes that are no token's lie before the next token.
    #[inline]
    pub fn gap(&mut self) {
        self.was_joint = false;
    }

    /// The next token, of `kind`; `ends_in_dot` is asked only of a float: whether its text's
    /// last byte is `.`.
    #[inline]
    pub fn token(&mut self, kind: SyntaxKind, ends_in_dot: impl FnOnce() -> bool) -> Joins {
        if kind == SyntaxKind::IDENT {
            Joins { before: false, own: false }
        } else if kind == SyntaxKind::FLOAT_NUMBER {
            // A float's own mark selects the parser's split event in a field access.
            let before = self.was_joint;
            let own = !ends_in_dot();
            if !own {
                self.was_joint = false;
            }
            Joins { before, own }
        } else {
            Joins { before: mem::replace(&mut self.was_joint, true), own: false }
        }
    }
}

impl LexedStr<'_> {
    pub fn to_input(&self, edition: Edition) -> crate::Input {
        #[cfg(feature = "trace")]
        let _p = blaze_trace::info_span!(target: "blaze", "LexedStr::to_input").entered();
        let mut res = crate::Input::with_capacity(self.len());
        self.push_input(&mut res, &mut Joiner::new(), edition);
        res
    }

    /// The input of the lexing of `self`'s text followed by `following`'s, when the lexer ends
    /// a token where `self`'s text ends: `self`'s tokens then `following`'s, neither text lexed
    /// again.
    pub fn to_input_followed_by(&self, following: &LexedStr<'_>, edition: Edition) -> crate::Input {
        let mut res = crate::Input::with_capacity(self.len() + following.len());
        let mut joiner = Joiner::new();
        self.push_input(&mut res, &mut joiner, edition);
        following.push_input(&mut res, &mut joiner, edition);
        res
    }

    /// Only an identifier's text is sliced (for its contextual keyword) and a float's last byte
    /// read: the other tokens cost their word alone.
    fn push_input(&self, res: &mut crate::Input, joiner: &mut Joiner, edition: Edition) {
        self.each_input_token(edition, joiner, |word, _, joins| {
            res.push_word(word, joins);
        });
    }

    /// The parser's input of this text, a token at a time with no [`crate::Input`] made: for
    /// each token that is not trivia, in order, `token(word, bytes, joins)` with its word
    /// ([`crate::word`]; a float with a fraction has [`crate::JOINT`] set already), its bytes
    /// in the text, and whether the token given before it is joint to it, which the caller
    /// records by setting [`crate::JOINT`] in the word it was given last
    /// ([`crate::Input::was_joint`]). The words, in order and with those bits set, followed by
    /// [`crate::Tokens::PAD`] words [`crate::Tokens::EOF_WORD`], are [`LexedStr::to_input`]'s
    /// (`the_input_a_token_at_a_time_is_the_input`), so a caller that keeps columns of its own
    /// (an outline: word, start, end) fills them in this one pass and parses from them
    /// ([`crate::Tokens::new`]).
    ///
    /// `joiner` is the state between two texts lexed apart ([`LexedStr::to_input_followed_by`]):
    /// new before the first.
    #[inline]
    pub fn each_input_token(
        &self,
        edition: Edition,
        joiner: &mut Joiner,
        mut token: impl FnMut(u32, core::ops::Range<usize>, bool),
    ) {
        let text = self.as_str();
        let mut end = 0;
        for (kind, len) in self.kinds_and_lens() {
            let start = end;
            end += len;
            if kind.is_trivia() {
                joiner.gap();
            } else {
                // Only an identifier's text is sliced, for its contextual keyword. A whole body
                // in one token ([`LexedStr::new_outline`]) is a `{` to the parser, its
                // contextual kind saying it is the whole body (`Parser::lazy_body`): every
                // question the grammar asks of the token there is answered as of the `{`.
                let (kind, contextual) = if kind == SyntaxKind::IDENT {
                    let contextual = SyntaxKind::from_contextual_keyword_in(
                        text.as_bytes(),
                        start,
                        len,
                        edition,
                    );
                    (kind, contextual.unwrap_or(SyntaxKind::IDENT))
                } else if kind == SyntaxKind::LAZY_BODY {
                    (SyntaxKind::L_CURLY, kind)
                } else if kind == SyntaxKind::REGEX_STRING {
                    (SyntaxKind::STRING, kind)
                } else {
                    (kind, SyntaxKind::EOF)
                };
                // A float is never empty, and a UTF-8 continuation byte is never `.`.
                let joins = joiner.token(kind, || {
                    text.as_bytes().get(start..end).and_then(|s| s.last()) == Some(&b'.')
                });
                token(joins.marked(crate::word(kind, contextual, edition)), start..end, joins.before);
            }
        }
    }

    /// Use full output from Reparser/TopLevelEntry. A lazy body is emitted as an error
    /// token and makes the result false. Use `intersperse_trivia_outline` for outlines.
    ///
    /// The sink is generic, not `dyn`: it runs once per token and node, and inlined it is the
    /// tree builder's push.
    pub fn intersperse_trivia<F: FnMut(StrStep<'_>) + ?Sized>(
        &self,
        output: &crate::Output,
        sink: &mut F,
    ) -> bool {
        let mut full = true;
        let complete = self.intersperse_trivia_outline(output, &mut |step| match step {
            OutlineStrStep::Step(step) => sink(step),
            OutlineStrStep::Lazy { text, .. } => {
                full = false;
                sink(StrStep::Token { kind: ERROR, text });
            }
        });
        complete && full
    }

    /// As [`LexedStr::intersperse_trivia`], for the output of an outline
    /// ([`crate::TopEntryPoint::parse_outline`]) too: each node it left unparsed is one
    /// [`OutlineStrStep::Lazy`], with the trivia around it placed as a full parse places them.
    pub fn intersperse_trivia_outline<F: FnMut(OutlineStrStep<'_>) + ?Sized>(
        &self,
        output: &crate::Output,
        sink: &mut F,
    ) -> bool {
        let mut adapter = StrStepAdapter { text: self.as_str(), sink };
        self.intersperse_output_into(output, &mut adapter)
    }

    /// Streams `output` with trivia interspersed directly into a [`TreeSink`] without slicing
    /// `&str` per token.
    pub fn intersperse_output_into<S: TreeSink>(&self, output: &crate::Output, sink: &mut S) -> bool {
        let mut drive = TriviaDrive::new(self, sink);
        for event in output.steps() {
            match event {
                OutlineStep::Step(Step::Token { kind, n_input_tokens: n_raw_tokens }) => {
                    drive.token(kind, n_raw_tokens)
                }
                OutlineStep::Step(Step::FloatSplit { ends_in_dot: has_pseudo_dot }) => {
                    drive.float_split_hack(has_pseudo_dot)
                }
                OutlineStep::Step(Step::Enter { kind }) => drive.enter_node(kind),
                OutlineStep::Step(Step::Exit) => drive.leave_node(),
                OutlineStep::Step(Step::Error { msg }) => {
                    drive.error_str(msg);
                }
                OutlineStep::Lazy { kind, n_input_tokens } => drive.lazy(kind, n_input_tokens),
            }
        }
        drive.finish()
    }
}

struct StrStepAdapter<'a, 'b, F: FnMut(OutlineStrStep<'_>) + ?Sized> {
    text: &'a str,
    sink: &'b mut F,
}

impl<F: FnMut(OutlineStrStep<'_>) + ?Sized> TreeSink for StrStepAdapter<'_, '_, F> {
    #[inline(always)]
    fn start_node(&mut self, kind: SyntaxKind) {
        (self.sink)(OutlineStrStep::Step(StrStep::Enter { kind }));
    }

    #[inline(always)]
    fn finish_node(&mut self) {
        (self.sink)(OutlineStrStep::Step(StrStep::Exit));
    }

    #[inline(always)]
    fn token(&mut self, kind: SyntaxKind, offset: usize, len: usize) {
        match self.text.get(offset..offset.saturating_add(len)) {
            Some(text) => (self.sink)(OutlineStrStep::Step(StrStep::Token { kind, text })),
            None => self.error(Message::Borrowed("invalid token span"), offset),
        }
    }

    #[inline(always)]
    fn lazy(&mut self, kind: SyntaxKind, offset: usize, len: usize) {
        match self.text.get(offset..offset.saturating_add(len)) {
            Some(text) => (self.sink)(OutlineStrStep::Lazy { kind, text }),
            None => self.error(Message::Borrowed("invalid lazy body span"), offset),
        }
    }

    #[inline(always)]
    fn error(&mut self, msg: Message, pos: usize) {
        (self.sink)(OutlineStrStep::Step(StrStep::Error { msg: &msg, pos }));
    }
}

/// Fused trivia-interspersing [`EventDrive`]: receives resolved parser events directly from
/// [`crate::event::process_into`] and drives a [`TreeSink`] with zero intermediate `Output` copy.
pub(crate) struct TriviaDrive<'a, 'b, S: TreeSink> {
    lexed: &'a LexedStr<'a>,
    pos: usize,
    /// Where token `pos` starts.
    offset: usize,
    state: State,
    /// A caller can pair parser output with a shorter lexing. Keep closing the tree
    /// after reporting the mismatch, but never report successful consumption.
    mismatch: bool,
    sink: &'b mut S,
}

enum State {
    PendingEnter,
    Normal,
    PendingExit,
}

impl<'a, 'b, S: TreeSink> TriviaDrive<'a, 'b, S> {
    #[inline]
    pub(crate) fn new(lexed: &'a LexedStr<'a>, sink: &'b mut S) -> Self {
        Self { lexed, pos: 0, offset: 0, state: State::PendingEnter, mismatch: false, sink }
    }

    #[inline]
    pub(crate) fn finish(mut self) -> bool {
        match mem::replace(&mut self.state, State::Normal) {
            State::PendingExit => {
                self.eat_trivias();
                self.sink.finish_node();
            }
            State::PendingEnter | State::Normal => return false,
        }
        // is_eof?
        !self.mismatch && self.pos == self.lexed.len()
    }

    fn mismatch(&mut self, msg: &'static str) {
        if !self.mismatch {
            self.sink.error(Message::Borrowed(msg), self.offset);
            self.mismatch = true;
        }
    }

    #[inline]
    fn before_token(&mut self) -> bool {
        match self.state {
            State::PendingEnter => {
                self.mismatch("parser token before root node");
                return false;
            }
            State::PendingExit => {
                self.sink.finish_node();
                self.state = State::Normal;
            }
            State::Normal => (),
        }
        self.eat_trivias();
        true
    }

    #[inline]
    fn error_str(&mut self, msg: &str) {
        // Only used when reading borrowed `&str` errors out of an existing `Output`.
        self.sink.error(Message::Owned(msg.to_owned()), self.offset);
    }

    #[inline]
    fn eat_trivias(&mut self) {
        while self.pos < self.lexed.len() {
            let kind = self.lexed.kind(self.pos);
            if !kind.is_trivia() {
                break;
            }
            self.do_token(kind, 1);
        }
    }

    #[inline]
    fn eat_n_trivias(&mut self, n: usize) {
        for _ in 0..n {
            let kind = self.lexed.kind(self.pos);
            debug_assert!(kind.is_trivia());
            self.do_token(kind, 1);
        }
    }

    #[inline(always)]
    fn do_token(&mut self, kind: SyntaxKind, n_tokens: usize) {
        let lexed = self.lexed;
        if n_tokens > lexed.len() - self.pos {
            self.mismatch("parser output exceeds lexed input");
            return;
        }
        // Token lengths partition the source, so the sum and resulting byte offset
        // are bounded by its length once the token range is in bounds.
        let len = if n_tokens == 1 {
            lexed.token_len(self.pos)
        } else {
            (self.pos..self.pos + n_tokens).map(|it| lexed.token_len(it)).sum::<usize>()
        };
        let start = self.offset;
        self.pos += n_tokens;
        self.offset += len;
        self.sink.token(kind, start, len);
    }

    fn do_float_split(&mut self, has_pseudo_dot: bool) {
        let lexed = self.lexed;
        // The parser delegated the first exit to this split and, for a fraction,
        // deferred the second exit until the next step, even on malformed input.
        self.state = if has_pseudo_dot { State::Normal } else { State::PendingExit };
        if self.pos == lexed.len() {
            self.mismatch("parser output exceeds lexed input");
            self.sink.finish_node();
            return;
        }
        let len = lexed.token_len(self.pos);
        let start = self.offset;
        let halves = lexed
            .as_str()
            .get(start..start + len)
            .and_then(|text| text.split_once('.'))
            .filter(|(left, right)| !left.is_empty() && right.is_empty() == has_pseudo_dot);
        match halves {
            Some((left, right)) => {
                self.sink.start_node(SyntaxKind::NAME_REF);
                self.sink.token(SyntaxKind::INT_NUMBER, start, left.len());
                self.sink.finish_node();

                // here we move the exit up, the original exit has been deleted in process
                self.sink.finish_node();

                self.sink.token(SyntaxKind::DOT, start + left.len(), 1);

                if !has_pseudo_dot {
                    self.sink.start_node(SyntaxKind::NAME_REF);
                    self.sink.token(SyntaxKind::INT_NUMBER, start + left.len() + 1, right.len());
                    self.sink.finish_node();
                }
            }
            None => {
                // No dot (e.g. 1e0), or the halves disagree with the parser's split.
                self.sink.error(Message::Borrowed("illegal float literal"), start);
                self.sink.start_node(SyntaxKind::ERROR);
                self.sink.token(SyntaxKind::FLOAT_NUMBER, start, len);
                self.sink.finish_node();

                // move up
                self.sink.finish_node();
            }
        }

        self.pos += 1;
        self.offset += len;
    }
}

impl<S: TreeSink> EventDrive for TriviaDrive<'_, '_, S> {
    #[inline]
    fn token(&mut self, kind: SyntaxKind, n_tokens: u8) {
        if !self.before_token() {
            return;
        }
        self.do_token(kind, usize::from(n_tokens));
    }

    #[inline]
    fn float_split_hack(&mut self, has_pseudo_dot: bool) {
        if !self.before_token() {
            return;
        }
        self.do_float_split(has_pseudo_dot);
    }

    #[inline]
    fn enter_node(&mut self, kind: SyntaxKind) {
        match mem::replace(&mut self.state, State::Normal) {
            State::PendingEnter => {
                self.sink.start_node(kind);
                // No need to attach trivias to previous node: there is no
                // previous node.
                return;
            }
            State::PendingExit => self.sink.finish_node(),
            State::Normal => (),
        }

        if !can_attach_trivias(kind) {
            self.eat_trivias();
            self.sink.start_node(kind);
            return;
        }

        let lexed = self.lexed;
        let total = lexed.len();
        let mut n_trivias = 0usize;
        let mut trivia_bytes = 0usize;
        let mut has_comment = false;
        while self.pos + n_trivias < total {
            let it = self.pos + n_trivias;
            let k = lexed.kind(it);
            if !k.is_trivia() {
                break;
            }
            has_comment |= k == COMMENT;
            trivia_bytes += lexed.token_len(it);
            n_trivias += 1;
        }
        if n_trivias == 0 {
            self.sink.start_node(kind);
            return;
        }
        // Fast path: `n_attached_trivias` only ever attaches runs ending at a `COMMENT` token;
        // pure-whitespace trivia never attaches, avoiding reverse iteration and `&str` slicing.
        if !has_comment {
            self.eat_n_trivias(n_trivias);
            self.sink.start_node(kind);
            return;
        }
        let leading_trivias = self.pos..self.pos + n_trivias;
        let end = self.offset + trivia_bytes;
        let n_attached_trivias =
            n_attached_trivias(leading_trivias.rev().scan(end, |end, it| {
                let len = lexed.token_len(it);
                let stop = *end;
                *end = stop.checked_sub(len)?;
                Some((lexed.kind(it), lexed.as_str().get(*end..stop)?))
            }));
        self.eat_n_trivias(n_trivias - n_attached_trivias);
        self.sink.start_node(kind);
        self.eat_n_trivias(n_attached_trivias);
    }

    #[inline]
    fn leave_node(&mut self) {
        match mem::replace(&mut self.state, State::PendingExit) {
            State::PendingEnter => {
                self.state = State::PendingEnter;
                self.mismatch("parser exit before root node");
            }
            State::PendingExit => self.sink.finish_node(),
            State::Normal => (),
        }
    }

    #[inline]
    fn error(&mut self, msg: Message) {
        self.sink.error(msg, self.offset);
    }

    /// A node the parser left unparsed: `n_tokens` tokens that are not trivia and the trivia
    /// between them. Its leading trivia go to the parent first, as an enter of a kind that
    /// attaches none does (a lazy node is a `fn` body, a `BLOCK_EXPR`); its trailing ones go
    /// where the next step puts them, as after any node.
    #[inline]
    fn lazy(&mut self, kind: SyntaxKind, n_tokens: u32) {
        if !self.before_token() {
            return;
        }
        let start = self.offset;
        let mut left = n_tokens;
        while left > 0 && self.pos < self.lexed.len() {
            if !self.lexed.kind(self.pos).is_trivia() {
                left -= 1;
            }
            self.offset += self.lexed.token_len(self.pos);
            self.pos += 1;
        }
        if left > 0 {
            self.mismatch("parser output exceeds lexed input");
            return;
        }
        self.sink.lazy(kind, start, self.offset - start);
    }
}

#[inline(always)]
fn can_attach_trivias(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        CONST
            | ENUM
            | FN
            | IMPL
            | MACRO_CALL
            | MACRO_DEF
            | MACRO_RULES
            | MODULE
            | RECORD_FIELD
            | STATIC
            | STRUCT
            | TRAIT
            | TUPLE_FIELD
            | TYPE_ALIAS
            | UNION
            | USE
            | VARIANT
            | EXTERN_CRATE
    )
}

/// Whether whitespace separates a comment from an item by two adjacent line breaks.
/// Both LF and CRLF end in LF. The second break may have its own CR.
pub fn has_blank_line(text: &str) -> bool {
    text.contains("\n\n") || text.contains("\n\r\n")
}

fn n_attached_trivias<'a>(trivias: impl Iterator<Item = (SyntaxKind, &'a str)>) -> usize {
    let mut res = 0;
    // Doc comments have their own non-trivia kinds. Even `/**/` here is plain.
    for (i, (kind, text)) in trivias.enumerate() {
        if kind == WHITESPACE && has_blank_line(text) {
            break;
        } else if kind == COMMENT {
            res = i + 1;
        }
    }
    res
}

#[test]
fn plain_comments_attach_until_a_blank_line_in_either_line_ending() {
    for comment in ["// plain", "/**/"] {
        for gap in ["\n", "\r\n", "\n\n", "\r\n\n", "\n\r\n", "\r\n\r\n"] {
            let text = format!("{comment}{gap}fn f() {{}}");
            let lexed = LexedStr::new(Edition::CURRENT, &text);
            let output = crate::TopEntryPoint::SourceFile.parse(&lexed.to_input(Edition::CURRENT));
            let mut entered_fn = false;
            let mut attached = None;
            assert!(lexed.intersperse_trivia(&output, &mut |step| match step {
                StrStep::Enter { kind: FN } => entered_fn = true,
                StrStep::Token { kind: COMMENT, .. } => attached = Some(entered_fn),
                StrStep::Enter { .. } | StrStep::Token { .. } | StrStep::Exit => {}
                StrStep::Error { msg, .. } => panic!("{msg}"),
            }));
            assert!(entered_fn);
            assert_eq!(attached, Some(matches!(gap, "\n" | "\r\n")), "{text:?}");
        }
    }
}
