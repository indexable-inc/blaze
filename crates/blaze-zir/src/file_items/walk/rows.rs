//! The item grammar's sink writes the exact outline as the grammar closes each item.
//!
//! The sink keeps a stack of open nodes ([`Frame`]) and, for each, the finished nodes directly
//! in it ([`Node`]: a kind and a range of tokens). A token costs it nothing: every position is
//! a token index into the columns ([`Columns`]: the parser's words and their byte ranges).
//! The flags machine advances with the grammar, retaining each flag until the entry
//! that owns it closes ([`Rows::take_flags`]). A node whose
//! parent is a list (`Sink::start_list`: the file, or an entry's body) is an entry: its row is
//! put down when it opens, so rows are in source order, and filled when it closes, from the
//! nodes directly in it and the tokens between them ([`Rows::finish`]): the rows a reader of
//! the finished tree would write. What the grammar may still do to a finished
//! node is kept exact: a node wrapped after the fact (`precede`) takes its place in its
//! parent's list, an abandoned node's children are its parent's, and the children of an
//! abandoned entry are entries themselves, made from the nodes each kept below it.

use blaze_ids::ContentId;
use blaze_own::{Alloc, cap::Vec};
use blaze_surface::{
    Attr, AttrKind, AttrSpan, ErrorOrigin, Item, ItemDetail, ItemFlags, ItemIndex, Range, Rename,
    WrittenVis,
};
use parser::{Done, Edition, JOINT, Joiner, LexedStr, Message, Output, Sink, Tokens, TopEntryPoint};
use parser::SyntaxKind::{
    self, ABI, ASSOC_ITEM_LIST, ATTR, BANG, BLOCK_EXPR, BYTE, BYTE_STRING, CHAR, COLON, CONST,
    CRATE_KW, C_STRING, DOC_COMMENT, DOLLAR, ENUM, EOF, EQ, ERROR, EXTERN_BLOCK, EXTERN_CRATE,
    EXTERN_ITEM_LIST, FIELD_EXPR, FLOAT_NUMBER, FN, FOR_EXPR, FRONTMATTER, IDENT, IMPL,
    INNER_DOC_COMMENT, INT_NUMBER, ITEM_LIST, LIFETIME_IDENT, L_BRACK, L_CURLY, L_PAREN,
    MACHINE_DEF, MACRO_CALL, MACRO_DEF, MACRO_ITEMS, MACRO_RULES, MODULE, MUT_RESTRICTION, PATH,
    POUND, RECORD_FIELD, RECORD_FIELD_LIST, RENAME, R_BRACK, R_CURLY, R_PAREN, SEMICOLON, SHEBANG,
    SOURCE_FILE, STATIC, STRING, STRUCT, TOKEN_TREE, TRAIT, TUPLE_FIELD, TUPLE_FIELD_LIST,
    TYPE_ALIAS, UNDERSCORE, UNION, USE, USE_TREE, VARIANT, VARIANT_LIST, VISIBILITY,
};

use crate::file_items::digest::{self, By, Feed, Keyed, Lexed, digest};
use crate::file_items::flags::Scan;
use crate::file_items::{Bodies, Compress, Outline};
use crate::scratch::{Guarded, vector};
use crate::syntax::{edition_byte, wide};
use crate::{RangeU32, ZirFile};
use super::{
    MAX_OPEN_NODES, OutlineScratch, PLACEHOLDER, Tok, attr_of, is_item, is_item_list, is_list,
    is_name_child, may_hold_items, push_error, relative, rename_of, tag_of,
};

/// No row, no token, no finished node.
const NONE: u32 = u32::MAX;

/// A finished node in its parent's list: tokens `start..end`.
///
/// Every node keeps everything below it until the entry around it closes, so a node that
/// becomes an entry when the item around it is given up ([`Rows::abandon_entry`]) is read from
/// its own children whatever the grammar did to it before (wrapped it, extended it, gave up
/// the node it was in): no form of a text is refused.
#[derive(Clone, Copy)]
struct Node {
    kind: SyntaxKind,
    /// A node of an item's kind ([`is_item`]) is strictly inside it.
    holds: bool,
    start: u32,
    end: u32,
    /// How many nodes right below it in the list are below it in the tree too: its children,
    /// each above its own. A list keeps none: its entries are rows already.
    kept: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Plain,
    /// A node directly in a list: its row is `Frame::row`.
    Entry,
    /// The file's root or an entry's body: the nodes directly in it are entries.
    List,
    /// An inner attribute before a list's first entry: the list's owner's.
    InnerAttr,
}

/// An open node.
#[derive(Clone, Copy)]
struct Frame {
    shape: Shape,
    /// A node of an item's kind is strictly inside it, so far.
    holds: bool,
    /// The next token when it opened.
    start: u32,
    /// Where its children start in [`Stacks::nodes`].
    base: u32,
    /// An entry's row; a list's owner's, or [`NONE`] for the file.
    row: u32,
    /// A list: the entries opened in it.
    count: u32,
    /// An entry: its attributes.
    attrs: AttrSpan,
    /// A list's kind.
    list: SyntaxKind,
    /// An entry: the token its body list opened at, or [`NONE`].
    list_at: u32,
}

/// Why tokens handed over with their text are not outlined ([`TokenColumns::push`],
/// `outline_tokens`): the token, counted from 0, and the rule it breaks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokensRefused {
    /// Storage for the token words or their source ranges could not grow.
    Allocation(blaze_own::AllocFailure),
    /// A token holds no byte: `end` is not after `start`.
    Empty { token: u32, start: u32, end: u32 },
    /// A token starts before the one given before it ends: tokens are given in the order of
    /// the text and share no byte.
    Overlaps { token: u32, start: u32, before_end: u32 },
    /// A word that is no token's (`parser::token_word`).
    Word { token: u32, word: u32, why: parser::WordRefused },
    /// A word of trivia or of the end (`u16::from(SyntaxKind)`): whitespace and comments are
    /// the bytes between tokens, and the end is where the tokens stop.
    NotAToken { token: u32, syntax: u16 },
    /// The text is longer than `u32::MAX` bytes: an outline's ranges are `u32` pairs.
    TextTooLong { len: usize },
    /// A token ends past the text's end.
    OutsideText { token: u32, end: u32, len: u32 },
    /// A token starts or ends inside a character of the text.
    SplitsChar { token: u32, at: u32 },
}

impl core::fmt::Display for TokensRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            TokensRefused::Allocation(cause) => write!(f, "allocating token columns: {cause}"),
            TokensRefused::Empty { token, start, end } => {
                write!(f, "token {token} is bytes {start}..{end} of its text: a token holds at least one byte")
            }
            TokensRefused::Overlaps { token, start, before_end } => write!(
                f,
                "token {token} starts at byte {start}, before the token given before it ends ({before_end}): tokens are given in the text's order and share no byte"
            ),
            TokensRefused::Word { token, word, why } => write!(f, "token {token}'s word {word:#x} is no token's word: {why:?}"),
            TokensRefused::NotAToken { token, syntax } => write!(
                f,
                "token {token} is of syntax kind {syntax}, trivia or the end: whitespace and comments are the bytes between tokens"
            ),
            TokensRefused::TextTooLong { len } => write!(f, "a text of {len} bytes: an outline's ranges are u32 pairs"),
            TokensRefused::OutsideText { token, end, len } => write!(f, "token {token} ends at byte {end} of a text of {len} bytes"),
            TokensRefused::SplitsChar { token, at } => write!(f, "token {token} is cut at byte {at}, inside a character of its text"),
        }
    }
}

impl core::error::Error for TokensRefused {}

/// The tokens of a text its writer already has, in three columns: for a text that was written
/// from tokens (an expansion rendered), so that reading it back lexes nothing. The writer puts
/// each token's bytes in the text and gives [`TokenColumns::push`] its word and where it is;
/// `outline_tokens` reads the text for everything else (a name, an attribute's argument, a
/// digest's bytes).
///
/// Which tokens are joint is not the writer's to say: it is read off the text, a token being
/// joint to the next by `parser::Joiner`'s rule when no byte lies between them, as the lexer's
/// tokens of the same text are. So the bytes between two tokens must be what the lexer takes for
/// trivia there (whitespace, a comment that is no doc comment) and the bytes of each token what
/// it takes for that one token: `outline_tokens(text, tokens)` is then `outline(text)` in every
/// row, attribute, flag and digest (examples/oracle.rs `--tokens`, over both corpora).
/// A delimiter token kind for [`TokenColumns::push_delim`], without exposing `parser::SyntaxKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DelimToken {
    Paren,
    Brace,
    Bracket,
}

/// A literal token kind for [`TokenColumns::push_lit`], without exposing `parser::SyntaxKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LitToken {
    Byte,
    Char,
    Integer,
    Float,
    Str,
    ByteStr,
    CStr,
}

pub struct TokenColumns<'a> {
    words: Guarded<'a, Vec<u32>>,
    ranges: Guarded<'a, Vec<RangeU32>>,
}

impl<'a> TokenColumns<'a> {
    /// No token: nothing is allocated until the first.
    pub fn new() -> TokenColumns<'a> using alloc: Alloc<'a> {
        TokenColumns { words: vector::<u32>(alloc), ranges: vector::<RangeU32>(alloc) }
    }

    /// Bound the initial hint to 768 KiB across both columns. Grow beyond it
    /// only as tokens arrive, even if a producer supplied an inflated count.
    pub fn with_capacity_in(cap: usize, alloc: Alloc<'a>) -> TokenColumns<'a> {
        with alloc = alloc {
            let mut columns = Self::new();
            let cap = cap.min(65_536);
            if columns.ranges.try_reserve_exact(cap).is_err()
                || columns.words.try_reserve_exact(cap).is_err()
            {
                // Release any partial reservation and grow on actual token demand.
                Self::new()
            } else {
                columns
            }
        }
    }

    /// No token again, for the next text: what was allocated is kept.
    pub fn clear(&mut self) {
        self.words.clear();
        self.ranges.clear();
    }

    /// How many tokens were given.
    pub fn len(&self) -> usize {
        self.words.len()
    }

    /// Whether no token was given.
    pub fn is_empty(&self) -> bool {
        self.words.is_empty()
    }

    /// The next token: bytes `start..end` of the text, and its word (`parser::word` of its kind,
    /// an identifier's contextual keyword and its edition). Of a word kept from elsewhere (a
    /// token tree's) only those three are read (`parser::token_word`): `JOINT` is the text's to
    /// say and an outline has no fragment starts.
    ///
    /// Refused, with nothing added: a token of no byte, one that starts before the last one
    /// ends, a word that is no token's.
    #[inline]
    pub fn push(&mut self, word: u32, start: u32, end: u32) -> Result<(), TokensRefused> {
        let token = narrow(self.words.len());
        if end <= start {
            return Err(TokensRefused::Empty { token, start, end });
        }
        if let Some(before) = self.ranges.last().filter(|before| start < before.end) {
            return Err(TokensRefused::Overlaps { token, start, before_end: before.end });
        }
        let word = match parser::token_word(word) {
            Ok(word) => word,
            Err(why) => return Err(TokensRefused::Word { token, word, why }),
        };
        let kind = parser::word_kind(word);
        if !crate::body::valid_word(word) {
            return Err(TokensRefused::NotAToken { token, syntax: u16::from(kind) });
        }
        with alloc = self.words.alloc() {
            self.words.try_reserve(1).map_err(TokensRefused::Allocation)?;
            self.ranges.try_reserve(1).map_err(TokensRefused::Allocation)?;
            self.words.push(word);
            self.ranges.push(RangeU32 { start, end });
        }
        Ok(())
    }

    /// Pushes an identifier, keyword, or `_` token at `start..end` in `edition`, matching
    /// `LexedStr::each_input_token`'s exact word encoding without exposing `parser` types.
    /// For `raw == true` (`r#name`), the word is always `(IDENT, IDENT)` because raw identifiers
    /// are never strict or contextual keywords.
    #[inline]
    pub fn push_ident(
        &mut self,
        text: &str,
        raw: bool,
        edition: blaze_surface::Edition,
        start: u32,
        end: u32,
    ) -> Result<(), TokensRefused> {
        let ed = crate::parser_edition(edition);
        let word = if raw {
            parser::word(IDENT, IDENT, ed)
        } else if text == "_" {
            parser::word(UNDERSCORE, EOF, ed)
        } else if let Some(kw) = SyntaxKind::from_keyword(text, ed) {
            parser::word(kw, EOF, ed)
        } else {
            let contextual = SyntaxKind::from_contextual_keyword(text, ed).unwrap_or(IDENT);
            parser::word(IDENT, contextual, ed)
        };
        self.push(word, start, end)
    }

    /// Pushes a lifetime token (`'a`, `'static`, `'_`, `'r#async`) at `start..end` in `edition`.
    #[inline]
    pub fn push_lifetime(
        &mut self,
        edition: blaze_surface::Edition,
        start: u32,
        end: u32,
    ) -> Result<(), TokensRefused> {
        let ed = crate::parser_edition(edition);
        self.push(parser::word(LIFETIME_IDENT, EOF, ed), start, end)
    }

    /// Pushes a single-character punctuation token at `start..end` in `edition`.
    /// Returns `Ok(false)` (pushing nothing) if `ch` is not a single-char Rust punctuation token.
    #[inline]
    pub fn push_punct(
        &mut self,
        ch: char,
        edition: blaze_surface::Edition,
        start: u32,
        end: u32,
    ) -> Result<bool, TokensRefused> {
        let Some(kind) = SyntaxKind::from_char(ch) else {
            return Ok(false);
        };
        let ed = crate::parser_edition(edition);
        self.push(parser::word(kind, EOF, ed), start, end)?;
        Ok(true)
    }

    /// Pushes a delimiter token (`(`, `)`, `{`, `}`, `[`, `]`) at `start..end` in `edition`.
    #[inline]
    pub fn push_delim(
        &mut self,
        delim: DelimToken,
        open: bool,
        edition: blaze_surface::Edition,
        start: u32,
        end: u32,
    ) -> Result<(), TokensRefused> {
        let kind = match (delim, open) {
            (DelimToken::Paren, true) => L_PAREN,
            (DelimToken::Paren, false) => R_PAREN,
            (DelimToken::Brace, true) => L_CURLY,
            (DelimToken::Brace, false) => R_CURLY,
            (DelimToken::Bracket, true) => L_BRACK,
            (DelimToken::Bracket, false) => R_BRACK,
        };
        let ed = crate::parser_edition(edition);
        self.push(parser::word(kind, EOF, ed), start, end)
    }

    /// Pushes a literal token at `start..end` in `edition`.
    #[inline]
    pub fn push_lit(
        &mut self,
        kind: LitToken,
        edition: blaze_surface::Edition,
        start: u32,
        end: u32,
    ) -> Result<(), TokensRefused> {
        let syntax = match kind {
            LitToken::Byte => BYTE,
            LitToken::Char => CHAR,
            LitToken::Integer => INT_NUMBER,
            LitToken::Float => FLOAT_NUMBER,
            LitToken::Str => STRING,
            LitToken::ByteStr => BYTE_STRING,
            LitToken::CStr => C_STRING,
        };
        let ed = crate::parser_edition(edition);
        self.push(parser::word(syntax, EOF, ed), start, end)
    }

    /// Pushes a `$crate` expansion token at `start..end` in `edition`:
    /// `in_def == true` pushes `DOLLAR` (`start..start+1`) then `CRATE_KW` (`start+1..end`);
    /// `in_def == false` pushes `CRATE_KW` (`start..end`).
    #[inline]
    pub fn push_dollar_crate(
        &mut self,
        in_def: bool,
        edition: blaze_surface::Edition,
        start: u32,
        end: u32,
    ) -> Result<(), TokensRefused> {
        let ed = crate::parser_edition(edition);
        if in_def {
            let dollar_end = start.saturating_add(1);
            if end <= dollar_end {
                let token = narrow(self.words.len());
                return Err(TokensRefused::Empty { token, start, end });
            }
            // Commit the expansion as one unit even if growing either column fails.
            with alloc = self.words.alloc() {
                self.words.try_reserve(2).map_err(TokensRefused::Allocation)?;
                self.ranges.try_reserve(2).map_err(TokensRefused::Allocation)?;
            }
            self.push(parser::word(DOLLAR, EOF, ed), start, dollar_end)?;
            self.push(parser::word(CRATE_KW, EOF, ed), dollar_end, end)
        } else {
            self.push(parser::word(CRATE_KW, EOF, ed), start, end)
        }
    }
}

/// What the grammar and the sink read of a text's tokens that are not trivia, filled in one
/// pass over them: the parser's word of each with its joint mark, which the grammar reads in
/// place (`Tokens::new`: no `Input` is made); and, when the tokens
/// are the lexer's ([`Columns::fill`]), where each starts and ends in the text. Tokens handed
/// over ([`Columns::mark`]) bring their ranges themselves. One set per worker, cleared
/// for each text.
pub(super) struct Columns<'a> {
    /// The words, then the parser's pad of `EOF` words.
    words: Guarded<'a, Vec<u32>>,
    ranges: Guarded<'a, Vec<RangeU32>>,
}

/// One token into the words: its word, its own joint mark in it; `joins`, the
/// token before it is joint to it (`parser::Joins::before`). The one place a token of either
/// source goes through.
#[inline]
fn put(words: &mut Vec<u32>, word: u32, joins: bool) using alloc: Alloc<'_> {
    if joins {
        if let Some(last) = words.last_mut() {
            *last |= JOINT;
        }
    }
    words.push(word);
}

impl<'a> Columns<'a> {
    pub(super) fn new() -> Columns<'a> using alloc: Alloc<'a> {
        Columns {
            words: vector::<u32>(alloc),
            ranges: vector::<RangeU32>(alloc),
        }
    }

    fn clear(&mut self) {
        self.words.clear();
        self.ranges.clear();
    }

    /// The tokens the columns have room for: the measure of what the worker's set holds.
    pub(super) fn held(&self) -> usize {
        self.words.capacity()
    }

    /// Fills the columns with the tokens of `lexed`.
    fn fill(&mut self, lexed: &LexedStr<'_>, edition: Edition) {
        self.clear();
        let Columns { words, ranges } = self;
        let mut joiner = Joiner::new();
        lexed.each_input_token(edition, &mut joiner, |word, bytes, joins| {
            // A text's offsets fit `u32`: `outline` refuses a longer one before it lexes.
            with alloc = words.alloc() {
                ranges.push(RangeU32 { start: narrow(bytes.start), end: narrow(bytes.end) });
                put(words, word, joins);
            }
        });
        with alloc = words.alloc() { words.extend_from_slice(&[Tokens::EOF_WORD; Tokens::PAD]); }
    }

    /// Fills the words from `tokens`, the tokens of `text` its writer handed
    /// over: each word marked joint by where the token stands in the text
    /// (`parser::Joiner`, a gap wherever a token does not start where the one before it ends).
    /// The ranges stay the caller's.
    fn mark(&mut self, text: &str, tokens: &TokenColumns<'_>) -> Result<(), TokensRefused> {
        self.clear();
        let words = &mut self.words;
        let Ok(len) = u32::try_from(text.len()) else {
            return Err(TokensRefused::TextTooLong { len: text.len() });
        };
        with alloc = words.alloc() {
            words.try_reserve(tokens.len().saturating_add(Tokens::PAD)).map_err(TokensRefused::Allocation)?;
        }
        let mut joiner = Joiner::new();
        let mut before = 0;
        for (at, (&word, &RangeU32 { start, end })) in tokens.words.iter().zip(tokens.ranges.iter()).enumerate() {
            if end > len {
                return Err(TokensRefused::OutsideText { token: narrow(at), end, len });
            }
            for cut in [start, end] {
                if !text.is_char_boundary(wide(cut)) {
                    return Err(TokensRefused::SplitsChar { token: narrow(at), at: cut });
                }
            }
            if start != before {
                joiner.gap();
            }
            before = end;
            let bytes = text.as_bytes().get(wide(start)..wide(end));
            // A token is never empty (`TokenColumns::push`), and a UTF-8 continuation byte is
            // never `.`.
            let joins = joiner.token(parser::word_kind(word), || bytes.and_then(|span| span.last()) == Some(&b'.'));
            with alloc = words.alloc() { put(words, joins.marked(word), joins.before); }
        }
        with alloc = words.alloc() { words.extend_from_slice(&[Tokens::EOF_WORD; Tokens::PAD]); }
        Ok(())
    }
}

pub(crate) fn copy_rendered_tokens(
    file: &mut ZirFile, text: &str, tokens: &TokenColumns<'_>, scratch: &mut OutlineScratch<'_>,
) -> Result<(), TokensRefused> using alloc: Alloc<'_> {
    let columns = &mut scratch.working.columns;
    columns.mark(text, tokens)?;
    file.raw_tokens.try_reserve(tokens.len()).map_err(TokensRefused::Allocation)?;
    file.token_ranges.try_reserve(tokens.len()).map_err(TokensRefused::Allocation)?;
    if let Some(words) = columns.words.get(..tokens.len()) {
        file.raw_tokens.extend_from_slice(words);
    } else {
        return Err(TokensRefused::OutsideText { token: narrow(columns.words.len()), end: narrow(tokens.len()), len: narrow(text.len()) });
    }
    file.token_ranges.extend_from_slice(&tokens.ranges);
    Ok(())
}

/// The sink's working vectors, one set per worker, cleared for each text.
pub(super) struct Stacks<'a> {
    frames: Guarded<'a, Vec<Frame>>,
    nodes: Guarded<'a, Vec<Node>>,
    /// The tokens that set a flag, in order, not yet given to an entry.
    flagged: Guarded<'a, Vec<(u32, ItemFlags)>>,
    tokens: Guarded<'a, Vec<Tok>>,
    order: Guarded<'a, Vec<u32>>,
    /// The words of a body parsed for what it holds, with their pad.
    body: Guarded<'a, Vec<u32>>,
}

impl<'a> Stacks<'a> {
    pub(super) fn new() -> Stacks<'a> using alloc: Alloc<'a> {
        Stacks {
            frames: vector::<Frame>(alloc),
            nodes: vector::<Node>(alloc),
            flagged: vector::<(u32, ItemFlags)>(alloc),
            tokens: vector::<Tok>(alloc),
            order: vector::<u32>(alloc),
            body: vector::<u32>(alloc),
        }
    }

    fn clear(&mut self) {
        self.frames.clear();
        self.nodes.clear();
        self.flagged.clear();
        self.tokens.clear();
        self.order.clear();
        self.body.clear();
    }
}

/// The outline of `text`: lexed once, whole; its tokens put in the parser's columns in one
/// pass; the item grammar run over them with the sink that writes the rows; then the digests
/// ([`digest`]). No text is copied and no second reader finds a body: a `fn` body is the
/// block the grammar leaves unparsed (`parser::lazy_block_len`), decided from its tokens in the
/// columns ([`Sink::lazy`]).
///
/// With [`Bodies::Parsed`] the grammar parses every body with the rest: the same rows, and the
/// findings inside the bodies too.
///
/// The result grows in `scratch`, which is cleared first.
pub(crate) fn outline<C: Compress, F: Feed>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: parser::Extensions,
    verification: parser::VerificationEnabled,
    scratch: &mut OutlineScratch<'_>,
) {
    if outline_source_part::<C, F>(
        text, edition, bodies, extensions, verification, true, scratch,
    ).is_none() {
        // At file start the only refusal is a source too large for byte offsets.
        let out = &mut scratch.out;
        with alloc = out.errors.alloc() {
            push_error(&mut out.errors, &mut out.messages, Range::new(0, 0), ErrorOrigin::Lexer,
                "source exceeds the u32 byte range");
        }
    }
}

/// Read a source fragment with the file grammar. A script prelude recognized
/// at a nonzero offset would change the tokens seen by the whole-file lexer.
/// Returns the end of the last parser token, excluding trailing trivia.
pub(crate) fn outline_source_part<C: Compress, F: Feed>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: parser::Extensions,
    verification: parser::VerificationEnabled,
    file_start: bool,
    scratch: &mut OutlineScratch<'_>,
) -> Option<u32> {
    scratch.empty();
    if u32::try_from(text.len()).is_err() {
        return None;
    }
    let OutlineScratch { out, working } = scratch;
    let lexed = LexedStr::new(edition, text);
    if !file_start && !lexed.is_empty() && matches!(lexed.kind(0), SHEBANG | FRONTMATTER) {
        return None;
    }
    working.columns.fill(&lexed, edition);
    let Columns { words, ranges } = &working.columns;
    out.extensions = extensions;
    out.verification = verification;
    let input = Lexed { words, ranges };
    sink_rows(text, input, &mut working.rows, out, true, |tokens, rows| {
        ((), parser::source_file_into(tokens, bodies == Bodies::Skipped, rows))
    });
    finish::<C, F>(text, edition, input, Some(&lexed), out, &mut working.digest);
    Some(ranges.last().map_or(0, |range| range.end))
}

/// The outline of `text` from `tokens`, its tokens as its writer handed them over
/// ([`TokenColumns`]): [`outline`] with no lexer run. The grammar, the sink and the digests are
/// the same and read the same columns; only who filled them differs, and the one rule for
/// which tokens are joint (`parser::Joiner`) is fed from where the tokens stand in the text.
/// `fn` bodies are left unparsed where the grammar can ([`Bodies::Skipped`]).
///
/// It holds no finding of the lexer's: nothing was lexed, and tokens that came from a source
/// text had their lexer's findings reported where that text was read.
pub(crate) fn outline_tokens<C: Compress, F: Feed>(
    text: &str,
    tokens: &TokenColumns<'_>,
    edition: Edition,
    scratch: &mut OutlineScratch<'_>,
) -> Result<(), TokensRefused> {
    scratch.empty();
    let OutlineScratch { out, working } = scratch;
    working.columns.mark(text, tokens)?;
    out.verification = crate::detect_verification_enabled(text);
    let input = Lexed { words: &working.columns.words, ranges: &tokens.ranges };
    sink_rows(text, input, &mut working.rows, out, true, |tokens, rows| ((), parser::source_file_into(tokens, true, rows)));
    finish::<C, F>(text, edition, input, None, out, &mut working.digest);
    Ok(())
}

fn narrow(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(NONE)
}

fn finish<C: Compress, F: Feed>(
    text: &str, edition: Edition, input: Lexed<'_>, lexed: Option<&LexedStr<'_>>,
    out: &mut Outline<'_>, scratch: &mut digest::Scratch<'_>,
) {
    if let Some(lexed) = lexed {
        for (token, message) in lexed.errors() {
            let at = lexed.text_range(token);
            let range = Range::new(narrow(at.start), narrow(at.end));
            with alloc = out.errors.alloc() {
                push_error(&mut out.errors, &mut out.messages, range, ErrorOrigin::Lexer, message);
            }
        }
    }
    out.flags = out.items.iter().fold(out.own_flags, |flags, item| flags | item.flags);
    digest::<C, F>(text, edition_byte(edition), input, out, scratch);
}

/// Project the FileItems rows while the parser emits ZIR's events. The rows stay
/// in scratch for serialization. ZIR owns the topology of the finished slab.
pub(crate) fn project<'s, 'a, C: Compress, F: Feed>(
    file: &ZirFile,
    entry: TopEntryPoint,
    bodies: Bodies,
    lexed: Option<&LexedStr<'_>>,
    scratch: &'s mut OutlineScratch<'a>,
) -> (Output, &'s Outline<'a>) {
    scratch.empty();
    let input = Lexed { words: &file.raw_tokens, ranges: &file.token_ranges };
    let source = file.strings.get(..wide(file.source_len)).map(core::str::from_utf8);
    let text = match source {
        Some(Ok(text)) if input.words.iter().take(input.ranges.len()).all(|&word| {
            crate::body::valid_word(word)
        }) && input.ranges.iter().all(|range| text.get(range.as_range()).is_some()) => text,
        Some(Ok(_) | Err(_)) | None => {
            let out = &mut scratch.out;
            with alloc = out.errors.alloc() {
                push_error(&mut out.errors, &mut out.messages, Range::new(0, 0), ErrorOrigin::Parser,
                    "invalid source bytes, token words or token ranges in ZIR");
            }
            return (Output::default(), out);
        }
    };
    let OutlineScratch { out, working } = scratch;
    out.extensions = file.extensions;
    out.verification = file.verification;
    let fragments = entry != TopEntryPoint::MacroItems;
    let output = sink_rows(text, input, &mut working.rows, out, fragments, |tokens, rows| {
        entry.parse_with_sink(tokens, bodies == Bodies::Skipped, rows)
    });
    finish::<C, F>(text, file.edition, input, lexed, out, &mut working.digest);
    (output, out)
}

/// The rows, attributes and parser errors `drive` has the sink write of a text and its
/// tokens: `drive` is the item grammar over the tokens, given the sink and giving it back with
/// every node it opened closed.
fn sink_rows<'a, R>(
    text: &str,
    input: Lexed<'_>,
    stacks: &mut Stacks<'a>,
    out: &mut Outline<'a>,
    fragments: bool,
    drive: impl for<'t, 'o> FnOnce(Tokens<'t>, Rows<'t, 'o, 'a>) -> (R, Rows<'t, 'o, 'a>),
) -> R {
    let Lexed { words, ranges } = input;
    let padded = words.get(ranges.len()..);
    let valid = padded == Some([Tokens::EOF_WORD; Tokens::PAD].as_slice());
    let (words, ranges): (&[u32], &[RangeU32]) = if valid {
        (words, ranges)
    } else {
        (&[Tokens::EOF_WORD; Tokens::PAD], &[])
    };
    let mut adapted = crate::scratch::vector::<u32>(out.errors.alloc());
    let raw = Tokens::new(words, fragments);
    let tokens = crate::syntax::metatype_tokens(
        raw, words, fragments, out.extensions, false, &mut adapted,
    ).with_verification(out.verification);
    stacks.clear();
    let rows = Rows { failed: !valid, text, words, raw, tokens, ranges, fragments, scan: Scan::new(), scanned: 0, s: stacks, out };
    let (result, mut rows) = drive(tokens, rows);
    if rows.failed || !rows.s.frames.is_empty() {
        rows.out.items.clear();
        rows.out.attrs.clear();
        rows.out.file_attrs = AttrSpan::default();
        let reason = if rows.s.frames.len() >= MAX_OPEN_NODES {
            "outline nesting limit exceeded"
        } else {
            "inconsistent outline tokens or parser events"
        };
        with alloc = rows.out.errors.alloc() {
            push_error(&mut rows.out.errors, &mut rows.out.messages, Range::new(0, 0),
                ErrorOrigin::Parser, reason);
        }
        return result;
    }
    rows.scan_to(narrow(tokens.len()));
    for &(_, flags) in rows.s.flagged.iter() {
        rows.out.own_flags |= flags;
    }
    result
}

/// Whether a block's parse makes a node of an item's kind: the sink of a body parsed for
/// `body_holds_items` alone. The answer only ever goes from false to true, and once it is true
/// nothing more of the parse is read, so the grammar is told to stop at the next statement
/// boundary ([`Sink::satisfied`]): a body costs its statements up to the first that holds an
/// item or a macro call, not all of them.
struct Holds(bool);

impl Sink for Holds {
    #[inline]
    fn satisfied(&self) -> bool {
        self.0
    }
    fn start(&mut self, _at: u32) -> u32 {
        0
    }
    fn token(&mut self, _kind: SyntaxKind, _n_raw_tokens: u8) {}
    fn complete(&mut self, _mark: u32, kind: SyntaxKind, at: u32) -> Done {
        self.0 |= is_item(kind);
        Done { start: 0, end: at }
    }
    fn abandon(&mut self, _mark: u32, _at: u32) {}
    fn precede(&mut self, _done: u32, _at: u32) -> u32 {
        0
    }
    fn extend_to(&mut self, done: u32, _mark: u32) -> u32 {
        done
    }
    fn split_float(&mut self, mark: u32, _ends_in_dot: bool, _at: u32) -> u32 {
        mark
    }
    fn error(&mut self, _message: Message, _at: u32) {}
    fn lazy(&mut self, _kind: SyntaxKind, _n_input_tokens: u32, _at: u32) {
        self.0 = true;
    }
    fn last_token(&self, end: u32, input: Tokens<'_>) -> Option<SyntaxKind> {
        end.checked_sub(1).map(wide).filter(|&at| at < input.len()).map(|at| input.kind(at))
    }
}

/// The forms an outline row distinguishes. A trait alias is a TRAIT with an equals
/// sign. An item-level FOR_EXPR owns a list even though its detail stays opaque.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RowKind {
    Fn,
    Struct,
    Enum,
    Union,
    Trait,
    Impl,
    Const,
    Static,
    TypeAlias,
    Mod,
    Use,
    ExternCrate,
    ExternBlock,
    MacroRules,
    MacroDef,
    MacroCall,
    Variant,
    RecordField,
    TupleField,
    For,
    Machine,
    Error,
    Unhandled,
}

static ROW_KIND: [RowKind; crate::SYNTAX_KINDS] = crate::syntax_table(RowKind::Unhandled, &[
    (FN, RowKind::Fn),
    (STRUCT, RowKind::Struct),
    (ENUM, RowKind::Enum),
    (UNION, RowKind::Union),
    (TRAIT, RowKind::Trait),
    (IMPL, RowKind::Impl),
    (CONST, RowKind::Const),
    (STATIC, RowKind::Static),
    (TYPE_ALIAS, RowKind::TypeAlias),
    (MODULE, RowKind::Mod),
    (USE, RowKind::Use),
    (EXTERN_CRATE, RowKind::ExternCrate),
    (EXTERN_BLOCK, RowKind::ExternBlock),
    (MACRO_RULES, RowKind::MacroRules),
    (MACRO_DEF, RowKind::MacroDef),
    (MACRO_CALL, RowKind::MacroCall),
    (VARIANT, RowKind::Variant),
    (RECORD_FIELD, RowKind::RecordField),
    (TUPLE_FIELD, RowKind::TupleField),
    (FOR_EXPR, RowKind::For),
    (MACHINE_DEF, RowKind::Machine),
    (ERROR, RowKind::Error),
    (ATTR, RowKind::Error),
    (DOC_COMMENT, RowKind::Error),
]);

/// Syntax kinds the text outline classifies as errors when it makes a row for them.
pub(super) fn is_error_entry(kind: SyntaxKind) -> bool {
    RowKind::classify(kind) == RowKind::Error
}

impl RowKind {
    fn classify(syntax: SyntaxKind) -> Self {
        ROW_KIND.get(usize::from(u16::from(syntax))).copied().unwrap_or(Self::Unhandled)
    }

    fn starts_body(self, child: SyntaxKind, first: Option<SyntaxKind>, after_eq: bool) -> bool {
        match self {
            Self::Fn => child == BLOCK_EXPR,
            Self::Mod => child == ITEM_LIST,
            Self::Trait | Self::Impl => child == ASSOC_ITEM_LIST,
            Self::For => matches!(child, ASSOC_ITEM_LIST | ITEM_LIST),
            Self::ExternBlock => child == EXTERN_ITEM_LIST,
            Self::Enum => child == VARIANT_LIST,
            Self::Struct | Self::Union | Self::Variant => matches!(child, RECORD_FIELD_LIST | TUPLE_FIELD_LIST),
            Self::MacroRules | Self::MacroCall => child == TOKEN_TREE,
            Self::MacroDef => child == TOKEN_TREE && first == Some(L_CURLY),
            Self::Const | Self::Static => after_eq,
            Self::TypeAlias | Self::Use | Self::ExternCrate | Self::RecordField | Self::TupleField
            | Self::Machine | Self::Error | Self::Unhandled => false,
        }
    }
}

/// What [`Rows::finish`] reads off an entry's direct children and tokens.
#[derive(Default)]
struct Facts {
    head_start: Option<u32>,
    before_body: Option<u32>,
    before_eq: Option<u32>,
    before_semi: Option<u32>,
    after_colon: bool,
    after_eq: bool,
    name: Option<Range>,
    visibility: Option<WrittenVis<Range>>,
    rename: Option<Rename<Range>>,
    tree: Option<Range>,
    path: Option<Range>,
    input: Option<Range>,
    abi: Option<Range>,
    ty: Option<Range>,
    value: Option<Range>,
    body: Option<Range>,
    /// The token the body starts at, when it is a list.
    body_list_at: u32,
    holds_items: bool,
}

struct Rows<'t, 'o, 'a> {
    failed: bool,
    text: &'t str,
    /// The token columns ([`Columns`]): the words with their pad, the same as `raw`, and
    /// each token's start and end in `text`.
    words: &'t [u32],
    raw: Tokens<'t>,
    tokens: Tokens<'t>,
    ranges: &'t [RangeU32],
    fragments: bool,
    scan: Scan,
    scanned: u32,
    s: &'o mut Stacks<'a>,
    out: &'o mut Outline<'a>,
}

impl Rows<'_, '_, '_> {
    /// The kind of token `at`, when there is one.
    #[inline]
    fn kind(&self, at: usize) -> Option<SyntaxKind> {
        (at < self.ranges.len()).then(|| self.tokens.kind(at))
    }

    /// Where the walk stands before token `at`: the end of the token before it, or the text's
    /// start.
    fn offset_before(&self, at: u32) -> u32 {
        match at.checked_sub(1) {
            Some(before) => self.ranges.get(wide(before)).map_or(0, |range| range.end),
            None => 0,
        }
    }

    /// The bytes of tokens `start..end`, or the empty range where the walk stands.
    fn range(&self, start: u32, end: u32) -> Range {
        if end > start {
            let lo = self.ranges.get(wide(start)).map_or(0, |range| range.start);
            Range::new(lo, self.offset_before(end).max(lo))
        } else {
            let at = self.offset_before(start);
            Range::new(at, at)
        }
    }

    /// Moves the flags set by the tokens before `upto` to those not yet given to an entry.
    fn scan_to(&mut self, upto: u32) {
        for token in self.scanned..upto {
            let at = wide(token);
            let Some(&word) = self.words.get(at) else { break };
            let Some(range) = self.ranges.get(at) else { break };
            let set = self.scan.token(parser::word_kind(word), || self.text.get(range.as_range()).unwrap_or_default());
            if !set.is_empty() {
                with alloc = self.s.flagged.alloc() { self.s.flagged.push((token, set)); }
            }
        }
        self.scanned = self.scanned.max(upto);
    }

    /// Takes the flags set by tokens `start..end`, leaving the others where they are.
    fn take_flags(&mut self, start: u32, end: u32) -> ItemFlags {
        let flagged = &mut self.s.flagged;
        let mut from = flagged.len();
        while from.checked_sub(1).and_then(|i| flagged.get(i)).is_some_and(|pair| pair.0 >= start) {
            from -= 1;
        }
        let mut flags = ItemFlags::NONE;
        let mut kept = from;
        for at in from..flagged.len() {
            let Some(&(token, set)) = flagged.get(at) else { break };
            if token < end {
                flags |= set;
            } else {
                let Some(slot) = flagged.get_mut(kept) else { break };
                *slot = (token, set);
                kept += 1;
            }
        }
        flagged.truncate(kept);
        flags
    }

    fn pop(&mut self, mark: u32) -> Option<Frame> {
        if self.failed || self.s.frames.len().checked_sub(1) != Some(wide(mark)) {
            self.failed = true;
            return None;
        }
        self.s.frames.pop()
    }

    fn record(&mut self, tokens: (u32, u32)) {
        self.s.tokens.clear();
        for at in wide(tokens.0)..wide(tokens.1) {
            let Some(range) = self.ranges.get(at) else { break };
            let range = Range::new(range.start, range.end);
            with alloc = self.s.tokens.alloc() {
                self.s.tokens.push(Tok { kind: self.tokens.kind(at), range });
            }
        }
    }

    /// An attribute or doc comment over tokens `start..end` of the owner starting at byte
    /// `base`, onto the outline's attributes: their new count.
    fn push_attr(&mut self, kind: SyntaxKind, start: u32, end: u32, base: u32) -> u32 {
        self.record((start, end));
        let (inner, attr) = attr_of(kind, &self.s.tokens, self.text);
        let attr = match attr {
            AttrKind::Path { literal } => AttrKind::Path { literal: relative(literal, base) },
            AttrKind::Doc | AttrKind::Cfg | AttrKind::CfgAttr | AttrKind::MacroExport | AttrKind::Other => attr,
        };
        let range = self.range(start, end);
        with alloc = self.out.attrs.alloc() {
            self.out.attrs.push(Attr { range: relative(range, base), inner, kind: attr });
        }
        narrow(self.out.attrs.len())
    }

    /// The direct children of a node whose children are `nodes[lo..hi]`, onto `order`, last
    /// first: each is below the ones it kept.
    fn children(&mut self, lo: u32, hi: u32) -> usize {
        let from = self.s.order.len();
        let mut at = hi;
        while at > lo {
            let node = at - 1;
            with alloc = self.s.order.alloc() { self.s.order.push(node); }
            let Some(next) = self.s.nodes.get(wide(node)).and_then(|n| node.checked_sub(n.kept)) else {
                self.failed = true;
                break;
            };
            at = next;
        }
        from
    }

    /// Fills `row`: the entry of `syntax` over tokens `start..end`, its children
    /// `nodes[lo..hi]`, each child and each token directly in it read in order.
    #[expect(clippy::too_many_arguments, reason = "an entry's node, its children and its row")]
    fn finish(&mut self, syntax: SyntaxKind, start: u32, end: u32, lo: u32, hi: u32, row: u32, mut attrs: AttrSpan, list_at: u32, eager: bool) {
        use RowKind as R;
        let form = R::classify(syntax);
        let node = self.range(start, end);
        let entry_start = node.start;
        let mut o = Facts { body_list_at: NONE, ..Facts::default() };
        let from = self.children(lo, hi);
        let mut at = start;
        for child in (from..self.s.order.len()).rev() {
            let Some(&c) = self.s.order.get(child).and_then(|&i| self.s.nodes.get(wide(i))) else {
                self.failed = true;
                break;
            };
            self.gap(&mut o, at, c.start, start);
            at = c.end.max(at);
            let range = self.range(c.start, c.end);
            let head = (c.end > c.start).then_some(range.start);
            if matches!(c.kind, ATTR | DOC_COMMENT) {
                if !eager {
                    attrs.end = self.push_attr(c.kind, c.start, c.end, entry_start);
                }
                continue;
            }
            if matches!(c.kind, VISIBILITY | RENAME) {
                if c.kind == VISIBILITY {
                    let span = wide(c.start)..wide(c.end);
                    let Some((visibility, _)) = self.words.get(span.clone()).zip(self.ranges.get(span))
                        .and_then(|(words, ranges)| crate::outline::visibility_from_words(
                            self.text.as_bytes(), self.out.extensions, words, ranges,
                        ))
                    else {
                        self.failed = true;
                        break;
                    };
                    o.visibility = Some(visibility);
                } else {
                    self.record((c.start, c.end));
                    o.rename = rename_of(&self.s.tokens);
                }
                o.head_start = o.head_start.or(head);
                continue;
            }
            if o.body.is_none() && form.starts_body(c.kind, self.kind(wide(c.start)), o.after_eq) {
                o.before_body = Some(self.offset_before(c.start));
                o.body = Some(range);
                if is_list(c.kind) {
                    o.body_list_at = c.start;
                }
                if form == R::MacroCall {
                    o.input = Some(range);
                }
                o.holds_items = c.holds && matches!(form, R::Fn | R::Const | R::Static);
                continue;
            }
            o.head_start = o.head_start.or(head);
            if is_name_child(syntax, c.kind) && c.start < c.end {
                o.name.get_or_insert(range);
                continue;
            }
            match form {
                R::Use => {
                    if c.kind == USE_TREE {
                        o.tree = Some(range);
                    }
                }
                R::MacroCall => {
                    if c.kind == PATH {
                        o.path = Some(range);
                    }
                }
                R::ExternBlock => {
                    if c.kind == ABI {
                        o.abi = Some(range);
                    }
                }
                R::RecordField if o.after_colon && o.ty.is_none() => o.ty = Some(range),
                R::TupleField => {
                    if c.kind != MUT_RESTRICTION {
                        o.ty.get_or_insert(range);
                    }
                }
                R::Variant | R::RecordField => {
                    if o.after_eq {
                        o.value.get_or_insert(range);
                    }
                }
                R::Fn | R::Struct | R::Enum | R::Union | R::Trait | R::Impl | R::Const | R::Static
                | R::TypeAlias | R::Mod | R::ExternCrate | R::MacroRules | R::MacroDef | R::For
                | R::Machine | R::Error | R::Unhandled => {}
            }
        }
        self.s.order.truncate(from);
        self.gap(&mut o, at, end, start);
        // The list whose children were made entries is the body the walk reads, or none was.
        if list_at != o.body_list_at {
            self.failed = true;
            return;
        }

        let end_byte = node.end.max(entry_start);
        let rel = |part: Range| relative(part, entry_start);
        let signature_end = match form {
            R::Const | R::Static => o.before_eq.or(o.before_body),
            R::Fn | R::Struct | R::Enum | R::Union | R::Trait | R::Impl | R::TypeAlias
            | R::Mod | R::Use | R::ExternCrate | R::ExternBlock | R::MacroRules | R::MacroDef
            | R::MacroCall | R::Variant | R::RecordField | R::TupleField | R::For | R::Machine
            | R::Error | R::Unhandled => o.before_body,
        }
        .or(o.before_semi)
        .unwrap_or(end_byte)
        .max(entry_start);
        let Some(own) = self.out.attrs.get(attrs.to_usize()) else { self.failed = true; return };
        let kind = match form {
            R::Fn => ItemDetail::Fn { body_holds_items: o.holds_items },
            R::Struct => ItemDetail::Struct,
            R::Enum => ItemDetail::Enum,
            R::Union => ItemDetail::Union,
            R::Trait if o.before_eq.is_some() => ItemDetail::TraitAlias,
            R::Trait => ItemDetail::Trait,
            R::Impl => ItemDetail::Impl,
            R::Const => ItemDetail::Const { body_holds_items: o.holds_items },
            R::Static => ItemDetail::Static { body_holds_items: o.holds_items },
            R::TypeAlias => ItemDetail::TypeAlias,
            R::Mod => ItemDetail::Mod {
                inline: o.body.is_some(),
                path: own.iter().find_map(|attr| match attr.kind {
                    AttrKind::Path { literal } => (!attr.inner).then_some(literal),
                    AttrKind::Doc | AttrKind::Cfg | AttrKind::CfgAttr | AttrKind::MacroExport | AttrKind::Other => None,
                }),
            },
            R::Use => ItemDetail::Use { tree: o.tree.map(rel) },
            R::ExternCrate => ItemDetail::ExternCrate { rename: o.rename.map_or(Rename::Same, |rename| rename.map(rel)) },
            R::ExternBlock => ItemDetail::ExternBlock { abi: o.abi.map(rel) },
            R::MacroRules => ItemDetail::MacroRules {
                exported: own.iter().any(|attr| !attr.inner && attr.kind == AttrKind::MacroExport),
            },
            R::MacroDef => ItemDetail::MacroDef,
            R::MacroCall => ItemDetail::MacroCall { path: o.path.map(rel), input: o.input.map(rel) },
            R::Variant => ItemDetail::Variant { discriminant: o.value.map(rel) },
            R::RecordField | R::TupleField => ItemDetail::Field { ty: o.ty.map(rel), default: o.value.map(rel) },
            R::Error => ItemDetail::Error,
            R::For | R::Machine | R::Unhandled => ItemDetail::Unhandled { syntax: u16::from(syntax) },
        };
        let by = match form {
            R::TupleField => By::Position,
            R::Fn | R::Struct | R::Enum | R::Union | R::Trait | R::Const | R::Static
            | R::TypeAlias | R::Mod | R::ExternCrate | R::MacroRules | R::MacroDef
            | R::Variant | R::RecordField => By::Name(o.name.map(|name| {
                let raw = self.text.get(wide(name.start)..wide(name.end)).is_some_and(|s| s.starts_with("r#"));
                rel(Range::new(if raw { name.start.saturating_add(2) } else { name.start }, name.end))
            })),
            R::Impl | R::Use | R::ExternBlock | R::MacroCall | R::For | R::Machine
            | R::Error | R::Unhandled => By::Head(rel(Range::new(
                o.head_start.unwrap_or(signature_end).min(signature_end), signature_end,
            ))),
        };
        self.scan_to(end);
        let flags = self.take_flags(start, end);
        let parent = self.s.frames.last().filter(|list| list.row != NONE).map(|list| ItemIndex(list.row));
        let row_end = ItemIndex(narrow(self.out.items.len()));
        let Some(slot) = self.out.items.get_mut(wide(row)) else { self.failed = true; return };
        *slot = Item {
            detail: kind,
            parent,
            end: row_end,
            range: Range::new(entry_start, end_byte),
            name: o.name.map(rel),
            visibility: o.visibility.unwrap_or(WrittenVis::Private).map(rel),
            signature: Range::new(0, signature_end - entry_start),
            body: o.body.map(rel),
            attrs,
            disambiguator: 0,
            hash: Keyed { tag: tag_of(kind), by }.stash(),
            signature_hash: ContentId([0; 32]),
            flags,
        };
    }

    /// The tokens `from..to` directly in the entry that starts at token `first`.
    fn gap(&self, o: &mut Facts, from: u32, to: u32, first: u32) {
        for at in wide(from)..wide(to) {
            let Some(start) = self.ranges.get(at).map(|range| range.start) else { break };
            let before = match at > wide(first) {
                true => self.offset_before(narrow(at)),
                false => start,
            };
            let kind = self.tokens.kind(at);
            if kind == SEMICOLON {
                o.before_semi = Some(before);
            } else if kind == EQ {
                o.before_eq.get_or_insert(before);
                o.after_eq = true;
            } else if kind == COLON {
                o.after_colon = true;
            }
            o.head_start.get_or_insert(start);
        }
    }

    /// The entry `frame`, given up at token `at`: its row goes, and each node directly in it
    /// is an entry of the list in its place, as the walk finds them there.
    fn abandon_entry(&mut self, frame: Frame, at: u32) {
        if self.out.items.len().checked_sub(1) != Some(wide(frame.row)) {
            self.failed = true;
            return;
        }
        self.out.items.pop();
        self.out.attrs.truncate(wide(frame.attrs.start));
        self.scan_to(at);
        let Some(list) = self.s.frames.last_mut() else { self.failed = true; return };
        list.count = list.count.saturating_sub(1);
        let from = self.children(frame.base, narrow(self.s.nodes.len()));
        for child in (from..self.s.order.len()).rev() {
            let Some(&index) = self.s.order.get(child) else { self.failed = true; break };
            let Some(&c) = self.s.nodes.get(wide(index)) else { self.failed = true; break };
            let row = narrow(self.out.items.len());
            with alloc = self.out.items.alloc() { self.out.items.push(PLACEHOLDER); }
            let Some(list) = self.s.frames.last_mut() else { self.failed = true; break };
            list.count = list.count.saturating_add(1);
            let attrs = narrow(self.out.attrs.len());
            self.finish(c.kind, c.start, c.end, index.saturating_sub(c.kept), index, row, AttrSpan { start: attrs, end: attrs }, NONE, false);
        }
        self.s.order.truncate(from);
    }
}

impl Sink for Rows<'_, '_, '_> {
    fn start(&mut self, at: u32) -> u32 {
        if self.failed || wide(at) > self.ranges.len() || self.s.frames.len() >= MAX_OPEN_NODES {
            self.failed = true;
            return NONE;
        }
        let first = self.kind(wide(at));
        let inner = first == Some(INNER_DOC_COMMENT)
            || (first == Some(POUND) && self.kind(wide(at).saturating_add(1)) == Some(BANG));
        let base = narrow(self.s.nodes.len());
        let mut frame = Frame {
            shape: Shape::Plain,
            holds: false,
            start: at,
            base,
            row: NONE,
            count: 0,
            attrs: AttrSpan { start: 0, end: 0 },
            list: ERROR,
            list_at: NONE,
        };
        if let Some(list) = self.s.frames.last_mut().filter(|list| list.shape == Shape::List) {
            // An inner attribute before the first item is the owner's; any other node at
            // item level is an entry.
            if inner && is_item_list(list.list) && list.count == 0 {
                frame.shape = Shape::InnerAttr;
            } else {
                list.count = list.count.saturating_add(1);
                frame.shape = Shape::Entry;
                frame.row = narrow(self.out.items.len());
                let attrs = narrow(self.out.attrs.len());
                frame.attrs = AttrSpan { start: attrs, end: attrs };
                with alloc = self.out.items.alloc() { self.out.items.push(PLACEHOLDER); }
            }
        }
        with alloc = self.s.frames.alloc() { self.s.frames.push(frame); }
        narrow(self.s.frames.len() - 1)
    }

    fn start_list(&mut self, kind: SyntaxKind, at: u32) -> u32 {
        let owner = match self.s.frames.last_mut() {
            None => {
                if !matches!(kind, SOURCE_FILE | MACRO_ITEMS) { self.failed = true; return NONE; }
                Some(NONE)
            }
            Some(entry) if entry.shape == Shape::Entry && entry.list_at == NONE => {
                entry.list_at = at;
                Some(entry.row)
            }
            Some(_) => None,
        };
        let mark = self.start(at);
        if let Some(row) = owner {
            let Some(frame) = self.s.frames.last_mut() else { self.failed = true; return NONE };
            if frame.shape != Shape::Plain { self.failed = true; return NONE; }
            frame.shape = Shape::List;
            frame.row = row;
            frame.list = kind;
        }
        mark
    }

    #[inline]
    fn token(&mut self, _kind: SyntaxKind, _n_raw_tokens: u8) {}

    fn complete(&mut self, mark: u32, kind: SyntaxKind, at: u32) -> Done {
        let Some(frame) = self.pop(mark) else { return Done { start: NONE, end: at } };
        if at < frame.start || wide(at) > self.ranges.len() || narrow(self.s.nodes.len()) == NONE {
            self.failed = true;
            return Done { start: NONE, end: at };
        }
        let mut parent = None;
        if let Some(above) = self.s.frames.last_mut() {
            above.holds |= frame.holds || is_item(kind);
            parent = Some((above.shape, above.start));
        }
        // Only at completion does this sink know the node is a USING_PARAM.
        // Mirror lower.rs's shorthand recognition in the persisted diagnostics.
        if kind == SyntaxKind::USING_PARAM && parent.is_some_and(|(_, clause)|
            crate::lower::shorthand_param(self.words, clause, frame.start, at))
        {
            let end = self.offset_before(at);
            let start = self.offset_before(frame.start);
            let is_input = self.words.get(wide(frame.start))
                .is_some_and(|&word| parser::word_kind(word) == SyntaxKind::IN_KW);
            while let Some(error) = self.out.errors.last() {
                let message = self.out.message(error);
                let missing_type = error.range.start == end && matches!(message, "expected `:`" | "expected type");
                let input_name = is_input && error.range.start == start && message == "expected a name";
                if !missing_type && !input_name { break; }
                self.out.messages.truncate(wide(error.message.start));
                let _ = self.out.errors.pop();
            }
        }
        let mut node = Node { kind, holds: frame.holds, start: frame.start, end: at, kept: 0 };
        match frame.shape {
            Shape::Plain => {
                // Every node keeps what is below it: the entry around it may be given up.
                node.kept = narrow(self.s.nodes.len()).saturating_sub(frame.base);
                if let Some((Shape::Entry, first)) = parent.filter(|_| matches!(kind, ATTR | DOC_COMMENT)) {
                    let base = self.ranges.get(wide(first)).map_or_else(|| self.offset_before(first), |r| r.start);
                    let end = self.push_attr(kind, frame.start, at, base);
                    if let Some(entry) = self.s.frames.last_mut() { entry.attrs.end = end; }
                }
            }
            Shape::List => {
                if kind != frame.list { self.failed = true; }
                self.s.nodes.truncate(wide(frame.base));
            }
            Shape::InnerAttr => {
                if !matches!(kind, ATTR | DOC_COMMENT) { self.failed = true; }
                self.s.nodes.truncate(wide(frame.base));
                // The list's owner: the entry below the list, or the file.
                let owner = self.s.frames.len().checked_sub(2);
                match owner {
                    Some(entry) => {
                        let Some(base) = self.s.frames.get(entry)
                            .and_then(|owner| self.ranges.get(wide(owner.start)))
                            .map(|range| range.start) else {
                            self.failed = true;
                            return Done { start: NONE, end: at };
                        };
                        let end = self.push_attr(kind, frame.start, at, base);
                        if let Some(owner) = self.s.frames.get_mut(entry) { owner.attrs.end = end; }
                    }
                    None => self.out.file_attrs.end = self.push_attr(kind, frame.start, at, 0),
                }
                return Done { start: NONE, end: at };
            }
            Shape::Entry => {
                let hi = narrow(self.s.nodes.len());
                self.finish(kind, frame.start, at, frame.base, hi, frame.row, frame.attrs, frame.list_at, true);
                self.s.nodes.truncate(wide(frame.base));
                return Done { start: NONE, end: at };
            }
        }
        with alloc = self.s.nodes.alloc() { self.s.nodes.push(node); }
        Done { start: narrow(self.s.nodes.len() - 1), end: at }
    }

    fn abandon(&mut self, mark: u32, at: u32) {
        let Some(frame) = self.pop(mark) else { return };
        match frame.shape {
            Shape::Plain => {
                let Some(above) = self.s.frames.last_mut() else { return };
                above.holds |= frame.holds;
                if above.shape != Shape::Entry {
                    return;
                }
                // Its children are the entry's now, each still above its own.
                let base = self.ranges.get(wide(above.start)).map(|range| range.start);
                let from = self.children(frame.base, narrow(self.s.nodes.len()));
                for child in (from..self.s.order.len()).rev() {
                    let Some(&node) = self.s.order.get(child).and_then(|&i| self.s.nodes.get(wide(i))) else {
                        self.failed = true;
                        break;
                    };
                    if matches!(node.kind, ATTR | DOC_COMMENT) {
                        let Some(base) = base else { self.failed = true; break };
                        let end = self.push_attr(node.kind, node.start, node.end, base);
                        if let Some(entry) = self.s.frames.last_mut() { entry.attrs.end = end; }
                    }
                }
                self.s.order.truncate(from);
            }
            Shape::Entry => {
                self.abandon_entry(frame, at);
                self.s.nodes.truncate(wide(frame.base));
            }
            Shape::List | Shape::InnerAttr => self.failed = true,
        }
    }

    fn precede(&mut self, done: u32, _at: u32) -> u32 {
        if self.failed || self.s.frames.len() >= MAX_OPEN_NODES {
            self.failed = true;
            return NONE;
        }
        let Some(&node) = self.s.nodes.get(wide(done)) else { self.failed = true; return NONE };
        let Some(base) = done.checked_sub(node.kept) else { self.failed = true; return NONE };
        if let Some(above) = self.s.frames.last() {
            if above.shape == Shape::List || (above.shape == Shape::Entry
                && (self.s.nodes.len().checked_sub(1) != Some(wide(done))
                    || matches!(node.kind, ATTR | DOC_COMMENT))) {
                self.failed = true;
                return NONE;
            }
        }
        let mut holds = false;
        let mut at = narrow(self.s.nodes.len());
        while at > base {
            let Some(child) = self.s.nodes.get(wide(at) - 1) else { self.failed = true; return NONE };
            holds |= child.holds || is_item(child.kind);
            let Some(next) = (at - 1).checked_sub(child.kept) else { self.failed = true; return NONE };
            at = next;
        }
        let frame = Frame {
            shape: Shape::Plain,
            holds,
            start: node.start,
            base,
            row: NONE,
            count: 0,
            attrs: AttrSpan { start: 0, end: 0 },
            list: ERROR,
            list_at: NONE,
        };
        with alloc = self.s.frames.alloc() { self.s.frames.push(frame); }
        narrow(self.s.frames.len() - 1)
    }

    fn extend_to(&mut self, done: u32, mark: u32) -> u32 {
        let Some(frame) = self.pop(mark) else { return NONE };
        if frame.shape != Shape::Plain || self.s.nodes.len().checked_sub(1) != Some(wide(done)) {
            self.failed = true;
            return NONE;
        }
        let Some(&last) = self.s.nodes.get(wide(done)) else { self.failed = true; return NONE };
        let Some(before) = done.checked_sub(last.kept) else { self.failed = true; return NONE };
        let Some(prefix) = self.s.nodes.get(wide(frame.base)..wide(before)) else {
            self.failed = true;
            return NONE;
        };
        let holds = last.holds || prefix.iter().any(|node| node.holds || is_item(node.kind));
        if let Some(slot) = self.s.nodes.get_mut(wide(done)) {
            *slot = Node { kind: last.kind, holds, start: frame.start, end: last.end, kept: done - frame.base };
        }
        if let Some(above) = self.s.frames.last_mut() {
            above.holds |= holds || is_item(last.kind);
        }
        done
    }

    fn split_float(&mut self, mark: u32, ends_in_dot: bool, at: u32) -> u32 {
        if ends_in_dot {
            return mark;
        }
        // `x.0.1`: the inner field expression ends with the literal, as the walk has it.
        let Some(end) = at.checked_add(1) else { self.failed = true; return NONE };
        let inner = self.complete(mark, FIELD_EXPR, end);
        self.precede(inner.start, end)
    }

    fn error(&mut self, message: Message, at: u32) {
        let at = self.offset_before(at);
        let range = Range::new(at, at);
        with alloc = self.out.errors.alloc() {
            push_error(&mut self.out.errors, &mut self.out.messages, range, ErrorOrigin::Parser, &message);
        }
    }

    fn lazy(&mut self, kind: SyntaxKind, n_input_tokens: u32, at: u32) {
        let Some(end) = at.checked_add(n_input_tokens).filter(|&n| wide(n) <= self.ranges.len()) else {
            self.failed = true;
            return;
        };
        if self.failed || kind != BLOCK_EXPR { self.failed = true; return; }
        let (from, len) = (wide(at), wide(n_input_tokens));
        let mut holds = false;
        if may_hold_items(self.tokens, from, len) {
            // The body's words alone, with a pad of their own: a block's parse alone is the
            // subtree a full parse makes there (crates/parser/src/outline.rs).
            let Some(span) = self.words.get(from..wide(end)) else { self.failed = true; return };
            let body = &mut self.s.body;
            body.clear();
            with alloc = body.alloc() {
                body.extend_from_slice(span);
                body.extend_from_slice(&[Tokens::EOF_WORD; Tokens::PAD]);
            }
            // The isolated block no longer has its enclosing comptime signature.
            // Replay the file parser's exact kind changes, preserving word marks.
            for (index, word) in (from..wide(end)).zip(body.iter_mut()) {
                let original = self.raw.kind(index);
                if self.tokens.kind(index) != original {
                    let (kind, contextual, edition, _, _) = self.tokens.token(index);
                    *word ^= parser::word(original, self.raw.contextual_kind(index), edition)
                        ^ parser::word(kind, contextual, edition);
                }
            }
            let tokens = Tokens::new(body, self.fragments).with_extensions(self.out.extensions)
                .with_verification(self.out.verification);
            holds = parser::block_into(tokens, Holds(false)).0;
        }
        if let Some(above) = self.s.frames.last_mut() {
            above.holds |= holds;
        }
        with alloc = self.s.nodes.alloc() {
            self.s.nodes.push(Node { kind, holds, start: at, end, kept: 0 });
        }
    }

    fn last_token(&self, end: u32, _input: Tokens<'_>) -> Option<SyntaxKind> {
        end.checked_sub(1).and_then(|at| self.kind(wide(at)))
    }
}

#[cfg(test)]
mod tests {
    //! The sink driven by hand, as a grammar may drive it: what `parser::Sink` allows is wider
    //! than what today's item grammar does (it gives up an entry only while the entry holds
    //! attributes, a visibility or a restriction, each directly in it), and the sink reads all of
    //! it: nothing the trait allows is refused.

    use parser::SyntaxKind::{ATTR, NAME, SOURCE_FILE, STRUCT};
    use super::{
        Columns, Edition, Guarded, ItemDetail, Lexed, LexedStr, OutlineScratch, Rows, Sink, Vec,
        sink_rows, vector,
    };

    /// Each row `drive` leaves of `text`: its detail, its name and how many attributes it has.
    fn driven(
        text: &'static str,
        drive: impl for<'t, 'o> FnOnce(&mut Rows<'t, 'o, 'static>),
    ) -> Guarded<'static, Vec<(ItemDetail, Option<&'static str>, usize)>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut scratch = OutlineScratch::new_in(alloc);
        let OutlineScratch { out, working } = &mut scratch;
        let edition = Edition::Edition2024;
        working.columns.fill(&LexedStr::new(edition, text), edition);
        let Columns { words, ranges } = &working.columns;
        sink_rows(text, Lexed { words, ranges }, &mut working.rows, out, true, |_, mut rows| {
            drive(&mut rows);
            ((), rows)
        });
        let mut result = vector::<(ItemDetail, Option<&'static str>, usize)>(alloc);
        with alloc = alloc {
            result.extend_from_iter(out.items.iter().map(|item| {
                (item.detail, item.name.map(|name| item.text(text, name)), item.attrs.to_usize().len())
            }));
        }
        result
    }

    /// `Sink::abandon`: "All its children are attached to its parent instead" (crates/parser
    /// src/parser.rs, `Marker::abandon`). So when the node around a `struct` is given up, and
    /// then the entry around that, the `struct` is a node directly in the list: an entry, read
    /// as any `struct` is, its name the `NAME` in it.
    ///
    /// Prints "test walk::rows::tests::a_node_two_levels_down_is_read_when_it_becomes_an_entry ... ok".
    #[test]
    fn a_node_two_levels_down_is_read_when_it_becomes_an_entry() {
        let rows = driven("struct S;", |rows| {
            let file = rows.start_list(SOURCE_FILE, 0);
            let entry = rows.start(0);
            let around = rows.start(0);
            let node = rows.start(0);
            let name = rows.start(1);
            rows.complete(name, NAME, 2);
            rows.complete(node, STRUCT, 3);
            rows.abandon(around, 3);
            rows.abandon(entry, 3);
            rows.complete(file, SOURCE_FILE, 3);
        });
        assert_eq!(rows.as_slice(), [(ItemDetail::Struct, Some("S"), 0)]);
    }

    /// `Sink::extend_to`: the finished node starts where the open one did, so what the open
    /// one held before it is in it (crates/parser src/parser.rs, `CompletedMarker::extend_to`:
    /// "Extends this completed marker *to the left* up to `m`"). The `struct` extended over the
    /// attribute before it holds the attribute and its own name; made an entry when the entry
    /// around it is given up, it has both.
    ///
    /// Prints "test walk::rows::tests::a_node_extended_to_the_left_keeps_both_halves ... ok".
    #[test]
    fn a_node_extended_to_the_left_keeps_both_halves() {
        let rows = driven("#[a] struct S;", |rows| {
            let file = rows.start_list(SOURCE_FILE, 0);
            let entry = rows.start(0);
            let open = rows.start(0);
            let attr = rows.start(0);
            rows.complete(attr, ATTR, 4);
            let node = rows.start(4);
            let name = rows.start(5);
            rows.complete(name, NAME, 6);
            let done = rows.complete(node, STRUCT, 7);
            rows.extend_to(done.start, open);
            rows.abandon(entry, 7);
            rows.complete(file, SOURCE_FILE, 7);
        });
        assert_eq!(rows.as_slice(), [(ItemDetail::Struct, Some("S"), 1)]);
    }

    /// `Sink::precede`: the new node opens before the finished one and holds it and every node
    /// finished after it (crates/parser src/parser.rs, `CompletedMarker::precede`). A `struct`
    /// wrapped in a node that is then given up is the entry's own child again, with its name.
    ///
    /// Prints "test walk::rows::tests::a_wrapped_node_keeps_what_is_below_it ... ok".
    #[test]
    fn a_wrapped_node_keeps_what_is_below_it() {
        let rows = driven("struct S;", |rows| {
            let file = rows.start_list(SOURCE_FILE, 0);
            let entry = rows.start(0);
            let around = rows.start(0);
            let node = rows.start(0);
            let name = rows.start(1);
            rows.complete(name, NAME, 2);
            let done = rows.complete(node, STRUCT, 3);
            let wrapper = rows.precede(done.start, 3);
            rows.abandon(wrapper, 3);
            rows.abandon(around, 3);
            rows.abandon(entry, 3);
            rows.complete(file, SOURCE_FILE, 3);
        });
        assert_eq!(rows.as_slice(), [(ItemDetail::Struct, Some("S"), 0)]);
    }
}
