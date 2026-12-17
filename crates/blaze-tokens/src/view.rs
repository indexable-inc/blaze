//! [`Tokens`]: a token record read in place, checked once by [`Tokens::open`]; a sub-view of a
//! range ([`Tokens::slice`]) shares the record's lexeme and context tables. The token digest
//! ([`Tokens::digest`]) and the one rendering for a person ([`Tokens::shown`]) are here.

use core::fmt;

use blaze_format_core::{FormatError, open_as};
use blaze_id::ContentId;
use blaze_ids::Hasher;
use blaze_surface::Edition;
use parser::SyntaxKind;

use crate::build::in_order;
use crate::form::{
    Ctx, CtxNode, Lexeme, MAX_TOKENS, Mark, MarkOf, NO_LEXEME, NodeRow, Origin, PAD,
    TOKENS_SCHEMA, TokenRange, TokensRoot, at, check_word, lexeme_span, needs_lexeme, wide,
};

/// The domain of [`Tokens::digest`].
pub const DIGEST_DOMAIN: &str = "blaze-tokens range digest 1";

/// A column of the record, as an [`OpenError`] names it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Column {
    Words,
    Lexemes,
    Contexts,
    OriginValues,
    OriginTags,
    Joined,
    LexemeEnds,
    LexemeBytes,
    Nodes,
    Groups,
}

/// Why bytes are not a token record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum OpenError {
    /// Not a buffer of [`crate::TOKENS_SCHEMA`], or cut short, or its root does not check:
    /// blaze-format's check of the layout refused it.
    Format(FormatError),
    /// `column` has `found` entries where the token count gives `wanted`.
    Length { column: Column, found: u64, wanted: u64 },
    /// Entry `row` of `column` is not one a [`crate::TokensBuilder`] writes: `what` says why.
    Invalid { column: Column, row: u64, what: &'static str },
    /// Token `token` names lexeme `index` of a table of `lexemes`.
    LexemeOutOfRange { token: u32, index: u32, lexemes: u32 },
    /// Row `row` of `column` is a token range ending at `end`, past the record's `tokens`.
    RangePastEnd { column: Column, row: u32, end: u32, tokens: u32 },
}

impl From<FormatError> for OpenError {
    fn from(error: FormatError) -> OpenError {
        OpenError::Format(error)
    }
}

impl fmt::Display for OpenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OpenError::Format(error) => write!(f, "a token record: {error}"),
            OpenError::Length { column, found, wanted } => write!(
                f,
                "a token record's {column:?} column has {found} entries where its tokens give {wanted}"
            ),
            OpenError::Invalid { column, row, what } => {
                write!(f, "a token record's {column:?} column, entry {row}: {what}")
            }
            OpenError::LexemeOutOfRange { token, index, lexemes } => write!(
                f,
                "a token record's token {token} names lexeme {index} of a table of {lexemes}"
            ),
            OpenError::RangePastEnd { column, row, end, tokens } => write!(
                f,
                "a token record's {column:?} column, entry {row}: a range ending at token {end}, past its {tokens} tokens"
            ),
        }
    }
}

impl core::error::Error for OpenError {}

/// A token record, or a range of one, read in place. Everything [`Tokens::open`] checked holds
/// for every view of the record. Lookahead past a view yields EOF, with no spelling,
/// join or mark. Context, edition and origin require an actual token and panic for
/// out-of-bounds indexes. Slicing, word ranges and digests require valid ranges.
///
/// Indexes are the view's own: token 0 is the first of its range, so a nested call's input is
/// a view whose token `n` is the call's input token `n` ([`Origin::Input`]); [`Tokens::offset`]
/// is where the view starts in its record.
#[derive(Clone, Copy)]
pub struct Tokens<'a> {
    /// The view's words, then every word to the record's end and its pad.
    padded: &'a [u32],
    len: u32,
    lexeme_of: &'a [u32],
    ctxs: &'a [u32],
    origin_values: &'a [u32],
    origin_tags: &'a [u8],
    /// The record's whole joined column: bit `offset + i` is token `i`'s.
    joined: &'a [u64],
    lexeme_ends: &'a [u32],
    lexeme_bytes: &'a str,
    nodes: &'a [NodeRow],
    /// The record's whole groups column.
    groups: &'a [TokenRange],
    offset: u32,
}

// Even a one-token slice retains the padded suffix and the record's shared tables.
// Dumping them for each slice makes diagnostics quadratic in the record size.
impl fmt::Debug for Tokens<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tokens")
            .field("offset", &self.offset)
            .field("len", &self.len)
            .finish()
    }
}

impl<'a> Tokens<'a> {
    /// The record in `buffer`, every column checked once: the layout by blaze-format, then
    /// each column's length against the token count, each word a word the parser takes, each
    /// lexeme present exactly for the kinds with no fixed text, numbered in first-seen order
    /// and inside the table, each context in the table and each parent before its child, each
    /// origin one [`Origin`] writes, no joined bit past the last token, each group inside the
    /// tokens and nested with the visible delimiters. Each parser edition must match
    /// its context. A buffer that fails is refused with the column and entry.
    /// Hygiene chains, visible delimiters and invisible groups are each limited
    /// independently to 1024 levels.
    pub fn open(buffer: &'a [u8]) -> Result<Tokens<'a>, OpenError> {
        let root = open_as::<TokensRoot>(buffer, TOKENS_SCHEMA)?;
        let padded = root.words.follow(buffer)?;
        let lexeme_of = root.lexeme_of.follow(buffer)?;
        let ctxs = root.ctxs.follow(buffer)?;
        let origin_values = root.origin_values.follow(buffer)?;
        let origin_tags = root.origin_tags.follow(buffer)?;
        let joined = root.joined.follow(buffer)?;
        let lexeme_ends = root.lexeme_ends.follow(buffer)?;
        let lexeme_bytes = root.lexeme_bytes.as_str(buffer)?;
        let nodes = root.nodes.follow(buffer)?;
        let groups = root.groups.follow(buffer)?;

        let n = lexeme_of.len();
        let tokens = u32::try_from(n).ok().filter(|&n| n < MAX_TOKENS).ok_or(OpenError::Length {
            column: Column::Lexemes,
            found: wide(n),
            wanted: u64::from(MAX_TOKENS),
        })?;
        let length = |column: Column, found: usize, wanted: usize| match found == wanted {
            true => Ok(()),
            false => Err(OpenError::Length { column, found: wide(found), wanted: wide(wanted) }),
        };
        let (words, padding) = padded.split_at_checked(n)
            .filter(|(_, padding)| padding.len() == PAD)
            .ok_or(OpenError::Length {
                column: Column::Words,
                found: wide(padded.len()),
                wanted: wide(n + PAD),
            })?;
        length(Column::Contexts, ctxs.len(), n)?;
        length(Column::OriginValues, origin_values.len(), n)?;
        length(Column::OriginTags, origin_tags.len(), n)?;
        length(Column::Joined, joined.len(), n / 64 + usize::from(n % 64 != 0))?;
        if padding.iter().any(|&word| word != parser::Tokens::EOF_WORD) {
            return Err(OpenError::Invalid {
                column: Column::Words,
                row: wide(n),
                what: "words that do not end in the parser's 4 EOF words",
            });
        }

        let mut end = 0usize;
        for (k, &next) in lexeme_ends.iter().enumerate() {
            let next = at(next);
            let what = if next < end {
                Some("a reversed lexeme")
            } else if next > lexeme_bytes.len() {
                Some("a lexeme past the lexeme bytes")
            } else if !lexeme_bytes.is_char_boundary(next) {
                Some("a lexeme cut inside a character")
            } else {
                None
            };
            if let Some(what) = what {
                return Err(OpenError::Invalid { column: Column::LexemeEnds, row: wide(k), what });
            }
            end = next;
        }
        if end != lexeme_bytes.len() {
            return Err(OpenError::Invalid {
                column: Column::LexemeBytes,
                row: wide(end),
                what: "lexeme bytes after the last lexeme",
            });
        }
        let lexemes = u32::try_from(lexeme_ends.len())
            .ok()
            .filter(|&count| count < NO_LEXEME)
            .ok_or(OpenError::Length {
                column: Column::LexemeEnds,
                found: wide(lexeme_ends.len()),
                wanted: u64::from(NO_LEXEME),
            })?;

        for (j, node) in nodes.iter().enumerate() {
            if let Some(what) = node.refused(j) {
                return Err(OpenError::Invalid { column: Column::Nodes, row: wide(j), what });
            }
            // refused() establishes that the parent is earlier, as do its ancestors.
            if !crate::form::fits_mark_depth(Ctx::from_raw(node.parent), nodes) {
                return Err(OpenError::Invalid {
                    column: Column::Nodes,
                    row: wide(j),
                    what: "a hygiene chain exceeds 1024 marks",
                });
            }
        }

        // The next lexeme number a token may introduce: first-seen order.
        let mut fresh = 0u32;
        let token_words = (0..tokens).zip(words).zip(ctxs.iter().zip(lexeme_of));
        let origins = origin_tags.iter().zip(origin_values);
        for (((token, &word), (&raw, &index)), (&tag, &value)) in token_words.zip(origins) {
            let row = u64::from(token);
            let edition = Ctx::from_raw(raw).edition(nodes).ok_or(OpenError::Invalid {
                column: Column::Contexts,
                row,
                what: "a context the record's table does not have",
            })?;
            let kind = check_word(word, edition)
                .map_err(|what| OpenError::Invalid { column: Column::Words, row, what })?;
            match (needs_lexeme(kind), index) {
                (true, NO_LEXEME) => {
                    return Err(OpenError::Invalid {
                        column: Column::Lexemes,
                        row,
                        what: "no lexeme for a token whose kind's text is not fixed",
                    });
                }
                (true, index) if index >= lexemes => {
                    return Err(OpenError::LexemeOutOfRange { token, index, lexemes });
                }
                (true, index) if index > fresh => {
                    return Err(OpenError::Invalid {
                        column: Column::Lexemes,
                        row,
                        what: "a lexeme numbered before its first use: lexemes are in first-seen order",
                    });
                }
                (true, index) => {
                    let span = lexeme_span(lexeme_ends, at(index))
                        .ok_or(OpenError::LexemeOutOfRange { token, index, lexemes })?;
                    if kind != SyntaxKind::ERROR && span.is_empty() {
                        return Err(OpenError::Invalid {
                            column: Column::Lexemes,
                            row,
                            what: "empty spelling for a non-error token",
                        });
                    }
                    fresh = fresh.max(index + 1);
                }
                (false, NO_LEXEME) => {}
                (false, _) => {
                    return Err(OpenError::Invalid {
                        column: Column::Lexemes,
                        row,
                        what: "a lexeme for a token whose kind's text is fixed",
                    });
                }
            }
            if Origin::from_parts(tag, value).is_none() {
                return Err(OpenError::Invalid {
                    column: Column::OriginTags,
                    row,
                    what: "an origin of no kind, or made with no transparency",
                });
            }
        }
        if fresh != lexemes {
            return Err(OpenError::Invalid {
                column: Column::LexemeEnds,
                row: u64::from(fresh),
                what: "a lexeme no token uses",
            });
        }
        if n % 64 != 0 && matches!(joined.last(), Some(&word) if word >> (n % 64) != 0) {
            return Err(OpenError::Invalid {
                column: Column::Joined,
                row: wide(n / 64),
                what: "a joined bit past the last token",
            });
        }

        let mut last: Option<TokenRange> = None;
        for (j, &group) in groups.iter().enumerate() {
            let Ok(row) = u32::try_from(j) else {
                return Err(OpenError::Length {
                    column: Column::Groups,
                    found: wide(groups.len()),
                    wanted: u64::from(u32::MAX),
                });
            };
            if group.end < group.start {
                return Err(OpenError::Invalid {
                    column: Column::Groups,
                    row: u64::from(row),
                    what: "a range that ends before it starts",
                });
            }
            if group.end > tokens {
                return Err(OpenError::RangePastEnd {
                    column: Column::Groups,
                    row,
                    end: group.end,
                    tokens,
                });
            }
            if matches!(last, Some(prev) if !in_order(prev, group)) {
                return Err(OpenError::Invalid {
                    column: Column::Groups,
                    row: u64::from(row),
                    what: "a group before one it follows: groups are sorted by start, outer first",
                });
            }
            last = Some(group);
        }

        // Only a sorted, in-bounds group column can identify the expected fragment bits.
        crate::form::check_delimiters(words, groups).map_err(|(token, what)| OpenError::Invalid {
            column: Column::Words, row: u64::from(token), what,
        })?;
        crate::form::check_groups(words, groups).map_err(|(row, what)| OpenError::Invalid {
            column: Column::Groups, row: u64::from(row), what,
        })?;

        Ok(Tokens {
            padded,
            len: tokens,
            lexeme_of,
            ctxs,
            origin_values,
            origin_tags,
            joined,
            lexeme_ends,
            lexeme_bytes,
            nodes,
            groups,
            offset: 0,
        })
    }

    /// How many tokens the view has.
    pub fn len(self) -> usize {
        at(self.len)
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    /// Every token of the view, as a range of it.
    pub fn all(self) -> TokenRange {
        TokenRange::new(0, self.len)
    }

    /// Where the view starts in its record: token `i` of the view is token `offset + i` there.
    pub fn offset(self) -> u32 {
        self.offset
    }

    /// The tokens of `range`, a range of this view, as a view of their own sharing the
    /// record's tables: a nested call's input in its parent's tokens (D122 rule 4).
    /// Returns the rejected range if inverted or outside this view.
    pub fn slice(self, range: TokenRange) -> Result<Tokens<'a>, TokenRange> {
        let (start, end) = self.bounds(range)?;
        Ok(Tokens {
            padded: self.padded.get(start..).ok_or(range)?,
            len: range.end - range.start,
            lexeme_of: self.lexeme_of.get(start..end).ok_or(range)?,
            ctxs: self.ctxs.get(start..end).ok_or(range)?,
            origin_values: self.origin_values.get(start..end).ok_or(range)?,
            origin_tags: self.origin_tags.get(start..end).ok_or(range)?,
            offset: self.offset + range.start,
            ..self
        })
    }

    /// The parser's words of `range`, one per token, with no pad: what
    /// `parser::Input::extend_from_words` appends, or compares.
    /// Returns the rejected range if inverted or outside this view.
    pub fn words(self, range: TokenRange) -> Result<&'a [u32], TokenRange> {
        let (start, end) = self.bounds(range)?;
        self.padded.get(start..end).ok_or(range)
    }

    /// The whole view as the parser's input, with no copy: `Some` when the view ends where its
    /// record does, whose words are followed by the pad `parser::Tokens::new` asks for. Every
    /// fragment start is counted; a view that starts inside a group takes
    /// `without_first_fragment`, an expansion's output `ignoring_fragments`. For a view that
    /// ends before its record, [`Tokens::copy_words_into`].
    pub fn parser_tokens(self) -> Option<parser::Tokens<'a>> {
        match self.padded.len() == self.len() + PAD {
            true => Some(parser::Tokens::new(self.padded, true)),
            false => None,
        }
    }

    /// Appends the view's words to `input`: one copy of 4 bytes a token, nothing converted or
    /// lexed. The parser reads a window that ends before its record only from its own buffer,
    /// which must end in the pad.
    pub fn copy_words_into(self, input: &mut parser::Input) -> Result<(), parser::WordRefused> {
        let Ok(words) = self.words(self.all()) else {
            unreachable!("every view retains its words and the record's padded suffix");
        };
        input.extend_from_words(words)
    }

    /// The parser's word of token `i`, or EOF past the view, even for an interior slice.
    pub fn word(self, i: usize) -> u32 {
        self.padded.get(..self.len()).and_then(|words| words.get(i))
            .copied().unwrap_or(parser::Tokens::EOF_WORD)
    }

    /// The kind of token `i`, or EOF past the view.
    pub fn kind(self, i: usize) -> SyntaxKind {
        parser::word_kind(self.word(i))
    }

    /// Whether token `i` is written right against the next token. False past the view.
    pub fn is_joined(self, i: usize) -> bool {
        if i >= self.len() {
            return false;
        }
        let bit = at(self.offset) + i;
        matches!(self.joined.get(bit / 64), Some(&word) if word >> (bit % 64) & 1 == 1)
    }

    /// The lexeme of token `i`; `None` for fixed text or a position past the view.
    pub fn lexeme_of(self, i: usize) -> Option<Lexeme> {
        match *self.lexeme_of.get(i)? {
            NO_LEXEME => None,
            k => Some(Lexeme(k)),
        }
    }

    /// How many distinct lexemes the record holds.
    pub fn lexeme_count(self) -> usize {
        self.lexeme_ends.len()
    }

    /// The text of `lexeme`, empty if the index belongs outside this record.
    pub fn lexeme_text(self, lexeme: Lexeme) -> &'a str {
        // open checked every end for ordering, bounds and UTF-8 alignment.
        lexeme_span(self.lexeme_ends, at(lexeme.0))
            .and_then(|span| self.lexeme_bytes.get(span))
            .unwrap_or("")
    }

    /// The lexeme bytes of token `i`: its text as a lexer reads it from source (an identifier
    /// with its `r#`, a lifetime with its `'`, a literal whole); `None` for a kind whose text
    /// is fixed.
    pub fn lexeme(self, i: usize) -> Option<&'a str> {
        self.lexeme_of(i).map(|lexeme| self.lexeme_text(lexeme))
    }

    /// The text of token `i`: its lexeme, its kind's fixed text, or empty at EOF.
    pub fn text(self, i: usize) -> &'a str {
        if i >= self.len() {
            return "";
        }
        match self.lexeme(i).or_else(|| self.kind(i).fixed_text()) {
            Some(text) => text,
            None => unreachable!("open validated each token's lexeme or fixed text"),
        }
    }

    /// The hygiene context of token `i`.
    pub fn ctx(self, i: usize) -> Ctx {
        match self.ctxs.get(i) {
            Some(&raw) => Ctx::from_raw(raw),
            None => panic!("context requires a token inside the view"),
        }
    }

    /// The node `ctx` names; `None` for a root or a node outside this table.
    pub fn node(self, ctx: Ctx) -> Option<CtxNode> {
        self.nodes.get(at(ctx.node()?)).map(|row| row.node())
    }

    /// The record's context table, in order.
    pub fn nodes(self) -> impl Iterator<Item = CtxNode> + 'a {
        self.nodes.iter().map(|row| row.node())
    }

    /// The innermost mark of token `i`: `None` for a token no expansion made, which resolves
    /// where the reader places the record. A path is resolved by its first segment's.
    pub fn mark(self, i: usize) -> Option<Mark> {
        self.node(Ctx::from_raw(*self.ctxs.get(i)?)).map(|node| node.mark)
    }

    /// The edition token `i` is read in: its root's, or its innermost mark's.
    pub fn edition(self, i: usize) -> Edition {
        match self.ctx(i).edition(self.nodes) {
            Some(edition) => edition,
            None => unreachable!("open validated every token context"),
        }
    }

    /// Where token `i` came from.
    pub fn origin(self, i: usize) -> Origin {
        let Some((&tag, &value)) = self.origin_tags.get(i).zip(self.origin_values.get(i)) else {
            panic!("origin requires a token inside the view");
        };
        match Origin::from_parts(tag, value) {
            Some(origin) => origin,
            None => unreachable!("open validated every origin"),
        }
    }

    /// The invisible groups wholly inside the view, as ranges of it, outer first.
    pub fn groups(self) -> impl Iterator<Item = TokenRange> + 'a {
        let base = self.offset();
        let end = base + self.len;
        let first = self.groups.partition_point(|group| group.start < base);
        self.groups.iter().skip(first)
            .take_while(move |group| group.start <= end)
            .filter(move |group| group.end <= end)
            .map(move |group| {
                TokenRange::new(group.start - base, group.end - base)
            })
    }

    /// The digest of the tokens of `range`: the one digest of expansion-made things (D122 rule
    /// 6), equal for equal tokens wherever they are and however their record numbers its
    /// lexemes and contexts.
    ///
    /// Hashed, in domain [`DIGEST_DOMAIN`]: the token count as a little-endian u64; then per
    /// token in order: its parser word as 4 little-endian bytes (kind, contextual kind, edition,
    /// the parser's joint, fragment and extension bits), its text ([`Tokens::text`]) as a
    /// length-prefixed part, one byte for `joined` (0 for the range's last token, whose next
    /// token is not in the range), then its context's chain of marks innermost first (per
    /// mark: 1, the mark of: 0 for this expansion or 1 and its key, transparency byte, edition
    /// byte, local_inner byte, crate key, 0 or 1 and the module key) ended by 0 and the root's edition byte;
    /// then per invisible group wholly inside the range, outer first, 1 and its start and end
    /// relative to the range as little-endian u32s, ended by 0. Not hashed: lexeme or context
    /// numbers, the range's offset, origins (where a token came from is not what it is).
    ///
    /// Panics if `range` is inverted or outside this view.
    pub fn digest(self, range: TokenRange) -> ContentId {
        let Ok(inside) = self.slice(range) else {
            panic!("digest requires a range inside the view");
        };
        let mut h = Hasher::new(DIGEST_DOMAIN);
        h.update(&u64::from(inside.len).to_le_bytes());
        for i in 0..inside.len() {
            h.update(&inside.word(i).to_le_bytes());
            h.part(inside.text(i).as_bytes());
            h.update(&[u8::from(i + 1 < inside.len() && inside.is_joined(i))]);
            let mut ctx = inside.ctx(i);
            while let Some(node) = self.node(ctx) {
                h.update(&[1]);
                hash_mark(&mut h, node.mark);
                ctx = node.parent;
            }
            // Every chain ends at a root, encoded as its edition byte.
            let [edition, ..] = ctx.raw().to_le_bytes();
            h.update(&[0, edition]);
        }
        for group in inside.groups() {
            h.update(&[1]);
            h.update(&group.start.to_le_bytes());
            h.update(&group.end.to_le_bytes());
        }
        h.update(&[0]);
        h.finish()
    }

    /// The tokens of `range` as text for a person: a diagnostic, `blaze explain`. NOTHING may
    /// lex this output: it is no source, and a reader of an expansion reads its tokens (D122
    /// rule 7). A space goes between two tokens unless the first is joined to the second, and
    /// always between an integer and a `.` after it, so `999` `.` `try_into` reads as no float
    /// to a person either: `999 .try_into()` when the `.` is joined, `999 . try_into()` when not.
    pub fn shown(self, range: TokenRange, out: &mut impl fmt::Write) -> fmt::Result {
        if !self.all().contains(range) {
            return Err(fmt::Error);
        }
        let (start, end) = (at(range.start), at(range.end));
        for i in start..end {
            if i > start {
                let before = i - 1;
                let integer_dot = self.kind(before) == SyntaxKind::INT_NUMBER
                    && self.kind(i) == SyntaxKind::DOT;
                if !self.is_joined(before) || integer_dot {
                    out.write_char(' ')?;
                }
            }
            out.write_str(self.text(i))?;
        }
        Ok(())
    }

    fn bounds(self, range: TokenRange) -> Result<(usize, usize), TokenRange> {
        if !self.all().contains(range) {
            return Err(range);
        }
        Ok((at(range.start), at(range.end)))
    }
}

fn hash_mark(h: &mut Hasher, mark: Mark) {
    match mark.of {
        MarkOf::This => h.update(&[0]),
        MarkOf::Outer(key) => h.update(&[1]).id(&key),
    };
    h.update(&[mark.transparency.byte(), mark.edition.byte(), u8::from(mark.local_inner)]);
    h.id(&mark.site.krate.0);
    match mark.site.module {
        None => h.update(&[0]),
        Some(module) => h.update(&[1]).id(&module.0),
    };
}
