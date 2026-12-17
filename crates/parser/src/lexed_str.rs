//! Lexing `&str` into a sequence of Rust tokens.
//!
//! Note that strictly speaking the parser in this crate is not required to work
//! on tokens which originated from text. Macros, eg, can synthesize tokens out
//! of thin air. So, ideally, lexer should be an orthogonal crate. It is however
//! convenient to include a text-based lexer here!
//!
//! Note that these tokens, unlike the tokens we feed into the parser, do
//! include info about comments and whitespace.

// Match the x86 and arm module gates in classify.rs. Scalar builds have no unsafe code.
#[cfg_attr(
    any(
        all(target_arch = "x86_64", any(test, target_feature = "sse2")),
        all(target_arch = "aarch64", any(test, target_feature = "neon"))
    ),
    expect(unsafe_code, reason = "feature-gated SIMD calls and unaligned loads of full chunks")
)]
mod classify;
#[cfg(test)]
mod differential;
mod members;
// Keep this scanner in sync with blaze-lex's opaque module.
mod opaque;
mod scan;

/// The outline lexer's planted bugs, for the tests' controls.
#[cfg(test)]
pub(crate) use scan::plant;

use core::ops;

use crate::scratch::{self, Lent};

use crate::line_break::has_bare_cr;
use crate::unescape::{
    EscapeError, Mode, unescape_byte, unescape_byte_str, unescape_c_str, unescape_char,
    unescape_str,
};

use crate::{
    Edition, Message,
    SyntaxKind::{self, *},
    T,
};

/// The tokens of a text, the last an `EOF` of no length.
///
/// A token is one `u32`: its kind in the low `KIND_BITS` bits and its length in bytes in the
/// rest. A length of `LONG` (4 MiB) or more, a huge string literal or comment, is written as
/// `LONG` and kept in `long`, a side table sorted by token. Starts are arithmetic, as in the
/// flat syntax tree: `checkpoints` holds the start of every `CHECKPOINT`th token, and a start
/// is its checkpoint plus the lengths of the tokens between. So a token costs 4 bytes and a
/// sixteenth of a checkpoint's 4, 4.25 bytes, against the 6 of a kind (`u16`) and a start
/// (`u32`) each; finding a start reads at most 15 lengths, and walking the tokens in order
/// (`to_input`, `intersperse_trivia`) keeps a running offset instead.
///
/// Both columns are the worker's `u32` scratch (`scratch::lend_u32s`), back on the shelf of
/// the thread that drops the `LexedStr`, so a warm lex allocates nothing. A shelf holds
/// `scratch::DEPTH` buffers: more than four `LexedStr`s alive at once on a thread allocate
/// the extra columns.
pub struct LexedStr<'a> {
    text: &'a str,
    // Fields drop in declaration order: `checkpoints`, lent after `tokens`, goes back first,
    // so the next lex takes each buffer back for the same column.
    checkpoints: Lent<Vec<u32>>,
    tokens: Lent<Vec<Token>>,
    /// With [`LexedStr::new_hashed`], the [`blaze_phf::name_hash`] of each token
    /// [`LexedStr::has_name_hash`] is true of, in order: the worker's `u64` scratch.
    names: Option<Lent<Vec<u64>>>,
    long: Vec<(usize, usize)>,
    error: Vec<LexError>,
}

/// A packed token: kind and length.
type Token = u32;

const _: () = assert!(size_of::<Token>() == 4, "a token is 4 bytes (docs/plan/design/bottom.md section 13)");

const KIND_BITS: u32 = 10;
const KIND_MASK: u32 = (1 << KIND_BITS) - 1;
const LONG: u32 = (1 << (32 - KIND_BITS)) - 1;
const CHECKPOINT: usize = 16;
const _: () = assert!(SyntaxKind::__LAST.bits() <= KIND_MASK, "a kind fits in KIND_BITS");

/// Source lengths are checked before lexing. The low word encodes either
/// a checkpoint or an inline token length.
#[inline]
fn offset(value: usize) -> u32 {
    #[cfg(target_pointer_width = "16")]
    {
        let [a, b] = value.to_le_bytes();
        u32::from_le_bytes([a, b, 0, 0])
    }
    #[cfg(not(target_pointer_width = "16"))]
    {
        let [a, b, c, d, ..] = value.to_le_bytes();
        u32::from_le_bytes([a, b, c, d])
    }
}

/// The messages are mostly fixed text: only an unterminated literal's, an unknown prefix's and
/// a bad raw name's are formatted, so a valid token allocates nothing.
struct LexError {
    msg: Message,
    token: usize,
}

impl<'a> LexedStr<'a> {
    /// The byte-class kernel this build lexes with, chosen by `target_feature` when the crate
    /// is built: `avx512vbmi`, `avx2`, `sse2`, `neon` or `scalar`.
    pub const KERNEL: &'static str = classify::KERNEL;

    pub fn new(edition: Edition, text: &'a str) -> LexedStr<'a> {
        Self::lex::<true>(edition, text)
    }

    /// [`LexedStr::new`] that also hashes each identifier's name for the interner while the
    /// scan has its bytes in a register ([`LexedStr::name_hashes`]): for a caller that interns
    /// every identifier it lexes (`syntax_bridge`'s text to token trees), which then hands
    /// each hash to `intern::Symbol::intern_hashed` and never hashes the name again. The
    /// tokens are [`LexedStr::new`]'s.
    pub fn new_hashed(edition: Edition, text: &'a str) -> LexedStr<'a> {
        Self::lex_with::<true, true, false>(edition, text)
    }

    /// The tokens of an item's text for an outline ([`crate::TopEntryPoint::parse_outline`]):
    /// [`LexedStr::new`]'s, but each `fn` body of the item, or of an `impl`'s or `trait`'s
    /// member, is ONE token of kind [`SyntaxKind::LAZY_BODY`] over its `{ .. }`, when the
    /// outline would leave it unparsed (`members`, `scan::body_len`); no token of the body is
    /// lexed. The parser takes that token as the lazy `BLOCK_EXPR` it would have made of the
    /// body's tokens, so the outline's steps are those of [`LexedStr::new`]'s tokens, the body
    /// one input token instead of many. A body the outline would parse (a refusal of
    /// [`crate::lazy_block_len`]), or that this cannot read for certain, is lexed as before.
    /// A `fn` nested in a body is inside the body's token; one in a `mod`, a block or a macro
    /// call is lexed as before (the parser's outline still skips it, from its tokens).
    pub fn new_outline(edition: Edition, text: &'a str) -> LexedStr<'a> {
        Self::lex_with::<true, false, true>(edition, text)
    }

    /// Whether a token of `kind` has a hash in [`LexedStr::name_hashes`]: the kinds the lexer
    /// gives an identifier, `IDENT`, `_` and the strict and reserved keywords. A raw
    /// identifier's is of its name without `r#`.
    #[inline]
    pub fn has_name_hash(kind: SyntaxKind) -> bool {
        kind == IDENT || kind == UNDERSCORE || crate::syntax_kind::keywords::is_strict_kind(kind)
    }

    /// The [`blaze_phf::name_hash`] of each token [`LexedStr::has_name_hash`] is true of, in
    /// token order; empty unless lexed by [`LexedStr::new_hashed`].
    pub fn name_hashes(&self) -> &[u64] {
        self.names.as_deref().map_or(&[], Vec::as_slice)
    }

    /// Whether the fast path and `rustc_lexer` alone lex `text` alike: kinds, lengths,
    /// checkpoints, long tokens and errors (`fast_and_rustc_lexer_lex_alike`), for the fuzz
    /// target `syntax_parse`.
    #[cfg(feature = "fuzz")]
    pub fn lexes_alike(edition: Edition, text: &'a str) -> bool {
        let (fast, slow) = (Self::lex::<true>(edition, text), Self::lex::<false>(edition, text));
        *fast.tokens == *slow.tokens
            && *fast.checkpoints == *slow.checkpoints
            && *fast.long == *slow.long
            && fast.errors().eq(slow.errors())
    }

    /// With `FAST`, the tokens [`scan`] decides from the byte classes ([`classify`]) are lexed
    /// there and the rest by `rustc_lexer`; without, all by `rustc_lexer`. Both give the same
    /// tokens (`fast_and_rustc_lexer_lex_alike`, `every_file_of_the_corpus_lexes_alike`).
    fn lex<const FAST: bool>(edition: Edition, text: &'a str) -> LexedStr<'a> {
        Self::lex_with::<FAST, false, false>(edition, text)
    }

    /// [`LexedStr::lex`], with `HASH` each identifier's name hashed too, and with `OUTLINE`
    /// each `fn` body it may leave one token ([`LexedStr::new_outline`]; the byte classes find
    /// the body's end, so `OUTLINE` needs `FAST`).
    fn lex_with<const FAST: bool, const HASH: bool, const OUTLINE: bool>(
        edition: Edition,
        text: &'a str,
    ) -> LexedStr<'a> {
        const { assert!(FAST || !OUTLINE, "an outline lex reads the byte classes") };
        #[cfg(feature = "trace")]
        let _p = blaze_trace::info_span!(target: "blaze", "LexedStr::new").entered();
        if !source_len_fits(text.len()) {
            // The source end cannot fit in rustc_lexer offsets or checkpoints.
            // Preserve the full text in one long error token without preallocating columns.
            let mut conv = Converter::new(edition, "");
            conv.res.text = text;
            conv.error("Source exceeds the 32-bit lexer offset limit");
            conv.push(ERROR, text.len());
            return conv.finalize_with_eof();
        }
        let mut conv = Converter::new(edition, text);
        if HASH {
            let mut names = scratch::lend_u64s();
            // About one token in three is an identifier.
            names.reserve(text.len() / 9);
            conv.res.names = Some(names);
        }
        let (shebang_end, content_start) = script_prefix(text);
        if shebang_end != 0 {
            conv.push(SHEBANG, shebang_end);
        }
        if content_start > shebang_end {
            conv.push(FRONTMATTER, content_start - shebang_end);
        }

        if FAST {
            // Stack-allocated L1-resident 4-block (256 B) streaming ring: zero heap allocation
            // and zero L2/DRAM whole-file classification round-trip.
            let mut classes = classify::Classes::new(text.as_bytes(), conv.cr);
            conv.lex_rest::<HASH, OUTLINE>(Some(&mut classes));
        } else {
            conv.lex_rest::<HASH, false>(None);
        }
        conv.finalize_with_eof()
    }

    pub fn single_token(edition: Edition, text: &'a str) -> Option<(SyntaxKind, Option<String>)> {
        if text.is_empty() || !source_len_fits(text.len()) || legacy_c_prefix(edition, text).is_some() {
            return None;
        }

        let mut conv = Converter::new(edition, text);
        if !conv.try_lex_opaque() {
            let token = rustc_lexer::tokenize(text, rustc_lexer::FrontmatterAllowed::No).next()?;
            if crate::wide(token.len) != text.len() {
                return None;
            }
            conv.extend_token(&token.kind, text);
        }
        // Splitting a raw lifetime or guarded prefix leaves text.
        if conv.res.tokens.len() != 1 || conv.offset != text.len() {
            return None;
        }
        Some((conv.res.raw_kind(0), conv.res.error.pop().map(|it| it.msg.into_owned())))
    }

    pub fn as_str(&self) -> &str {
        self.text
    }

    pub fn len(&self) -> usize {
        self.tokens.len() - 1
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn kind(&self, i: usize) -> SyntaxKind {
        if i < self.len() { self.raw_kind(i) } else { EOF }
    }

    pub fn text(&self, i: usize) -> &str {
        self.range_text(i..i.saturating_add(1))
    }

    pub fn range_text(&self, r: ops::Range<usize>) -> &str {
        if r.start >= r.end || r.end > self.len() {
            return "";
        }
        let lo = self.text_start(r.start);
        let hi = lo + (r.start..r.end).map(|i| self.raw_len(i)).sum::<usize>();
        self.text.get(lo..hi).unwrap_or("")
    }

    // Naming is hard.
    pub fn text_range(&self, i: usize) -> ops::Range<usize> {
        let lo = self.text_start(i);
        lo..lo + self.text_len(i)
    }
    pub fn text_start(&self, i: usize) -> usize {
        if i >= self.len() {
            return self.text.len();
        }
        let checkpoint = i / CHECKPOINT;
        let from = checkpoint * CHECKPOINT;
        crate::wide(self.checkpoints[checkpoint]) + (from..i).map(|i| self.raw_len(i)).sum::<usize>()
    }
    pub fn text_len(&self, i: usize) -> usize {
        if i < self.len() { self.raw_len(i) } else { 0 }
    }

    /// The length of token `i`, for walks that keep their own offset.
    #[inline]
    pub(crate) fn token_len(&self, i: usize) -> usize {
        self.text_len(i)
    }

    /// Each token's kind and length, but the closing `EOF`, in order: one pass over the
    /// token column, for walks that keep their own offset, with no index checked a token.
    #[inline]
    pub(crate) fn kinds_and_lens(&self) -> impl Iterator<Item = (SyntaxKind, usize)> + '_ {
        self.tokens[..self.len()].iter().enumerate().map(|(i, &word)| {
            let len = word >> KIND_BITS;
            let len = if len < LONG { crate::wide(len) } else { self.raw_len(i) };
            (SyntaxKind::from(crate::low_u16(word & KIND_MASK)), len)
        })
    }

    #[inline]
    fn raw_kind(&self, i: usize) -> SyntaxKind {
        SyntaxKind::from(crate::low_u16(self.tokens[i] & KIND_MASK))
    }

    #[inline]
    fn raw_len(&self, i: usize) -> usize {
        let len = self.tokens[i] >> KIND_BITS;
        if len < LONG {
            return crate::wide(len);
        }
        // Both packers append the side entry whenever they emit LONG. A missing
        // entry is an internal representation error, independent of token spelling.
        let Ok(at) = self.long.binary_search_by_key(&i, |&(token, _)| token) else {
            panic!("a long token's length is in the side table");
        };
        self.long[at].1
    }

    pub fn error(&self, i: usize) -> Option<&str> {
        let Ok(err) = self.error.binary_search_by_key(&i, |i| i.token) else {
            return None;
        };
        Some(&*self.error.get(err)?.msg)
    }

    pub fn errors(&self) -> impl Iterator<Item = (usize, &str)> + '_ {
        self.error.iter().map(|it| (it.token, &*it.msg))
    }

    fn push(&mut self, kind: SyntaxKind, start: usize, len: usize) {
        if let Some(names) = self.names.as_deref_mut().filter(|_| LexedStr::has_name_hash(kind)) {
            // An identifier `scan::simple` did not lex: raw, non-ASCII, or split by an edition.
            let text = &self.text[start..start + len];
            let name = text.strip_prefix("r#").unwrap_or(text);
            names.push(blaze_phf::name_hash(name.as_bytes()));
        }
        let at = self.tokens.len();
        if at % CHECKPOINT == 0 {
            // lex_with bounds the source. An oversized error has only checkpoint zero.
            self.checkpoints.push(offset(start));
        }
        let kind = kind.bits();
        if len < crate::wide(LONG) {
            self.tokens.push(kind | (offset(len) << KIND_BITS));
        } else {
            self.tokens.push(kind | (LONG << KIND_BITS));
            self.long.push((at, len));
        }
    }
}

fn source_len_fits(len: usize) -> bool {
    len <= crate::wide(u32::MAX)
}

/// The full lexer and the structural scan start Rust tokens at the same offset.
/// On an invalid fence only the shebang is opaque, leaving the fence for recovery.
pub(crate) fn script_prefix(text: &str) -> (usize, usize) {
    match crate::frontmatter::ScriptSource::parse_prefix(text) {
        Ok(script) => (script.shebang_span().map_or(0, |s| s.end), script.content_span().start),
        Err(()) => {
            let end = rustc_lexer::strip_shebang(text).unwrap_or(0);
            (end, end)
        }
    }
}

/// Before 2021 only the identifier belongs to this token. Looking for a raw terminator
/// before splitting would rescan the remaining file at every unterminated prefix.
fn legacy_c_prefix(edition: Edition, text: &str) -> Option<usize> {
    if edition.at_least_2021() {
        return None;
    }
    if text.starts_with("c\"") {
        Some(1)
    } else if text.starts_with("cr\"") || text.starts_with("cr#") {
        Some(2)
    } else {
        None
    }
}

fn opaque_literal(edition: Edition, text: &str) -> Option<opaque::Literal> {
    if !edition.at_least_2021() {
        return None;
    }
    opaque::scan(text, edition.at_least_2024(), |rest| {
        let mut cursor = rustc_lexer::Cursor::new(rest, rustc_lexer::FrontmatterAllowed::No);
        cursor.advance_token();
        rest.len() - cursor.as_str().len()
    })
}

struct Converter<'a> {
    res: LexedStr<'a>,
    offset: usize,
    edition: Edition,
    /// Whether the text holds a CR at all: its one scan ([`crate::line_break::has_cr`]), so a
    /// token of a text with none asks no bare-CR question ([`Converter::bare_cr`]).
    cr: bool,
}

impl<'a> Converter<'a> {
    fn new(edition: Edition, text: &'a str) -> Self {
        let mut tokens = scratch::lend_u32s();
        tokens.reserve(text.len() / 3);
        let mut checkpoints = scratch::lend_u32s();
        checkpoints.reserve(text.len() / 3 / CHECKPOINT + 1);
        Self {
            res: LexedStr {
                text,
                checkpoints,
                tokens,
                names: None,
                // alloc: none until a token is 4 MiB or longer.
                long: Vec::new(),
                // alloc: none until the first error.
                error: Vec::new(),
            },
            offset: 0,
            edition,
            cr: crate::line_break::has_cr(text.as_bytes()),
        }
    }

    /// Lexes the rest of the text: with classes, the simple tokens a block at a time
    /// ([`scan::simple`]), each special one by [`scan::special`], and what neither decides by
    /// `rustc_lexer`; without, all by `rustc_lexer`. Lexes from scratch at every token
    /// `rustc_lexer` lexes, because some of its tokens are split as rustc splits them in older
    /// editions: `GuardedStrPrefix` before 2024, a C string and a raw lifetime before 2021.
    ///
    /// With `OUTLINE` ([`LexedStr::new_outline`]) [`scan::simple`] stops at each `{`, and the
    /// member machine ([`members::Members`]), having read every token before it, says whether
    /// it opens a `fn` body; when it does and [`scan::body_len`] finds the body's end, the body
    /// is one [`SyntaxKind::LAZY_BODY`] token.
    fn lex_rest<const HASH: bool, const OUTLINE: bool>(
        &mut self,
        mut classes: Option<&mut classify::Classes<'_>>,
    ) {
        let text = self.res.text;
        let mut members = members::Members::new(self.edition);
        while self.offset < text.len() {
            if let Some(classes) = classes.as_deref_mut() {
                if OUTLINE && text.as_bytes()[self.offset] == b'{' {
                    members.read(&self.res);
                    #[cfg(test)]
                    let skip = !scan::plant::on(scan::plant::Plant::SkipOff);
                    #[cfg(not(test))]
                    let skip = true;
                    let body = (skip && members.at_body())
                        .then(|| scan::body_len(text, self.offset, classes));
                    match body {
                        Some(Some(len)) => self.push(LAZY_BODY, len),
                        Some(None) | None => self.push(T!['{'], 1),
                    }
                    continue;
                }
                if classify::is_simple_first(text.as_bytes()[self.offset]) {
                    self.offset = scan::simple::<HASH, OUTLINE>(
                        &mut self.res,
                        classes,
                        self.edition,
                        self.offset,
                    );
                    if self.offset == text.len() {
                        break;
                    }
                    if OUTLINE && text.as_bytes()[self.offset] == b'{' {
                        continue;
                    }
                }
                if let Some((kind, len)) = scan::special(text, self.offset, classes) {
                    self.push(kind, len);
                    continue;
                }
            }
            let rest = &text[self.offset..];
            if let Some(len) = legacy_c_prefix(self.edition, rest) {
                self.push(IDENT, len);
                continue;
            }
            if self.try_lex_opaque() {
                continue;
            }
            let token = rustc_lexer::tokenize(rest, rustc_lexer::FrontmatterAllowed::No).next();
            match token {
                Some(token) if token.len > 0 && rest.is_char_boundary(crate::wide(token.len)) => {
                    self.extend_token(&token.kind, &rest[..crate::wide(token.len)]);
                }
                Some(_) | None => {
                    self.error("Lexer did not advance to a valid character boundary");
                    self.push(ERROR, rest.len());
                }
            }
        }
    }

    fn try_lex_opaque(&mut self) -> bool {
        use opaque::{Error, Kind};

        let Some(literal) = opaque_literal(self.edition, &self.res.text[self.offset..]) else {
            return false;
        };
        let kind = match literal.kind {
            Kind::Interpolated => F_STRING,
            Kind::Regex => REGEX_STRING,
        };
        match literal.error {
            Some(Error::Unterminated) => self.error(match literal.kind {
                Kind::Interpolated => "Missing trailing `\"` symbol to terminate the interpolated string literal",
                Kind::Regex => "Missing trailing `\"` symbol to terminate the regex string literal",
            }),
            Some(Error::TooManyHashes) => self.error("Invalid raw string literal"),
            Some(Error::DepthLimit) => self.error("Interpolated string nesting limit exceeded"),
            Some(Error::NoProgress) => self.error("Lexer made no progress in interpolated string"),
            None if self.bare_cr(literal.len) => self.error(match literal.kind {
                Kind::Interpolated => err_to_msg(&EscapeError::BareCarriageReturn, Mode::Str),
                Kind::Regex => err_to_msg(&EscapeError::BareCarriageReturnInRawString, Mode::RawStr),
            }),
            None => {}
        }
        self.push(kind, literal.len);
        true
    }

    fn finalize_with_eof(mut self) -> LexedStr<'a> {
        self.res.push(EOF, self.offset, 0);
        self.res
    }

    fn push(&mut self, kind: SyntaxKind, len: usize) {
        self.res.push(kind, self.offset, len);
        self.offset += len;
    }

    /// An error of the token pushed next.
    fn error(&mut self, msg: impl Into<Message>) {
        let msg = msg.into();
        if !msg.is_empty() {
            self.res.error.push(LexError { msg, token: self.res.tokens.len() });
        }
    }

    /// Whether the `len` bytes from the offset hold a bare CR (crate::line_break).
    fn bare_cr(&self, len: usize) -> bool {
        self.cr && has_bare_cr(self.res.text.as_bytes(), self.offset..self.offset + len)
    }

    fn comment_kind(doc_style: Option<rustc_lexer::DocStyle>) -> SyntaxKind {
        match doc_style {
            Some(rustc_lexer::DocStyle::Outer) => OUTER_DOC_COMMENT,
            Some(rustc_lexer::DocStyle::Inner) => INNER_DOC_COMMENT,
            None => COMMENT,
        }
    }

    /// `token_text` is the converter's text from its offset on, so a token's start is
    /// `self.offset` in `self.res.text`.
    fn extend_token(&mut self, kind: &rustc_lexer::TokenKind, mut token_text: &str) {
        debug_assert_eq!(token_text.as_ptr(), self.res.text[self.offset..].as_ptr());
        // A note on an intended tradeoff:
        // We drop some useful information here (see patterns with double dots `..`)
        // Storing that info in `SyntaxKind` is not possible due to its layout requirements of
        // being `u16` that come from `syntax_tree::SyntaxKind`.
        let syntax_kind = {
            match kind {
                rustc_lexer::TokenKind::LineComment { doc_style } => {
                    if doc_style.is_some() && self.bare_cr(token_text.len()) {
                        self.error("bare CR not allowed in doc-comment");
                    }
                    Self::comment_kind(*doc_style)
                }
                rustc_lexer::TokenKind::BlockComment { doc_style, terminated } => {
                    if !terminated {
                        self.error("Missing trailing `*/` symbols to terminate the block comment");
                    } else if doc_style.is_some() && self.bare_cr(token_text.len()) {
                        self.error("bare CR not allowed in block doc-comment");
                    }
                    Self::comment_kind(*doc_style)
                }

                // The file's frontmatter is crate::frontmatter's, which reads a CR LF break as
                // the language does; rustc_lexer's flags would call the CR an infostring
                // (crate::line_break).
                rustc_lexer::TokenKind::Frontmatter { .. } => {
                    self.error("Unexpected frontmatter after the script prefix");
                    ERROR
                }

                rustc_lexer::TokenKind::Whitespace => WHITESPACE,

                rustc_lexer::TokenKind::Ident => {
                    ident_kind(self.res.text, self.offset, token_text.len(), self.edition)
                }
                rustc_lexer::TokenKind::InvalidIdent => {
                    self.error("Ident contains invalid characters");
                    IDENT
                }

                rustc_lexer::TokenKind::RawIdent => {
                    let name = &token_text[2..];
                    if !can_be_raw(name) {
                        // alloc: the error path.
                        self.error(format!("`{name}` cannot be a raw identifier"));
                    }
                    IDENT
                }
                // `k#ident` is the identifier `k` and then `#ident`, as before 2021; from 2021
                // rustc lexes a forced keyword, gated by `forced_keywords`, which this tree has
                // no token for.
                rustc_lexer::TokenKind::ForcedKeywordIdent => {
                    if self.edition.at_least_2021() {
                        self.error("forced keywords are experimental");
                    }
                    token_text = &token_text[..1];
                    IDENT
                }

                rustc_lexer::TokenKind::GuardedStrPrefix if self.edition.at_least_2024() => {
                    // FIXME: rustc does something better for recovery.
                    self.error("Invalid string literal (reserved syntax)");
                    ERROR
                }
                rustc_lexer::TokenKind::GuardedStrPrefix => {
                    // The token is `#"` or `##`, split it into two.
                    token_text = &token_text[1..];
                    POUND
                }

                rustc_lexer::TokenKind::Literal { kind, suffix_start } => {
                    let Some(literal) = token_text.get(..crate::wide(*suffix_start)) else {
                        self.error("Invalid literal suffix boundary");
                        self.push(ERROR, token_text.len());
                        return;
                    };
                    self.extend_literal(token_text.len(), kind, literal);
                    return;
                }

                rustc_lexer::TokenKind::Lifetime { starts_with_number } => {
                    if *starts_with_number {
                        self.error("Lifetime name cannot start with a number");
                    }
                    LIFETIME_IDENT
                }
                rustc_lexer::TokenKind::UnknownPrefixLifetime => {
                    if self.edition.at_least_2021() {
                        // alloc: the error path.
                        self.error(format!("prefix `{token_text}` is unknown"));
                    }
                    LIFETIME_IDENT
                }
                // Before 2021 `'r#a` is `'r`, `#` and `a`.
                rustc_lexer::TokenKind::RawLifetime if !self.edition.at_least_2021() => {
                    token_text = &token_text[..2];
                    LIFETIME_IDENT
                }
                rustc_lexer::TokenKind::RawLifetime => {
                    let end = self.offset + token_text.len();
                    if self.res.text.as_bytes().get(end) == Some(&b'\'') {
                        self.error("character literal may only contain one codepoint");
                    }
                    let name = &token_text[3..];
                    if !can_be_raw(name) {
                        // alloc: the error path.
                        self.error(format!("`{name}` cannot be a raw lifetime"));
                    }
                    LIFETIME_IDENT
                }

                rustc_lexer::TokenKind::Semi => T![;],
                rustc_lexer::TokenKind::Comma => T![,],
                rustc_lexer::TokenKind::Dot => T![.],
                rustc_lexer::TokenKind::OpenParen => T!['('],
                rustc_lexer::TokenKind::CloseParen => T![')'],
                rustc_lexer::TokenKind::OpenBrace => T!['{'],
                rustc_lexer::TokenKind::CloseBrace => T!['}'],
                rustc_lexer::TokenKind::OpenBracket => T!['['],
                rustc_lexer::TokenKind::CloseBracket => T![']'],
                rustc_lexer::TokenKind::At => T![@],
                rustc_lexer::TokenKind::Pound => T![#],
                rustc_lexer::TokenKind::Tilde => T![~],
                rustc_lexer::TokenKind::Question => T![?],
                rustc_lexer::TokenKind::Colon => T![:],
                rustc_lexer::TokenKind::Dollar => T![$],
                rustc_lexer::TokenKind::Eq => T![=],
                rustc_lexer::TokenKind::Bang => T![!],
                rustc_lexer::TokenKind::Lt => T![<],
                rustc_lexer::TokenKind::Gt => T![>],
                rustc_lexer::TokenKind::Minus => T![-],
                rustc_lexer::TokenKind::And => T![&],
                rustc_lexer::TokenKind::Or => T![|],
                rustc_lexer::TokenKind::Plus => T![+],
                rustc_lexer::TokenKind::Star => T![*],
                rustc_lexer::TokenKind::Slash => T![/],
                rustc_lexer::TokenKind::Caret => T![^],
                rustc_lexer::TokenKind::Percent => T![%],
                rustc_lexer::TokenKind::Unknown => ERROR,
                rustc_lexer::TokenKind::UnknownPrefix if token_text == "builtin" => IDENT,
                // The prefix is the identifier it spells, keyword or not, in every edition.
                rustc_lexer::TokenKind::UnknownPrefix => {
                    if self.edition.at_least_2021() {
                        // alloc: the error path.
                        self.error(format!("prefix `{token_text}` is unknown"));
                    }
                    ident_kind(self.res.text, self.offset, token_text.len(), self.edition)
                }
                rustc_lexer::TokenKind::Eof => EOF,
            }
        };

        self.push(syntax_kind, token_text.len());
    }

    /// The suffix may itself be Unicode, so validate only the delimited contents.
    fn raw_errors(&mut self, n_hashes: Option<u8>, literal: &str, mode: Mode) {
        let Some(hashes) = n_hashes else {
            self.error("Invalid raw string literal");
            return;
        };
        if mode == Mode::RawStr {
            if self.bare_cr(literal.len()) {
                self.error(err_to_msg(&EscapeError::BareCarriageReturnInRawString, mode));
            }
            return;
        }
        let delimiter = 1 + usize::from(hashes);
        let end = literal.len().saturating_sub(delimiter);
        let Some(content) = literal.get(2 + delimiter..end) else {
            self.error("Invalid raw string literal");
            return;
        };
        crate::unescape::check_for_errors(content, mode, |_, error| {
            self.error(err_to_msg(&error, mode));
        });
    }

    fn extend_literal(&mut self, len: usize, kind: &rustc_lexer::LiteralKind, literal: &str) {
        let contents = |terminated: bool, start: usize| {
            if terminated { literal.get(start..literal.len().saturating_sub(1)) } else { None }
        };
        let no_end_quote = |this: &mut Self, c: char, kind: &str| {
            // alloc: the error path (an unterminated literal).
            this.error(format!("Missing trailing `{c}` symbol to terminate the {kind} literal"));
        };

        let syntax_kind = match *kind {
            rustc_lexer::LiteralKind::Int { empty_int: true, .. } => {
                self.error("Missing digits after the integer base prefix");
                INT_NUMBER
            }
            // A nondecimal float can have both an empty exponent and an
            // unsupported base. Let the cooker report both in that case.
            rustc_lexer::LiteralKind::Float {
                base: rustc_lexer::Base::Decimal,
                empty_exponent: true,
            } => {
                self.error("Missing digits after the exponent symbol");
                FLOAT_NUMBER
            }
            rustc_lexer::LiteralKind::Int { .. } | rustc_lexer::LiteralKind::Float { .. } => {
                // Tokenization accepts decimal digits even in binary and octal literals.
                // Use the cooker's radix and float diagnostics, excluding the suffix.
                let source = self.res.text;
                let rest = &source[self.offset..];
                let (Ok(bytes), Ok(suffix)) = (u32::try_from(len), u32::try_from(literal.len())) else {
                    self.error("Literal exceeds the 32-bit lexer offset limit");
                    self.push(ERROR, len);
                    return;
                };
                if let Err(error) = crate::cook::cook_lexer_literal(
                    rest, bytes, suffix, *kind, |error| self.error(error.message),
                ) {
                    self.error(error.message);
                }
                if matches!(kind, rustc_lexer::LiteralKind::Int { .. }) {
                    INT_NUMBER
                } else {
                    FLOAT_NUMBER
                }
            }
            rustc_lexer::LiteralKind::Char { terminated } => {
                if let Some(text) = contents(terminated, 1) {
                    if let Err(e) = unescape_char(text) {
                        self.error(err_to_msg(&e, Mode::Char));
                    }
                } else {
                    no_end_quote(self, '\'', "character");
                }
                CHAR
            }
            rustc_lexer::LiteralKind::Byte { terminated } => {
                if let Some(text) = contents(terminated, 2) {
                    if let Err(e) = unescape_byte(text) {
                        self.error(err_to_msg(&e, Mode::Byte));
                    }
                } else {
                    no_end_quote(self, '\'', "byte");
                }
                BYTE
            }
            rustc_lexer::LiteralKind::Str { terminated } => {
                if let Some(text) = contents(terminated, 1) {
                    unescape_str(text, |_, res| {
                        if let Err(e) = res {
                            self.error(err_to_msg(&e, Mode::Str));
                        }
                    });
                } else {
                    no_end_quote(self, '"', "string");
                }
                STRING
            }
            rustc_lexer::LiteralKind::ByteStr { terminated } => {
                if let Some(text) = contents(terminated, 2) {
                    unescape_byte_str(text, |_, res| {
                        if let Err(e) = res {
                            self.error(err_to_msg(&e, Mode::ByteStr));
                        }
                    });
                } else {
                    no_end_quote(self, '"', "byte string");
                }
                BYTE_STRING
            }
            rustc_lexer::LiteralKind::CStr { terminated } => {
                if let Some(text) = contents(terminated, 2) {
                    unescape_c_str(text, |_, res| {
                        if let Err(e) = res {
                            self.error(err_to_msg(&e, Mode::CStr));
                        }
                    });
                } else {
                    no_end_quote(self, '"', "C string")
                }
                C_STRING
            }
            rustc_lexer::LiteralKind::RawStr { n_hashes } => {
                self.raw_errors(n_hashes, literal, Mode::RawStr);
                STRING
            }
            rustc_lexer::LiteralKind::RawByteStr { n_hashes } => {
                self.raw_errors(n_hashes, literal, Mode::RawByteStr);
                BYTE_STRING
            }
            rustc_lexer::LiteralKind::RawCStr { n_hashes } => {
                self.raw_errors(n_hashes, literal, Mode::RawCStr);
                C_STRING
            }
        };

        self.push(syntax_kind, len);
    }
}

/// The kind of the identifier `text[start..start + len]`: `_`, a keyword of `edition`, or
/// `IDENT`. It reads the file's text in place, so the keyword probe can load 8 bytes at once.
#[inline]
fn ident_kind(text: &str, start: usize, len: usize, edition: Edition) -> SyntaxKind {
    let bytes = text.as_bytes();
    if len == 1 && bytes[start] == b'_' {
        UNDERSCORE
    } else {
        SyntaxKind::from_keyword_in(bytes, start, len, edition).unwrap_or(IDENT)
    }
}

/// rustc's `Symbol::can_be_raw`: not `_` and not a path segment keyword.
fn can_be_raw(name: &str) -> bool {
    !matches!(name, "" | "_" | "crate" | "self" | "Self" | "super")
}

fn err_to_msg(error: &EscapeError, mode: Mode) -> &'static str {
    match error {
        EscapeError::ZeroChars => "empty character literal",
        EscapeError::MoreThanOneChar => "character literal may only contain one codepoint",
        EscapeError::LoneSlash => "",
        EscapeError::InvalidEscape if mode == Mode::Byte || mode == Mode::ByteStr => {
            "unknown byte escape"
        }
        EscapeError::InvalidEscape => "unknown character escape",
        // A CR not part of a CR LF (crate::line_break); a CR LF is a line break, no error.
        EscapeError::BareCarriageReturn if mode == Mode::Char || mode == Mode::Byte => {
            "character constant must be escaped: `\\r`"
        }
        EscapeError::BareCarriageReturn => "bare CR not allowed in string, use `\\r` instead",
        EscapeError::BareCarriageReturnInRawString => "bare CR not allowed in raw string",
        EscapeError::EscapeOnlyChar if mode == Mode::Byte => "byte constant must be escaped",
        EscapeError::EscapeOnlyChar => "character constant must be escaped",
        EscapeError::TooShortHexEscape => "numeric character escape is too short",
        EscapeError::InvalidCharInHexEscape => "invalid character in numeric character escape",
        EscapeError::OutOfRangeHexEscape => "out of range hex escape",
        EscapeError::NoBraceInUnicodeEscape => "incorrect unicode escape sequence",
        EscapeError::InvalidCharInUnicodeEscape => "invalid character in unicode escape",
        EscapeError::EmptyUnicodeEscape => "empty unicode escape",
        EscapeError::UnclosedUnicodeEscape => "unterminated unicode escape",
        EscapeError::LeadingUnderscoreUnicodeEscape => "invalid start of unicode escape",
        EscapeError::OverlongUnicodeEscape => "overlong unicode escape",
        EscapeError::LoneSurrogateUnicodeEscape => "invalid unicode character escape",
        EscapeError::OutOfRangeUnicodeEscape => "invalid unicode character escape",
        EscapeError::UnicodeEscapeInByte => "unicode escape in byte string",
        EscapeError::NonAsciiCharInByte if mode == Mode::Byte => {
            "non-ASCII character in byte literal"
        }
        EscapeError::NonAsciiCharInByte if mode == Mode::ByteStr => {
            "non-ASCII character in byte string literal"
        }
        EscapeError::NonAsciiCharInByte => "non-ASCII character in raw byte string literal",
        EscapeError::NulInCStr => "null character in C string literal",
        EscapeError::UnskippedWhitespaceWarning => "",
        EscapeError::MultipleSkippedLinesWarning => "",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_exponent_does_not_hide_an_unsupported_float_base() {
        for (literal, base) in [("0b1e+", "binary"), ("0o7e-f32", "octal"), ("0x1.0e", "hexadecimal")] {
            let unsupported = format!("{base} float literal is not supported");
            for lexed in [
                LexedStr::new(Edition::CURRENT, literal),
                LexedStr::new_outline(Edition::CURRENT, literal),
            ] {
                assert_eq!(lexed.kind(0), FLOAT_NUMBER);
                assert_eq!(lexed.text(0), literal);
                assert_eq!(
                    lexed.errors().collect::<Vec<_>>(),
                    [(0, "expected at least one digit in exponent"), (0, unsupported.as_str())],
                    "{literal}",
                );
            }
        }
    }

    #[test]
    fn raw_fences_at_the_hash_limit_keep_partial_closes_in_the_token() {
        for (prefix, kind) in [("r", STRING), ("br", BYTE_STRING), ("cr", C_STRING)] {
            for count in [255, 256] {
                let fence = "#".repeat(count);
                let partial = format!("{prefix}{fence}\"body\"{}", "#".repeat(count - 1));
                let closed = format!("{partial}more\"{fence}");
                for (literal, invalid) in [(partial.as_str(), true), (closed.as_str(), count > 255)] {
                    let lexed = LexedStr::new(Edition::CURRENT, literal);
                    assert_eq!(lexed.len(), 1);
                    assert_eq!(lexed.kind(0), kind);
                    assert_eq!(lexed.text(0), literal);
                    assert_eq!(lexed.error(0), invalid.then_some("Invalid raw string literal"));
                }
            }
        }
    }

    #[test]
    fn raw_and_numeric_errors_survive_fast_and_outline_lexing() {
        for (literal, kind, message) in [
            ("br#\"é\"#u8", BYTE_STRING, "non-ASCII character in raw byte string literal"),
            ("cr##\"a\0b\"##", C_STRING, "null character in C string literal"),
            ("0b10_2u8", INT_NUMBER, "invalid digit for a base 2 literal"),
            ("0o78usize", INT_NUMBER, "invalid digit for a base 8 literal"),
            ("0x1.0f32", FLOAT_NUMBER, "hexadecimal float literal is not supported"),
            ("0o7e1", FLOAT_NUMBER, "octal float literal is not supported"),
            ("0b1.0", FLOAT_NUMBER, "binary float literal is not supported"),
        ] {
            let edition = Edition::CURRENT;
            assert_eq!(
                LexedStr::single_token(edition, literal),
                Some((kind, Some(message.to_owned()))),
            );
            let source = format!("fn a() {{ {literal}; }} fn b() {{}}");
            for lexed in [LexedStr::new(edition, &source), LexedStr::new_outline(edition, &source)] {
                let Some((index, error)) = lexed.errors().next() else {
                    panic!("expected an invalid literal in {source}");
                };
                assert_eq!(error, message, "{source}");
                assert_eq!(lexed.text(index), literal);
                assert_eq!(lexed.kind(index), kind);
            }
        }
    }

    #[test]
    fn suffixes_and_line_continuation_warnings_do_not_invalidate_literals() {
        for literal in [
            "br#\"a\"#名", "cr\"é\"名", "0b1_0u8", "0o7u32", "0x1e1usize",
            "\"a\\\n\nb\"", "b\"a\\\r\n\r\nb\"", "c\"a\\\n\u{a0}b\"",
        ] {
            let lexed = LexedStr::new(Edition::CURRENT, literal);
            assert_eq!(lexed.len(), 1, "{literal}");
            assert_eq!(lexed.error(0), None, "{literal}");
            assert_eq!(LexedStr::single_token(Edition::CURRENT, literal), Some((lexed.kind(0), None)));
        }
    }

    #[test]
    fn interpolated_comments_and_raw_strings_end_before_the_next_item() {
        for expr in [
            r#"f"{ "{" }""#,
            r##"re#"["}]"#"##,
            r#"re"[}]\""#,
            r#"f"{ b"}" }{ c"{" }{ '}' }""#,
            "1 /* { */",
            "1 /* /* { */ } */",
            "1 /* /* nested */ { */",
            "1 // {\n",
            r##"r#"{"#"##,
            r##"r#"inner " {"#"##,
            r###"br##"inner "# {"##"###,
            r##"cr#"inner " {"#"##,
            r#"r"\""#,
        ] {
            let literal = format!("f\"{{{expr}}}\"");
            assert_eq!(LexedStr::single_token(Edition::CURRENT, &literal), Some((F_STRING, None)));
            let source = format!("{literal} fn next() {{}}");
            let lexed = LexedStr::new(Edition::CURRENT, &source);
            assert_eq!(lexed.kind(0), F_STRING, "{source}");
            assert_eq!(lexed.text(0), literal.as_str(), "{source}");
            assert_eq!(lexed.error(0), None, "{source}");
            assert_eq!(lexed.kind(2), FN_KW, "{source}");
            assert_eq!(lexed.text(4), "next", "{source}");
        }
    }

    #[test]
    fn nested_literals_follow_the_outer_edition() {
        let nested = r#"f"{f"{ "{" }"}""#;
        assert_eq!(LexedStr::single_token(Edition::Edition2018, nested), None);
        assert_eq!(LexedStr::single_token(Edition::Edition2021, nested), Some((F_STRING, None)));
        let regex = r##"f"{re#"["}]"#}""##;
        assert_eq!(LexedStr::single_token(Edition::Edition2021, regex), None);
        assert_eq!(LexedStr::single_token(Edition::Edition2024, regex), Some((F_STRING, None)));
    }

    #[test]
    fn nested_interpolation_limit_is_a_diagnostic() {
        let text = "f\"{".repeat(4096);
        let Some((kind, Some(error))) = LexedStr::single_token(Edition::CURRENT, &text) else {
            panic!("expected one token with a nesting diagnostic");
        };
        assert_eq!(kind, F_STRING);
        assert!(error.contains("nesting limit"));
    }

    #[test]
    fn interpolation_progress_and_source_length_use_byte_offsets() {
        let max = crate::wide(u32::MAX);
        assert!(source_len_fits(max));
        if let Some(oversized) = max.checked_add(1) {
            assert!(!source_len_fits(oversized));
        }
        let text = "f\"{ \t名 /* 🦀 */ }\"";
        assert_eq!(LexedStr::single_token(Edition::Edition2021, text), Some((F_STRING, None)));
    }

    /// Every start, range and text found by arithmetic is the one found by walking the tokens,
    /// across checkpoints and for tokens longer than a packed length holds.
    #[test]
    fn packed_tokens_answer_as_a_walk() {
        let long_string = format!("\"{}\"", "x".repeat(crate::wide(LONG) + 7));
        let long_comment = format!("/*{}*/", "y".repeat(crate::wide(LONG) * 2));
        let mut text = String::new();
        for i in 0..200 {
            text.push_str(&format!("fn f{i}(a: u32) -> u32 {{ a + {i} }} // {i}\n"));
            if i == 37 {
                text.push_str(&long_string);
            }
            if i == 150 {
                text.push_str(&long_comment);
                text.push('\n');
            }
        }
        let lexed = LexedStr::new(Edition::CURRENT, &text);
        assert!(lexed.long.len() == 2, "both long tokens are in the side table");
        let mut start = 0;
        for i in 0..lexed.len() {
            let len = lexed.text_len(i);
            assert_eq!(lexed.text_start(i), start);
            assert_eq!(lexed.text_range(i), start..start + len);
            assert_eq!(lexed.text(i), &text[start..start + len]);
            start += len;
        }
        assert_eq!(start, text.len());
        assert_eq!(lexed.text_start(lexed.len()), text.len());
        assert_eq!(lexed.range_text(0..lexed.len()), text);
        let kinds: Vec<_> = (0..lexed.len()).map(|i| lexed.kind(i)).collect();
        assert!(kinds.contains(&STRING) && kinds.contains(&COMMENT) && kinds.contains(&FN_KW));
        assert_eq!(
            LexedStr::single_token(Edition::CURRENT, &long_string).map(|it| it.0),
            Some(STRING)
        );
    }

    fn tokens(edition: Edition, text: &str) -> Vec<(SyntaxKind, &str, Option<String>)> {
        let lexed = LexedStr::new(edition, text);
        let mut start = 0;
        (0..lexed.len())
            .map(|i| {
                let len = lexed.text_len(i);
                let error = lexed.error(i).map(str::to_owned);
                let token = (lexed.kind(i), &text[start..start + len], error);
                start += len;
                token
            })
            .collect()
    }

    /// rustc's `report_unknown_prefix`: an error from 2021, before it only the lint, and the
    /// prefix is the identifier or lifetime it spells in every edition.
    #[test]
    fn unknown_prefixes_are_errors_from_2021() {
        for edition in Edition::iter() {
            let error = |prefix: &str| {
                edition.at_least_2021().then(|| format!("prefix `{prefix}` is unknown"))
            };
            let got = tokens(edition, "z\"hey\" hey#1 'foo#x match\"x\"");
            let kinds: Vec<_> = got.iter().map(|it| (it.0, it.1)).collect();
            assert_eq!(
                kinds,
                [
                    (IDENT, "z"),
                    (STRING, "\"hey\""),
                    (WHITESPACE, " "),
                    (IDENT, "hey"),
                    (POUND, "#"),
                    (INT_NUMBER, "1"),
                    (WHITESPACE, " "),
                    (LIFETIME_IDENT, "'foo"),
                    (POUND, "#"),
                    (IDENT, "x"),
                    (WHITESPACE, " "),
                    (MATCH_KW, "match"),
                    (STRING, "\"x\""),
                ],
                "{edition:?}"
            );
            for (at, prefix) in [(0, "z"), (3, "hey"), (7, "'foo"), (11, "match")] {
                assert_eq!(got[at].2, error(prefix), "{edition:?} {prefix}");
            }
            assert_eq!(tokens(edition, "builtin#x")[0], (IDENT, "builtin", None));
        }
    }

    /// rustc's `next_token_from_cursor` before 2021: `c"…"` and `cr"…"` are the identifier and
    /// then the rest, lexed again; from 2021 one C string.
    #[test]
    fn c_strings_are_split_before_2021() {
        for edition in Edition::iter() {
            let got = tokens(edition, "c\"x\" cr\"y\" cr#\"z\"#");
            if edition.at_least_2021() {
                assert_eq!(
                    got,
                    [
                        (C_STRING, "c\"x\"", None),
                        (WHITESPACE, " ", None),
                        (C_STRING, "cr\"y\"", None),
                        (WHITESPACE, " ", None),
                        (C_STRING, "cr#\"z\"#", None),
                    ]
                );
                assert_eq!(LexedStr::single_token(edition, "c\"x\""), Some((C_STRING, None)));
            } else {
                assert_eq!(
                    got,
                    [
                        (IDENT, "c", None),
                        (STRING, "\"x\"", None),
                        (WHITESPACE, " ", None),
                        (IDENT, "cr", None),
                        (STRING, "\"y\"", None),
                        (WHITESPACE, " ", None),
                        (IDENT, "cr", None),
                        (POUND, "#", None),
                        (STRING, "\"z\"", None),
                        (POUND, "#", None),
                    ],
                    "{edition:?}"
                );
                assert_eq!(LexedStr::single_token(edition, "c\"x\""), None, "{edition:?}");
            }
        }
    }

    #[test]
    fn old_editions_split_raw_c_prefix_without_searching_for_a_terminator() {
        let text = "cr#\"x\" ".repeat(1024);
        for edition in [Edition::Edition2015, Edition::Edition2018] {
            assert_eq!(legacy_c_prefix(edition, "cr#"), Some(2));
            assert_eq!(LexedStr::single_token(edition, &text), None);
            let lexed = LexedStr::new(edition, &text);
            assert_eq!(lexed.len(), 4 * 1024);
            assert_eq!(lexed.text(lexed.len() - 2), "\"x\"");
            assert_eq!(lexed.errors().next(), None);
        }
    }

    /// rustc's `RawLifetime` arm: before 2021 `'r`, `#` and the name; from 2021 one lifetime,
    /// with rustc's errors for a quote after it and for a name that can't be raw.
    #[test]
    fn raw_lifetimes_are_split_before_2021() {
        for edition in [Edition::Edition2015, Edition::Edition2018] {
            assert_eq!(
                tokens(edition, "'r#lt"),
                [(LIFETIME_IDENT, "'r", None), (POUND, "#", None), (IDENT, "lt", None)]
            );
            assert_eq!(tokens(edition, "'r#_")[0], (LIFETIME_IDENT, "'r", None));
            assert_eq!(LexedStr::single_token(edition, "'r#lt"), None);
        }
        for edition in [Edition::Edition2021, Edition::Edition2024] {
            assert_eq!(tokens(edition, "'r#lt"), [(LIFETIME_IDENT, "'r#lt", None)]);
            assert_eq!(LexedStr::single_token(edition, "'r#lt"), Some((LIFETIME_IDENT, None)));
            for name in ["_", "self", "Self", "super", "crate"] {
                let text = format!("'r#{name}");
                let message = format!("`{name}` cannot be a raw lifetime");
                assert_eq!(
                    tokens(edition, &text),
                    [(LIFETIME_IDENT, &*text, Some(message))],
                    "{edition:?}"
                );
            }
            let got = tokens(edition, "'r#a'");
            assert_eq!(
                got[0],
                (
                    LIFETIME_IDENT,
                    "'r#a",
                    Some("character literal may only contain one codepoint".to_owned())
                )
            );
        }
    }

    /// rustc's `CannotBeRawIdent`, in every edition.
    #[test]
    fn path_keywords_cannot_be_raw_identifiers() {
        for edition in Edition::iter() {
            for name in ["_", "self", "Self", "super", "crate"] {
                let text = format!("r#{name}");
                let message = format!("`{name}` cannot be a raw identifier");
                assert_eq!(tokens(edition, &text), [(IDENT, &*text, Some(message))]);
            }
            assert_eq!(
                tokens(edition, "r#fn r#async"),
                [(IDENT, "r#fn", None), (WHITESPACE, " ", None), (IDENT, "r#async", None),]
            );
        }
    }

    /// `k#fn` is `k`, `#` and `fn` in every edition, and from 2021 the error of rustc's
    /// `forced_keywords` gate on the `k`.
    #[test]
    fn forced_keywords_split_and_are_gated_from_2021() {
        for edition in Edition::iter() {
            let error =
                edition.at_least_2021().then(|| "forced keywords are experimental".to_owned());
            assert_eq!(
                tokens(edition, "k#fn"),
                [(IDENT, "k", error), (POUND, "#", None), (FN_KW, "fn", None)],
                "{edition:?}"
            );
            assert_eq!(LexedStr::single_token(edition, "k#fn"), None);
        }
    }

    /// Two lexings' input, one after the other, is the input of their texts lexed as one, split
    /// at any token boundary.
    #[test]
    fn input_followed_by_is_the_joined_input() {
        let text = "fn f() -> u8 { x.0.1 + 1. ; union::default; a::<'b>>=c /* d */ }";
        let edition = Edition::CURRENT;
        let whole = LexedStr::new(edition, text);
        let input = |it: &crate::Input| {
            (0..it.len())
                .map(|i| (it.kind(i), it.contextual_kind(i), it.is_joint(i)))
                .collect::<Vec<_>>()
        };
        let expected = input(&whole.to_input(edition));
        for split in 0..=whole.len() {
            let at = whole.text_start(split);
            let (head, tail) =
                (LexedStr::new(edition, &text[..at]), LexedStr::new(edition, &text[at..]));
            if head.len() + tail.len() != whole.len() {
                continue;
            }
            assert_eq!(
                input(&head.to_input_followed_by(&tail, edition)),
                expected,
                "split at {at}"
            );
        }
    }

    /// `to_input` from the column in one pass is the input token by token, `kind`, `text` and
    /// all: trivia, contextual keywords in every edition, floats with and without a last `.`,
    /// a token past the packed length, and the parser's own sources.
    #[test]
    fn the_input_in_one_pass_is_the_input_token_by_token() {
        let mut texts = super::differential::parser_files();
        texts.push(
            "fn f() { x.0.1 + 1. + 1.5 + 1e3; union::default; dyn auto macro_rules! /* c */ }"
                .to_owned(),
        );
        texts.push(format!("fn f() {{ \"{}\" ; 2. }}", "s".repeat((1 << 22) + 3)));
        for text in &texts {
            for edition in Edition::iter() {
                let lexed = LexedStr::new(edition, text);
                let mut expected = crate::Input::with_capacity(lexed.len());
                let mut was_joint = false;
                for i in 0..lexed.len() {
                    let (kind, text) = (lexed.kind(i), lexed.text(i));
                    if kind.is_trivia() {
                        was_joint = false;
                    } else if kind == IDENT {
                        expected.push_ident(
                            SyntaxKind::from_contextual_keyword(text, edition).unwrap_or(IDENT),
                            edition,
                        );
                    } else {
                        if was_joint {
                            assert_eq!(expected.was_joint(), Ok(()));
                        }
                        expected.push(kind, edition);
                        if kind != FLOAT_NUMBER {
                            was_joint = true;
                        } else if !text.ends_with('.') {
                            assert_eq!(expected.was_joint(), Ok(()));
                        } else {
                            was_joint = false;
                        }
                    }
                }
                let got = lexed.to_input(edition);
                assert_eq!(got.len(), expected.len(), "{edition:?}");
                for i in 0..got.len() {
                    let at =
                        |it: &crate::Input| (it.kind(i), it.contextual_kind(i), it.is_joint(i));
                    assert_eq!(at(&got), at(&expected), "token {i} in {edition:?}");
                }
            }
        }
    }

    /// The words `each_input_token` gives, with `JOINT` set in the word before a token it says
    /// joins and the pad after, are `to_input`'s tokens field for field, and each token's bytes
    /// are the bytes of the lexer's token that is not trivia, in order: columns filled in that
    /// one pass parse as the `Input` does.
    #[test]
    fn the_input_a_token_at_a_time_is_the_input() {
        let mut texts = super::differential::parser_files();
        texts.push(
            "fn f() { x.0.1 + 1. + 1.5 + 1e3; union::default; a+b-1.5-c; dyn auto macro_rules! /* c */ }"
                .to_owned(),
        );
        texts.push(String::new());
        for text in &texts {
            for edition in Edition::iter() {
                let lexed = LexedStr::new(edition, text);
                let (mut words, mut ranges) = (Vec::new(), Vec::new());
                let mut joiner = crate::Joiner::new();
                lexed.each_input_token(edition, &mut joiner, |word, bytes, joins| {
                    if joins {
                        let Some(previous) = words.last_mut() else {
                            panic!("a token joins one given before it");
                        };
                        *previous |= crate::JOINT;
                    }
                    words.push(word);
                    ranges.push(bytes);
                });
                words.extend([crate::Tokens::EOF_WORD; crate::Tokens::PAD]);
                let got = crate::Tokens::new(&words, true);
                let input = lexed.to_input(edition);
                let expected = input.tokens();
                assert_eq!(got.len(), expected.len(), "{edition:?}");
                for i in 0..got.len() {
                    assert_eq!(got.token(i), expected.token(i), "token {i} in {edition:?}");
                }
                let not_trivia = (0..lexed.len()).filter(|&i| !lexed.kind(i).is_trivia());
                assert!(
                    not_trivia.map(|i| lexed.text_range(i)).eq(ranges.iter().cloned()),
                    "each token's bytes in {edition:?}"
                );
            }
        }
    }
}
