//! A macro call inside a function body, and what its expansion is to the lowering that reads
//! it in place (blaze-zir): the fragment its position takes, the expansion's tokens as the
//! parser's words, and each token's local hygiene.
//!
//! # Local hygiene (`macro_rules!`)
//!
//! Rust's rule for `macro_rules!` is mixed-site hygiene: a local variable, a label and `$crate`
//! resolve where the macro is defined, every other name where it is called. So a `let x`
//! written in a macro's body binds an `x` that only the same expansion's own `x` tokens see,
//! and never captures, nor is captured by, an `x` of the caller's, while an `x` the caller
//! passes in as `$e` is the caller's `x` on both sides.
//!
//! The representation: a token's context is a chain of marks, one per expansion it passed
//! through ([`crate::CtxNode`]). Its [`local_hygiene`] is a hash of the marks in that chain
//! that are not [`crate::Transparency::Transparent`] (a `macro_rules!` mark is semi-opaque,
//! a `macro` mark opaque, both count; a transparent one, a proc macro's call-site span, does
//! not), each named by its expansion's key, the call's own (`MarkOf::This`) by the key of the
//! call being lowered. A token of no such mark has 0. Two local names are the same local
//! when their text and their local hygiene are equal: the lowering keys its locals and
//! labels by both, nothing else changes.

use blaze_id::ContentId;
use blaze_ids::Hasher;
use blaze_own::{Alloc, cap::{String, Vec}};
use crate::atoms::wide;
use crate::guarded::{GuardedVec, guard};

use crate::origin_column::TextMark;
use crate::tokens::{Ctx, Delim, LitKind, MarkOf, Raw, Token, TokenKind, Transparency, TokenStream};

/// What a call's position takes, and so what its expansion is parsed as.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fragment {
    /// An expression: `let x = m!(..);`, `f(m!(..))`.
    Expr,
    /// Statements, the last of which may be an expression with no `;`: a call that is a
    /// statement of a block.
    Stmts,
    /// A pattern.
    Pat,
    /// A type.
    Type,
    /// Items: a call at item position.
    Items,
}

impl Fragment {
    /// The parser's entry point for the fragment.
    pub fn entry(self) -> parser::TopEntryPoint {
        match self {
            Fragment::Expr => parser::TopEntryPoint::Expr,
            Fragment::Stmts => parser::TopEntryPoint::MacroStmts,
            Fragment::Pat => parser::TopEntryPoint::Pattern,
            Fragment::Type => parser::TopEntryPoint::Type,
            Fragment::Items => parser::TopEntryPoint::MacroItems,
        }
    }
}

/// An expansion's tokens as the parser reads them.
pub struct ParserWords<'a> {
    /// One word per parser token, then [`parser::Tokens::PAD`] words of `EOF`: read with
    /// `parser::Tokens::new(&words, true)`.
    pub words: GuardedVec<'a, u32>,
    /// For each token of the stream, the word it starts (a lifetime's name and an invisible
    /// group's delimiters start none of their own); one past the last at the stream's length.
    pub word_at: GuardedVec<'a, u32>,
}

impl ParserWords<'_> {
    /// The nonempty source-token range of each parser word. Invisible delimiters
    /// are skipped; a lifetime spans its apostrophe and name.
    pub fn source_tokens<'s>(
        &'s self,
        stream: &'s TokenStream<'_>,
    ) -> impl Iterator<Item = core::ops::Range<usize>> + 's {
        let tokens = stream.tokens();
        let mut quote = None;
        self.word_at.windows(2).zip(tokens.iter()).enumerate().filter_map(move |(at, (limits, token))| {
            if limits.first() != limits.last() {
                return Some(quote.take().unwrap_or(at)..at + 1);
            }
            if matches!(token.kind, TokenKind::Punct { char: '\'', .. }) {
                quote = Some(at);
            }
            None
        })
    }
}

/// The parser's words for `stream`, in `alloc`.
pub fn parser_words<'a>(stream: &TokenStream<'_>, alloc: Alloc<'a>) -> ParserWords<'a> {
    with alloc = alloc {
        let count = stream.len().min(crate::limit::OUTPUT_BYTES / core::mem::size_of::<u32>());
        let mut words = GuardedVec::new(guard(Vec::with_capacity(count + parser::Tokens::PAD), alloc));
        let mut word_at = GuardedVec::new(guard(Vec::with_capacity(count + 1), alloc));
        emit_words(stream, |word| words.push(word), |at| word_at.push(at));
        ParserWords { words, word_at }
    }
}

/// Emit the padded words and source indexes independently. The count excludes padding.
pub(crate) fn emit_words(
    stream: &TokenStream<'_>,
    push_word: impl FnMut(u32),
    push_at: impl FnMut(u32),
) -> usize {
    let tokens = stream.tokens();
    wide(crate::rules::words_of(
        crate::tokens::index(tokens.len()),
        |at| {
            let Some(token) = tokens.get(wide(at)) else {
                // A missing word must parse as ERROR, never a valid identifier.
                let error = TokenKind::Literal { kind: LitKind::Err, suffix_len: 0, spacing: crate::Spacing::Alone };
                return (error, "", crate::Edition::E2024);
            };
            (token.kind, stream.text_of(token), stream.edition_of(token.ctx))
        },
        push_word,
        push_at,
    ))
}

/// Hash domain shared by [`local_hygiene`] and [`crate::TextMark::local_hygiene`].
pub(crate) const LOCAL_HYGIENE_DOMAIN: &str = "blaze v2 local hygiene 1";

/// The local hygiene of a token of `ctx` in `stream` (see the module's doc): 0 when no
/// semi-opaque or opaque mark is on it; `this` names the stream's own expansion's marks.
pub fn local_hygiene(stream: &TokenStream<'_>, mut ctx: Ctx, this: ContentId) -> u64 {
    let mut hasher: Option<Hasher> = None;
    while let Some(node) = stream.node(ctx) {
        if node.mark.transparency != Transparency::Transparent {
            let key = match node.mark.of {
                MarkOf::This => this,
                MarkOf::Outer(key) => key,
            };
            let h = hasher.get_or_insert_with(|| Hasher::new(LOCAL_HYGIENE_DOMAIN));
            h.id(&key);
            h.part(&[u8::from(node.mark.transparency == Transparency::Opaque)]);
        }
        ctx = node.parent;
    }
    match hasher {
        None => 0,
        Some(h) => {
            let id = h.finish();
            let [a, b, c, d, e, f, g, h, ..] = id.0;
            // Never 0, which is a token of no mark's.
            u64::from_le_bytes([a, b, c, d, e, f, g, h]) | 1
        }
    }
}

/// If `ctx`'s innermost non-transparent mark is this expansion's own ([`MarkOf::This`]),
/// returns the local hygiene of `ctx` with that mark stripped — the hygiene the token had at
/// the macro's definition site (0 if none). Returns `None` for tokens that did not originate
/// from this expansion's template (e.g. call-site input tokens, including those carrying an
/// outer or item-level mark).
pub(crate) fn template_parent_hygiene(stream: &TokenStream<'_>, mut ctx: Ctx, this: ContentId) -> Option<u64> {
    while let Some(node) = stream.node(ctx) {
        ctx = node.parent;
        if node.mark.transparency != Transparency::Transparent {
            return (node.mark.of == MarkOf::This).then(|| local_hygiene(stream, ctx, this));
        }
    }
    None
}

/// One parser word of an expansion: its source text (a range of [`BodyWords::text`]), the
/// stream's tokens it is (`token..end`: two for a lifetime, `'` and its name, else one), and
/// its [`local_hygiene`] (a lifetime's is its name's).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BodyWord {
    pub text: (u32, u32),
    pub token: u32,
    /// One past the word's last token.
    pub end: u32,
    pub hygiene: u64,
    /// If this word came from this expansion's template ([`template_parent_hygiene`]), the
    /// local hygiene it carried before this expansion (`Some(0)` for an unmarked template
    /// token, `Some(h)` for one produced by an outer expansion); `None` for an input token.
    pub parent_hygiene: Option<u64>,
    /// The innermost mark of the word's token (a lifetime's: its name's), `None` for a token
    /// of the call as written: where a path starting at this word resolves (drive.md, "A token
    /// keeps its mark"; blaze-ladder front2 world_paths.rs `site_of`).
    pub mark: Option<TextMark>,
    /// Whether a space may go before the word's text: not after a joint punctuation, which
    /// would no longer glue to it when the text is lexed again (`::`, `->`, `..=`).
    pub space_before: bool,
}

/// An expansion as a body's lowering reads it in place: the parser's words, and for each of
/// them (in order, one each) its source text and local hygiene.
pub struct BodyWords<'a> {
    pub parser: ParserWords<'a>,
    pub words: GuardedVec<'a, BodyWord>,
    pub text: crate::GuardedString<'a>,
}

impl<'a> BodyWords<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> BodyWords<'a> {
        with alloc = alloc {
            BodyWords {
                parser: ParserWords { words: GuardedVec::empty(), word_at: GuardedVec::empty() },
                words: GuardedVec::empty(),
                text: crate::GuardedString::new_in(alloc),
            }
        }
    }
}

/// `stream` as [`BodyWords`], its own marks named by `this` (the key of the call it expands).
pub fn body_words<'a>(stream: &TokenStream<'_>, this: ContentId, alloc: Alloc<'a>) -> BodyWords<'a> {
    let parser = parser_words(stream, alloc);
    let tokens = stream.tokens();
    with alloc = alloc {
        let count = tokens.len().min(crate::limit::OUTPUT_BYTES / core::mem::size_of::<BodyWord>());
        let mut words: GuardedVec<'a, BodyWord> = GuardedVec::new(guard(Vec::with_capacity(count), alloc));
        let mut text = crate::GuardedString::new_in(alloc);
        let mut glued = false;
        for range in parser.source_tokens(stream) {
            let start = crate::tokens::index(text.len());
            let Some(source) = tokens.get(range.clone()) else { return BodyWords::new_in(alloc) };
            let Some(last) = source.last() else { return BodyWords::new_in(alloc) };
            let ctx = last.ctx;
            let mark = stream.text_mark_of(ctx, this);
            // `$crate` "refers to the crate defining the macro" (the Reference, "Macros By
            // Example", Hygiene): written as `$crate`; its crate is its word's mark
            // (`BodyWord::mark`), which the lowering keeps beside the text.
            for token in source {
                spell_token(stream, token, &mut |piece| text.push_str(piece));
            }
            words.push(BodyWord {
                text: (start, crate::tokens::index(text.len())),
                token: crate::tokens::index(range.start),
                end: crate::tokens::index(range.end),
                hygiene: mark.map_or(0, |m| m.hygiene),
                parent_hygiene: template_parent_hygiene(stream, ctx, this),
                mark,
                space_before: !glued,
            });
            glued = glues(last.kind);
        }
        BodyWords { parser, words, text }
    }
}

/// Whether a renderer that keeps the stream's spacing writes no space between `written` and
/// `next`, the token written after it: `written` is not `Alone` (it touched `next` where it
/// was read), unless the two would lex back as another token. One such pair is an integer
/// with no suffix before a `.`: rustc's lexer reads `999.` that a space or an operator follows
/// as the float `999.`, so core's `999.try_into()`, whose `.` is `Alone` before an identifier,
/// would be written `999. try_into()` and not parse; `999 .try_into()` lexes as its tokens.
/// blaze-scope resolve.rs `render_with` (an item expansion's text) asks it.
pub fn glued_in_text(written: TokenKind, next: TokenKind) -> bool {
    if let (TokenKind::Punct { char: '\'', spacing }, TokenKind::Ident { .. }) = (written, next) {
        return spacing == crate::tokens::Spacing::Joint;
    }
    if let (TokenKind::Literal { kind: LitKind::Integer, suffix_len: 0, .. }, TokenKind::Punct { char: '.', .. }) = (written, next) {
        return false;
    }
    if matches!(
        (written, next),
        (TokenKind::Punct { spacing: crate::tokens::Spacing::JointHidden, .. }, TokenKind::Punct { .. })
    ) {
        return false;
    }
    !matches!(written.spacing(), crate::tokens::Spacing::Alone)
}

/// A punctuation that glues to the next token: no space may go between them.
fn glues(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Punct { spacing: crate::tokens::Spacing::Joint, .. })
}

fn is_invisible(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible))
}

/// Writes `stream` as source text to `out`: what lexes back to its tokens, a space between
/// two tokens unless the first is a joint punctuation.
pub fn write_tokens(stream: &TokenStream<'_>, out: &mut String) using alloc: Alloc<'_> {
    let mut glued = true;
    for token in stream.tokens() {
        if is_invisible(token.kind) {
            continue;
        }
        if !glued {
            out.push(' ');
        }
        glued = glues(token.kind);
        write_token(stream, token, out);
    }
}

/// Whether `r#...#"body"#...#` with `hashes` `#`s lexes back cleanly as one raw string literal
/// without closing early (true for every lexed raw string literal and every doc comment except
/// one saturated at `u8::MAX` whose body contains `"` followed by 255 or more `#`s).
pub fn raw_str_fits(hashes: u8, body: &str) -> bool {
    if hashes < u8::MAX {
        return true;
    }
    let mut bytes = body.bytes().peekable();
    while let Some(byte) = bytes.next() {
        if byte == b'"' {
            let mut run = 0u8;
            while bytes.next_if_eq(&b'#').is_some() {
                run = run.saturating_add(1);
                if run == u8::MAX {
                    return false;
                }
            }
        }
    }
    true
}

/// Writes the source text of `token`, one of `stream`'s, to `out`: what lexes back to it
/// ([`spell_token`]'s pieces, in order).
pub fn write_token(stream: &TokenStream<'_>, token: &Token, out: &mut String) using alloc: Alloc<'_> {
    spell_token(stream, token, &mut |piece| out.push_str(piece));
}

/// The source text of `token`, one of `stream`'s, handed to `put` piece by piece: what lexes
/// back to it. The one home of a token's spelling; [`write_token`] puts the pieces in a
/// [`String`], and blaze-expand's token record buffers them in its arena.
pub fn spell_token(stream: &TokenStream<'_>, token: &Token, put: &mut impl FnMut(&str)) {
    let text = stream.text_of(token);
    match token.kind {
        TokenKind::Ident { raw, .. } => {
            if raw == Raw::Yes {
                put("r#");
            }
            put(text);
        }
        TokenKind::Punct { char, .. } => put(char.encode_utf8(&mut [0; 4])),
        TokenKind::Open(delim) => put(match delim {
            Delim::Paren => "(",
            Delim::Brace => "{",
            Delim::Bracket => "[",
            Delim::Invisible => "",
        }),
        TokenKind::Close(delim) => put(match delim {
            Delim::Paren => ")",
            Delim::Brace => "}",
            Delim::Bracket => "]",
            Delim::Invisible => "",
        }),
        TokenKind::Literal { kind, suffix_len, .. } => {
            let Some(split) = text.len().checked_sub(wide(suffix_len)) else { return put(text) };
            let (Some(body), Some(suffix)) = (text.get(..split), text.get(split..)) else { return put(text) };
            if matches!(kind, LitKind::StrRaw(n) | LitKind::DocStrRaw(n) if !raw_str_fits(n, body)) {
                put("\"");
                for ch in body.escape_debug() {
                    put(ch.encode_utf8(&mut [0; 4]));
                }
                put("\"");
                put(suffix);
                return;
            }
            let (prefix, quote, hashes) = match kind {
                LitKind::Integer | LitKind::Float | LitKind::Err => {
                    put(text);
                    return;
                }
                LitKind::Byte => ("b", "'", 0),
                LitKind::Char => ("", "'", 0),
                LitKind::Str => ("", "\"", 0),
                LitKind::StrRaw(n) | LitKind::DocStrRaw(n) => ("r", "\"", n),
                LitKind::ByteStr => ("b", "\"", 0),
                LitKind::ByteStrRaw(n) => ("br", "\"", n),
                LitKind::CStr => ("c", "\"", 0),
                LitKind::CStrRaw(n) => ("cr", "\"", n),
            };
            put(prefix);
            (0..hashes).for_each(|_| put("#"));
            put(quote);
            put(body);
            put(quote);
            (0..hashes).for_each(|_| put("#"));
            put(suffix);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{glued_in_text, spell_token};
    use crate::literal::Buf;
    use crate::tokens::{Edition, LitKind, TokenKind, lex};

    #[test]
    fn only_a_joint_quote_forms_a_lifetime_in_text() {
        use crate::tokens::{Raw, Spacing};
        let name = TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone };
        for spacing in [Spacing::Alone, Spacing::JointHidden, Spacing::Joint] {
            let quote = TokenKind::Punct { char: '\'', spacing };
            assert_eq!(glued_in_text(quote, name), spacing == Spacing::Joint);
        }
    }

    #[test]
    fn a_stray_quote_cannot_consume_an_empty_group_or_its_fragment_bit() {
        use crate::{Ctx, Delim, OriginMaps, Spacing, TokenOrigin, TokenStream, Transparency};
        let alloc = blaze_own::testing::heap().alloc();
        let mut stream = TokenStream::new_in(alloc);
        let ctx = Ctx::root(Edition::E2021);
        stream.punct('\'', Spacing::Alone, ctx).unwrap();
        stream.open(Delim::Invisible, ctx).unwrap();
        stream.close(Delim::Invisible, ctx).unwrap();
        stream.punct('\'', Spacing::Joint, ctx).unwrap();
        stream.ident("a", ctx).unwrap();
        let parser = super::parser_words(&stream, alloc);
        assert_eq!(&parser.word_at[..], &[0, 1, 1, 1, 1, 2]);
        assert_eq!(parser::word_kind(parser.words[0]), parser::SyntaxKind::ERROR);
        assert_eq!(parser::word_kind(parser.words[1]), parser::SyntaxKind::LIFETIME_IDENT);
        assert_ne!(parser.words[1] & parser::FRAGMENT, 0);
        assert!(parser.source_tokens(&stream).eq([0..1, 3..5]));
        let origins = [TokenOrigin::Made(Transparency::Transparent); 5];
        let bytes = crate::token_record(blaze_own::testing::arena(), &stream, &origins, &OriginMaps::NONE).unwrap();
        let record = blaze_tokens::Tokens::open(bytes).unwrap();
        assert_eq!(record.len(), 2);
        assert_eq!(record.word(0), parser.words[0]);
        assert_eq!(record.word(1), parser.words[1]);
    }

    /// core's `_fmt_inner` (library/core/src/fmt/num.rs) holds `999.try_into()` and
    /// `1_00_00.try_into()`: written with the stream's spacing they read `999. try_into ..`,
    /// the float `999.` then a name, and the expansion of `impl_Display!` did not parse
    /// (`Diag { kind: Syntax }` at the byte after `999.`). Written by [`glued_in_text`] they
    /// lex back to the same tokens.
    ///
    /// Prints: `test body::tests::an_integer_before_a_dot_stays_an_integer ... ok`. A wrong
    /// version (glued by spacing alone) fails with "the integer lexed back as Float".
    #[test]
    fn an_integer_before_a_dot_stays_an_integer() {
        let alloc = blaze_own::testing::heap().alloc();
        for text in ["999.try_into()", "1_00_00.try_into()", "0x1f.min(3)", "x.0.1", "1..2", "a.b"] {
            let stream = lex(text, Edition::E2024, alloc).expect("the text lexes");
            let tokens = stream.tokens();
            let mut out = Buf::new_in(alloc);
            for (at, token) in tokens.iter().enumerate() {
                if at > 0 && !glued_in_text(tokens[at - 1].kind, token.kind) {
                    out.push_char(' ');
                }
                spell_token(&stream, token, &mut |piece| out.push_str(piece));
            }
            let out = out.as_str();
            let again = lex(out, Edition::E2024, alloc).expect("the written text lexes");
            assert_eq!(again.tokens().len(), tokens.len(), "{text} written as {out}");
            for (was, now) in tokens.iter().zip(again.tokens()) {
                let kind = |k: TokenKind| match k {
                    TokenKind::Literal { kind, .. } => Some(kind),
                    TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_) => None,
                };
                assert_eq!(kind(now.kind), kind(was.kind), "{text} written as {out}: the integer lexed back as {:?}", kind(now.kind));
            }
        }
        // `1..2` keeps its range: the integer's next token is `.`, and a space before it
        // changes nothing.
        let stream = lex("1..2", Edition::E2024, alloc).expect("the text lexes");
        assert!(matches!(stream.tokens()[0].kind, TokenKind::Literal { kind: LitKind::Integer, .. }));
    }
}
