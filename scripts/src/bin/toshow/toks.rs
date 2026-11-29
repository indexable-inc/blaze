//! A file's tokens by blaze-lex (rustc_lexer's exact tokens: strings, raw strings, characters,
//! lifetimes and comments read as Rust reads them), whitespace and comments dropped, each with
//! its byte range, and the bracket pairs over them. Every question `toshow` asks of the text
//! (where a macro's arguments split, what an argument's first token is, whether a name is used)
//! is asked of these, never of the raw bytes.

use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind};

/// One token: its kind and its bytes `start..end` in the text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Tok {
    pub kind: TokenKind,
    pub start: usize,
    pub end: usize,
}

/// No partner (an unclosed or stray bracket).
pub const NONE: usize = usize::MAX;

/// A text and its tokens.
pub struct Src<'t> {
    pub text: &'t str,
    pub toks: Vec<Tok>,
    /// For a bracket, the index of its partner; [`NONE`] for any other token.
    pub pair: Vec<usize>,
}

impl<'t> Src<'t> {
    pub fn new(text: &'t str) -> Src<'t> {
        let mut toks = Vec::new();
        let mut at = 0;
        // Bounded: the lexer moves forward by at least one byte a token, to the end of the text.
        for token in blaze_lex::tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
            let end = at + token.len as usize;
            match token.kind {
                TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } | TokenKind::Frontmatter { .. } => {}
                kind => toks.push(Tok { kind, start: at, end }),
            }
            at = end;
        }
        let mut pair = vec![NONE; toks.len()];
        let mut open: Vec<usize> = Vec::new();
        for (i, t) in toks.iter().enumerate() {
            if opens(t.kind) {
                open.push(i);
            } else if closes(t.kind)
                && let Some(o) = open.pop()
            {
                pair[o] = i;
                pair[i] = o;
            }
        }
        Src { text, toks, pair }
    }

    pub fn len(&self) -> usize {
        self.toks.len()
    }

    /// Token `i`'s text ("" past the end).
    pub fn s(&self, i: usize) -> &'t str {
        self.toks.get(i).map_or("", |t| &self.text[t.start..t.end])
    }

    pub fn kind(&self, i: usize) -> Option<TokenKind> {
        self.toks.get(i).map(|t| t.kind)
    }

    /// Token `i` is the identifier or keyword `word`.
    pub fn word(&self, i: usize, word: &str) -> bool {
        self.kind(i) == Some(TokenKind::Ident) && self.s(i) == word
    }

    pub fn is(&self, i: usize, kind: TokenKind) -> bool {
        self.kind(i) == Some(kind)
    }

    /// Tokens `i` and `i + 1` touch (no space between: `::`, `=>`, `->`, `..`).
    fn joined(&self, i: usize) -> bool {
        matches!((self.toks.get(i), self.toks.get(i + 1)), (Some(a), Some(b)) if a.end == b.start)
    }

    /// `::` at `i`.
    pub fn path_sep(&self, i: usize) -> bool {
        self.is(i, TokenKind::Colon) && self.is(i + 1, TokenKind::Colon) && self.joined(i)
    }

    /// `=>` at `i`.
    pub fn fat_arrow(&self, i: usize) -> bool {
        self.is(i, TokenKind::Eq) && self.is(i + 1, TokenKind::Gt) && self.joined(i)
    }

    /// `->` at `i`.
    pub fn arrow(&self, i: usize) -> bool {
        self.is(i, TokenKind::Minus) && self.is(i + 1, TokenKind::Gt) && self.joined(i)
    }

    /// `=>` ending at `i` (its `>` is token `i`).
    pub fn fat_arrow_before(&self, i: usize) -> bool {
        i >= 1 && self.fat_arrow(i - 1)
    }

    /// The text of tokens `from..to` with what lies between them ("" when empty).
    pub fn span(&self, from: usize, to: usize) -> &'t str {
        if from >= to || to > self.toks.len() {
            return "";
        }
        &self.text[self.toks[from].start..self.toks[to - 1].end]
    }

    /// The bytes `from..to` of tokens `from..to`.
    pub fn bytes(&self, from: usize, to: usize) -> (usize, usize) {
        (self.toks[from].start, self.toks[to - 1].end)
    }

    /// Tokens `from..to` split at the commas outside any bracket and outside a turbofish's
    /// angle brackets (`f::<A, B>()`); each part as a token range, empty parts dropped.
    pub fn split_commas(&self, from: usize, to: usize) -> Vec<(usize, usize)> {
        let mut parts = Vec::new();
        let mut start = from;
        let mut i = from;
        let mut angle = 0usize;
        // Bounded: `i` grows by at least one each turn, to `to`.
        while i < to {
            let k = self.kind(i);
            if self.path_sep(i) && self.is(i + 2, TokenKind::Lt) {
                angle += 1;
                i += 3;
                continue;
            }
            if angle > 0 {
                if self.is(i, TokenKind::Lt) {
                    angle += 1;
                } else if self.is(i, TokenKind::Gt) && !self.fat_arrow_before(i) && !(i >= 1 && self.arrow(i - 1)) {
                    angle -= 1;
                }
            }
            if k.is_some_and(opens) && self.pair[i] != NONE && self.pair[i] < to {
                i = self.pair[i] + 1;
                continue;
            }
            if k == Some(TokenKind::Comma) && angle == 0 {
                if i > start {
                    parts.push((start, i));
                }
                start = i + 1;
            }
            i += 1;
        }
        if to > start {
            parts.push((start, to));
        }
        parts
    }

    /// Whether `word` is an identifier token anywhere in `from..to`.
    pub fn has_word(&self, from: usize, to: usize, word: &str) -> bool {
        (from..to.min(self.len())).any(|i| self.word(i, word))
    }

    /// The 1-based line of byte `at`.
    pub fn line_of(&self, at: usize) -> usize {
        self.text.get(..at).map_or(0, |b| b.bytes().filter(|c| *c == b'\n').count()) + 1
    }

    /// The column (in bytes) of byte `at` on its line.
    pub fn column_of(&self, at: usize) -> usize {
        let before = self.text.get(..at).unwrap_or("");
        at - before.rfind('\n').map_or(0, |n| n + 1)
    }
}

pub const fn opens(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace)
}

pub const fn closes(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace)
}

/// A string literal's kind: plain (`"..."`) or raw (`r#"..."#`); a byte or C string is neither.
pub fn str_kind(kind: TokenKind) -> Option<bool> {
    match kind {
        TokenKind::Literal { kind: LiteralKind::Str { terminated: true }, .. } => Some(false),
        TokenKind::Literal { kind: LiteralKind::RawStr { n_hashes: Some(_) }, .. } => Some(true),
        _ => None,
    }
}

/// The keywords that can stand where an identifier token does but are not a value's name.
pub const KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let",
    "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "static", "struct", "super", "trait", "true", "type", "union", "unsafe", "use",
    "where", "while", "yield",
];
