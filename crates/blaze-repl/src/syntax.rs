//! Pure sans-IO Rust snippet tokenizer, classifier, and variable-access analyzer.
//!
//! Uses Blaze's zero-stored-allocator branded containers (`UnmanagedString<'id>`,
//! `UnmanagedVec<'id, T>`, `DropWith`) and never shadows `blaze_id::ItemKey` (session item keys
//! are named [`ReplDefKey`]).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{BrandedAlloc, DropWith, UnmanagedString, UnmanagedVec};

use crate::ReplEdition;
use crate::state::{VarAccess, VarBinding};

/// Kind of persistent top-level item stored in `defs.rs`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ItemKind {
    Use,
    Fn,
    Struct,
    Enum,
    Trait,
    Impl,
    TypeAlias,
    Const,
    Static,
    Mod,
    MacroRules,
}

impl ItemKind {
    /// Canonical lowercase label for keys and diagnostics.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Use => "use",
            Self::Fn => "fn",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::Trait => "trait",
            Self::Impl => "impl",
            Self::TypeAlias => "type",
            Self::Const => "const",
            Self::Static => "static",
            Self::Mod => "mod",
            Self::MacroRules => "macro_rules",
        }
    }

    /// Whether redefining this kind of item can alter the memory layout of live variables.
    pub const fn affects_type_layout(self) -> bool {
        matches!(self, Self::Struct | Self::Enum | Self::TypeAlias)
    }
}

/// Stable replacement key for an accumulated top-level REPL definition in `defs.rs`.
///
/// Named [`ReplDefKey`] (never shadowing `blaze_id::ItemKey`). Stores zero allocators (`24 B`
/// total on 64-bit targets: 1-byte `ItemKind` + 16-byte `UnmanagedString`).
#[blaze::linear]
pub struct ReplDefKey<'id> {
    pub kind: ItemKind,
    pub name: UnmanagedString<'id>,
}

impl<'id> ReplDefKey<'id> {
    /// Clone into `alloc`.
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self { kind: self.kind, name: self.name.clone_in(alloc) }
    }

    /// Consume and free the key's name buffer in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ReplDefKey<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<ReplDefKey<'_>> for ReplDefKey<'_> {
    fn eq(&self, other: &ReplDefKey<'_>) -> bool {
        self.kind == other.kind && self.name.as_str() == other.name.as_str()
    }
}

impl Eq for ReplDefKey<'_> {}

impl fmt::Debug for ReplDefKey<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReplDefKey")
            .field("kind", &self.kind)
            .field("name", &self.name.as_str())
            .finish()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(core::mem::size_of::<ReplDefKey<'_>>() == 24);
};

/// Interactive REPL meta-command (`:help`, `:reset`, `:items`, `:bindings`, `:edition`, `:quit`).
#[blaze::linear]
pub enum MetaCommand<'id> {
    Help,
    Reset,
    Items,
    Bindings,
    Edition(ReplEdition),
    Quit,
    /// Unknown or malformed `:...` command (never silently ignored).
    Unknown(UnmanagedString<'id>),
}

impl<'id> MetaCommand<'id> {
    /// Consume and free any owned payload string in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        if let Self::Unknown(s) = self {
            s.free(alloc);
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for MetaCommand<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<MetaCommand<'_>> for MetaCommand<'_> {
    fn eq(&self, other: &MetaCommand<'_>) -> bool {
        match (self, other) {
            (Self::Help, MetaCommand::Help)
            | (Self::Reset, MetaCommand::Reset)
            | (Self::Items, MetaCommand::Items)
            | (Self::Bindings, MetaCommand::Bindings)
            | (Self::Quit, MetaCommand::Quit) => true,
            (Self::Edition(a), MetaCommand::Edition(b)) => a == b,
            (Self::Unknown(a), MetaCommand::Unknown(b)) => a.as_str() == b.as_str(),
            _ => false,
        }
    }
}

impl Eq for MetaCommand<'_> {}

impl fmt::Debug for MetaCommand<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Help => f.write_str("Help"),
            Self::Reset => f.write_str("Reset"),
            Self::Items => f.write_str("Items"),
            Self::Bindings => f.write_str("Bindings"),
            Self::Edition(ed) => f.debug_tuple("Edition").field(ed).finish(),
            Self::Quit => f.write_str("Quit"),
            Self::Unknown(s) => f.debug_tuple("Unknown").field(&s.as_str()).finish(),
        }
    }
}

/// Classified REPL input snippet (zero stored allocator).
#[blaze::linear]
pub enum Snippet<'id> {
    /// Blank or comment-only input.
    Empty,
    /// `:...` session meta-command.
    Meta(MetaCommand<'id>),
    /// Top-level declaration (`fn`, `struct`, `enum`, `use`, `impl`, ...) kept in `defs.rs`.
    Item { key: ReplDefKey<'id>, src: UnmanagedString<'id> },
    /// Persistent `let [mut] <name> [: <ty>] = <rhs>[;]` binding stored into `ReplState`.
    Binding {
        name: UnmanagedString<'id>,
        mutable: bool,
        ty_text: Option<UnmanagedString<'id>>,
        rhs: UnmanagedString<'id>,
        src: UnmanagedString<'id>,
    },
    /// Value-producing expression evaluated once and formatted with `{:?}` (never re-executed).
    Expr { src: UnmanagedString<'id> },
    /// One or more statements executed once in the active cell (never retained).
    Stmts { src: UnmanagedString<'id> },
}

impl<'id> Snippet<'id> {
    /// Consume and free all owned buffers in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::Empty => {}
            Self::Meta(m) => m.free(alloc),
            Self::Item { key, src } => {
                key.free(alloc);
                src.free(alloc);
            }
            Self::Binding { name, ty_text, rhs, src, .. } => {
                name.free(alloc);
                ty_text.drop_with(alloc);
                rhs.free(alloc);
                src.free(alloc);
            }
            Self::Expr { src } | Self::Stmts { src } => src.free(alloc),
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for Snippet<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<Snippet<'_>> for Snippet<'_> {
    fn eq(&self, other: &Snippet<'_>) -> bool {
        match (self, other) {
            (Self::Empty, Snippet::Empty) => true,
            (Self::Meta(a), Snippet::Meta(b)) => a == b,
            (Self::Item { key: ka, src: sa }, Snippet::Item { key: kb, src: sb }) => {
                ka == kb && sa.as_str() == sb.as_str()
            }
            (
                Self::Binding { name: na, mutable: ma, ty_text: ta, rhs: ra, src: sa },
                Snippet::Binding { name: nb, mutable: mb, ty_text: tb, rhs: rb, src: sb },
            ) => {
                let ty_eq = match (ta, tb) {
                    (Some(x), Some(y)) => x.as_str() == y.as_str(),
                    (None, None) => true,
                    _ => false,
                };
                na.as_str() == nb.as_str()
                    && ma == mb
                    && ty_eq
                    && ra.as_str() == rb.as_str()
                    && sa.as_str() == sb.as_str()
            }
            (Self::Expr { src: a }, Snippet::Expr { src: b })
            | (Self::Stmts { src: a }, Snippet::Stmts { src: b }) => a.as_str() == b.as_str(),
            _ => false,
        }
    }
}

impl Eq for Snippet<'_> {}

impl fmt::Debug for Snippet<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("Empty"),
            Self::Meta(m) => f.debug_tuple("Meta").field(m).finish(),
            Self::Item { key, src } => {
                f.debug_struct("Item").field("key", key).field("src", &src.as_str()).finish()
            }
            Self::Binding { name, mutable, ty_text, rhs, src } => f
                .debug_struct("Binding")
                .field("name", &name.as_str())
                .field("mutable", mutable)
                .field("ty_text", &ty_text.as_ref().map(|s| s.as_str()))
                .field("rhs", &rhs.as_str())
                .field("src", &src.as_str())
                .finish(),
            Self::Expr { src } => f.debug_struct("Expr").field("src", &src.as_str()).finish(),
            Self::Stmts { src } => f.debug_struct("Stmts").field("src", &src.as_str()).finish(),
        }
    }
}

// ---------------------------------------------------------------------------
// Minimal allocation-free Rust token scanner
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TokKind {
    Ident,
    Literal,
    Punct,
    OpenDelim,
    CloseDelim,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Tok<'a> {
    pub kind: TokKind,
    pub text: &'a str,
    pub start: usize,
}

pub(crate) struct TokenIter<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> TokenIter<'a> {
    pub(crate) const fn new(src: &'a str) -> Self {
        Self { src, pos: 0 }
    }

    fn bytes(&self) -> &'a [u8] {
        self.src.as_bytes()
    }

    fn skip_ws_and_comments(&mut self) {
        let b = self.bytes();
        loop {
            while self.pos < b.len() && b[self.pos].is_ascii_whitespace() {
                self.pos += 1;
            }
            if self.pos + 1 < b.len() && b[self.pos] == b'/' && b[self.pos + 1] == b'/' {
                self.pos += 2;
                while self.pos < b.len() && b[self.pos] != b'\n' {
                    self.pos += 1;
                }
                continue;
            }
            if self.pos + 1 < b.len() && b[self.pos] == b'/' && b[self.pos + 1] == b'*' {
                self.pos += 2;
                let mut depth = 1usize;
                while self.pos + 1 < b.len() && depth > 0 {
                    if b[self.pos] == b'/' && b[self.pos + 1] == b'*' {
                        depth += 1;
                        self.pos += 2;
                    } else if b[self.pos] == b'*' && b[self.pos + 1] == b'/' {
                        depth -= 1;
                        self.pos += 2;
                    } else {
                        self.pos += 1;
                    }
                }
                if depth > 0 {
                    self.pos = b.len();
                }
                continue;
            }
            break;
        }
    }

    fn scan_quoted_string(&mut self, quote: u8) {
        let b = self.bytes();
        while self.pos < b.len() {
            if b[self.pos] == b'\\' {
                self.pos = (self.pos + 2).min(b.len());
                continue;
            }
            if b[self.pos] == quote {
                self.pos += 1;
                return;
            }
            self.pos += 1;
        }
    }

    fn try_scan_raw_string(&mut self, start: usize) -> Option<Tok<'a>> {
        let b = self.bytes();
        let mut p = self.pos;
        if p < b.len() && (b[p] == b'b' || b[p] == b'c') {
            p += 1;
        }
        if p >= b.len() || b[p] != b'r' {
            return None;
        }
        p += 1;
        let mut hashes = 0usize;
        while p < b.len() && b[p] == b'#' {
            hashes += 1;
            p += 1;
        }
        if p >= b.len() || b[p] != b'"' {
            return None;
        }
        p += 1;
        while p < b.len() {
            if b[p] == b'"' {
                let mut matched = 0usize;
                let mut q = p + 1;
                while matched < hashes && q < b.len() && b[q] == b'#' {
                    matched += 1;
                    q += 1;
                }
                if matched == hashes {
                    self.pos = q;
                    return Some(Tok {
                        kind: TokKind::Literal,
                        text: &self.src[start..q],
                        start,
                    });
                }
            }
            p += 1;
        }
        self.pos = b.len();
        Some(Tok { kind: TokKind::Literal, text: &self.src[start..b.len()], start })
    }
}

impl<'a> Iterator for TokenIter<'a> {
    type Item = Tok<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        self.skip_ws_and_comments();
        let b = self.bytes();
        if self.pos >= b.len() {
            return None;
        }
        let start = self.pos;
        let ch = b[start];

        if ch == b'r' || ch == b'b' || ch == b'c' {
            if let Some(tok) = self.try_scan_raw_string(start) {
                return Some(tok);
            }
            if (ch == b'b' || ch == b'c') && start + 1 < b.len() && b[start + 1] == b'"' {
                self.pos = start + 2;
                self.scan_quoted_string(b'"');
                return Some(Tok {
                    kind: TokKind::Literal,
                    text: &self.src[start..self.pos],
                    start,
                });
            }
            if ch == b'b' && start + 1 < b.len() && b[start + 1] == b'\'' {
                self.pos = start + 2;
                self.scan_quoted_string(b'\'');
                return Some(Tok {
                    kind: TokKind::Literal,
                    text: &self.src[start..self.pos],
                    start,
                });
            }
            if ch == b'r'
                && start + 2 < b.len()
                && b[start + 1] == b'#'
                && is_ident_start(b[start + 2])
            {
                self.pos = start + 3;
                while self.pos < b.len() && is_ident_continue(b[self.pos]) {
                    self.pos += 1;
                }
                return Some(Tok {
                    kind: TokKind::Ident,
                    text: &self.src[start..self.pos],
                    start,
                });
            }
        }

        if ch == b'"' {
            self.pos = start + 1;
            self.scan_quoted_string(b'"');
            return Some(Tok {
                kind: TokKind::Literal,
                text: &self.src[start..self.pos],
                start,
            });
        }

        if ch == b'\'' {
            if start + 1 < b.len() && b[start + 1] == b'\\' {
                self.pos = start + 2;
                self.scan_quoted_string(b'\'');
                return Some(Tok {
                    kind: TokKind::Literal,
                    text: &self.src[start..self.pos],
                    start,
                });
            }
            let rest = &self.src[start + 1..];
            if let Some(c) = rest.chars().next() {
                let after = start + 1 + c.len_utf8();
                if after < b.len() && b[after] == b'\'' {
                    self.pos = after + 1;
                    return Some(Tok {
                        kind: TokKind::Literal,
                        text: &self.src[start..self.pos],
                        start,
                    });
                }
            }
            self.pos = start + 1;
            while self.pos < b.len() && is_ident_continue(b[self.pos]) {
                self.pos += 1;
            }
            return Some(Tok {
                kind: TokKind::Punct,
                text: &self.src[start..self.pos],
                start,
            });
        }

        if is_ident_start(ch) {
            self.pos = start + 1;
            while self.pos < b.len() && is_ident_continue(b[self.pos]) {
                self.pos += 1;
            }
            return Some(Tok {
                kind: TokKind::Ident,
                text: &self.src[start..self.pos],
                start,
            });
        }

        if ch.is_ascii_digit() {
            self.pos = start + 1;
            while self.pos < b.len()
                && (b[self.pos].is_ascii_alphanumeric() || b[self.pos] == b'_')
            {
                self.pos += 1;
            }
            if self.pos + 1 < b.len()
                && b[self.pos] == b'.'
                && b[self.pos + 1].is_ascii_digit()
            {
                self.pos += 1;
                while self.pos < b.len()
                    && (b[self.pos].is_ascii_alphanumeric() || b[self.pos] == b'_')
                {
                    self.pos += 1;
                }
            }
            return Some(Tok {
                kind: TokKind::Literal,
                text: &self.src[start..self.pos],
                start,
            });
        }

        if matches!(ch, b'(' | b'[' | b'{') {
            self.pos = start + 1;
            return Some(Tok {
                kind: TokKind::OpenDelim,
                text: &self.src[start..self.pos],
                start,
            });
        }
        if matches!(ch, b')' | b']' | b'}') {
            self.pos = start + 1;
            return Some(Tok {
                kind: TokKind::CloseDelim,
                text: &self.src[start..self.pos],
                start,
            });
        }

        let two = if start + 1 < b.len() { &self.src[start..start + 2] } else { "" };
        let three = if start + 2 < b.len() { &self.src[start..start + 3] } else { "" };
        let len = if matches!(three, "<<=" | ">>=" | "..=") {
            3
        } else if matches!(
            two,
            "::" | "->"
                | "=>"
                | "=="
                | "!="
                | "<="
                | ">="
                | "&&"
                | "||"
                | "+="
                | "-="
                | "*="
                | "/="
                | "%="
                | "&="
                | "|="
                | "^="
                | "<<"
                | ">>"
                | ".."
        ) {
            2
        } else {
            self.src[start..].chars().next().map_or(1, char::len_utf8)
        };
        self.pos = start + len;
        Some(Tok { kind: TokKind::Punct, text: &self.src[start..self.pos], start })
    }
}

const fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

const fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub(crate) fn tokenize<'id, 'a, A: Allocator>(
    src: &'a str,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, Tok<'a>> {
    let mut out = UnmanagedVec::new();
    for tok in TokenIter::new(src) {
        out.push(alloc, tok);
    }
    out
}

/// Produce canonical whitespace-collapsed token text (comments stripped) for stable layout hashing.
pub(crate) fn canonical_token_text<'id, A: Allocator>(
    src: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let mut out = UnmanagedString::new();
    let mut first = true;
    for tok in TokenIter::new(src) {
        if !first {
            out.push(alloc, ' ');
        }
        out.push_str(alloc, tok.text);
        first = false;
    }
    out
}

/// Extract every identifier appearing in `src` (deduplicated, in encounter order).
pub(crate) fn collect_idents<'id, A: Allocator>(
    src: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, UnmanagedString<'id>> {
    let mut out: UnmanagedVec<'id, UnmanagedString<'id>> = UnmanagedVec::new();
    for tok in TokenIter::new(src) {
        if tok.kind == TokKind::Ident && !out.iter().any(|existing| existing.as_str() == tok.text) {
            out.push(alloc, UnmanagedString::from_str_in(alloc, tok.text));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Snippet classification
// ---------------------------------------------------------------------------

/// Split a multi-statement or multi-item REPL input into top-level executable units at
/// delimiter-depth 0 (after `;` and after item-closing `}`), while keeping control-flow blocks
/// (`if`/`else`, `match`, `loop`) and meta-commands (`:...`) intact.
pub fn split_snippet_units<'id, A: Allocator>(
    raw: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, UnmanagedString<'id>> {
    let mut out = UnmanagedVec::new();
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return out;
    }
    if trimmed.starts_with(':') && !trimmed.starts_with("::") {
        out.push(alloc, UnmanagedString::from_str_in(alloc, trimmed));
        return out;
    }

    let toks = tokenize(trimmed, alloc);
    if toks.is_empty() {
        toks.free(alloc);
        return out;
    }

    let mut depth = 0usize;
    let mut unit_start_byte = 0usize;
    let mut unit_start_tok = 0usize;

    for (idx, tok) in toks.iter().enumerate() {
        match tok.kind {
            TokKind::OpenDelim => depth += 1,
            TokKind::CloseDelim => {
                depth = depth.saturating_sub(1);
                if depth == 0 && tok.text == "}" && unit_starts_with_item(&toks.as_slice()[unit_start_tok..=idx]) {
                    let next_is_semi = toks.get(idx + 1).is_some_and(|t| t.text == ";");
                    if !next_is_semi {
                        let end_byte = tok.start + tok.text.len();
                        let piece = trimmed[unit_start_byte..end_byte].trim();
                        if !piece.is_empty() {
                            out.push(alloc, UnmanagedString::from_str_in(alloc, piece));
                        }
                        unit_start_byte = end_byte;
                        unit_start_tok = idx + 1;
                    }
                }
            }
            TokKind::Punct if depth == 0 && tok.text == ";" => {
                let end_byte = tok.start + tok.text.len();
                let piece = trimmed[unit_start_byte..end_byte].trim();
                if !piece.is_empty() {
                    out.push(alloc, UnmanagedString::from_str_in(alloc, piece));
                }
                unit_start_byte = end_byte;
                unit_start_tok = idx + 1;
            }
            _ => {}
        }
    }

    if unit_start_byte < trimmed.len() {
        let tail = trimmed[unit_start_byte..].trim();
        if !tail.is_empty() {
            let tail_toks = tokenize(tail, alloc);
            let non_empty = !tail_toks.is_empty();
            tail_toks.free(alloc);
            if non_empty {
                out.push(alloc, UnmanagedString::from_str_in(alloc, tail));
            }
        }
    }

    toks.free(alloc);
    out
}

fn unit_starts_with_item(unit_toks: &[Tok<'_>]) -> bool {
    let start = skip_leading_attrs(unit_toks);
    if start >= unit_toks.len() {
        return false;
    }
    let idx = skip_item_qualifiers(unit_toks, start);
    if idx >= unit_toks.len() || unit_toks[idx].kind != TokKind::Ident {
        return false;
    }
    matches!(
        unit_toks[idx].text,
        "fn" | "struct" | "enum" | "trait" | "impl" | "mod" | "macro_rules"
    )
}

/// Classify a raw REPL snippet into a meta-command, top-level item, persistent `let` binding,
/// single-shot expression, or statement block.
pub fn classify_snippet<'id, A: Allocator>(
    raw: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Snippet<'id> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Snippet::Empty;
    }

    if trimmed.starts_with(':') && !trimmed.starts_with("::") {
        return Snippet::Meta(parse_meta_command(trimmed, alloc));
    }

    let toks = tokenize(trimmed, alloc);
    if toks.is_empty() {
        toks.free(alloc);
        return Snippet::Empty;
    }

    if let Some(key) = try_classify_item(trimmed, toks.as_slice(), alloc) {
        toks.free(alloc);
        return Snippet::Item { key, src: UnmanagedString::from_str_in(alloc, trimmed) };
    }

    let mut depth = 0usize;
    let mut top_semis: UnmanagedVec<'id, usize> = UnmanagedVec::new();
    for (idx, tok) in toks.iter().enumerate() {
        match tok.kind {
            TokKind::OpenDelim => depth += 1,
            TokKind::CloseDelim => depth = depth.saturating_sub(1),
            TokKind::Punct if depth == 0 && tok.text == ";" => top_semis.push(alloc, idx),
            _ => {}
        }
    }

    let single_stmt =
        top_semis.is_empty() || (top_semis.len() == 1 && top_semis[0] + 1 == toks.len());
    if single_stmt && toks[0].kind == TokKind::Ident && toks[0].text == "let" {
        if let Some(binding) = try_parse_simple_binding(trimmed, toks.as_slice(), alloc) {
            top_semis.free(alloc);
            toks.free(alloc);
            return binding;
        }
    }

    let has_semis = !top_semis.is_empty();
    top_semis.free(alloc);
    toks.free(alloc);

    if has_semis {
        return Snippet::Stmts { src: UnmanagedString::from_str_in(alloc, trimmed) };
    }

    Snippet::Expr { src: UnmanagedString::from_str_in(alloc, trimmed) }
}

fn parse_meta_command<'id, A: Allocator>(
    trimmed: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> MetaCommand<'id> {
    let mut parts = trimmed.split_whitespace();
    let head = parts.next().unwrap_or("");
    let rest = parts.next();
    let extra = parts.next();
    match (head, rest, extra) {
        (":help" | ":h", None, None) => MetaCommand::Help,
        (":reset", None, None) => MetaCommand::Reset,
        (":items", None, None) => MetaCommand::Items,
        (":bindings" | ":vars", None, None) => MetaCommand::Bindings,
        (":quit" | ":q", None, None) => MetaCommand::Quit,
        (":edition", Some(ed), None) => match ReplEdition::parse(ed) {
            Some(parsed) => MetaCommand::Edition(parsed),
            None => MetaCommand::Unknown(UnmanagedString::from_str_in(alloc, trimmed)),
        },
        _ => MetaCommand::Unknown(UnmanagedString::from_str_in(alloc, trimmed)),
    }
}

fn skip_leading_attrs(toks: &[Tok<'_>]) -> usize {
    let mut i = 0;
    while i + 1 < toks.len() && toks[i].text == "#" && toks[i + 1].text == "[" {
        i += 2;
        let mut depth = 1usize;
        while i < toks.len() && depth > 0 {
            match toks[i].kind {
                TokKind::OpenDelim => depth += 1,
                TokKind::CloseDelim => depth -= 1,
                _ => {}
            }
            i += 1;
        }
    }
    i
}

fn skip_item_qualifiers(toks: &[Tok<'_>], mut i: usize) -> usize {
    if i < toks.len() && toks[i].kind == TokKind::Ident && toks[i].text == "pub" {
        i += 1;
        if i < toks.len() && toks[i].text == "(" {
            let mut depth = 0usize;
            while i < toks.len() {
                match toks[i].kind {
                    TokKind::OpenDelim => depth += 1,
                    TokKind::CloseDelim => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            i += 1;
                            break;
                        }
                    }
                    _ => {}
                }
                i += 1;
            }
        }
    }
    loop {
        if i >= toks.len() {
            break;
        }
        match toks[i].text {
            "async" | "unsafe" | "default" => i += 1,
            "const" => {
                if i + 1 < toks.len() && matches!(toks[i + 1].text, "fn" | "unsafe" | "extern") {
                    i += 1;
                } else {
                    break;
                }
            }
            "extern" => {
                i += 1;
                if i < toks.len() && toks[i].kind == TokKind::Literal {
                    i += 1;
                }
            }
            _ => break,
        }
    }
    i
}

fn try_classify_item<'id, A: Allocator>(
    src: &str,
    toks: &[Tok<'_>],
    alloc: &BrandedAlloc<'id, A>,
) -> Option<ReplDefKey<'id>> {
    let start = skip_leading_attrs(toks);
    if start >= toks.len() {
        return None;
    }
    let idx = skip_item_qualifiers(toks, start);
    if idx >= toks.len() || toks[idx].kind != TokKind::Ident {
        return None;
    }

    let kind = match toks[idx].text {
        "use" => ItemKind::Use,
        "fn" => ItemKind::Fn,
        "struct" => ItemKind::Struct,
        "enum" => ItemKind::Enum,
        "trait" => ItemKind::Trait,
        "impl" => ItemKind::Impl,
        "type" => ItemKind::TypeAlias,
        "const" => ItemKind::Const,
        "static" => ItemKind::Static,
        "mod" => ItemKind::Mod,
        "macro_rules" if idx + 1 < toks.len() && toks[idx + 1].text == "!" => ItemKind::MacroRules,
        _ => return None,
    };

    if has_trailing_tokens_after_item(toks, idx, kind) {
        return None;
    }

    let name = match kind {
        ItemKind::Use => {
            let body_start = toks.get(idx + 1)?.start;
            let body_end = if toks.last().is_some_and(|t| t.text == ";") {
                toks.last()?.start
            } else {
                src.len()
            };
            canonical_token_text(&src[body_start..body_end], alloc)
        }
        ItemKind::Impl => {
            let header_start = toks.get(idx + 1)?.start;
            let mut depth = 0usize;
            let mut header_end = src.len();
            for tok in &toks[idx + 1..] {
                if tok.text == "{" && depth == 0 {
                    header_end = tok.start;
                    break;
                }
                match tok.kind {
                    TokKind::OpenDelim => depth += 1,
                    TokKind::CloseDelim => depth = depth.saturating_sub(1),
                    _ => {}
                }
            }
            canonical_token_text(&src[header_start..header_end], alloc)
        }
        ItemKind::MacroRules => {
            let name_tok = toks.get(idx + 2)?;
            if name_tok.kind != TokKind::Ident {
                return None;
            }
            UnmanagedString::from_str_in(alloc, name_tok.text)
        }
        ItemKind::Static => {
            let mut name_i = idx + 1;
            if toks.get(name_i).is_some_and(|t| t.text == "mut") {
                name_i += 1;
            }
            let name_tok = toks.get(name_i)?;
            if name_tok.kind != TokKind::Ident {
                return None;
            }
            UnmanagedString::from_str_in(alloc, name_tok.text)
        }
        _ => {
            let name_tok = toks.get(idx + 1)?;
            if name_tok.kind != TokKind::Ident {
                return None;
            }
            UnmanagedString::from_str_in(alloc, name_tok.text)
        }
    };

    Some(ReplDefKey { kind, name })
}

fn has_trailing_tokens_after_item(toks: &[Tok<'_>], start_idx: usize, kind: ItemKind) -> bool {
    let mut depth = 0usize;
    let mut saw_brace_body = false;
    for (i, tok) in toks.iter().enumerate().skip(start_idx) {
        match tok.kind {
            TokKind::OpenDelim => {
                if tok.text == "{" && depth == 0 {
                    saw_brace_body = true;
                }
                depth += 1;
            }
            TokKind::CloseDelim => {
                depth = depth.saturating_sub(1);
                if depth == 0 && saw_brace_body && tok.text == "}" {
                    let remaining = &toks[i + 1..];
                    if remaining.is_empty() {
                        return false;
                    }
                    if kind == ItemKind::MacroRules
                        && remaining.len() == 1
                        && remaining[0].text == ";"
                    {
                        return false;
                    }
                    return true;
                }
            }
            TokKind::Punct if depth == 0 && tok.text == ";" => {
                return i + 1 < toks.len();
            }
            _ => {}
        }
    }
    false
}

fn try_parse_simple_binding<'id, A: Allocator>(
    src: &str,
    toks: &[Tok<'_>],
    alloc: &BrandedAlloc<'id, A>,
) -> Option<Snippet<'id>> {
    let mut i = 1usize;
    let mut mutable = false;
    if toks.get(i).is_some_and(|t| t.kind == TokKind::Ident && t.text == "mut") {
        mutable = true;
        i += 1;
    }
    let name_tok = toks.get(i)?;
    if name_tok.kind != TokKind::Ident || name_tok.text == "_" {
        return None;
    }
    let name = name_tok.text;
    i += 1;

    let mut ty_slice: Option<&str> = None;
    if toks.get(i).is_some_and(|t| t.text == ":") {
        let ty_start = toks.get(i + 1)?.start;
        let mut depth = 0usize;
        let mut angle_depth = 0usize;
        let mut eq_idx = None;
        for (j, tok) in toks.iter().enumerate().skip(i + 1) {
            match tok.kind {
                TokKind::OpenDelim => depth += 1,
                TokKind::CloseDelim => depth = depth.saturating_sub(1),
                TokKind::Punct if depth == 0 && tok.text == "<" => angle_depth += 1,
                TokKind::Punct if depth == 0 && tok.text == ">" => {
                    angle_depth = angle_depth.saturating_sub(1);
                }
                TokKind::Punct if depth == 0 && angle_depth == 0 && tok.text == "=" => {
                    eq_idx = Some(j);
                    break;
                }
                _ => {}
            }
        }
        let eq_i = eq_idx?;
        let ty_end = toks[eq_i].start;
        ty_slice = Some(src[ty_start..ty_end].trim());
        i = eq_i;
    }

    if !toks.get(i).is_some_and(|t| t.text == "=") {
        return None;
    }
    let rhs_start = toks.get(i + 1)?.start;
    let rhs_end = if toks.last().is_some_and(|t| t.text == ";") {
        toks.last()?.start
    } else {
        src.len()
    };
    let rhs_slice = src[rhs_start..rhs_end].trim();
    if rhs_slice.is_empty() {
        return None;
    }

    let ty_text = ty_slice.map(|s| UnmanagedString::from_str_in(alloc, s));
    Some(Snippet::Binding {
        name: UnmanagedString::from_str_in(alloc, name),
        mutable,
        ty_text,
        rhs: UnmanagedString::from_str_in(alloc, rhs_slice),
        src: UnmanagedString::from_str_in(alloc, src),
    })
}

/// Best-effort syntactic type hint for an unannotated binding RHS.
pub fn infer_rhs_type_hint<'id, A: Allocator>(
    rhs: &str,
    known_type_names: &[&str],
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let toks = tokenize(rhs, alloc);
    let hint = infer_rhs_type_hint_str(toks.as_slice(), known_type_names);
    toks.free(alloc);
    UnmanagedString::from_str_in(alloc, hint)
}

fn infer_rhs_type_hint_str<'a>(toks: &[Tok<'a>], known_type_names: &[&str]) -> &'a str {
    if toks.is_empty() {
        return "_";
    }

    if toks.len() == 1 {
        let t = toks[0];
        if t.kind == TokKind::Ident && (t.text == "true" || t.text == "false") {
            return "bool";
        }
        if t.kind == TokKind::Literal {
            if t.text.starts_with('"') || t.text.starts_with("r\"") || t.text.starts_with("r#") {
                return "&'static str";
            }
            if t.text.starts_with('\'') {
                return "char";
            }
            if t.text.contains('.') {
                return "f64";
            }
            for suf in [
                "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128",
                "isize", "f32", "f64",
            ] {
                if t.text.ends_with(suf) {
                    return suf;
                }
            }
            return "i64";
        }
    }

    if toks[0].kind == TokKind::Ident {
        let head = toks[0].text;
        let is_pascal = head.as_bytes().first().is_some_and(u8::is_ascii_uppercase);
        let is_known = known_type_names.contains(&head);
        if (is_pascal || is_known)
            && toks.get(1).is_some_and(|next| matches!(next.text, "{" | "(" | "::"))
        {
            return head;
        }
    }

    // Pure numeric arithmetic expression (e.g., `40 + 2`, `-10 * 3`, `1.5 + 2.0`).
    let mut saw_num = false;
    let mut saw_float = false;
    let mut explicit_suf: Option<&'a str> = None;
    let mut all_arith = true;
    for tok in toks {
        match tok.kind {
            TokKind::Literal => {
                if tok.text.starts_with('"')
                    || tok.text.starts_with('\'')
                    || tok.text.starts_with("r\"")
                    || tok.text.starts_with("r#")
                    || tok.text.starts_with("b\"")
                    || tok.text.starts_with("b'")
                {
                    all_arith = false;
                    break;
                }
                saw_num = true;
                if tok.text.contains('.') {
                    saw_float = true;
                }
                for suf in [
                    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128",
                    "isize", "f32", "f64",
                ] {
                    if tok.text.ends_with(suf) {
                        explicit_suf = Some(suf);
                        break;
                    }
                }
            }
            TokKind::OpenDelim if tok.text == "(" => {}
            TokKind::CloseDelim if tok.text == ")" => {}
            TokKind::Punct
                if matches!(
                    tok.text,
                    "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>"
                ) => {}
            _ => {
                all_arith = false;
                break;
            }
        }
    }
    if all_arith && saw_num {
        if let Some(suf) = explicit_suf {
            return suf;
        }
        return if saw_float { "f64" } else { "i64" };
    }

    "_"
}

// ---------------------------------------------------------------------------
// Variable access inference (Borrow / BorrowMut / Move)
// ---------------------------------------------------------------------------

/// One persistent variable referenced by a cell and the inferred access mode.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VarUseIndex {
    pub var_index: usize,
    pub access: VarAccess,
}

/// Infer how `snippet` accesses each persistent variable in `vars`.
pub fn infer_var_accesses<'id, A: Allocator>(
    snippet: &str,
    vars: &[VarBinding<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, VarUseIndex> {
    let toks = tokenize(snippet, alloc);
    let mut out = UnmanagedVec::new();
    for (idx, var) in vars.iter().enumerate() {
        if let Some(access) = infer_single_var_access_tokens(toks.as_slice(), var) {
            out.push(alloc, VarUseIndex { var_index: idx, access });
        }
    }
    toks.free(alloc);
    out
}

fn infer_single_var_access_tokens(toks: &[Tok<'_>], var: &VarBinding<'_>) -> Option<VarAccess> {
    let name = var.name.as_str();
    let mut merged: Option<VarAccess> = None;

    for (i, tok) in toks.iter().enumerate() {
        if tok.kind != TokKind::Ident || tok.text != name {
            continue;
        }
        if is_non_value_ident_position(toks, i) {
            continue;
        }
        let acc = classify_occurrence(toks, i, var.mutable);
        merged = Some(match merged {
            Some(prev) => prev.join(acc),
            None => acc,
        });
    }

    merged
}

fn is_non_value_ident_position(toks: &[Tok<'_>], i: usize) -> bool {
    if i > 0 {
        let prev = toks[i - 1].text;
        if prev == "." || prev == "::" || prev == "let" {
            return true;
        }
        if prev == "mut" && i >= 2 && toks[i - 2].text == "let" {
            return true;
        }
        if matches!(prev, "fn" | "struct" | "enum" | "trait" | "type" | "const" | "static" | "mod")
        {
            return true;
        }
    }
    if i + 1 < toks.len() && toks[i + 1].text == ":" && i > 0 && matches!(toks[i - 1].text, "{" | ",")
    {
        return true;
    }
    if i + 1 < toks.len() && toks[i + 1].text == "::" {
        return true;
    }
    false
}

fn classify_occurrence(toks: &[Tok<'_>], i: usize, var_mutable: bool) -> VarAccess {
    if i >= 2 && toks[i - 1].text == "mut" && toks[i - 2].text == "&" {
        return VarAccess::BorrowMut;
    }
    if i >= 1 && toks[i - 1].text == "&" {
        return VarAccess::Borrow;
    }
    if is_assignment_target(toks, i) {
        return VarAccess::BorrowMut;
    }
    if is_consuming_method(toks, i) || is_direct_move_call_arg(toks, i) {
        return VarAccess::Move;
    }
    if i >= 1 && toks[i - 1].text == "=" && (i + 1 >= toks.len() || toks[i + 1].text == ";") {
        return VarAccess::Move;
    }
    if let Some(method_name) = direct_method_call(toks, i) {
        if var_mutable && is_mutating_method_name(method_name) {
            return VarAccess::BorrowMut;
        }
        return VarAccess::Borrow;
    }
    VarAccess::Borrow
}

fn is_assignment_target(toks: &[Tok<'_>], i: usize) -> bool {
    let mut j = i + 1;
    while j < toks.len() {
        if toks[j].text == "." && j + 1 < toks.len() && toks[j + 1].kind == TokKind::Ident {
            if j + 2 < toks.len() && toks[j + 2].text == "(" {
                break;
            }
            j += 2;
        } else if toks[j].text == "[" {
            let mut depth = 1usize;
            j += 1;
            while j < toks.len() && depth > 0 {
                match toks[j].kind {
                    TokKind::OpenDelim => depth += 1,
                    TokKind::CloseDelim => depth -= 1,
                    _ => {}
                }
                j += 1;
            }
        } else {
            break;
        }
    }
    if j >= toks.len() {
        return false;
    }
    matches!(
        toks[j].text,
        "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
    )
}

fn direct_method_call<'a>(toks: &[Tok<'a>], i: usize) -> Option<&'a str> {
    if i + 3 < toks.len()
        && toks[i + 1].text == "."
        && toks[i + 2].kind == TokKind::Ident
        && (toks[i + 3].text == "(" || toks[i + 3].text == "::")
    {
        return Some(toks[i + 2].text);
    }
    None
}

fn is_consuming_method(toks: &[Tok<'_>], i: usize) -> bool {
    if let Some(m) = direct_method_call(toks, i) {
        return m == "into" || m.starts_with("into_") || m == "consume" || m == "finish";
    }
    false
}

fn is_mutating_method_name(m: &str) -> bool {
    matches!(
        m,
        "push"
            | "push_str"
            | "pop"
            | "insert"
            | "remove"
            | "remove_shift"
            | "remove_swap"
            | "clear"
            | "extend"
            | "append"
            | "truncate"
            | "swap"
            | "sort"
            | "sort_by"
            | "sort_unstable"
            | "reverse"
            | "drain"
            | "retain"
            | "retain_mut"
            | "resize"
            | "reserve"
            | "reset"
            | "update"
            | "commit"
            | "rollback"
            | "write"
            | "write_str"
            | "write_all"
            | "flush"
            | "inc"
            | "dec"
            | "add"
            | "set"
            | "put"
            | "store"
            | "take"
            | "replace"
            | "evict"
    ) || m.starts_with("set_")
        || m.starts_with("add_")
        || m.starts_with("push_")
        || m.starts_with("insert_")
        || m.starts_with("remove_")
        || m.starts_with("write_")
        || m.starts_with("mut_")
        || m.ends_with("_mut")
}

fn is_direct_move_call_arg(toks: &[Tok<'_>], i: usize) -> bool {
    if i == 0 || i + 1 >= toks.len() {
        return false;
    }
    if !matches!(toks[i - 1].text, "(" | ",") || !matches!(toks[i + 1].text, "," | ")") {
        return false;
    }

    let mut depth = 0usize;
    let mut open_idx = None;
    let mut k = i;
    while k > 0 {
        k -= 1;
        match toks[k].text {
            ")" | "]" | "}" => depth += 1,
            "(" => {
                if depth == 0 {
                    open_idx = Some(k);
                    break;
                }
                depth -= 1;
            }
            "[" | "{" => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    let Some(open_i) = open_idx else {
        return false;
    };
    if open_i == 0 || toks[open_i - 1].text == "!" {
        return false;
    }
    toks[open_i - 1].kind == TokKind::Ident
}
