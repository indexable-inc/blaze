//! Pure sans-IO Rust snippet tokenizer, classifier, and variable-access analyzer.
//!
//! Collections use the caller's `Alloc` capability for growth and teardown.

#![blaze::sans_io]

use core::fmt;

use blaze_own::cap::{BTreeMap, CompactString, CompactVec};
use blaze_own::{Alloc, DropWith};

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
/// total on 64-bit targets: 1-byte `ItemKind` + 16-byte `CompactString`).
#[blaze::linear]
pub struct ReplDefKey {
    pub kind: ItemKind,
    pub name: CompactString,
}

impl ReplDefKey {
    /// Clone into `alloc`.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self { kind: self.kind, name: CompactString::from_str(self.name.as_str()) }
    }

    /// Consume and free the key's name buffer in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ReplDefKey {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl PartialEq for ReplDefKey {
    fn eq(&self, other: &ReplDefKey) -> bool {
        self.kind == other.kind && self.name.as_str() == other.name.as_str()
    }
}

impl Eq for ReplDefKey {}

impl fmt::Debug for ReplDefKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReplDefKey")
            .field("kind", &self.kind)
            .field("name", &self.name.as_str())
            .finish()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(core::mem::size_of::<ReplDefKey>() == 24);
};

/// Interactive REPL meta-command (`:help`, `:reset`, `:items`, `:bindings`, `:edition`, `:quit`).
#[blaze::linear]
pub enum MetaCommand {
    Help,
    Reset,
    Items,
    Bindings,
    Edition(ReplEdition),
    Quit,
    /// Unknown or malformed `:...` command (never silently ignored).
    Unknown(CompactString),
}

impl MetaCommand {
    /// Consume and free any owned payload string in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::Unknown(s) => s.free(),
            Self::Help | Self::Reset | Self::Items | Self::Bindings | Self::Edition(_) | Self::Quit => {}
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for MetaCommand {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl PartialEq for MetaCommand {
    fn eq(&self, other: &MetaCommand) -> bool {
        match (self, other) {
            (Self::Help, MetaCommand::Help)
            | (Self::Reset, MetaCommand::Reset)
            | (Self::Items, MetaCommand::Items)
            | (Self::Bindings, MetaCommand::Bindings)
            | (Self::Quit, MetaCommand::Quit) => true,
            (Self::Edition(a), MetaCommand::Edition(b)) => a == b,
            (Self::Unknown(a), MetaCommand::Unknown(b)) => a.as_str() == b.as_str(),
            (
                Self::Help | Self::Reset | Self::Items | Self::Bindings | Self::Edition(_)
                | Self::Quit | Self::Unknown(_),
                Self::Help | Self::Reset | Self::Items | Self::Bindings | Self::Edition(_)
                | Self::Quit | Self::Unknown(_),
            ) => false,
        }
    }
}

impl Eq for MetaCommand {}

impl fmt::Debug for MetaCommand {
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
pub enum Snippet {
    /// Blank or comment-only input.
    Empty,
    /// `:...` session meta-command.
    Meta(MetaCommand),
    /// Top-level declaration (`fn`, `struct`, `enum`, `use`, `impl`, ...) kept in `defs.rs`.
    Item { key: ReplDefKey, src: CompactString },
    /// Persistent `let [mut] <name> [: <ty>] = <rhs>[;]` binding stored into `ReplState`.
    Binding {
        name: CompactString,
        mutable: bool,
        ty_text: Option<CompactString>,
        rhs: CompactString,
        src: CompactString,
    },
    /// Value-producing expression evaluated once and formatted with `{:?}` (never re-executed).
    Expr { src: CompactString },
    /// One or more statements executed once in the active cell (never retained).
    Stmts { src: CompactString },
}

impl Snippet {
    /// Consume and free all owned buffers in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::Empty => {}
            Self::Meta(m) => m.free(),
            Self::Item { key, src } => {
                key.free();
                src.free();
            }
            Self::Binding { name, ty_text, rhs, src, .. } => {
                name.free();
                ty_text.drop_with(alloc);
                rhs.free();
                src.free();
            }
            Self::Expr { src } | Self::Stmts { src } => src.free(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for Snippet {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl PartialEq for Snippet {
    fn eq(&self, other: &Snippet) -> bool {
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
                    (Some(_), None) | (None, Some(_)) => false,
                };
                na.as_str() == nb.as_str()
                    && ma == mb
                    && ty_eq
                    && ra.as_str() == rb.as_str()
                    && sa.as_str() == sb.as_str()
            }
            (Self::Expr { src: a }, Snippet::Expr { src: b })
            | (Self::Stmts { src: a }, Snippet::Stmts { src: b }) => a.as_str() == b.as_str(),
            (
                Self::Empty | Self::Meta(_) | Self::Item { .. } | Self::Binding { .. }
                | Self::Expr { .. } | Self::Stmts { .. },
                Self::Empty | Self::Meta(_) | Self::Item { .. } | Self::Binding { .. }
                | Self::Expr { .. } | Self::Stmts { .. },
            ) => false,
        }
    }
}

impl Eq for Snippet {}

impl fmt::Debug for Snippet {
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
    pub text: &'a str,
    pub kind: TokKind,
}

impl Tok<'_> {
    /// TokenIter borrows every token verbatim from the scanned source.
    pub(crate) fn start_in(self, src: &str) -> usize {
        self.text.as_ptr().addr().abs_diff(src.as_ptr().addr())
    }
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Tok<'_>>() == 24);

pub(crate) struct TokenIter<'a> {
    src: &'a str,
    // usize::MAX denotes an unterminated literal or block comment.
    pos: usize,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<TokenIter<'_>>() == 24);

impl<'a> TokenIter<'a> {
    pub(crate) const fn new(src: &'a str) -> Self {
        Self { src, pos: 0 }
    }

    pub(crate) fn unterminated(&self) -> bool {
        self.pos > self.src.len()
    }

    fn bytes(&self) -> &'a [u8] {
        self.src.as_bytes()
    }

    // Byte offsets derive from successful slice lookups. Even with two bytes
    // of lookahead they fit usize since str lengths are bounded by isize::MAX.
    fn skip_ws_and_comments(&mut self) {
        let b = self.bytes();
        loop {
            while b.get(self.pos).is_some_and(u8::is_ascii_whitespace) {
                self.pos = self.pos.strict_add(1);
            }
            if b.get(self.pos..).is_some_and(|rest| rest.starts_with(b"//")) {
                self.pos = self.pos.strict_add(2);
                while b.get(self.pos).is_some_and(|&c| c != b'\n') {
                    self.pos = self.pos.strict_add(1);
                }
                continue;
            }
            if b.get(self.pos..).is_some_and(|rest| rest.starts_with(b"/*")) {
                self.pos = self.pos.strict_add(2);
                let mut depth = 1usize;
                while self.pos.strict_add(1) < b.len() && depth > 0 {
                    if b.get(self.pos..).is_some_and(|rest| rest.starts_with(b"/*")) {
                        depth = depth.strict_add(1);
                        self.pos = self.pos.strict_add(2);
                    } else if b.get(self.pos..).is_some_and(|rest| rest.starts_with(b"*/")) {
                        depth -= 1;
                        self.pos = self.pos.strict_add(2);
                    } else {
                        self.pos = self.pos.strict_add(1);
                    }
                }
                if depth > 0 {
                    self.pos = usize::MAX;
                }
                continue;
            }
            break;
        }
    }

    fn scan_quoted_string(&mut self, quote: u8) -> usize {
        let b = self.bytes();
        while let Some(&byte) = b.get(self.pos) {
            if byte == b'\\' {
                self.pos = self.pos.strict_add(2).min(b.len());
                continue;
            }
            if byte == quote {
                self.pos = self.pos.strict_add(1);
                return self.pos;
            }
            self.pos = self.pos.strict_add(1);
        }
        self.pos = usize::MAX;
        b.len()
    }

    fn try_scan_raw_string(&mut self, start: usize) -> Option<Tok<'a>> {
        let b = self.bytes();
        let mut p = self.pos;
        if matches!(b.get(p), Some(b'b' | b'c')) {
            p = p.checked_add(1)?;
        }
        if *b.get(p)? != b'r' {
            return None;
        }
        p = p.checked_add(1)?;
        let mut hashes = 0usize;
        while b.get(p) == Some(&b'#') {
            hashes = hashes.checked_add(1)?;
            p = p.checked_add(1)?;
        }
        if *b.get(p)? != b'"' {
            return None;
        }
        p = p.checked_add(1)?;
        while let Some(&byte) = b.get(p) {
            if byte == b'"' {
                let mut matched = 0usize;
                let mut q = p.checked_add(1)?;
                while matched < hashes && b.get(q) == Some(&b'#') {
                    matched = matched.checked_add(1)?;
                    q = q.checked_add(1)?;
                }
                if matched == hashes {
                    self.pos = q;
                    return Some(Tok {
                        kind: TokKind::Literal,
                        text: self.src.get(start..q)?,
                    });
                }
            }
            p = p.checked_add(1)?;
        }
        self.pos = usize::MAX;
        Some(Tok { kind: TokKind::Literal, text: self.src.get(start..b.len())? })
    }
}

impl<'a> Iterator for TokenIter<'a> {
    type Item = Tok<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        self.skip_ws_and_comments();
        let b = self.bytes();
        let start = self.pos;
        let ch = *b.get(start)?;
        let next_byte = start.checked_add(1)?;

        if ch == b'r' || ch == b'b' || ch == b'c' {
            if let Some(tok) = self.try_scan_raw_string(start) {
                return Some(tok);
            }
            if (ch == b'b' || ch == b'c') && b.get(next_byte) == Some(&b'"') {
                self.pos = start.checked_add(2)?;
                let end = self.scan_quoted_string(b'"');
                return Some(Tok {
                    kind: TokKind::Literal,
                    text: self.src.get(start..end)?,
                });
            }
            if ch == b'b' && b.get(next_byte) == Some(&b'\'') {
                self.pos = start.checked_add(2)?;
                let end = self.scan_quoted_string(b'\'');
                return Some(Tok {
                    kind: TokKind::Literal,
                    text: self.src.get(start..end)?,
                });
            }
            if ch == b'r'
                && b.get(next_byte) == Some(&b'#')
                && b.get(start.checked_add(2)?).copied().is_some_and(is_ident_start)
            {
                self.pos = start.checked_add(3)?;
                while b.get(self.pos).copied().is_some_and(is_ident_continue) {
                    self.pos = self.pos.checked_add(1)?;
                }
                return Some(Tok {
                    kind: TokKind::Ident,
                    text: self.src.get(start..self.pos)?,
                });
            }
        }

        if ch == b'"' {
            self.pos = next_byte;
            let end = self.scan_quoted_string(b'"');
            return Some(Tok {
                kind: TokKind::Literal,
                text: self.src.get(start..end)?,
            });
        }

        if ch == b'\'' {
            // An apostrophe alone or before ASCII punctuation, space or a digit
            // cannot start a lifetime. Keep non-ASCII lifetime names possible.
            if !b.get(next_byte).is_some_and(|&c| is_ident_start(c) || !c.is_ascii()) {
                self.pos = next_byte;
                let end = self.scan_quoted_string(b'\'');
                return Some(Tok {
                    kind: TokKind::Literal,
                    text: self.src.get(start..end)?,
                });
            }
            let rest = self.src.get(next_byte..)?;
            if let Some(c) = rest.chars().next() {
                let after = next_byte.checked_add(c.len_utf8())?;
                if b.get(after) == Some(&b'\'') {
                    self.pos = after.checked_add(1)?;
                    return Some(Tok {
                        kind: TokKind::Literal,
                        text: self.src.get(start..self.pos)?,
                    });
                }
            }
            self.pos = next_byte;
            while b.get(self.pos).copied().is_some_and(is_ident_continue) {
                self.pos = self.pos.checked_add(1)?;
            }
            return Some(Tok {
                kind: TokKind::Punct,
                text: self.src.get(start..self.pos)?,
            });
        }

        if is_ident_start(ch) {
            self.pos = next_byte;
            while b.get(self.pos).copied().is_some_and(is_ident_continue) {
                self.pos = self.pos.checked_add(1)?;
            }
            return Some(Tok {
                kind: TokKind::Ident,
                text: self.src.get(start..self.pos)?,
            });
        }

        if ch.is_ascii_digit() {
            self.pos = next_byte;
            let decimal = ch != b'0' || !matches!(b.get(self.pos), Some(b'x' | b'b' | b'o'));
            while b.get(self.pos).is_some_and(|&c| c.is_ascii_digit() || c == b'_')
            {
                self.pos = self.pos.checked_add(1)?;
            }
            if decimal && b.get(self.pos) == Some(&b'.')
                && !b.get(self.pos.checked_add(1)?).is_some_and(|&next| {
                    next == b'.' || is_ident_start(next) || !next.is_ascii()
                })
            {
                self.pos = self.pos.checked_add(1)?;
                while b.get(self.pos).is_some_and(|&c| c.is_ascii_digit() || c == b'_') {
                    self.pos = self.pos.checked_add(1)?;
                }
            }
            if decimal && matches!(b.get(self.pos), Some(b'e' | b'E')) {
                self.pos = self.pos.checked_add(1)?;
                if matches!(b.get(self.pos), Some(b'+' | b'-')) {
                    self.pos = self.pos.checked_add(1)?;
                }
            }
            while b.get(self.pos).copied().is_some_and(is_ident_continue) {
                self.pos = self.pos.checked_add(1)?;
            }
            return Some(Tok {
                kind: TokKind::Literal,
                text: self.src.get(start..self.pos)?,
            });
        }

        if matches!(ch, b'(' | b'[' | b'{') {
            self.pos = next_byte;
            return Some(Tok {
                kind: TokKind::OpenDelim,
                text: self.src.get(start..self.pos)?,
            });
        }
        if matches!(ch, b')' | b']' | b'}') {
            self.pos = next_byte;
            return Some(Tok {
                kind: TokKind::CloseDelim,
                text: self.src.get(start..self.pos)?,
            });
        }

        // ASCII operators can abut a multibyte scalar at either lookahead boundary.
        let two = self.src.get(start..start.checked_add(2)?).unwrap_or("");
        let three = self.src.get(start..start.checked_add(3)?).unwrap_or("");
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
                | "|>"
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
            self.src.get(start..)?.chars().next()?.len_utf8()
        };
        self.pos = start.checked_add(len)?;
        Some(Tok { kind: TokKind::Punct, text: self.src.get(start..self.pos)? })
    }
}

const fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

const fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub(crate) fn tokenize<'a>(src: &'a str) -> CompactVec<Tok<'a>> using alloc: Alloc<'_> {
    let mut out = CompactVec::new();
    for tok in TokenIter::new(src) {
        out.push(tok);
    }
    out
}

/// Produce canonical whitespace-collapsed token text (comments stripped) for stable layout hashing.
pub(crate) fn canonical_token_text(src: &str) -> CompactString using alloc: Alloc<'_> {
    let mut out = CompactString::new();
    let mut first = true;
    for tok in TokenIter::new(src) {
        if !first {
            out.push(' ');
        }
        out.push_str(tok.text);
        first = false;
    }
    out
}

// ---------------------------------------------------------------------------
// Snippet classification
// ---------------------------------------------------------------------------

/// Whether a cell still needs a delimiter, literal, comment, pipe operand, arms or type function body.
/// Inspect significant tokens only, so comments can follow an unfinished operator.
pub fn needs_continuation(raw: &str) -> bool {
    let src = raw.trim_start();
    if src.starts_with(':') && !src.starts_with("::") {
        return false;
    }
    // Submit mismatches for compiler diagnostics. Keep counting deeper nesting
    // without growing the stack or dropping a trailing operator.
    let mut closers = [0u8; 256];
    let mut depth = 0usize;
    let (mut previous, mut last) = ("", "");
    let mut comptime_header = false;
    let mut tokens = TokenIter::new(src);
    for token in tokens.by_ref() {
        if depth == 0 {
            if last == "comptime" && token.text == "fn" {
                comptime_header = true;
            } else if matches!(token.text, "{" | ";") {
                comptime_header = false;
            }
        }
        match token.kind {
            TokKind::OpenDelim => {
                if let Some(slot) = closers.get_mut(depth) {
                    *slot = match token.text {
                        "(" => b')',
                        "[" => b']',
                        "{" => b'}',
                        _ => return false,
                    };
                }
                depth = depth.strict_add(1);
            }
            TokKind::CloseDelim => {
                let Some(index) = depth.checked_sub(1) else { return false };
                if closers.get(index).is_some_and(|expected| {
                    Some(expected) != token.text.as_bytes().first()
                }) {
                    return false;
                }
                depth = index;
            }
            TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
        }
        (previous, last) = (last, token.text);
    }
    tokens.unterminated() || depth != 0 || comptime_header || last == "|>"
        || (last == "match" && matches!(previous, "." | "|>"))
}

#[cfg(test)]
#[test]
fn continuation_distinguishes_open_literals_and_comments_from_operators() {
    for raw in ["x /* /* |> */", "\"x.match {", "r#\"a\" |>", r"'\\' |>", r"'\\'.match"] {
        assert!(needs_continuation(raw), "{raw}");
    }
    for raw in [
        "([)", "x.match_foo()", "|| > 0", "x.match { _ => y.match { _ => 1 } };",
        "x.match { _ => y } |> f", "r#\"a\" |>\"#", "x /* /* |> */ */",
    ] {
        assert!(!needs_continuation(raw), "{raw}");
    }
    for raw in ["x.match_foo()", "x.matchλ()", "|| > 0", "x |/**/> f", "x /* .match */"] {
        assert!(!has_outer_blaze_operator(TokenIter::new(raw)), "{raw}");
    }
}

/// A pipe or postfix match can change the type of the outer expression.
/// Leave operators in constructor arguments to the nested expression.
pub(crate) fn has_outer_blaze_operator<'a>(tokens: impl Iterator<Item = Tok<'a>>) -> bool {
    let mut depth = 0usize;
    let mut dot = false;
    let mut arms = false;
    for token in tokens {
        if depth == 0 && (token.text == "|>" || (arms && token.text == "{")) {
            return true;
        }
        arms = depth == 0 && dot && token.text == "match";
        match token.kind {
            TokKind::OpenDelim => {
                let Some(next) = depth.checked_add(1) else { return false };
                depth = next;
            }
            TokKind::CloseDelim => depth = depth.saturating_sub(1),
            TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
        }
        dot = token.text == ".";
    }
    arms
}

/// Split a multi-statement or multi-item REPL input into top-level executable units at
/// delimiter-depth 0 (after `;` and after item-closing `}`), while keeping control-flow blocks
/// (`if`/`else`, `match`, `loop`) and meta-commands (`:...`) intact.
pub fn split_snippet_units(raw: &str) -> CompactVec<CompactString> using alloc: Alloc<'_> {
    let mut out = CompactVec::new();
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return out;
    }
    if trimmed.starts_with(':') && !trimmed.starts_with("::") {
        out.push(CompactString::from_str(trimmed));
        return out;
    }

    let toks = tokenize(trimmed);
    if toks.is_empty() {
        toks.free();
        return out;
    }

    let mut depth = 0usize;
    let mut unit_start_byte = 0usize;
    // Scan attributes and qualifiers once per unit, even for long chains of blocks.
    let mut item_head = unit_item_head(toks.as_slice(), 0);

    for (idx, tok) in toks.iter().enumerate() {
        match tok.kind {
            TokKind::OpenDelim => depth = depth.strict_add(1),
            TokKind::CloseDelim => {
                depth = depth.saturating_sub(1);
                if depth == 0 && tok.text == "}" && item_head.is_some_and(|head| head <= idx) {
                    let next_is_semi = toks.get(idx.strict_add(1)).is_some_and(|t| t.text == ";");
                    if !next_is_semi {
                        let end_byte = tok.start_in(trimmed).strict_add(tok.text.len());
                        let piece = trimmed.get(unit_start_byte..end_byte).unwrap_or_default().trim();
                        if !piece.is_empty() {
                            out.push(CompactString::from_str(piece));
                        }
                        unit_start_byte = end_byte;
                        item_head = unit_item_head(toks.as_slice(), idx.strict_add(1));
                    }
                }
            }
            TokKind::Punct if depth == 0 && tok.text == ";" => {
                let end_byte = tok.start_in(trimmed).strict_add(tok.text.len());
                let piece = trimmed.get(unit_start_byte..end_byte).unwrap_or_default().trim();
                if !piece.is_empty() {
                    out.push(CompactString::from_str(piece));
                }
                unit_start_byte = end_byte;
                item_head = unit_item_head(toks.as_slice(), idx.strict_add(1));
            }
            TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
        }
    }

    if unit_start_byte < trimmed.len() {
        let tail = trimmed.get(unit_start_byte..).unwrap_or_default().trim();
        if !tail.is_empty() {
            let tail_toks = tokenize(tail);
            let non_empty = !tail_toks.is_empty();
            tail_toks.free();
            if non_empty {
                out.push(CompactString::from_str(tail));
            }
        }
    }

    toks.free();
    out
}

fn unit_item_head(toks: &[Tok<'_>], offset: usize) -> Option<usize> {
    let unit_toks = toks.get(offset..)?;
    let start = skip_leading_attrs(unit_toks);
    let idx = skip_item_qualifiers(unit_toks, start);
    let head = unit_toks.get(idx)?;
    if head.kind != TokKind::Ident {
        return None;
    }
    matches!(
        head.text,
        "fn" | "struct" | "enum" | "trait" | "impl" | "mod" | "macro_rules"
    ).then_some(offset.checked_add(idx)?)
}

/// Classify a raw REPL snippet into a meta-command, top-level item, persistent `let` binding,
/// single-shot expression, or statement block.
pub fn classify_snippet(raw: &str) -> Snippet using alloc: Alloc<'_> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Snippet::Empty;
    }

    if trimmed.starts_with(':') && !trimmed.starts_with("::") {
        return Snippet::Meta(parse_meta_command(trimmed));
    }

    let toks = tokenize(trimmed);
    if toks.is_empty() {
        toks.free();
        return Snippet::Empty;
    }

    if let Some(key) = try_classify_item(trimmed, toks.as_slice()) {
        toks.free();
        return Snippet::Item { key, src: CompactString::from_str(trimmed) };
    }

    let mut depth = 0usize;
    let mut has_semis = false;
    let mut single_stmt = true;
    for (idx, tok) in toks.iter().enumerate() {
        match tok.kind {
            TokKind::OpenDelim => depth = depth.strict_add(1),
            TokKind::CloseDelim => depth = depth.saturating_sub(1),
            TokKind::Punct if depth == 0 && tok.text == ";" => {
                has_semis = true;
                single_stmt = idx.strict_add(1) == toks.len();
                break;
            }
            TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
        }
    }

    if single_stmt && toks.first().is_some_and(|t| t.kind == TokKind::Ident && t.text == "let") {
        if let Some(binding) = try_parse_simple_binding(trimmed, toks.as_slice()) {
            toks.free();
            return binding;
        }
    }

    toks.free();

    if has_semis {
        return Snippet::Stmts { src: CompactString::from_str(trimmed) };
    }

    Snippet::Expr { src: CompactString::from_str(trimmed) }
}

fn parse_meta_command(trimmed: &str) -> MetaCommand using alloc: Alloc<'_> {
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
            None => MetaCommand::Unknown(CompactString::from_str(trimmed)),
        },
        (_, None | Some(_), None | Some(_)) => MetaCommand::Unknown(CompactString::from_str(trimmed)),
    }
}

fn skip_leading_attrs(toks: &[Tok<'_>]) -> usize {
    let mut i = 0usize;
    while toks.get(i).is_some_and(|t| t.text == "#")
        && toks.get(i.strict_add(1)).is_some_and(|t| t.text == "[")
    {
        i = i.strict_add(2);
        let mut depth = 1usize;
        while depth > 0 {
            let Some(tok) = toks.get(i) else { break };
            match tok.kind {
                TokKind::OpenDelim => depth = depth.strict_add(1),
                TokKind::CloseDelim => depth -= 1,
                TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
            }
            i = i.strict_add(1);
        }
    }
    i
}

fn skip_item_qualifiers(toks: &[Tok<'_>], mut i: usize) -> usize {
    if toks.get(i).is_some_and(|t| t.kind == TokKind::Ident && t.text == "pub") {
        i = i.strict_add(1);
        if toks.get(i).is_some_and(|t| t.text == "(") {
            let mut depth = 0usize;
            while let Some(tok) = toks.get(i) {
                match tok.kind {
                    TokKind::OpenDelim => depth = depth.strict_add(1),
                    TokKind::CloseDelim => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            i = i.strict_add(1);
                            break;
                        }
                    }
                    TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
                }
                i = i.strict_add(1);
            }
        }
    }
    while let Some(tok) = toks.get(i) {
        match tok.text {
            "async" | "unsafe" | "default" => i = i.strict_add(1),
            "comptime" if toks.get(i.strict_add(1)).is_some_and(|t| t.text == "fn") => i = i.strict_add(1),
            "const" => {
                if toks.get(i.strict_add(1)).is_some_and(|t| matches!(t.text, "fn" | "unsafe" | "extern")) {
                    i = i.strict_add(1);
                } else {
                    break;
                }
            }
            "extern" => {
                i = i.strict_add(1);
                if toks.get(i).is_some_and(|t| t.kind == TokKind::Literal) {
                    i = i.strict_add(1);
                }
            }
            _ => break,
        }
    }
    i
}

fn try_classify_item(
    src: &str,
    toks: &[Tok<'_>],
) -> Option<ReplDefKey> using alloc: Alloc<'_> {
    let start = skip_leading_attrs(toks);
    if start >= toks.len() {
        return None;
    }
    let idx = skip_item_qualifiers(toks, start);
    let head = toks.get(idx)?;
    if head.kind != TokKind::Ident {
        return None;
    }

    let after_head = idx.checked_add(1)?;
    let kind = match head.text {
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
        "macro_rules" if toks.get(after_head)?.text == "!" => ItemKind::MacroRules,
        _ => return None,
    };

    if has_trailing_tokens_after_item(toks, idx, kind) {
        return None;
    }

    let name = match kind {
        ItemKind::Use => {
            let body_start = toks.get(after_head)?.start_in(src);
            let body_end = if toks.last().is_some_and(|t| t.text == ";") {
                toks.last()?.start_in(src)
            } else {
                src.len()
            };
            canonical_token_text(src.get(body_start..body_end)?)
        }
        ItemKind::Impl => {
            let header_start = toks.get(after_head)?.start_in(src);
            let mut depth = 0usize;
            let mut header_end = src.len();
            for tok in toks.get(after_head..)? {
                if tok.text == "{" && depth == 0 {
                    header_end = tok.start_in(src);
                    break;
                }
                match tok.kind {
                    TokKind::OpenDelim => depth = depth.checked_add(1)?,
                    TokKind::CloseDelim => depth = depth.saturating_sub(1),
                    TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
                }
            }
            canonical_token_text(src.get(header_start..header_end)?)
        }
        ItemKind::MacroRules => {
            let name_tok = toks.get(idx.checked_add(2)?)?;
            if name_tok.kind != TokKind::Ident {
                return None;
            }
            CompactString::from_str(name_tok.text)
        }
        ItemKind::Static => {
            let mut name_i = after_head;
            if toks.get(name_i).is_some_and(|t| t.text == "mut") {
                name_i = name_i.checked_add(1)?;
            }
            let name_tok = toks.get(name_i)?;
            if name_tok.kind != TokKind::Ident {
                return None;
            }
            CompactString::from_str(name_tok.text)
        }
        ItemKind::Fn | ItemKind::Struct | ItemKind::Enum | ItemKind::Trait
        | ItemKind::TypeAlias | ItemKind::Const | ItemKind::Mod => {
            let name_tok = toks.get(after_head)?;
            if name_tok.kind != TokKind::Ident {
                return None;
            }
            CompactString::from_str(name_tok.text)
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
                depth = depth.strict_add(1);
            }
            TokKind::CloseDelim => {
                depth = depth.saturating_sub(1);
                if depth == 0 && saw_brace_body && tok.text == "}" {
                    let remaining = toks.get(i.strict_add(1)..).unwrap_or_default();
                    if remaining.is_empty() {
                        return false;
                    }
                    if kind == ItemKind::MacroRules
                        && remaining.len() == 1
                        && remaining.first().is_some_and(|t| t.text == ";")
                    {
                        return false;
                    }
                    return true;
                }
            }
            TokKind::Punct if depth == 0 && tok.text == ";" => {
                return i.strict_add(1) < toks.len();
            }
            TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
        }
    }
    false
}

fn try_parse_simple_binding(
    src: &str,
    toks: &[Tok<'_>],
) -> Option<Snippet> using alloc: Alloc<'_> {
    let mut i = 1usize;
    let mut mutable = false;
    if toks.get(i).is_some_and(|t| t.kind == TokKind::Ident && t.text == "mut") {
        mutable = true;
        i = i.checked_add(1)?;
    }
    let name_tok = toks.get(i)?;
    if name_tok.kind != TokKind::Ident || name_tok.text == "_" {
        return None;
    }
    let name = name_tok.text;
    i = i.checked_add(1)?;

    let mut ty_slice: Option<&str> = None;
    if toks.get(i).is_some_and(|t| t.text == ":") {
        let ty_start = toks.get(i.checked_add(1)?)?.start_in(src);
        let mut depth = 0usize;
        let mut angle_depth = 0usize;
        let mut eq_idx = None;
        for (j, tok) in toks.iter().enumerate().skip(i.checked_add(1)?) {
            match tok.kind {
                TokKind::OpenDelim => depth = depth.checked_add(1)?,
                TokKind::CloseDelim => depth = depth.saturating_sub(1),
                TokKind::Punct if depth == 0 && tok.text == "<" => angle_depth = angle_depth.checked_add(1)?,
                TokKind::Punct if depth == 0 && tok.text == ">" => {
                    angle_depth = angle_depth.saturating_sub(1);
                }
                TokKind::Punct if depth == 0 && angle_depth == 0 && tok.text == "=" => {
                    eq_idx = Some(j);
                    break;
                }
                TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
            }
        }
        let eq_i = eq_idx?;
        let ty_end = toks.get(eq_i)?.start_in(src);
        ty_slice = Some(src.get(ty_start..ty_end)?.trim());
        i = eq_i;
    }

    if !toks.get(i).is_some_and(|t| t.text == "=") {
        return None;
    }
    let rhs_start = toks.get(i.checked_add(1)?)?.start_in(src);
    let rhs_end = if toks.last().is_some_and(|t| t.text == ";") {
        toks.last()?.start_in(src)
    } else {
        src.len()
    };
    let rhs_slice = src.get(rhs_start..rhs_end)?.trim();
    if rhs_slice.is_empty() {
        return None;
    }

    let ty_text = ty_slice.map(|s| CompactString::from_str(s));
    Some(Snippet::Binding {
        name: CompactString::from_str(name),
        mutable,
        ty_text,
        rhs: CompactString::from_str(rhs_slice),
        src: CompactString::from_str(src),
    })
}

/// Best-effort syntactic type hint for an unannotated binding RHS.
pub fn infer_rhs_type_hint(
    rhs: &str,
    known_type_names: &[&str],
) -> CompactString using alloc: Alloc<'_> {
    let toks = tokenize(rhs);
    let hint = infer_rhs_type_hint_str(toks.as_slice(), known_type_names);
    toks.free();
    CompactString::from_str(hint)
}

fn infer_rhs_type_hint_str<'a>(toks: &[Tok<'a>], known_type_names: &[&str]) -> &'a str {
    let Some(t) = toks.first() else { return "_" };

    if toks.len() == 1 {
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
        }
    }

    if t.kind == TokKind::Ident {
        let head = t.text;
        let is_pascal = head.as_bytes().first().is_some_and(u8::is_ascii_uppercase);
        let is_known = known_type_names.contains(&head);
        if (is_pascal || is_known)
            && toks.get(1).is_some_and(|next| matches!(next.text, "{" | "(" | "::"))
            && !has_outer_blaze_operator(toks.iter().copied())
        {
            return head;
        }
    }

    // Pure numeric arithmetic expression (e.g., `40 + 2`, `-10 * 3`, `1.5 + 2.0`).
    let mut saw_num = false;
    let mut saw_float = false;
    let mut depth = 0usize;
    let mut shift_depth = None;
    let mut explicit_suf: Option<&'a str> = None;
    let mut all_arith = true;
    for tok in toks {
        match tok.kind {
            TokKind::Literal => {
                if !tok.text.as_bytes().first().is_some_and(u8::is_ascii_digit) {
                    all_arith = false;
                    break;
                }
                saw_num = true;
                let hex = tok.text.starts_with("0x");
                if shift_depth.is_none() && !hex && tok.text.contains(['.', 'e', 'E']) {
                    saw_float = true;
                }
                for suf in [
                    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128",
                    "isize", "f32", "f64",
                ] {
                    // Hex digits can end in f32 or f64. A shift count can also
                    // carry its own suffix independent of the left operand.
                    if tok.text.ends_with(suf) && !(hex && suf.starts_with('f')) {
                        if shift_depth.is_none() {
                            explicit_suf = Some(suf);
                        }
                        break;
                    }
                }
            }
            TokKind::OpenDelim if tok.text == "(" => depth = depth.strict_add(1),
            TokKind::CloseDelim if tok.text == ")" => {
                if shift_depth == Some(depth) {
                    shift_depth = None;
                }
                depth = depth.saturating_sub(1);
            }
            TokKind::Punct if matches!(tok.text, "<<" | ">>") => {
                if shift_depth.is_none() {
                    shift_depth = Some(depth);
                }
            }
            TokKind::Punct if matches!(tok.text, "&" | "|" | "^") => {
                if shift_depth == Some(depth) {
                    shift_depth = None;
                }
            }
            TokKind::Punct if matches!(tok.text, "+" | "-" | "*" | "/" | "%") => {}
            TokKind::Ident | TokKind::OpenDelim | TokKind::CloseDelim | TokKind::Punct => {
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
pub fn infer_var_accesses(
    snippet: &str,
    vars: &[VarBinding],
) -> CompactVec<VarUseIndex> using alloc: Alloc<'_> {
    let toks = tokenize(snippet);
    // Link identifiers to their enclosing delimiter and openers to their closer.
    // The openers themselves form the stack until we fill their closing index.
    let mut links: CompactVec<Option<usize>> =
        CompactVec::with_capacity(toks.len().min(crate::MAX_PREALLOC));
    let mut enclosing = None;
    for (i, tok) in toks.iter().enumerate() {
        links.push(enclosing);
        match tok.kind {
            TokKind::OpenDelim => enclosing = Some(i),
            TokKind::CloseDelim => {
                if let Some(link) = enclosing.and_then(|open| links.get_mut(open)) {
                    enclosing = link.replace(i);
                }
            }
            TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
        }
    }
    let mut accesses: BTreeMap<(&str, bool), Option<VarAccess>> = BTreeMap::new();
    for var in vars {
        let _ = accesses.insert((var.name.as_str(), var.mutable), None);
    }
    for (i, tok) in toks.iter().enumerate() {
        if tok.kind != TokKind::Ident || is_non_value_ident_position(toks.as_slice(), i) {
            continue;
        }
        for mutable in [false, true] {
            if let Some(merged) = accesses.get_mut(&(tok.text, mutable)) {
                let access = classify_occurrence(toks.as_slice(), links.as_slice(), i, mutable);
                *merged = Some(merged.map_or(access, |prev| prev.join(access)));
            }
        }
    }
    links.free();
    toks.free();
    let mut out = CompactVec::new();
    for (idx, var) in vars.iter().enumerate() {
        if let Some(&Some(access)) = accesses.get(&(var.name.as_str(), var.mutable)) {
            out.push(VarUseIndex { var_index: idx, access });
        }
    }
    accesses.free();
    out
}

fn is_non_value_ident_position(toks: &[Tok<'_>], i: usize) -> bool {
    if toks.get(i).is_some_and(|tok| matches!(tok.text, "_" | "match")) {
        return true;
    }
    let next = toks.get(i.strict_add(1)).map(|t| t.text);
    if let Some(prev) = i.checked_sub(1).and_then(|j| toks.get(j)).map(|t| t.text) {
        if next == Some(":") && matches!(prev, "{" | ",") {
            return true;
        }
        if prev == "." || prev == "::" || prev == "let" {
            return true;
        }
        if prev == "mut" && i >= 2 && toks.get(i.strict_sub(2)).is_some_and(|t| t.text == "let") {
            return true;
        }
        if matches!(prev, "fn" | "struct" | "enum" | "trait" | "type" | "const" | "static" | "mod")
        {
            return true;
        }
    }
    next == Some("::")
}

fn classify_occurrence(
    toks: &[Tok<'_>],
    links: &[Option<usize>],
    i: usize,
    var_mutable: bool,
) -> VarAccess {
    let prev = i.checked_sub(1).and_then(|j| toks.get(j)).map(|t| t.text);
    if prev == Some("mut") && i >= 2 && toks.get(i.strict_sub(2)).is_some_and(|t| t.text == "&") {
        return VarAccess::BorrowMut;
    }
    if prev == Some("&") {
        return VarAccess::Borrow;
    }
    if is_assignment_target(toks, links, i) {
        return VarAccess::BorrowMut;
    }
    // A bare pipe input is a direct call argument, including when the
    // destination is a placeholder. A stage in `x |> f |> g` is a callee.
    if matches!(prev, None | Some("(" | "{" | "[" | "," | ";" | "=" | "=>" | "return"))
        && toks.get(i.strict_add(1)).is_some_and(|t| t.text == "|>")
        && !toks.get(i.strict_add(2)).is_some_and(|t| t.text == "match")
    {
        return VarAccess::Move;
    }
    if is_consuming_method(toks, i) || is_direct_move_call_arg(toks, links.get(i).copied().flatten(), i) {
        return VarAccess::Move;
    }
    if prev == Some("=") && toks.get(i.strict_add(1)).map_or(true, |t| t.text == ";") {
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

fn is_assignment_target(toks: &[Tok<'_>], links: &[Option<usize>], i: usize) -> bool {
    let mut j = i.strict_add(1);
    while let Some(tok) = toks.get(j) {
        if tok.text == "." && toks.get(j.strict_add(1)).is_some_and(|t| t.kind == TokKind::Ident) {
            if toks.get(j.strict_add(2)).is_some_and(|t| t.text == "(") {
                break;
            }
            j = j.strict_add(2);
        } else if tok.text == "[" {
            // An unmatched opener is still linked to its parent.
            let Some(close) = links.get(j).copied().flatten().filter(|&idx| idx > j) else {
                return false;
            };
            j = close.strict_add(1);
        } else {
            break;
        }
    }
    let Some(op) = toks.get(j) else { return false };
    matches!(
        op.text,
        "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
    )
}

fn direct_method_call<'a>(toks: &[Tok<'a>], i: usize) -> Option<&'a str> {
    let method = toks.get(i.checked_add(2)?)?;
    (toks.get(i.checked_add(1)?)?.text == "."
        && method.kind == TokKind::Ident
        && matches!(toks.get(i.checked_add(3)?)?.text, "(" | "::"))
    .then_some(method.text)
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

fn is_direct_move_call_arg(toks: &[Tok<'_>], open_idx: Option<usize>, i: usize) -> bool {
    if i == 0 || i >= toks.len() {
        return false;
    }
    if !toks.get(i.strict_sub(1)).is_some_and(|t| matches!(t.text, "(" | ","))
        || !toks.get(i.strict_add(1)).is_some_and(|t| matches!(t.text, "," | ")"))
    {
        return false;
    }

    let Some(open_i) = open_idx else {
        return false;
    };
    if open_i == 0 || !toks.get(open_i).is_some_and(|t| t.text == "(") {
        return false;
    }
    toks.get(open_i.strict_sub(1)).is_some_and(|t| t.kind == TokKind::Ident)
}
