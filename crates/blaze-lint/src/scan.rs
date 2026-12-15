#![blaze::spelling_table = "syntax-level core::fmt names and closed-vocabulary target triple tokens"]
//! Pure single-pass token scanners backed by `blaze_lex::tokenize` for workspace-wide checks
//! (`core_fmt`, binary `magic` header uniqueness, and closed-vocabulary `vocab` literals).
//!
//! `#![no_std]`, `#![forbid(unsafe_code)]`, explicit allocator only.

use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_own::{Alloc, DropWith, cap::Vec};
use bstd::int::Int as _;

use crate::LintOutput;

/// The hit offsets and their referenced bytes share one lifetime and allocator.
#[blaze::linear]
pub struct ScanColumns<T> {
    pub hits: Vec<T>,
    pub data: Vec<u8>,
}

impl<'a, T: Copy> DropWith<Alloc<'a>> for ScanColumns<T> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { hits, data } = self;
        hits.drop_with(alloc);
        data.drop_with(alloc);
    }
}

/// Pure-syntax scanner for `core::fmt` usage outside `crates/blaze-text/src/adapt*`
/// (replaces the standalone tokenizer formerly in `scripts/src/bin/fmts.rs`).
pub mod core_fmt {
    use super::*;

    const MACROS: [&str; 8] =
        ["format", "write", "writeln", "format_args", "print", "println", "eprint", "eprintln"];
    const ROOTS: [&str; 3] = ["core", "std", "alloc"];

    /// One of the five `tools/ratchets/fmt.txt` columns.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    #[repr(u8)]
    pub enum CoreFmtKind {
        Display = 0,
        DebugImpl = 1,
        DebugDerive = 2,
        Macro = 3,
        FmtPath = 4,
    }

    impl CoreFmtKind {
        pub const ALL: [CoreFmtKind; 5] = [
            CoreFmtKind::Display,
            CoreFmtKind::DebugImpl,
            CoreFmtKind::DebugDerive,
            CoreFmtKind::Macro,
            CoreFmtKind::FmtPath,
        ];

        #[inline]
        pub const fn column(self) -> usize {
            match self {
                CoreFmtKind::Display => 0,
                CoreFmtKind::DebugImpl => 1,
                CoreFmtKind::DebugDerive => 2,
                CoreFmtKind::Macro => 3,
                CoreFmtKind::FmtPath => 4,
            }
        }
    }

    /// One `core::fmt` site at byte offset `byte` in the scanned source text.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub struct CoreFmtHit {
        pub byte: usize,
        pub kind: CoreFmtKind,
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum TokKind {
        Word,
        Str,
        Path,
        Arrow,
        Punct(u8),
    }

    #[derive(Clone, Copy)]
    struct Tok {
        kind: TokKind,
        start: usize,
        end: usize,
    }

    fn lex(text: &str) -> Vec<Tok> using alloc: Alloc<'_> {
        let mut out = Vec::<Tok>::new();
        let bytes = text.as_bytes();
        let mut offset = 0usize;
        for raw in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
            let start = offset;
            let end = offset + raw.len.widen_to::<usize>();
            offset = end;
            let kind = match raw.kind {
                TokenKind::Whitespace
                | TokenKind::LineComment { .. }
                | TokenKind::BlockComment { .. }
                | TokenKind::Lifetime { .. }
                | TokenKind::RawLifetime { .. } => continue,
                TokenKind::Ident | TokenKind::RawIdent => TokKind::Word,
                TokenKind::Literal { kind, .. } => match kind {
                    LiteralKind::Str { .. }
                    | LiteralKind::ByteStr { .. }
                    | LiteralKind::CStr { .. }
                    | LiteralKind::RawStr { .. }
                    | LiteralKind::RawByteStr { .. }
                    | LiteralKind::RawCStr { .. }
                    | LiteralKind::Byte { .. } => TokKind::Str,
                    LiteralKind::Char { .. } | LiteralKind::Int { .. } | LiteralKind::Float { .. } => {
                        continue;
                    }
                },
                TokenKind::Colon => {
                    if let Some(prev) = out.as_mut_slice().last_mut()
                        && prev.kind == TokKind::Punct(b':')
                        && prev.end == start
                    {
                        prev.kind = TokKind::Path;
                        prev.end = end;
                        continue;
                    }
                    TokKind::Punct(b':')
                }
                TokenKind::Gt => {
                    if let Some(prev) = out.as_mut_slice().last_mut()
                        && matches!(prev.kind, TokKind::Punct(b'-' | b'='))
                        && prev.end == start
                    {
                        prev.kind = TokKind::Arrow;
                        prev.end = end;
                        continue;
                    }
                    TokKind::Punct(b'>')
                }
                _ => {
                    let Some(&b) = bytes.get(start) else { continue };
                    if !b.is_ascii() || b.is_ascii_whitespace() {
                        continue;
                    }
                    TokKind::Punct(b)
                }
            };
            out.push(Tok { kind, start, end });
        }
        out
    }

    #[inline]
    fn word<'t>(text: &'t str, toks: &[Tok], i: usize) -> Option<&'t str> {
        toks.get(i).filter(|t| t.kind == TokKind::Word).and_then(|t| text.get(t.start..t.end))
    }

    #[inline]
    fn is(toks: &[Tok], i: usize, kind: TokKind) -> bool {
        toks.get(i).is_some_and(|t| t.kind == kind)
    }

    fn close(toks: &[Tok], open: usize) -> Option<usize> {
        let mut depth = 0usize;
        for (i, t) in toks.iter().enumerate().skip(open) {
            match t.kind {
                TokKind::Punct(b'(' | b'[' | b'{') => depth += 1,
                TokKind::Punct(b')' | b']' | b'}') => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        return Some(i);
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn names_fmt(text: &str, toks: &[Tok], i: usize) -> bool {
        let mut seg0: Option<&str> = None;
        let mut seg1: Option<&str> = None;
        let mut count = 0usize;
        let mut j = i;
        while j >= 2 && is(toks, j - 1, TokKind::Path) {
            let Some(seg) = word(text, toks, j - 2) else { break };
            match count {
                0 => seg0 = Some(seg),
                1 => seg1 = Some(seg),
                _ => return false,
            }
            count += 1;
            j -= 2;
        }
        match (count, seg0, seg1) {
            (0, _, _) => true,
            (1, Some("fmt"), _) => true,
            (2, Some("fmt"), Some(root)) => ROOTS.contains(&root),
            _ => false,
        }
    }

    fn impl_trait(text: &str, toks: &[Tok], i: usize) -> Option<usize> {
        let mut j = i + 1;
        if is(toks, j, TokKind::Punct(b'<')) {
            let mut angle = 0usize;
            while let Some(t) = toks.get(j) {
                match t.kind {
                    TokKind::Punct(b'<') => angle += 1,
                    TokKind::Punct(b'>') => {
                        angle = angle.saturating_sub(1);
                        if angle == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            j += 1;
        }
        let (mut angle, mut brackets, mut last) = (0usize, 0usize, None);
        while let Some(t) = toks.get(j) {
            match t.kind {
                TokKind::Punct(b'{' | b';') if brackets == 0 => return None,
                TokKind::Punct(b'(' | b'[') => brackets += 1,
                TokKind::Punct(b')' | b']') => brackets = brackets.checked_sub(1)?,
                TokKind::Punct(b'<') => angle += 1,
                TokKind::Punct(b'>') => angle = angle.saturating_sub(1),
                TokKind::Word if angle == 0 && brackets == 0 => match word(text, toks, j) {
                    Some("for") if !is(toks, j + 1, TokKind::Punct(b'<')) => return last,
                    Some("where") => return None,
                    _ => last = Some(j),
                },
                _ => {}
            }
            j += 1;
        }
        None
    }

    fn has_unescaped_brace(s: &str) -> bool {
        let bytes = s.as_bytes();
        let mut i = 0;
        while let Some(&b) = bytes.get(i) {
            if b == b'{' {
                if bytes.get(i + 1) == Some(&b'{') {
                    i += 2;
                    continue;
                }
                return true;
            }
            i += 1;
        }
        false
    }

    fn panic_has_argument(text: &str, toks: &[Tok], open: usize) -> bool {
        let Some(end) = close(toks, open) else { return false };
        let Some(inner) = toks.get(open + 1..end) else { return false };
        let mut depth = 0usize;
        for t in inner {
            match t.kind {
                TokKind::Punct(b'(' | b'[' | b'{') => depth += 1,
                TokKind::Punct(b')' | b']' | b'}') => depth = depth.saturating_sub(1),
                TokKind::Punct(b',') if depth == 0 => return true,
                _ => {}
            }
        }
        toks.get(open + 1).is_some_and(|first| {
            first.kind == TokKind::Str
                && text.get(first.start..first.end).is_some_and(has_unescaped_brace)
        })
    }

    /// Scans `text` for all `core::fmt` sites (test code included; callers filter test lines).
    pub fn scan<'a>(text: &str, alloc: Alloc<'a>) -> LintOutput<'a, Vec<CoreFmtHit>> {
        with alloc = alloc {
            let mut out = LintOutput::keep(Vec::new(), alloc);
            scan_into(text, out.columns_mut());
            out.columns_mut().sort_unstable();
            out
        }
    }

    fn scan_into(text: &str, out: &mut Vec<CoreFmtHit>) using alloc: Alloc<'_> {
        let toks = lex(text);
        let slice = toks.as_slice();
        let mut members = blaze_own::cap::BitCol::from_elem(false, slice.len());
        let mut imports = false;

        for (i, tok) in slice.iter().enumerate() {
            if tok.kind != TokKind::Word {
                continue;
            }
            let Some(name) = text.get(tok.start..tok.end) else { continue };
            let byte = tok.start;
            match name {
                "impl" => {
                    if let Some(at) = impl_trait(text, slice, i) {
                        let kind = match word(text, slice, at) {
                            Some("Display") => Some(CoreFmtKind::Display),
                            Some("Debug") => Some(CoreFmtKind::DebugImpl),
                            _ => None,
                        };
                        if let Some(kind) = kind.filter(|_| names_fmt(text, slice, at)) {
                            out.push(CoreFmtHit { byte, kind });
                        }
                    }
                }
                "derive" if is(slice, i + 1, TokKind::Punct(b'(')) => {
                    let end = close(slice, i + 1).unwrap_or(slice.len());
                    for j in i + 2..end {
                        if word(text, slice, j) == Some("Debug")
                            && names_fmt(text, slice, j)
                            && let Some(tj) = slice.get(j)
                        {
                            out.push(CoreFmtHit { byte: tj.start, kind: CoreFmtKind::DebugDerive });
                        }
                    }
                }
                _ if is(slice, i + 1, TokKind::Punct(b'!'))
                    && matches!(slice.get(i + 2).map(|t| t.kind), Some(TokKind::Punct(b'(' | b'[' | b'{'))) =>
                {
                    if MACROS.contains(&name) || (name == "panic" && panic_has_argument(text, slice, i + 2)) {
                        out.push(CoreFmtHit { byte, kind: CoreFmtKind::Macro });
                    }
                }
                _ if ROOTS.contains(&name) && is(slice, i + 1, TokKind::Path) => {
                    if word(text, slice, i + 2) == Some("fmt") {
                        imports = true;
                        out.push(CoreFmtHit { byte, kind: CoreFmtKind::FmtPath });
                    } else if is(slice, i + 2, TokKind::Punct(b'{')) {
                        let end = close(slice, i + 2).unwrap_or(slice.len());
                        let mut depth = 0usize;
                        for j in i + 2..end {
                            let Some(tj) = slice.get(j) else { break };
                            match tj.kind {
                                TokKind::Punct(b'{') => depth += 1,
                                TokKind::Punct(b'}') => depth = depth.saturating_sub(1),
                                TokKind::Word
                                    if depth == 1
                                        && word(text, slice, j) == Some("fmt")
                                        && j.checked_sub(1).and_then(|p| slice.get(p)).is_some_and(|p| {
                                            matches!(p.kind, TokKind::Punct(b'{' | b','))
                                        }) =>
                                {
                                    imports = true;
                                    members.set(j, true);
                                    out.push(CoreFmtHit { byte: tj.start, kind: CoreFmtKind::FmtPath });
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        if imports {
            for (i, tok) in slice.iter().enumerate() {
                let bare = tok.kind == TokKind::Word
                    && text.get(tok.start..tok.end) == Some("fmt")
                    && is(slice, i + 1, TokKind::Path)
                    && (i == 0 || !is(slice, i - 1, TokKind::Path))
                    && members.get(i) == Some(false);
                if bare {
                    out.push(CoreFmtHit { byte: tok.start, kind: CoreFmtKind::FmtPath });
                }
            }
        }

        members.free();
        toks.free();
    }
}

/// Pure-syntax scanner for binary magic byte literals (`b"BZ..."`, `b"BLZ..."`, and `const *MAGIC*`
/// byte string literals) outside `#[cfg(test)]` / `#[test]` items (replaces `scripts/src/bin/magic.rs`).
pub mod magic {
    use super::*;

    /// One decoded magic literal site inside a file, indexing into [`ScanColumns::data`].
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct MagicHit {
        pub byte: usize,
        pub data_start: usize,
        pub data_end: usize,
    }

    /// Flat arena-allocated magic hits for one file.
    pub type MagicOut<'a> = LintOutput<'a, ScanColumns<MagicHit>>;

    impl MagicOut<'_> {
        #[inline]
        pub fn bytes_of(&self, hit: MagicHit) -> &[u8] {
            self.data.as_slice().get(hit.data_start..hit.data_end).unwrap_or(&[])
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum ByteStrKind {
        ByteStr,
        RawByteStr(u8),
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum TokKind {
        Ident,
        Literal,
        Punct,
        Other,
    }

    #[derive(Clone, Copy)]
    struct Tok {
        kind: TokKind,
        start: usize,
        end: usize,
        byte_str: Option<ByteStrKind>,
    }

    #[inline]
    fn tok_text<'t>(text: &'t str, tok: Tok) -> &'t str {
        text.get(tok.start..tok.end).unwrap_or("")
    }

    fn hex_val(b: u8) -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            b'A'..=b'F' => Some(b - b'A' + 10),
            _ => None,
        }
    }

    fn decode_byte_str_into(raw: &str, kind: ByteStrKind, out: &mut Vec<u8>) -> Option<(usize, usize)> using alloc: Alloc<'_> {
        let start = out.len();
        match kind {
            ByteStrKind::RawByteStr(hashes) => {
                let h = usize::from(hashes);
                let prefix = 3 + h;
                let suffix = 1 + h;
                let inner = raw.get(prefix..raw.len().checked_sub(suffix)?)?;
                out.extend_from_slice(inner.as_bytes());
                Some((start, out.len()))
            }
            ByteStrKind::ByteStr => {
                let inner = raw.strip_prefix("b\"")?.strip_suffix('"')?;
                let bytes = inner.as_bytes();
                let mut i = 0usize;
                while let Some(&b) = bytes.get(i) {
                    if b == b'\\' {
                        i += 1;
                        let Some(&esc) = bytes.get(i) else {
                            out.truncate(start);
                            return None;
                        };
                        match esc {
                            b'n' => out.push(b'\n'),
                            b'r' => out.push(b'\r'),
                            b't' => out.push(b'\t'),
                            b'\\' => out.push(b'\\'),
                            b'0' => out.push(0),
                            b'\'' => out.push(b'\''),
                            b'"' => out.push(b'"'),
                            b'x' => {
                                let (Some(&b1), Some(&b2)) = (bytes.get(i + 1), bytes.get(i + 2)) else {
                                    out.truncate(start);
                                    return None;
                                };
                                let (Some(h1), Some(h2)) = (hex_val(b1), hex_val(b2)) else {
                                    out.truncate(start);
                                    return None;
                                };
                                out.push((h1 << 4) | h2);
                                i += 2;
                            }
                            b'\n' => {
                                while bytes
                                    .get(i + 1)
                                    .is_some_and(|c| matches!(c, b' ' | b'\t' | b'\r' | b'\n'))
                                {
                                    i += 1;
                                }
                            }
                            _ => {
                                out.truncate(start);
                                return None;
                            }
                        }
                        i += 1;
                    } else {
                        out.push(b);
                        i += 1;
                    }
                }
                Some((start, out.len()))
            }
        }
    }

    fn closing_bracket(toks: &[Tok], text: &str, open: usize) -> Option<usize> {
        let mut depth = 0usize;
        let mut j = open;
        while let Some(&t) = toks.get(j) {
            if t.kind == TokKind::Punct {
                match tok_text(text, t) {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => {
                        depth = depth.checked_sub(1)?;
                        if depth == 0 {
                            return Some(j);
                        }
                    }
                    _ => {}
                }
            }
            j += 1;
        }
        None
    }

    fn is_test_attr(toks: &[Tok], text: &str, attr_open: usize, attr_close: usize) -> bool {
        let Some(slice) = toks.get(attr_open + 1..attr_close) else { return false };
        let Some(&first_tok) = slice.first() else { return false };
        let first = tok_text(text, first_tok);
        if first == "test" && slice.len() == 1 {
            return true;
        }
        if slice.last().is_some_and(|&t| tok_text(text, t) == "test")
            && slice.len() >= 3
            && slice.iter().any(|&t| tok_text(text, t) == ":")
        {
            return true;
        }
        if first == "cfg" && slice.get(1).is_some_and(|&t| tok_text(text, t) == "(") {
            let mut idx = 2usize;
            if slice.get(idx).is_some_and(|&t| tok_text(text, t) == "test") {
                return true;
            }
            if slice.get(idx).is_some_and(|&t| tok_text(text, t) == "all")
                && slice.get(idx + 1).is_some_and(|&t| tok_text(text, t) == "(")
            {
                idx += 2;
                while let Some(&t) = slice.get(idx) {
                    let s = tok_text(text, t);
                    if s == "test" {
                        return true;
                    }
                    if s == "not"
                        && let Some(c) = closing_bracket(toks, text, attr_open + 1 + idx + 1)
                    {
                        idx = c.saturating_sub(attr_open + 1);
                    }
                    idx += 1;
                }
            }
        }
        false
    }

    fn skip_item(toks: &[Tok], text: &str, start: usize) -> usize {
        let mut k = start;
        while toks.get(k).is_some_and(|&t| tok_text(text, t) == "#")
            && toks.get(k + 1).is_some_and(|&t| tok_text(text, t) == "[")
        {
            let Some(end) = closing_bracket(toks, text, k + 1) else {
                return toks.len();
            };
            k = end + 1;
        }
        while let Some(&t) = toks.get(k) {
            match tok_text(text, t) {
                ";" => return k + 1,
                "{" => return closing_bracket(toks, text, k).map_or(toks.len(), |c| c + 1),
                "(" | "[" => {
                    k = closing_bracket(toks, text, k).map_or(toks.len(), |c| c + 1);
                    continue;
                }
                _ => {}
            }
            k += 1;
        }
        toks.len()
    }

    fn push_unique(
        byte: usize,
        start: usize,
        end: usize,
        hits: &mut Vec<MagicHit>,
        data: &mut Vec<u8>,
    ) using alloc: Alloc<'_> {
        let dup = {
            let d = data.as_slice();
            let candidate = d.get(start..end).unwrap_or(&[]);
            hits.iter().any(|h| d.get(h.data_start..h.data_end).unwrap_or(&[]) == candidate)
        };
        if dup {
            data.truncate(start);
            return;
        }
        hits.push(MagicHit { byte, data_start: start, data_end: end });
    }

    /// Scans `text` for non-test `b"BZ..."` / `b"BLZ..."` literals and `const *MAGIC*` byte
    /// string literals (`len >= 4`), deduplicated per file by exact byte content.
    pub fn scan<'a>(text: &str, alloc: Alloc<'a>) -> MagicOut<'a> {
        with alloc = alloc {
            let mut out = LintOutput::keep(ScanColumns { hits: Vec::new(), data: Vec::new() }, alloc);
            scan_into(text, out.columns_mut());
            out
        }
    }

    fn scan_into(text: &str, out: &mut ScanColumns<MagicHit>) using alloc: Alloc<'_> {
        let mut toks = Vec::<Tok>::new();
        let mut offset = 0usize;
        for raw in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
            let start = offset;
            let end = offset + raw.len.widen_to::<usize>();
            offset = end;
            match raw.kind {
                TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => {
                    continue;
                }
                TokenKind::Ident | TokenKind::RawIdent => {
                    toks.push(Tok { kind: TokKind::Ident, start, end, byte_str: None });
                }
                TokenKind::Literal { kind, .. } => {
                    let byte_str = match kind {
                        LiteralKind::ByteStr { terminated: true } => Some(ByteStrKind::ByteStr),
                        LiteralKind::RawByteStr { n_hashes: Some(n) } => Some(ByteStrKind::RawByteStr(n)),
                        _ => None,
                    };
                    toks.push(Tok { kind: TokKind::Literal, start, end, byte_str });
                }
                TokenKind::Pound
                | TokenKind::OpenBracket
                | TokenKind::CloseBracket
                | TokenKind::OpenBrace
                | TokenKind::CloseBrace
                | TokenKind::OpenParen
                | TokenKind::CloseParen
                | TokenKind::Semi
                | TokenKind::Eq
                | TokenKind::Bang
                | TokenKind::Colon
                | TokenKind::Comma => {
                    toks.push(Tok { kind: TokKind::Punct, start, end, byte_str: None });
                }
                _ => {
                    toks.push(Tok { kind: TokKind::Other, start, end, byte_str: None });
                }
            }
        }

        let slice = toks.as_slice();
        let ScanColumns { hits, data } = out;
        let mut i = 0usize;
        while let Some(&tok) = slice.get(i) {
            let s = tok_text(text, tok);
            if s == "#"
                && slice.get(i + 1).is_some_and(|&t| tok_text(text, t) == "[")
                && let Some(attr_end) = closing_bracket(slice, text, i + 1)
            {
                if is_test_attr(slice, text, i + 1, attr_end) {
                    i = skip_item(slice, text, attr_end + 1);
                    continue;
                }
                i = attr_end + 1;
                continue;
            }
            if tok.kind == TokKind::Ident
                && s == "const"
                && let Some(&name_tok) = slice.get(i + 1)
                && name_tok.kind == TokKind::Ident
                && tok_text(text, name_tok).contains("MAGIC")
            {
                let mut k = i + 2;
                let mut depth = 0usize;
                let mut saw_eq = false;
                while let Some(&kt) = slice.get(k) {
                    let ks = tok_text(text, kt);
                    match ks {
                        "(" | "[" | "{" => depth += 1,
                        ")" | "]" | "}" => depth = depth.saturating_sub(1),
                        ";" if depth == 0 => break,
                        "=" if depth == 0 => saw_eq = true,
                        _ if saw_eq => {
                            if let Some(bs_kind) = kt.byte_str
                                && let Some((ds, de)) = decode_byte_str_into(ks, bs_kind, data)
                            {
                                if de.saturating_sub(ds) >= 4 {
                                    push_unique(kt.start, ds, de, hits, data);
                                } else {
                                    data.truncate(ds);
                                }
                            }
                        }
                        _ => {}
                    }
                    k += 1;
                }
                i = k + 1;
                continue;
            }
            if let Some(bs_kind) = tok.byte_str
                && let Some((ds, de)) = decode_byte_str_into(s, bs_kind, data)
            {
                let is_blaze = data
                    .as_slice()
                    .get(ds..de)
                    .is_some_and(|b| b.len() >= 4 && (b.starts_with(b"BZ") || b.starts_with(b"BLZ")));
                if is_blaze {
                    push_unique(tok.start, ds, de, hits, data);
                } else {
                    data.truncate(ds);
                }
            }
            i += 1;
        }

        toks.free();
    }
}

/// Closed-vocabulary string literal scanner (`BLAZE_*`/`CARGO_*` env vars, `--flag-name` CLI
/// flags, and Rust target triples) outside attributes and `extern "..."` ABIs.
pub mod vocab {
    use super::*;

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    #[repr(u8)]
    pub enum VocabKind {
        Env = 1,
        Flag = 2,
        Triple = 3,
    }

    impl VocabKind {
        #[inline]
        pub const fn as_str(self) -> &'static str {
            match self {
                VocabKind::Env => "env",
                VocabKind::Flag => "flag",
                VocabKind::Triple => "triple",
            }
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct VocabHit {
        pub byte: usize,
        pub kind: VocabKind,
        pub text_start: usize,
        pub text_end: usize,
    }

    pub type VocabOut<'a> = LintOutput<'a, ScanColumns<VocabHit>>;

    impl VocabOut<'_> {
        #[inline]
        pub fn bytes_of(&self, hit: VocabHit) -> &[u8] {
            self.data.as_slice().get(hit.text_start..hit.text_end).unwrap_or(&[])
        }
    }

    pub fn classify_vocab_literal(s: &str) -> Option<VocabKind> {
        if (s.starts_with("BLAZE_") || s.starts_with("CARGO_"))
            && s.len() > 6
            && s.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        {
            return Some(VocabKind::Env);
        }
        if let Some(rest) = s.strip_prefix("--")
            && rest.len() >= 2
            && rest.bytes().next().is_some_and(|b| b.is_ascii_lowercase())
            && !rest.ends_with('-')
            && !rest.contains("--")
            && rest.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        {
            return Some(VocabKind::Flag);
        }
        if is_target_triple_literal(s) {
            return Some(VocabKind::Triple);
        }
        None
    }

    fn is_target_triple_literal(s: &str) -> bool {
        const ARCHS: [&str; 17] = [
            "aarch64", "x86_64", "arm64", "armv7", "i686", "i586", "riscv32", "riscv64", "wasm32",
            "wasm64", "powerpc64", "powerpc64le", "s390x", "loongarch64", "mips64", "sparc64",
            "nvptx64",
        ];
        const VENDORS_OR_OS: [&str; 14] = [
            "apple", "unknown", "pc", "linux", "darwin", "windows", "freebsd", "none", "wasi",
            "emscripten", "redox", "fuchsia", "ios", "macos",
        ];
        let mut parts = s.split('-');
        let Some(arch) = parts.next() else { return false };
        if !ARCHS.contains(&arch) {
            return false;
        }
        let Some(second) = parts.next() else { return false };
        let Some(third) = parts.next() else { return false };
        let fourth = parts.next();
        if parts.next().is_some() {
            return false;
        }
        let valid_part = |p: &str| {
            !p.is_empty() && p.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
        };
        if !valid_part(second) || !valid_part(third) || fourth.is_some_and(|f| !valid_part(f)) {
            return false;
        }
        VENDORS_OR_OS.contains(&second) || VENDORS_OR_OS.contains(&third)
    }

    #[derive(Clone, Copy)]
    enum StrLitKind {
        Str,
        ByteStr,
        CStr,
        RawStr(u8),
        RawByteStr(u8),
        RawCStr(u8),
    }

    fn unquote_vocab_literal(raw: &str, kind: StrLitKind, suffix_start: u32) -> Option<&str> {
        let end = suffix_start.widen_to::<usize>().min(raw.len());
        if !raw.is_char_boundary(end) {
            return None;
        }
        let lit = raw.get(..end)?;
        match kind {
            StrLitKind::RawStr(n) | StrLitKind::RawByteStr(n) | StrLitKind::RawCStr(n) => {
                let lead = if matches!(kind, StrLitKind::RawStr(_)) { 1usize } else { 2usize };
                let hashes = usize::from(n);
                let prefix = lead + hashes + 1;
                let suffix = 1 + hashes;
                let stop = lit.len().checked_sub(suffix)?;
                lit.get(prefix..stop)
            }
            StrLitKind::Str | StrLitKind::ByteStr | StrLitKind::CStr => {
                let prefix = if matches!(kind, StrLitKind::Str) { 1usize } else { 2usize };
                let stop = lit.len().checked_sub(1)?;
                let inner = lit.get(prefix..stop)?;
                if inner.contains('\\') {
                    return None;
                }
                Some(inner)
            }
        }
    }

    /// Scans `text` for closed-vocabulary string literals outside attributes and `extern "..."`.
    pub fn scan<'a>(text: &str, alloc: Alloc<'a>) -> VocabOut<'a> {
        with alloc = alloc {
            let mut out = LintOutput::keep(ScanColumns { hits: Vec::new(), data: Vec::new() }, alloc);
            scan_into(text, out.columns_mut());
            out
        }
    }

    fn scan_into(text: &str, out: &mut ScanColumns<VocabHit>) using alloc: Alloc<'_> {
        #[derive(Clone, Copy)]
        struct Tok {
            kind: TokenKind,
            start: usize,
            end: usize,
            lit: Option<(StrLitKind, u32)>,
        }

        let mut toks = Vec::<Tok>::new();
        let mut pos = 0usize;
        for t in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
            let start = pos;
            let end = pos + t.len.widen_to::<usize>();
            pos = end;
            if matches!(
                t.kind,
                TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
            ) {
                continue;
            }
            let lit = match t.kind {
                TokenKind::Literal { kind, suffix_start } => {
                    let sk = match kind {
                        LiteralKind::Str { terminated: true } => Some(StrLitKind::Str),
                        LiteralKind::ByteStr { terminated: true } => Some(StrLitKind::ByteStr),
                        LiteralKind::CStr { terminated: true } => Some(StrLitKind::CStr),
                        LiteralKind::RawStr { n_hashes: Some(n) } => Some(StrLitKind::RawStr(n)),
                        LiteralKind::RawByteStr { n_hashes: Some(n) } => Some(StrLitKind::RawByteStr(n)),
                        LiteralKind::RawCStr { n_hashes: Some(n) } => Some(StrLitKind::RawCStr(n)),
                        _ => None,
                    };
                    sk.map(|k| (k, suffix_start))
                }
                _ => None,
            };
            toks.push(Tok { kind: t.kind, start, end, lit });
        }

        let slice = toks.as_slice();
        let ScanColumns { hits, data } = out;
        let mut i = 0usize;
        while let Some(&tok) = slice.get(i) {
            if tok.kind == TokenKind::Pound {
                let mut next = i + 1;
                if slice.get(next).is_some_and(|t| t.kind == TokenKind::Bang) {
                    next += 1;
                }
                if slice.get(next).is_some_and(|t| t.kind == TokenKind::OpenBracket) {
                    let mut depth = 0usize;
                    let mut j = next;
                    let mut closed = None;
                    while let Some(tj) = slice.get(j) {
                        match tj.kind {
                            TokenKind::OpenBracket | TokenKind::OpenParen | TokenKind::OpenBrace => depth += 1,
                            TokenKind::CloseBracket | TokenKind::CloseParen | TokenKind::CloseBrace => {
                                depth = depth.saturating_sub(1);
                                if depth == 0 {
                                    closed = Some(j);
                                    break;
                                }
                            }
                            _ => {}
                        }
                        j += 1;
                    }
                    if let Some(close) = closed {
                        i = close + 1;
                        continue;
                    }
                }
            }

            if let Some((skind, suffix_start)) = tok.lit {
                let is_extern_abi = i.checked_sub(1).and_then(|p| slice.get(p)).is_some_and(|prev| {
                    prev.kind == TokenKind::Ident && text.get(prev.start..prev.end) == Some("extern")
                });
                if !is_extern_abi
                    && let Some(raw) = text.get(tok.start..tok.end)
                    && let Some(inner) = unquote_vocab_literal(raw, skind, suffix_start)
                    && let Some(kind) = classify_vocab_literal(inner)
                {
                    let text_start = data.len();
                    data.extend_from_slice(inner.as_bytes());
                    let text_end = data.len();
                    hits.push(VocabHit { byte: tok.start, kind, text_start, text_end });
                }
            }
            i += 1;
        }

        toks.free();
    }
}

#[cfg(test)]
mod tests {
    use super::{core_fmt, magic, vocab};

    #[test]
    fn core_fmt_scan_detects_all_five_columns() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"use core::fmt;
#[derive(Debug)]
struct A;
impl fmt::Display for A {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "a") }
}
fn p() { panic!("bare"); panic!("x = {x}"); }
"#;
        let hits = core_fmt::scan(src, alloc);
        let has = |kind| hits.iter().any(|hit| hit.kind == kind);
        assert!(has(core_fmt::CoreFmtKind::Display));
        assert!(has(core_fmt::CoreFmtKind::DebugDerive));
        assert!(has(core_fmt::CoreFmtKind::Macro));
        assert!(has(core_fmt::CoreFmtKind::FmtPath));
        assert_eq!(hits.iter().filter(|h| h.kind == core_fmt::CoreFmtKind::Macro).count(), 2);
    }

    #[test]
    fn magic_scan_finds_blaze_and_const_magic_outside_tests() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"
pub const A_MAGIC: [u8; 4] = *b"BZAA";
pub const CUSTOM_MAGIC: [u8; 4] = *b"CUST";
#[cfg(test)]
mod tests { const IGNORED: [u8; 4] = *b"BZXX"; }
"#;
        let out = magic::scan(src, alloc);
        assert_eq!(out.hits.len(), 2);
        assert_eq!(out.bytes_of(out.hits[0]), b"BZAA");
        assert_eq!(out.bytes_of(out.hits[1]), b"CUST");
    }

    #[test]
    fn vocab_scanner_matches_env_flag_triple_and_skips_attrs() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"
#[doc = "BLAZE_IN_ATTR"]
extern "C" fn abi() {}
fn f() {
    let _ = ("BLAZE_WORKERS", "--compile-all", "aarch64-apple-darwin", "plain text");
}
"#;
        let out = vocab::scan(src, alloc);
        let got = out.hits.iter().map(|&h| (h.kind, out.bytes_of(h)));
        assert!(got.eq([
            (vocab::VocabKind::Env, b"BLAZE_WORKERS".as_slice()),
            (vocab::VocabKind::Flag, b"--compile-all".as_slice()),
            (vocab::VocabKind::Triple, b"aarch64-apple-darwin".as_slice()),
        ]));
    }
}
