#![blaze::spelling_table = "syntax-level core::fmt names and closed-vocabulary target triple tokens"]
//! Pure single-pass token scanners backed by `blaze_lex::tokenize` for workspace-wide checks
//! (`core_fmt`, binary `magic` header uniqueness, and closed-vocabulary `vocab` literals).
//!
//! `#![no_std]`, `#![forbid(unsafe_code)]`, explicit allocator only.

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::{Alloc, DropWith, cap::Vec};
use bstd::int::Int as _;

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

/// Resolve balanced groups once. A failed lookup on malformed input must not
/// rescan the whole suffix at every nested opener.
#[derive(Clone, Copy)]
struct SourceToken {
    kind: TokenKind,
    start: usize,
    end: usize,
    close: Option<usize>,
}

fn source_tokens(text: &str) -> Vec<SourceToken> using alloc: Alloc<'_> {
    let mut toks = Vec::<SourceToken>::new();
    let mut opens = Vec::<usize>::new();
    let mut offset = 0usize;
    for raw in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = offset;
        offset += raw.len.widen_to::<usize>();
        if matches!(raw.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        let at = toks.len();
        if matches!(raw.kind, TokenKind::OpenParen | TokenKind::OpenBrace | TokenKind::OpenBracket) {
            opens.push(at);
        } else if matches!(raw.kind, TokenKind::CloseParen | TokenKind::CloseBrace | TokenKind::CloseBracket) {
            if let Some(open) = opens.pop() {
                toks.as_mut_slice()[open].close = Some(at);
            }
        }
        toks.push(SourceToken { kind: raw.kind, start, end: offset, close: None });
    }
    opens.free();
    toks
}

/// Both scanners use pre-paired groups. Descend only through positive conjunctions,
/// skipping entire `not` and `any` inputs. Nested `all` needs no recursion or stack.
pub(crate) fn test_attribute<'a>(
    mut head: usize,
    close: usize,
    inner: bool,
    token: impl Fn(usize) -> Option<&'a str>,
    closing: impl Fn(usize) -> Option<usize>,
) -> Option<crate::TestBits> {
    if head >= close {
        return None;
    }
    if token(head) == Some("cfg") && token(head + 1) == Some("(") && closing(head + 1) == Some(close - 1) {
        let mut at = head + 2;
        while at < close - 1 {
            match token(at)? {
                "test" if matches!(token(at + 1), Some("," | ")")) => return Some(crate::TestBits::CFG),
                "all" if token(at + 1) == Some("(") => at += 2,
                "," | ")" => at += 1,
                _ => {
                    // Skip the whole predicate, including key/value pairs and subgroups.
                    while at < close - 1 && !matches!(token(at), Some("," | ")")) {
                        at = closing(at).unwrap_or(at) + 1;
                    }
                }
            }
        }
        return None;
    }
    if inner {
        return None;
    }
    while head + 2 < close && token(head + 1) == Some(":") && token(head + 2) == Some(":") {
        head += 3;
    }
    (token(head) == Some("test") && (head + 1 == close || token(head + 1) == Some("(")))
        .then_some(crate::TestBits::ATTR)
}

/// Pure-syntax scanner for `core::fmt` usage outside `crates/blaze-text/src/adapt*`
/// (replaces the standalone tokenizer formerly in `scripts/src/bin/fmts.rs`).
pub mod core_fmt {
    use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
    use blaze_own::{Alloc, cap::Vec};
    use bstd::int::Int as _;

    use crate::LintOutput;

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
        // A closing token always has a positive index.
        close: usize,
    }

    fn lex(text: &str) -> Vec<Tok> using alloc: Alloc<'_> {
        let mut out = Vec::<Tok>::new();
        let mut opens = Vec::<usize>::new();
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
                        .filter(|p| p.kind == TokKind::Punct(b':') && p.end == start)
                    {
                        prev.kind = TokKind::Path;
                        prev.end = end;
                        continue;
                    }
                    TokKind::Punct(b':')
                }
                TokenKind::Gt => {
                    if let Some(prev) = out.as_mut_slice().last_mut()
                        .filter(|p| matches!(p.kind, TokKind::Punct(b'-' | b'=')) && p.end == start)
                    {
                        prev.kind = TokKind::Arrow;
                        prev.end = end;
                        continue;
                    }
                    TokKind::Punct(b'>')
                }
                TokenKind::Frontmatter { .. } | TokenKind::InvalidIdent | TokenKind::ForcedKeywordIdent
                | TokenKind::UnknownPrefix | TokenKind::UnknownPrefixLifetime | TokenKind::GuardedStrPrefix
                | TokenKind::Semi | TokenKind::Comma | TokenKind::Dot | TokenKind::OpenParen
                | TokenKind::CloseParen | TokenKind::OpenBrace | TokenKind::CloseBrace
                | TokenKind::OpenBracket | TokenKind::CloseBracket | TokenKind::At | TokenKind::Pound
                | TokenKind::Tilde | TokenKind::Question | TokenKind::Dollar | TokenKind::Eq
                | TokenKind::Bang | TokenKind::Lt | TokenKind::Minus | TokenKind::And | TokenKind::Or
                | TokenKind::Plus | TokenKind::Star | TokenKind::Slash | TokenKind::Caret
                | TokenKind::Percent | TokenKind::Unknown | TokenKind::Eof => {
                    let Some(&b) = bytes.get(start) else { continue };
                    if !b.is_ascii() || b.is_ascii_whitespace() {
                        continue;
                    }
                    TokKind::Punct(b)
                }
            };
            let at = out.len();
            // Angle brackets are only followed by impl_trait. A comparison '<'
            // inside a delimited expression must never consume its closing brace.
            match kind {
                TokKind::Punct(b'(' | b'[' | b'{' | b'<') => opens.push(at),
                TokKind::Punct(b')' | b']' | b'}' | b'>') => {
                    let angle = kind == TokKind::Punct(b'>');
                    while let Some(&open) = opens.as_slice().last() {
                        let opening_angle = out.as_slice()[open].kind == TokKind::Punct(b'<');
                        if angle && !opening_angle {
                            break;
                        }
                        opens.truncate(opens.len() - 1);
                        if angle == opening_angle {
                            out.as_mut_slice()[open].close = at;
                            break;
                        }
                    }
                }
                TokKind::Word | TokKind::Str | TokKind::Path | TokKind::Arrow | TokKind::Punct(_) => {}
            }
            out.push(Tok { kind, start, end, close: 0 });
        }
        opens.free();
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

    /// Visit direct children only. Every token belongs to at most one group.
    fn children(toks: &[Tok], open: usize) -> impl Iterator<Item = usize> + '_ {
        let end = toks[open].close;
        let mut at = open + 1;
        core::iter::from_fn(move || {
            if at >= end {
                return None;
            }
            let i = at;
            let t = toks[i];
            at = if t.close > i && matches!(t.kind, TokKind::Punct(b'(' | b'[' | b'{')) {
                t.close + 1
            } else {
                i + 1
            };
            Some(i)
        })
    }

    fn names_fmt(text: &str, toks: &[Tok], start: usize, i: usize) -> bool {
        let mut count = 0usize;
        let mut j = i;
        // A leading `::` cannot reach back through the header to consume `impl`.
        while j >= start + 2 && is(toks, j - 1, TokKind::Path) {
            let Some(seg) = word(text, toks, j - 2) else { break };
            match count {
                0 if seg == "fmt" => {}
                1 if ROOTS.contains(&seg) => {}
                _ => return false,
            }
            count += 1;
            j -= 2;
        }
        true
    }

    fn impl_trait(text: &str, toks: &[Tok], i: usize) -> Option<usize> {
        let mut j = i + 1;
        let mut last = None;
        while let Some(t) = toks.get(j) {
            match t.kind {
                TokKind::Punct(b'{' | b';' | b')' | b']' | b'}' | b'>' | b',') => return None,
                TokKind::Punct(b'(' | b'[' | b'<') => {
                    if t.close == 0 {
                        return None;
                    }
                    j = t.close;
                }
                TokKind::Word => match word(text, toks, j) {
                    Some("for") if !is(toks, j + 1, TokKind::Punct(b'<')) => return last,
                    Some("where" | "impl") | None => return None,
                    Some(_) => last = Some(j),
                },
                TokKind::Str | TokKind::Path | TokKind::Arrow | TokKind::Punct(_) => {}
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
        if toks[open].close == 0 {
            return false;
        }
        if children(toks, open).any(|j| is(toks, j, TokKind::Punct(b','))) {
            return true;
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
                            None | Some(_) => None,
                        };
                        if let Some(kind) = kind.filter(|_| names_fmt(text, slice, i + 1, at)) {
                            out.push(CoreFmtHit { byte, kind });
                        }
                    }
                }
                "derive" if is(slice, i + 1, TokKind::Punct(b'(')) => {
                    for j in children(slice, i + 1) {
                        if word(text, slice, j) == Some("Debug") && names_fmt(text, slice, i + 2, j) {
                            out.push(CoreFmtHit { byte: slice[j].start, kind: CoreFmtKind::DebugDerive });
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
                        for j in children(slice, i + 2) {
                            if word(text, slice, j) == Some("fmt")
                                && matches!(slice[j - 1].kind, TokKind::Punct(b'{' | b','))
                            {
                                imports = true;
                                members.set(j, true);
                                out.push(CoreFmtHit { byte: slice[j].start, kind: CoreFmtKind::FmtPath });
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
    use blaze_lex::{LiteralKind, TokenKind};
    use blaze_own::{Alloc, cap::Vec};

    use super::{ScanColumns, SourceToken, source_tokens};
    use crate::LintOutput;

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

    fn tok_text(text: &str, tok: SourceToken) -> &str {
        text.get(tok.start..tok.end).unwrap_or("")
    }

    fn byte_str(tok: SourceToken) -> Option<ByteStrKind> {
        let TokenKind::Literal { kind, .. } = tok.kind else { return None };
        match kind {
            LiteralKind::ByteStr { terminated: true } => Some(ByteStrKind::ByteStr),
            LiteralKind::RawByteStr { n_hashes: Some(n) } => Some(ByteStrKind::RawByteStr(n)),
            LiteralKind::ByteStr { terminated: false } | LiteralKind::RawByteStr { n_hashes: None }
            | LiteralKind::Str { .. } | LiteralKind::RawStr { .. } | LiteralKind::Char { .. }
            | LiteralKind::CStr { .. } | LiteralKind::RawCStr { .. } | LiteralKind::Byte { .. }
            | LiteralKind::Int { .. } | LiteralKind::Float { .. } => None,
        }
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

    /// An inner attribute applies through the containing block or the end of the file.
    fn after_scope(toks: &[SourceToken], mut at: usize) -> usize {
        while let Some(t) = toks.get(at) {
            if t.kind == TokenKind::CloseBrace {
                return at + 1;
            }
            at = t.close.unwrap_or(at) + 1;
        }
        at
    }

    fn skip_item(toks: &[SourceToken], text: &str, start: usize) -> usize {
        let mut k = start;
        while toks.get(k).is_some_and(|&t| tok_text(text, t) == "#")
            && toks.get(k + 1).is_some_and(|&t| tok_text(text, t) == "[")
        {
            let Some(end) = toks.get(k + 1).and_then(|t| t.close) else {
                return toks.len();
            };
            k = end + 1;
        }
        while let Some(&t) = toks.get(k) {
            match tok_text(text, t) {
                ";" => return k + 1,
                // Effect and capability groups belong to the signature.
                "{" if k == start || !toks.get(k - 1)
                    .is_some_and(|&prev| matches!(tok_text(text, prev), "/" | "using")) =>
                {
                    return t.close.map_or(toks.len(), |c| c + 1);
                }
                "(" | "[" | "{" => {
                    k = t.close.map_or(toks.len(), |c| c + 1);
                    continue;
                }
                _ => {}
            }
            k += 1;
        }
        toks.len()
    }

    /// Group equal byte strings, keep their earliest offsets, then compact in
    /// source order. Comparing lengths first bounds comparisons of long prefixes
    /// to candidates in the same size class.
    fn deduplicate(hits: &mut Vec<MagicHit>, data: &mut Vec<u8>) {
        if hits.len() < 2 {
            return;
        }
        let bytes = data.as_slice();
        let key = |h: &MagicHit| (h.data_end - h.data_start, &bytes[h.data_start..h.data_end]);
        hits.as_mut_slice().sort_unstable_by_key(|h| (key(h), h.byte));
        let mut prev = None;
        hits.retain_mut(|h| {
            let current = key(h);
            let keep = prev != Some(current);
            prev = Some(current);
            keep
        });
        hits.as_mut_slice().sort_unstable_by_key(|h| h.byte);
        let mut next = 0;
        for h in hits.as_mut_slice() {
            let len = h.data_end - h.data_start;
            if next != h.data_start {
                data.as_mut_slice().copy_within(h.data_start..h.data_end, next);
            }
            h.data_start = next;
            next += len;
            h.data_end = next;
        }
        data.truncate(next);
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
        let toks = source_tokens(text);
        let slice = toks.as_slice();
        let ScanColumns { hits, data } = out;
        let mut i = 0usize;
        while let Some(&tok) = slice.get(i) {
            let s = tok_text(text, tok);
            if s == "#" {
                let inner = slice.get(i + 1).is_some_and(|t| t.kind == TokenKind::Bang);
                let open = i + 1 + usize::from(inner);
                if let Some(attr_end) = slice.get(open)
                    .filter(|t| t.kind == TokenKind::OpenBracket)
                    .and_then(|t| t.close)
                {
                    i = if super::test_attribute(
                        open + 1, attr_end, inner,
                        |at| slice.get(at).map(|&t| tok_text(text, t)),
                        |at| slice.get(at).and_then(|t| t.close),
                    ).is_some() {
                        if inner {
                            after_scope(slice, attr_end + 1)
                        } else {
                            skip_item(slice, text, attr_end + 1)
                        }
                    } else {
                        attr_end + 1
                    };
                    continue;
                }
            }
            if s == "const" && slice.get(i + 1).is_some_and(|&name| {
                matches!(name.kind, TokenKind::Ident | TokenKind::RawIdent)
                    && tok_text(text, name).contains("MAGIC")
            }) {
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
                            if let Some((ds, de)) = byte_str(kt).and_then(|kind| decode_byte_str_into(ks, kind, data)) {
                                if de.saturating_sub(ds) >= 4 {
                                    hits.push(MagicHit { byte: kt.start, data_start: ds, data_end: de });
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
            if let Some((ds, de)) = byte_str(tok).and_then(|kind| decode_byte_str_into(s, kind, data)) {
                let is_blaze = data
                    .as_slice()
                    .get(ds..de)
                    .is_some_and(|b| b.len() >= 4 && (b.starts_with(b"BZ") || b.starts_with(b"BLZ")));
                if is_blaze {
                    hits.push(MagicHit { byte: tok.start, data_start: ds, data_end: de });
                } else {
                    data.truncate(ds);
                }
            }
            i += 1;
        }

        toks.free();
        deduplicate(hits, data);
    }
}

/// Closed-vocabulary string literal scanner (`BLAZE_*`/`CARGO_*` env vars, `--flag-name` CLI
/// flags, and Rust target triples) outside attributes and `extern "..."` ABIs.
pub mod vocab {
    use blaze_lex::{LiteralKind, TokenKind};
    use blaze_own::{Alloc, cap::Vec};
    use bstd::int::Int as _;

    use super::{ScanColumns, source_tokens};
    use crate::LintOutput;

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
        if s.strip_prefix("--").is_some_and(|rest| {
            rest.len() >= 2
                && rest.bytes().next().is_some_and(|b| b.is_ascii_lowercase())
                && !rest.ends_with('-')
                && !rest.contains("--")
                && rest.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        }) {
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
        let toks = source_tokens(text);
        let slice = toks.as_slice();
        let ScanColumns { hits, data } = out;
        let mut i = 0usize;
        while let Some(&tok) = slice.get(i) {
            if tok.kind == TokenKind::Pound {
                let mut next = i + 1;
                if slice.get(next).is_some_and(|t| t.kind == TokenKind::Bang) {
                    next += 1;
                }
                if let Some(close) = slice.get(next)
                    .filter(|t| t.kind == TokenKind::OpenBracket)
                    .and_then(|t| t.close)
                {
                    i = close + 1;
                    continue;
                }
            }

            if let TokenKind::Literal { kind, suffix_start } = tok.kind {
                let skind = match kind {
                    LiteralKind::Str { terminated: true } => Some(StrLitKind::Str),
                    LiteralKind::ByteStr { terminated: true } => Some(StrLitKind::ByteStr),
                    LiteralKind::CStr { terminated: true } => Some(StrLitKind::CStr),
                    LiteralKind::RawStr { n_hashes: Some(n) } => Some(StrLitKind::RawStr(n)),
                    LiteralKind::RawByteStr { n_hashes: Some(n) } => Some(StrLitKind::RawByteStr(n)),
                    LiteralKind::RawCStr { n_hashes: Some(n) } => Some(StrLitKind::RawCStr(n)),
                    LiteralKind::Str { terminated: false } | LiteralKind::ByteStr { terminated: false }
                    | LiteralKind::CStr { terminated: false } | LiteralKind::RawStr { n_hashes: None }
                    | LiteralKind::RawByteStr { n_hashes: None } | LiteralKind::RawCStr { n_hashes: None }
                    | LiteralKind::Int { .. } | LiteralKind::Float { .. }
                    | LiteralKind::Char { .. } | LiteralKind::Byte { .. } => None,
                };
                let is_extern_abi = i.checked_sub(1).and_then(|p| slice.get(p)).is_some_and(|prev| {
                    prev.kind == TokenKind::Ident && text.get(prev.start..prev.end) == Some("extern")
                });
                let literal = skind.filter(|_| !is_extern_abi)
                    .and_then(|sk| unquote_vocab_literal(text.get(tok.start..tok.end)?, sk, suffix_start))
                    .and_then(|inner| Some((classify_vocab_literal(inner)?, inner)));
                if let Some((kind, inner)) = literal {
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
    fn absolute_fmt_impl_stops_at_the_header_boundary() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "impl ::core::fmt::Debug for X {} impl ::other::fmt::Debug for Y {}";
        let hits = core_fmt::scan(src, alloc);
        assert!(hits.iter().filter(|h| h.kind == core_fmt::CoreFmtKind::DebugImpl).map(|h| h.byte).eq([0]));
    }

    #[test]
    fn nested_groups_do_not_duplicate_or_mask_fmt_sites() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"derive(derive(Debug)) panic!(panic!("{}", x)) impl<T: Fn() -> X> Display for Y<T> {}"#;
        let hits = core_fmt::scan(src, alloc);
        assert!(hits.iter().map(|h| h.kind).eq([
            core_fmt::CoreFmtKind::DebugDerive,
            core_fmt::CoreFmtKind::Macro,
            core_fmt::CoreFmtKind::Display,
        ]));
    }

    #[test]
    fn magic_dedup_preserves_first_offsets_and_compacts_in_source_order() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r##"/* π */ br#"BZZZ"# b"BZ\x5aZ" b"BZAA" b"BZAA" b"BLZ00""##;
        let out = magic::scan(src, alloc);
        assert_eq!(out.data.as_slice(), b"BZZZBZAABLZ00");
        assert_eq!(out.hits.len(), 3);
        assert_eq!(out.hits[0].byte, "/* π */ ".len());
        assert_eq!(out.bytes_of(out.hits[1]), b"BZAA");
        assert_eq!(out.bytes_of(out.hits[2]), b"BLZ00");
    }

    #[test]
    fn inner_test_gate_ends_at_the_containing_scope() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"
mod tests {
    #![cfg(all(unix, all(test, debug_assertions)))]
    fn f() { let x = b"BZAA"; }
    const B: &[u8] = b"BZBB";
}
const C: &[u8] = b"BZCC";
"#;
        assert_eq!(magic::scan(src, alloc).data.as_slice(), b"BZCC");
        assert!(magic::scan(r#"#![cfg(test)] const A: &[u8] = b"BZAA";"#, alloc).hits.is_empty());
    }

    #[test]
    fn magic_skips_test_bodies_after_signature_groups() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"
#[cfg(test)] fn f() / {block} { let x = b"BZAA"; }
#[test] fn g() using {fs} { let y = b"BZBB"; }
#[cfg(test)] fn h() using {fs} / {block} { let z = b"BZCC"; }
fn production() { let x = b"BZDD"; }
"#;
        assert_eq!(magic::scan(src, alloc).data.as_slice(), b"BZDD");
    }

    #[test]
    fn magic_does_not_skip_production_alternatives() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"
#[cfg(all(unix, any(test, feature = "prod")))] const A: &[u8] = b"BZAA";
#[cfg(all(unix, all(test, debug_assertions)))] const B: &[u8] = b"BZBB";
"#;
        let out = magic::scan(src, alloc);
        assert_eq!(out.data.as_slice(), b"BZAA");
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
