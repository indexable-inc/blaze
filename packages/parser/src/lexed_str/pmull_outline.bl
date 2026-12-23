//! Structural Rust scan. The public byte scan needs only opaque regions and braces.
//! The parser's checked scan also watches recovery points and uses its existing
//! special-token classifier to validate literals before committing a lazy body.

use super::super::{legacy_c_prefix, opaque_literal, script_prefix};
use super::{Classes, LexedStr, NEWLINE, block_end};
use crate::Edition;
use core::ops::Range;
use rustc_lexer::{Cursor, FrontmatterAllowed};

#[derive(Default)]
pub(super) struct Depth {
    level: usize,
    open: usize,
}

impl Depth {
    #[inline(always)]
    pub(super) fn brace(&mut self, byte: u8, at: usize) -> Option<Range<u32>> {
        if byte == b'{' {
            if self.level == 0 {
                self.open = at;
            }
            self.level += 1;
        } else if self.level != 0 {
            self.level -= 1;
            if self.level == 0 {
                let (Ok(start), Ok(end)) = (u32::try_from(self.open), u32::try_from(at.checked_add(1)?)) else {
                    return None;
                };
                return Some(start..end);
            }
        }
        None
    }
}

/// Low half of the carryless product with all ones. Each round doubles
/// the number of preceding bits included in the inclusive parity.
#[inline(always)]
fn prefix_xor_u64(mut x: u64) -> u64 {
    x ^= x << 1;
    x ^= x << 2;
    x ^= x << 4;
    x ^= x << 8;
    x ^= x << 16;
    x ^= x << 32;
    x
}

/// The checked lexer may erase whole pairs of plain strings when there are
/// no competing special tokens. Leave escapes, prefixes, suffixes, bare CR
/// checks and cross-block pairs to the validating lexer.
#[inline]
pub(super) fn plain_strings(bytes: &[u8], base: usize, quotes: u64) -> u64 {
    let inside = prefix_xor_u64(quotes);
    if inside >> 63 != 0 {
        return 0;
    }
    let mut rest = quotes;
    while rest != 0 {
        let i = base + crate::wide(rest.trailing_zeros());
        if bytes[i] != b'"' {
            return 0;
        }
        let first = rest & rest.wrapping_neg();
        let adjacent = if inside & first != 0 {
            // The checked scan always starts at an opening brace.
            bytes[i - 1]
        } else {
            bytes.get(i + 1).copied().unwrap_or(0)
        };
        if adjacent.is_ascii_alphanumeric() || adjacent == b'_' || adjacent >= 0x80 {
            return 0;
        }
        rest &= rest - 1;
    }
    inside | quotes
}

/// Non-backslashes immediately after odd runs. Pair an incoming odd slash
/// with lane zero if it too is a slash. Adding each run's first bit carries
/// into its first non-slash, whose parity must differ from the start's.
/// Only an odd-index start can end an odd run at the even index 64.
#[inline(always)]
fn escaped_mask(backslashes: u64, carry: &mut bool) -> u64 {
    const EVEN: u64 = 0x5555_5555_5555_5555;
    let incoming = u64::from(*carry);
    let runs = backslashes & !incoming;
    let starts = runs & !(runs << 1);
    let even = runs.wrapping_add(starts & EVEN);
    let (odd, overflow) = runs.overflowing_add(starts & !EVEN);
    *carry = overflow;
    (incoming | (even & !EVEN) | (odd & EVEN)) & !backslashes
}

/// Exact high bit per matching byte. Mask before adding so no byte can
/// borrow from its neighbor, even when every hit will be consumed.
#[inline(always)]
fn equal(word: u64, byte: u8) -> u64 {
    const LOW: u64 = 0x7f7f_7f7f_7f7f_7f7f;
    let x = word ^ u64::from_le_bytes([byte; 8]);
    !(((x & LOW) + LOW) | x | LOW)
}

#[inline(always)]
fn pack(high: u64) -> u64 {
    (high >> 7).wrapping_mul(0x0102_0408_1020_4080) >> 56
}

#[derive(Default)]
pub(super) struct Masks {
    pub(super) events: u64,
    quotes: u64,
    slashes: u64,
}

impl Masks {
    /// CHECKED gets quotes, comments and other special starts from Classes.
    /// Folding ASCII case lets the same compares find both bracket pairs.
    #[inline(always)]
    pub(super) fn read<const CHECKED: bool>(chunk: &[u8]) -> Self {
        debug_assert!(chunk.len() <= 64);
        let mut masks = Self::default();
        let words = chunk.chunks_exact(8);
        let tail = words.remainder();
        let full = words.len();
        for (i, bytes) in words.enumerate() {
            let mut word = [0; 8];
            word.copy_from_slice(bytes);
            masks.add::<CHECKED>(u64::from_le_bytes(word), i * 8);
        }
        if !tail.is_empty() {
            let mut last = [0; 8];
            last[..tail.len()].copy_from_slice(tail);
            masks.add::<CHECKED>(u64::from_le_bytes(last), full * 8);
        }
        masks
    }

    #[inline(always)]
    fn add<const CHECKED: bool>(&mut self, word: u64, shift: usize) {
        let folded = if CHECKED { word | 0x2020_2020_2020_2020 } else { word };
        let braces = equal(folded, b'{') | equal(folded, b'}');
        let extra = if CHECKED {
            equal(word, b'<') | equal(word, b'b')
        } else {
            self.quotes |= pack(equal(word, b'"')) << shift;
            self.slashes |= pack(equal(word, b'\\')) << shift;
            equal(word, b'/') | equal(word, b'\'') | equal(word, b'#')
        };
        self.events |= pack(braces | extra) << shift;
    }
}

/// Find a possible literal or identifier prefix without crossing a consumed
/// token or treating the end of a longer identifier as a separate prefix.
fn prefix_start(text: &str, floor: usize, at: usize) -> usize {
    let bytes = text.as_bytes();
    if at == floor {
        return at;
    }
    let mut start = at - 1;
    match (bytes[start], bytes[at]) {
        (b'r', b'"' | b'#') => {
            if start > floor && matches!(bytes[start - 1], b'b' | b'c') {
                start -= 1;
            }
        }
        (b'e', b'"' | b'#') if start > floor && bytes[start - 1] == b'r' => start -= 1,
        // The parser splits forced keywords, so k#r leaves r at a token boundary.
        (b'f', b'"') | (b'b', b'\'') => (),
        _ => return at,
    }
    // A normal string's closing quote is handled by parity. An identifier
    // immediately after it belongs to that literal as a suffix.
    if start > floor {
        let prev = bytes[start - 1];
        if prev == b'"' || prev.is_ascii_alphanumeric() || prev == b'_' {
            return at;
        }
        // A sign can belong to an exponent (1e+f), and non-ASCII bytes
        // can continue an identifier. Resolve these from a known boundary.
        if matches!(prev, b'+' | b'-') || !prev.is_ascii() {
            let mut lexer = Cursor::new(&text[floor..at], FrontmatterAllowed::No);
            while lexer.as_str().len() > at - start {
                lexer.advance_token();
            }
            if lexer.as_str().len() != at - start {
                return at;
            }
        }
    }
    start
}

impl LexedStr<'_> {
    /// Collect half-open UTF-8 byte ranges of balanced outermost bodies, including
    /// both braces, without constructing a token stream. Uses the current edition.
    #[cfg(test)]
    fn scan_top_level_body_spans(text: &str) -> Vec<Range<u32>> {
        Self::scan_top_level_body_spans_for(Edition::CURRENT, text)
    }

    /// Collect outermost body ranges using the source edition's literal syntax.
    #[cfg(test)]
    fn scan_top_level_body_spans_for(edition: Edition, text: &str) -> Vec<Range<u32>> {
        let mut spans = Vec::new();
        Self::for_each_top_level_body_span_for(edition, text, |span| spans.push(span));
        spans
    }

    /// Visit half-open UTF-8 byte ranges of outermost bodies, including both braces,
    /// in source order without allocating. Ignore stray closes and leave incomplete
    /// spans unreported. Sources exceeding the u32 offset domain yield no spans.
    pub fn for_each_top_level_body_span(text: &str, visit: impl FnMut(Range<u32>)) {
        Self::for_each_top_level_body_span_for(Edition::CURRENT, text, visit);
    }

    /// Visit outermost bodies using the source edition's literal syntax.
    pub fn for_each_top_level_body_span_for(edition: Edition, text: &str, mut visit: impl FnMut(Range<u32>)) {
        if !super::super::source_len_fits(text.len()) {
            return;
        }
        let bytes = text.as_bytes();
        // Only comments need the ring's delimiter searches.
        let mut classes = Classes::new(bytes, false);
        let mut depth = Depth::default();
        let mut inside = false;
        let mut carry = false;
        let (_, mut cursor) = script_prefix(text);
        let mut floor = cursor;
        while cursor < bytes.len() {
            let base = cursor & !63;
            let end = bytes.len().min(base + 64);
            let masks = Masks::read::<false>(&bytes[base..end]);
            // An opaque region can end within this block. Reuse its masks, but
            // discard all speculative quote parity from the skipped bytes.
            'suffix: while cursor < end {
                let active = u64::MAX << (cursor - base);
                let slashes = masks.slashes & active;
                let escaped = if slashes != 0 || carry {
                    escaped_mask(slashes, &mut carry)
                } else {
                    0
                };
                let quotes = masks.quotes & active & !escaped;
                let parity = if quotes == 0 { 0 } else { prefix_xor_u64(quotes) };
                let strings = parity ^ 0u64.wrapping_sub(u64::from(inside));
                // Inspect opening quotes for raw prefixes. A backslash outside
                // a string is an error byte and cannot escape an opening quote.
                let mut events = ((masks.events | slashes) & active & !strings) | (quotes & strings);
                while events != 0 {
                    let at = base + crate::wide(events.trailing_zeros());
                    events &= events - 1;
                    cursor = match bytes[at] {
                        b'{' | b'}' => {
                            if let Some(span) = depth.brace(bytes[at], at) {
                                visit(span);
                            }
                            continue;
                        }
                        b'/' => match bytes.get(at + 1) {
                            Some(b'/') => classes.next_bit(NEWLINE, at + 2),
                            Some(b'*') => block_end(bytes, at, &mut classes).unwrap_or(bytes.len()),
                            None | Some(_) => continue,
                        },
                        b'\'' | b'#' | b'"' => {
                            let start = prefix_start(text, floor, at);
                            if start == at && bytes[at] == b'"' {
                                // A parity-skipped string is a safe restart for resolving
                                // the next prefix. Never replay earlier strings.
                                floor = at;
                                continue;
                            }
                            if let Some(len) = legacy_c_prefix(edition, &text[start..]) {
                                start + len
                            } else if let Some(literal) = opaque_literal(edition, &text[start..]) {
                                start + literal.len
                            } else {
                                // Let the lexer distinguish lifetimes, chars, raw identifiers,
                                // guarded prefixes and raw strings, including error recovery.
                                let mut lexer = Cursor::new(&text[start..], FrontmatterAllowed::No);
                                let token = lexer.advance_token();
                                if !edition.at_least_2024()
                                    && token.kind == rustc_lexer::TokenKind::GuardedStrPrefix
                                {
                                    start + 1
                                } else if !edition.at_least_2021()
                                    && token.kind == rustc_lexer::TokenKind::RawLifetime
                                {
                                    start + 2
                                } else {
                                    start + crate::wide(token.len)
                                }
                            }
                        }
                        b'\\' => at + 1,
                        // Ignore non-delimiters if the event mask is widened.
                        _ => continue,
                    };
                    floor = cursor;
                    inside = false;
                    carry = false;
                    continue 'suffix;
                }
                inside = strings >> 63 != 0;
                cursor = end;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{LexedStr, Range, escaped_mask, prefix_xor_u64};
    use rustc_lexer::{FrontmatterAllowed, TokenKind, tokenize};

    // The scalar Rust lexer consumes whole tokens, so only a delimiter token can
    // change the stack. Unmatched closes have no opener and EOF drops pending opens.
    fn reference(text: &str) -> Vec<Range<u32>> {
        let mut stack = Vec::new();
        let mut spans = Vec::new();
        let mut at = 0u32;
        for token in tokenize(text, FrontmatterAllowed::No) {
            if token.kind == TokenKind::OpenBrace {
                stack.push(at);
            } else if token.kind == TokenKind::CloseBrace {
                if let Some(open) = stack.pop() {
                    if stack.is_empty() {
                        spans.push(open..at + 1);
                    }
                }
            }
            at += token.len;
        }
        spans
    }

    fn check(text: &str) {
        let expected = reference(text);
        assert_eq!(LexedStr::scan_top_level_body_spans(text), expected, "{text:?}");
        let mut events = expected.iter();
        LexedStr::for_each_top_level_body_span(text, |span| {
            assert_eq!(events.next(), Some(&span), "{text:?}");
        });
        assert_eq!(events.next(), None, "{text:?}");
    }

    // Place every byte (including internal delimiters and UTF-8 continuations)
    // at offsets 62..=66 and 126..=130, without cutting the input into strings.
    fn at_boundaries(fragment: &str, tail: &str) {
        check(fragment);
        for boundary in [64usize, 128] {
            let first = (boundary - 2).saturating_sub(fragment.len()).max(3);
            for start in first..=boundary + 2 {
                let padding = " ".repeat(start - 3);
                check(&format!("{{}} {padding}{fragment}{tail}"));
            }
        }
    }

    #[test]
    fn regions_and_delimiters_match_rust_lexer() {
        for fragment in [
            "{ { } { { } } } {}",
            r#""\"}""#, r#""\\" {}"#, r#""\\\"{""#, r#""\\\\" {}"#,
            r#"'\''"#, r#"'"'"#, "'{'", "'}'", r"'\\'", r"'\u{7b}'", "'🦀'",
            r#"b'"'"#, "b'{'", r"b'\''",
            "'a", "'static", "'_", "'a: 'b", "'a, 'b", "'label: { }", "'r#match { }",
            "'!\n{}", "'!/* } */ {}", "b'invalid }' {}",
            "fn f<'a, 'b>(x: &'a str, y: &'b str) { }",
            "where 'a: 'b { }", "'a {} 'b", "'名 {} 'é",
            r#"r"{""#, r##"r#" { " } "#"##, r###"r##" "# { "##"###,
            r##"br#"}"#"##, r##"cr#"{"#"##, r###"cr##" } "##"###,
            r#"r"\" {}"#, r##"r#"\"# {}"##,
            "r#match { }", "r#struct { }", "r#type { }", r#"foo_r"{""#, r#"foo_r"\"{""#,
            r#"foo_br"\"{""#, r#"foo_cr"\"{""#, "foo_r#\"{}", "foo_br#\"{}", "foo_cr#\"{}",
            "r#\"x\"#r\"\\\"}\"", "r#{ } {}", "r##{ } {}",
            r##"r#r"\"}""##, r#"'r"\"{""#,
            r#"名r"\"}""#, r#"b"}""#, r#"c"{""#,
            r#""🦀 {'/* // }""#, "fn 名é() { /* 🦀 } */ }",
            "/* /* { */ } */", "/* \" */ { }", r#""/*" } "*/""#,
            "// {\n", "// {\r\n", "// \"\n", "// \"\r\n", "// 🦀 }\n",
            "{ a / b }", "{ // }\n /* \" */ { '}' } }",
        ] {
            at_boundaries(fragment, " {}");
            // A stray close at depth zero is invisible. Inside a body, the same
            // missed quote or comment ends the span at the wrong byte.
            at_boundaries(&format!("{{ {fragment} }}"), " {}");
        }
    }

    #[test]
    fn script_headers_are_opaque_to_the_body_scan() {
        for header in ["#!/bin/tool {\n", "---\n# {\n---\n", "#!/bin/tool }\r\n---\r\n# {\r\n---\r\n"] {
            let source = format!("{header}fn a(){{}}");
            let Ok(len) = u32::try_from(header.len()) else { panic!("header too long") };
            let start = len + 6;
            assert_eq!(LexedStr::scan_top_level_body_spans(&source), [start..start + 2]);
        }
    }

    #[test]
    fn split_identifier_tails_can_start_raw_strings() {
        use crate::{Edition, SyntaxKind};

        for edition in Edition::iter() {
            for prefix in ["k#", "'r#"] {
                if prefix == "'r#" && edition.at_least_2021() {
                    continue;
                }
                for pad in [0, 56, 57, 58, 59, 60, 61, 62] {
                    let padding = " ".repeat(pad);
                    let source = format!("{{{padding}{prefix}r\"\\\" }} {{}}");
                    let lexed = LexedStr::new(edition, &source);
                    assert!((0..lexed.len()).any(|i| {
                        lexed.kind(i) == SyntaxKind::STRING && lexed.text(i) == "r\"\\\""
                    }));
                    let Ok(end) = u32::try_from(source.len()) else { panic!("source too long") };
                    assert_eq!(
                        LexedStr::scan_top_level_body_spans_for(edition, &source),
                        [0..end - 3, end - 2..end],
                        "{edition:?} {source}",
                    );
                }
            }
        }
    }

    #[test]
    fn legacy_c_prefix_keeps_the_following_body_visible() {
        use crate::Edition;

        let source = r#"fn a(){ m!(cr#"}"); } fn b(){}"#;
        let Some(close) = source.find("} fn b") else { panic!("missing first closing brace") };
        let Ok(end) = u32::try_from(close + 1) else { panic!("source too long") };
        for edition in [Edition::Edition2015, Edition::Edition2018] {
            assert_eq!(
                LexedStr::scan_top_level_body_spans_for(edition, source),
                [6..end, end + 7..end + 9],
            );
        }
    }

    #[test]
    fn older_editions_treat_regex_prefixes_as_identifiers() {
        use crate::Edition;

        for source in [
            r#"fn a(){ m!(re"\"} fn fake"); } fn b(){}"#,
            r##"fn a(){ m!(re#"\"} fn fake"#); } fn b(){}"##,
        ] {
            let Some(close) = source.find("} fn b") else { panic!("missing first closing brace") };
            let Ok(end) = u32::try_from(close + 1) else { panic!("source too long") };
            for edition in [Edition::Edition2018, Edition::Edition2021] {
                assert_eq!(
                    LexedStr::scan_top_level_body_spans_for(edition, source),
                    [6..end, end + 7..end + 9],
                    "{source}",
                );
            }
        }
    }

    #[test]
    fn f_prefix_uses_ordinary_rust_string_boundaries() {
        for expr in [
            r#"x+f"{"}"}""#,
            r#"x-f"{f"{ "{" }"}""#,
        ] {
            at_boundaries(&format!("{{ {expr} }}"), " {}");
        }
    }

    #[test]
    fn regex_literals_keep_the_following_body_visible() {
        for expr in [
            r##"re#"[}]"#"##,
            r##"re#"["}]"#"##,
            r#"re"\""#,
        ] {
            for pad in [0, 48, 49, 50, 51, 52, 114] {
                let padding = " ".repeat(pad);
                let first = format!("fn f(){{let p={padding}{expr};}}");
                let source = format!("{first} fn g(){{}}");
                let Ok(end) = u32::try_from(first.len()) else { panic!("first item too long") };
                assert_eq!(
                    LexedStr::scan_top_level_body_spans(&source),
                    [6..end, end + 7..end + 9],
                    "{source}",
                );
            }
        }
        // These apparent prefixes belong to longer identifiers or literal suffixes.
        for fragment in [r#"1e+f"{"}"}""#, r#"1e-re"\"}""#, r#""s"f"{"}"}""#, r#"名f"{"}"}""#] {
            check(&format!("{{ {fragment} }} {{}}"));
        }
    }

    #[test]
    fn checked_outline_uses_the_same_body_boundaries() {
        use crate::{Edition, SyntaxKind};

        let plain = r#"fn f() { "}[<"; "builtin {" }"#;
        let lexed = LexedStr::new_outline(Edition::CURRENT, plain);
        assert_eq!(lexed.kind(lexed.len() - 1), SyntaxKind::LAZY_BODY);
        assert_eq!(lexed.text(lexed.len() - 1), &plain[7..]);
        drop(lexed);

        for start in 48..=130 {
            let pad = " ".repeat(start - "fn f() { ".len());
            let text = format!(
                r###"fn f() {{ {pad}br#"}}"#; '}}'; /* {{ */ {{ "}}" }} }} fn g() {{}}"###
            );
            let expected = reference(&text);
            let lexed = LexedStr::new_outline(Edition::CURRENT, &text);
            let mut bodies = (0..lexed.len())
                .filter(|&i| lexed.kind(i) == SyntaxKind::LAZY_BODY)
                .map(|i| lexed.text_range(i));
            assert_eq!(expected.len(), 2);
            for span in expected {
                assert_eq!(bodies.next(), Some(crate::wide(span.start)..crate::wide(span.end)));
            }
            assert_eq!(bodies.next(), None);
        }
        for text in [
            "fn f() { #[a] }", "fn f() { < }", "fn f() { /// doc\n }",
            "fn f() { \"a\rb\" }", "fn f() { r#\"a\rb\"# }", "fn f() { /** a\rb */ x }",
            "fn f() { builtin }", "fn f() { \"\\q\" }", "fn f() { /*/ }", "fn f() { /*/*/ }",
        ] {
            let lexed = LexedStr::new_outline(Edition::CURRENT, text);
            assert!((0..lexed.len()).all(|i| lexed.kind(i) != SyntaxKind::LAZY_BODY));
        }
    }

    #[test]
    fn eof_preserves_only_completed_spans() {
        for fragment in [
            "", "{", "}", "} {} {", "{ { }", "// {", "// \"", "{ // }",
            "\" } {}", "{ \" }", "\"\\", "/* } {}", "{ /* /* */ }",
            "/*/ {}", "/*/*/ {}", "/*/*/ */ {}", "/*/*/ */ */ {}",
            "r\" } {}", "r#\" } \" {}", "{ cr##\" } \"# {}",
        ] {
            at_boundaries(fragment, "");
        }
    }

    #[test]
    fn multi_block_regions_resume_at_first_byte_after_close() {
        let noise = "{🦀} ' // \" } ".repeat(23);
        check(&format!("{{ /* {noise} /* {noise} */ */ }}{{}}"));
        check(&format!("// {noise}\r\n{{}}r##\"{noise}\"##{{}}"));
        for n in [1, 2, 3, 4, 63, 64, 65, 127, 128, 129] {
            let slashes = "\\".repeat(n);
            let end = if n % 2 == 0 { "\" {}" } else { "\" }\" {}" };
            at_boundaries(&format!("\"{slashes}{end}"), "");
        }
    }

    fn check_word(word: u64, incoming: bool) {
        let mut odd = incoming;
        let mut parity = false;
        let mut escaped = 0u64;
        let mut prefix = 0u64;
        for bit in 0..64 {
            let mask = 1u64 << bit;
            if word & mask != 0 {
                odd = !odd;
                parity = !parity;
            } else if odd {
                escaped |= mask;
                odd = false;
            }
            if parity {
                prefix |= mask;
            }
        }
        let mut carry = incoming;
        assert_eq!(escaped_mask(word, &mut carry), escaped, "{word:#x}, {incoming}");
        assert_eq!(carry, odd, "{word:#x}, {incoming}");
        assert_eq!(prefix_xor_u64(word), prefix, "{word:#x}");
    }

    #[test]
    fn swar_events_match_each_byte_in_every_lane() {
        for lane in 0..64 {
            for byte in 0..=255u8 {
                let mut block = [0; 64];
                block[lane] = byte;
                let raw = super::Masks::read::<false>(&block);
                let checked = super::Masks::read::<true>(&block);
                let bit = |set: &[u8]| u64::from(set.contains(&byte)) << lane;
                assert_eq!(raw.events, bit(b"{}/'#"));
                assert_eq!(raw.quotes, bit(b"\""));
                assert_eq!(raw.slashes, bit(b"\\"));
                assert_eq!(checked.events, bit(b"{}[]<b"));
            }
        }
    }

    #[test]
    fn parallel_operations_match_bit_walk() {
        for incoming in [false, true] {
            for start in 0..64 {
                for end in start..64 {
                    check_word((u64::MAX << start) & (u64::MAX >> (63 - end)), incoming);
                }
            }
            for byte in 0..=255u8 {
                check_word(u64::from_le_bytes([byte; 8]), incoming);
            }
        }
    }
}
