//! `fmt-idiom` (`blaze::fmt_idiom`): detects hand-rolled hex tables, JSON control-character
//! escapes, and byte-size / duration formatters where `blaze-hex` and `blaze-text` already
//! provide canonical zero-allocation implementations.
//!
//! Exempt in `crates/blaze-text/**`, `crates/blaze-hex/**` (`Scope::in_fmt_impl`), and test code
//! (`TestBits::ANY`).
//!
//! Kinds:
//! - `hex-lut`: `"0123456789abcdef"` / `b"0123456789abcdef"` (case-insensitive) hex lookup table.
//! - `json-escape`: `\\u00` / `\\u{` literal beside `0x20` or `is_ascii_control` in one function.
//! - `unit-format`: `1024` + `"KiB"`/`"MiB"` or `1_000_000_000` + `"ns"`/`"ms"` in one function.

use crate::engine::K;
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::FmtIdiom,
    template: Template::FmtIdiom,
    name: "fmt-idiom",
    lint: "fmt_idiom",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "hex-lut",
            message: "hand-rolled hex lookup table: use `blaze_hex` or `blaze_text::Writer::hex_bytes` instead",
        },
        Kind {
            name: "json-escape",
            message: "hand-rolled JSON control-character escape: use `blaze_text::escape::json` instead",
        },
        Kind {
            name: "unit-format",
            message: "hand-rolled byte-size or duration formatter: use `blaze_text::Writes::{bytes, duration}` instead",
        },
    ],
    check,
};

const HEX_LUT: u8 = 0;
const JSON_ESCAPE: u8 = 1;
const UNIT_FORMAT: u8 = 2;

/// Fast lexer pre-filter: returns `true` if a `K::Int` / `K::Float` literal matches any of
/// `fmt_idiom`'s numeric triggers (`0x20`, `1024`, `1_000_000_000`, `1e9`), allowing
/// `check_fn_at` to skip 99%+ of functions in O(1).
#[inline]
pub(crate) fn is_magic_number_token(k: K, raw: &str) -> bool {
    let bytes = raw.as_bytes();
    if bytes.len() < 3 || (bytes[0] != b'0' && bytes[0] != b'1') {
        return false;
    }
    match k {
        K::Int => is_hex_0x20(raw) || is_number_value(raw, 1024) || is_number_value(raw, 1_000_000_000),
        K::Float => is_float_value(raw, "1024") || is_float_value(raw, "1000000000") || is_scientific_1e9(raw),
        _ => false,
    }
}

/// Fused single-pass entry point called on `K::Lit` tokens when `!view.scope.in_fmt_impl`.
#[inline]
pub(crate) fn check_hex_lit(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) {
    if let Some(tok) = view.tok(i)
        && tok.end.saturating_sub(tok.start) >= 18
        && let Some(content) = string_or_bytes_content(view.str_at(i))
        && content.eq_ignore_ascii_case("0123456789abcdef")
    {
        sink.report(view.span(i, i), HEX_LUT);
    }
}

/// Fused single-pass entry point called on `fn` when `!in_fmt_impl && SAW_LIT`.
/// Returns `Some(close + 1)` to skip nested functions inside the checked body.
#[inline]
pub(crate) fn check_fn_at(view: &View<'_>, sink: &mut Sink<'_, '_>, j: usize) -> Option<usize> {
    if let Some(open) = find_fn_body_open(view, j + 1)
        && let Some(close) = view.closing(open)
    {
        check_fn_body(view, sink, open + 1, close);
        return Some(close + 1);
    }
    None
}

fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    if view.scope.in_fmt_impl {
        return;
    }
    let n = view.len();

    // 1. Hex lookup table literals anywhere in the unit (consts, statics, or fn bodies).
    let mut i = 0;
    // Bounded: one turn per token.
    while i < n {
        if view.kind(i) == Some(K::Lit)
            && let Some(content) = string_or_bytes_content(view.str_at(i))
            && content.eq_ignore_ascii_case("0123456789abcdef")
        {
            sink.report(view.span(i, i), HEX_LUT);
        }
        i += 1;
    }

    // 2. Per-function scans for JSON control escapes and byte-size / duration formatters so
    //    unrelated functions in one file never combine into a false positive.
    let mut j = 0;
    // Bounded: each turn advances `j` past one token or skips a whole fn body.
    while j < n {
        if view.is_ident(j, "fn")
            && let Some(open) = find_fn_body_open(view, j + 1)
            && let Some(close) = view.closing(open)
        {
            check_fn_body(view, sink, open + 1, close);
            j = close + 1;
            continue;
        }
        j += 1;
    }
}

/// Finds the opening `{` of a `fn` body starting after the `fn` keyword, stopping on `;` (trait
/// method declaration or extern fn).
fn find_fn_body_open(view: &View<'_>, start: usize) -> Option<usize> {
    let n = view.len();
    let mut k = start;
    // Bounded: each turn moves `k` forward (brackets jump to their close).
    while k < n {
        if view.punct(k, b'{') {
            return Some(k);
        }
        if view.punct(k, b';') {
            return None;
        }
        if view.punct(k, b'(') || view.punct(k, b'[') {
            k = view.closing(k)?;
        }
        k += 1;
    }
    None
}

/// Checks one function body (`from..to`) for hand-rolled JSON control-character escapes and
/// byte-size / duration unit formatters.
fn check_fn_body(view: &View<'_>, sink: &mut Sink<'_, '_>, from: usize, to: usize) {
    let mut json_escape_span: Option<Span> = None;
    let mut has_ctrl_check = false;

    let mut has_1024 = false;
    let mut byte_unit_span: Option<Span> = None;

    let mut has_1e9 = false;
    let mut time_unit_span: Option<Span> = None;

    let mut k = from;
    // Bounded: one turn per token in `from..to`.
    while k < to {
        match view.kind(k) {
            Some(K::Ident) => {
                if view.str_at(k) == "is_ascii_control" {
                    has_ctrl_check = true;
                }
            }
            Some(K::Int) => {
                let raw = view.str_at(k);
                if is_hex_0x20(raw) {
                    has_ctrl_check = true;
                } else if is_number_value(raw, 1024) {
                    has_1024 = true;
                } else if is_number_value(raw, 1_000_000_000) {
                    has_1e9 = true;
                }
            }
            Some(K::Float) => {
                let raw = view.str_at(k);
                if is_float_value(raw, "1024") {
                    has_1024 = true;
                } else if is_float_value(raw, "1000000000") || is_scientific_1e9(raw) {
                    has_1e9 = true;
                }
            }
            Some(K::Lit) => {
                let raw = view.str_at(k);
                if let Some(content) = string_or_bytes_content(raw) {
                    if json_escape_span.is_none() && contains_json_unicode_escape(content) {
                        json_escape_span = Some(view.span(k, k));
                    }
                    if byte_unit_span.is_none()
                        && (has_unit_word(content, "KiB") || has_unit_word(content, "MiB"))
                    {
                        byte_unit_span = Some(view.span(k, k));
                    }
                    if time_unit_span.is_none()
                        && (has_unit_word(content, "ns") || has_unit_word(content, "ms"))
                    {
                        time_unit_span = Some(view.span(k, k));
                    }
                }
            }
            _ => {}
        }
        k += 1;
    }

    if has_ctrl_check && let Some(span) = json_escape_span {
        sink.report(span, JSON_ESCAPE);
    }
    if has_1024 && let Some(span) = byte_unit_span {
        sink.report(span, UNIT_FORMAT);
    } else if has_1e9 && let Some(span) = time_unit_span {
        sink.report(span, UNIT_FORMAT);
    }
}

/// Extracts the inner raw slice of a string or byte-string literal (`"..."`, `b"..."`, `r"..."`,
/// `br"..."`, `r#"..."#`, `br#"..."#`).
pub(crate) fn string_or_bytes_content(raw: &str) -> Option<&str> {
    let rest = raw.strip_prefix('b').unwrap_or(raw);
    if let Some(body) = rest.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        return Some(body);
    }
    if let Some(after_r) = rest.strip_prefix('r') {
        let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
        let after_hashes = after_r.get(hashes..)?;
        let body_and_end = after_hashes.strip_prefix('"')?;
        let end_len = 1 + hashes;
        if body_and_end.len() < end_len {
            return None;
        }
        let split = body_and_end.len() - end_len;
        let tail = body_and_end.get(split..)?;
        if tail.starts_with('"') && tail.as_bytes()[1..].iter().all(|&b| b == b'#') {
            return body_and_end.get(..split);
        }
    }
    None
}

/// Returns `true` if `content` (inside a Rust string or raw string literal) writes `\u00` or
/// `\u{` JSON unicode escaping.
fn contains_json_unicode_escape(content: &str) -> bool {
    content.contains("\\\\u00")
        || content.contains("\\u00")
        || content.contains("\\\\u{")
        || content.contains("\\u{")
}

/// Returns `true` if `unit` (`"KiB"`, `"MiB"`, `"ns"`, `"ms"`) appears as a standalone unit token
/// (neither preceded nor followed by an ASCII letter) inside `content`, avoiding English words
/// like `"tokens"` or `"options"`.
fn has_unit_word(content: &str, unit: &str) -> bool {
    let bytes = content.as_bytes();
    let mut from = 0usize;
    // Bounded: `from` strictly advances on each match.
    while let Some(rel) = content.get(from..).and_then(|s| s.find(unit)) {
        let start = from + rel;
        let end = start + unit.len();
        let left_ok = start == 0 || !bytes.get(start - 1).is_some_and(u8::is_ascii_alphabetic);
        let right_ok = !bytes.get(end).is_some_and(u8::is_ascii_alphabetic);
        if left_ok && right_ok {
            return true;
        }
        from = end;
    }
    false
}

/// Strips any Rust integer type suffix (`u8`, `i64`, `usize`, ...) from a numeric token.
fn strip_int_suffix(raw: &str) -> &str {
    let bytes = raw.as_bytes();
    let mut end = bytes.len();
    for (idx, &b) in bytes.iter().enumerate() {
        if matches!(b, b'u' | b'i') {
            end = idx;
            break;
        }
    }
    raw.get(..end).unwrap_or(raw)
}

/// Returns `true` if `raw` is a hex integer literal equal to `0x20` (e.g. `0x20`, `0x20u8`,
/// `0x20_u8`, `0x0020`).
fn is_hex_0x20(raw: &str) -> bool {
    let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) else {
        return false;
    };
    let digits = strip_int_suffix(hex);
    let mut val = 0u64;
    let mut saw_digit = false;
    for b in digits.bytes() {
        if b == b'_' {
            continue;
        }
        let d = match b {
            b'0'..=b'9' => u64::from(b - b'0'),
            b'a'..=b'f' => u64::from(b - b'a' + 10),
            b'A'..=b'F' => u64::from(b - b'A' + 10),
            _ => return false,
        };
        saw_digit = true;
        let Some(next) = val.checked_mul(16).and_then(|v| v.checked_add(d)) else {
            return false;
        };
        val = next;
    }
    saw_digit && val == 0x20
}

/// Returns `true` if `raw` is a decimal integer literal equal to `target` (ignoring `_` and type
/// suffixes).
fn is_number_value(raw: &str, target: u64) -> bool {
    if raw.starts_with("0x")
        || raw.starts_with("0X")
        || raw.starts_with("0b")
        || raw.starts_with("0B")
        || raw.starts_with("0o")
        || raw.starts_with("0O")
    {
        return false;
    }
    let digits = strip_int_suffix(raw);
    let mut val = 0u64;
    let mut saw_digit = false;
    for b in digits.bytes() {
        if b == b'_' {
            continue;
        }
        if !b.is_ascii_digit() {
            return false;
        }
        saw_digit = true;
        let Some(next) = val.checked_mul(10).and_then(|v| v.checked_add(u64::from(b - b'0'))) else {
            return false;
        };
        val = next;
    }
    saw_digit && val == target
}

/// Returns `true` if `raw` is a float literal like `1024.0`, `1_024.0_f64`, or `1_000_000_000.0`
/// whose integer part (ignoring `_`) equals `whole_digits` and whose fractional part is all zeros.
fn is_float_value(raw: &str, whole_digits: &str) -> bool {
    let Some((int_part, frac_and_suffix)) = raw.split_once('.') else {
        return false;
    };
    let frac_part = frac_and_suffix.split(['f', 'F']).next().unwrap_or(frac_and_suffix);
    if frac_part.is_empty()
        || !frac_part.bytes().all(|b| b == b'0' || b == b'_')
        || !frac_part.bytes().any(|b| b == b'0')
    {
        return false;
    }
    let mut matched = 0usize;
    let want = whole_digits.as_bytes();
    for b in int_part.bytes() {
        if b == b'_' {
            continue;
        }
        if want.get(matched) != Some(&b) {
            return false;
        }
        matched += 1;
    }
    matched == want.len()
}

/// Returns `true` if `raw` is `1e9` / `1.0e9` / `1e9_f64`.
fn is_scientific_1e9(raw: &str) -> bool {
    let trimmed = raw
        .strip_suffix("f64")
        .or_else(|| raw.strip_suffix("f32"))
        .unwrap_or(raw)
        .trim_end_matches('_');
    matches!(trimmed, "1e9" | "1E9" | "1.0e9" | "1.0E9" | "1e+9" | "1.0e+9")
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{Rule, Scope, TestBits, is_fmt_impl_path};

    const R: Rule = Rule::FmtIdiom;

    #[test]
    fn flags_hex_lut_json_escape_and_unit_formatters() {
        assert_eq!(
            found(R, "const HEX: &[u8] = b\"0123456789abcdef\";", FILE),
            [("hex-lut", "b\"0123456789abcdef\"")]
        );
        assert_eq!(
            kinds(R, "const HEX_UP: &str = \"0123456789ABCDEF\";"),
            ["hex-lut"]
        );
        assert_eq!(
            kinds(R, "fn esc(b: u8) { if b < 0x20 { let _ = \"\\\\u00\"; } }"),
            ["json-escape"]
        );
        assert_eq!(
            kinds(R, "fn esc(c: char) { if c.is_ascii_control() { let _ = \"\\\\u{:04x}\"; } }"),
            ["json-escape"]
        );
        assert_eq!(
            kinds(R, "fn fmt_bytes(n: u64) -> &'static str { if n >= 1024 { \"KiB\" } else { \"B\" } }"),
            ["unit-format"]
        );
        assert_eq!(
            kinds(R, "fn fmt_mem(n: f64) -> &'static str { if n >= 1_024.0_f64 { \"{:.1} MiB\" } else { \"B\" } }"),
            ["unit-format"]
        );
        assert_eq!(
            kinds(R, "fn fmt_dur(ns: u64) -> &'static str { if ns >= 1_000_000_000 { \"s\" } else { \"ms\" } }"),
            ["unit-format"]
        );
        assert_eq!(
            kinds(R, "fn fmt_dur2(ns: f64) -> &'static str { if ns >= 1e9 { \"s\" } else { \"{}ns\" } }"),
            ["unit-format"]
        );
    }

    #[test]
    fn stays_silent_on_exemptions_and_unrelated_code() {
        // Unrelated code and English words containing "ns"/"ms" must never fire.
        none(
            R,
            &[
                "fn unrelated(n: u64) -> &'static str { if n >= 1_000_000_000 { \"tokens\" } else { \"items\" } }",
                "fn split_a() -> u64 { 1024 }\nfn split_b() -> &'static str { \"KiB\" }",
                "fn only_0x20(b: u8) -> bool { b < 0x20 }",
                "fn only_u_escape() -> &'static str { \"\\\\u00\" }",
                "const SHORT_HEX: &str = \"0123456789\";",
            ],
        );

        // Exempt inside crates/blaze-text/** and crates/blaze-hex/** via Scope::in_fmt_impl.
        let fmt_scope = FILE.in_fmt_impl();
        assert!(found(R, "const HEX: &[u8] = b\"0123456789abcdef\";", fmt_scope).is_empty());
        assert!(
            found(R, "fn esc(b: u8) { if b < 0x20 { let _ = \"\\\\u00\"; } }", fmt_scope).is_empty()
        );
        assert!(
            found(R, "fn fmt_b(n: u64) -> &'static str { if n >= 1024 { \"KiB\" } else { \"B\" } }", fmt_scope)
                .is_empty()
        );
        assert_ne!(fmt_scope.key(), FILE.key());

        // Path helper covers crates/blaze-text/** and crates/blaze-hex/** only.
        assert!(is_fmt_impl_path("crates/blaze-text/src/lib.rs"));
        assert!(is_fmt_impl_path("crates/blaze-text/src/escape.rs"));
        assert!(is_fmt_impl_path("crates/blaze-hex/src/lib.rs"));
        assert!(!is_fmt_impl_path("crates/blaze-cli/src/main.rs"));
        assert!(!is_fmt_impl_path("crates/blaze-text-extra/src/lib.rs"));

        // Exempt in test code (`TestBits::ANY`).
        let test_scope = Scope::file(TestBits::ATTR, false, false);
        assert!(found(R, "const HEX: &[u8] = b\"0123456789abcdef\";", test_scope).is_empty());
    }
}
