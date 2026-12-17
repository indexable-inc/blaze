//! Stable diagnostic text for grouping refused and unchecked bodies.

use bstd::mem::Frame;

/// `words` (a verdict's not-checked words, front2 said.rs `refused_words`, which print the
/// refusal's `Debug`) onto `into`, each `ItemKey(<hex>)` replaced by `ItemKey(_)`. An item key is
/// its unit's (a library's and its test build's keys of one item differ: D191), so a note that
/// held it differed between the rows of one body and was printed once a holder (D191's fold
/// says a note once by its bytes, engine_lines.rs); and a key alone names nothing to a reader
/// (rule 19: the note already names the file and the body).
pub fn push_keyless(into: &mut blaze_own::String<&Frame>, words: &str) {
    const KEY: &str = "ItemKey(";
    let mut rest = words;
    while let Some(at) = rest.find(KEY) {
        let (before, from) = rest.split_at(at + KEY.len());
        into.push_str(before);
        let hex = from.bytes().take_while(u8::is_ascii_hexdigit).count();
        match from.as_bytes().get(hex) {
            Some(b')') if hex != 0 => {
                into.push('_');
                rest = &from[hex..];
            }
            Some(_) | None => rest = from,
        }
    }
    into.push_str(rest);
}

pub fn first_refusal_class(words: &str) -> &str {
    // BorrowRefused prints its stable reason first. Its text availability may contain
    // "; ", and the detail after the bracket names a particular callee or source range.
    if words.starts_with("borrows not checked: [") {
        if let Some(end) = words.find("] ") {
            return &words[..=end];
        }
    }
    words.split("; ").next().unwrap_or(words)
}

pub fn normalize_refused_words(words: &str, into: &mut blaze_own::String<&Frame>) {
    let mut chars = words.chars().peekable();
    let mut previous = '\0';
    while let Some(ch) = chars.next() {
        if ch == '`' {
            into.push('_');
            while let Some(next) = chars.next() {
                if next == '`' {
                    break;
                }
            }
            previous = '_';
            continue;
        }
        if ch == '#' && chars.peek().map_or(false, |next| next.is_ascii_digit()) {
            while chars.peek().map_or(false, |next| next.is_ascii_digit()) {
                chars.next();
            }
            into.push('#');
            previous = '#';
            continue;
        }
        let boundary = !previous.is_ascii_alphanumeric() && previous != '_';
        if ch == '0' && chars.peek() == Some(&'x') && boundary {
            chars.next();
            while chars.peek().map_or(false, |next| next.is_ascii_hexdigit()) {
                chars.next();
            }
            into.push('#');
            previous = '#';
            continue;
        }
        let item_key = into.as_str().ends_with("ItemKey(");
        if item_key && ch.is_ascii_hexdigit() && boundary {
            while chars.peek().map_or(false, |next| next.is_ascii_hexdigit()) {
                chars.next();
            }
            into.push('#');
            previous = '#';
            continue;
        }
        if ch.is_ascii_hexdigit() && boundary {
            let mut look = chars.clone();
            let mut has_digit = ch.is_ascii_digit();
            let mut has_hex_letter = ch.is_ascii_hexdigit() && ch.is_ascii_alphabetic();
            while let Some(next) = look.next() {
                if !next.is_ascii_hexdigit() {
                    break;
                }
                has_digit |= next.is_ascii_digit();
                has_hex_letter |= next.is_ascii_alphabetic();
            }
            if has_digit && has_hex_letter {
                while chars.peek().map_or(false, |next| next.is_ascii_hexdigit()) {
                    chars.next();
                }
                into.push('#');
                previous = '#';
                continue;
            }
        }
        if ch.is_ascii_digit() {
            while chars.peek().map_or(false, |next| next.is_ascii_digit()) {
                chars.next();
            }
            into.push('#');
            previous = '#';
            continue;
        }
        into.push(ch);
        previous = ch;
    }
}
