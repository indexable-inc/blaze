//! The ordered alternatives of O200K_BASE_PAT_STR. Offsets are UTF-8 byte boundaries.
const UPPER: u8 = 1;
const LOWER: u8 = 2;
const MARK: u8 = 7;
const NUMBER: u8 = 8;

fn class(c: char) -> u8 {
    if c.is_ascii() {
        return match c {
            'A'..='Z' => UPPER,
            'a'..='z' => LOWER,
            '0'..='9' => NUMBER,
            _ => 0,
        };
    }
    let cp = u32::from(c);
    let ranges = super::categories::RANGES;
    let i = ranges.partition_point(|&(_, end, _)| end < cp);
    match ranges.get(i) {
        Some(&(start, _, bits)) if start <= cp => bits,
        Some(_) | None => 0,
    }
}

fn prefix(c: char) -> bool {
    !matches!(c, '\r' | '\n') && matches!(class(c), 0 | MARK)
}

fn run(text: &str, accepts: impl Fn(char) -> bool) -> usize {
    text.find(|c| !accepts(c)).unwrap_or(text.len())
}

// Lu and Lt are upper, Ll is lower. Lm, Lo and marks can satisfy either.
// The first branch must end in a lower. If the greedy upper run ate the
// last possible lower, back up to it before trying the upper-only branch.
fn word(text: &str, require_lower: bool) -> Option<usize> {
    let mut upper = 0;
    let mut last_lower = None;
    for c in text.chars() {
        let bits = class(c);
        if bits & UPPER == 0 {
            break;
        }
        upper += c.len_utf8();
        if bits & LOWER != 0 {
            last_lower = Some(upper);
        }
    }
    let lower = run(&text[upper..], |c| class(c) & LOWER != 0);
    if lower > 0 {
        Some(upper + lower)
    } else if require_lower {
        last_lower
    } else {
        (upper > 0).then_some(upper)
    }
}

fn suffix(text: &str) -> usize {
    // U+017F also folds to s under Unicode simple case folding.
    for s in ["'s", "'t", "'re", "'ve", "'m", "'ll", "'d", "'ſ"] {
        if text.get(..s.len()).is_some_and(|head| head.eq_ignore_ascii_case(s)) {
            return s.len();
        }
    }
    0
}

pub fn first(text: &str) -> Option<(&str, &str)> {
    let c = text.chars().next()?;
    if class(c) == NUMBER {
        let len = text.chars().take(3).take_while(|&ch| class(ch) == NUMBER).map(char::len_utf8).sum();
        return Some(text.split_at(len));
    }
    for require_lower in [true, false] {
        if prefix(c) {
            let start = c.len_utf8();
            if let Some(len) = word(&text[start..], require_lower) {
                let end = start + len;
                return Some(text.split_at(end + suffix(&text[end..])));
            }
        }
        if let Some(end) = word(text, require_lower) {
            return Some(text.split_at(end + suffix(&text[end..])));
        }
    }
    let space = usize::from(c == ' ');
    let symbols = run(&text[space..], |ch| !ch.is_whitespace() && prefix(ch));
    if symbols > 0 {
        let end = space + symbols;
        let tail = run(&text[end..], |ch| matches!(ch, '\r' | '\n' | '/'));
        return Some(text.split_at(end + tail));
    }
    let end = run(text, char::is_whitespace);
    let spaces = &text[..end];
    // The newline alternative ends at the last line break. Without a break,
    // reserve one space before non-whitespace if there is more than one.
    if let Some(i) = spaces.rfind(['\r', '\n']) {
        return Some(text.split_at(i + 1));
    }
    if end < text.len() && end > c.len_utf8() {
        if let Some((i, _)) = spaces.char_indices().next_back() {
            return Some(text.split_at(i));
        }
    }
    Some(text.split_at(end))
}

#[cfg(test)]
mod tests {
    #[test]
    fn ordered_alternatives() {
        for (text, start) in [
            ("ABCdEF", "ABCd"),
            ("中ABC", "中"),
            ("a\u{301}B", "a\u{301}"),
            (" We're!", " We're"),
            ("A'ſ ", "A'ſ"),
            ("１２３４", "１２３"),
            ("  dog", " "),
            (" \r\n  dog", " \r\n"),
            (" !!!\n//A", " !!!\n//"),
            ("  ", "  "),
        ] {
            assert_eq!(super::first(text).map(|p| p.0), Some(start));
        }
    }
}
