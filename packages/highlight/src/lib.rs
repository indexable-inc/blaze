//! Allocation-free, line-oriented lexical highlighting. Offsets are UTF-8 bytes.
//! Feed lines including their newline. A fixed description costs constant work
//! per character. Delimiters are tried in order and empty openers are ignored.
#![no_std]
#![forbid(unsafe_code)]

mod languages;
pub use languages::*;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    pub open: &'static str,
    /// Empty for a line comment.
    pub close: &'static str,
    pub kind: &'static str,
    pub multiline: bool,
    pub nested: bool,
    pub escape: Option<char>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct State {
    active: Option<Region>,
    depth: usize,
}

/// Word tables contain space-separated spellings and a capture name.
/// A prefix or suffix matches punctuation adjacent to a word. A suffix
/// can also follow horizontal space. Empty captures suppress a match.
#[derive(Clone, Copy)]
pub struct Language {
    pub regions: &'static [Region],
    pub words: &'static [(&'static str, &'static str)],
    pub following: &'static [(&'static str, &'static str)],
    pub prefixes: &'static [(&'static str, &'static str)],
    pub suffixes: &'static [(&'static str, &'static str)],
    pub operators: &'static str,
    pub uppercase: &'static str,
    pub quoted_key: &'static str,
    /// A word after this sigil is a label unless a matching quote ends it.
    pub label: Option<char>,
    pub command_start: bool,
}

pub const EMPTY: Language = Language {
    regions: &[],
    words: &[],
    following: &[],
    prefixes: &[],
    suffixes: &[],
    operators: "",
    uppercase: "",
    quoted_key: "",
    label: None,
    command_start: false,
};

fn lookup(table: &[(&str, &'static str)], word: &str) -> Option<&'static str> {
    for &(words, kind) in table {
        if words.split_ascii_whitespace().any(|w| w == word) {
            return Some(kind);
        }
    }
    None
}

fn width(text: &str) -> usize {
    text.chars().next().map_or(0, char::len_utf8)
}

fn identifier(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b >= 128
}

fn number(bytes: &[u8]) -> usize {
    let mut i = 1;
    while i < bytes.len() {
        let b = bytes[i];
        if !identifier(b)
            && !(b == b'.' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit))
            && !(matches!(b, b'+' | b'-') && matches!(bytes[i - 1], b'e' | b'E'))
        {
            break;
        }
        i += 1;
    }
    i
}

impl Language {
    fn word(
        self,
        word: &str,
        before: &str,
        after: &str,
        pending: Option<&'static str>,
        command: bool,
    ) -> &'static str {
        if let Some(kind) = pending {
            return kind;
        }
        for &(prefix, kind) in self.prefixes {
            if before.ends_with(prefix) {
                return kind;
            }
        }
        if let Some(kind) = lookup(self.words, word) {
            return kind;
        }
        if command {
            return "function";
        }
        let tail = after.trim_start_matches([' ', '\t']);
        for &(suffix, kind) in self.suffixes {
            if tail.starts_with(suffix) {
                return kind;
            }
        }
        if !self.uppercase.is_empty() && word.starts_with(char::is_uppercase) {
            if word.bytes().all(|b| !b.is_ascii_lowercase()) && word.len() > 1 {
                return "constant";
            }
            return self.uppercase;
        }
        ""
    }

    pub fn line(
        self,
        text: &str,
        move mut state: State,
        move mut emit: impl FnMut(usize, usize, &'static str),
    ) -> State {
        let mut i = 0;
        let mut pending = None;
        let mut command = self.command_start;
        while i < text.len() {
            let mut start = i;
            let rest = &text[i..];
            let b = text.as_bytes()[i];
            if state.active.is_none() {
                if b.is_ascii_whitespace() {
                    i += 1;
                    continue;
                }
                if self.label.is_some() && rest.chars().next() == self.label {
                    let word = i + width(rest);
                    let mut end = word;
                    while end < text.len() && identifier(text.as_bytes()[end]) {
                        end += 1;
                    }
                    if end > word && text[end..].chars().next() != self.label {
                        emit(i, end, "label");
                        i = end;
                        pending = None;
                        command = false;
                        continue;
                    }
                }
                for &region in self.regions {
                    if !region.open.is_empty() && rest.starts_with(region.open) {
                        state.active = Some(region);
                        state.depth = 1;
                        i += region.open.len();
                        break;
                    }
                }
            }
            let mut kind = "";
            if let Some(region) = state.active.take() {
                state.active = Some(region);
                kind = region.kind;
                if region.close.is_empty() {
                    i = text.trim_end_matches(['\n', '\r']).len().max(i);
                    state = State::default();
                } else {
                    while i < text.len() {
                        let tail = &text[i..];
                        if tail.starts_with(region.close) {
                            i += region.close.len();
                            state.depth -= 1;
                            if state.depth == 0 {
                                state.active = None;
                                if !self.quoted_key.is_empty()
                                    && text[i..].trim_start().starts_with(self.quoted_key)
                                {
                                    kind = "property";
                                }
                                break;
                            }
                        } else if region.nested && tail.starts_with(region.open) {
                            state.depth = state.depth.saturating_add(1);
                            i += region.open.len();
                        } else if region.escape.is_some() && tail.chars().next() == region.escape {
                            if start < i {
                                emit(start, i, kind);
                            }
                            let escape = i;
                            i += width(tail);
                            i += width(&text[i..]);
                            emit(escape, i, "escape");
                            start = i;
                        } else {
                            i += width(tail);
                        }
                    }
                    if !region.multiline {
                        state = State::default();
                    }
                }
            } else if b.is_ascii_digit() {
                i += number(rest.as_bytes());
                kind = "number";
            } else if identifier(b) {
                while i < text.len() && identifier(text.as_bytes()[i]) {
                    i += 1;
                }
                let word = &text[start..i];
                kind = self.word(word, &text[..start], &text[i..], pending, command);
                pending = lookup(self.following, word);
                command = false;
                if !kind.is_empty() {
                    emit(start, i, kind);
                }
                continue;
            } else {
                i += width(rest);
                if self.operators.contains(&text[start..i]) {
                    kind = "operator";
                }
            }
            pending = None;
            command = self.command_start && matches!(b, b';' | b'|' | b'&' | b'(');
            if start < i && !kind.is_empty() {
                emit(start, i, kind);
            }
        }
        state
    }
}

/// Replace the returned range of old rows with the rows passed to `scan`.
/// Each cached row must come from the same description and store the exact
/// source (including line ending) and the state returned by `Language::line`.
/// Comparing snapshots is linear. Only changed lines and their dependents
/// are lexed, even when the edit changes the number of lines.
pub fn update<T>(
    old: &[T],
    text: &str,
    read: impl Fn(&T) -> (&str, State),
    move mut scan: impl FnMut(&str, State) -> State,
) -> core::ops::Range<usize> {
    let mut lines = text.split_inclusive('\n');
    let mut first = 0;
    let mut state = State::default();
    while first < old.len() {
        let (source, after) = read(&old[first]);
        if lines.clone().next() != Some(source) {
            break;
        }
        lines.next();
        state = after;
        first += 1;
    }
    let mut end = old.len();
    while end > first && lines.clone().next_back() == Some(read(&old[end - 1]).0) {
        lines.next_back();
        end -= 1;
    }
    while let Some(source) = lines.next() {
        state = scan(source, state);
    }
    while end < old.len() {
        let incoming = if end == 0 {
            State::default()
        } else {
            read(&old[end - 1]).1
        };
        if state == incoming {
            break;
        }
        state = scan(read(&old[end]).0, state);
        end += 1;
    }
    first..end
}
