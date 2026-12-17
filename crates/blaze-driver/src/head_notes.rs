//! Head refusal records and the grouped diagnostics derived from them.
//! A missing cell denotes the whole task. A separate terminal cause lets
//! different paths to a failed head share one group.

use blaze_ids::{ContentId, Hasher};
use blaze_own::{Alloc, String, Vec};
use bstd::int::{Int, idx};
use bstd::mem::Frame;

const SEP: char = '\u{1F}';
/// The most reasons the closing lines print.
pub const MOST_GROUPS: usize = 20;
/// The heads a reason's line names.
const NAMED: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RootKind {
    Head,
    Constant,
    Engine,
}

impl RootKind {
    pub fn tag(self) -> &'static str {
        match self {
            Self::Head => "",
            Self::Constant => "const/",
            Self::Engine => "engine/",
        }
    }

    /// Each field includes its little-endian u64 byte length.
    pub fn digest(self, domain: &'static str, words: &str, group: &str) -> ContentId {
        Hasher::new(domain).part(self.tag().as_bytes()).part(words.as_bytes()).part(group.as_bytes()).finish()
    }
}

/// Keep the rendered text in the request's allocator.
pub fn leak(g: Alloc<'static>, args: core::fmt::Arguments<'_>) -> &'static str {
    blaze_own::Box::leak_static(blaze_own::text::format(g, args).into_boxed_str())
}

/// A seed has no task cell and carries its own reason.
pub fn seed_words<'f>(head: &'static str, why: &'static str, frame: &'f Frame) -> String<&'f Frame> {
    words(None, RootKind::Head, head, why, why, frame)
}

fn push_part(out: &mut String<&Frame>, part: &str) {
    out.push(SEP);
    for ch in part.chars() {
        out.push(if ch == SEP { ' ' } else { ch });
    }
}

/// Encode a cell as 32 lowercase hex digits or a dash, then the separated fields.
pub fn words<'f>(
    cell: Option<[u8; 16]>, kind: RootKind, head: &str, why: &str, group: &str, frame: &'f Frame,
) -> String<&'f Frame> {
    let mut out = String::new_in(frame);
    out.push_str(kind.tag());
    match cell {
        Some(bytes) => {
            for byte in bytes {
                out.push(hex(byte >> 4));
                out.push(hex(byte & 0xf));
            }
        }
        None => out.push('-'),
    }
    push_part(&mut out, head);
    push_part(&mut out, why);
    if group != why {
        push_part(&mut out, group);
    }
    out
}

fn hex(nibble: u8) -> char {
    let value = nibble & 0xf;
    char::from(if value < 10 { b'0' + value } else { b'a' + (value - 10) })
}

fn unhex(ch: u8) -> Option<u8> {
    if ch.is_ascii_digit() {
        Some(ch - b'0')
    } else if (b'a'..=b'f').contains(&ch) {
        Some(ch - b'a' + 10)
    } else {
        None
    }
}

/// Decode exactly three or four fields, borrowing the head, reason and optional group.
pub fn parse(words: &str) -> Option<(Option<[u8; 16]>, RootKind, &str, &str, Option<&str>)> {
    let mut parts = words.split(SEP);
    let (cell, head, why) = (parts.next()?, parts.next()?, parts.next()?);
    let (kind, cell) = [RootKind::Constant, RootKind::Engine, RootKind::Head]
        .into_iter()
        .find_map(|kind| cell.strip_prefix(kind.tag()).map(|cell| (kind, cell)))?;
    let cell = if cell == "-" {
        None
    } else {
        let Ok(digits) = <&[u8; 32]>::try_from(cell.as_bytes()) else { return None };
        let mut bytes = [0u8; 16];
        for (byte, pair) in bytes.iter_mut().zip(digits.chunks_exact(2)) {
            let [high, low] = pair else { return None };
            *byte = unhex(*high)? << 4 | unhex(*low)?;
        }
        Some(bytes)
    };
    let group = parts.next();
    parts.next().is_none().then_some((cell, kind, head, why, group))
}

/// One terminal reason and all its distinct head paths in lexical order.
pub struct Group<'a, 'b> {
    why: &'b str,
    rows: &'a [(&'b str, &'b str)],
}

impl Group<'_, '_> {
    /// Cache exactly the fields printed in the group line.
    pub fn digest(&self) -> ContentId {
        let mut h = Hasher::new("blaze-cli rendered head group 1");
        h.update(&self.rows.len().widen_to::<u64>().to_le_bytes()).part(self.why.as_bytes());
        for (_, head) in self.rows.iter().take(NAMED) {
            h.part(head.as_bytes());
        }
        h.finish()
    }

    pub fn line<'f>(&self, frame: &'f Frame) -> String<&'f Frame> {
        let count = self.rows.len();
        let why = self.why;
        let mut line = blaze_own::text::format(frame, format_args!("heads: {count} head(s) failed: {why}: first "));
        for (i, (_, head)) in self.rows.iter().take(NAMED).enumerate() {
            if i != 0 {
                line.push_str(", ");
            }
            line.push('`');
            line.push_str(head);
            line.push('`');
        }
        line
    }
}

/// A head in two units can have two cells and the same path and reason.
/// Count it once and rank reasons by descending count, then alphabetically.
pub fn groups<'a, 'b, 'f>(
    all: &'a mut Vec<(&'b str, &'b str), &'f Frame>,
    frame: &'f Frame,
) -> Vec<Group<'a, 'b>, &'f Frame> {
    all.as_mut_slice().sort_unstable();
    all.dedup();
    let mut groups = Vec::new_in(frame);
    for rows in all.as_slice().chunk_by(|a, b| a.0 == b.0) {
        if let Some(first) = rows.first() {
            groups.push(Group { why: first.0, rows });
        }
    }
    groups.as_mut_slice().sort_unstable_by(|a, b| b.rows.len().cmp(&a.rows.len()).then(a.why.cmp(b.why)));
    groups
}

/// Only show an unresolved path when the range cuts path text with the
/// failed segment in the item's own signature.
pub fn written_path(signature: &str, start: u32, end: u32, at: usize) -> Option<&str> {
    let text = signature.get(idx(start)..idx(end))?;
    let spelled = !text.is_empty() && text.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | ':' | '<' | '>' | ',' | ' ' | '$' | '\'' | '&' | '(' | ')' | '[' | ']' | ';' | '=' | '\n'));
    (spelled && text.split("::").count() > at).then_some(text)
}

#[cfg(test)]
mod tests {
    use super::{RootKind, parse, written_path};

    #[test]
    fn records_preserve_classification_and_optional_terminal_reason() {
        assert_eq!(parse("-\x1fh\x1fw"), Some((None, RootKind::Head, "h", "w", None)));
        assert_eq!(parse("engine/-\x1fh\x1fw"), Some((None, RootKind::Engine, "h", "w", None)));
        assert_eq!(
            parse("const/abababababababababababababababab\x1fh\x1fw\x1fg"),
            Some((Some([0xab; 16]), RootKind::Constant, "h", "w", Some("g"))),
        );
        assert_eq!(parse("const/ab\x1fh\x1fw"), None);
        assert_eq!(parse("ABABABABABABABABABABABABABABABAB\x1fh\x1fw"), None);
        assert_eq!(parse("-\x1fh\x1fw\x1fg\x1fextra"), None);
    }

    #[test]
    fn path_requires_valid_text_and_the_failed_segment() {
        assert_eq!(written_path("α::b", 0, 5, 1), Some("α::b"));
        assert_eq!(written_path("α::b", 1, 5, 1), None);
        assert_eq!(written_path("α::b", 0, 5, 2), None);
    }
}
