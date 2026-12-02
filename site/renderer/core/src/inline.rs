//! Inline markup in a text field (content/schema.flecs), as render/inline.ts: `code`, **strong**, *emphasis*,
//! [label](url), [[name]] and [label][name] for a reference under `refs`. Everything else is text, escaped. An
//! unknown reference or a link that is not http(s), / or # is an error.

use crate::js;
use crate::render::Served;
use crate::world::{Id, World};

pub fn esc(t: &str) -> String {
    let mut out = String::with_capacity(t.len());
    for c in t.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            c => out.push(c),
        }
    }
    out
}

enum Token<'a> {
    Code(&'a str),
    Strong(&'a str),
    Em(&'a str),
    Link { label: &'a str, href: &'a str },
    Ref { label: Option<&'a str>, name: &'a str },
}

/// JS line terminators (what JS `.` stops at).
fn is_line_terminator(c: char) -> bool {
    matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}')
}

/// JS `[\w-]` (ASCII word character or hyphen).
fn is_ref_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn line_prefix(s: &str) -> &str {
    match s.find(is_line_terminator) {
        Some(end) => &s[..end],
        None => s,
    }
}

/// Matches the earliest-branch inline token starting at the beginning of `rest`,
/// returning `(token, consumed_bytes)` with the same precedence as the original JS regex:
/// `` `([^`]+)` | \*\*({dot}+?)\*\* | \*({dot}+?)\* | \[\[([\w-]+)\]\] | \[([^\]]+)\]\[([\w-]+)\] | \[([^\]]+)\]\(([^)\s]+)\) ``.
fn match_at(rest: &str) -> Option<(Token<'_>, usize)> {
    match *rest.as_bytes().first()? {
        b'`' => {
            let after = &rest[1..];
            let end = after.find('`')?;
            if end == 0 {
                return None;
            }
            Some((Token::Code(&after[..end]), 1 + end + 1))
        }
        b'*' => {
            if let Some(after) = rest.strip_prefix("**") {
                let line = line_prefix(after);
                if let Some(first) = line.chars().next() {
                    let flen = first.len_utf8();
                    if let Some(rel) = line[flen..].find("**") {
                        let body = &line[..flen + rel];
                        return Some((Token::Strong(body), 2 + body.len() + 2));
                    }
                }
            }
            let after = &rest[1..];
            let line = line_prefix(after);
            let first = line.chars().next()?;
            let flen = first.len_utf8();
            let rel = line[flen..].find('*')?;
            let body = &line[..flen + rel];
            Some((Token::Em(body), 1 + body.len() + 1))
        }
        b'[' => {
            if let Some(after) = rest.strip_prefix("[[") {
                let n = after.bytes().take_while(|&c| is_ref_byte(c)).count();
                if n > 0 && after[n..].starts_with("]]") {
                    return Some((Token::Ref { label: None, name: &after[..n] }, 2 + n + 2));
                }
            }
            let inner = &rest[1..];
            let close = inner.find(']')?;
            if close == 0 {
                return None;
            }
            let label = &inner[..close];
            let after = &inner[close + 1..];
            if let Some(ref_rest) = after.strip_prefix('[') {
                let n = ref_rest.bytes().take_while(|&c| is_ref_byte(c)).count();
                if n > 0 && ref_rest[n..].starts_with(']') {
                    let consumed = 1 + close + 1 + 1 + n + 1;
                    return Some((
                        Token::Ref { label: Some(label), name: &ref_rest[..n] },
                        consumed,
                    ));
                }
            }
            if let Some(href_rest) = after.strip_prefix('(') {
                let href_len = href_rest
                    .char_indices()
                    .find(|&(_, c)| c == ')' || js::is_space(c))
                    .map_or(href_rest.len(), |(idx, _)| idx);
                if href_len > 0 && href_rest[href_len..].starts_with(')') {
                    let consumed = 1 + close + 1 + 1 + href_len + 1;
                    return Some((Token::Link { label, href: &href_rest[..href_len] }, consumed));
                }
            }
            None
        }
        _ => None,
    }
}

fn safe_href(h: &str) -> bool {
    h.starts_with("http://")
        || h.starts_with("https://")
        || h.starts_with('/')
        || h.starts_with('#')
}

/// The references a page can name: `refs`'s children, by name.
pub struct Refs<'w> {
    pub world: &'w World,
    pub parent: Option<Id>,
    /// Where the site is served: a link to a site path (`/rfcs/x`) goes under its base.
    pub served: &'w Served,
}

impl Refs<'_> {
    pub fn get(&self, name: &str) -> Option<Id> {
        let p = self.parent?;
        self.world.get(p).children.iter().copied().find(|c| self.world.get(*c).name == name)
    }
}

/// `text` as HTML. `cited` collects the references it names, in order of first use.
pub fn inline(text: &str, refs: &Refs, wher: &str, cited: &mut Vec<Id>) -> Result<String, String> {
    let mut html = String::new();
    let mut last = 0;
    let mut i = 0;
    let bytes = text.as_bytes();
    while i < bytes.len() {
        // '`', '*', '[' are ASCII (< 0x80), so they only occur on valid UTF-8 char boundaries.
        if matches!(bytes[i], b'`' | b'*' | b'[')
            && let Some((tok, len)) = match_at(&text[i..])
        {
            html += &esc(&text[last..i]);
            i += len;
            last = i;
            match tok {
                Token::Code(code) => {
                    html += &format!("<code>{}</code>", esc(code));
                }
                Token::Strong(strong) => {
                    html += &format!("<strong>{}</strong>", inline(strong, refs, wher, cited)?);
                }
                Token::Em(em) => {
                    html += &format!("<em>{}</em>", inline(em, refs, wher, cited)?);
                }
                Token::Link { label, href } => {
                    if !safe_href(href) {
                        return Err(format!("{wher}: link {href} is not http(s), / or #"));
                    }
                    html += &format!(
                        "<a href=\"{}\">{}</a>",
                        esc(&refs.served.href(href)),
                        inline(label, refs, wher, cited)?
                    );
                }
                Token::Ref { label, name } => {
                    let r =
                        refs.get(name).ok_or_else(|| format!("{wher}: no reference refs.{name}"))?;
                    if !cited.contains(&r) {
                        cited.push(r);
                    }
                    let v = refs
                        .world
                        .get(r)
                        .value("Ref")
                        .ok_or_else(|| format!("{wher}: refs.{name} is not a Ref"))?;
                    let shown = match label {
                        Some(label) => inline(label, refs, wher, cited)?,
                        None => esc(&js::string(v.get("label"))),
                    };
                    html += &format!(
                        "<a href=\"{}\">{shown}</a>",
                        esc(&refs.served.href(&js::string(v.get("href"))))
                    );
                }
            }
            continue;
        }
        i += 1;
    }
    Ok(html + &esc(&text[last..]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::world::{Entity, Scalar, Value};

    fn test_world() -> (World, Id) {
        let mut w = World::default();
        let refs_id = w.spawn(None, Entity { name: "refs".into(), ..Entity::default() }).unwrap();
        let mut ref_val = Value::new();
        ref_val.insert("label".into(), Scalar::Str("Zig & IO".into()));
        ref_val.insert("href".into(), Scalar::Str("https://ziglang.org".into()));
        w.spawn(
            Some(refs_id),
            Entity {
                name: "zig_io".into(),
                values: vec![("Ref".into(), ref_val)],
                ..Entity::default()
            },
        )
        .unwrap();
        (w, refs_id)
    }

    #[test]
    fn formats_tokens_and_nesting() {
        let (w, refs_id) = test_world();
        let served = Served { origin: String::new(), base: "/blaze".into() };
        let refs = Refs { world: &w, parent: Some(refs_id), served: &served };
        let mut cited = Vec::new();
        let out = inline(
            "Use `a < b`, **bold *em*!**, [site](/rfcs/x), [[zig_io]], and [**see**][zig_io].",
            &refs,
            "test",
            &mut cited,
        )
        .unwrap();
        assert_eq!(
            out,
            "Use <code>a &lt; b</code>, <strong>bold <em>em</em>!</strong>, \
             <a href=\"/blaze/rfcs/x\">site</a>, <a href=\"https://ziglang.org\">Zig &amp; IO</a>, \
             and <a href=\"https://ziglang.org\"><strong>see</strong></a>."
        );
        assert_eq!(cited.len(), 1);
    }

    #[test]
    fn matches_js_regex_edge_cases() {
        let (w, refs_id) = test_world();
        let served = Served::default();
        let refs = Refs { world: &w, parent: Some(refs_id), served: &served };
        let mut cited = Vec::new();

        // Non-greedy `**(.+?)**` stops at the first `**`, leaving the third `*`.
        assert_eq!(
            inline("**bold *em***", &refs, "t", &mut cited).unwrap(),
            "<strong>bold *em</strong>*"
        );

        // Empty backticks skipped; second backtick opens `foo`.
        assert_eq!(inline("``foo`", &refs, "t", &mut cited).unwrap(), "`<code>foo</code>");
        // Line terminators stop * and **, but not `code`.
        assert_eq!(inline("**a\nb**", &refs, "t", &mut cited).unwrap(), "**a\nb**");
        assert_eq!(inline("`a\nb`", &refs, "t", &mut cited).unwrap(), "<code>a\nb</code>");
        // `****` falls through ** to *(*)* leaving trailing *.
        assert_eq!(inline("****", &refs, "t", &mut cited).unwrap(), "<em>*</em>*");
        // JS Unicode space inside href rejects the link syntax.
        assert_eq!(
            inline("[a](https://x\u{a0}y)", &refs, "t", &mut cited).unwrap(),
            "[a](https://x\u{a0}y)"
        );
        // Unsafe href errors.
        assert!(inline("[x](javascript:alert(1))", &refs, "t", &mut cited).is_err());
        // Unknown ref errors.
        assert!(inline("[[missing]]", &refs, "t", &mut cited).is_err());
    }
}
