// Copied from https://github.com/rust-lang/cargo/blob/367fd9f213750cd40317803dd0a5a3ce3f0c676d/src/cargo/util/frontmatter.rs
#![expect(dead_code)] // avoid editing
#![expect(unreachable_pub)] // avoid editing

type Span = core::ops::Range<usize>;

/// blaze: the part of winnow's `LocatingSlice<&str>` that cargo's code reads, so that winnow is
/// no dependency: the text not yet taken, and where it starts in the whole.
struct Cursor<'s> {
    raw: &'s str,
    at: usize,
}

impl<'s> Cursor<'s> {
    fn as_ref(&self) -> &'s str {
        &self.raw[self.at..]
    }

    fn current_token_start(&self) -> usize {
        self.at
    }

    fn eof_offset(&self) -> usize {
        self.raw.len() - self.at
    }

    /// The next `len` bytes, taken.
    fn next_slice(&mut self, len: usize) -> &'s str {
        let taken = &self.raw[self.at..self.at + len];
        self.at += len;
        taken
    }

    /// Where `needle` is first in what is not yet taken, from its start.
    fn find_slice(&self, needle: &str) -> Option<Span> {
        self.as_ref().find(needle).map(|start| start..start + needle.len())
    }
}

/// Trim a fence's trailing text while retaining its byte position in the script.
fn trim_fence_text(text: &str, fence_end: usize) -> (usize, &str) {
    let rest = text.trim_start_matches(rustc_lexer::is_horizontal_whitespace);
    let start = fence_end + (text.len() - rest.len());
    (start, rest.trim_end_matches(rustc_lexer::is_horizontal_whitespace))
}

#[derive(Debug)]
pub struct ScriptSource<'s> {
    /// The full file
    raw: &'s str,
    /// The `#!/usr/bin/env cargo` line, if present
    shebang: Option<Span>,
    /// The code fence opener (`---`)
    open: Option<Span>,
    /// Trailing text after `ScriptSource::open` that identifies the meaning of
    /// `ScriptSource::frontmatter`
    info: Option<Span>,
    /// The lines between `ScriptSource::open` and `ScriptSource::close`
    frontmatter: Option<Span>,
    /// The code fence closer (`---`)
    close: Option<Span>,
    /// All content after the frontmatter and shebang
    content: Span,
}

/// Structural scans need only the boundary, including on malformed input.
trait ScriptFailure {
    fn build(diagnostic: impl FnOnce() -> FrontmatterError) -> Self;
}

impl ScriptFailure for FrontmatterError {
    fn build(diagnostic: impl FnOnce() -> FrontmatterError) -> Self {
        diagnostic()
    }
}

impl ScriptFailure for () {
    fn build(_: impl FnOnce() -> FrontmatterError) {}
}

impl<'s> ScriptSource<'s> {
    pub fn parse(raw: &'s str) -> Result<Self, FrontmatterError> {
        Self::parse_with(raw)
    }

    pub(crate) fn parse_prefix(raw: &'s str) -> Result<Self, ()> {
        Self::parse_with(raw)
    }

    fn parse_with<E: ScriptFailure>(raw: &'s str) -> Result<Self, E> {
        let content_end = raw.len();
        let mut source = Self {
            raw,
            shebang: None,
            open: None,
            info: None,
            frontmatter: None,
            close: None,
            content: 0..content_end,
        };

        let mut input = Cursor { raw, at: 0 };

        if let Some(shebang_end) = strip_shebang(input.as_ref()) {
            let shebang_start = input.current_token_start();
            let _ = input.next_slice(shebang_end);
            let shebang_end = input.current_token_start();
            source.shebang = Some(shebang_start..shebang_end);
            source.content = shebang_end..content_end;
        }

        // Whitespace may precede a frontmatter but must end with a newline
        if let Some(nl_end) = strip_ws_lines(input.as_ref()) {
            let _ = input.next_slice(nl_end);
        }

        // Opens with a line that starts with 3 or more `-` followed by an optional identifier
        const FENCE_CHAR: char = '-';
        let fence_length = input
            .as_ref()
            .char_indices()
            .find_map(|(i, c)| (c != FENCE_CHAR).then_some(i))
            .unwrap_or_else(|| input.eof_offset());
        let open_start = input.current_token_start();
        let fence_pattern = input.next_slice(fence_length);
        let open_end = input.current_token_start();
        match fence_length {
            0 => {
                return Ok(source);
            }
            1 | 2 => {
                // either not a frontmatter or invalid frontmatter opening
                return Err(E::build(|| FrontmatterError::new(
                    // alloc: the error path.
                    format!(
                        "found {fence_length} `{FENCE_CHAR}` in rust frontmatter, expected at least 3"
                    ),
                    raw.len()..raw.len(),
                ).push_visible_span(open_start..open_end)));
            }
            _ => {}
        }
        source.open = Some(open_start..open_end);
        let Some(info_nl) = input.find_slice("\n") else {
            return Err(E::build(|| FrontmatterError::new(
                // alloc: the error path.
                format!("unclosed frontmatter; expected `{fence_pattern}`"),
                raw.len()..raw.len(),
            )
            .push_visible_span(open_start..open_end)));
        };
        let info = input.next_slice(info_nl.start);
        let info = info.strip_suffix('\r').unwrap_or(info); // already excludes `\n`
        let (info_start, info) = trim_fence_text(info, open_end);
        if !info.is_empty() {
            let info_end = info_start + info.len();
            // Match rustc_lexer's extended identifier after removing the line break.
            // Otherwise a malformed opener can hide the entire fence from the parser.
            for (offset, c) in info.char_indices() {
                let valid = if offset == 0 {
                    rustc_lexer::is_id_start(c)
                } else {
                    rustc_lexer::is_id_continue(c) || matches!(c, '-' | '.')
                };
                if !valid {
                    let start = info_start + offset;
                    return Err(E::build(|| FrontmatterError::new(
                        "invalid character in frontmatter info string",
                        start..start + c.len_utf8(),
                    )
                    .push_visible_span(open_start..open_end)));
                }
            }
            source.info = Some(info_start..info_end);
        }

        // blaze: scan each line once, keeping the first longest short fence for recovery.
        let _ = input.next_slice(1); // newline after the info string
        let frontmatter_start = input.current_token_start();
        let mut shorter: Span = 0..0;
        let close_start = loop {
            let start = input.current_token_start();
            let dashes = input.as_ref().bytes().take_while(|&b| b == b'-').count();
            if dashes >= fence_length {
                break start;
            }
            if dashes >= 3 && dashes > shorter.len() {
                shorter = start..start + dashes;
            }
            if let Some(nl) = input.find_slice("\n") {
                let _ = input.next_slice(nl.end);
                continue;
            }
            if !shorter.is_empty() {
                let fewer_dashes = fence_length - shorter.len();
                return Err(E::build(|| FrontmatterError::new(
                    // alloc: the error path.
                    format!(
                        "closing code fence has {fewer_dashes} less `-` than the opening fence"
                    ),
                    shorter,
                )
                .push_visible_span(open_start..open_end)));
            }
            return Err(E::build(|| FrontmatterError::new(
                // alloc: the error path.
                format!("unclosed frontmatter; expected `{fence_pattern}`"),
                raw.len()..raw.len(),
            )
            .push_visible_span(open_start..open_end)));
        };
        source.frontmatter = Some(frontmatter_start..close_start);
        let _ = input.next_slice(fence_length);
        let close_end = input.current_token_start();
        source.close = Some(close_start..close_end);

        let nl = input.find_slice("\n");
        let after_closing_fence =
            input.next_slice(nl.map(|span| span.end).unwrap_or_else(|| input.eof_offset()));
        let content_start = input.current_token_start();
        let extra_dashes = after_closing_fence.chars().take_while(|b| *b == FENCE_CHAR).count();
        if 0 < extra_dashes {
            let extra_start = close_end;
            let extra_end = extra_start + extra_dashes;
            return Err(E::build(|| FrontmatterError::new(
                // alloc: the error path.
                format!("closing code fence has {extra_dashes} more `-` than the opening fence"),
                extra_start..extra_end,
            )
            .push_visible_span(open_start..open_end)));
        } else {
            let after_closing_fence = strip_newline(after_closing_fence);
            let (after_start, after_closing_fence) = trim_fence_text(after_closing_fence, close_end);
            if !after_closing_fence.is_empty() {
                // extra characters beyond the original fence pattern
                let after_end = after_start + after_closing_fence.len();
                return Err(E::build(|| FrontmatterError::new(
                    // alloc: the error path.
                    "unexpected characters after frontmatter close",
                    after_start..after_end,
                )
                .push_visible_span(open_start..open_end)));
            }
        }

        source.content = content_start..content_end;

        if let Some(nl_end) = strip_ws_lines(input.as_ref()) {
            let _ = input.next_slice(nl_end);
        }
        let fence_length = input
            .as_ref()
            .char_indices()
            .find_map(|(i, c)| (c != FENCE_CHAR).then_some(i))
            .unwrap_or_else(|| input.eof_offset());
        if 0 < fence_length {
            let fence_start = input.current_token_start();
            let fence_end = fence_start + fence_length;
            return Err(E::build(|| FrontmatterError::new(
                // alloc: the error path.
                "only one frontmatter is supported",
                fence_start..fence_end,
            )
            .push_visible_span(open_start..open_end)
            .push_visible_span(close_start..close_end)));
        }

        Ok(source)
    }

    pub fn shebang(&self) -> Option<&'s str> {
        // clone: a range, two words and no heap.
        self.raw.get(self.shebang.clone()?)
    }

    pub fn shebang_span(&self) -> Option<Span> {
        // clone: a range, two words and no heap.
        self.shebang.clone()
    }

    pub fn open_span(&self) -> Option<Span> {
        // clone: a range, two words and no heap.
        self.open.clone()
    }

    pub fn info(&self) -> Option<&'s str> {
        // clone: a range, two words and no heap.
        self.raw.get(self.info.clone()?)
    }

    pub fn info_span(&self) -> Option<Span> {
        // clone: a range, two words and no heap.
        self.info.clone()
    }

    pub fn frontmatter(&self) -> Option<&'s str> {
        // clone: a range, two words and no heap.
        self.raw.get(self.frontmatter.clone()?)
    }

    pub fn frontmatter_span(&self) -> Option<Span> {
        // clone: a range, two words and no heap.
        self.frontmatter.clone()
    }

    pub fn close_span(&self) -> Option<Span> {
        // clone: a range, two words and no heap.
        self.close.clone()
    }

    pub fn content(&self) -> &'s str {
        // clone: a range, two words and no heap.
        &self.raw[self.content.clone()]
    }

    pub fn content_span(&self) -> Span {
        // clone: a range, two words and no heap.
        self.content.clone()
    }
}

/// Returns the index after the shebang line and its newline, if present. Whether the line is
/// one is rustc's rule (`rustc_lexer::strip_shebang`: a `[` after whitespace and comments makes
/// it an inner attribute); the token takes the newline too, as cargo's does.
pub fn strip_shebang(input: &str) -> Option<usize> {
    rustc_lexer::strip_shebang(input)?;
    Some(input.find('\n').map(|pos| pos + 1).unwrap_or(input.len()))
}

/// Returns the index after any lines with only whitespace, if present
pub fn strip_ws_lines(input: &str) -> Option<usize> {
    let ws_end = input.find(|c| !rustc_lexer::is_whitespace(c)).unwrap_or(input.len());
    if ws_end == 0 {
        return None;
    }

    let nl_start = input.get(..ws_end)?.rfind('\n')?;
    let nl_end = nl_start + 1;
    Some(nl_end)
}

fn strip_newline(text: &str) -> &str {
    text.strip_suffix("\r\n").or_else(|| text.strip_suffix('\n')).unwrap_or(text)
}

#[derive(Debug)]
pub struct FrontmatterError {
    message: String,
    primary_span: Span,
    visible_spans: Vec<Span>,
}

impl FrontmatterError {
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        // alloc: the error path.
        Self { message: message.into(), primary_span: span, visible_spans: Vec::new() }
    }

    pub fn push_visible_span(mut self, span: Span) -> Self {
        self.visible_spans.push(span);
        self
    }

    pub fn message(&self) -> &str {
        self.message.as_str()
    }

    pub fn primary_span(&self) -> Span {
        // clone: a range, two words and no heap.
        self.primary_span.clone()
    }

    pub fn visible_spans(&self) -> &[Span] {
        &self.visible_spans
    }
}

impl core::fmt::Display for FrontmatterError {
    fn fmt(&self, fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.message.fmt(fmt)
    }
}

impl core::error::Error for FrontmatterError {}

#[cfg(test)]
mod tests {
    use super::ScriptSource;

    #[test]
    fn info_uses_the_lexer_identifier_rules_after_line_break_normalization() {
        for info in ["", "cargo", "α-b.toml", "_x", "cargo bad", "1cargo", ".cargo", "x€"] {
            let text = format!("---  {info}\t\n---\nfn f() {{}}");
            let token = rustc_lexer::Cursor::new(&text, rustc_lexer::FrontmatterAllowed::Yes)
                .advance_token();
            let rustc_lexer::TokenKind::Frontmatter { invalid_infostring, .. } = token.kind else {
                panic!("expected a frontmatter token")
            };
            assert_eq!(ScriptSource::parse(&text).is_err(), invalid_infostring, "{info:?}");
            assert_eq!(ScriptSource::parse_prefix(&text).is_err(), invalid_infostring, "{info:?}");
            let crlf = text.replace('\n', "\r\n");
            assert_eq!(ScriptSource::parse(&crlf).is_err(), invalid_infostring, "{info:?}");
        }
        let text = "---α€\n---";
        let Err(error) = ScriptSource::parse(text) else { panic!("accepted invalid info character") };
        assert_eq!(&text[error.primary_span()], "€");
    }

    #[test]
    fn closing_fence_prefers_first_match_then_earliest_longest_short_fence() {
        let Ok(script) = ScriptSource::parse("----\r\n---\r\n----\r\nfn f() {}") else {
            panic!("expected matching fence");
        };
        assert_eq!(script.frontmatter(), Some("---\r\n"));
        assert_eq!(script.content(), "fn f() {}");
        let Err(extra) = ScriptSource::parse("----\n-----\n----") else { panic!("accepted extra dash") };
        assert_eq!(extra.primary_span(), 9..10);
        let Err(short) = ScriptSource::parse("-----\n---\n----\n----") else { panic!("accepted short fences") };
        assert_eq!(short.primary_span(), 10..14);
    }

    #[test]
    fn unterminated_long_fence_ignores_non_fence_dashes() {
        let text = format!("{}\n{}---\n--\n-", "-".repeat(8192), "x".repeat(8192));
        let Err(error) = ScriptSource::parse(&text) else { panic!("accepted missing fence") };
        assert_eq!(error.primary_span(), text.len()..text.len());
        assert!(error.message().starts_with("unclosed frontmatter"));
    }

    /// cargo's `strip_shebang`, which this file had: a `[` right after the `#!` and whitespace.
    fn cargo_strip_shebang(input: &str) -> Option<usize> {
        let rest = input.strip_prefix("#!")?;
        if rest.trim_start().starts_with('[') {
            return None;
        }
        Some(input.find('\n').map(|pos| pos + 1).unwrap_or(input.len()))
    }

    #[test]
    fn shebangs_are_rustcs_with_their_newline() {
        for text in [
            "#!/usr/bin/env cargo\nfn main() {}",
            "#!x",
            "#!x\r\nfn f() {}",
            "#![allow(x)]",
            "#! \n [a]",
            "fn f() {}",
            "#",
        ] {
            assert_eq!(super::strip_shebang(text), cargo_strip_shebang(text), "{text:?}");
        }
        // Only rustc counts comments as whitespace before the `[`.
        for text in ["#! /* c */ [allow(x)]", "#!// c\n[allow(x)]"] {
            assert_eq!(cargo_strip_shebang(text).map(|_| ()), Some(()), "{text:?}");
            assert_eq!(super::strip_shebang(text), None, "{text:?}");
        }
    }

    /// The `is_whitespace` and `is_horizontal_whitespace` this file had (Pattern_White_Space).
    #[test]
    fn whitespace_is_rustc_lexers() {
        let old_ws = |c: char| {
            matches!(
                c,
                '\u{A}'
                    | '\u{B}'
                    | '\u{C}'
                    | '\u{D}'
                    | '\u{85}'
                    | '\u{2028}'
                    | '\u{2029}'
                    | '\u{200E}'
                    | '\u{200F}'
                    | '\t'
                    | ' '
            )
        };
        for c in (0..=u32::from(char::MAX)).filter_map(char::from_u32) {
            assert_eq!(rustc_lexer::is_whitespace(c), old_ws(c), "{c:?}");
            assert_eq!(rustc_lexer::is_horizontal_whitespace(c), matches!(c, '\t' | ' '), "{c:?}");
        }
    }
}
