// Follows `src/tools/rustfmt/src/string.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

// Format string literals.

use crate::config::Config;
use crate::shape::Shape;
use crate::utils::{unicode_str_width, wrap_str};
use core::ops::Range;

const MIN_STRING: usize = 10;

/// Describes the layout of a piece of text.
pub(crate) struct StringFormat<'a> {
    /// The opening sequence of characters for the piece of text
    pub(crate) opener: &'a str,
    /// The closing sequence of characters for the piece of text
    pub(crate) closer: &'a str,
    /// The opening sequence of characters for a line
    pub(crate) line_start: &'a str,
    /// The closing sequence of characters for a line
    pub(crate) line_end: &'a str,
    /// The allocated box to fit the text into
    pub(crate) shape: Shape,
    /// Trim trailing whitespaces
    pub(crate) trim_end: bool,
    pub(crate) config: &'a Config,
}

impl<'a> StringFormat<'a> {
    pub(crate) fn new(shape: Shape, config: &'a Config) -> StringFormat<'a> {
        StringFormat {
            opener: "\"",
            closer: "\"",
            line_start: " ",
            line_end: "\\",
            shape,
            trim_end: false,
            config,
        }
    }

    /// Returns the maximum number of graphemes that is possible on a line while taking the
    /// indentation into account.
    ///
    /// If we cannot put at least a single character per line, the rewrite won't succeed.
    fn max_width_with_indent(&self) -> Option<usize> {
        Some(
            self.shape
                .width
                .checked_sub(self.opener.len() + self.line_end.len() + 1)?
                + 1,
        )
    }

    /// Like max_width_with_indent but the indentation is not subtracted.
    /// This allows to fit more graphemes from the string on a line when
    /// SnippetState::EndWithLineFeed.
    fn max_width_without_indent(&self) -> Option<usize> {
        self.config.max_width().checked_sub(self.line_end.len())
    }
}

pub(crate) fn rewrite_string<'a>(
    orig: &str,
    fmt: &StringFormat<'a>,
    newline_max_chars: usize,
) -> Option<String> {
    let max_width_with_indent = fmt.max_width_with_indent()?;
    let max_width_without_indent = fmt.max_width_without_indent()?;
    let indent_with_newline = fmt.shape.indent.to_string_with_newline(fmt.config);
    let indent_without_newline = fmt.shape.indent.to_string(fmt.config);

    // Strip line breaks.
    // With this regex applied, all remaining whitespaces are significant
    let stripped_str = strip_line_breaks(orig)?;

    let graphemes = blaze_unicode::graphemes(&stripped_str).collect::<Vec<&str>>();

    // `cur_start` is the position in `orig` of the start of the current line.
    let mut cur_start = 0;
    let mut result = String::with_capacity(stripped_str.len().min(crate::MAX_INITIAL_CAPACITY));
    result.push_str(fmt.opener);

    // Snip a line at a time from `stripped_str` until it is used up. Push the snippet
    // onto result.
    let mut cur_max_width = max_width_with_indent;
    let mut remaining_width = graphemes_width(&graphemes);
    let urls = if remaining_width > cur_max_width && contains_url_scheme(&stripped_str) {
        url_ranges(&graphemes)
    } else {
        Vec::new()
    };
    let is_bareline_ok = fmt.line_start.is_empty() || is_whitespace(fmt.line_start);
    loop {
        let remaining = graphemes.get(cur_start..)?;
        // All the input starting at cur_start fits on the current line
        if remaining_width <= cur_max_width {
            for (i, grapheme) in remaining.iter().enumerate() {
                if is_new_line(grapheme) {
                    // take care of blank lines
                    result = trim_end_but_line_feed(fmt.trim_end, result);
                    result.push('\n');
                    if !is_bareline_ok && cur_start + i + 1 < graphemes.len() {
                        result.push_str(&indent_without_newline);
                        result.push_str(fmt.line_start);
                    }
                } else {
                    result.push_str(grapheme);
                }
            }
            result = trim_end_but_line_feed(fmt.trim_end, result);
            break;
        }

        // The input starting at cur_start needs to be broken
        let consumed = match break_string(
            cur_max_width,
            fmt.trim_end,
            fmt.line_end,
            remaining,
            cur_start,
            &urls,
        )? {
            SnippetState::LineEnd(line, len) => {
                result.push_str(&line);
                result.push_str(fmt.line_end);
                result.push_str(&indent_with_newline);
                result.push_str(fmt.line_start);
                cur_max_width = newline_max_chars;
                len
            }
            SnippetState::EndWithLineFeed(line, len) => {
                if line == "\n" && fmt.trim_end {
                    result = trim_end_but_line_feed(true, result);
                }
                result.push_str(&line);
                if len == remaining.len() {
                    break;
                }
                if is_bareline_ok {
                    // the next line can benefit from the full width
                    cur_max_width = max_width_without_indent;
                } else {
                    result.push_str(&indent_without_newline);
                    result.push_str(fmt.line_start);
                    cur_max_width = max_width_with_indent;
                }
                len
            }
            SnippetState::EndOfInput(line) => {
                result.push_str(&line);
                break;
            }
        };
        if consumed == 0 {
            return None;
        }
        remaining_width = remaining_width.checked_sub(graphemes_width(remaining.get(..consumed)?))?;
        cur_start += consumed;
    }

    result.push_str(fmt.closer);
    wrap_str(
        result,
        fmt.config.max_width(),
        fmt.config.tab_spaces(),
        fmt.shape,
    )
}

pub(crate) fn contains_url_scheme(s: &str) -> bool {
    s.contains("https://") || s.contains("http://") || s.contains("ftp://") || s.contains("file://")
}

/// Index URL words once, in graphemes. A long punctuation-heavy word can
/// otherwise be scanned and concatenated again for every break inside it.
fn url_ranges(graphemes: &[&str]) -> Vec<Range<usize>> {
    let mut urls = Vec::new();
    let mut start = 0;
    for word in graphemes.split(|g| is_whitespace(g)) {
        let end = start + word.len();
        if word.contains(&":") && contains_url_scheme(&word.concat()) {
            urls.push(start..end);
        }
        start = end + 1;
    }
    urls
}

/// Trims whitespaces to the right except for the line feed character.
fn trim_end_but_line_feed(trim_end: bool, mut result: String) -> String {
    let whitespace_except_line_feed = |c: char| c.is_whitespace() && c != '\n';
    if trim_end {
        result.truncate(result.trim_end_matches(whitespace_except_line_feed).len());
    }
    result
}

/// Result of breaking a string so it fits in a line and the state it ended in.
/// The state informs about what to do with the snippet and how to continue the breaking process.
#[derive(Debug, PartialEq)]
enum SnippetState {
    /// The input could not be broken and so rewriting the string is finished.
    EndOfInput(String),
    /// The input could be broken and the returned snippet should be ended with a
    /// `[StringFormat::line_end]`. The next snippet needs to be indented.
    ///
    /// The returned string is the line to print out and the number is the length that got read in
    /// the text being rewritten. That length may be greater than the returned string if trailing
    /// whitespaces got trimmed.
    LineEnd(String, usize),
    /// The input could be broken but a newline is present that cannot be trimmed. The next snippet
    /// to be rewritten *could* use more width than what is specified by the given shape. For
    /// example with a multiline string, the next snippet does not need to be indented, allowing
    /// more characters to be fit within a line.
    ///
    /// The returned string is the line to print out and the number is the length that got read in
    /// the text being rewritten.
    EndWithLineFeed(String, usize),
}

fn not_whitespace_except_line_feed(g: &str) -> bool {
    is_new_line(g) || !is_whitespace(g)
}

/// Break the input string at a boundary character around the offset `max_width`. A boundary
/// character is either a punctuation or a whitespace.
/// FIXME(issue#3281): We must follow UAX#14 algorithm instead of this.
fn break_string(
    max_width: usize,
    trim_end: bool,
    line_end: &str,
    input: &[&str],
    start: usize,
    urls: &[Range<usize>],
) -> Option<SnippetState> {
    let break_at = |index: usize| {
        let prefix = input.get(..=index)?;
        // Take in any whitespaces to the left/right of `input[index]` while
        // preserving line feeds
        let index_minus_ws = prefix
            .iter()
            .rposition(|grapheme| not_whitespace_except_line_feed(grapheme))
            .unwrap_or(index);
        // Take into account newlines occurring in input[0..=index], i.e., the possible next new
        // line. If there is one, then text after it could be rewritten in a way that the available
        // space is fully used.
        for (i, grapheme) in prefix.iter().enumerate() {
            if is_new_line(grapheme) {
                if i <= index_minus_ws {
                    let text = prefix.get(..i)?.concat();
                    let mut line = text.as_str();
                    if trim_end {
                        line = line.trim_end();
                    }
                    return Some(SnippetState::EndWithLineFeed(format!("{}\n", line), i + 1));
                }
                break;
            }
        }

        let mut index_plus_ws = input.len().checked_sub(1)?;
        for (i, grapheme) in input.get(prefix.len()..)?.iter().enumerate() {
            if is_new_line(grapheme) {
                let end = index + 1 + i;
                let mut line = trim_end_but_line_feed(trim_end, input.get(..end)?.concat());
                line.push('\n');
                return Some(SnippetState::EndWithLineFeed(line, end + 1));
            } else if not_whitespace_except_line_feed(grapheme) {
                index_plus_ws = index + i;
                break;
            }
        }

        let last = if trim_end { index_minus_ws } else { index_plus_ws };
        let line = input.get(..=last)?.concat();
        if index_plus_ws + 1 == input.len() {
            // A URL or trailing whitespace can consume the entire remaining input.
            Some(SnippetState::EndOfInput(trim_end_but_line_feed(trim_end, line)))
        } else {
            Some(SnippetState::LineEnd(line, index_plus_ws + 1))
        }
    };

    // find a first index where the unicode width of input[0..x] become > max_width
    let max_width_index_in_input = {
        let mut cur_width = 0;
        let mut cur_index = 0;
        for (i, grapheme) in input.iter().enumerate() {
            if is_new_line(grapheme) {
                return break_at(i);
            }
            cur_width += unicode_str_width(grapheme);
            cur_index = i;
            if cur_width > max_width {
                break;
            }
        }
        cur_index
    };
    if max_width_index_in_input == 0 {
        return Some(SnippetState::EndOfInput(input.concat()));
    }

    // Find the position in input for breaking the string
    if line_end.is_empty()
        && trim_end
        && !is_whitespace(input.get(max_width_index_in_input - 1)?)
        && is_whitespace(input.get(max_width_index_in_input)?)
    {
        // At a breaking point already
        // The line won't invalidate the rewriting because:
        // - no extra space needed for the line_end character
        // - extra whitespaces to the right can be trimmed
        return break_at(max_width_index_in_input - 1);
    }
    let split = start + max_width_index_in_input;
    let next_url = urls.partition_point(|url| url.end <= split);
    if let Some(url) = urls.get(next_url).filter(|url| url.contains(&split)) {
        return break_at(url.end.checked_sub(start)?.checked_sub(1)?);
    }

    match input.get(..max_width_index_in_input)?
        .iter()
        .rposition(|grapheme| is_whitespace(grapheme))
    {
        // Found a whitespace and what is on its left side is big enough.
        Some(index) if index >= MIN_STRING => break_at(index),
        // No whitespace found, try looking for a punctuation instead
        Some(_) | None => match (0..max_width_index_in_input)
            .rev()
            .skip_while(|pos| !is_valid_linebreak(input, *pos))
            .next()
        {
            // Found a punctuation and what is on its left side is big enough.
            Some(index) if index >= MIN_STRING => break_at(index),
            // Either no boundary character was found to the left of `input[max_chars]`, or the line
            // got too small. We try searching for a boundary character to the right.
            Some(_) | None => match (max_width_index_in_input..input.len())
                .skip_while(|pos| !is_valid_linebreak(input, *pos))
                .next()
            {
                // A boundary was found after the line limit
                Some(index) => break_at(index),
                // No boundary to the right, the input cannot be broken
                None => Some(SnippetState::EndOfInput(input.concat())),
            },
        },
    }
}

fn is_valid_linebreak(input: &[&str], pos: usize) -> bool {
    let Some(grapheme) = input.get(pos) else {
        return false;
    };
    is_whitespace(grapheme) || (is_punctuation(grapheme) && !is_part_of_type(input, pos))
}

fn is_part_of_type(input: &[&str], pos: usize) -> bool {
    input.get(pos..=pos + 1) == Some(&[":", ":"])
        || input.get(pos.saturating_sub(1)..=pos) == Some(&[":", ":"])
}

fn is_new_line(grapheme: &str) -> bool {
    let bytes = grapheme.as_bytes();
    bytes.starts_with(b"\n") || bytes.starts_with(b"\r\n")
}

fn is_whitespace(grapheme: &str) -> bool {
    // We explicitly match these characters instead of using char::is_whitespace
    // because char::is_whitespace uses Unicode White_Space which is broader
    // than the Rust language's definition of whitespace. For example it would
    // also match \u{A0} (non-breaking space). \x0B (vertical tab) and \x0C
    // (form feed) are included here because the Rust language defines them
    // as whitespace, but is_ascii_whitespace excludes them.

    grapheme
        .chars()
        .all(|c| matches!(c, ' ' | '\t' | '\n' | '\r' | '\x0B' | '\x0C'))
}

fn is_punctuation(grapheme: &str) -> bool {
    grapheme
        .chars()
        .all(blaze_unicode::is_other_punctuation)
}

fn graphemes_width(graphemes: &[&str]) -> usize {
    graphemes.iter().map(|s| unicode_str_width(s)).sum()
}

/// `Regex::new(r"([^\\](\\\\)*)\\[\n\r][[:space:]]*").replace_all(orig, "$1")`: a line
/// continuation (an odd run of backslashes before a line break, after a non-backslash) loses its
/// last backslash, the break and the ASCII whitespace that follows.
fn strip_line_breaks(orig: &str) -> Option<String> {
    let bytes = orig.as_bytes();
    let mut out = String::with_capacity(orig.len().min(crate::MAX_INITIAL_CAPACITY));
    let mut i = 0;
    while let Some(c) = orig.get(i..)?.chars().next() {
        let after = i + c.len_utf8();
        if c != '\\' {
            let run = bytes.get(after..)?.iter().take_while(|&&b| b == b'\\').count();
            if run % 2 == 1 && matches!(bytes.get(after + run), Some(b'\n' | b'\r')) {
                out.push(c);
                out.push_str(orig.get(after..after + run - 1)?);
                let mut j = after + run + 1;
                while bytes.get(j).is_some_and(|b| b" \t\n\x0b\x0c\r".contains(b)) {
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        out.push(c);
        i = after;
    }
    Some(out)
}
