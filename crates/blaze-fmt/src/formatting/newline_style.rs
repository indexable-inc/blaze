// Follows `src/tools/rustfmt/src/formatting/newline_style.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::NewlineStyle;

/// Apply this newline style to the formatted text. When the style is set
/// to `Auto`, the `raw_input_text` is used to detect the existing line
/// endings.
///
/// If the style is set to `Auto` and `raw_input_text` contains no
/// newlines, the `Native` style will be used.
pub(crate) fn apply_newline_style(
    newline_style: NewlineStyle,
    formatted_text: &mut String,
    raw_input_text: &str,
) {
    let windows = match newline_style {
        NewlineStyle::Auto => raw_input_text
            .split_once('\n')
            .map_or(cfg!(windows), |(first, _)| first.ends_with('\r')),
        NewlineStyle::Native => cfg!(windows),
        NewlineStyle::Windows => true,
        NewlineStyle::Unix => false,
    };
    if !windows {
        *formatted_text = formatted_text.replace("\r\n", "\n");
        return;
    }

    let mut transformed = String::with_capacity(formatted_text.len().min(crate::MAX_INITIAL_CAPACITY));
    let mut chars = formatted_text.chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '\n' => transformed.push_str("\r\n"),
            '\r' if chars.peek() == Some(&'\n') => {}
            _ => transformed.push(ch),
        }
    }
    *formatted_text = transformed;
}
