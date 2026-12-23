// Follows `src/tools/rustfmt/src/coverage.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::{Config, EmitMode};
use std::borrow::Cow;

pub(crate) fn transform_missing_snippet<'a>(config: &Config, string: &'a str) -> Cow<'a, str> {
    match config.emit_mode() {
        EmitMode::Coverage => Cow::from(replace_chars(string)),
        EmitMode::Files
        | EmitMode::Stdout
        | EmitMode::Checkstyle
        | EmitMode::Json
        | EmitMode::ModifiedLines
        | EmitMode::Diff => Cow::from(string),
    }
}

fn replace_chars(s: &str) -> String {
    s.chars()
        .map(|ch| if ch.is_whitespace() { ch } else { 'X' })
        .collect()
}
