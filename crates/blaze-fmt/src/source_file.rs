// Follows `src/tools/rustfmt/src/source_file.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use std::fs;
use std::io::{self, Write};
use std::sync::Arc;

use crate::NewlineStyle;
use crate::config::FileName;
use crate::emitter::{self, Emitter};
use crate::parse::session::ParseSess;

pub(crate) fn write_file<T>(
    psess: Option<&ParseSess>,
    filename: &FileName,
    formatted_text: &str,
    out: &mut T,
    emitter: &mut Emitter<'_>,
    newline_style: NewlineStyle,
) -> Result<emitter::EmitterResult, io::Error>
where
    T: Write,
{
    let original_text = match psess.and_then(|sess| sess.get_original_snippet(filename)) {
        Some(text) => text,
        None => match filename {
            FileName::Real(path) => Arc::new(fs::read_to_string(path)?),
            FileName::Stdin => {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "missing stdin source"));
            }
        },
    };

    // The formatter sees normalized text. Restore the transport bytes only
    // when emitting, so the comparison and the write use identical bytes.
    let mut formatted_text = std::borrow::Cow::Borrowed(formatted_text);
    if newline_style == NewlineStyle::Auto
        && original_text.split_once('\n').is_some_and(|(line, _)| line.ends_with('\r'))
        && !formatted_text.contains("\r\n")
    {
        formatted_text = std::borrow::Cow::Owned(formatted_text.replace('\n', "\r\n"));
    }
    if original_text.starts_with('\u{feff}') && !formatted_text.starts_with('\u{feff}') {
        formatted_text.to_mut().insert(0, '\u{feff}');
    }

    let formatted_file = emitter::FormattedFile {
        filename,
        original_text: original_text.as_str(),
        formatted_text: &formatted_text,
    };

    emitter.emit_formatted_file(out, formatted_file)
}
