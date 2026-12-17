// Follows `src/tools/rustfmt/src/emitter/checkstyle.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use self::xml::XmlEscaped;
use std::io::{self, Write};
use crate::FileName;
use crate::rustfmt_diff::{DiffLine, Mismatch};

mod xml;

pub(super) fn output_checkstyle_file<T>(
    mut writer: T,
    filename: &FileName,
    diff: Vec<Mismatch>,
) -> Result<(), io::Error>
where
    T: Write,
{
    write!(writer, r#"<file name="{}">"#, XmlEscaped(&filename.to_string()))?;
    for mismatch in diff {
        let mut current_line = mismatch.line_number;
        for line in mismatch.lines {
            // Do nothing with `DiffLine::Context` and `DiffLine::Resulting`.
            if let DiffLine::Expected(message) = line {
                write!(
                    writer,
                    r#"<error line="{}" severity="warning" message="Should be `{}`" />"#,
                    current_line,
                    XmlEscaped(&message)
                )?;
                current_line = current_line.saturating_add(1);
            }
        }
    }
    write!(writer, "</file>")?;
    Ok(())
}
