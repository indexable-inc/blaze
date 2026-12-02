// Follows `src/tools/rustfmt/src/format_report_formatter.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::{ErrorKind, FormatReport};
use core::fmt::{self, Display};
use core::ops::Range;

const TAB_WIDTH: usize = 4;

const ANSI_RESET: &str = "\x1b[0m";
const ANSI_BOLD: &str = "\x1b[1m";
const ANSI_ERROR: &str = "\x1b[1;91m";
const ANSI_WARNING: &str = "\x1b[1;93m";
const ANSI_LINE_NO: &str = "\x1b[1;94m";

/// A builder for [`FormatReportFormatter`].
pub struct FormatReportFormatterBuilder<'a> {
    report: &'a FormatReport,
    enable_colors: bool,
}

impl<'a> FormatReportFormatterBuilder<'a> {
    /// Creates a new [`FormatReportFormatterBuilder`].
    pub fn new(report: &'a FormatReport) -> Self {
        Self {
            report,
            enable_colors: false,
        }
    }

    /// Enables colors and formatting in the output.
    #[must_use]
    pub fn enable_colors(self, enable_colors: bool) -> Self {
        Self {
            enable_colors,
            ..self
        }
    }

    /// Creates a new [`FormatReportFormatter`] from the settings in this builder.
    pub fn build(self) -> FormatReportFormatter<'a> {
        FormatReportFormatter {
            report: self.report,
            enable_colors: self.enable_colors,
        }
    }
}

/// Formats the warnings/errors in a [`FormatReport`].
///
/// Can be created using a [`FormatReportFormatterBuilder`].
pub struct FormatReportFormatter<'a> {
    report: &'a FormatReport,
    enable_colors: bool,
}

impl<'a> Display for FormatReportFormatter<'a> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let errors_by_file = &self.report.internal.borrow().0;
        let styled = Styled {
            colors: self.enable_colors,
        };

        for (file, errors) in errors_by_file {
            for error in errors {
                render_diagnostic(
                    f,
                    &styled,
                    Diagnostic {
                        level: error_kind_to_level(&error.kind),
                        is_internal: error.is_internal(),
                        message: &error.kind,
                        path: file,
                        line: error.line,
                        source: &error.line_buffer,
                        highlight: error.highlight.as_ref(),
                        note: error.msg_suffix(),
                    },
                )?;
            }
        }

        if !errors_by_file.is_empty() {
            styled.write_title(
                f,
                Level::Warning,
                None,
                format_args!(
                    "rustfmt has failed to format. See previous {} errors.",
                    self.report.warning_count()
                ),
            )?;
            writeln!(f, "\n")?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Level {
    Error,
    Warning,
}

impl Level {
    fn label(self) -> &'static str {
        match self {
            Level::Error => "error",
            Level::Warning => "warning",
        }
    }

    fn ansi_style(self) -> &'static str {
        match self {
            Level::Error => ANSI_ERROR,
            Level::Warning => ANSI_WARNING,
        }
    }
}

fn error_kind_to_level(error_kind: &ErrorKind) -> Level {
    match error_kind {
        ErrorKind::LineOverflow(..)
        | ErrorKind::TrailingWhitespace
        | ErrorKind::IoError(_)
        | ErrorKind::ModuleResolutionError(_)
        | ErrorKind::ParseError
        | ErrorKind::LostComment
        | ErrorKind::BadAttr
        | ErrorKind::InvalidGlobPattern(_)
        | ErrorKind::VersionMismatch => Level::Error,
        ErrorKind::DeprecatedAttr => Level::Warning,
    }
}

struct Styled {
    colors: bool,
}

impl Styled {
    fn write_styled(&self, f: &mut fmt::Formatter<'_>, style: &str, text: &str) -> fmt::Result {
        if self.colors {
            f.write_str(style)?;
            f.write_str(text)?;
            f.write_str(ANSI_RESET)
        } else {
            f.write_str(text)
        }
    }

    fn write_title(
        &self,
        f: &mut fmt::Formatter<'_>,
        level: Level,
        id: Option<&str>,
        message: impl Display,
    ) -> fmt::Result {
        if self.colors {
            f.write_str(level.ansi_style())?;
            f.write_str(level.label())?;
            if let Some(id) = id {
                write!(f, "[{id}]")?;
            }
            f.write_str(ANSI_RESET)?;
            f.write_str(ANSI_BOLD)?;
            write!(f, ": {message}")?;
            f.write_str(ANSI_RESET)
        } else {
            f.write_str(level.label())?;
            if let Some(id) = id {
                write!(f, "[{id}]")?;
            }
            write!(f, ": {message}")
        }
    }

    fn write_origin(
        &self,
        f: &mut fmt::Formatter<'_>,
        gutter_width: usize,
        path: impl Display,
        line: usize,
    ) -> fmt::Result {
        write_spaces(f, gutter_width)?;
        self.write_styled(f, ANSI_LINE_NO, "-->")?;
        write!(f, " {path}:{line}")
    }

    fn write_gutter(&self, f: &mut fmt::Formatter<'_>, gutter_width: usize) -> fmt::Result {
        write_spaces(f, gutter_width + 1)?;
        self.write_styled(f, ANSI_LINE_NO, "|")
    }

    fn write_line_no(
        &self,
        f: &mut fmt::Formatter<'_>,
        gutter_width: usize,
        line_no: usize,
    ) -> fmt::Result {
        if self.colors {
            write!(f, "{ANSI_LINE_NO}{line_no:>gutter_width$} |{ANSI_RESET}")
        } else {
            write!(f, "{line_no:>gutter_width$} |")
        }
    }

    fn write_note(
        &self,
        f: &mut fmt::Formatter<'_>,
        gutter_width: usize,
        note: &str,
    ) -> fmt::Result {
        write_spaces(f, gutter_width + 1)?;
        self.write_styled(f, ANSI_LINE_NO, "=")?;
        f.write_str(" ")?;
        self.write_styled(f, ANSI_BOLD, "note")?;
        write!(f, ": {note}")
    }
}

struct Diagnostic<'a, M: Display, P: Display> {
    level: Level,
    is_internal: bool,
    message: M,
    path: P,
    line: usize,
    source: &'a str,
    highlight: Option<&'a Range<usize>>,
    note: Option<&'a str>,
}

fn render_diagnostic<M: Display, P: Display>(
    f: &mut fmt::Formatter<'_>,
    styled: &Styled,
    diag: Diagnostic<'_, M, P>,
) -> fmt::Result {
    let source = diag.source.strip_suffix('\n').unwrap_or(diag.source);
    let source = source.strip_suffix('\r').unwrap_or(source);

    let line_count = source.bytes().filter(|&b| b == b'\n').count() + 1;
    let last_line = diag.line.saturating_add(line_count - 1);
    let gutter_width = decimal_digits(last_line);

    let id = diag.is_internal.then_some("internal");
    styled.write_title(f, diag.level, id, diag.message)?;
    writeln!(f)?;

    styled.write_origin(f, gutter_width, diag.path, diag.line)?;
    writeln!(f)?;

    styled.write_gutter(f, gutter_width)?;
    writeln!(f)?;

    let mut byte_offset = 0;
    for (idx, raw_line) in source.split('\n').enumerate() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let line_no = diag.line.saturating_add(idx);
        let line_byte_start = byte_offset;
        let line_byte_end = line_byte_start + line.len();
        byte_offset += raw_line.len() + 1;

        styled.write_line_no(f, gutter_width, line_no)?;
        if !line.is_empty() {
            f.write_str(" ")?;
            write_expanded_line(f, line)?;
        }
        writeln!(f)?;

        if let Some(range) = diag.highlight {
            let clamped_start = range.start.min(source.len());
            let clamped_end = range.end.min(source.len()).max(clamped_start);
            let overlaps = if clamped_start == clamped_end {
                clamped_start >= line_byte_start && clamped_start <= line_byte_end
            } else {
                clamped_start < line_byte_end && clamped_end > line_byte_start
            };
            if overlaps {
                let local_start =
                    floor_char_boundary(line, clamped_start.saturating_sub(line_byte_start));
                let local_end = ceil_char_boundary(
                    line,
                    clamped_end
                        .saturating_sub(line_byte_start)
                        .max(local_start),
                );
                let lead = display_width(&line[..local_start]);
                let width = display_width(&line[local_start..local_end]).max(1);

                styled.write_gutter(f, gutter_width)?;
                f.write_str(" ")?;
                write_spaces(f, lead)?;
                if styled.colors {
                    f.write_str(diag.level.ansi_style())?;
                    write_carets(f, width)?;
                    f.write_str(ANSI_RESET)?;
                } else {
                    write_carets(f, width)?;
                }
                writeln!(f)?;
            }
        }
    }

    styled.write_gutter(f, gutter_width)?;
    writeln!(f)?;
    if let Some(note) = diag.note {
        styled.write_note(f, gutter_width, note)?;
        writeln!(f)?;
    }
    writeln!(f)?;
    Ok(())
}

fn write_spaces(f: &mut fmt::Formatter<'_>, count: usize) -> fmt::Result {
    const SPACES: &str = "                                ";
    let mut rem = count;
    while rem >= SPACES.len() {
        f.write_str(SPACES)?;
        rem -= SPACES.len();
    }
    if rem > 0 {
        f.write_str(&SPACES[..rem])?;
    }
    Ok(())
}

fn write_carets(f: &mut fmt::Formatter<'_>, count: usize) -> fmt::Result {
    const CARETS: &str = "^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^";
    let mut rem = count;
    while rem >= CARETS.len() {
        f.write_str(CARETS)?;
        rem -= CARETS.len();
    }
    if rem > 0 {
        f.write_str(&CARETS[..rem])?;
    }
    Ok(())
}

fn write_expanded_line(f: &mut fmt::Formatter<'_>, line: &str) -> fmt::Result {
    if !line.contains('\t') {
        return f.write_str(line);
    }
    let mut first = true;
    for part in line.split('\t') {
        if !first {
            write_spaces(f, TAB_WIDTH)?;
        }
        first = false;
        f.write_str(part)?;
    }
    Ok(())
}

fn display_width(s: &str) -> usize {
    let tabs = s.bytes().filter(|&b| b == b'\t').count();
    if tabs == 0 {
        return blaze_unicode::str_width(s);
    }
    s.split('\t').map(blaze_unicode::str_width).sum::<usize>() + tabs * TAB_WIDTH
}

fn decimal_digits(mut n: usize) -> usize {
    let mut digits = 1;
    while n >= 10 {
        n /= 10;
        digits += 1;
    }
    digits
}

fn floor_char_boundary(s: &str, idx: usize) -> usize {
    let mut i = idx.min(s.len());
    while i > 0 && !s.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn ceil_char_boundary(s: &str, idx: usize) -> usize {
    let mut i = idx.min(s.len());
    while i < s.len() && !s.is_char_boundary(i) {
        i += 1;
    }
    i
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Config, EmitMode, Input, Session, Verbosity};

    fn render_diag<'a>(diag: Diagnostic<'a, &'a str, &'a str>, colors: bool) -> String {
        struct Wrap<'a> {
            diag: Diagnostic<'a, &'a str, &'a str>,
            colors: bool,
        }
        impl Display for Wrap<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                let d = &self.diag;
                render_diagnostic(
                    f,
                    &Styled {
                        colors: self.colors,
                    },
                    Diagnostic {
                        level: d.level,
                        is_internal: d.is_internal,
                        message: d.message,
                        path: d.path,
                        line: d.line,
                        source: d.source,
                        highlight: d.highlight,
                        note: d.note,
                    },
                )
            }
        }
        Wrap { diag, colors }.to_string()
    }

    fn render_plain<'a>(diag: Diagnostic<'a, &'a str, &'a str>) -> String {
        render_diag(diag, false)
    }

    fn render_colored<'a>(diag: Diagnostic<'a, &'a str, &'a str>) -> String {
        render_diag(diag, true)
    }

    #[test]
    fn plain_internal_error_with_highlight_and_padding() {
        let range = 10..19;
        let out = render_plain(Diagnostic {
            level: Level::Error,
            is_internal: true,
            message: "line formatted, but exceeded maximum width (maximum: 10 (see `max_width` option), found: 19)",
            path: "src/lib.rs",
            line: 12,
            source: "let x = 1234567890;",
            highlight: Some(&range),
            note: None,
        });
        assert_eq!(
            out,
            concat!(
                "error[internal]: line formatted, but exceeded maximum width (maximum: 10 (see `max_width` option), found: 19)\n",
                "  --> src/lib.rs:12\n",
                "   |\n",
                "12 | let x = 1234567890;\n",
                "   |           ^^^^^^^^^\n",
                "   |\n",
                "\n",
            )
        );
    }

    #[test]
    fn plain_internal_error_with_note() {
        let range = 5..8;
        let out = render_plain(Diagnostic {
            level: Level::Error,
            is_internal: true,
            message: "left behind trailing whitespace",
            path: "a.rs",
            line: 5,
            source: "// hi   ",
            highlight: Some(&range),
            note: Some(
                "set `error_on_unformatted = false` to suppress the warning against comments or string literals",
            ),
        });
        assert_eq!(
            out,
            concat!(
                "error[internal]: left behind trailing whitespace\n",
                " --> a.rs:5\n",
                "  |\n",
                "5 | // hi   \n",
                "  |      ^^^\n",
                "  |\n",
                "  = note: set `error_on_unformatted = false` to suppress the warning against comments or string literals\n",
                "\n",
            )
        );
    }

    #[test]
    fn plain_warning_without_highlight_or_id() {
        let out = render_plain(Diagnostic {
            level: Level::Warning,
            is_internal: false,
            message: "`rustfmt_skip` is deprecated; use `rustfmt::skip`",
            path: "a.rs",
            line: 1,
            source: "#[rustfmt_skip]",
            highlight: None,
            note: None,
        });
        assert_eq!(
            out,
            concat!(
                "warning: `rustfmt_skip` is deprecated; use `rustfmt::skip`\n",
                " --> a.rs:1\n",
                "  |\n",
                "1 | #[rustfmt_skip]\n",
                "  |\n",
                "\n",
            )
        );
    }

    #[test]
    fn tabs_and_wide_chars_align_highlight() {
        // "\t" expands to 4 columns; "日本語" is 3 chars (9 bytes, 6 columns); "   " is 3 columns.
        let src = "\t日本語   ";
        let range = (1 + "日本語".len())..src.len();
        let out = render_plain(Diagnostic {
            level: Level::Error,
            is_internal: true,
            message: "left behind trailing whitespace",
            path: "wide.rs",
            line: 3,
            source: src,
            highlight: Some(&range),
            note: None,
        });
        assert_eq!(
            out,
            concat!(
                "error[internal]: left behind trailing whitespace\n",
                " --> wide.rs:3\n",
                "  |\n",
                "3 |     日本語   \n",
                "  |           ^^^\n",
                "  |\n",
                "\n",
            )
        );
    }

    #[test]
    fn styled_output_wraps_ansi_codes() {
        let range = 5..8;
        let out = render_colored(Diagnostic {
            level: Level::Error,
            is_internal: true,
            message: "left behind trailing whitespace",
            path: "a.rs",
            line: 5,
            source: "// hi   ",
            highlight: Some(&range),
            note: Some("note text"),
        });
        assert_eq!(
            out,
            concat!(
                "\x1b[1;91merror[internal]\x1b[0m\x1b[1m: left behind trailing whitespace\x1b[0m\n",
                " \x1b[1;94m-->\x1b[0m a.rs:5\n",
                "  \x1b[1;94m|\x1b[0m\n",
                "\x1b[1;94m5 |\x1b[0m // hi   \n",
                "  \x1b[1;94m|\x1b[0m      \x1b[1;91m^^^\x1b[0m\n",
                "  \x1b[1;94m|\x1b[0m\n",
                "  \x1b[1;94m=\x1b[0m \x1b[1mnote\x1b[0m: note text\n",
                "\n",
            )
        );
    }

    #[test]
    fn format_report_formatter_renders_empty_and_deprecated_attr() {
        let empty = FormatReport::new();
        assert_eq!(FormatReportFormatterBuilder::new(&empty).build().to_string(), "");

        let mut config = Config::default();
        config.set().emit_mode(EmitMode::Stdout);
        config.set().verbose(Verbosity::Quiet);
        let mut out = Vec::new();
        let report = {
            let alloc = blaze_own::testing::heap().alloc();
            let mut session = Session::new(config, Some(&mut out), alloc);
            session
                .format(Input::Text("#[rustfmt_skip]\nfn f() {}\n".to_owned()), alloc)
                .expect("formatting runs")
        };
        let rendered = FormatReportFormatterBuilder::new(&report).build().to_string();
        assert_eq!(
            rendered,
            concat!(
                "warning: `rustfmt_skip` is deprecated; use `rustfmt::skip`\n",
                " --> <stdin>:1\n",
                "  |\n",
                "1 | #[rustfmt_skip]\n",
                "  |\n",
                "\n",
                "warning: rustfmt has failed to format. See previous 1 errors.\n",
                "\n",
            )
        );
    }
}
