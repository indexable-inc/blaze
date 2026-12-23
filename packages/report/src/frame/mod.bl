//! Findings drawn on the code, as an editor's inline view draws them, in the terminal.
//! Group downstream failures under the primary span and count omissions. Parse suggested
//! edits with the real parser. Check styled rows on narrow terminals with wide characters.
//!
//! ```text
//! error  this build of blaze cannot read the dependency `bstd` yet
//!   ╭─ Cargo.toml:7:1
//! 6 │ [dependencies]
//! 7 │ bstd = { package = "blaze-std", path = "/Volumes/Projects/blaze-macbuild-1…
//!   │ ╰─ nothing this package gets from it is checked
//!   ╰─ blaze explain dependency-not-read
//! ```
//!
//! One loud thing a finding: its span. Three levels of emphasis only: the span loud (bold, the
//! severity's underline); the severity word, the message and the label medium; all else quiet
//! (context, punctuation, the gutter, the rule, the closing line's facts). The severity's
//! colour (error red, warning yellow, note cyan) is in exactly three places: the word, the
//! underline, the label; no syntax role takes red, yellow or cyan. Code carries its structure
//! by brightness: a context line is dim, one tone; on the span's line names, keys and keywords
//! are the normal ink, punctuation and comments dim, literals one soft tint ([`tint`]).
//!
//! What is shown: the header line of the innermost item enclosing the span (a `fn`'s first
//! line, a TOML table's `[name]`), a skipped line between shown dim, more than one a `⋮`; the
//! span's line (a span over lines: its first and last); nothing below. The label hangs under
//! the span on a row of its own, `╰─ label` to the right or `label ─╯` to the left. A long line
//! is windowed around the span with `…`, tabs expanded, every width a display width, and no
//! row wider than [`Caps::width`]. Without colour or curly underlines the span is marked by a
//! row of `^` (a secondary span's by `-`). Findings close together in one file share a frame.
//! A fix is drawn under the code (removed text dim and struck through, inserted text green).
//!
//! [`Caps`] says what the terminal can do; [`detect`] builds it from what the caller read
//! (the variables, whether the stream is a terminal, its width, a `--color` choice) and
//! nothing here reads anything itself. Off a terminal the form is [`Form::Lines`]:
//! `path:line:col: level[rule]: message`, one line a finding and no escape at all.
//!
//! Source text and messages are data: a control character, an escape sequence, a byte that is
//! not UTF-8 or a bidirectional control in what is shown is drawn as a visible stand-in and
//! never reaches the terminal as itself.
//!
//! [`render`] is a pure function of its input and `Caps`: deterministic (rule 25), with every
//! allocation in the allocator passed in and no recursion.

mod draw;
pub(crate) mod lex;
pub mod plain;
#[cfg(test)]
mod plain_tests;
#[cfg(test)]
mod spec;
#[cfg(test)]
mod tests;
pub(crate) mod text;
pub mod words;

use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
use blaze_text::Writes;

use crate::Severity;
pub use crate::witness::{PatchEdit, PatchRef, WitnessChain, WitnessKind, WitnessStep, WitnessStepRef};
use text::{Ink, Pen, Plant, Sink, Style};
pub use text::{Buffer, Output};

// Frame positions and display widths saturate at the u32 wire limit.
fn frame_size(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

fn index_of(n: u32) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

/// How many colours the terminal draws.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Colour {
    /// None: no escape of any kind is written.
    None,
    Ansi16,
    Ansi256,
    /// 24-bit. The severity colours stay the terminal's own (its theme's red, yellow, cyan);
    /// only the literals' soft [`tint`] is a 24-bit colour.
    True,
}

/// The shape of the output.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    /// One line a finding, `path:line:col: level[rule]: message`, with no escape: a pipe, a
    /// file, CI. Stable and greppable.
    Lines,
    /// The code frames, for a person at a terminal.
    Frames,
}

/// What the terminal can do: a value, built at the edge ([`detect`]) and passed in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Caps {
    pub form: Form,
    pub colour: Colour,
    /// SGR `4:3`: the span is underlined with a curl on the code itself.
    pub curly: bool,
    /// SGR `58`: the underline takes the level's colour.
    pub underline_colour: bool,
    /// OSC 8: the header's `path:line:col` opens the place.
    pub hyperlinks: bool,
    /// Box drawing, `…` and `⋮`; ASCII stand-ins when false.
    pub unicode: bool,
    /// Actual columns. Source excerpts use at least [`MIN_WIDTH`].
    pub width: u16,
    /// Whether the background is dark or light, as far as the environment says: it picks the
    /// literals' tint on a truecolor terminal ([`tint`]).
    pub background: Background,
}

/// The terminal's background, from `COLORFGBG` where a terminal sets it; never asked of the
/// terminal (an escape round trip costs latency at startup and can hang on a pipe).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Background {
    Unknown,
    Dark,
    Light,
}

/// The literals' tint on a dark background: grey-blue, 5.82:1 on #1e1e1e (WCAG), its
/// luminance 0.32 well below the ink's (#d4d4d4, 0.66).
pub const TINT_DARK: [u8; 3] = [0x8a, 0x9a, 0xb0];
/// On a light background: 5.44:1 on #ffffff, its luminance 0.14 well above black ink's 0.
pub const TINT_LIGHT: [u8; 3] = [0x5b, 0x6b, 0x80];
/// When the background is not known: one mid-tone, 4.49:1 on #1e1e1e and 3.71:1 on #ffffff.
pub const TINT_UNKNOWN: [u8; 3] = [0x76, 0x86, 0x9c];

/// The one tint of string and number literals on the span's line: a 24-bit grey-blue on a
/// truecolor terminal, by the background; `None` on 256 or 16 colours (literals are dim there).
pub fn tint(caps: Caps) -> Option<[u8; 3]> {
    match (caps.colour, caps.background) {
        (Colour::True, Background::Dark) => Some(TINT_DARK),
        (Colour::True, Background::Light) => Some(TINT_LIGHT),
        (Colour::True, Background::Unknown) => Some(TINT_UNKNOWN),
        (Colour::None | Colour::Ansi16 | Colour::Ansi256, _) => None,
    }
}

/// The fewest columns a frame is laid out in.
pub const MIN_WIDTH: u16 = 20;

impl Caps {
    /// A pipe, a file, CI.
    pub const LINES: Caps = Caps {
        form: Form::Lines,
        colour: Colour::None,
        curly: false,
        underline_colour: false,
        hyperlinks: false,
        unicode: true,
        width: 80,
        background: Background::Unknown,
    };

    /// Frames with no escape (`--color=never` at a terminal, `NO_COLOR`).
    pub const FRAMES: Caps = Caps { form: Form::Frames, ..Caps::LINES };

    /// Frames in the 16 colours, with `^` lines under the spans.
    pub const ANSI: Caps = Caps { colour: Colour::Ansi16, ..Caps::FRAMES };

    /// Frames with curly, coloured underlines and links: kitty, Ghostty, WezTerm, iTerm2.
    pub const RICH: Caps =
        Caps { colour: Colour::True, curly: true, underline_colour: true, hyperlinks: true, ..Caps::FRAMES };

    fn width(&self) -> u32 {
        u32::from(self.width.max(MIN_WIDTH))
    }
}

/// `--color`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Choice {
    Auto,
    Always,
    Never,
}

/// What a terminal can do, from what the caller read: `var` the environment's variables, whether
/// the stream is a terminal, its width (80 when unknown), and `--color`. Conventions: `--color`
/// first; under `auto`, `NO_COLOR` (set, not empty) turns colour off, `CLICOLOR_FORCE` (not
/// `0`) and a terminal turn it on, `TERM=dumb` and `CI` turn the frames off. Curly underlines,
/// their colour and links are drawn only by the terminals known to draw them (kitty, Ghostty,
/// WezTerm, iTerm2, foot, VS Code's, Alacritty for the underlines) and never inside tmux or
/// screen, which may not pass them on.
pub fn detect<'v>(var: &dyn Fn(&str) -> Option<&'v str>, terminal: bool, width: Option<u16>, choice: Choice) -> Caps {
    let set = |name: &str| var(name).is_some_and(|it| !it.is_empty());
    let term = var("TERM").unwrap_or("");
    let program = var("TERM_PROGRAM").unwrap_or("");
    let ci = crate::terminal::in_ci(var("CI"), var("TF_BUILD"));
    let forced = !set("NO_COLOR") && var("CLICOLOR_FORCE").is_some_and(|it| !it.is_empty() && it != "0");
    let frames = match choice {
        Choice::Always => true,
        Choice::Never => terminal && term != "dumb" && !ci,
        Choice::Auto => forced || (terminal && term != "dumb" && !ci),
    };
    if !frames {
        return Caps::LINES;
    }
    let colour_on = match choice {
        Choice::Always => true,
        Choice::Never => false,
        Choice::Auto => forced || (!set("NO_COLOR") && term != "dumb"),
    };
    let colorterm = var("COLORTERM").unwrap_or("");
    let colour = match () {
        () if !colour_on => Colour::None,
        () if colorterm == "truecolor" || colorterm == "24bit" => Colour::True,
        () if term.contains("256color") => Colour::Ansi256,
        () => Colour::Ansi16,
    };
    let muxed = set("TMUX") || set("STY") || term.starts_with("screen") || term.starts_with("tmux");
    let kitty = term == "xterm-kitty" || set("KITTY_WINDOW_ID");
    let known = kitty
        || matches!(program, "ghostty" | "WezTerm" | "iTerm.app" | "vscode")
        || matches!(term, "xterm-ghostty" | "wezterm" | "foot" | "foot-extra");
    let underlines = colour != Colour::None && !muxed && (known || term == "alacritty");
    let locale = ["LC_ALL", "LC_CTYPE", "LANG"].iter().find_map(|name| var(name).filter(|it| !it.is_empty()));
    let unicode = known
        || locale.is_some_and(|it| {
            let it = it.as_bytes();
            it.windows(5).any(|w| w.eq_ignore_ascii_case(b"utf-8")) || it.windows(4).any(|w| w.eq_ignore_ascii_case(b"utf8"))
        });
    Caps {
        form: Form::Frames,
        colour,
        curly: underlines,
        underline_colour: underlines,
        hyperlinks: colour != Colour::None && !muxed && (known || set("WT_SESSION")),
        unicode,
        width: width.filter(|&columns| columns != 0).unwrap_or(80),
        background: background(var("COLORFGBG")),
    }
}

/// `COLORFGBG` (`fg;bg` or `fg;default;bg`, set by rxvt, Konsole and a few others): a
/// background colour of 0-6 or 8 is dark, any other number light, anything else unknown.
pub fn background(colorfgbg: Option<&str>) -> Background {
    let Some(last) = colorfgbg.and_then(|it| it.rsplit(';').next()) else { return Background::Unknown };
    match last.parse::<u8>() {
        Ok(0..=6 | 8) => Background::Dark,
        Ok(_) => Background::Light,
        Err(_) => Background::Unknown,
    }
}

/// A file a finding names: how it is shown (from the workspace), its absolute path (for a
/// link), its bytes, and the 0-based line number of its first line (0 for a whole file, or
/// the line offset for a self-contained snippet).
#[derive(Clone, Copy, Debug)]
pub struct Source<'a> {
    pub shown: &'a str,
    pub absolute: &'a str,
    pub text: &'a [u8],
    pub first_line: u32,
}

/// A range of a file's bytes, `start..end` (file-relative: the printer adds the item's place
/// to a record's item-relative range), and what to say beside it. `start == end` marks the
/// point at `start`.
#[derive(Clone, Copy, Debug)]
pub struct Mark<'a> {
    pub start: u32,
    pub end: u32,
    /// Short; code in backticks. Empty for none.
    pub label: &'a str,
}

/// One edit of a fix: `start..end` of the file replaced by `insert`.
#[derive(Clone, Copy, Debug)]
pub struct Edit<'a> {
    pub start: u32,
    pub end: u32,
    pub insert: &'a str,
}

/// One finding to draw.
#[derive(Clone, Copy, Debug)]
pub struct Finding<'a> {
    pub severity: Severity,
    /// The rule's name, `area:name`, for `blaze explain`; empty for none.
    pub rule: &'a str,
    /// Plain words, code in backticks.
    pub message: &'a str,
    /// Its file, an index into [`Input::sources`].
    pub file: u32,
    /// The first byte of the item it is in, when known: where the search for the innermost
    /// item enclosing the span (whose header line the frame shows) may begin.
    pub item: Option<u32>,
    pub primary: Mark<'a>,
    /// The other places that matter (the earlier definition, the borrow still alive), in the
    /// same file, drawn in a quieter colour with their own labels.
    pub secondary: &'a [Mark<'a>],
    /// One fix's edits, sorted, not overlapping, in the same file; empty for none.
    pub fix: &'a [Edit<'a>],
}

/// What [`render`] draws.
#[derive(Clone, Copy, Debug)]
pub struct Input<'a> {
    pub findings: &'a [Finding<'a>],
    pub sources: &'a [Source<'a>],
    /// The URL a header links to, `{path}` (absolute, percent-encoded), `{line}` and `{col}`
    /// filled in: [`LINK_FILE`], or an editor's form such as
    /// `vscode://file/{path}:{line}:{col}`.
    pub link: &'a str,
    /// Whether this command can apply the findings' fixes.
    pub fixes: Fixes,
    /// Each finding's id (D70), beside [`Input::findings`]; empty for none. Drawn only where a
    /// fix can be applied: `fix: blaze check --fix <id>`.
    pub ids: &'a [&'a str],
}

/// The default link: the file itself.
pub const LINK_FILE: &str = "file://{path}";

/// Why a finding was not drawn: a caller's mistake, named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FrameError {
    /// Finding `finding` names file `file`, and there are only `sources`.
    NoSource { finding: usize, file: u32, sources: usize },
    /// A range of finding `finding` (`start..end`) is not within its file's `len` bytes, or
    /// ends before it starts. For overlapping or unsorted edits the range is the reversed
    /// gap from the previous edit's end to the next edit's start.
    OutOfRange { finding: usize, start: u32, end: u32, len: usize },
}

impl core::fmt::Display for FrameError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            FrameError::NoSource { finding, file, sources } => {
                write!(f, "blaze_report::frame: finding {finding} names file {file}, and {sources} were given")
            }
            FrameError::OutOfRange { finding, start, end, len } => write!(
                f,
                "blaze_report::frame: finding {finding} marks bytes {start}..{end} of a file of {len} bytes"
            ),
        }
    }
}

impl core::error::Error for FrameError {}

/// The counts of findings drawn.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Counts {
    /// Tasks that failed on their own (a build script, a module lookup): each a cause printed
    /// once with what it stopped, never one line a dependent; not counted in `errors`, which are
    /// the code's.
    pub failures: u32,
    pub errors: u32,
    pub warnings: u32,
    pub notes: u32,
    /// The files the findings are in.
    pub files: u32,
    pub fixable: u32,
}

impl Counts {
    /// One more finding of `severity`, fixable or not (a command adding up findings it drew
    /// one at a time; it counts the files itself).
    pub fn add(&mut self, severity: Severity, fixable: bool) {
        match severity {
            Severity::Error => self.errors = self.errors.saturating_add(1),
            Severity::Warning => self.warnings = self.warnings.saturating_add(1),
            Severity::Note => self.notes = self.notes.saturating_add(1),
        }
        self.fixable = self.fixable.saturating_add(u32::from(fixable));
    }

    /// Of `findings`.
    pub fn of(findings: &[Finding<'_>]) -> Counts {
        let mut counts = Counts::default();
        // This standalone summary accepts unsorted findings and has no scratch argument.
        let mut files = std::collections::BTreeSet::new();
        for finding in findings {
            counts.add(finding.severity, !finding.fix.is_empty());
            files.insert(finding.file);
        }
        counts.files = frame_size(files.len());
        counts
    }
}

/// `input` drawn for `caps` at the end of `out`; scratch space from `alloc`.
pub fn render(out: &mut String, input: &Input<'_>, caps: Caps) -> Result<(), FrameError> using alloc: Alloc<'_> {
    render_into(&mut Sink(out, alloc), input, caps, alloc)
}

/// [`render`] for a caller-supplied text sink.
pub fn render_into(out: &mut dyn Output<'_>, input: &Input<'_>, caps: Caps, alloc: Alloc<'_>) -> Result<(), FrameError> {
    render_planted(out, input, caps, alloc, Plant::Clean)
}

/// Append the evidence beneath a frame, in the order supplied by its producer.
pub fn render_witness(out: &mut String, steps: &[WitnessStepRef<'_>], caps: Caps) using alloc: Alloc<'_> {
    render_witness_into(&mut Sink(out, alloc), steps, caps);
}

/// Draw one unwrapped line per step in pipes. On a terminal, wrap under the tree branch.
pub fn render_witness_into<'a>(out: &mut impl Output<'a>, steps: &[WitnessStepRef<'_>], caps: Caps) {
    let mut pen = Pen::new(out, if caps.form == Form::Lines { Caps::LINES } else { caps });
    if caps.form == Form::Lines {
        for step in steps {
            pen.put(Style::PLAIN, "  ", 2);
            witness_line(&mut pen, step);
            pen.end();
        }
        return;
    }

    let room = index_of(caps.width() - 5);
    with alloc = pen.out.scratch() {
        let mut line = Buffer::new(alloc);
        for (index, step) in steps.iter().enumerate() {
            line.clear();
            witness_line(&mut Pen::new(&mut line, caps), step);
            let last = index + 1 == steps.len();
            let mut first = true;
            text::styled_rows(line.as_str(), room, room, |row, cols| {
                let branch = match (first, last, caps.unicode) {
                    (true, false, true) => "  ├─ ",
                    (true, true, true) => "  └─ ",
                    (true, false, false) => "  +- ",
                    (true, true, false) => "  `- ",
                    (false, false, true) => "  │  ",
                    (false, false, false) => "  |  ",
                    (false, true, _) => "     ",
                };
                pen.put(Style::DIM, branch, 5);
                pen.put(Style::PLAIN, row, frame_size(cols));
                pen.end();
                first = false;
            });
        }
    }
}

fn witness_line(pen: &mut Pen<'_, '_>, step: &WitnessStepRef<'_>) {
    pen.safe(Style::BOLD, step.kind.prefix());
    pen.put(Style::PLAIN, ": ", 2);
    pen.safe(Style::PLAIN, step.detail);
    if let Some(at) = step.at {
        pen.put(Style::DIM, " via ", 5);
        pen.safe(Style::DIM, at);
    }
    pen.style(Style::PLAIN);
}

#[test]
fn witness_frames_wrap_and_escape_untrusted_text() {
    let steps = [
        WitnessStepRef { kind: WitnessKind::EffectCall, detail: "callee adds / {state}", at: Some("Foo::bar:42") },
        WitnessStepRef { kind: WitnessKind::Counterexample, detail: "idx=0, len=0", at: None },
        WitnessStepRef { kind: WitnessKind::Note, detail: "bad\x1b[31m", at: Some("x\ny") },
    ];
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    for caps in [Caps::LINES, Caps::FRAMES, Caps::ANSI, Caps::RICH] {
        out.clear();
        render_witness_into(&mut out, &steps, caps);
        let text = out.as_str();
        assert_eq!(text.lines().count(), 3);
        assert!(text.contains("bad␛[31m") && text.contains("x␊y"));
        assert!(text.contains("callee adds / {state}") && text.contains("Foo::bar:42"));
        assert!(text.contains("SMT counterexample") && text.contains("idx=0, len=0"));
        assert_eq!(text.contains('\x1b'), caps.colour != Colour::None);
        assert_eq!(text.contains('└'), caps.form == Form::Frames);
    }
    out.clear();
    render_witness_into(&mut out, &steps, Caps { width: MIN_WIDTH, unicode: false, ..Caps::FRAMES });
    assert!(out.as_str().lines().count() > steps.len());
    assert!(out.as_str().lines().all(|row| row.len() <= usize::from(MIN_WIDTH)));
}

pub(crate) fn render_planted(
    out: &mut dyn Output<'_>,
    input: &Input<'_>,
    caps: Caps,
    alloc: Alloc<'_>,
    plant: Plant,
) -> Result<(), FrameError> {
    check(input)?;
    with alloc = alloc {
        render_checked(out, input, caps, plant);
    }
    Ok(())
}

fn render_checked(out: &mut dyn Output<'_>, input: &Input<'_>, caps: Caps, plant: Plant) using alloc: Alloc<'_> {
    // Source order: by file, then where the primary span starts, then as given.
    let mut order = Vec::with_capacity(input.findings.len().min(256));
    order.extend_from_iter(input.findings.iter().enumerate());
    order.sort_unstable_by_key(|&(at, finding)| (finding.file, finding.primary.start, finding.primary.end, at));
    match caps.form {
        Form::Lines => {
            let mut file = None;
            let mut position = Position::START;
            for &(finding_idx, finding) in order.iter() {
                if file != Some(finding.file) {
                    file = Some(finding.file);
                    position = Position::START;
                }
                lines_into(out, input, finding, &mut position);
                // The id where a fix can be applied by it (D70), on its own line.
                if input.fixes == Fixes::Command && !finding.fix.is_empty() {
                    if let Some(id) = input.ids.get(finding_idx).filter(|id| !id.is_empty()) {
                        out.str("  fix: blaze check --fix ");
                        let mut pen = Pen::new(out, Caps::LINES);
                        pen.safe(Style::PLAIN, id);
                        pen.end();
                    }
                }
                if let Some(callout) = lint_fix_box(finding.rule) {
                    fix_box_into(out, &callout, Caps::LINES);
                }
            }
        }
        Form::Frames => draw::frames(out, input, &order, caps, plant),
    }
    order.free();
}

fn check(input: &Input<'_>) -> Result<(), FrameError> {
    for (at, finding) in input.findings.iter().enumerate() {
        let Some(source) = input.sources.get(index_of(finding.file)) else {
            return Err(FrameError::NoSource { finding: at, file: finding.file, sources: input.sources.len() });
        };
        let len = source.text.len();
        let ranges = core::iter::once((finding.primary.start, finding.primary.end))
            .chain(finding.secondary.iter().map(|it| (it.start, it.end)))
            .chain(finding.fix.iter().map(|it| (it.start, it.end)))
            .chain(finding.fix.iter().zip(finding.fix.iter().skip(1)).map(|(prev, next)| (prev.end, next.start)))
            .chain(finding.item.map(|it| (it, it)));
        for (start, end) in ranges {
            if start > end || index_of(end) > len {
                return Err(FrameError::OutOfRange { finding: at, start, end, len });
            }
        }
    }
    Ok(())
}

/// Advance once through findings sorted by byte. A target inside a scalar counts that
/// scalar once, even if the next target lies inside the same scalar.
struct Position {
    at: usize,
    line: u32,
    col: u32,
}

impl Position {
    const START: Self = Self { at: 0, line: 1, col: 1 };

    fn advance(&mut self, text: &[u8], byte: u32) -> (u32, u32) {
        let end = index_of(byte).min(text.len());
        while self.at < end {
            let Some(&first) = text.get(self.at) else { break };
            if first == b'\n' {
                self.line = self.line.saturating_add(1);
                self.col = 1;
            } else {
                self.col = self.col.saturating_add(1);
            }
            let len = index_of(first.leading_ones());
            self.at += if (2..=4).contains(&len)
                && text.get(self.at..self.at + len).is_some_and(|bytes| core::str::from_utf8(bytes).is_ok())
            {
                len
            } else {
                1
            };
        }
        (self.line, self.col)
    }
}

/// The 1-based line and column (in characters, a byte that is not UTF-8 one) of `byte`.
pub(crate) fn line_col(text: &[u8], byte: u32) -> (u32, u32) {
    let mut position = Position::START;
    position.advance(text, byte)
}

/// `path:line:col: level[rule]: message`, every control a stand-in.
fn lines_into(out: &mut dyn Output<'_>, input: &Input<'_>, finding: &Finding<'_>, position: &mut Position) {
    let Some(source) = input.sources.get(index_of(finding.file)) else { return };
    let (line, col) = position.advance(source.text, finding.primary.start);
    let line = line.saturating_add(source.first_line);
    let mut pen = Pen::new(out, Caps::LINES);
    pen.safe(Style::PLAIN, source.shown);
    pen.out.str(":").int(line).str(":").int(col).str(": ").str(finding.severity.label());
    if !finding.rule.is_empty() {
        pen.out.str("[");
        pen.safe(Style::PLAIN, finding.rule);
        pen.out.str("]");
    }
    pen.out.str(": ");
    pen.safe(Style::PLAIN, finding.message);
    pen.end();
}

pub(crate) fn ink(severity: Severity) -> Ink {
    match severity {
        Severity::Error => Ink::Error,
        Severity::Warning => Ink::Warning,
        Severity::Note => Ink::Note,
    }
}

/// What a command's one closing line says.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Closing<'a> {
    /// The stages this command is defined to run that it did not: `None` when it ran them all.
    /// Then the line never says `ok`: `incomplete · NOT checked: … · no errors in: …`.
    pub coverage: Option<Coverage<'a>>,
    /// The findings drawn.
    pub counts: Counts,
    /// The files the command checked.
    pub checked: u32,
    /// How long the command took, start to answer.
    pub nanos: u64,
    /// How many items were built again; `Some(0)` says `nothing changed`, `None` nothing.
    pub changed: Option<u32>,
    /// Whether this command can apply fixes: only then does the line count the fixable.
    pub fixes: Fixes,
    /// What `--fix` is given to apply them (D70): the one fix's id, or `all`; empty for none.
    pub fix_with: &'a str,
}

/// What an incomplete command checked and what it did not, each a list of stage words.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Coverage<'a> {
    pub ran: &'a [&'a str],
    pub not: &'a [&'a str],
}

/// Whether the command drawing findings can apply their fixes, as the caller knows it: the
/// renderer never assumes a flag exists. A fix is drawn as a preview either way.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Fixes {
    /// No command applies them: the footer says `apply by hand`, the closing line claims none.
    #[default]
    ByHand,
    /// `blaze check --fix` applies them: the footer and the closing line say so.
    Command,
}

/// A command's last line, for a person: what happened and how long, quietly.
/// `1 error · 1 file checked · 1.1 ms`, or `ok · 14 files checked · 0.5 ms · nothing changed`;
/// `· 1 fixable: blaze check --fix` when a fix is offered and the command applies it. Parts that do not fit the width are
/// left off from the right. No escapes in the [`Form::Lines`] form. A `run` whose program ran
/// prints none: the program's output is the output.
pub fn closing(out: &mut String, closing: &Closing<'_>, caps: Caps) using alloc: Alloc<'_> {
    closing_into(&mut Sink(out, alloc), closing, caps)
}

/// [`closing`] for a caller-supplied text sink.
pub fn closing_into(out: &mut dyn Output<'_>, closing: &Closing<'_>, caps: Caps) {
    let caps = if caps.form == Form::Lines { Caps::LINES } else { caps };
    let mut pen = Pen::new(out, caps);
    let width = caps.width();
    let dot = if caps.unicode { " · " } else { " - " };
    let counts = closing.counts;
    let mut first = true;
    // Each part: its width, then drawn only when it fits.
    let mut part = |pen: &mut Pen<'_, '_>, width_of: u32, draw: &dyn Fn(&mut Pen<'_, '_>)| -> bool {
        let lead = if first { 0 } else { 3 };
        if pen.cols + lead + width_of > width {
            return false;
        }
        if !first {
            pen.put(Style::DIM, dot, 3);
        }
        first = false;
        draw(pen);
        true
    };
    let mut fits = true;
    for (count, one, many, ink) in [
        (counts.failures, "failure", "failures", Ink::Error),
        (counts.errors, "error", "errors", Ink::Error),
        (counts.warnings, "warning", "warnings", Ink::Warning),
        (counts.notes, "note", "notes", Ink::Note),
    ] {
        if count == 0 || !fits {
            continue;
        }
        let word = if count == 1 { one } else { many };
        fits = part(&mut pen, digits(count) + 1 + frame_size(word.len()), &|pen| {
            let style = Style { bold: true, ..Style { fg: ink.colour(), ..Style::PLAIN } };
            pen.style(style);
            pen.out.int(count).str(" ").str(word);
            pen.cols += digits(count) + 1 + frame_size(word.len());
        });
    }
    // A stage missing: never `ok`, and each list said (the first word `incomplete`).
    let joined = |items: &[&str]| {
        items.iter().enumerate().fold(0u32, |cols, (i, item)| {
            cols.saturating_add(if i == 0 { 0 } else { 2 }).saturating_add(text::safe_width(item, caps.unicode)).min(width)
        })
    };
    let list = |pen: &mut Pen<'_, '_>, lead: &str, items: &[&str]| {
        pen.put(Style::DIM, lead, frame_size(lead.chars().count()));
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                pen.put(Style::DIM, ", ", 2);
            }
            pen.safe(Style::DIM, item);
        }
    };
    let clean = counts.failures == 0 && counts.errors == 0 && counts.warnings == 0 && counts.notes == 0;
    match closing.coverage {
        Some(coverage) => {
            // What was NOT checked comes first: a narrow line drops the tail, and the tail must
            // never be the stages a reader would take as passed.
            if clean {
                part(&mut pen, 10, &|pen| pen.put(Style { bold: true, ..Style { fg: Ink::Warning.colour(), ..Style::PLAIN } }, "incomplete", 10));
            }
            fits = fits && part(&mut pen, 13 + joined(coverage.not), &|pen| list(pen, "NOT checked: ", coverage.not));
            if clean && !coverage.ran.is_empty() {
                fits = fits && part(&mut pen, 14 + joined(coverage.ran), &|pen| list(pen, "no errors in: ", coverage.ran));
            }
        }
        None if clean => {
            part(&mut pen, 2, &|pen| pen.put(Style { bold: true, ..Style::fg(2) }, "ok", 2));
        }
        None => {}
    }
    // A fix is claimed only where this command can apply it.
    if counts.fixable > 0 && closing.fixes == Fixes::Command && fits {
        let with = text::safe_width(closing.fix_with, caps.unicode).min(width) + u32::from(!closing.fix_with.is_empty());
        fits = part(&mut pen, digits(counts.fixable) + 27 + with, &|pen| {
            pen.style(Style::DIM);
            pen.out.int(counts.fixable);
            pen.cols += digits(counts.fixable);
            pen.put(Style::DIM, " fixable: blaze check --fix", 27);
            if !closing.fix_with.is_empty() {
                pen.put(Style::DIM, " ", 1);
                pen.safe(Style::DIM, closing.fix_with);
            }
        });
    }
    let files = if closing.checked == 1 { " file checked" } else { " files checked" };
    fits = fits
        && part(&mut pen, digits(closing.checked) + frame_size(files.len()), &|pen| {
            pen.style(Style::DIM);
            pen.out.int(closing.checked).str(files);
            pen.cols += digits(closing.checked) + frame_size(files.len());
        });
    let time = duration(closing.nanos);
    let time = time.as_str();
    fits = fits && part(&mut pen, frame_size(time.len()), &|pen| pen.put(Style::DIM, time, frame_size(time.len())));
    if let Some(changed) = closing.changed.filter(|_| fits) {
        match changed {
            0 => part(&mut pen, 15, &|pen| pen.put(Style::DIM, "nothing changed", 15)),
            n => part(&mut pen, digits(n) + 8, &|pen| {
                pen.style(Style::DIM);
                pen.out.int(n).str(" rebuilt");
                pen.cols += digits(n) + 8;
            }),
        };
    }
    pen.end();
}

/// One inline code span, with no newline or trailing style.
pub fn code(out: &mut String, word: &str, caps: Caps) using alloc: Alloc<'_> {
    code_into(&mut Sink(out, alloc), word, caps)
}

/// [`code`] for a caller-supplied text sink.
pub(crate) fn code_into(out: &mut dyn Output<'_>, word: &str, caps: Caps) {
    let mut pen = Pen::new(out, if caps.form == Form::Lines { Caps::LINES } else { caps });
    pen.code(Style::BOLD, word);
    pen.style(Style::PLAIN);
}

/// The fixed ASCII command labels share a line with the message when space permits.
fn command_label(pen: &mut Pen<'_, '_>, mut label: &str, ink: Ink, punctuation: Style) {
    let style = Style { fg: ink.colour(), ..Style::BOLD };
    let width = usize::from(pen.caps.width.max(1));
    if label.len() + 5 <= width {
        pen.put(style, label, frame_size(label.len()));
        pen.put(punctuation, ":", 1);
        return;
    }
    while label.is_char_boundary(width) {
        let (line, rest) = label.split_at(width);
        pen.put(style, line, frame_size(width));
        pen.end();
        label = rest;
    }
    pen.put(style, label, frame_size(label.len()));
    pen.put(punctuation, ":", 1);
    pen.end();
}

/// A note about the command, not about a place in a file (an old home rebuilt, what this build
/// runs): one quiet line, `note: words`, the words dim. Drawn after the findings and before the
/// closing line. No escapes in the [`Form::Lines`] form.
pub fn note(out: &mut String, words: &str, caps: Caps) using alloc: Alloc<'_> {
    note_into(&mut Sink(out, alloc), words, caps)
}

/// [`note`] for a caller-supplied text sink.
pub(crate) fn note_into(out: &mut dyn Output<'_>, words: &str, caps: Caps) {
    let caps = if caps.form == Form::Lines { Caps::LINES } else { caps };
    let mut pen = Pen::new(out, caps);
    command_label(&mut pen, "note", Ink::Note, Style::DIM);
    pen.prose(words, Style::DIM, Style::BOLD, u32::from(pen.cols != 0));
    pen.end();
}

/// A message about the command, not about a place in a file (a prebuilt refused, a fetch that
/// failed): `level: headline` with the level word in its colour and the headline bold, then each
/// of `details` on its own indented dim line. `` `code` `` spans in either are drawn bold (with
/// the backticks kept only where there is no colour). Pair it with [`fix_box`] for the remedy.
/// No escapes in the [`Form::Lines`] form.
///
/// ```text
/// error: no attested prebuilt of `ripgrep`
///   Run without `--require-attested` to build from source.
/// ```
pub fn message(out: &mut String, severity: Severity, headline: &str, details: &[&str], caps: Caps) using alloc: Alloc<'_> {
    message_into(&mut Sink(out, alloc), severity, headline, details, caps)
}

/// [`message`] for a caller-supplied text sink.
pub(crate) fn message_into(out: &mut dyn Output<'_>, severity: Severity, headline: &str, details: &[&str], caps: Caps) {
    let caps = if caps.form == Form::Lines { Caps::LINES } else { caps };
    let mut pen = Pen::new(out, caps);
    command_label(&mut pen, severity.label(), ink(severity), Style::BOLD);
    pen.prose(headline, Style::BOLD, Style::BOLD, u32::from(pen.cols != 0));
    pen.end();
    for &detail in details {
        pen.prose(detail, Style::DIM, Style::PLAIN, if caps.width >= 5 { 2 } else { 0 });
        pen.end();
    }
}

/// Why [`help`] drew nothing: the caller's fix does not fit its text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HelpError {
    /// The edit's range is not in the text, or is not on one line.
    NotOneLine { start: u32, end: u32, len: usize },
    /// The edit splits a character on the line.
    NotText { line: u32 },
    /// UTF-8 decoding failed on the given line.
    InvalidUtf8 { line: u32, source: core::str::Utf8Error },
}

/// Advice attached to an error (the error stands either way): `help: words`, then, for a fix,
/// the line before it (`N - ..`) and after it (`N + ..`), whole. `text` is the file, `fix` one
/// edit on one line (file-relative: the printer adds the item's place to a record's range).
///
/// ```text
/// help: `b` is in scope, is a `u32`, and is never used
/// 1 - fn add(a: u32, b: u32) -> u32 { a + c }
/// 1 + fn add(a: u32, b: u32) -> u32 { a + b }
/// ```
pub fn help(out: &mut String, words: &str, text: &[u8], fix: Option<Edit<'_>>, caps: Caps) -> Result<(), HelpError> using alloc: Alloc<'_> {
    help_into(&mut Sink(out, alloc), words, text, fix, caps)
}

/// [`help`] for a caller-supplied text sink.
pub(crate) fn help_into(out: &mut dyn Output<'_>, words: &str, text: &[u8], fix: Option<Edit<'_>>, caps: Caps) -> Result<(), HelpError> {
    let caps = if caps.form == Form::Lines { Caps::LINES } else { caps };
    // The lines first, so nothing is drawn for a fix that does not fit.
    let mut lines = None;
    if let Some(e) = fix {
        let bad = HelpError::NotOneLine { start: e.start, end: e.end, len: text.len() };
        let (s, x) = (index_of(e.start), index_of(e.end));
        if text.get(s..x).ok_or(bad)?.contains(&b'\n') || e.insert.contains('\n') {
            return Err(bad);
        }
        let prefix = text.get(..s).ok_or(bad)?;
        let first = prefix.iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
        let last = text.get(x..).ok_or(bad)?.iter().position(|&b| b == b'\n').map_or(text.len(), |i| x + i);
        // A CR is part of the line ending only when immediately followed by LF.
        let last = if last < text.len() && last > first && text.get(last - 1) == Some(&b'\r') {
            last - 1
        } else {
            last
        };
        if x > last {
            return Err(bad);
        }
        let number = frame_size(prefix.iter().filter(|&&b| b == b'\n').count()).saturating_add(1);
        let invalid = HelpError::NotText { line: number };
        let line = core::str::from_utf8(text.get(first..last).ok_or(bad)?)
            .map_err(|source| HelpError::InvalidUtf8 { line: number, source })?;
        let before = line.get(..s - first).ok_or(invalid)?;
        let removed = line.get(s - first..x - first).ok_or(invalid)?;
        let after = line.get(x - first..).ok_or(invalid)?;
        lines = Some((number, before, removed, after, e.insert));
    }
    let mut pen = Pen::new(out, caps);
    command_label(&mut pen, "help", Ink::Note, Style::PLAIN);
    pen.prose(words, Style::PLAIN, Style::BOLD, u32::from(pen.cols != 0));
    pen.end();
    if let Some((number, before, removed, after, insert)) = lines {
        for (sign, ink, middle) in [("-", Ink::Error, removed), ("+", Ink::Note, insert)] {
            pen.style(Style::DIM);
            pen.out.int(number);
            pen.cols = pen.cols.saturating_add(digits(number));
            pen.put(Style { fg: ink.colour(), ..Style::PLAIN }, " ", 1);
            pen.put(Style { fg: ink.colour(), ..Style::PLAIN }, sign, 1);
            pen.put(Style::PLAIN, " ", 1);
            pen.safe(Style::PLAIN, before);
            pen.safe(Style { fg: ink.colour(), ..Style::PLAIN }, middle);
            pen.safe(Style::PLAIN, after);
            pen.end();
        }
    }
    Ok(())
}

/// `0.5 ms`, `1.1 ms`, `312 ms`, `2.4 s`, `95 s`: two or three figures.
fn duration(nanos: u64) -> blaze_own::FixedString<24> {
    let (tenths, unit) = match nanos {
        ..100_000_000 => ((nanos + 50_000) / 100_000, " ms"),
        100_000_000..1_000_000_000 => ((nanos + 500_000) / 1_000_000 * 10, " ms"),
        _ => (nanos / 100_000_000 + u64::from(nanos % 100_000_000 >= 50_000_000), " s"),
    };
    let whole = tenths / 10;
    // At most 20 decimal digits and a three-byte unit. Only single digits get a fraction.
    let mut buf = blaze_own::FixedString::<24>::new();
    buf.int(whole);
    if whole < 10 {
        buf.str(".").int(tenths % 10);
    }
    buf.str(unit);
    buf
}

pub(crate) fn digits(n: u32) -> u32 {
    n.checked_ilog10().unwrap_or(0) + 1
}

/// One actionable remedy option inside a [`FixBox`].
///
/// Purely borrowed (`#![no_std]` / zero stored allocators). Supply either a copy-pasteable shell
/// `command`, one or more literal `code_lines` (e.g. a `Cargo.toml` block), or both, optionally
/// paired with a `file_hint` (such as `"Cargo.toml"`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FixOption<'a> {
    /// Short muted option heading (for example `"Run once"` or `"Allow in workspace"`).
    pub label: &'a str,
    /// Optional target file or section hint shown beside `label` in accent colour.
    pub file_hint: &'a str,
    /// Copy-pasteable single-line shell command drawn in high-contrast bold. Empty when unused.
    pub command: &'a str,
    /// Multi-line config or code snippet drawn inside the callout. Empty when unused.
    pub code_lines: &'a [&'a str],
}

/// Reusable prominent callout box for actionable diagnostic fixes ([`fix_box`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FixBox<'a> {
    /// Callout title in the top border (defaults to `"fix"` when empty).
    pub title: &'a str,
    /// Ordered actionable remedies to render inside the box.
    pub options: &'a [FixOption<'a>],
}

/// Returns the canonical actionable [`FixBox`] callout for a diagnostic rule name, when that rule
/// ships a structured guidance box (rendered below its diagnostic frame in human views and as
/// escape-free plain `fix:` lines in `Form::Lines`).
pub const fn lint_fix_box(rule: &str) -> Option<FixBox<'static>> {
    const SHARED_LOCK_OPTIONS: [FixOption<'static>; 2] = [
        FixOption {
            label: "Replace with share-nothing concurrency",
            file_hint: "",
            command: "",
            code_lines: &[
                "actor Inbox<M> (bstd::actors), per-worker local buffer merged at end,",
                "immutable snapshot + atomic swap, or SPSC/MPSC ring",
            ],
        },
        FixOption {
            label: "Silence genuinely cold OS/init seam",
            file_hint: "",
            command: "",
            code_lines: &["#[expect(blaze::shared_lock, reason = \"cold OS/init seam\")]"],
        },
    ];
    const PREFER_EXPECT_OPTIONS: [FixOption<'static>; 1] = [FixOption {
        label: "Replace with documented #[expect] (self-deletes once lint stops firing)",
        file_hint: "",
        command: "",
        code_lines: &["#[expect(<lint>, reason = \"why this suppression is needed\")]"],
    }];
    const COLLECT_THEN_ITER_OPTIONS: [FixOption<'static>; 2] = [
        FixOption {
            label: "Remove intermediate .collect() so stream_fusion + inline + SROA fuse into one zero-alloc loop",
            file_hint: "",
            command: "",
            code_lines: &[
                "for x in xs.iter().map(f).filter(p) { ... }",
                "// eliminates temporary Vec alloc + copy; keeps the pipeline lazy in registers",
            ],
        },
        FixOption {
            label: "Silence intentional materialization (e.g. borrow-release snapshot)",
            file_hint: "",
            command: "",
            code_lines: &["#[expect(blaze::collect_then_iter, reason = \"borrow release\")]"],
        },
    ];
    const ALLOC_IN_LOOP_OPTIONS: [FixOption<'static>; 2] = [
        FixOption {
            label: "Hoist buffer above the loop and .clear() each turn, or use a loop-scoped region",
            file_hint: "",
            command: "",
            code_lines: &[
                "let mut buf = Vec::new(); // or region scratch = Arena::new();",
                "for x in xs { buf.clear(); ... }",
            ],
        },
        FixOption {
            label: "Silence genuinely cold loop allocation",
            file_hint: "",
            command: "",
            code_lines: &["#[expect(blaze::alloc_in_loop, reason = \"cold path\")]"],
        },
    ];
    const CHAINED_STR_MATCH_OPTIONS: [FixOption<'static>; 2] = [
        FixOption {
            label: "Replace chained string `if`/`else if` with compile-time DFA `match`",
            file_hint: "",
            command: "",
            code_lines: &[
                "match name {",
                "    re\".*\\.tar\\.gz\" => ...,",
                "    re\".*\\.gz\" => ...,",
                "    _ => ...,",
                "}",
            ],
        },
        FixOption {
            label: "Silence intentionally dynamic or cold string chain",
            file_hint: "",
            command: "",
            code_lines: &["#[expect(blaze::chained_str_match, reason = \"...\")]"],
        },
    ];
    const UNPROVEN_UNSAFE_OPTIONS: [FixOption<'static>; 2] = [
        FixOption {
            label: "Attach a machine-checked proof or `requires(...)` safety contract (verified by `blaze prove`)",
            file_hint: "",
            command: "blaze prove",
            code_lines: &[
                "#[blaze::proof(idx < slice.len())] // on unsafe { ... } or unsafe impl",
                "unsafe fn read_at(slice: &[u8], idx: usize) requires(idx < slice.len())",
            ],
        },
        FixOption {
            label: "Mark an irreducible FFI/hardware trust boundary explicitly for `blaze prove --tcb-audit`",
            file_hint: "",
            command: "blaze prove --tcb-audit",
            code_lines: &[
                "#[blaze::trust(unsafe, reason = \"describe the irreducible hardware/FFI invariant\")]",
            ],
        },
    ];
    match rule.as_bytes() {
        b"shared-lock" => Some(FixBox { title: "fix", options: &SHARED_LOCK_OPTIONS }),
        b"prefer-expect-over-allow" => Some(FixBox { title: "fix", options: &PREFER_EXPECT_OPTIONS }),
        b"collect-then-iter" => Some(FixBox { title: "fix", options: &COLLECT_THEN_ITER_OPTIONS }),
        b"alloc-in-loop" => Some(FixBox { title: "fix", options: &ALLOC_IN_LOOP_OPTIONS }),
        b"chained-str-match" => Some(FixBox { title: "fix", options: &CHAINED_STR_MATCH_OPTIONS }),
        b"unproven-unsafe" => Some(FixBox { title: "fix", options: &UNPROVEN_UNSAFE_OPTIONS }),
        _ => edition_fix_box(rule),
    }
}

/// Hard edition gates ship migration guidance in machine views too.
const fn edition_fix_box(rule: &str) -> Option<FixBox<'static>> {
    const FORGET: &[FixOption<'static>] = &[
        FixOption {
            label: "Call the consuming method on the `#[blaze::linear]` value",
            file_hint: "",
            command: "",
            code_lines: &["ticket.finish();"],
        },
        FixOption {
            label: "Suppress Rust-side drop only at an audited FFI ownership transfer",
            file_hint: "",
            command: "",
            code_lines: &["let value = core::mem::ManuallyDrop::new(value);"],
        },
    ];
    const PROC_MACRO: &[FixOption<'static>] = &[FixOption {
        label: "Reflect the type and walk its fields at compile time",
        file_hint: "",
        command: "",
        code_lines: &[
            "#![feature(blaze_comptime)]",
            "#[blaze::reflect]",
            "struct Header { id: u32 }",
            "fn visit(header: &Header) {",
            "    inline for field in core::reflect::fields_of::<Header>() {",
            "        let _ = &header.[field];",
            "    }",
            "}",
        ],
    }];
    const MACRO_RULES: &[FixOption<'static>] = &[
        FixOption {
            label: "Use a record literal for named data",
            file_hint: "",
            command: "",
            code_lines: &["let route = .{ name: \"http\", port: 80u16 };"],
        },
        FixOption {
            label: "Mark source types with `#[blaze::reflect]` for structural code generation",
            file_hint: "",
            command: "",
            code_lines: &["#[blaze::reflect]", "struct Header { id: u32 }"],
        },
        FixOption {
            label: "Use a typed `comptime fn` to compute values",
            file_hint: "",
            command: "",
            code_lines: &[
                "comptime fn port(name: &str) -> u16 {",
                "    match name { \"http\" => 80, \"https\" => 443, _ => 0 }",
                "}",
            ],
        },
    ];
    const DEREF_IMPL: &[FixOption<'static>] = &[FixOption {
        label: "Expose the projection explicitly at each call site",
        file_hint: "",
        command: "",
        code_lines: &["let bytes = buffer.as_slice();", "let name = label.as_str();", "let inner = wrapper.inner;"],
    }];
    const MANUAL_FUTURE: &[FixOption<'static>] = &[
        FixOption {
            label: "Declare transitions in a verified `machine`",
            file_hint: "",
            command: "",
            code_lines: &[
                "machine Transfer {",
                "    #[entry] state Ready { on Finish => Done, }",
                "    state Done;",
                "}",
            ],
        },
        FixOption {
            label: "Perform request steps with direct-style `.do`",
            file_hint: "",
            command: "",
            code_lines: &["let answer = request.do;"],
        },
    ];
    const BUILD_SCRIPT: &[FixOption<'static>] = &[
        FixOption {
            label: "Generate tables in `comptime fn` and derive structure with `#[blaze::reflect]`",
            file_hint: "",
            command: "",
            code_lines: &[
                "comptime fn byte_masks() -> [u8; 3] { [1, 2, 4] }",
                "const BYTE_MASKS: [u8; 3] = byte_masks();",
            ],
        },
        FixOption {
            label: "Use compiler target configuration for target probing",
            file_hint: "",
            command: "",
            code_lines: &["#[cfg(target_arch = \"aarch64\")]", "mod aarch64;"],
        },
        FixOption {
            label: "Pin C, C++ or assembly inputs in the workspace manifest",
            file_hint: "Cargo.toml",
            command: "",
            code_lines: &[
                "[workspace.metadata.blaze.native.codec]",
                "pin = \"pins/codec.json\"",
                "env = \"CODEC_PREFIX\"",
                "packages = [\"codec-sys\"]",
            ],
        },
        FixOption {
            label: "Declare the library on the foreign interface",
            file_hint: "",
            command: "",
            code_lines: &["#[link(name = \"codec\")]", "unsafe extern \"C\" {}"],
        },
        FixOption {
            label: "Disable an unused script",
            file_hint: "Cargo.toml",
            command: "",
            code_lines: &["[package]", "build = false"],
        },
    ];
    const AS_CAST: &[FixOption<'static>] = &[
        FixOption {
            label: "Use lossless widening with `From`",
            file_hint: "",
            command: "",
            code_lines: &["let wide = u64::from(x);"],
        },
        FixOption {
            label: "Use checked narrowing or sign conversion with `TryFrom`",
            file_hint: "",
            command: "",
            code_lines: &["let narrow = u32::try_from(x)?;"],
        },
        FixOption {
            label: "Use explicit truncation, float bitcasts, or pointer `.cast()`",
            file_hint: "",
            command: "",
            code_lines: &[
                "let low = x.truncate();",
                "let bits = f.to_bits();",
                "let float = f32::from_bits(bits);",
                "let ptr = raw.cast::<u8>();",
            ],
        },
    ];
    const EXTERNAL_CRATE_DEP: &[FixOption<'static>] = &[
        FixOption {
            label: "Use built-in `bstd` batteries or `blaze-sys` instead of an external crate",
            file_hint: "src/lib.rs",
            command: "",
            code_lines: &["use bstd::json;", "use bstd::mem::Frame;"],
        },
        FixOption {
            label: "Or depend on a workspace crate",
            file_hint: "Cargo.toml",
            command: "",
            code_lines: &["[dependencies]", "my-crate.workspace = true"],
        },
    ];
    let options = match rule.as_bytes() {
        b"blaze-edition-forget" => FORGET,
        b"blaze-edition-proc-macro" => PROC_MACRO,
        b"blaze-edition-macro-rules" => MACRO_RULES,
        b"blaze-edition-deref-impl" => DEREF_IMPL,
        b"blaze-edition-manual-future" => MANUAL_FUTURE,
        b"blaze-edition-build-script" => BUILD_SCRIPT,
        b"blaze-edition-as-cast" => AS_CAST,
        b"external-crate-dep" => EXTERNAL_CRATE_DEP,
        _ => return None,
    };
    Some(FixBox { title: "fix", options })
}

/// Draws a prominent rounded green/teal-accented `fix` callout box (`╭─ fix ───...─╮`) in
/// `Form::Frames` (with crisp ASCII fallback when `!caps.unicode`), or clean escape-free plain
/// `fix:` lines in `Form::Lines`.
pub fn fix_box(out: &mut String, fix: &FixBox<'_>, caps: Caps) using alloc: Alloc<'_> {
    fix_box_into(&mut Sink(out, alloc), fix, caps)
}

/// [`fix_box`] for a caller-supplied text sink.
pub(crate) fn fix_box_into(out: &mut dyn Output<'_>, fix: &FixBox<'_>, caps: Caps) {
    if fix.options.is_empty() {
        return;
    }
    if caps.form == Form::Lines {
        let mut pen = Pen::new(out, Caps::LINES);
        let title = if fix.title.is_empty() { "fix" } else { fix.title };
        for opt in fix.options {
            pen.out.str("  ");
            pen.safe(Style::PLAIN, title);
            if !opt.label.is_empty() || !opt.file_hint.is_empty() {
                pen.out.str(" (");
                if !opt.label.is_empty() {
                    pen.safe(Style::PLAIN, opt.label);
                }
                if !opt.label.is_empty() && !opt.file_hint.is_empty() {
                    pen.out.str(", ");
                }
                if !opt.file_hint.is_empty() {
                    pen.safe(Style::PLAIN, opt.file_hint);
                }
                pen.out.str(")");
            }
            if !opt.command.is_empty() {
                pen.out.str(": ");
                pen.safe(Style::PLAIN, opt.command);
                pen.end();
                for &line in opt.code_lines {
                    pen.out.str("    ");
                    pen.safe(Style::PLAIN, line);
                    pen.end();
                }
            } else if let [line] = opt.code_lines {
                pen.out.str(": ");
                pen.safe(Style::PLAIN, line);
                pen.end();
            } else {
                pen.out.str(":");
                pen.end();
                for &line in opt.code_lines {
                    pen.out.str("    ");
                    pen.safe(Style::PLAIN, line);
                    pen.end();
                }
            }
        }
        return;
    }
    draw::fix_callout(out, fix, caps);
}
