//! What the terminal can do, from its environment and `[terminal]` of blaze's `config.toml`
//! (under `BLAZE_HOME`, else `~/.blaze`: the file `[update]` is in), and the escape sequences
//! for each: colour and OSC 8 hyperlinks ([`crate::Caps`]), a native progress bar (OSC 9;4)
//! and a notification when a command ends (OSC 9, OSC 777, kitty's OSC 99).
//!
//! Pure: [`detect`] takes the variables as a function and whether the stream is a terminal,
//! so a test gives each terminal's environment; the caller reads the file and the process's
//! environment. Nothing is emitted that is not a terminal, under CI or with `TERM=dumb`; inside
//! tmux, progress and notifications require `[terminal] tmux_passthrough = true`.
//! GNU screen does not understand tmux's passthrough envelope.
//!
//! ```toml
//! [terminal]
//! color = "auto"          # "always", "never"; NO_COLOR is honoured under "auto"
//! hyperlinks = "auto"     # "off"
//! progress = "auto"       # "off"
//! notify = "failure"      # "always", "off"
//! notify_after_secs = 10  # "always" notifies a success only after this long
//! tmux_passthrough = false
//! ```

use blaze_own::Alloc;

use crate::frame::Buffer;

use crate::{
    Caps,
    palette::{Depth, Ground, Token},
};

/// `auto` or `off`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Auto {
    Auto,
    Off,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Color {
    Auto,
    Always,
    Never,
}

/// When a command's end is a notification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Notify {
    /// Only a failure: the default, since whether the terminal has focus can't be known.
    Failure,
    /// A failure, and a success that took [`Config::notify_after_secs`] or more.
    Always,
    Off,
}

/// `[terminal]` of `config.toml`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Config {
    pub color: Color,
    pub notify: Notify,
    pub progress: Auto,
    pub hyperlinks: Auto,
    pub notify_after_secs: u64,
    pub tmux_passthrough: bool,
    /// `background = "dark"` or `"light"`: which set of the palette is used; unset, the
    /// terminal's `COLORFGBG` says, and with none it is dark.
    pub background: Option<Ground>,
}

impl Config {
    pub const DEFAULT: Config = Config {
        background: None,
        color: Color::Auto,
        notify: Notify::Failure,
        progress: Auto::Auto,
        hyperlinks: Auto::Auto,
        notify_after_secs: 10,
        tmux_passthrough: false,
    };

    /// `[terminal]` of `text`, a `config.toml`; the defaults for what it does not set. An
    /// error names the key and what it takes. The document and an error's words are in
    /// `alloc`.
    pub fn from_toml<'a>(text: &str, alloc: Alloc<'a>) -> Result<Config, ConfigError<'a>> {
        blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, alloc, |doc| {
            let mut config = Config::DEFAULT;
            let Some(terminal) = doc.root().get("terminal") else { return Ok(config) };
            if !terminal.is_table() {
                let (line, col) = terminal.line_col();
                return Err(ConfigError::NotATable { line, col });
            }
            for value in terminal.children() {
                let key = value.key();
                let bad = |wants: &'static str| {
                    let (line, col) = value.line_col();
                    ConfigError::Takes {
                        key: Buffer::from_str_in(key, alloc),
                        wants,
                        found: Buffer::from_str_in(text.get(value.span()).unwrap_or("<invalid TOML span>"), alloc),
                        line,
                        col,
                    }
                };
                let word = || value.as_str();
                match key {
                    "color" => {
                        config.color = match word() {
                            Some("auto") => Color::Auto,
                            Some("always") => Color::Always,
                            Some("never") => Color::Never,
                            Some(_) | None => return Err(bad("\"auto\", \"always\" or \"never\"")),
                        }
                    }
                    "hyperlinks" | "progress" => {
                        let it = match word() {
                            Some("auto") => Auto::Auto,
                            Some("off") => Auto::Off,
                            Some(_) | None => return Err(bad("\"auto\" or \"off\"")),
                        };
                        match key {
                            "hyperlinks" => config.hyperlinks = it,
                            _ => config.progress = it,
                        }
                    }
                    "notify" => {
                        config.notify = match word() {
                            Some("failure") => Notify::Failure,
                            Some("always") => Notify::Always,
                            Some("off") => Notify::Off,
                            Some(_) | None => return Err(bad("\"failure\", \"always\" or \"off\"")),
                        }
                    }
                    "notify_after_secs" => {
                        config.notify_after_secs = value
                            .as_integer()
                            .and_then(|it| u64::try_from(it).ok())
                            .ok_or_else(|| bad("a number of seconds"))?
                    }
                    "background" => {
                        config.background = match value.as_str() {
                            Some("dark") => Some(Ground::Dark),
                            Some("light") => Some(Ground::Light),
                            Some("auto") => None,
                            Some(_) | None => return Err(bad("\"auto\", \"dark\" or \"light\"")),
                        }
                    }
                    "tmux_passthrough" => {
                        config.tmux_passthrough = value.as_bool().ok_or_else(|| bad("true or false"))?
                    }
                    _ => {
                        let (line, col) = value.line_col();
                        return Err(ConfigError::Unknown { key: Buffer::from_str_in(key, alloc), line, col });
                    }
                }
            }
            Ok(config)
        })
        .map_err(|error| {
            let (line, col) = error.line_col(text);
            ConfigError::NotToml { line, col, what: error.what }
        })?
    }
}

/// Why `[terminal]` of `config.toml` was not read: what, and where (1-based line and column);
/// a key and what it held are in the allocator [`Config::from_toml`] was given.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ConfigError<'a> {
    /// The file is not TOML.
    NotToml { line: usize, col: usize, what: blaze_toml::What },
    /// `terminal` is not a table.
    NotATable { line: usize, col: usize },
    /// `terminal.<key>` holds `found` (as written), where it takes `wants`.
    Takes { key: Buffer<'a>, wants: &'static str, found: Buffer<'a>, line: usize, col: usize },
    /// `terminal.<key>` is no setting.
    Unknown { key: Buffer<'a>, line: usize, col: usize },
}

impl core::fmt::Display for ConfigError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ConfigError::NotToml { line, col, what } => {
                write!(f, "config.toml is not TOML: line {line}, column {col}: {what}")
            }
            ConfigError::NotATable { line, col } => {
                write!(f, "config.toml's `terminal` (line {line}, column {col}) is not a table ([terminal])")
            }
            ConfigError::Takes { key, wants, found, line, col } => write!(
                f,
                "config.toml's `terminal.{}` (line {line}, column {col}) takes {wants}, not `{}`",
                crate::render::safe(key.as_str()), crate::render::safe(found.as_str())
            ),
            ConfigError::Unknown { key, line, col } => write!(
                f,
                "config.toml's `terminal` has no `{}` (line {line}, column {col}): it takes color, background, \
                 hyperlinks, progress, notify, notify_after_secs and tmux_passthrough",
                crate::render::safe(key.as_str())
            ),
        }
    }
}

impl core::error::Error for ConfigError<'_> {}

/// How a notification is said.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Notifier {
    /// `ESC ] 9 ; text BEL`: iTerm2, Ghostty, WezTerm.
    Osc9,
    /// `ESC ] 777 ; notify ; title ; body BEL`: Ghostty, WezTerm, foot, urxvt.
    Osc777,
    /// kitty's `ESC ] 99 ; ... ST`.
    Kitty,
}

/// What this terminal does, worked out once a command.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Terminal {
    pub caps: Caps,
    /// OSC 9;4 progress is shown.
    pub progress: bool,
    pub notifier: Option<Notifier>,
    pub notify: Notify,
    pub notify_after_secs: u64,
    /// Sequences other than colour go through tmux's passthrough.
    pub tmux: bool,
    /// How many colours it draws where it draws any ([`Terminal::depth`] is what to ask).
    pub colors: Depth,
    /// Its background: which set of the palette is used.
    pub ground: Ground,
}

impl Terminal {
    /// A pipe, a file, CI: no escape of any kind.
    pub const PIPE: Terminal = Terminal {
        caps: Caps::PLAIN,
        progress: false,
        notifier: None,
        notify: Notify::Failure,
        notify_after_secs: 10,
        tmux: false,
        colors: Depth::Ansi16,
        ground: Ground::Dark,
    };

    /// How many colours are written: none where colour is off ([`Caps::color`], which the
    /// command's `--color` decides last).
    pub fn depth(&self) -> Depth {
        match self.caps.color {
            true => self.colors,
            false => Depth::None,
        }
    }

    /// The SGR parameters of `token` on this terminal; empty for none.
    pub fn sgr(&self, token: Token) -> &'static str {
        crate::palette::sgr(token, self.depth(), self.ground)
    }
}

impl Default for Terminal {
    fn default() -> Terminal {
        Terminal::PIPE
    }
}

/// Match the live screen's CI gates even when a worker has a pseudo-terminal.
pub fn in_ci(ci: Option<&str>, tf_build: Option<&str>) -> bool {
    [ci, tf_build].into_iter().flatten().any(|s| !matches!(s, "" | "0" | "false"))
}

/// What the terminal of a stream does, from `config`, the variables `var` gives, whether the
/// stream is a terminal, and its width.
pub fn detect(
    config: &Config,
    var: impl Fn(&str) -> Option<String>,
    terminal: bool,
    width: Option<u16>,
) -> Terminal {
    let set = |name: &str| var(name).is_some_and(|it| !it.is_empty());
    let term = var("TERM").unwrap_or_default();
    let program = var("TERM_PROGRAM").unwrap_or_default();
    let dumb = term == "dumb";
    let ci = in_ci(var("CI").as_deref(), var("TF_BUILD").as_deref());
    let color = match config.color {
        Color::Always => true,
        Color::Never => false,
        Color::Auto if set("NO_COLOR") => false,
        Color::Auto if var("CLICOLOR_FORCE").is_some_and(|it| !it.is_empty() && it != "0") => true,
        Color::Auto => terminal && !dumb && !ci,
    };
    // 24-bit where the terminal says so, 256 where its name does, else the basic colours.
    let colorterm = var("COLORTERM").unwrap_or_default();
    let colors = match () {
        () if colorterm == "truecolor" || colorterm == "24bit" => Depth::True,
        () if matches!(program.as_str(), "ghostty" | "iTerm.app" | "WezTerm" | "vscode") => Depth::True,
        () if term == "xterm-ghostty" || term == "xterm-kitty" => Depth::True,
        () if term.contains("256color") => Depth::Ansi256,
        () => Depth::Ansi16,
    };
    let ground = config.background.unwrap_or_else(|| {
        match crate::frame::background(var("COLORFGBG").as_deref()) {
            crate::frame::Background::Light => Ground::Light,
            crate::frame::Background::Dark | crate::frame::Background::Unknown => Ground::Dark,
        }
    });
    let none = Terminal {
        colors,
        ground,
        caps: Caps { color, links: false, width: if terminal { width } else { None } },
        progress: false,
        notifier: None,
        notify: config.notify,
        notify_after_secs: config.notify_after_secs,
        tmux: false,
    };
    if !terminal || ci || dumb {
        return none;
    }
    // tmux can advertise screen-256color. Only TMUX distinguishes that case.
    let tmux = set("TMUX") || term.starts_with("tmux");
    if set("STY") || (!tmux && term.starts_with("screen")) {
        return none;
    }
    let kind = Kind::of(
        &program,
        &term,
        set("WT_SESSION"),
        set("KITTY_WINDOW_ID"),
        var("ConEmuANSI").as_deref() == Some("ON"),
    );
    let version = var("TERM_PROGRAM_VERSION").unwrap_or_default();
    // Ghostty draws OSC 9;4 since 1.2.
    let ghostty_progress = kind == Kind::Ghostty && at_least(&version, 1, 2);
    let shows_progress =
        ghostty_progress || matches!(kind, Kind::WezTerm | Kind::WindowsTerminal | Kind::ConEmu);
    let notifier = match kind {
        Kind::Ghostty | Kind::WezTerm | Kind::Foot => Some(Notifier::Osc777),
        Kind::ITerm => Some(Notifier::Osc9),
        Kind::Kitty => Some(Notifier::Kitty),
        Kind::VsCode | Kind::WindowsTerminal | Kind::ConEmu | Kind::Other => None,
    };
    let links = !matches!(kind, Kind::ConEmu | Kind::Other) && config.hyperlinks == Auto::Auto;
    let through = !tmux || config.tmux_passthrough;
    Terminal {
        colors,
        ground,
        caps: Caps { color, links: links && !tmux, width },
        progress: shows_progress && config.progress == Auto::Auto && through,
        notifier: notifier.filter(|_| through && config.notify != Notify::Off),
        notify: config.notify,
        notify_after_secs: config.notify_after_secs,
        tmux: tmux && config.tmux_passthrough,
    }
}

/// The terminal programs told apart.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Ghostty,
    ITerm,
    WezTerm,
    Kitty,
    Foot,
    VsCode,
    WindowsTerminal,
    ConEmu,
    Other,
}

impl Kind {
    fn of(program: &str, term: &str, windows_terminal: bool, kitty: bool, conemu: bool) -> Kind {
        match (program, term) {
            ("ghostty", _) | (_, "xterm-ghostty") => Kind::Ghostty,
            ("iTerm.app", _) => Kind::ITerm,
            ("WezTerm", _) => Kind::WezTerm,
            ("vscode", _) => Kind::VsCode,
            (_, "xterm-kitty") => Kind::Kitty,
            (_, "foot" | "foot-extra") => Kind::Foot,
            _ if kitty => Kind::Kitty,
            _ if windows_terminal => Kind::WindowsTerminal,
            _ if conemu => Kind::ConEmu,
            _ => Kind::Other,
        }
    }
}

/// Whether `version` (`1.2.0`) is at least `major.minor`.
fn at_least(version: &str, major: u32, minor: u32) -> bool {
    let mut parts = version.split('.').map(|it| it.parse::<u32>().ok());
    match (parts.next().flatten(), parts.next().flatten()) {
        (Some(a), Some(b)) => (a, b) >= (major, minor),
        (Some(a), None) => a > major,
        (None, Some(_) | None) => false,
    }
}

/// A progress bar's state (OSC 9;4's `st`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Progress {
    /// No bar: what every command that showed one ends with, a failure and an interrupt too.
    Clear,
    /// `percent` done.
    Normal(u8),
    /// Failed, at `percent`.
    Error(u8),
    /// Under way, how far unknown.
    Indeterminate,
    Paused(u8),
}

/// Encode OSC 9;4 without allocation, doubling the inner ESC for tmux passthrough.
/// Clear and indeterminate states have no percentage field.
pub fn write_osc_progress(
    out: &mut dyn core::fmt::Write,
    progress: Progress,
    enabled: bool,
    tmux: bool,
) -> core::fmt::Result {
    if !enabled {
        return Ok(());
    }
    out.write_str(progress_sequence(progress, tmux).as_str())
}

// At most 12 bytes for OSC 9;4 and 10 more for the tmux envelope.
fn progress_sequence(progress: Progress, tmux: bool) -> blaze_own::FixedString<22> {
    use blaze_text::Writes;
    let mut out = blaze_own::FixedString::<22>::new();
    if tmux {
        out.str("\x1bPtmux;\x1b");
    }
    out.str("\x1b]9;4;");
    match progress {
        Progress::Clear => out.str("0"),
        Progress::Normal(pct) => out.str("1;").int(pct.min(100)),
        Progress::Error(pct) => out.str("2;").int(pct.min(100)),
        Progress::Indeterminate => out.str("3"),
        Progress::Paused(pct) => out.str("4;").int(pct.min(100)),
    };
    out.str("\x07");
    if tmux {
        out.str("\x1b\\");
    }
    out
}

impl Terminal {
    /// The sequence that shows `progress`, at the end of `out`; nothing where the terminal shows
    /// no bar. The caller limits how often (a few a second at most).
    pub fn progress_into(&self, out: &mut String, progress: Progress) {
        if self.progress {
            out.push_str(progress_sequence(progress, self.tmux).as_str());
        }
    }

    /// Whether a command that ended (`failed`, after `took_secs`) says so as a notification.
    pub fn notifies(&self, failed: bool, took_secs: u64) -> bool {
        self.notifier.is_some()
            && match self.notify {
                Notify::Off => false,
                Notify::Failure => failed,
                Notify::Always => failed || took_secs >= self.notify_after_secs,
            }
    }

    /// The notification `title`: `body`, at the end of `out`; nothing where the terminal has
    /// none. Control characters (and `;` where it separates fields) become spaces.
    pub fn notify_into(&self, out: &mut String, title: &str, body: &str) {
        let Some(notifier) = self.notifier else { return };
        self.wrapped(out, |out| match notifier {
            Notifier::Osc9 => {
                out.push_str("\x1b]9;");
                clean(out, title, true);
                out.push_str(": ");
                clean(out, body, false);
                out.push('\x07');
            }
            Notifier::Osc777 => {
                out.push_str("\x1b]777;notify;");
                clean(out, title, true);
                out.push(';');
                clean(out, body, false);
                out.push('\x07');
            }
            Notifier::Kitty => {
                out.push_str("\x1b]99;i=blaze:d=0;");
                clean(out, title, true);
                out.push_str("\x1b\\\x1b]99;i=blaze:d=1:p=body;");
                clean(out, body, true);
                out.push_str("\x1b\\");
            }
        });
    }

    /// What `write` writes, inside tmux's passthrough (`ESC P tmux; ... ESC \`, each escape
    /// doubled) when the terminal is behind tmux.
    fn wrapped(&self, out: &mut String, write: impl FnOnce(&mut String)) {
        if !self.tmux {
            return write(out);
        }
        let mut inner = String::new(); // alloc: a sequence, a few a second at most
        write(&mut inner);
        out.push_str("\x1bPtmux;");
        for c in inner.chars() {
            if c == '\x1b' {
                out.push('\x1b');
            }
            out.push(c);
        }
        out.push_str("\x1b\\");
    }
}

/// `text` with control characters, and `;` when `field`, as spaces.
fn clean(out: &mut String, text: &str, field: bool) {
    out.extend(text.chars().map(|c| if crate::frame::text::needs_escape(c) || (field && c == ';') { ' ' } else { c }));
}
