//! The app's configuration: every environment variable it reads, named once ([`Var`]), read once by `main` through
//! bstd's `Env` grant ([`Config::read`]) into a [`Config`] value that is handed down (`App::config`). Nothing below
//! `main` reads the environment: a site that wants `HARNESS_NATIVE_SHOT_SECS` asks `config.get(Var::ShotSecs)`.
//!
//! A core: [`Config::from_lookup`] builds one from any lookup (a test's table, a shot's), and the value is plain text
//! in the app's shared heap (a `SharedAlloc`: the link's thread holds a copy, src/link.rs `Link::start`, so the
//! value must be `Send`; text in a frame or an `Alloc` is not). [`Config::read`] is the one line that touches the `Env`
//! capability.
use blaze_own::{AllocFailure, Arc, DropWith, SharedAlloc, cap::String, replace_linear, take_option};
use blaze_text::{Put, PutDisplay, Show, Writes};

/// Each variable the app reads, by what it is for. [`Var::name`] is its name in the environment.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug, PartialOrd))]
pub enum Var {
    /// `HOME`: the person's home, where `~` points and the daemon's home is under by default.
    Home,
    /// `HARNESS_HOME`: the daemon's home (default `$HOME/.harness`).
    HarnessHome,
    /// `CLAUDE_CONFIG_DIR`: Claude Code's home, whose chats the library reads (default `$HOME/.claude`).
    ClaudeConfigDir,
    /// `CODEX_HOME`: Codex's home, whose chats the library reads (default `$HOME/.codex`).
    CodexHome,
    /// `HARNESS_BIN`: the `harness` binary to start the daemon with (default: next to this one, else on `PATH`).
    HarnessBin,
    /// `HARNESS_WEB_URL`: Learn's page served from a dev server in place of the built one.
    WebUrl,
    /// `HARNESS_NATIVE_SELECT`: the session a launch asks the app to show.
    Select,
    /// `HARNESS_NATIVE_SHOT`: render one offscreen shot to this path and exit (src/shot.rs).
    Shot,
    /// `HARNESS_NATIVE_STATS`: F3's overlay on (`1`) or off (`0`) over what native.json says.
    Stats,
    /// `HARNESS_NATIVE_EXPLORER=1`: flecs's REST explorer (src/app/script.rs).
    Explorer,
    /// `HARNESS_NATIVE_CURSOR_LOG`: log each system pointer change (src/app/pointer.rs).
    CursorLog,
    /// `HARNESS_NATIVE_FRAMELOG`: the frame log's path (src/window.rs).
    FrameLog,
    /// `HARNESS_NATIVE_APPEARANCE`: `light` or `dark` over the system's.
    Appearance,
    /// `HARNESS_NATIVE_CHROME_LOG`: log the title bar's geometry.
    ChromeLog,
    /// `HARNESS_NATIVE_NO_ACTIVATE`: launch without taking the front.
    NoActivate,
    /// `HARNESS_NATIVE_BENCH_HZ`: draw every frame at this rate (a benchmark).
    BenchHz,
    /// `HARNESS_NATIVE_SIDEBAR=0`: start with the sidebar folded.
    Sidebar,
    /// `HARNESS_NATIVE_MATERIAL`: the window's vibrancy material.
    Material,
    /// `HARNESS_NATIVE_VIBRANCY=active`: vibrancy always active.
    Vibrancy,
    /// `HARNESS_NATIVE_FRAME`: the window's frame, `x,y,w,h`.
    Frame,
    /// `HARNESS_NATIVE_CHROME_TEST`: the title bar's self-test.
    ChromeTest,
    /// `HARNESS_NATIVE_GALLERY`: a shot of the widget gallery (src/gallery.rs).
    Gallery,
    /// `HARNESS_NATIVE_GENUI`: a generated UI tree to show (src/gallery.rs).
    Genui,
    /// `HARNESS_NATIVE_GENUI_CELLS`: that tree's cells.
    GenuiCells,
    /// `HARNESS_NATIVE_GENUI_NEXT`: the tree a shot moves to next.
    GenuiNext,
    /// `HARNESS_NATIVE_MENU_DUMP`: print the menu bar a shot made.
    MenuDump,
    ShotBacking,
    ShotReduceMotion,
    ShotHeadroom,
    ShotWorking,
    ShotPalette,
    ShotOpen,
    ShotLearn,
    ShotFixture,
    ShotSelect,
    ShotChatMenu,
    ShotPlan,
    ShotChrome,
    ShotUnfocused,
    ShotZoom,
    ShotSecs,
    ShotClick,
    ShotDrag,
    ShotHover,
    ShotRowMenu,
    ShotType,
    ShotKey,
    ShotCopy,
    ShotSeq,
    ShotCalls,
    ShotWheel,
    ShotDrop,
    ShotPfm,
    ShotClip,
    ShotClipPicture,
}

impl Var {
    /// Every variable, in declaration order (a [`Config`]'s slots).
    pub const ALL: [Var; 55] = [
        Var::Home,
        Var::HarnessHome,
        Var::ClaudeConfigDir,
        Var::CodexHome,
        Var::HarnessBin,
        Var::WebUrl,
        Var::Select,
        Var::Shot,
        Var::Stats,
        Var::Explorer,
        Var::CursorLog,
        Var::FrameLog,
        Var::Appearance,
        Var::ChromeLog,
        Var::NoActivate,
        Var::BenchHz,
        Var::Sidebar,
        Var::Material,
        Var::Vibrancy,
        Var::Frame,
        Var::ChromeTest,
        Var::Gallery,
        Var::Genui,
        Var::GenuiCells,
        Var::GenuiNext,
        Var::MenuDump,
        Var::ShotBacking,
        Var::ShotReduceMotion,
        Var::ShotHeadroom,
        Var::ShotWorking,
        Var::ShotPalette,
        Var::ShotOpen,
        Var::ShotLearn,
        Var::ShotFixture,
        Var::ShotSelect,
        Var::ShotChatMenu,
        Var::ShotPlan,
        Var::ShotChrome,
        Var::ShotUnfocused,
        Var::ShotZoom,
        Var::ShotSecs,
        Var::ShotClick,
        Var::ShotDrag,
        Var::ShotHover,
        Var::ShotRowMenu,
        Var::ShotType,
        Var::ShotKey,
        Var::ShotCopy,
        Var::ShotSeq,
        Var::ShotCalls,
        Var::ShotWheel,
        Var::ShotDrop,
        Var::ShotPfm,
        Var::ShotClip,
        Var::ShotClipPicture,
    ];

    /// How many there are: a [`Config`]'s slots.
    pub const COUNT: usize = Var::ALL.len();

    /// The variable's name in the environment.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Var::Home => "HOME",
            Var::HarnessHome => "HARNESS_HOME",
            Var::ClaudeConfigDir => "CLAUDE_CONFIG_DIR",
            Var::CodexHome => "CODEX_HOME",
            Var::HarnessBin => "HARNESS_BIN",
            Var::WebUrl => "HARNESS_WEB_URL",
            Var::Select => "HARNESS_NATIVE_SELECT",
            Var::Shot => "HARNESS_NATIVE_SHOT",
            Var::Stats => "HARNESS_NATIVE_STATS",
            Var::Explorer => "HARNESS_NATIVE_EXPLORER",
            Var::CursorLog => "HARNESS_NATIVE_CURSOR_LOG",
            Var::FrameLog => "HARNESS_NATIVE_FRAMELOG",
            Var::Appearance => "HARNESS_NATIVE_APPEARANCE",
            Var::ChromeLog => "HARNESS_NATIVE_CHROME_LOG",
            Var::NoActivate => "HARNESS_NATIVE_NO_ACTIVATE",
            Var::BenchHz => "HARNESS_NATIVE_BENCH_HZ",
            Var::Sidebar => "HARNESS_NATIVE_SIDEBAR",
            Var::Material => "HARNESS_NATIVE_MATERIAL",
            Var::Vibrancy => "HARNESS_NATIVE_VIBRANCY",
            Var::Frame => "HARNESS_NATIVE_FRAME",
            Var::ChromeTest => "HARNESS_NATIVE_CHROME_TEST",
            Var::Gallery => "HARNESS_NATIVE_GALLERY",
            Var::Genui => "HARNESS_NATIVE_GENUI",
            Var::GenuiCells => "HARNESS_NATIVE_GENUI_CELLS",
            Var::GenuiNext => "HARNESS_NATIVE_GENUI_NEXT",
            Var::MenuDump => "HARNESS_NATIVE_MENU_DUMP",
            Var::ShotBacking => "HARNESS_NATIVE_SHOT_BACKING",
            Var::ShotReduceMotion => "HARNESS_NATIVE_SHOT_REDUCE_MOTION",
            Var::ShotHeadroom => "HARNESS_NATIVE_SHOT_HEADROOM",
            Var::ShotWorking => "HARNESS_NATIVE_SHOT_WORKING",
            Var::ShotPalette => "HARNESS_NATIVE_SHOT_PALETTE",
            Var::ShotOpen => "HARNESS_NATIVE_SHOT_OPEN",
            Var::ShotLearn => "HARNESS_NATIVE_SHOT_LEARN",
            Var::ShotFixture => "HARNESS_NATIVE_SHOT_FIXTURE",
            Var::ShotSelect => "HARNESS_NATIVE_SHOT_SELECT",
            Var::ShotChatMenu => "HARNESS_NATIVE_SHOT_CHAT_MENU",
            Var::ShotPlan => "HARNESS_NATIVE_SHOT_PLAN",
            Var::ShotChrome => "HARNESS_NATIVE_SHOT_CHROME",
            Var::ShotUnfocused => "HARNESS_NATIVE_SHOT_UNFOCUSED",
            Var::ShotZoom => "HARNESS_NATIVE_SHOT_ZOOM",
            Var::ShotSecs => "HARNESS_NATIVE_SHOT_SECS",
            Var::ShotClick => "HARNESS_NATIVE_SHOT_CLICK",
            Var::ShotDrag => "HARNESS_NATIVE_SHOT_DRAG",
            Var::ShotHover => "HARNESS_NATIVE_SHOT_HOVER",
            Var::ShotRowMenu => "HARNESS_NATIVE_SHOT_ROW_MENU",
            Var::ShotType => "HARNESS_NATIVE_SHOT_TYPE",
            Var::ShotKey => "HARNESS_NATIVE_SHOT_KEY",
            Var::ShotCopy => "HARNESS_NATIVE_SHOT_COPY",
            Var::ShotSeq => "HARNESS_NATIVE_SHOT_SEQ",
            Var::ShotCalls => "HARNESS_NATIVE_SHOT_CALLS",
            Var::ShotWheel => "HARNESS_NATIVE_SHOT_WHEEL",
            Var::ShotDrop => "HARNESS_NATIVE_SHOT_DROP",
            Var::ShotPfm => "HARNESS_NATIVE_SHOT_PFM",
            Var::ShotClip => "HARNESS_NATIVE_SHOT_CLIP",
            Var::ShotClipPicture => "HARNESS_NATIVE_SHOT_CLIP_PICTURE",
        }
    }
}

/// Reading the environment or retaining the configuration failed.
#[cfg_attr(test, derive(Debug))]
pub enum ConfigError {
    /// `main`'s `Env` was narrowed away from `var` (bstd::env::Env::only).
    NotAllowed { var: Var, why: bstd::env::NotAllowed },
    /// `var`'s name was refused as a variable name (it never is: the names are this file's literals).
    BadName { var: Var, why: bstd::env::VarNameError },
    NoMemory { why: AllocFailure },
}

impl Show for ConfigError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            ConfigError::NotAllowed { var, why } => {
                out.str("harness-native config: reading ").str(var.name()).str(": ").put_display(why);
            }
            ConfigError::BadName { var, why } => {
                out.str("harness-native config: naming ").str(var.name()).str(": ").put_display(why);
            }
            ConfigError::NoMemory { why } => {
                out.str("harness-native config: ").put_display(why);
            }
        }
    }
}

/// The bridge `main`'s `Result` needs (bstd's `Outcome` takes `Display`): the text is `Show`'s.
impl core::fmt::Display for ConfigError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// Every variable of [`Var`] as the process was started with it: read once, by `main`, and then only lent (a shot keeps
/// a copy beside the app it drives, src/shot.rs).
#[derive(Clone)]
pub struct Config(Arc<Values, SharedAlloc<'static>>);

struct Values {
    heap: SharedAlloc<'static>,
    /// Each variable's value in `Var::ALL` order, `None` when it is unset.
    slots: [Option<String>; Var::COUNT],
    default_home: String,
}

impl Drop for Values {
    #[blaze::consumes]
    fn drop(&mut self) {
        let alloc = self.heap.local();
        for slot in &mut self.slots {
            take_option(slot).drop_with(alloc);
        }
        replace_linear(&mut self.default_home, String::new()).drop_with(alloc);
    }
}

impl Config {
    /// Read each variable once. Clones share the immutable snapshot across threads.
    pub fn from_lookup<'v>(
        heap: SharedAlloc<'static>,
        mut lookup: impl FnMut(Var) -> Result<Option<&'v str>, ConfigError>,
    ) -> Result<Config, ConfigError> {
        let mut values = Values {
            heap,
            slots: [const { None }; Var::COUNT],
            default_home: String::new(),
        };
        with alloc = heap.local() {
            for (var, slot) in Var::ALL.into_iter().zip(&mut values.slots) {
                if let Some(text) = lookup(var)? {
                    let value = String::try_from_str(text).map_err(|why| ConfigError::NoMemory { why })?;
                    replace_linear(slot, Some(value)).drop_with(heap.local());
                }
            }
            if Self::value(&values.slots, Var::HarnessHome).is_none() {
                let home = Self::value(&values.slots, Var::Home).unwrap_or("");
                values.default_home.try_push_str(home).map_err(|why| ConfigError::NoMemory { why })?;
                values.default_home.try_push_str("/.harness").map_err(|why| ConfigError::NoMemory { why })?;
            }
        }
        Arc::try_new_in(values, heap).map(Config).map_err(|refused| ConfigError::NoMemory { why: refused.why })
    }

    /// The configuration from `main`'s `Env` grant: each of [`Var::ALL`] asked for once, the text kept in `alloc`.
    pub fn read(env: &bstd::env::Env, alloc: SharedAlloc<'static>) -> Result<Config, ConfigError> {
        Config::from_lookup(alloc, |var| {
            let named = bstd::env::VarName::new(var.name()).map_err(|why| ConfigError::BadName { var, why })?;
            env.get(&named).map_err(|why| ConfigError::NotAllowed { var, why })
        })
    }

    fn value(values: &[Option<String>], var: Var) -> Option<&str> {
        let index = Var::ALL.iter().position(|v| *v == var)?;
        Some(values.get(index)?.as_ref()?.as_str())
    }

    /// `var`'s value; `None` when it is unset.
    #[must_use]
    pub fn get(&self, var: Var) -> Option<&str> {
        Self::value(&self.0.slots, var)
    }

    /// Whether `var` is set (to anything, empty included: `var_os(..).is_some()`).
    #[must_use]
    pub fn is_set(&self, var: Var) -> bool {
        self.get(var).is_some()
    }

    /// Whether `var` is set to exactly `value`.
    #[must_use]
    pub fn is(&self, var: Var, value: &str) -> bool {
        self.get(var) == Some(value)
    }

    /// `var` read as a `T` (trimmed); `None` when it is unset or does not read as one.
    #[must_use]
    pub fn parsed<T: core::str::FromStr>(&self, var: Var) -> Option<T> {
        self.get(var).and_then(|v| v.trim().parse().ok())
    }

    /// `$HOME`, empty when it is unset (what `~` stands for).
    #[must_use]
    pub fn home(&self) -> &str {
        self.get(Var::Home).unwrap_or("")
    }

    /// The daemon's home: `$HARNESS_HOME`, else `$HOME/.harness`.
    #[must_use]
    pub fn harness_home(&self) -> &str {
        self.get(Var::HarnessHome).unwrap_or(self.0.default_home.as_str())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_var_has_its_slot() {
        for (prev, var) in Var::ALL.iter().zip(Var::ALL.iter().skip(1)) {
            assert!(prev < var, "{} out of place after {} in Var::ALL", var.name(), prev.name());
        }
    }

    #[test]
    fn harness_home_defaults_under_home() -> Result<(), ConfigError> {
        let alloc = blaze_own::testing::heap().shared();
        let c = Config::from_lookup(alloc, |var| Ok((var == Var::Home).then_some("/Users/k")))?;
        assert_eq!(c.harness_home(), "/Users/k/.harness");
        assert_eq!(c.home(), "/Users/k");
        assert!(!c.is_set(Var::Shot));
        let c = Config::from_lookup(alloc, |var| Ok(match var.name() {
            "HOME" => Some("/Users/k"),
            "HARNESS_HOME" => Some("/tmp/h"),
            "HARNESS_NATIVE_SHOT_SECS" => Some(" 1.5 "),
            _ => None,
        }))?;
        let copy = c.clone();
        drop(c);
        assert_eq!(copy.harness_home(), "/tmp/h");
        assert_eq!(copy.parsed::<f32>(Var::ShotSecs), Some(1.5));
        Ok(())
    }
}
