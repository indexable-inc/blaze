//! Pure `#![no_std]`, zero-unsafe, sans-IO parser and resolver for `~/.config/blaze-shell/config.toml`
//! built on `blaze-own` allocator capabilities and `blaze-toml`.
//!
//! Supports:
//! - Custom host symbols/labels (`[host]`, `[hosts.<name>]`)
//! - Per-project symbols/labels (`[projects."/path/to/repo"]` or shorthand `"/path" = "👋🌎"`)
//! - Custom command-position abbreviations (`[abbreviations]`, e.g. `cl = "claude --dangerously-skip-permissions"`)
//! - Custom manual CLI flag/subcommand completion overrides (`[completions.<cmd>]`)

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};
use blaze_toml::Item;
/// The cause in a config parse error, including transient allocator refusals.
pub use blaze_toml::What as ParseFailure;

/// Starter `~/.config/blaze-shell/config.toml` written by the thin host driver on first launch.
pub const STARTER_CONFIG: &str = r#"# blaze-shell configuration (~/.config/blaze-shell/config.toml)
# Edits reload automatically — no restart needed.

# The prompt shows no hostname on this machine unless [host] sets a symbol or label
# (SSH sessions always name the remote host).
[host]
# Show an emoji or symbol (followed by the hostname) for this machine:
# symbol = "🦑"
# Show this label instead of the hostname (label = "" with a symbol shows only the symbol):
# label = ""

# Per-hostname overrides (works for both local and SSH hosts):
# [hosts.hydra]
# symbol = "🦑"
# label = ""

# Per-project symbols and optional display names (exact path, `~/...`, prefix, or folder name):
# [projects."/Volumes/Projects/tmp/hello-world"]
# symbol = "👋🌎"
# label = "hello-world"
#
# Shorthand one-liners also work:
# [projects]
# "/Volumes/Projects/tmp/hello-world" = "👋🌎"

# Prompt display options:
# [prompt]
# show_toolchains = true   # project toolchain icons (Rust, Nix, ...), off by default
# show_processes = true    # live processes running in this directory, off by default

# Line editor options:
# [editor]
# auto_popup = true        # open the completion popup as you type; by default it opens on
#                          # Tab / Ctrl+Space and then filters as you keep typing

# Terminal options:
# [terminal]
# alt_screen = "pane"      # full-screen programs (vim, htop, less, claude) open in a new tiled
#                          # pane that closes when they exit (default); "inline" keeps them in
#                          # the scrollback where they were started

# External commands nobody is watching (a stage captured into a pipeline or a variable, or a
# headless run) are stopped after this many seconds; a command you typed at the prompt runs
# until it ends or you cancel it. Valid range: 1 to 4294967295 seconds.
# [external]
# capture_deadline_secs = 600

# Custom command-position abbreviations (expanded inline on Space/Enter):
# [abbreviations]
# cl = "claude --dangerously-skip-permissions"

# Manual CLI completion overrides (augments automatic --help / man / fish completion parsing):
# [completions.mytool.flags]
# "--dry-run" = "Show what would happen without executing"
# [completions.mytool.subcommands]
# "deploy" = "Deploy service to cluster"
"#;

/// Custom symbol and optional display-label override for a host or project directory.
#[derive(PartialEq, Eq)]
pub struct SymbolRule {
    /// Custom symbol / emoji string (e.g. `"🦑"`, `"👋🌎"`, `"🔥"`).
    pub symbol: Option<String>,
    /// Optional label override: `Some("")` hides the text for symbol-only display;
    /// `None` keeps the default hostname or directory name.
    pub label: Option<String>,
}

impl SymbolRule {
    pub const fn empty() -> Self {
        Self { symbol: None, label: None }
    }

    pub fn symbol_str(&self) -> Option<&str> {
        self.symbol.as_ref().map(String::as_str)
    }

    pub fn label_str(&self) -> Option<&str> {
        self.label.as_ref().map(String::as_str)
    }
}

/// One key/value entry inside `[completions.<cmd>]` or `[abbreviations]`.
#[derive(PartialEq, Eq)]
pub struct NamedDesc {
    pub name: String,
    pub desc: String,
}

impl NamedDesc {
    fn new(name: &str, desc: &str) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let name = LinearGuard::new(String::try_from_str(name)?, |s| s.drop_with(alloc));
        let desc = String::try_from_str(desc)?;
        Ok(Self { name: LinearGuard::dismiss(name), desc })
    }
}

/// User-defined flag or subcommand completion override in `[completions.<cmd>]`.
#[derive(PartialEq, Eq)]
pub struct CompletionSpecOverride {
    pub command: String,
    pub flags: Vec<NamedDesc>,
    pub subcommands: Vec<NamedDesc>,
}

/// Where a command that switches its terminal to the alternate screen is shown
/// (`[terminal] alt_screen = "pane" | "inline"`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AltScreenPlacement {
    /// Move the program into a new tiled pane split off the one it started in, full-size and
    /// focused; the pane closes when the program exits (the default).
    Pane,
    /// Keep the program inline in the scrollback of the pane it started in.
    Inline,
}

/// Public fields can be swapped between configs. Keep each independently
/// movable buffer together with its allocator, exposing only shared reads.
pub struct Abbreviations<'a> {
    entries: Vec<NamedDesc>,
    alloc: Alloc<'a>,
}

impl Abbreviations<'_> {
    pub fn iter(&self) -> core::slice::Iter<'_, NamedDesc> {
        self.entries.as_slice().iter()
    }
}

impl Drop for Abbreviations<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.entries, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

/// The original value or diagnostic for a rejected setting.
pub struct RejectedValue<'a> {
    text: String,
    alloc: Alloc<'a>,
}

impl<'a> RejectedValue<'a> {
    fn new(value: &str) -> Result<Self, AllocFailure> using alloc: Alloc<'a> {
        Ok(Self { text: String::try_from_str(value)?, alloc })
    }

    pub fn as_str(&self) -> &str {
        self.text.as_str()
    }
}

impl Drop for RejectedValue<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.text, String::new()).drop_with(self.alloc);
    }
}

/// The shell caches this owner in an Rc. Private rules share one allocator
/// and are released on eviction or when parsing unwinds.
pub struct UserConfig<'a> {
    alloc: Alloc<'a>,
    /// Default symbol/label for the local machine (`[host]`).
    host: SymbolRule,
    /// Per-hostname overrides (`[hosts.<hostname>]`, case-insensitive match; works for SSH too).
    hosts: Vec<(String, SymbolRule)>,
    /// Per-project overrides (`[projects."/abs/path"]` or `[projects."~/path"]` or basename).
    projects: Vec<(String, SymbolRule)>,
    /// Command-position abbreviations (`[abbreviations]`).
    pub abbreviations: Abbreviations<'a>,
    /// Manual CLI flag/subcommand overrides (`[completions.<cmd>]`).
    completions: Vec<CompletionSpecOverride>,
    /// Whether to display detected project toolchain/language badges (Rust, Python, Nix, etc.)
    /// in the prompt capsule (`[prompt] show_toolchains = true|false`, default `false`).
    pub show_toolchains: bool,
    /// Whether to display the live processes running in the working directory in the prompt
    /// capsule (`[prompt] show_processes = true|false`, default `false`).
    pub show_processes: bool,
    /// Whether the completion popup opens by itself as you type (`[editor] auto_popup =
    /// true|false`, default `false`: it opens on `Tab` / `Ctrl+Space` and then filters live).
    pub auto_popup: bool,
    /// Where alternate-screen programs are shown (`[terminal] alt_screen`, default `"pane"`).
    pub alt_screen: AltScreenPlacement,
    /// The `[terminal] alt_screen` value when it was neither `"pane"` nor `"inline"` (a string
    /// of anything else, or a non-string). The host refuses to place alternate-screen programs
    /// by a value it could not read and names this one instead.
    pub alt_screen_rejected: Option<RejectedValue<'a>>,
    /// The deadline, in seconds, of an external command nobody is watching: a stage captured
    /// into a pipeline or a variable, or any run of a headless shell (`[external]
    /// capture_deadline_secs`, default [`EXTERNAL_CAPTURE_DEADLINE_SECS_DEFAULT`]). A command
    /// typed at the prompt has none: the user bounds it by cancelling.
    pub external_capture_deadline_secs: u64,
    /// The rejected `[external] capture_deadline_secs` value or a type/range diagnostic.
    /// The host names it and keeps the default.
    pub external_capture_deadline_rejected: Option<RejectedValue<'a>>,
}

/// Default of [`UserConfig::external_capture_deadline_secs`]: what the shell captures itself
/// (`ps` takes milliseconds; `git` mostly runs in process) is far below it, and a captured build
/// or test stage (`blaze test … | lines`) takes minutes, so ten minutes is about twice the
/// longest expected and still ends a stage that hangs.
pub const EXTERNAL_CAPTURE_DEADLINE_SECS_DEFAULT: u64 = 600;

impl fmt::Debug for SymbolRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SymbolRule")
            .field("symbol", &self.symbol_str())
            .field("label", &self.label_str())
            .finish()
    }
}

impl fmt::Debug for NamedDesc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NamedDesc")
            .field("name", &self.name.as_str())
            .field("desc", &self.desc.as_str())
            .finish()
    }
}

impl fmt::Debug for CompletionSpecOverride {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompletionSpecOverride")
            .field("command", &self.command.as_str())
            .field("flags", &self.flags)
            .field("subcommands", &self.subcommands)
            .finish()
    }
}

impl fmt::Debug for UserConfig<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        struct Rules<'s>(&'s [(String, SymbolRule)]);
        impl fmt::Debug for Rules<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_map().entries(self.0.iter().map(|(k, v)| (k.as_str(), v))).finish()
            }
        }
        f.debug_struct("UserConfig")
            .field("host", &self.host)
            .field("hosts", &Rules(&self.hosts))
            .field("projects", &Rules(&self.projects))
            .field("abbreviations", &self.abbreviations.entries)
            .field("completions", &self.completions)
            .field("show_toolchains", &self.show_toolchains)
            .field("show_processes", &self.show_processes)
            .field("auto_popup", &self.auto_popup)
            .field("alt_screen", &self.alt_screen)
            .field("alt_screen_rejected", &self.alt_screen_rejected.as_ref().map(RejectedValue::as_str))
            .field("external_capture_deadline_secs", &self.external_capture_deadline_secs)
            .field(
                "external_capture_deadline_rejected",
                &self.external_capture_deadline_rejected.as_ref().map(RejectedValue::as_str),
            )
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for SymbolRule {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.symbol.drop_with(alloc);
        self.label.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for NamedDesc {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.desc.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for CompletionSpecOverride {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.command.drop_with(alloc);
        self.flags.drop_with_alloc_elems(alloc);
        self.subcommands.drop_with_alloc_elems(alloc);
    }
}

impl Drop for UserConfig<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.host, SymbolRule::empty()).drop_with(self.alloc);
        replace_linear(&mut self.hosts, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.projects, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.completions, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

impl PartialEq for UserConfig<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.host == other.host
            && self.hosts == other.hosts
            && self.projects == other.projects
            && self.abbreviations.entries == other.abbreviations.entries
            && self.completions == other.completions
            && self.show_toolchains == other.show_toolchains
            && self.show_processes == other.show_processes
            && self.auto_popup == other.auto_popup
            && self.alt_screen == other.alt_screen
            && self.alt_screen_rejected.as_ref().map(RejectedValue::as_str)
                == other.alt_screen_rejected.as_ref().map(RejectedValue::as_str)
            && self.external_capture_deadline_secs == other.external_capture_deadline_secs
            && self.external_capture_deadline_rejected.as_ref().map(RejectedValue::as_str)
                == other.external_capture_deadline_rejected.as_ref().map(RejectedValue::as_str)
    }
}

impl Eq for UserConfig<'_> {}

impl<'a> UserConfig<'a> {
    /// Empty config in `alloc`.
    pub fn empty_in(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            host: SymbolRule::empty(),
            hosts: Vec::new(),
            projects: Vec::new(),
            abbreviations: Abbreviations { entries: Vec::new(), alloc },
            completions: Vec::new(),
            show_toolchains: false,
            show_processes: false,
            auto_popup: false,
            alt_screen: AltScreenPlacement::Pane,
            alt_screen_rejected: None,
            external_capture_deadline_secs: EXTERNAL_CAPTURE_DEADLINE_SECS_DEFAULT,
            external_capture_deadline_rejected: None,
        }
    }

    /// Parse a TOML document into [`UserConfig`] using `blaze-toml` and explicit `alloc`.
    /// Return the TOML error and byte offset so a failed reload can retain the last valid config.
    pub fn parse_in(toml_src: &str, alloc: Alloc<'a>) -> Result<Self, blaze_toml::Error> {
        // Read typed nodes in place. Lowering the whole document to a data map
        // duplicates ignored subtrees and turns datetimes into command strings.
        // Match the shell's 4 MiB read budget and bound dense arrays independently.
        let limits = blaze_toml::Limits {
            most_bytes: 4 << 20,
            most_nodes: 1 << 16,
            ..blaze_toml::Limits::SHIPPED
        };
        blaze_toml::Document::with_parsed(toml_src, limits, alloc, |doc| {
            with alloc = alloc {
                Self::parse(doc.root())
            }
        })?.map_err(|cause| blaze_toml::Error { at: 0, what: ParseFailure::Memory(cause) })
    }

    fn parse(root: Item<'_, '_, '_>) -> Result<Self, AllocFailure> using alloc: Alloc<'a> {
        let mut cfg = Self::empty_in(alloc);
        for v in root.children() {
            match v.key() {
                "host" => {
                    if let Some(rule) = parse_symbol_rule(v)? {
                        replace_linear(&mut cfg.host, rule).drop_with(alloc);
                    }
                }
                "hosts" | "projects" if v.is_table() => {
                    let hosts = v.key() == "hosts";
                    let rules = if hosts { &mut cfg.hosts } else { &mut cfg.projects };
                    for entry in v.children() {
                        if !rule_key(entry.key()) {
                            continue;
                        }
                        if let Some(rule) = parse_symbol_rule(entry)? {
                            let rule = LinearGuard::new(rule, |r| r.drop_with(alloc));
                            rules.try_reserve(1)?;
                            let mut key = String::try_from_str(entry.key())?;
                            if hosts {
                                key.as_mut_str().make_ascii_lowercase();
                            }
                            rules.push((key, LinearGuard::dismiss(rule)));
                        }
                    }
                }
                "abbreviations" | "abbr" if v.is_table() => {
                    for entry in v.children() {
                        if let Some(text) = entry.as_str().filter(|s| single_line(s)) {
                            let key = entry.key().trim();
                            let value = text.trim();
                            if rule_key(entry.key()) && !value.is_empty() {
                                cfg.abbreviations.entries.try_reserve(1)?;
                                cfg.abbreviations.entries.push(NamedDesc::new(key, value)?);
                            }
                        }
                    }
                }
                "prompt" if v.is_table() => {
                    for entry in v.children() {
                        if let Some(b) = entry.as_bool() {
                            match entry.key() {
                                "show_toolchains" | "toolchains" => cfg.show_toolchains = b,
                                "show_processes" | "processes" => cfg.show_processes = b,
                                _ => {}
                            }
                        }
                    }
                }
                "editor" => {
                    if let Some(b) = v.get("auto_popup").and_then(|entry| entry.as_bool()) {
                        cfg.auto_popup = b;
                    }
                }
                "terminal" => {
                    if let Some(value) = v.get("alt_screen") {
                        if let Some(t) = value.as_str().filter(|s| single_line(s)) {
                            let placement = t.trim();
                            if placement == "pane" {
                                cfg.alt_screen = AltScreenPlacement::Pane;
                            } else if placement == "inline" {
                                cfg.alt_screen = AltScreenPlacement::Inline;
                            } else {
                                cfg.alt_screen_rejected = Some(RejectedValue::new(t)?);
                            }
                        } else {
                            cfg.alt_screen_rejected = Some(RejectedValue::new("<expected a single-line string>")?);
                        }
                    }
                }
                "external" => {
                    if let Some(value) = v.get("capture_deadline_secs") {
                        // The host adds this duration to a monotonic instant after spawning
                        // the child. Keep headroom even on signed nanosecond clocks.
                        let seconds = value.as_integer().map(u32::try_from);
                        if let Some(Ok(seconds @ 1..)) = seconds {
                            cfg.external_capture_deadline_secs = u64::from(seconds);
                        } else {
                            let bad = value.as_str().filter(|s| single_line(s))
                                .unwrap_or("<expected whole seconds in 1..=4294967295>");
                            cfg.external_capture_deadline_rejected = Some(RejectedValue::new(bad)?);
                        }
                    }
                }
                "completions" if v.is_table() => {
                    for entry in v.children() {
                        if let Some(spec) = parse_completion_override(entry)? {
                            let spec = LinearGuard::new(spec, |s| s.drop_with(alloc));
                            cfg.completions.try_reserve(1)?;
                            cfg.completions.push(LinearGuard::dismiss(spec));
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(cfg)
    }

    /// Resolve the effective symbol and label override for `(hostname, is_remote)`.
    pub fn resolve_host(&self, hostname: &str, is_remote: bool) -> Option<&SymbolRule> {
        let short = hostname.split('.').next().unwrap_or(hostname);
        let mut fallback = None;
        for (hk, rule) in self.hosts.iter() {
            if hk.as_str().eq_ignore_ascii_case(hostname) {
                return Some(rule);
            }
            if fallback.is_none() && hk.as_str().eq_ignore_ascii_case(short) {
                fallback = Some(rule);
            }
        }
        if fallback.is_some() {
            return fallback;
        }
        if !is_remote && (self.host.symbol.is_some() || self.host.label.is_some()) {
            return Some(&self.host);
        }
        None
    }

    /// Resolve the best matching project rule for `cwd` (longest path prefix wins; falls back to
    /// exact directory basename match when the config key has no `/`).
    pub fn resolve_project(&self, cwd: &str, home: &str) -> Option<&SymbolRule> {
        let norm_cwd = trim_trailing_slash(cwd);
        let cwd_leaf = path_basename(norm_cwd);
        let home_trim = trim_trailing_slash(home);
        let mut best: Option<(usize, &SymbolRule)> = None;

        for (raw_key, rule) in self.projects.iter() {
            let key = raw_key.as_str();
            if key.is_empty() {
                continue;
            }
            if !key.contains('/') && key != "~" {
                if cwd_leaf == key {
                    let score = 1usize;
                    if best.map_or(true, |(s, _)| score > s) {
                        best = Some((score, rule));
                    }
                }
                continue;
            }
            if let Some(matched_len) = match_path_prefix(norm_cwd, key, home_trim) {
                let score = matched_len.saturating_add(100);
                if best.map_or(true, |(s, _)| score > s) {
                    best = Some((score, rule));
                }
            }
        }
        best.map(|(_, r)| r)
    }

    /// Look up user completion overrides for `command`.
    pub fn completion_override(&self, command: &str) -> Option<&CompletionSpecOverride> {
        self.completions
            .iter()
            .find(|c| c.command.as_str() == command)
    }
}

/// Whether decoded prompt or editor text is free of controls and line separators.
pub fn single_line(text: &str) -> bool {
    !text.chars().any(|c| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}'))
}

// Bound each name copied into the prompt or editor, including project paths.
fn rule_key(key: &str) -> bool {
    key.len() <= 4096 && single_line(key) && !key.trim().is_empty()
}

fn parse_symbol_rule(v: Item<'_, '_, '_>) -> Result<Option<SymbolRule>, AllocFailure> using alloc: Alloc<'_> {
    // Resolve aliases before allocating so the last matching value wins.
    let mut symbol = v.as_str().filter(|s| single_line(s)).map(str::trim).filter(|s| !s.is_empty());
    let mut label = None;
    if v.is_table() {
        for entry in v.children() {
            if let Some(text) = entry.as_str().filter(|s| single_line(s)) {
                if matches!(entry.key(), "symbol" | "icon") && !text.trim().is_empty() {
                    symbol = Some(text.trim());
                } else if matches!(entry.key(), "label" | "name") {
                    label = Some(text);
                }
            }
        }
    }
    if symbol.is_none() && label.is_none() {
        return Ok(None);
    }
    let mut rule = LinearGuard::new(SymbolRule::empty(), |r| r.drop_with(alloc));
    if let Some(s) = symbol {
        replace_linear(&mut rule.symbol, Some(String::try_from_str(s)?)).drop_with(alloc);
    }
    if let Some(s) = label {
        replace_linear(&mut rule.label, Some(String::try_from_str(s)?)).drop_with(alloc);
    }
    Ok(Some(LinearGuard::dismiss(rule)))
}

fn parse_completion_override(v: Item<'_, '_, '_>) -> Result<Option<CompletionSpecOverride>, AllocFailure> using alloc: Alloc<'_> {
    if !v.is_table() || !rule_key(v.key()) {
        return Ok(None);
    }
    let mut spec = LinearGuard::new(
        CompletionSpecOverride {
            command: String::new(),
            flags: Vec::new(),
            subcommands: Vec::new(),
        },
        |s| s.drop_with(alloc),
    );
    for entries in v.children() {
        if !entries.is_table() {
            continue;
        }
        let target = if entries.key() == "flags" {
            &mut spec.flags
        } else if matches!(entries.key(), "subcommands" | "commands") {
            &mut spec.subcommands
        } else {
            continue;
        };
        for entry in entries.children() {
            if let Some(text) = entry.as_str().filter(|s| single_line(s)) {
                // The editor inserts these names verbatim as a single shell word.
                let name = entry.key().trim();
                if !rule_key(entry.key()) || !name.chars().all(|c| {
                    c.is_alphanumeric() || matches!(c, '-' | '_' | '.' | ':' | '+' | '=' | '/' | '@' | '%')
                }) {
                    continue;
                }
                target.try_reserve(1)?;
                target.push(NamedDesc::new(name, text.trim())?);
            }
        }
    }
    if spec.flags.is_empty() && spec.subcommands.is_empty() {
        return Ok(None);
    }
    spec.command.try_push_str(v.key().trim())?;
    Ok(Some(LinearGuard::dismiss(spec)))
}

fn trim_trailing_slash(p: &str) -> &str {
    let trimmed = p.trim_end_matches('/');
    if !p.is_empty() && trimmed.is_empty() {
        "/"
    } else {
        trimmed
    }
}

fn path_basename(p: &str) -> &str {
    match p.rsplit_once('/') {
        Some((_, leaf)) => leaf,
        None => p,
    }
}

/// Zero-allocation directory-prefix match supporting leading `~` expansion.
fn match_path_prefix(norm_cwd: &str, raw_key: &str, home_trim: &str) -> Option<usize> {
    let key = trim_trailing_slash(raw_key);
    if key == "~" {
        return check_boundary_prefix(norm_cwd, home_trim);
    }
    if let Some(rest) = key.strip_prefix("~/") {
        if home_trim.is_empty() {
            return None;
        }
        let home_trim = home_trim.trim_end_matches('/');
        let rest_cwd = norm_cwd.strip_prefix(home_trim)?.strip_prefix('/')?;
        let rest_key = trim_trailing_slash(rest);
        let sub_len = check_boundary_prefix(rest_cwd, rest_key)?;
        return Some(home_trim.len() + 1 + sub_len);
    }
    check_boundary_prefix(norm_cwd, key)
}

fn check_boundary_prefix(cwd: &str, key: &str) -> Option<usize> {
    if key.is_empty() {
        return None;
    }
    if cwd == key {
        return Some(key.len());
    }
    if key == "/" {
        return cwd.starts_with('/').then_some(1);
    }
    if cwd.len() > key.len()
        && cwd.starts_with(key)
        && cwd.as_bytes().get(key.len()) == Some(&b'/')
    {
        Some(key.len())
    } else {
        None
    }
}

/// Count visual grapheme clusters in a symbol/emoji string (correctly coalescing ZWJ sequences,
/// variation selectors `U+FE0E`/`U+FE0F`, skin-tone modifiers, and regional indicator flags) so
/// multi-emoji strings like `"👋🌎"` allocate exact proportional width without squishing.
pub fn symbol_cluster_count(s: &str) -> usize {
    let mut count = 0usize;
    let mut prev_zwj = false;
    let mut prev_regional = false;
    for ch in s.chars() {
        let cp = u32::from(ch);
        if cp == 0x200D {
            prev_zwj = true;
            prev_regional = false;
            continue;
        }
        if matches!(cp, 0xFE0E | 0xFE0F | 0x20E3)
            || (0x1F3FB..=0x1F3FF).contains(&cp)
            || (0xE0020..=0xE007F).contains(&cp)
        {
            continue;
        }
        if prev_zwj {
            prev_zwj = false;
            continue;
        }
        if (0x1F1E6..=0x1F1FF).contains(&cp) {
            if prev_regional {
                prev_regional = false;
                continue;
            }
            prev_regional = true;
            count += 1;
            continue;
        }
        prev_regional = false;
        count += 1;
    }
    count.max(1)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn malformed_document_is_distinct_from_empty_config() -> Result<(), blaze_toml::Error> {
        let counting = blaze_own::testing::Counting::new(test_alloc());
        let erased = blaze_own::Erased::new(&counting);
        let alloc = erased.handle();
        assert_eq!(UserConfig::parse_in("", alloc)?, UserConfig::empty_in(alloc));
        let source = "[editor";
        assert_eq!(
            UserConfig::parse_in(source, alloc),
            Err(blaze_toml::Error {
                at: source.len(),
                what: ParseFailure::End { expected: blaze_toml::Expected::CloseHeader },
            })
        );
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn owned_rule_refusals_release_partial_config() {
        let events = blaze_own::testing::every_failure(&test_alloc(), |allocator| {
            let erased = blaze_own::Erased::new(allocator);
            let result = UserConfig::parse_in(
                "[hosts.one]\nsymbol='s'\nlabel='l'\n[abbreviations]\na='b'\n[completions.c.flags]\nf='flag'\n[terminal]\nalt_screen='bad'\n",
                erased.handle(),
            );
            match result {
                Ok(cfg) => {
                    let host = cfg.resolve_host("one", true);
                    assert_eq!(host.and_then(SymbolRule::symbol_str), Some("s"));
                    assert_eq!(host.and_then(SymbolRule::label_str), Some("l"));
                    assert_eq!(cfg.abbreviations.iter().count(), 1);
                    assert!(cfg.completion_override("c").is_some());
                    assert_eq!(cfg.alt_screen_rejected.as_ref().map(RejectedValue::as_str), Some("bad"));
                    Ok(())
                }
                Err(error) => {
                    assert!(matches!(error.what, ParseFailure::Memory(AllocFailure::Refused { .. })));
                    Err(error)
                }
            }
        });
        assert!(matches!(events, Ok(1..)), "{events:?}");
    }

    #[test]
    fn rule_key_limit_counts_utf8_bytes() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut key = String::new();
            for _ in 0..1024 {
                key.push_str("👋");
            }
            assert!(rule_key(key.as_str()));
            key.push_str("a");
            assert!(!rule_key(key.as_str()));
            key.drop_with(alloc);
        }
    }

    #[test]
    fn duplicate_and_deep_toml_fail_before_projection() {
        let counting = blaze_own::testing::Counting::new(test_alloc());
        let erased = blaze_own::Erased::new(&counting);
        assert!(matches!(
            UserConfig::parse_in("[hosts]\na='x'\na='y'", erased.handle()),
            Err(blaze_toml::Error { what: ParseFailure::Duplicate { .. }, .. })
        ));
        assert!(matches!(
            UserConfig::parse_in("a=[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[", erased.handle()),
            Err(blaze_toml::Error { what: ParseFailure::TooDeep { .. }, .. })
        ));
        counting.assert_empty();
    }

    #[test]
    fn exact_host_beats_short_and_controls_are_rejected() -> Result<(), blaze_toml::Error> {
        let cfg = UserConfig::parse_in(
            "[hosts]\nnode='short'\n'node.test'='full'\n\"bad\\u0000\"='ignored'\n[projects]\n\"/a\\n\"='hidden'\n[terminal]\nalt_screen=\"inline\\n\"",
            test_alloc(),
        )?;
        assert_eq!(cfg.resolve_host("NODE.TEST", true).and_then(SymbolRule::symbol_str), Some("full"));
        assert_eq!(cfg.resolve_host("node.other", true).and_then(SymbolRule::symbol_str), Some("short"));
        assert!(cfg.resolve_host("bad\0", true).is_none());
        assert!(cfg.resolve_project("/a\n", "").is_none());
        assert!(cfg.alt_screen_rejected.is_some());
        assert_eq!(cfg.alt_screen, AltScreenPlacement::Pane);
        Ok(())
    }

    #[test]
    fn parser_refusals_reach_the_reload_driver() {
        // This setting stores no strings, so every allocation belongs to the TOML parser.
        let events = blaze_own::testing::every_failure(&test_alloc(), |allocator| {
            let erased = blaze_own::Erased::new(allocator);
            let result = UserConfig::parse_in("[editor]\nauto_popup = true", erased.handle());
            match result {
                Ok(cfg) => Ok(cfg.auto_popup),
                Err(error) => {
                    assert!(matches!(error.what, ParseFailure::Memory(blaze_own::AllocFailure::Refused { .. })));
                    Err(error)
                }
            }
        });
        assert!(matches!(events, Ok(1..)), "{events:?}");
    }

    #[test]
    fn rejected_entries_retain_no_buffers_in_cached_config() -> Result<(), blaze_toml::Error> {
        let counting = blaze_own::testing::Counting::new(test_alloc());
        let erased = blaze_own::Erased::new(&counting);
        let cfg = UserConfig::parse_in(
            "[hosts]\na = false\n[projects]\nb = 2\n[abbreviations]\nc = []\n[completions.d.flags]\ne = false\n[editor]\nauto_popup = true\n",
            erased.handle(),
        )?;
        let mut expected = UserConfig::empty_in(erased.handle());
        expected.auto_popup = true;
        assert_eq!(cfg, expected);
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn public_buffers_keep_their_allocator_when_swapped() -> Result<(), blaze_toml::Error> {
        let first = blaze_own::testing::Counting::new(test_alloc());
        let second = blaze_own::testing::Counting::new(test_alloc());
        let a = blaze_own::Erased::new(&first);
        let b = blaze_own::Erased::new(&second);
        let mut src = UserConfig::parse_in(
            "[abbreviations]\nx = 'echo'\n[terminal]\nalt_screen = 'bad'\n[external]\ncapture_deadline_secs = 0\n",
            a.handle(),
        )?;
        let mut dst = UserConfig::empty_in(b.handle());
        blaze_own::swap_linear(&mut src.abbreviations, &mut dst.abbreviations);
        blaze_own::swap_linear(&mut src.alt_screen_rejected, &mut dst.alt_screen_rejected);
        blaze_own::swap_linear(&mut src.external_capture_deadline_rejected, &mut dst.external_capture_deadline_rejected);
        assert_eq!(src, UserConfig::empty_in(b.handle()));
        drop(src);
        assert_eq!(dst.abbreviations.iter().count(), 1);
        assert_eq!(dst.alt_screen_rejected.as_ref().map(RejectedValue::as_str), Some("bad"));
        assert!(dst.external_capture_deadline_rejected.is_some());
        drop(dst);
        first.assert_empty();
        second.assert_empty();
        Ok(())
    }

    #[test]
    fn decoded_controls_and_shell_syntax_do_not_enter_completion_words() -> Result<(), blaze_toml::Error> {
        let cfg = UserConfig::parse_in(
            r#"
[host]
label = "first\u001B[2J"
[abbreviations]
bad = "echo ok\necho hidden"
good = "echo ok"
[completions.tool.flags]
"--ok" = "safe"
"--bad;run" = "unsafe"
"--bad\u0000" = "truncated"
"--hidden" = "bad\rdescription"
"#,
            test_alloc(),
        )?;
        assert!(cfg.host.label.is_none());
        let mut entries = cfg.abbreviations.iter();
        assert_eq!(entries.next().map(|e| e.name.as_str()), Some("good"));
        assert!(entries.next().is_none());
        let spec = cfg.completion_override("tool").expect("safe flag");
        assert_eq!(spec.flags.len(), 1);
        assert_eq!(spec.flags[0].name.as_str(), "--ok");
        Ok(())
    }

    #[test]
    fn project_rules_preserve_spaces_and_distinguish_missing_home_from_root() -> Result<(), blaze_toml::Error> {
        let cfg = UserConfig::parse_in(
            "[projects]\n\"~/work\" = \"repo\"\n\"/other \" = \"space\"\n",
            test_alloc(),
        )?;
        assert!(cfg.resolve_project("/work", "").is_none());
        assert!(cfg.resolve_project("/work", "/").is_some());
        assert!(cfg.resolve_project("/other", "/").is_none());
        assert!(cfg.resolve_project("/other ", "/").is_some());
        Ok(())
    }

    #[test]
    fn only_quoted_dates_are_command_strings() -> Result<(), blaze_toml::Error> {
        let cfg = UserConfig::parse_in(
            r#"
[abbreviations]
ignored = 2026-01-02
literal = "2026-01-02"
[completions.tool.flags]
"--ignored" = 12:34:56
[prompt]
show_processes = true
[editor]
auto_popup = true
"#,
            test_alloc(),
        )?;
        let mut entries = cfg.abbreviations.iter();
        let entry = entries.next().expect("quoted abbreviation");
        assert_eq!(entry.name.as_str(), "literal");
        assert_eq!(entry.desc.as_str(), "2026-01-02");
        assert!(entries.next().is_none());
        assert!(cfg.completion_override("tool").is_none());
        assert!(cfg.show_processes && cfg.auto_popup);
        Ok(())
    }

    #[test]
    fn parses_host_project_abbreviations_and_completions_no_std() -> Result<(), blaze_toml::Error> {
        let counting = blaze_own::testing::Counting::new(test_alloc());
        let erased = blaze_own::Erased::new(&counting);
        let alloc = erased.handle();
        let cfg = UserConfig::parse_in(
            r#"
[host]
icon = "overridden"
symbol = "🦑"
name = "overridden"
label = ""

[hosts.Test]
symbol = "remote"

[projects."/Volumes/Projects/tmp/hello-world"]
symbol = "👋🌎"

[projects."~/work"]
symbol = "🔥"

[abbreviations]
cl = "claude --dangerously-skip-permissions"

[completions.mycli.flags]
"--fast" = "Enable turbo mode"

[completions.mycli.subcommands]
"run" = "Execute pipeline"

[completions.empty.flags]
ignored = false
"#,
            alloc,
        )?;
        let h = cfg.resolve_host("hydra", false).expect("host rule");
        assert_eq!(h.symbol_str(), Some("🦑"));
        assert_eq!(h.label_str(), Some(""));
        assert_eq!(
            cfg.resolve_project("/Volumes/Projects/tmp/hello-world/src", "/Users/a")
                .and_then(SymbolRule::symbol_str),
            Some("👋🌎")
        );
        assert_eq!(
            cfg.resolve_project("/Users/a/work/sub", "/Users/a")
                .and_then(SymbolRule::symbol_str),
            Some("🔥")
        );
        let mut entries = cfg.abbreviations.iter();
        let entry = entries.next().expect("abbreviation");
        assert_eq!(entry.name.as_str(), "cl");
        assert_eq!(entry.desc.as_str(), "claude --dangerously-skip-permissions");
        assert!(entries.next().is_none());
        let ov = cfg.completion_override("mycli").expect("override");
        assert_eq!(ov.flags[0].name.as_str(), "--fast");
        assert_eq!(ov.subcommands[0].name.as_str(), "run");
        assert!(cfg.completion_override("empty").is_none());
        assert_eq!(cfg.resolve_host("TEST", true).and_then(SymbolRule::symbol_str), Some("remote"));
        drop(cfg);
        counting.assert_empty();
        assert_eq!(symbol_cluster_count("🦑"), 1);
        assert_eq!(symbol_cluster_count("👋🌎"), 2);
        Ok(())
    }

    #[test]
    fn terminal_alt_screen_defaults_to_pane_and_names_a_bad_value() -> Result<(), blaze_toml::Error> {
        let alloc = test_alloc();
        let cfg = UserConfig::parse_in("", alloc)?;
        assert_eq!(cfg.alt_screen, AltScreenPlacement::Pane);
        assert!(cfg.alt_screen_rejected.is_none());

        let cfg = UserConfig::parse_in("[terminal]\nalt_screen = \"inline\"\n", alloc)?;
        assert_eq!(cfg.alt_screen, AltScreenPlacement::Inline);
        assert!(cfg.alt_screen_rejected.is_none());

        let cfg = UserConfig::parse_in("[terminal]\nalt_screen = \"tab\"\n", alloc)?;
        assert_eq!(cfg.alt_screen_rejected.as_ref().map(RejectedValue::as_str), Some("tab"));
        Ok(())
    }

    #[test]
    fn external_capture_deadline_defaults_reads_and_names_a_bad_value() -> Result<(), blaze_toml::Error> {
        let alloc = test_alloc();
        let cfg = UserConfig::parse_in("", alloc)?;
        assert_eq!(cfg.external_capture_deadline_secs, EXTERNAL_CAPTURE_DEADLINE_SECS_DEFAULT);
        assert!(cfg.external_capture_deadline_rejected.is_none());

        let cfg = UserConfig::parse_in("[external]\ncapture_deadline_secs = 90\n", alloc)?;
        assert_eq!(cfg.external_capture_deadline_secs, 90);
        assert!(cfg.external_capture_deadline_rejected.is_none());

        let cfg = UserConfig::parse_in("[external]\ncapture_deadline_secs = 0\n", alloc)?;
        assert_eq!(cfg.external_capture_deadline_secs, EXTERNAL_CAPTURE_DEADLINE_SECS_DEFAULT);
        assert!(cfg.external_capture_deadline_rejected.is_some());

        let cfg = UserConfig::parse_in("[external]\ncapture_deadline_secs = 4294967295\n", alloc)?;
        assert_eq!(cfg.external_capture_deadline_secs, u64::from(u32::MAX));
        assert!(cfg.external_capture_deadline_rejected.is_none());

        for src in [
            "[external]\ncapture_deadline_secs = nan\n",
            "[external]\ncapture_deadline_secs = inf\n",
            "[external]\ncapture_deadline_secs = -inf\n",
            "[external]\ncapture_deadline_secs = 1.5\n",
            "[external]\ncapture_deadline_secs = -1\n",
            "[external]\ncapture_deadline_secs = 4294967296\n",
            "[external]\ncapture_deadline_secs = 9223372036854775807\n",
        ] {
            let cfg = UserConfig::parse_in(src, alloc)?;
            assert_eq!(cfg.external_capture_deadline_secs, EXTERNAL_CAPTURE_DEADLINE_SECS_DEFAULT);
            assert!(cfg.external_capture_deadline_rejected.is_some());
        }

        let cfg = UserConfig::parse_in("[external]\ncapture_deadline_secs = \"5m\"\n", alloc)?;
        assert_eq!(
            cfg.external_capture_deadline_rejected.as_ref().map(RejectedValue::as_str),
            Some("5m")
        );
        Ok(())
    }
}
