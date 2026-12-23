//! What a Ghostty config says, as values: colours a layer sets, one appearance's theme filled
//! in, the fonts, padding and cursor blink, and where the files are. No IO: [`crate::load`]
//! reads the files as bytes the driver hands in.
#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, HostPath, cap, replace_linear};
use crate::OwnedVec;

pub type Rgb = [u8; 3];

/// Colours as a config layer sets them: `None` where it says nothing.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Colors {
    pub background: Option<Rgb>,
    pub foreground: Option<Rgb>,
    pub palette: [Option<Rgb>; 256],
    pub cursor_color: Option<Rgb>,
    pub cursor_text: Option<Rgb>,
    pub selection_background: Option<Rgb>,
    pub selection_foreground: Option<Rgb>,
}

impl Colors {
    /// Nothing set.
    pub const UNSET: Colors = Colors {
        background: None,
        foreground: None,
        palette: [None; 256],
        cursor_color: None,
        cursor_text: None,
        selection_background: None,
        selection_foreground: None,
    };

    /// `top`'s colours over these.
    pub(crate) fn overlay(&mut self, top: &Self) {
        let pick = |a: &mut Option<Rgb>, b: Option<Rgb>| {
            if b.is_some() {
                *a = b;
            }
        };
        pick(&mut self.background, top.background);
        pick(&mut self.foreground, top.foreground);
        for (a, b) in self.palette.iter_mut().zip(top.palette) {
            pick(a, b);
        }
        pick(&mut self.cursor_color, top.cursor_color);
        pick(&mut self.cursor_text, top.cursor_text);
        pick(&mut self.selection_background, top.selection_background);
        pick(&mut self.selection_foreground, top.selection_foreground);
    }

    /// Set colour key `key` to `value`; false when `key` is not a colour key.
    pub(crate) fn set(&mut self, key: &str, value: &str) -> bool {
        let slot = match key {
            "background" => &mut self.background,
            "foreground" => &mut self.foreground,
            "cursor-color" => &mut self.cursor_color,
            "cursor-text" => &mut self.cursor_text,
            "selection-background" => &mut self.selection_background,
            "selection-foreground" => &mut self.selection_foreground,
            "palette" => {
                if let Some((i, c)) = value.split_once('=') {
                    if let Ok(i) = i.trim().parse::<u8>() {
                        if let Some(slot) = self.palette.get_mut(usize::from(i)) {
                            *slot = parse_rgb(c);
                        }
                    }
                }
                return true;
            }
            _ => return false,
        };
        *slot = parse_rgb(value);
        true
    }
}

/// One appearance's colours, every one filled in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Theme {
    pub fg: Rgb,
    pub bg: Rgb,
    pub palette: [Rgb; 256],
    /// None: the app's own default cursor colour.
    pub cursor: Option<Rgb>,
    pub cursor_text: Option<Rgb>,
    /// None: the app's own selection look.
    pub selection_bg: Option<Rgb>,
    pub selection_fg: Option<Rgb>,
}

/// The 256-colour palette's colour `i` past the 16 named ones: the 6x6x6 cube, then 24 greys (xterm's, as Ghostty).
#[must_use]
pub fn xterm_256(i: u8) -> Rgb {
    match i {
        0..=15 => BUILTIN_ANSI.get(usize::from(i)).copied().unwrap_or(BUILTIN_FG),
        16..=231 => {
            let i = i - 16;
            let step = |c: u8| if c == 0 { 0 } else { 55 + 40 * c };
            [step(i / 36), step((i / 6) % 6), step(i % 6)]
        }
        232..=255 => {
            let v = 8 + 10 * (i - 232);
            [v, v, v]
        }
    }
}

/// harness's built-in dark theme: what shows with no Ghostty config.
pub const BUILTIN_FG: Rgb = [0xdc, 0xdc, 0xe0];
/// The blaze site's --bg (#101011), as the scene's tone_term_ground is.
pub const BUILTIN_BG: Rgb = [0x10, 0x10, 0x11];
pub const BUILTIN_ANSI: [Rgb; 16] = [
    [0x2a, 0x2a, 0x2e],
    [0xeb, 0x6b, 0x6b],
    [0x4c, 0xb7, 0x82],
    [0xf2, 0xbb, 0x52],
    [0x6e, 0x8c, 0xff],
    [0xc4, 0x8c, 0xff],
    [0x5e, 0xc4, 0xd6],
    [0xc9, 0xc9, 0xcf],
    [0x5c, 0x5c, 0x64],
    [0xff, 0x8a, 0x8a],
    [0x6f, 0xd6, 0xa0],
    [0xff, 0xd2, 0x7a],
    [0x93, 0xa9, 0xff],
    [0xd7, 0xaa, 0xff],
    [0x86, 0xdb, 0xe8],
    [0xed, 0xed, 0xf0],
];

/// The built-in theme as a [`Theme`].
#[must_use]
pub fn builtin() -> Theme {
    let mut palette = [[0; 3]; 256];
    for (slot, i) in palette.iter_mut().zip(0..=u8::MAX) {
        *slot = xterm_256(i);
    }
    Theme {
        fg: BUILTIN_FG,
        bg: BUILTIN_BG,
        palette,
        cursor: None,
        cursor_text: None,
        selection_bg: None,
        selection_fg: None,
    }
}

/// `#rrggbb`, `rrggbb`, `#rgb` or `rgb`.
#[must_use]
pub fn parse_rgb(v: &str) -> Option<Rgb> {
    let v = v.trim();
    let h = v.strip_prefix('#').unwrap_or(v).as_bytes();
    match h {
        &[r, g, b] => Some([bstd::hex::nibble(r)? * 17, bstd::hex::nibble(g)? * 17, bstd::hex::nibble(b)? * 17]),
        bytes => match bstd::hex::decode_array::<3>(bytes) {
            Ok(rgb) => Some(rgb),
            Err(_) => None,
        },
    }
}

/// `a` or `a,b`: (a, a) or (a, b).
fn pair(v: &str) -> Option<(f32, f32)> {
    let mut it = v.split(',').map(|s| s.trim().parse::<f32>());
    let a = it.next()?.ok()?;
    let b = it.next().map_or(Some(a), Result::ok)?;
    (a.is_finite() && b.is_finite()).then_some((a, b))
}

/// A font or theme name that can move independently into a warning or config.
pub struct Name<'a> {
    text: cap::String,
    alloc: Alloc<'a>,
}

impl<'a> Name<'a> {
    pub fn try_new(value: &str, alloc: Alloc<'a>) -> Result<Self, AllocFailure> {
        let text = with alloc = alloc { cap::String::try_from_str(value) }?;
        Ok(Self { text, alloc })
    }

    pub fn as_str(&self) -> &str {
        self.text.as_str()
    }
}

impl PartialEq for Name<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Drop for Name<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.text, cap::String::new()).drop_with(self.alloc);
    }
}

/// Font families, in Ghostty's order.
pub type Families<'a> = OwnedVec<'a, Name<'a>>;

/// A host path's bytes, owned (a path as the host spells it: [`HostPath::from_bytes`] reads it).
pub type PathBytes<'a> = OwnedVec<'a, u8>;

/// The user's Ghostty config, as harness reads it.
#[derive(PartialEq)]
pub struct Config<'a> {
    pub dark: Colors,
    pub light: Colors,
    /// Font families in Ghostty's order (the first is the primary face); empty: the app's default.
    pub font_family: Families<'a>,
    pub font_family_bold: Families<'a>,
    pub font_family_italic: Families<'a>,
    pub font_family_bold_italic: Families<'a>,
    pub font_size: Option<f32>,
    /// Left and right, top and bottom, points.
    pub padding_x: Option<(f32, f32)>,
    pub padding_y: Option<(f32, f32)>,
    pub cursor_blink: Option<bool>,
    /// Whether any config file (or the override) was read: false means the built-in theme throughout.
    pub found: bool,
    /// Every file read or looked for (a theme name's candidates, a missing config), for the
    /// driver's watch.
    pub watched: OwnedVec<'a, PathBytes<'a>>,
}

/// The theme names a layer's `theme =` line gives: (dark, light).
pub(crate) type ThemeNames<'a> = (Option<Name<'a>>, Option<Name<'a>>);

/// One layer: the main config (with its includes) or the override.
pub(crate) struct Layer<'a> {
    pub theme: Option<ThemeNames<'a>>,
    pub colors: Colors,
}

impl<'a> Layer<'a> {
    pub(crate) const EMPTY: Layer<'a> = Layer { theme: None, colors: Colors::UNSET };
}

/// `theme = dark:X,light:Y` or `theme = X`: (dark, light) names.
fn theme_names<'a>(v: &str, alloc: Alloc<'a>) -> Result<ThemeNames<'a>, AllocFailure> {
    let (mut dark, mut light, mut both) = (None, None, None);
    for part in v.split(',') {
        let part = part.trim();
        if let Some(d) = part.strip_prefix("dark:") {
            dark = Some(d.trim());
        } else if let Some(l) = part.strip_prefix("light:") {
            light = Some(l.trim());
        } else if !part.is_empty() {
            both = Some(part);
        }
    }
    let own = |s: Option<&str>| s.map(|s| Name::try_new(s, alloc)).transpose();
    Ok((own(dark.or(both))?, own(light.or(both))?))
}

impl<'a> Config<'a> {
    /// Nothing read yet: the built-in theme, the app's fonts and padding.
    #[must_use]
    pub fn new_in(alloc: Alloc<'a>) -> Config<'a> {
        Config {
            dark: Colors::UNSET,
            light: Colors::UNSET,
            font_family: OwnedVec::new(alloc),
            font_family_bold: OwnedVec::new(alloc),
            font_family_italic: OwnedVec::new(alloc),
            font_family_bold_italic: OwnedVec::new(alloc),
            font_size: None,
            padding_x: None,
            padding_y: None,
            cursor_blink: None,
            found: false,
            watched: OwnedVec::new(alloc),
        }
    }

    /// One `key = value` line of a layer.
    pub(crate) fn apply(&mut self, layer: &mut Layer<'a>, k: &str, v: &str, alloc: Alloc<'a>) -> Result<(), AllocFailure> {
        if layer.colors.set(k, v) {
            return Ok(());
        }
        let fam = |list: &mut Families<'a>| -> Result<(), AllocFailure> {
            if v.is_empty() {
                list.values.clear();
                return Ok(());
            }
            let name = Name::try_new(v, alloc)?;
            list.try_push(name)
        };
        match k {
            "theme" => layer.theme = if v.is_empty() { None } else { Some(theme_names(v, alloc)?) },
            "font-family" => fam(&mut self.font_family)?,
            "font-family-bold" => fam(&mut self.font_family_bold)?,
            "font-family-italic" => fam(&mut self.font_family_italic)?,
            "font-family-bold-italic" => fam(&mut self.font_family_bold_italic)?,
            "font-size" => self.font_size = v.parse().ok().filter(|s: &f32| s.is_finite() && *s > 0.0),
            "window-padding-x" => self.padding_x = pair(v),
            "window-padding-y" => self.padding_y = pair(v),
            "cursor-style-blink" => self.cursor_blink = v.parse().ok(),
            _ => {}
        }
        Ok(())
    }

    /// The colours as set for the dark or the light appearance.
    #[must_use]
    pub fn colors(&self, dark: bool) -> &Colors {
        if dark { &self.dark } else { &self.light }
    }

    /// The dark or the light appearance's theme, filled in from the built-in one where nothing set a colour.
    #[must_use]
    pub fn theme(&self, dark: bool) -> Theme {
        let c = self.colors(dark);
        let mut b = builtin();
        for (slot, color) in b.palette.iter_mut().zip(c.palette) {
            if let Some(rgb) = color {
                *slot = rgb;
            }
        }
        Theme {
            fg: c.foreground.unwrap_or(b.fg),
            bg: c.background.unwrap_or(b.bg),
            palette: b.palette,
            cursor: c.cursor_color,
            cursor_text: c.cursor_text,
            selection_bg: c.selection_background,
            selection_fg: c.selection_foreground,
        }
    }

    /// Both appearances' themes: (light, dark).
    #[must_use]
    pub fn themes(&self) -> Themes {
        Themes { light: self.theme(false), dark: self.theme(true) }
    }

    /// Every file read or looked for.
    pub fn watched(&self) -> impl Iterator<Item = &HostPath> + '_ {
        self.watched.as_slice().iter().map(|p| HostPath::from_bytes(p.as_slice()))
    }
}

/// Both appearances' themes: plain data, free to send to another thread (the daemon answers
/// colour queries from it).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Themes {
    pub light: Theme,
    pub dark: Theme,
}

impl Themes {
    /// The built-in theme in both.
    #[must_use]
    pub fn builtin() -> Themes {
        Themes { light: builtin(), dark: builtin() }
    }

    #[must_use]
    pub fn get(&self, dark: bool) -> &Theme {
        if dark { &self.dark } else { &self.light }
    }
}

/// The places Ghostty and harness read, as the driver found them in the environment.
#[derive(Clone, Copy)]
pub struct Places<'e> {
    /// `$HOME`.
    pub home: &'e [u8],
    /// `$XDG_CONFIG_HOME` when set and not empty.
    pub xdg_config_home: Option<&'e [u8]>,
    /// `$HARNESS_HOME`.
    pub harness_home: Option<&'e [u8]>,
    /// `$GHOSTTY_RESOURCES_DIR`.
    pub ghostty_resources_dir: Option<&'e [u8]>,
}

/// Where a layer comes from.
pub struct Sources<'a> {
    /// Config files, in load order (missing ones skipped).
    pub configs: OwnedVec<'a, PathBytes<'a>>,
    /// Directories a theme name is looked up in, in order.
    pub theme_dirs: OwnedVec<'a, PathBytes<'a>>,
    /// Applied last: `$HARNESS_HOME/theme`.
    pub overrides: OwnedVec<'a, PathBytes<'a>>,
    /// What `~/` in an include or a theme path stands for.
    pub home: PathBytes<'a>,
}

/// `base` joined with `rest` as std's `Path::join` does: `rest` alone when it is rooted.
pub(crate) fn join_in<'a>(base: &[u8], rest: &[u8], alloc: Alloc<'a>) -> Result<PathBytes<'a>, AllocFailure> {
    let hint = base.len().saturating_add(1).saturating_add(rest.len()).min(4096);
    let mut out = OwnedVec::try_with_capacity(hint, alloc)?;
    if rest.first() != Some(&b'/') {
        with alloc = alloc { out.values.try_extend_from_slice(base) }?;
        if !base.is_empty() && base.last() != Some(&b'/') {
            with alloc = alloc { out.values.try_extend_from_slice(b"/") }?;
        }
    }
    with alloc = alloc { out.values.try_extend_from_slice(rest) }?;
    Ok(out)
}

/// `p` as a path: `~/` from `home`, relative to `base` when there is one, else as written.
pub(crate) fn expand<'a>(p: &str, base: Option<&HostPath>, home: &[u8], alloc: Alloc<'a>) -> Result<PathBytes<'a>, AllocFailure> {
    let p = p.trim();
    if let Some(rest) = p.strip_prefix("~/") {
        return join_in(home, rest.as_bytes(), alloc);
    }
    match base {
        Some(b) if !p.starts_with('/') => join_in(b.as_bytes(), p.as_bytes(), alloc),
        Some(_) | None => join_in(b"", p.as_bytes(), alloc),
    }
}

impl<'a> Sources<'a> {
    /// Ghostty's own places on this machine, and `$HARNESS_HOME/theme`.
    pub fn standard(places: &Places<'_>, alloc: Alloc<'a>) -> Result<Sources<'a>, AllocFailure> {
        let home = places.home;
        let xdg = match places.xdg_config_home {
            Some(x) => join_in(x, b"ghostty", alloc)?,
            None => join_in(join_in(home, b".config", alloc)?.as_slice(), b"ghostty", alloc)?,
        };
        let app = join_in(home, b"Library/Application Support/com.mitchellh.ghostty", alloc)?;
        let harness = match places.harness_home {
            Some(h) => join_in(b"", h, alloc)?,
            None => join_in(home, b".harness", alloc)?,
        };
        let mut theme_dirs = OwnedVec::try_with_capacity(3, alloc)?;
        theme_dirs.try_push(join_in(xdg.as_slice(), b"themes", alloc)?)?;
        if let Some(r) = places.ghostty_resources_dir {
            theme_dirs.try_push(join_in(r, b"themes", alloc)?)?;
        }
        theme_dirs.try_push(join_in(b"", b"/Applications/Ghostty.app/Contents/Resources/ghostty/themes", alloc)?)?;
        let mut configs = OwnedVec::try_with_capacity(4, alloc)?;
        configs.try_push(join_in(xdg.as_slice(), b"config.ghostty", alloc)?)?;
        configs.try_push(join_in(xdg.as_slice(), b"config", alloc)?)?;
        configs.try_push(join_in(app.as_slice(), b"config.ghostty", alloc)?)?;
        configs.try_push(join_in(app.as_slice(), b"config", alloc)?)?;
        let mut overrides = OwnedVec::try_with_capacity(1, alloc)?;
        overrides.try_push(join_in(harness.as_slice(), b"theme", alloc)?)?;
        Ok(Sources { configs, theme_dirs, overrides, home: join_in(b"", home, alloc)? })
    }
}

/// `HARNESS_NATIVE_APPEARANCE`: the appearance forced, or the system's.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Forced {
    Light,
    Dark,
    /// Unset, or a value other than `light` or `dark`: the system's appearance.
    System,
}

impl Forced {
    /// From the variable's value.
    #[must_use]
    pub fn from_var(value: Option<&[u8]>) -> Forced {
        match value {
            Some(b"light") => Forced::Light,
            Some(b"dark") => Forced::Dark,
            Some(_) | None => Forced::System,
        }
    }
}

/// When a check is due: at most every `every_ns`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Cadence {
    pub every_ns: u64,
    last_ns: Option<u64>,
}

impl Cadence {
    /// A re-read of the config: at most every half second.
    pub const CONFIG: Cadence = Cadence { every_ns: 500_000_000, last_ns: None };
    /// The system appearance: at most every quarter second.
    pub const APPEARANCE: Cadence = Cadence { every_ns: 250_000_000, last_ns: None };

    /// Whether a check is due at `now_ns`; when it is, `now_ns` is the last check.
    pub fn due(&mut self, now_ns: u64) -> bool {
        if self.last_ns.is_some_and(|last| now_ns.saturating_sub(last) < self.every_ns) {
            return false;
        }
        self.last_ns = Some(now_ns);
        true
    }
}
