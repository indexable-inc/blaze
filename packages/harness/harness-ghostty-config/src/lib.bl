//! The user's Ghostty config, read live, so harness-native draws and harnessd answers colour queries (OSC 4/10/11)
//! the way the user's Ghostty does. A driver crate over a sans-IO core:
//!
//! - [`config`] (core): the values ([`Colors`], [`Theme`], [`Config`], [`Sources`]) and the parse of one line.
//! - [`load`] (core): [`load::Load`], the machine that asks for files and reads their bytes: Ghostty's config files
//!   (`$XDG_CONFIG_HOME/ghostty/config.ghostty`, `.../config`, then
//!   `~/Library/Application Support/com.mitchellh.ghostty/config(.ghostty)`; every one that exists, later winning, as
//!   Ghostty does), `config-file` includes (`?path` optional) after the file that names them, `theme =
//!   dark:X,light:Y` (or one name) against `$XDG_CONFIG_HOME/ghostty/themes`, then Ghostty.app's themes, and
//!   `$HARNESS_HOME/theme` (same syntax) last. Within a layer the theme's colours go down first and the layer's own
//!   colour keys over them; later lines win.
//! - [`driver`] (driver over the caller's `bstd::env::Env` grant, std's fs, threads and clock, and CoreFoundation): [`Live`] re-reads when any file it read (or
//!   looked for) changes; [`watch`] wakes a caller from a thread of its own; [`Appearance`] is the system appearance.
//!
//! Keys taken: background, foreground, palette (0..=255), cursor-color, cursor-text, selection-background,
//! selection-foreground, font-family (and -bold, -italic, -bold-italic), font-size, window-padding-x/y,
//! cursor-style-blink, theme, config-file. Everything else (custom-shader among them) is ignored.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

pub mod config;
#[cfg(unix)]
pub mod driver;
pub mod load;

use blaze_own::{Alloc, AllocFailure, DropWith, cap, replace_linear};

pub use config::{
    BUILTIN_ANSI, BUILTIN_BG, BUILTIN_FG, Cadence, Colors, Config, Forced, Places, Rgb, Sources, Theme, Themes, builtin,
    parse_rgb, xterm_256,
};
#[cfg(unix)]
pub use driver::{
    Appearance, AppearanceError, EnvError, Live, LiveError, Var, WatchError, Watched, places_from, standard_sources,
    standard_sources_from, watch, watch_from,
};

/// Keep the grant with the owner so partial loads and failed polls release every entry.
pub struct OwnedVec<'a, T> {
    alloc: Alloc<'a>,
    values: cap::Vec<T>,
}

impl<'a, T> OwnedVec<'a, T> {
    pub fn try_with_capacity(capacity: usize, alloc: Alloc<'a>) -> Result<Self, AllocFailure> {
        let values = with alloc = alloc { cap::Vec::try_with_capacity(capacity) }?;
        Ok(Self { alloc, values })
    }

    pub fn new(alloc: Alloc<'a>) -> Self {
        Self { alloc, values: cap::Vec::new() }
    }

    pub fn try_push(&mut self, value: T) -> Result<(), AllocFailure> {
        with alloc = self.alloc { self.values.try_push(value).map_err(|r| r.why) }
    }

    pub fn as_slice(&self) -> &[T] {
        self.values.as_slice()
    }
}

impl<'a> OwnedVec<'a, u8> {
    pub fn try_from_bytes(bytes: &[u8], alloc: Alloc<'a>) -> Result<Self, AllocFailure> {
        let values = with alloc = alloc { cap::Vec::try_from_slice(bytes) }?;
        Ok(Self { alloc, values })
    }
}

impl<T> Drop for OwnedVec<'_, T> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.values, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl<T: PartialEq> PartialEq for OwnedVec<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.values.as_slice() == other.values.as_slice()
    }
}

impl<T: Eq> Eq for OwnedVec<'_, T> {}

#[cfg(test)]
mod tests {
    use blaze_own::HostPath;
    use bstd::test::expect_ok;

    use super::{Alloc, BUILTIN_ANSI, Cadence, OwnedVec, Places, Sources, builtin, config, parse_rgb};
    #[cfg(unix)]
    use super::{Appearance, EnvError, Var, places_from};
    #[cfg(all(unix, not(target_os = "macos")))]
    use super::{AppearanceError, Forced};
    use crate::load::{Event, Load, Loaded, Need, Warning};

    #[test]
    fn colours_require_unsigned_hex_digits() {
        assert_eq!(parse_rgb("#aBc"), Some([0xaa, 0xbb, 0xcc]));
        assert_eq!(parse_rgb("aAbbCc"), Some([0xaa, 0xbb, 0xcc]));
        assert_eq!(parse_rgb("#+12233"), None);
        assert_eq!(parse_rgb("#é1234"), None);
    }

    /// Files by path, for the machine to read.
    struct Files<'f>(&'f [(&'f str, &'f str)]);

    impl Files<'_> {
        fn get(&self, path: &HostPath) -> Option<&[u8]> {
            let want: &[u8] = HostPath::as_bytes(path);
            self.0.iter().find(|(p, _)| str::as_bytes(p) == want).map(|(_, text)| str::as_bytes(text))
        }
    }

    fn bytes<'a>(p: &str, alloc: Alloc<'a>) -> config::PathBytes<'a> {
        expect_ok(OwnedVec::try_from_bytes(p.as_bytes(), alloc))
    }

    fn list<'a>(ps: &[&str], alloc: Alloc<'a>) -> OwnedVec<'a, config::PathBytes<'a>> {
        let mut v = OwnedVec::new(alloc);
        for p in ps {
            expect_ok(v.try_push(bytes(p, alloc)));
        }
        v
    }

    fn sources<'a>(configs: &[&str], themes: &[&str], overrides: &[&str], alloc: Alloc<'a>) -> Sources<'a> {
        Sources { configs: list(configs, alloc), theme_dirs: list(themes, alloc), overrides: list(overrides, alloc), home: bytes("/home/u", alloc) }
    }

    fn run<'a>(src: &Sources<'a>, files: &Files<'_>, alloc: Alloc<'a>) -> Loaded<'a> {
        let mut m = Load::new(src, alloc);
        loop {
            let got = match expect_ok(m.next_effect()) {
                Some(Need::Read(path)) => files.get(path),
                None => break,
            };
            expect_ok(m.step(Event::Read(got)));
        }
        expect_ok(m.finish())
    }

    #[test]
    fn includes_themes_palette_and_override() {
        let alloc = blaze_own::testing::heap().alloc();
        let files = Files(&[
            ("/d/themes/dk", "background = 1e1e1e\nforeground = d4d4d4\npalette = 1=#f38ba8\npalette = 200=010203\ncursor-color = f5e0dc\n"),
            ("/d/themes/lt", "background = f9f9f9\nforeground = 2a2c33\n"),
            (
                "/d/config",
                "# comment\nfont-family = \"Berkeley Mono\"\nfont-size = 12\ntheme = dark:dk,light:lt\nwindow-padding-x = 5\nwindow-padding-y = 3,7\nconfig-file = inc\nconfig-file = ?missing\npalette = 2=00ff00\ncursor-style-blink = false\ncustom-shader = x.glsl\n",
            ),
            // An include loads after its file: its palette 2 wins over the line after `config-file`.
            ("/d/inc", "palette = 2=112233\nfont-size = 13\n"),
            ("/d/override", "foreground = ffffff\n"),
        ]);
        let src = sources(&["/d/config"], &["/d/themes"], &["/d/override"], alloc);
        let Loaded { config: c, warnings } = run(&src, &files, alloc);
        assert!(warnings.as_slice().is_empty(), "`?missing` is optional");
        assert!(c.found);
        assert!(matches!(c.font_family.as_slice(), [family] if family.as_str() == "Berkeley Mono"));
        assert_eq!(c.font_size, Some(13.0));
        assert_eq!(c.padding_x, Some((5.0, 5.0)));
        assert_eq!(c.padding_y, Some((3.0, 7.0)));
        assert_eq!(c.cursor_blink, Some(false));
        let dark = c.theme(true);
        assert_eq!(dark.bg, [0x1e, 0x1e, 0x1e]);
        assert_eq!(dark.fg, [0xff, 0xff, 0xff], "the override wins");
        assert_eq!(dark.palette[1], [0xf3, 0x8b, 0xa8]);
        assert_eq!(dark.palette[2], [0x11, 0x22, 0x33], "config keys win over the theme; the include last");
        assert_eq!(dark.palette[200], [1, 2, 3]);
        assert_eq!(dark.palette[3], BUILTIN_ANSI[3]);
        assert_eq!(dark.palette[16], [0, 0, 0]);
        assert_eq!(dark.cursor, Some([0xf5, 0xe0, 0xdc]));
        let light = c.theme(false);
        assert_eq!(light.bg, [0xf9, 0xf9, 0xf9]);
        assert_eq!(light.palette[1], BUILTIN_ANSI[1]);
        assert_eq!(light.palette[2], [0x11, 0x22, 0x33]);
        assert!(c.watched().any(|p| p.as_bytes() == b"/d/missing"));
    }

    #[test]
    fn single_theme_and_nothing() {
        let alloc = blaze_own::testing::heap().alloc();
        let files = Files(&[("/d/themes/one", "background = #abc\n"), ("/d/config", "theme = one\n")]);
        let src = sources(&["/d/config"], &["/d/themes"], &[], alloc);
        let c = run(&src, &files, alloc).config;
        assert_eq!(c.theme(true).bg, [0xaa, 0xbb, 0xcc]);
        assert_eq!(c.theme(false).bg, [0xaa, 0xbb, 0xcc]);
        let none = run(&sources(&["/d/nope"], &[], &[], alloc), &files, alloc).config;
        assert!(!none.found);
        assert!(none.theme(false) == builtin());
    }

    #[test]
    fn a_missing_include_and_theme_are_warned_not_dropped() {
        let alloc = blaze_own::testing::heap().alloc();
        let files = Files(&[("/d/config", "config-file = gone\ntheme = nowhere\n")]);
        let src = sources(&["/d/config"], &["/d/themes"], &[], alloc);
        let warnings = run(&src, &files, alloc).warnings;
        assert!(matches!(warnings.as_slice().first(), Some(Warning::MissingInclude { path, .. }) if path.as_slice() == b"/d/gone"));
        assert!(matches!(warnings.as_slice().get(1), Some(Warning::ThemeNotFound { name }) if name.as_str() == "nowhere"));
        assert_eq!(warnings.as_slice().len(), 3, "the dark and the light half each looked: {}", warnings.as_slice().len());
    }

    #[test]
    fn standard_places_follow_the_environment() {
        let alloc = blaze_own::testing::heap().alloc();
        let places = Places { home: b"/Users/u", xdg_config_home: None, harness_home: Some(b"/h"), ghostty_resources_dir: None };
        let s = expect_ok(Sources::standard(&places, alloc));
        assert!(s.configs.as_slice().first().is_some_and(|path| path.as_slice() == b"/Users/u/.config/ghostty/config.ghostty"));
        assert!(s.configs.as_slice().get(3).is_some_and(|path| path.as_slice() == b"/Users/u/Library/Application Support/com.mitchellh.ghostty/config"));
        assert!(s.overrides.as_slice().first().is_some_and(|path| path.as_slice() == b"/h/theme"));
        assert_eq!(s.theme_dirs.as_slice().len(), 2);
    }

    /// The places come from the `Env` grant handed in: an empty `$XDG_CONFIG_HOME` is unset, a
    /// missing `$HOME` is [`EnvError::NoHome`], and a grant narrowed away from a variable is
    /// [`EnvError::NotAllowed`] naming it, never read as unset.
    #[cfg(unix)]
    #[test]
    fn places_follow_the_env_grant() {
        use bstd::env::{Env, EnvVar, Vars};

        const HOME: EnvVar<'static> = EnvVar::new("HOME");
        let shared = blaze_own::testing::heap().shared();
        let env = Env::from_vars(Vars::from_pairs_in(&[("HOME", "/Users/u"), ("XDG_CONFIG_HOME", ""), ("HARNESS_HOME", "/h")], shared));
        let places = expect_ok(places_from(&env));
        assert!(places.home == b"/Users/u");
        assert!(places.xdg_config_home.is_none(), "an empty $XDG_CONFIG_HOME is unset");
        assert!(places.harness_home == Some(&b"/h"[..]));
        assert!(places.ghostty_resources_dir.is_none());
        let homeless = Env::from_vars(Vars::from_pairs_in(&[("HARNESS_HOME", "/h")], shared));
        assert!(matches!(places_from(&homeless), Err(EnvError::NoHome)));
        let narrowed = env.only(&[HOME.to_var_name()]);
        assert!(matches!(places_from(&narrowed), Err(EnvError::NotAllowed { var: Var::XdgConfigHome })));
        let dark = Env::from_vars(Vars::from_pairs_in(&[("HARNESS_NATIVE_APPEARANCE", "dark")], shared));
        let mut appearance = expect_ok(Appearance::from_grant(&dark));
        assert_eq!(appearance.dark(0).ok(), Some(true));
    }

    #[test]
    fn cadence_waits_its_interval() {
        let mut c = Cadence::CONFIG;
        assert!(c.due(0));
        assert!(!c.due(499_999_999));
        assert!(c.due(500_000_000));
    }

    #[cfg(all(unix, not(target_os = "macos")))]
    #[test]
    fn unsupported_appearance_stays_an_error_between_polls() {
        let mut appearance = Appearance::new(Forced::System);
        for now in [0, 1, Cadence::APPEARANCE.every_ns] {
            assert!(matches!(appearance.dark(now), Err(AppearanceError::Unsupported)));
        }
        assert!(matches!(Appearance::new(Forced::Light).dark(0), Ok(false)));
        assert!(matches!(Appearance::new(Forced::Dark).dark(0), Ok(true)));
    }
}
