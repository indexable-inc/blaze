//! First-class, user-modifiable terminal themes (`#![no_std]`, zero alloc, sans-IO).
//!
//! One shared theme home (Rule 30) used by both [`crate::split_pane`] (the live `blaze run`
//! JIT execution dock) and future full-screen monitors (`blaze top`).
//!
//! - **Built-in presets ([`ThemePreset`]):**
//!   - [`Theme::GRUVBOX`] (default): Gruvbox Material warm sunset (`#a9b665` → `#d8a657` →
//!     `#e78a4e` → `#ea6962`, hairline `#7c6f64`, cream `#d4be98`, track `#3c3836`, warm teal
//!     accent `#7daea3`).
//!   - [`Theme::TOKYO`]: Tokyo Night.
//!   - [`Theme::CATPPUCCIN`]: Catppuccin Mocha.
//!   - [`Theme::NORD`]: Nord.
//!   - [`Theme::MONO`]: Monochrome (bold/dim only, zero hue escapes).
//! - **User customization:** Select a preset via `BLAZE_THEME=<name>` or override individual
//!   hex colors (`key = "#rrggbb"`) in `~/.config/blaze/theme.toml` via [`Theme::apply_toml`].
//! - **Graceful color depth:** Emits 24-bit truecolor (`\x1b[38;2;R;G;Bm`) when
//!   [`Depth::True`], perceptual nearest xterm-256 (`\x1b[38;5;Nm`) when [`Depth::Ansi256`],
//!   semantic palette tokens when [`Depth::Ansi16`] or [`Ground::Light`], and zero escapes
//!   when [`Depth::None`].

use core::fmt;

use blaze_report::{
    palette::{Depth, Ground, Token},
    terminal::Terminal,
};

/// 24-bit sRGB color.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rgb {
    pub r: u8,
    pub g: u8,
    pub b: u8,
}

impl Rgb {
    /// Constructs an [`Rgb`] color from 8-bit channels.
    pub const fn new(r: u8, g: u8, b: u8) -> Rgb {
        Rgb { r, g, b }
    }

    /// Parses `"#rrggbb"` or `"rrggbb"` (case-insensitive ASCII hex) into an [`Rgb`].
    pub const fn from_hex(s: &str) -> Option<Rgb> {
        let bytes = s.as_bytes();
        let hex = match bytes {
            [b'#', rest @ ..] => rest,
            _ => bytes,
        };
        if hex.len() != 6 {
            return None;
        }
        let Some(r) = hex_byte(hex[0], hex[1]) else {
            return None;
        };
        let Some(g) = hex_byte(hex[2], hex[3]) else {
            return None;
        };
        let Some(b) = hex_byte(hex[4], hex[5]) else {
            return None;
        };
        Some(Rgb { r, g, b })
    }

    /// Integer rounded linear interpolation from `self` (`num = 0`) to `other` (`num = den`).
    pub const fn lerp(self, other: Rgb, num: u16, den: u16) -> Rgb {
        if den == 0 || num == 0 {
            return self;
        }
        if num >= den {
            return other;
        }
        Rgb {
            r: lerp_channel(self.r, other.r, num, den),
            g: lerp_channel(self.g, other.g, num, den),
            b: lerp_channel(self.b, other.b, num, den),
        }
    }

    /// Nearest xterm-256 palette index (16..=255) by squared RGB distance across the 6×6×6 cube
    /// and 24-step grayscale ramp. Pure `const fn`, zero lookup tables.
    pub const fn to_ansi256(self) -> u8 {
        const CUBE: [u8; 6] = [0, 95, 135, 175, 215, 255];

        let ri = nearest_cube_idx(self.r);
        let gi = nearest_cube_idx(self.g);
        let bi = nearest_cube_idx(self.b);
        let cube_rgb = Rgb::new(CUBE[ri], CUBE[gi], CUBE[bi]);
        let cube_idx = 16 + ri.to_le_bytes()[0] * 36 + gi.to_le_bytes()[0] * 6 + bi.to_le_bytes()[0];
        let cube_dist = dist_sq(self, cube_rgb);

        // Grayscale ramp: indices 232..=255 represent gray levels 8, 18, ..., 238.
        let avg = (widen_channel(self.r) + widen_channel(self.g) + widen_channel(self.b) + 1) / 3;
        let gray_step = if avg < 8 {
            0
        } else if avg > 238 {
            23
        } else {
            (avg - 8 + 5) / 10
        };
        let gray_step = if gray_step > 23 { 23 } else { gray_step.to_le_bytes()[0] };
        let gray_val = 8 + gray_step * 10;
        let gray_rgb = Rgb::new(gray_val, gray_val, gray_val);
        let gray_idx = 232 + gray_step;
        let gray_dist = dist_sq(self, gray_rgb);

        if gray_dist < cube_dist { gray_idx } else { cube_idx }
    }
}

const fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

const fn hex_byte(hi: u8, lo: u8) -> Option<u8> {
    let (Some(h), Some(l)) = (hex_nibble(hi), hex_nibble(lo)) else {
        return None;
    };
    Some((h << 4) | l)
}

const fn widen_channel(channel: u8) -> u16 {
    u16::from_le_bytes([channel, 0])
}

const fn signed_channel(channel: u8) -> i32 {
    crate::u16_to_u32(widen_channel(channel)).cast_signed()
}

const fn lerp_channel(a: u8, b: u8, num: u16, den: u16) -> u8 {
    let a = signed_channel(a);
    let b = signed_channel(b);
    let n = crate::u16_to_u32(num).cast_signed();
    let d = crate::u16_to_u32(den).cast_signed();
    let diff = b - a;
    let delta = if diff >= 0 {
        (diff * n + d / 2) / d
    } else {
        -((-diff * n + d / 2) / d)
    };
    let out = a + delta;
    if out < 0 {
        0
    } else if out > 255 {
        255
    } else {
        out.to_le_bytes()[0]
    }
}

const fn nearest_cube_idx(c: u8) -> usize {
    if c < 48 {
        0
    } else if c < 115 {
        1
    } else {
        let idx = (crate::u16_to_usize(widen_channel(c)) - 35) / 40;
        if idx > 5 { 5 } else { idx }
    }
}

const fn dist_sq(a: Rgb, b: Rgb) -> u32 {
    let dr = signed_channel(a.r) - signed_channel(b.r);
    let dg = signed_channel(a.g) - signed_channel(b.g);
    let db = signed_channel(a.b) - signed_channel(b.b);
    (dr * dr + dg * dg + db * db).cast_unsigned()
}

/// Built-in named theme presets selectable via `BLAZE_THEME=<name>` or `preset = "..."` in
/// `~/.config/blaze/theme.toml`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum ThemePreset {
    /// Gruvbox Material warm sunset (default).
    #[default]
    Gruvbox,
    /// Tokyo Night.
    Tokyo,
    /// Catppuccin Mocha.
    Catppuccin,
    /// Nord.
    Nord,
    /// Monochrome (bold/dim only, zero hue escapes).
    Mono,
}

impl ThemePreset {
    /// All built-in presets in canonical order.
    pub const ALL: [ThemePreset; 5] = [
        ThemePreset::Gruvbox,
        ThemePreset::Tokyo,
        ThemePreset::Catppuccin,
        ThemePreset::Nord,
        ThemePreset::Mono,
    ];

    /// Canonical lowercase name accepted by `BLAZE_THEME` and `theme.toml`.
    pub const fn name(self) -> &'static str {
        match self {
            ThemePreset::Gruvbox => "gruvbox",
            ThemePreset::Tokyo => "tokyo",
            ThemePreset::Catppuccin => "catppuccin",
            ThemePreset::Nord => "nord",
            ThemePreset::Mono => "mono",
        }
    }

    /// Parses a canonical preset name (`"gruvbox"`, `"tokyo"`, `"catppuccin"`, `"nord"`, `"mono"`,
    /// ASCII case-insensitive).
    pub fn parse(name: &str) -> Option<ThemePreset> {
        let trimmed = name.trim();
        if trimmed.eq_ignore_ascii_case("gruvbox") {
            Some(ThemePreset::Gruvbox)
        } else if trimmed.eq_ignore_ascii_case("tokyo") {
            Some(ThemePreset::Tokyo)
        } else if trimmed.eq_ignore_ascii_case("catppuccin") {
            Some(ThemePreset::Catppuccin)
        } else if trimmed.eq_ignore_ascii_case("nord") {
            Some(ThemePreset::Nord)
        } else if trimmed.eq_ignore_ascii_case("mono") {
            Some(ThemePreset::Mono)
        } else {
            None
        }
    }

    /// Returns the full [`Theme`] palette for this preset.
    pub const fn theme(self) -> Theme {
        match self {
            ThemePreset::Gruvbox => Theme::GRUVBOX,
            ThemePreset::Tokyo => Theme::TOKYO,
            ThemePreset::Catppuccin => Theme::CATPPUCCIN,
            ThemePreset::Nord => Theme::NORD,
            ThemePreset::Mono => Theme::MONO,
        }
    }

    /// Advances to the next built-in preset in canonical cyclic order (for live `t` cycling in
    /// `blaze top`).
    pub const fn next(self) -> ThemePreset {
        match self {
            ThemePreset::Gruvbox => ThemePreset::Tokyo,
            ThemePreset::Tokyo => ThemePreset::Catppuccin,
            ThemePreset::Catppuccin => ThemePreset::Nord,
            ThemePreset::Nord => ThemePreset::Mono,
            ThemePreset::Mono => ThemePreset::Gruvbox,
        }
    }
}

/// Complete live HUD & monitor color theme shared by [`crate::split_pane`] and `blaze top`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Theme {
    /// Idle cell / unfilled bar track (`#3c3836` in Gruvbox).
    pub track: Rgb,
    /// Hairline borders and muted separators (`#7c6f64` in Gruvbox).
    pub border: Rgb,
    /// Primary text, values, and symbol labels (`#d4be98` in Gruvbox).
    pub text: Rgb,
    /// Secondary dim labels (`#928374` in Gruvbox).
    pub muted: Rgb,
    /// Primary accent (`blaze jit`, `[jit]` badge; `#7daea3` warm teal in Gruvbox).
    pub accent: Rgb,
    /// Secondary accent (`[opt]` badge; `#d8a657` warm gold in Gruvbox).
    pub accent_alt: Rgb,
    /// Live running/ok status accent (`#a9b665` warm olive-sage in Gruvbox).
    pub ok: Rgb,
    /// Thermal gradient stop 1 — low load (`1–33%`, `#a9b665` in Gruvbox).
    pub thermal_low: Rgb,
    /// Thermal gradient stop 2 — mid load (`34–66%`, `#d8a657` in Gruvbox).
    pub thermal_mid: Rgb,
    /// Thermal gradient stop 3 — warm-high load (`67–85%`, `#e78a4e` in Gruvbox).
    pub thermal_high: Rgb,
    /// Thermal gradient stop 4 — peak load (`86–100%`, `#ea6962` in Gruvbox).
    pub thermal_peak: Rgb,
    /// Monochrome mode: uses terminal bold/dim attributes with zero RGB/256 color codes.
    pub mono: bool,
}

impl Theme {
    /// Default theme: Gruvbox Material warm sunset.
    pub const GRUVBOX: Theme = Theme {
        track: Rgb::new(0x3c, 0x38, 0x36),
        border: Rgb::new(0x7c, 0x6f, 0x64),
        text: Rgb::new(0xd4, 0xbe, 0x98),
        muted: Rgb::new(0x92, 0x83, 0x74),
        accent: Rgb::new(0x7d, 0xae, 0xa3),
        accent_alt: Rgb::new(0xd8, 0xa6, 0x57),
        ok: Rgb::new(0xa9, 0xb6, 0x65),
        thermal_low: Rgb::new(0xa9, 0xb6, 0x65),
        thermal_mid: Rgb::new(0xd8, 0xa6, 0x57),
        thermal_high: Rgb::new(0xe7, 0x8a, 0x4e),
        thermal_peak: Rgb::new(0xea, 0x69, 0x62),
        mono: false,
    };

    /// Tokyo Night theme.
    pub const TOKYO: Theme = Theme {
        track: Rgb::new(0x29, 0x2e, 0x42),
        border: Rgb::new(0x56, 0x5f, 0x89),
        text: Rgb::new(0xc0, 0xca, 0xf5),
        muted: Rgb::new(0x73, 0x7a, 0xa2),
        accent: Rgb::new(0x7a, 0xa2, 0xf7),
        accent_alt: Rgb::new(0xbb, 0x9a, 0xf7),
        ok: Rgb::new(0x9e, 0xce, 0x6a),
        thermal_low: Rgb::new(0x9e, 0xce, 0x6a),
        thermal_mid: Rgb::new(0xe0, 0xaf, 0x68),
        thermal_high: Rgb::new(0xff, 0x9e, 0x64),
        thermal_peak: Rgb::new(0xf7, 0x76, 0x8e),
        mono: false,
    };

    /// Catppuccin Mocha theme.
    pub const CATPPUCCIN: Theme = Theme {
        track: Rgb::new(0x31, 0x32, 0x44),
        border: Rgb::new(0x6c, 0x70, 0x86),
        text: Rgb::new(0xcd, 0xd6, 0xf4),
        muted: Rgb::new(0x93, 0x99, 0xb2),
        accent: Rgb::new(0x89, 0xdc, 0xeb),
        accent_alt: Rgb::new(0xcb, 0xa6, 0xf7),
        ok: Rgb::new(0xa6, 0xe3, 0xa1),
        thermal_low: Rgb::new(0xa6, 0xe3, 0xa1),
        thermal_mid: Rgb::new(0xf9, 0xe2, 0xaf),
        thermal_high: Rgb::new(0xfa, 0xb3, 0x87),
        thermal_peak: Rgb::new(0xf3, 0x8b, 0xa8),
        mono: false,
    };

    /// Nord theme.
    pub const NORD: Theme = Theme {
        track: Rgb::new(0x3b, 0x42, 0x52),
        border: Rgb::new(0x61, 0x6e, 0x88),
        text: Rgb::new(0xd8, 0xde, 0xe9),
        muted: Rgb::new(0x81, 0xa1, 0xc1),
        accent: Rgb::new(0x88, 0xc0, 0xd0),
        accent_alt: Rgb::new(0xeb, 0xcb, 0x8b),
        ok: Rgb::new(0xa3, 0xbe, 0x8c),
        thermal_low: Rgb::new(0xa3, 0xbe, 0x8c),
        thermal_mid: Rgb::new(0xeb, 0xcb, 0x8b),
        thermal_high: Rgb::new(0xd0, 0x87, 0x70),
        thermal_peak: Rgb::new(0xbf, 0x61, 0x6a),
        mono: false,
    };

    /// Monochrome theme (no RGB/256 color codes; relies on bold/dim styling only).
    pub const MONO: Theme = Theme {
        track: Rgb::new(0x44, 0x44, 0x44),
        border: Rgb::new(0x77, 0x77, 0x77),
        text: Rgb::new(0xe0, 0xe0, 0xe0),
        muted: Rgb::new(0x99, 0x99, 0x99),
        accent: Rgb::new(0xff, 0xff, 0xff),
        accent_alt: Rgb::new(0xcc, 0xcc, 0xcc),
        ok: Rgb::new(0xd0, 0xd0, 0xd0),
        thermal_low: Rgb::new(0x99, 0x99, 0x99),
        thermal_mid: Rgb::new(0xbb, 0xbb, 0xbb),
        thermal_high: Rgb::new(0xdd, 0xdd, 0xdd),
        thermal_peak: Rgb::new(0xff, 0xff, 0xff),
        mono: true,
    };

    /// Smoothly interpolates the 4-stop thermal gradient for a `0..=100` utilization value:
    /// - `0%`: [`Self::track`]
    /// - `1%` → `45%`: [`Self::thermal_low`] → [`Self::thermal_mid`]
    /// - `45%` → `75%`: [`Self::thermal_mid`] → [`Self::thermal_high`]
    /// - `75%` → `100%`: [`Self::thermal_high`] → [`Self::thermal_peak`]
    pub const fn thermal_color(self, pct: u8) -> Rgb {
        if pct == 0 {
            return self.track;
        }
        let clamped = widen_channel(if pct > 100 { 100 } else { pct });
        if clamped <= 45 {
            self.thermal_low.lerp(self.thermal_mid, clamped - 1, 44)
        } else if clamped <= 75 {
            self.thermal_mid.lerp(self.thermal_high, clamped - 45, 30)
        } else {
            self.thermal_high.lerp(self.thermal_peak, clamped - 75, 25)
        }
    }

    /// Semantic fallback [`Token`] for `pct` on 16-color / light-background terminals.
    pub const fn thermal_token(pct: u8) -> Token {
        if pct == 0 {
            Token::Dim
        } else if pct <= 33 {
            Token::Success
        } else if pct <= 85 {
            Token::Warning
        } else {
            Token::Failure
        }
    }

    /// Resolves a theme from `BLAZE_THEME` environment lookup (defaults to [`Theme::GRUVBOX`]).
    ///
    /// Returns `Err(ThemeParseError)` if `BLAZE_THEME` is set to an unknown preset name.
    pub fn from_env<S: AsRef<str>>(var: impl Fn(&str) -> Option<S>) -> Result<Theme, ThemeParseError> {
        let Some(raw) = var("BLAZE_THEME") else {
            return Ok(Theme::GRUVBOX);
        };
        let name = raw.as_ref().trim();
        if name.is_empty() {
            return Ok(Theme::GRUVBOX);
        }
        ThemePreset::parse(name)
            .map(ThemePreset::theme)
            .ok_or(ThemeParseError { line: 1, kind: ThemeParseErrorKind::UnknownPreset })
    }

    /// Resolves a [`Theme`] and its active [`ThemePreset`] in canonical precedence order:
    /// 1. Starts from [`Theme::GRUVBOX`] (`ThemePreset::Gruvbox`).
    /// 2. Applies optional `toml_config` (contents of `~/.config/blaze/theme.toml`).
    /// 3. Applies optional `env_theme` (`BLAZE_THEME`) when non-empty.
    /// 4. Applies optional `cli_override` (`--theme <name>`) when non-empty.
    ///
    /// Pure sans-IO (`#![no_std]`, zero alloc): callers read the optional config file and env var
    /// at the edge and pass them in.
    pub fn load(
        toml_config: Option<&str>,
        env_theme: Option<&str>,
        cli_override: Option<&str>,
    ) -> Result<(Theme, ThemePreset), ThemeParseError> {
        let mut theme = Theme::GRUVBOX;
        let mut preset = ThemePreset::Gruvbox;

        if let Some(src) = toml_config {
            if let Some(parsed_preset) = extract_toml_preset(src)? {
                preset = parsed_preset;
            }
            theme.apply_toml(src)?;
        }

        if let Some(raw_env) = env_theme {
            let trimmed = raw_env.trim();
            if !trimmed.is_empty() {
                let parsed = ThemePreset::parse(trimmed)
                    .ok_or(ThemeParseError { line: 1, kind: ThemeParseErrorKind::UnknownPreset })?;
                preset = parsed;
                theme = parsed.theme();
            }
        }

        if let Some(raw_cli) = cli_override {
            let trimmed = raw_cli.trim();
            if !trimmed.is_empty() {
                let parsed = ThemePreset::parse(trimmed)
                    .ok_or(ThemeParseError { line: 1, kind: ThemeParseErrorKind::UnknownPreset })?;
                preset = parsed;
                theme = parsed.theme();
            }
        }

        Ok((theme, preset))
    }

    /// Applies simple TOML theme overrides (`preset = "gruvbox"` and `key = "#rrggbb"`).
    ///
    /// Resolves any `preset` entry before applying individual color overrides so field order does
    /// not matter, and updates `self` atomically only when the whole document parses cleanly.
    /// Accepts comments (`# ...`) and optional `[theme]` / `[hud]` section headers. Returns a
    /// typed [`ThemeParseError`] naming the 1-based line on malformed lines, unknown keys,
    /// unknown presets, or invalid hex colors.
    pub fn apply_toml(&mut self, src: &str) -> Result<(), ThemeParseError> {
        let mut next = *self;

        // Pass 1: validate syntax and resolve any canonical `preset` setting first.
        for (idx, raw_line) in src.lines().enumerate() {
            let line_no = idx + 1;
            let stripped = strip_toml_comment(raw_line).trim();
            if stripped.is_empty() || (stripped.starts_with('[') && stripped.ends_with(']')) {
                continue;
            }
            let Some((raw_key, raw_val)) = stripped.split_once('=') else {
                return Err(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::ExpectedEquals });
            };
            let key = raw_key.trim();
            let val = unquote_toml_str(raw_val.trim())
                .ok_or(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::InvalidValue })?;

            if key == "preset" {
                let preset = ThemePreset::parse(val)
                    .ok_or(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::UnknownPreset })?;
                next = preset.theme();
            }
        }

        // Pass 2: apply canonical color overrides on top of the resolved base preset.
        for (idx, raw_line) in src.lines().enumerate() {
            let line_no = idx + 1;
            let stripped = strip_toml_comment(raw_line).trim();
            if stripped.is_empty() || (stripped.starts_with('[') && stripped.ends_with(']')) {
                continue;
            }
            let Some((raw_key, raw_val)) = stripped.split_once('=') else {
                return Err(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::ExpectedEquals });
            };
            let key = raw_key.trim();
            if key == "preset" {
                continue;
            }
            let val = unquote_toml_str(raw_val.trim())
                .ok_or(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::InvalidValue })?;
            let rgb = Rgb::from_hex(val)
                .ok_or(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::InvalidHex })?;
            match key {
                "track" => next.track = rgb,
                "border" => next.border = rgb,
                "text" => next.text = rgb,
                "muted" => next.muted = rgb,
                "accent" => next.accent = rgb,
                "accent_alt" => next.accent_alt = rgb,
                "ok" => next.ok = rgb,
                "thermal_low" => next.thermal_low = rgb,
                "thermal_mid" => next.thermal_mid = rgb,
                "thermal_high" => next.thermal_high = rgb,
                "thermal_peak" => next.thermal_peak = rgb,
                _ => {
                    return Err(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::UnknownKey });
                }
            }
            next.mono = false;
        }

        *self = next;
        Ok(())
    }

    /// Emits foreground SGR for `rgb` respecting `terminal`'s color depth, light/dark ground, and
    /// monochrome mode. Returns `true` if a non-empty SGR sequence was emitted (requiring a
    /// subsequent `\x1b[0m` reset).
    pub fn write_fg(
        self,
        out: &mut dyn fmt::Write,
        terminal: &Terminal,
        rgb: Rgb,
        fallback: Token,
        bold: bool,
    ) -> Result<bool, fmt::Error> {
        let depth = terminal.depth();
        if depth == Depth::None {
            return Ok(false);
        }
        if self.mono {
            return match fallback {
                Token::Dim => {
                    out.write_str("\x1b[2m")?;
                    Ok(true)
                }
                _ if bold => {
                    out.write_str("\x1b[1m")?;
                    Ok(true)
                }
                _ => Ok(false),
            };
        }
        if terminal.ground == Ground::Light || depth == Depth::Ansi16 {
            let sgr = terminal.sgr(fallback);
            if sgr.is_empty() {
                return Ok(false);
            }
            if bold && !sgr.starts_with("1;") && sgr != "1" {
                write!(out, "\x1b[1;{sgr}m")?;
            } else {
                write!(out, "\x1b[{sgr}m")?;
            }
            return Ok(true);
        }
        match depth {
            Depth::True => {
                if bold {
                    write!(out, "\x1b[1;38;2;{};{};{}m", rgb.r, rgb.g, rgb.b)?;
                } else {
                    write!(out, "\x1b[38;2;{};{};{}m", rgb.r, rgb.g, rgb.b)?;
                }
                Ok(true)
            }
            Depth::Ansi256 => {
                let idx = rgb.to_ansi256();
                if bold {
                    write!(out, "\x1b[1;38;5;{idx}m")?;
                } else {
                    write!(out, "\x1b[38;5;{idx}m")?;
                }
                Ok(true)
            }
            Depth::Ansi16 | Depth::None => Ok(false),
        }
    }

    /// Writes `text` painted with `rgb` (or `fallback` on 16-color / light terminals), closing
    /// with `\x1b[0m` whenever SGR was emitted.
    pub fn write_styled(
        self,
        out: &mut dyn fmt::Write,
        terminal: &Terminal,
        rgb: Rgb,
        fallback: Token,
        bold: bool,
        text: &str,
    ) -> fmt::Result {
        if text.is_empty() {
            return Ok(());
        }
        let styled = self.write_fg(out, terminal, rgb, fallback, bold)?;
        out.write_str(text)?;
        if styled {
            out.write_str("\x1b[0m")?;
        }
        Ok(())
    }

    /// Emits a selected-row highlight prefix (subtle `track` background + bold foreground on
    /// 256/truecolor dark terminals, reverse video `\x1b[7m` on mono/16-color/light terminals,
    /// and nothing on `Depth::None`). Returns `true` if SGR was emitted.
    pub fn write_selected_start(
        self,
        out: &mut dyn fmt::Write,
        terminal: &Terminal,
    ) -> Result<bool, fmt::Error> {
        let depth = terminal.depth();
        if depth == Depth::None {
            return Ok(false);
        }
        if self.mono || terminal.ground == Ground::Light || depth == Depth::Ansi16 {
            out.write_str("\x1b[7m")?;
            return Ok(true);
        }
        match depth {
            Depth::True => {
                write!(
                    out,
                    "\x1b[1;48;2;{};{};{};38;2;{};{};{}m",
                    self.track.r, self.track.g, self.track.b, self.text.r, self.text.g, self.text.b
                )?;
                Ok(true)
            }
            Depth::Ansi256 => {
                let bg = self.track.to_ansi256();
                let fg = self.text.to_ansi256();
                write!(out, "\x1b[1;48;5;{bg};38;5;{fg}m")?;
                Ok(true)
            }
            Depth::Ansi16 | Depth::None => Ok(false),
        }
    }
}

fn extract_toml_preset(src: &str) -> Result<Option<ThemePreset>, ThemeParseError> {
    let mut found = None;
    for (idx, raw_line) in src.lines().enumerate() {
        let line_no = idx + 1;
        let stripped = strip_toml_comment(raw_line).trim();
        if stripped.is_empty() || (stripped.starts_with('[') && stripped.ends_with(']')) {
            continue;
        }
        let Some((raw_key, raw_val)) = stripped.split_once('=') else {
            return Err(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::ExpectedEquals });
        };
        if raw_key.trim() == "preset" {
            let val = unquote_toml_str(raw_val.trim())
                .ok_or(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::InvalidValue })?;
            let preset = ThemePreset::parse(val)
                .ok_or(ThemeParseError { line: line_no, kind: ThemeParseErrorKind::UnknownPreset })?;
            found = Some(preset);
        }
    }
    Ok(found)
}

impl Default for Theme {
    fn default() -> Theme {
        Theme::GRUVBOX
    }
}

/// Reason [`Theme::apply_toml`] or [`Theme::from_env`] rejected a theme specification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ThemeParseErrorKind {
    ExpectedEquals,
    InvalidValue,
    UnknownPreset,
    InvalidHex,
    UnknownKey,
}

/// Typed theme parse error naming the 1-based line number and failure kind (Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ThemeParseError {
    pub line: usize,
    pub kind: ThemeParseErrorKind,
}

impl fmt::Display for ThemeParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self.kind {
            ThemeParseErrorKind::ExpectedEquals => "expected `key = value`",
            ThemeParseErrorKind::InvalidValue => "invalid quoted string value",
            ThemeParseErrorKind::UnknownPreset => "unknown theme preset (expected gruvbox, tokyo, catppuccin, nord, or mono)",
            ThemeParseErrorKind::InvalidHex => "invalid hex color (expected `#rrggbb`)",
            ThemeParseErrorKind::UnknownKey => "unknown theme color key",
        };
        write!(f, "theme.toml line {}: {msg}", self.line)
    }
}

/// Strips a trailing `# ...` TOML comment while ignoring `#` characters inside `"..."` or `'...'`.
fn strip_toml_comment(line: &str) -> &str {
    let mut quote: Option<u8> = None;
    for (idx, b) in line.bytes().enumerate() {
        match quote {
            Some(q) if b == q => quote = None,
            Some(_) => {}
            None if b == b'"' || b == b'\'' => quote = Some(b),
            None if b == b'#' => return &line[..idx],
            None => {}
        }
    }
    line
}

fn unquote_toml_str(s: &str) -> Option<&str> {
    let bytes = s.as_bytes();
    if bytes.len() >= 2 && ((bytes[0] == b'"' && bytes[bytes.len() - 1] == b'"') || (bytes[0] == b'\'' && bytes[bytes.len() - 1] == b'\'')) {
        Some(&s[1..s.len() - 1])
    } else if !s.is_empty() && !s.contains('"') && !s.contains('\'') {
        Some(s)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::run_line::LineBuf;
    use blaze_report::Caps as ReportCaps;

    fn term(depth: Depth, ground: Ground) -> Terminal {
        Terminal {
            caps: ReportCaps { color: depth != Depth::None, links: false, width: Some(120) },
            progress: false,
            tmux: false,
            colors: depth,
            ground,
            ..Terminal::PIPE
        }
    }

    #[test]
    fn gruvbox_default_matches_exact_sunset_stops_and_interpolates_smoothly() {
        let t = Theme::default();
        assert_eq!(t, Theme::GRUVBOX);
        assert_eq!(t.track, Rgb::new(60, 56, 54));
        assert_eq!(t.border, Rgb::new(124, 111, 100));
        assert_eq!(t.text, Rgb::new(212, 190, 152));
        assert_eq!(t.thermal_color(0), Rgb::new(60, 56, 54));
        assert_eq!(t.thermal_color(1), Rgb::new(169, 182, 101));
        assert_eq!(t.thermal_color(45), Rgb::new(216, 166, 87));
        assert_eq!(t.thermal_color(75), Rgb::new(231, 138, 78));
        assert_eq!(t.thermal_color(100), Rgb::new(234, 105, 98));

        // Red channel increases monotonically from 1% -> 100% across the warm sunset ramp.
        let mut prev_r = t.thermal_color(1).r;
        for pct in 2..=100u8 {
            let cur_r = t.thermal_color(pct).r;
            assert!(cur_r >= prev_r, "red channel dipped at {pct}%: {prev_r} -> {cur_r}");
            prev_r = cur_r;
        }
    }

    #[test]
    fn hex_parsing_presets_and_toml_overrides_work() {
        assert_eq!(Rgb::from_hex("#a9b665"), Some(Rgb::new(169, 182, 101)));
        assert_eq!(Rgb::from_hex("EA6962"), Some(Rgb::new(234, 105, 98)));
        assert_eq!(Rgb::from_hex("#12345"), None);
        assert_eq!(Rgb::from_hex("#zzzzzz"), None);

        for preset in ThemePreset::ALL {
            assert_eq!(ThemePreset::parse(preset.name()), Some(preset));
        }
        assert_eq!(ThemePreset::parse("TOKYO"), Some(ThemePreset::Tokyo));
        assert_eq!(ThemePreset::parse("gruvbox-material"), None);
        assert_eq!(ThemePreset::parse("tokyonight"), None);
        assert_eq!(ThemePreset::parse("unknown"), None);

        let mut theme = Theme::GRUVBOX;
        theme
            .apply_toml(
                r##"
                # User overrides (order-independent relative to `preset`)
                [theme]
                accent = "#7daea3" # inline comment after hex string
                preset = "nord"
                thermal_peak = "#ff5555"
                "##,
            )
            .expect("valid toml");
        assert_eq!(theme.border, Theme::NORD.border);
        assert_eq!(theme.accent, Rgb::new(0x7d, 0xae, 0xa3));
        assert_eq!(theme.thermal_peak, Rgb::new(0xff, 0x55, 0x55));

        let err = theme.apply_toml("bad_key = \"#112233\"").unwrap_err();
        assert_eq!(err.line, 1);
        assert_eq!(err.kind, ThemeParseErrorKind::UnknownKey);

        let err2 = theme.apply_toml("accent = \"#gggggg\"").unwrap_err();
        assert_eq!(err2.kind, ThemeParseErrorKind::InvalidHex);
    }

    #[test]
    fn color_depths_emit_truecolor_ansi256_mono_and_plain_cleanly() {
        let mut buf = LineBuf::<128>::new();
        Theme::GRUVBOX
            .write_styled(&mut buf, &term(Depth::True, Ground::Dark), Theme::GRUVBOX.thermal_peak, Token::Failure, false, "█")
            .unwrap();
        assert_eq!(buf.as_str(), "\x1b[38;2;234;105;98m█\x1b[0m");

        let mut buf256 = LineBuf::<128>::new();
        Theme::GRUVBOX
            .write_styled(&mut buf256, &term(Depth::Ansi256, Ground::Dark), Theme::GRUVBOX.thermal_peak, Token::Failure, false, "█")
            .unwrap();
        assert!(buf256.as_str().starts_with("\x1b[38;5;"));
        assert!(buf256.as_str().ends_with("m█\x1b[0m"));

        let mut buf_plain = LineBuf::<128>::new();
        Theme::GRUVBOX
            .write_styled(&mut buf_plain, &term(Depth::None, Ground::Dark), Theme::GRUVBOX.thermal_peak, Token::Failure, false, "█")
            .unwrap();
        assert_eq!(buf_plain.as_str(), "█");

        let mut buf_mono = LineBuf::<128>::new();
        Theme::MONO
            .write_styled(&mut buf_mono, &term(Depth::True, Ground::Dark), Theme::MONO.accent, Token::Running, true, "blaze")
            .unwrap();
        assert_eq!(buf_mono.as_str(), "\x1b[1mblaze\x1b[0m");
    }

    #[test]
    fn theme_load_precedence_and_preset_cycling() {
        let (default_theme, default_preset) = Theme::load(None, None, None).expect("default");
        assert_eq!(default_theme, Theme::GRUVBOX);
        assert_eq!(default_preset, ThemePreset::Gruvbox);

        let toml = "preset = \"nord\"\naccent = \"#112233\"\n";
        let (from_toml, preset_toml) = Theme::load(Some(toml), None, None).expect("toml");
        assert_eq!(preset_toml, ThemePreset::Nord);
        assert_eq!(from_toml.border, Theme::NORD.border);
        assert_eq!(from_toml.accent, Rgb::new(0x11, 0x22, 0x33));

        let (from_env, preset_env) = Theme::load(Some(toml), Some("tokyo"), None).expect("env");
        assert_eq!(preset_env, ThemePreset::Tokyo);
        assert_eq!(from_env, Theme::TOKYO);

        let (from_cli, preset_cli) =
            Theme::load(Some(toml), Some("tokyo"), Some("catppuccin")).expect("cli");
        assert_eq!(preset_cli, ThemePreset::Catppuccin);
        assert_eq!(from_cli, Theme::CATPPUCCIN);

        assert!(Theme::load(None, None, Some("bogus")).is_err());

        let mut p = ThemePreset::Gruvbox;
        for expected in [
            ThemePreset::Tokyo,
            ThemePreset::Catppuccin,
            ThemePreset::Nord,
            ThemePreset::Mono,
            ThemePreset::Gruvbox,
        ] {
            p = p.next();
            assert_eq!(p, expected);
        }
    }
}
