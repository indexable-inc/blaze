//! Output formatters for `bfind`:
//! - `Pretty`: crisp human + AI-agent view with dedicated `DIRS` section, diversified `RESULTS`,
//!   folded cluster hints, exact timing/count summary, and unmistakable overflow spill-file footer.
//! - `Tab`: compact LLM-first `blaze-tab` format (40-60% fewer tokens than JSON).
//! - `Json`: strict RFC 8259 JSON via `blaze-json`.
//! - `Paths`: newline-separated paths for shell pipelines.
//! - `Spill`: complete untruncated plain-text report saved automatically when matches exceed limit.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, explicit allocators.

use core::fmt::{self, Write as _};
use core::hash::{Hash, Hasher};

use bfind_expr::GuardedVec;
use blaze_data::{Int, Map as DataMap, Value};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{
    Alloc, AllocFailure, BrandedAlloc, FixedString, SharedAlloc, String as OwnString, Vec as OwnVec,
    cap::BrandedVec,
};

use crate::rank::{ClusterKind, CorpusStats, EntryKind, MatchTags, RankedHit, SearchOutcome, ln_f32};
use crate::tokenize::{
    TokenIter, contains_ignore_ascii_case, eq_ignore_ascii_case, file_extension, find_literal,
    find_token_sequence_span_from, split_path, starts_with_ignore_ascii_case,
};

/// Peak-heat bold crimson TrueColor escape emitted for top-scoring match spans (`heat == 1.0`).
pub const ANSI_MATCH_RED: &str = "\x1b[1;38;2;255;48;44m";
const ANSI_HEADER_GOLD: &str = "\x1b[1;38;2;236;182;96m";
const ANSI_MUTED_STONE: &str = "\x1b[38;2;134;124;118m";
const ANSI_FAINT_STONE: &str = "\x1b[38;2;96;90;88m";
const ANSI_WARN_AMBER: &str = "\x1b[38;2;232;174;88m";
const ANSI_BOLD: &str = "\x1b[1m";
const ANSI_DIM: &str = "\x1b[2m";
pub const ANSI_RESET: &str = "\x1b[0m";

/// Terminal color capability for `Pretty` rendering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColorSupport {
    /// Strictly zero ANSI escape bytes (pipes, `NO_COLOR`, `--color never`, structured output).
    None,
    /// Standard 16-color SGR fallback (TTY without 24-bit truecolor support) with 3 heat tiers.
    Ansi16,
    /// Full 24-bit TrueColor (`\x1b[38;2;R;G;Bm`) with continuous logarithmic heat gradients.
    TrueColor,
}

impl ColorSupport {
    #[inline(always)]
    pub const fn is_enabled(self) -> bool {
        !matches!(self, Self::None)
    }

    /// Pure terminal color-capability detection from explicit TTY and environment values.
    ///
    /// Returns `TrueColor` when the terminal advertises 24-bit color (`COLORTERM=truecolor|24bit`,
    /// modern terminal emulators like Ghostty/iTerm2/Kitty/WezTerm/Alacritty/VSCode/Warp/Rio/Zed,
    /// or `TERM` containing `direct`/`truecolor`), `Ansi16` on legacy TTYs (including macOS
    /// `Apple_Terminal`), and `None` when not a TTY, `NO_COLOR` is set, or `TERM=dumb`.
    pub fn detect(
        is_tty: bool,
        no_color: bool,
        colorterm: Option<&str>,
        term_program: Option<&str>,
        term: Option<&str>,
        has_truecolor_hint_env: bool,
    ) -> Self {
        if !is_tty || no_color {
            return Self::None;
        }
        if let Some(t) = term {
            if eq_ignore_ascii_case(t.as_bytes(), b"dumb") {
                return Self::None;
            }
        }
        if let Some(ct) = colorterm {
            let b = ct.as_bytes();
            if contains_ignore_ascii_case(b, b"truecolor") || contains_ignore_ascii_case(b, b"24bit") {
                return Self::TrueColor;
            }
            if eq_ignore_ascii_case(b, b"ansi16") {
                return Self::Ansi16;
            }
        }
        if has_truecolor_hint_env {
            return Self::TrueColor;
        }
        if let Some(tp) = term_program {
            let b = tp.as_bytes();
            if eq_ignore_ascii_case(b, b"apple_terminal") {
                return Self::Ansi16;
            }
            if eq_ignore_ascii_case(b, b"ghostty")
                || eq_ignore_ascii_case(b, b"wezterm")
                || eq_ignore_ascii_case(b, b"iterm.app")
                || eq_ignore_ascii_case(b, b"vscode")
                || eq_ignore_ascii_case(b, b"hyper")
                || eq_ignore_ascii_case(b, b"rio")
                || eq_ignore_ascii_case(b, b"warpterminal")
                || eq_ignore_ascii_case(b, b"alacritty")
                || eq_ignore_ascii_case(b, b"kitty")
                || eq_ignore_ascii_case(b, b"zed")
                || eq_ignore_ascii_case(b, b"tabby")
                || eq_ignore_ascii_case(b, b"mintty")
            {
                return Self::TrueColor;
            }
        }
        if let Some(t) = term {
            let b = t.as_bytes();
            if contains_ignore_ascii_case(b, b"direct")
                || contains_ignore_ascii_case(b, b"truecolor")
                || contains_ignore_ascii_case(b, b"24bit")
                || contains_ignore_ascii_case(b, b"ghostty")
                || contains_ignore_ascii_case(b, b"kitty")
                || contains_ignore_ascii_case(b, b"alacritty")
                || contains_ignore_ascii_case(b, b"wezterm")
            {
                return Self::TrueColor;
            }
        }
        Self::Ansi16
    }
}

/// 24-bit sRGB color triple for TrueColor ANSI formatting (zero heap allocations).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rgb {
    pub r: u8,
    pub g: u8,
    pub b: u8,
}

impl Rgb {
    #[inline(always)]
    pub const fn new(r: u8, g: u8, b: u8) -> Self {
        Self { r, g, b }
    }

    /// Linearly interpolates between `self` (`t = 0.0`) and `other` (`t = 1.0`).
    #[inline]
    pub fn lerp(self, other: Self, t: f32) -> Self {
        let t = t.clamp(0.0, 1.0);
        let mix = |a: u8, b: u8| -> u8 {
            let a = f32::from(a);
            let v = a + (f32::from(b) - a) * t;
            u8::try_from(crate::whole_units(f64::from(v))).unwrap_or(u8::MAX)
        };
        Self {
            r: mix(self.r, other.r),
            g: mix(self.g, other.g),
            b: mix(self.b, other.b),
        }
    }

    /// 3-stop perceptual gradient (`t = 0.0` -> `cold`, `0.5` -> `mid`, `1.0` -> `hot`).
    #[inline]
    pub fn gradient3(cold: Self, mid: Self, hot: Self, t: f32) -> Self {
        let t = t.clamp(0.0, 1.0);
        if t <= 0.5 {
            cold.lerp(mid, t * 2.0)
        } else {
            mid.lerp(hot, (t - 0.5) * 2.0)
        }
    }
}

/// Stack-allocated ANSI SGR escape code (<= 24 bytes, zero heap allocation).
#[derive(Clone, Copy)]
struct AnsiCode {
    buf: [u8; 24],
    len: u8,
}

impl AnsiCode {
    const EMPTY: Self = Self { buf: [0; 24], len: 0 };

    #[inline]
    fn from_static(s: &str) -> Self {
        let mut out = Self::EMPTY;
        out.push_bytes(s.as_bytes());
        out
    }

    #[inline]
    fn fg_rgb(rgb: Rgb, bold: bool) -> Self {
        let mut out = Self::EMPTY;
        out.push_bytes(if bold { b"\x1b[1;38;2;" } else { b"\x1b[38;2;" });
        out.push_u8(rgb.r);
        out.push_bytes(b";");
        out.push_u8(rgb.g);
        out.push_bytes(b";");
        out.push_u8(rgb.b);
        out.push_bytes(b"m");
        out
    }

    #[inline]
    fn push_bytes(&mut self, bytes: &[u8]) {
        for (dst, &b) in self.buf.iter_mut().skip(usize::from(self.len)).zip(bytes) {
            *dst = b;
            self.len += 1;
        }
    }

    #[inline]
    fn push_u8(&mut self, v: u8) {
        if v >= 100 {
            self.push_bytes(&[b'0' + v / 100]);
        }
        if v >= 10 {
            self.push_bytes(&[b'0' + v / 10 % 10]);
        }
        self.push_bytes(&[b'0' + v % 10]);
    }

    #[inline(always)]
    fn as_str(&self) -> &str {
        let Some(bytes) = self.buf.get(..usize::from(self.len)) else {
            return "";
        };
        core::str::from_utf8(bytes).unwrap_or("")
    }
}

/// Fast `#![no_std]` square root for `x >= 0.0` (6 Newton-Raphson iterations -> full `f32` precision on `[0, 1]`).
#[inline]
fn sqrt_f32(x: f32) -> f32 {
    if !x.is_finite() || x <= 0.0 {
        return 0.0;
    }
    let mut g = 0.5 * (x + 1.0);
    let mut i = 0;
    while i < 6 {
        g = 0.5 * (g + x / g);
        i += 1;
    }
    g
}

/// Computes a scale-invariant perceptual logarithmic relevance heat in `[0.0, 1.0]` for `score`
/// relative to `max_score` (the strongest hit across the rendered results).
///
/// Uses a Weber-Fechner octave-ratio curve: `octaves = log2(max_score / score)` mapped over a
/// 5-octave (32x) dynamic range and shaped with `raw^1.5`:
/// - `1.0x` of `#1` (0 octaves): `heat = 1.00` (blazing bold crimson + crisp white)
/// - `0.5x` of `#1` (1 octave):  `heat = 0.72` (strong bold red, prominent sibling)
/// - `0.2x` of `#1` (2.3 oct):   `heat = 0.40` (medium warm, clearly secondary)
/// - `0.1x` of `#1` (3.3 oct):   `heat = 0.20` (visibly faded)
/// - `<= 0.03x` (5+ octaves):    `heat = 0.00` (deeply faded tail)
///
/// Unlike `ln(score) / ln(max_score)`, this is strictly scale-invariant whether scores are in
/// `[1..50]` or `[160..3800]`.
pub fn score_to_heat(score: f32, max_score: f32, prefix_only: bool) -> f32 {
    if !score.is_finite() || score <= 0.0 || !max_score.is_finite() || max_score <= 0.0 {
        return 0.0;
    }
    const OCTAVE_RANGE: f32 = 5.0;
    let inv_ratio = (max_score / score).max(1.0);
    let octaves_below = ln_f32(inv_ratio) / core::f32::consts::LN_2;
    let raw = (1.0 - octaves_below / OCTAVE_RANGE).clamp(0.0, 1.0);
    let mut heat = raw * sqrt_f32(raw);
    if prefix_only {
        heat *= 0.72;
    }
    heat.clamp(0.0, 1.0)
}

/// Returns the TrueColor RGB and bold flag for a match highlight span at logarithmic `heat` (`0.0..=1.0`).
#[inline]
pub fn match_highlight_rgb(heat: f32) -> (Rgb, bool) {
    let rgb = Rgb::gradient3(
        Rgb::new(112, 68, 66),  // faint tail: deeply muted dusty rose
        Rgb::new(206, 92, 78),  // secondary: medium warm red
        Rgb::new(255, 48, 44),  // peak #1: blazing bold crimson
        heat,
    );
    (rgb, heat >= 0.58)
}

/// Resolved per-row visual palette derived from logarithmic `heat` and terminal `ColorSupport`.
#[derive(Clone, Copy)]
struct RowStyle {
    rail_glyph: &'static str,
    rail: AnsiCode,
    snip_rail: AnsiCode,
    rank: AnsiCode,
    parent: AnsiCode,
    basename: AnsiCode,
    match_hl: AnsiCode,
    score_col: AnsiCode,
    meta: AnsiCode,
    project_badge: AnsiCode,
    folded_note: AnsiCode,
    line_no: AnsiCode,
    snippet_text: AnsiCode,
}

impl RowStyle {
    fn for_hit(heat: f32, is_dir: bool, color: ColorSupport) -> Self {
        let rail_glyph = if heat >= 0.62 {
            "┃"
        } else if heat >= 0.18 {
            "│"
        } else {
            "·"
        };
        match color {
            ColorSupport::None => Self {
                rail_glyph: " ",
                rail: AnsiCode::EMPTY,
                snip_rail: AnsiCode::EMPTY,
                rank: AnsiCode::EMPTY,
                parent: AnsiCode::EMPTY,
                basename: AnsiCode::EMPTY,
                match_hl: AnsiCode::EMPTY,
                score_col: AnsiCode::EMPTY,
                meta: AnsiCode::EMPTY,
                project_badge: AnsiCode::EMPTY,
                folded_note: AnsiCode::EMPTY,
                line_no: AnsiCode::EMPTY,
                snippet_text: AnsiCode::EMPTY,
            },
            ColorSupport::Ansi16 => {
                if heat >= 0.62 {
                    Self {
                        rail_glyph,
                        rail: AnsiCode::from_static("\x1b[1;91m"),
                        snip_rail: AnsiCode::from_static("\x1b[2m"),
                        rank: AnsiCode::from_static("\x1b[33m"),
                        parent: AnsiCode::from_static("\x1b[35m"),
                        basename: AnsiCode::from_static(if is_dir { "\x1b[1;33m" } else { "\x1b[1m" }),
                        match_hl: AnsiCode::from_static("\x1b[1;91m"),
                        score_col: AnsiCode::from_static("\x1b[1;91m"),
                        meta: AnsiCode::from_static("\x1b[2m"),
                        project_badge: AnsiCode::from_static("\x1b[32m"),
                        folded_note: AnsiCode::from_static("\x1b[33m"),
                        line_no: AnsiCode::from_static("\x1b[32m"),
                        snippet_text: AnsiCode::EMPTY,
                    }
                } else if heat >= 0.25 {
                    Self {
                        rail_glyph,
                        rail: AnsiCode::from_static("\x1b[33m"),
                        snip_rail: AnsiCode::from_static("\x1b[2m"),
                        rank: AnsiCode::from_static("\x1b[2m"),
                        parent: AnsiCode::from_static("\x1b[2;35m"),
                        basename: AnsiCode::from_static(if is_dir { "\x1b[33m" } else { "" }),
                        match_hl: AnsiCode::from_static("\x1b[31m"),
                        score_col: AnsiCode::from_static("\x1b[33m"),
                        meta: AnsiCode::from_static("\x1b[2m"),
                        project_badge: AnsiCode::from_static("\x1b[2;32m"),
                        folded_note: AnsiCode::from_static("\x1b[2;33m"),
                        line_no: AnsiCode::from_static("\x1b[2;32m"),
                        snippet_text: AnsiCode::EMPTY,
                    }
                } else {
                    Self {
                        rail_glyph,
                        rail: AnsiCode::from_static("\x1b[2m"),
                        snip_rail: AnsiCode::from_static("\x1b[2m"),
                        rank: AnsiCode::from_static("\x1b[2m"),
                        parent: AnsiCode::from_static("\x1b[2m"),
                        basename: AnsiCode::from_static("\x1b[2m"),
                        match_hl: AnsiCode::from_static("\x1b[2;31m"),
                        score_col: AnsiCode::from_static("\x1b[2m"),
                        meta: AnsiCode::from_static("\x1b[2m"),
                        project_badge: AnsiCode::from_static("\x1b[2m"),
                        folded_note: AnsiCode::from_static("\x1b[2m"),
                        line_no: AnsiCode::from_static("\x1b[2m"),
                        snippet_text: AnsiCode::from_static("\x1b[2m"),
                    }
                }
            }
            ColorSupport::TrueColor => {
                let (hl_rgb, hl_bold) = match_highlight_rgb(heat);
                let rail_rgb = Rgb::gradient3(
                    Rgb::new(56, 52, 50),   // ghost tail: barely-there whisper dot
                    Rgb::new(146, 80, 62),  // secondary: muted rust
                    Rgb::new(255, 52, 46),  // peak #1: blazing crimson bar
                    heat,
                );
                let snip_rail_rgb = Rgb::new(48, 45, 44).lerp(Rgb::new(124, 80, 72), heat);
                let rank_rgb = Rgb::gradient3(
                    Rgb::new(68, 64, 62),
                    Rgb::new(126, 114, 106),
                    Rgb::new(224, 182, 132),
                    heat,
                );
                let parent_rgb = Rgb::gradient3(
                    Rgb::new(72, 68, 70),
                    Rgb::new(118, 108, 114),
                    Rgb::new(182, 156, 172),
                    heat,
                );
                let basename_rgb = if is_dir {
                    Rgb::gradient3(
                        Rgb::new(98, 90, 78),
                        Rgb::new(178, 146, 94),
                        Rgb::new(252, 204, 108),
                        heat,
                    )
                } else {
                    Rgb::gradient3(
                        Rgb::new(92, 88, 86),
                        Rgb::new(176, 168, 162),
                        Rgb::new(255, 250, 245),
                        heat,
                    )
                };
                let score_rgb = Rgb::gradient3(
                    Rgb::new(82, 76, 72),
                    Rgb::new(172, 118, 76),
                    Rgb::new(255, 76, 58),
                    heat,
                );
                let meta_rgb = Rgb::new(68, 64, 62).lerp(Rgb::new(138, 128, 120), heat);
                let project_rgb = Rgb::new(82, 92, 74).lerp(Rgb::new(156, 196, 112), heat);
                let folded_rgb = Rgb::new(90, 78, 66).lerp(Rgb::new(218, 164, 84), heat);
                let line_rgb = Rgb::gradient3(
                    Rgb::new(72, 78, 66),
                    Rgb::new(114, 132, 84),
                    Rgb::new(168, 206, 108),
                    heat,
                );
                let snip_rgb = Rgb::gradient3(
                    Rgb::new(86, 82, 80),
                    Rgb::new(156, 150, 146),
                    Rgb::new(236, 230, 224),
                    heat,
                );
                Self {
                    rail_glyph,
                    rail: AnsiCode::fg_rgb(rail_rgb, heat >= 0.70),
                    snip_rail: AnsiCode::fg_rgb(snip_rail_rgb, false),
                    rank: AnsiCode::fg_rgb(rank_rgb, false),
                    parent: AnsiCode::fg_rgb(parent_rgb, false),
                    basename: AnsiCode::fg_rgb(basename_rgb, heat >= 0.62),
                    match_hl: AnsiCode::fg_rgb(hl_rgb, hl_bold),
                    score_col: AnsiCode::fg_rgb(score_rgb, heat >= 0.68),
                    meta: AnsiCode::fg_rgb(meta_rgb, false),
                    project_badge: AnsiCode::fg_rgb(project_rgb, false),
                    folded_note: AnsiCode::fg_rgb(folded_rgb, false),
                    line_no: AnsiCode::fg_rgb(line_rgb, false),
                    snippet_text: AnsiCode::fg_rgb(snip_rgb, false),
                }
            }
        }
    }
}

/// Index freshness status reported in structured (`--format tab|json`) metadata and timing diagnostics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndexFreshness {
    /// Served from an up-to-date cached index (within staleness TTL or synchronously refreshed via `--refresh`).
    Fresh,
    /// Served immediately from cached index while a detached background refresh updates it asynchronously.
    ServingCachedBgRefreshing,
    /// Served directly from cached index without refreshing (`--no-refresh` on a stale index).
    Cached,
    /// Built or rebuilt the index during this request (`--reindex` or first cold build).
    ColdBuilt,
    /// Direct filesystem walk without a persistent index (`--no-index`, `--names-only` cold, etc.).
    Unindexed,
}

impl IndexFreshness {
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fresh => "fresh",
            Self::ServingCachedBgRefreshing => "serving-cached-bg-refreshing",
            Self::Cached => "cached",
            Self::ColdBuilt => "cold-built",
            Self::Unindexed => "unindexed",
        }
    }
}

/// Supported CLI output formats.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputFormat {
    Pretty,
    Tab,
    Json,
    Paths,
}

impl OutputFormat {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "pretty" | "text" => Some(Self::Pretty),
            "tab" => Some(Self::Tab),
            "json" => Some(Self::Json),
            "paths" | "plain" => Some(Self::Paths),
            _ => None,
        }
    }
}

/// Display metadata passed to the renderer.
#[derive(Clone, Copy, Debug)]
pub struct RenderMeta<'a> {
    pub query: &'a str,
    pub root_display: &'a str,
    pub elapsed_ms: u64,
    pub color: ColorSupport,
    pub spill_path: Option<&'a str>,
    pub highlight_terms: &'a [&'a str],
    pub case_sensitive: bool,
    pub index_freshness: IndexFreshness,
    /// When true, print the transparent 5-signal breakdown (`lexical`, `frecency`, `navboost_vote`,
    /// `authority`, `rrf`, `total`) beneath every hit in `Pretty` output.
    pub show_explain: bool,
}

/// A failed render must never publish a partial spill file or truncated JSON.
#[derive(Debug)]
pub enum RenderError<'a> {
    ControlInPath,
    Allocation(AllocFailure),
    Format(fmt::Error),
    Json(blaze_json::WriteError<SharedAlloc<'a>>),
    Tab(blaze_tab::WriteError<Alloc<'a>>),
    Duplicate(OwnString<SharedAlloc<'a>>),
}

impl fmt::Display for RenderError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ControlInPath => f.write_str("control character in path, use JSON for lossless output"),
            Self::Allocation(err) => write!(f, "allocating output: {err}"),
            Self::Format(err) => write!(f, "formatting output: {err}"),
            Self::Json(err) => write!(f, "encoding JSON: {err}"),
            Self::Tab(err) => write!(f, "encoding TAB: {err}"),
            Self::Duplicate(key) => write!(f, "duplicate output key: {key}"),
        }
    }
}

impl From<AllocFailure> for RenderError<'_> {
    fn from(err: AllocFailure) -> Self {
        Self::Allocation(err)
    }
}

impl From<fmt::Error> for RenderError<'_> {
    fn from(err: fmt::Error) -> Self {
        Self::Format(err)
    }
}

pub type Rendered<'a> = Result<OwnString<SharedAlloc<'a>>, RenderError<'a>>;
type RenderValue<'a> = Result<Value<SharedAlloc<'a>>, RenderError<'a>>;

/// Fallible formatting for renderers and driver snippets. Retains the allocation
/// error even when a nested Display implementation only returns fmt::Error.
pub struct Output<'a>(pub OwnString<SharedAlloc<'a>>);

/// Escape controls only in human-readable fields. Highlight offsets refer
/// to the original UTF-8, so escape each fragment after splitting it.
pub(crate) struct DisplayText<'a>(pub(crate) &'a str);

impl fmt::Display for DisplayText<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.0.chars().any(char::is_control) {
            return f.write_str(self.0);
        }
        for ch in self.0.chars() {
            if ch.is_control() {
                for escaped in ch.escape_default() {
                    f.write_char(escaped)?;
                }
            } else {
                f.write_char(ch)?;
            }
        }
        Ok(())
    }
}

impl<'a> Output<'a> {
    pub(crate) fn write_str(&mut self, text: &str) -> Result<(), AllocFailure> {
        self.0.try_push_str(text)
    }

    pub(crate) fn write_char(&mut self, ch: char) -> Result<(), AllocFailure> {
        self.0.try_push(ch)
    }

    pub fn write_fmt(&mut self, args: fmt::Arguments<'_>) -> Result<(), RenderError<'a>> {
        self.write_with(|sink| fmt::write(sink, args))
    }

    pub(crate) fn write_with(
        &mut self,
        emit: impl FnOnce(&mut dyn fmt::Write) -> fmt::Result,
    ) -> Result<(), RenderError<'a>> {
        // Only the adapter uses fmt::Error. Keep the first allocation failure
        // even if a nested formatter retries or ignores the refusal.
        struct Sink<'s, 'a> {
            out: &'s mut Output<'a>,
            failure: Option<AllocFailure>,
        }
        impl fmt::Write for Sink<'_, '_> {
            fn write_str(&mut self, text: &str) -> fmt::Result {
                if self.failure.is_some() {
                    return Err(fmt::Error);
                }
                self.out.write_str(text).map_err(|err| {
                    self.failure = Some(err);
                    fmt::Error
                })
            }
        }
        let mut sink = Sink { out: self, failure: None };
        let result = emit(&mut sink);
        match sink.failure {
            Some(err) => Err(RenderError::Allocation(err)),
            None => result.map_err(RenderError::Format),
        }
    }
}

/// Render the complete primary stdout output or report why it failed.
pub fn try_render_output<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    format: OutputFormat,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> Rendered<'a> {
    match format {
        OutputFormat::Pretty => render_pretty(outcome, stats, meta, alloc),
        OutputFormat::Paths => render_paths(outcome, alloc),
        OutputFormat::Tab => render_structured(outcome, stats, meta, true, alloc),
        OutputFormat::Json => render_structured(outcome, stats, meta, false, alloc),
    }
}

/// Cap on rows written into an automatic overflow spill file (fast < 5 ms write even for 60k hits).
const MAX_SPILL_ROWS: usize = 2_500;

/// Renders the COMPLETE (up to `MAX_SPILL_ROWS`) plain-text spill file of ranked matches.
pub fn try_render_spill_file<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> Rendered<'a> {
    let mut out = Output(OwnString::new_in(alloc));
    let written = outcome.all_ranked.len().min(MAX_SPILL_ROWS);
    writeln!(
        out,
        "# bfind full ranked results\n# query: {}\n# root: {}\n# total_matches: {} (showing top {} in this file) across {} projects · {} ms ({} files, {} dirs scanned, {} files read)",
        DisplayText(meta.query),
        DisplayText(meta.root_display),
        outcome.all_ranked.len(),
        written,
        outcome.total_projects,
        meta.elapsed_ms,
        stats.total_files_scanned,
        stats.total_dirs_scanned,
        stats.total_files_read,
    )?;
    if let Some(lim) = stats.hit_limit {
        writeln!(out, "# WARNING: walk stopped early at bound: {lim}")?;
    }
    writeln!(out)?;

    for (idx, hit) in outcome.all_ranked.iter().take(MAX_SPILL_ROWS).enumerate() {
        let slash = if hit.kind == EntryKind::Dir { "/" } else { "" };
        let tag_buf = tags_text(hit.tags)?;
        writeln!(
            out,
            "{:>4}. [{:>6.1}] {}{}  [{}]",
            idx + 1,
            hit.score,
            DisplayText(hit.rel_path.as_str()),
            slash,
            tag_buf.as_str(),
        )?;
        for snip in hit.snippets.iter() {
            writeln!(out, "      L{}: {}", snip.line_no, DisplayText(snip.text.as_str()))?;
        }
    }
    Ok(out.0)
}

fn render_pretty<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> Rendered<'a> {
    let mut out = Output(OwnString::new_in(alloc));
    let (bold, header, stone, faint, warn, reset) = match meta.color {
        ColorSupport::TrueColor => (
            ANSI_BOLD,
            ANSI_HEADER_GOLD,
            ANSI_MUTED_STONE,
            ANSI_FAINT_STONE,
            ANSI_WARN_AMBER,
            ANSI_RESET,
        ),
        ColorSupport::Ansi16 => (
            ANSI_BOLD,
            "\x1b[1;33m",
            ANSI_DIM,
            ANSI_DIM,
            "\x1b[33m",
            ANSI_RESET,
        ),
        ColorSupport::None => ("", "", "", "", "", ""),
    };
    let colored = meta.color.is_enabled();

    if outcome.top_dirs.is_empty() && outcome.top_results.is_empty() {
        writeln!(
            out,
            "{stone}No matches for {:?} in {} ({} files, {} dirs scanned in {} ms){reset}",
            meta.query,
            DisplayText(meta.root_display),
            stats.total_files_scanned,
            stats.total_dirs_scanned,
            meta.elapsed_ms
        )?;
        if let Some(lim) = stats.hit_limit {
            writeln!(out, "{warn}warning: walk stopped early at limit ({lim}){reset}")?;
        }
        return Ok(out.0);
    }

    // Global score ceiling across DIRS and RESULTS so the logarithmic heat scale is coherent
    // across the entire screen (#1 burns vivid crimson, weak tail rows smoothly recede).
    let mut max_score = 0.0f32;
    for d in outcome.top_dirs.iter() {
        if d.score > max_score {
            max_score = d.score;
        }
    }
    for hit in outcome.top_results.iter() {
        if hit.score > max_score {
            max_score = hit.score;
        }
    }
    if max_score <= 0.0 {
        max_score = 1.0;
    }

    // 1. Dedicated top directories section (instant project/folder discovery).
    if !outcome.top_dirs.is_empty() {
        if colored {
            writeln!(out, "{header}DIRS{reset} {faint}({}){reset}", outcome.top_dirs.len())?;
        } else {
            writeln!(out, "DIRS")?;
        }
        for (i, d) in outcome.top_dirs.iter().enumerate() {
            let heat = score_to_heat(d.score, max_score, d.tags.prefix_only);
            let style = RowStyle::for_hit(heat, true, meta.color);
            let tbuf = tags_text(d.tags)?;

            if colored {
                write!(
                    out,
                    "{}{}{reset} {}{:>2}.{reset} ",
                    style.rail.as_str(),
                    style.rail_glyph,
                    style.rank.as_str(),
                    i + 1,
                )?;
            } else {
                write!(out, "  {:>2}. ", i + 1)?;
            }
            write_highlighted_path(
                &mut out,
                d.rel_path.as_str(),
                style.parent.as_str(),
                style.basename.as_str(),
                style.match_hl.as_str(),
                meta,
                alloc,
            )?;
            write!(out, "{}/{reset}", style.basename.as_str())?;
            if d.tags.is_project_root {
                if colored {
                    write!(out, "  {}project{reset}", style.project_badge.as_str())?;
                } else {
                    write!(out, " [project]")?;
                }
            }
            if colored {
                writeln!(
                    out,
                    "  {}{}{reset} {faint}·{reset} {}{:.1}{reset}",
                    style.meta.as_str(),
                    tbuf.as_str(),
                    style.score_col.as_str(),
                    d.score,
                )?;
            } else {
                writeln!(out, "  [{} · score {:.1}]", tbuf.as_str(), d.score)?;
            }
            if meta.show_explain {
                write_explain_line(&mut out, d, colored, style.snip_rail.as_str(), faint, reset)?;
            }
        }
        writeln!(out)?;
    }

    // 2. Diversified ranked results section with logarithmic heat rail, parent/basename contrast,
    //    vivid crimson -> faded rose match spans, and receding low-score snippets.
    if !outcome.top_results.is_empty() {
        if colored {
            writeln!(out, "{header}RESULTS{reset} {faint}({}){reset}", outcome.top_results.len())?;
        } else {
            writeln!(out, "RESULTS")?;
        }
        for (i, hit) in outcome.top_results.iter().enumerate() {
            let is_dir = hit.kind == EntryKind::Dir;
            let heat = score_to_heat(hit.score, max_score, hit.tags.prefix_only);
            let style = RowStyle::for_hit(heat, is_dir, meta.color);
            let tbuf = tags_text(hit.tags)?;

            if colored {
                write!(
                    out,
                    "{}{}{reset} {}{:>2}.{reset} ",
                    style.rail.as_str(),
                    style.rail_glyph,
                    style.rank.as_str(),
                    i + 1,
                )?;
            } else {
                write!(out, "  {:>2}. ", i + 1)?;
            }
            write_highlighted_path(
                &mut out,
                hit.rel_path.as_str(),
                style.parent.as_str(),
                style.basename.as_str(),
                style.match_hl.as_str(),
                meta,
                alloc,
            )?;
            if is_dir {
                write!(out, "{}/{reset}", style.basename.as_str())?;
            }
            if colored {
                write!(
                    out,
                    "  {}{}{reset} {faint}·{reset} {}{:.1}{reset}",
                    style.meta.as_str(),
                    tbuf.as_str(),
                    style.score_col.as_str(),
                    hit.score,
                )?;
            } else {
                write!(out, "  [{} · {:.1}]", tbuf.as_str(), hit.score)?;
            }
            if hit.folded_similar > 0 {
                write!(
                    out,
                    " {}(+{} more '{}*' folded){reset}",
                    style.folded_note.as_str(),
                    hit.folded_similar,
                    DisplayText(hit.canonical_stem.as_str())
                )?;
            }
            out.write_char('\n')?;

            if meta.show_explain {
                write_explain_line(&mut out, hit, colored, style.snip_rail.as_str(), faint, reset)?;
            }
            for snip in hit.snippets.iter() {
                if colored {
                    write!(
                        out,
                        "{}│{reset} {}{:>4}:{reset} ",
                        style.snip_rail.as_str(),
                        style.line_no.as_str(),
                        snip.line_no,
                    )?;
                } else {
                    write!(out, "     {:>3}: ", snip.line_no)?;
                }
                write_highlighted(
                    &mut out,
                    snip.text.as_str(),
                    style.snippet_text.as_str(),
                    style.match_hl.as_str(),
                    meta,
                    alloc,
                )?;
                out.write_char('\n')?;
            }
        }
    }

    // 3. Collapsed spam / project clusters summary (shows what was diversified away).
    if !outcome.folded_clusters.is_empty() {
        write!(out, "\n{stone}Folded:{reset} ")?;
        let show_clusters = outcome.folded_clusters.len().min(6);
        for (i, cl) in outcome.folded_clusters.iter().take(show_clusters).enumerate() {
            if i > 0 {
                write!(out, "{faint} · {reset}")?;
            }
            match cl.kind {
                ClusterKind::Stem => {
                    write!(out, "{stone}+{} '{}*'{reset}", cl.omitted_count, DisplayText(cl.label.as_str()))?;
                }
                ClusterKind::Project => {
                    write!(out, "{stone}+{} in {}/{reset}", cl.omitted_count, DisplayText(cl.label.as_str()))?;
                }
            }
        }
        if outcome.folded_clusters.len() > show_clusters {
            write!(
                out,
                "{faint} · {reset}{stone}+{} more groups{reset}",
                outcome.folded_clusters.len() - show_clusters
            )?;
        }
        writeln!(out)?;
    }

    // 4. Unmistakable footer + spill-file banner (NEVER silently truncate).
    let shown = outcome.top_dirs.len() + outcome.top_results.len();
    let total = outcome.all_ranked.len();
    let bg_note = if meta.index_freshness == IndexFreshness::ServingCachedBgRefreshing {
        " · refreshing index in background"
    } else {
        ""
    };
    writeln!(
        out,
        "\n{faint}──{reset} {stone}Showing {} of {} matches ({} projects) · {} ms · {} files, {} dirs ({} read, {} KiB){bg_note}{reset}",
        shown,
        total,
        outcome.total_projects,
        meta.elapsed_ms,
        stats.total_files_scanned,
        stats.total_dirs_scanned,
        stats.total_files_read,
        stats.total_bytes_read / 1024,
    )?;
    if let Some(lim) = stats.hit_limit {
        writeln!(
            out,
            "{warn}── NOTE: walk stopped at bound ({lim}); raise with --max-files / --max-dirs / --timeout-ms{reset}"
        )?;
    }
    if let Some(spill) = meta.spill_path {
        let spill = DisplayText(spill);
        writeln!(
            out,
            "{bold}{warn}── TRUNCATED ({} more matches): full ranked output saved to {spill}{reset}",
            total.saturating_sub(shown)
        )?;
    }

    Ok(out.0)
}

/// Writes a transparent 5-signal breakdown line for `--explain` pretty output.
fn write_explain_line<'a>(
    out: &mut Output<'a>,
    hit: &RankedHit<'_>,
    colored: bool,
    snip_rail: &str,
    faint: &str,
    reset: &str,
) -> Result<(), RenderError<'a>> {
    let b = hit.breakdown;
    if colored {
        write!(out, "{snip_rail}│{reset}     ")?;
    } else {
        write!(out, "     ")?;
    }
    writeln!(
        out,
        "{faint}signals: total={:.2} [lexical={:.2} frecency={:.2} navboost_vote={:.2} authority={:.2} rrf={:.2}] script={}{reset}",
        b.total,
        b.lexical,
        b.frecency,
        b.navboost_vote,
        b.authority,
        b.rrf,
        hit.script.as_str(),
    )?;
    Ok(())
}

/// Collects sorted, merged, UTF-8-char-boundary-safe byte intervals `(start, end)` inside `text`
/// matching any query term (direct substring match OR identifier-token stem prefix match, e.g.
/// `insta` inside `insta-story` for query term `instagram`).
pub fn collect_highlight_spans<'a>(
    text: &str,
    terms: &[&str],
    case_sensitive: bool,
    alloc: SharedAlloc<'a>,
) -> Result<GuardedVec<'a, (usize, usize)>, AllocFailure> {
    const MAX_SPANS: usize = 256;
    let mut spans: GuardedVec<'a, (usize, usize)> = GuardedVec::new_in(alloc);
    if text.is_empty() || terms.is_empty() {
        return Ok(spans);
    }
    let hay = text.as_bytes();

    for &term in terms {
        if spans.len() >= MAX_SPANS {
            break;
        }
        let tb = term.as_bytes();
        let tlen = tb.len();
        if tlen == 0 {
            continue;
        }
        // 1. Direct substring matches (case-insensitive ASCII or case-sensitive).
        // Keep overlapping occurrences, but bound restarts even if allocation fails.
        let mut from = 0usize;
        for _ in spans.len()..MAX_SPANS {
            let Some(rest) = hay.get(from..) else { break };
            if tlen > rest.len() {
                break;
            }
            let Some(offset) = find_literal(rest, tb, case_sensitive) else { break };
            let start = from + offset;
            let end = start + tlen;
            if text.is_char_boundary(start) && text.is_char_boundary(end) {
                spans.try_push((start, end)).map_err(|err| err.why)?;
            }
            from = start + 1;
        }
        // 2. Cross-style identifier-sequence / phrase matches (e.g. `"this is cool"` or `ThisIsCool`
        //    highlighting `this_is_cool`, `THIS_IS_COOL`, `this-is-cool`, `ThisIsCool`).
        if !case_sensitive && spans.len() < MAX_SPANS {
            let mut pos = 0usize;
            while spans.len() < MAX_SPANS {
                let Some(sp) = find_token_sequence_span_from(hay, pos, tb) else {
                    break;
                };
                if text.is_char_boundary(sp.start) && text.is_char_boundary(sp.end) {
                    spans.try_push((sp.start, sp.end)).map_err(|err| err.why)?;
                }
                pos = sp.end.max(pos + 1);
            }
        }
        // 3. Identifier-token stem prefix matches (e.g. `insta` token in `insta-story` matching `instagram`).
        if tlen >= 5 && spans.len() < MAX_SPANS {
            for tok in TokenIter::new(hay) {
                if spans.len() >= MAX_SPANS {
                    break;
                }
                let tok_len = tok.len();
                if tok_len >= 4 && tok_len < tlen {
                    let tok_bytes = tok.slice(hay);
                    let hit = if case_sensitive {
                        tb.starts_with(tok_bytes)
                    } else {
                        starts_with_ignore_ascii_case(tb, tok_bytes)
                    };
                    if hit && text.is_char_boundary(tok.start) && text.is_char_boundary(tok.end) {
                        spans.try_push((tok.start, tok.end)).map_err(|err| err.why)?;
                    }
                }
            }
        }
    }

    if spans.len() <= 1 {
        return Ok(spans);
    }

    spans
        .as_mut_slice()
        .sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    // Merge into the last retained span, including transitively overlapping hits.
    spans.dedup_by(|next, kept| {
        if next.0 > kept.1 {
            return false;
        }
        kept.1 = kept.1.max(next.1);
        true
    });
    Ok(spans)
}

/// Writes `rel_path` with distinct styling for the parent directory prefix (`0..basename_start`)
/// and basename (`basename_start..`), while wrapping merged match spans across the full path in
/// `match_color`. Emits zero ANSI codes when `meta.color == ColorSupport::None`.
fn write_highlighted_path<'a>(
    out: &mut Output<'a>,
    rel_path: &str,
    parent_color: &str,
    basename_color: &str,
    match_color: &str,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> Result<(), RenderError<'a>> {
    if !meta.color.is_enabled() {
        write!(out, "{}", DisplayText(rel_path))?;
        return Ok(());
    }
    let basename_start = rel_path.rfind('/').map(|i| i + 1).unwrap_or(0);
    let spans = collect_highlight_spans(rel_path, meta.highlight_terms, meta.case_sensitive, alloc)?;
    if spans.is_empty() {
        push_path_gap(out, rel_path, 0, rel_path.len(), basename_start, parent_color, basename_color)?;
        return Ok(());
    }

    let mut cursor = 0usize;
    for &(s, e) in spans.iter() {
        if s > cursor {
            push_path_gap(out, rel_path, cursor, s, basename_start, parent_color, basename_color)?;
        }
        if !match_color.is_empty() {
            out.write_str(match_color)?;
        }
        if let Some(part) = rel_path.get(s..e) {
            write!(out, "{}", DisplayText(part))?;
        }
        if !match_color.is_empty() {
            out.write_str(ANSI_RESET)?;
        }
        cursor = e;
    }
    if cursor < rel_path.len() {
        push_path_gap(out, rel_path, cursor, rel_path.len(), basename_start, parent_color, basename_color)?;
    }
    Ok(())
}

fn push_path_gap<'a>(
    out: &mut Output<'a>,
    rel_path: &str,
    start: usize,
    end: usize,
    basename_start: usize,
    parent_color: &str,
    basename_color: &str,
) -> Result<(), RenderError<'a>> {
    if start >= end {
        return Ok(());
    }
    if start < basename_start {
        let split = end.min(basename_start);
        if !parent_color.is_empty() {
            out.write_str(parent_color)?;
        }
        if let Some(part) = rel_path.get(start..split) {
            write!(out, "{}", DisplayText(part))?;
        }
        if !parent_color.is_empty() {
            out.write_str(ANSI_RESET)?;
        }
        if split < end {
            if !basename_color.is_empty() {
                out.write_str(basename_color)?;
            }
            if let Some(part) = rel_path.get(split..end) {
                write!(out, "{}", DisplayText(part))?;
            }
            if !basename_color.is_empty() {
                out.write_str(ANSI_RESET)?;
            }
        }
    } else {
        if !basename_color.is_empty() {
            out.write_str(basename_color)?;
        }
        if let Some(part) = rel_path.get(start..end) {
            write!(out, "{}", DisplayText(part))?;
        }
        if !basename_color.is_empty() {
            out.write_str(ANSI_RESET)?;
        }
    }
    Ok(())
}

/// Writes `text` into `out`, wrapping every merged matched span in `match_color` and styling
/// unmatched segments with `base_color` (if non-empty). Emits zero ANSI codes when
/// `meta.color == ColorSupport::None`.
fn write_highlighted<'a>(
    out: &mut Output<'a>,
    text: &str,
    base_color: &str,
    match_color: &str,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> Result<(), RenderError<'a>> {
    if !meta.color.is_enabled() {
        write!(out, "{}", DisplayText(text))?;
        return Ok(());
    }
    let spans = collect_highlight_spans(text, meta.highlight_terms, meta.case_sensitive, alloc)?;
    if spans.is_empty() {
        if !base_color.is_empty() {
            out.write_str(base_color)?;
            write!(out, "{}", DisplayText(text))?;
            out.write_str(ANSI_RESET)?;
        } else {
            write!(out, "{}", DisplayText(text))?;
        }
        return Ok(());
    }

    let mut cursor = 0usize;
    for &(s, e) in spans.iter() {
        if s > cursor {
            if !base_color.is_empty() {
                out.write_str(base_color)?;
            }
            if let Some(part) = text.get(cursor..s) {
                write!(out, "{}", DisplayText(part))?;
            }
            if !base_color.is_empty() {
                out.write_str(ANSI_RESET)?;
            }
        }
        if !match_color.is_empty() {
            out.write_str(match_color)?;
        }
        if let Some(part) = text.get(s..e) {
            write!(out, "{}", DisplayText(part))?;
        }
        if !match_color.is_empty() {
            out.write_str(ANSI_RESET)?;
        }
        cursor = e;
    }
    if cursor < text.len() {
        if !base_color.is_empty() {
            out.write_str(base_color)?;
        }
        if let Some(part) = text.get(cursor..) {
            write!(out, "{}", DisplayText(part))?;
        }
        if !base_color.is_empty() {
            out.write_str(ANSI_RESET)?;
        }
    }
    Ok(())
}

fn render_paths<'a>(outcome: &SearchOutcome<'_>, alloc: SharedAlloc<'a>) -> Rendered<'a> {
    let mut out = Output(OwnString::new_in(alloc));
    for hit in outcome.top_dirs.iter().chain(outcome.top_results.iter()) {
        if hit.rel_path.as_str().chars().any(char::is_control) {
            return Err(RenderError::ControlInPath);
        }
        if hit.kind == EntryKind::Dir {
            writeln!(out, "{}/", hit.rel_path.as_str())?;
        } else {
            writeln!(out, "{}", hit.rel_path.as_str())?;
        }
    }
    Ok(out.0)
}

fn render_structured<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    meta: RenderMeta<'_>,
    use_tab: bool,
    alloc: SharedAlloc<'a>,
) -> Rendered<'a> {
    let val = outcome_to_value(outcome, stats, meta, alloc)?;
    render_value(&val, use_tab, alloc)
}

pub(crate) fn render_value<'a>(
    val: &Value<SharedAlloc<'a>>,
    use_tab: bool,
    alloc: SharedAlloc<'a>,
) -> Rendered<'a> {
    let mut out = if use_tab {
        let text = blaze_tab::write_pretty(val, alloc.local()).map_err(RenderError::Tab)?;
        OwnString::try_from_str_in(text.as_str(), alloc)?
    } else {
        blaze_json::to_string_in(val, blaze_json::WriteOptions::PRETTY, alloc)
            .map_err(RenderError::Json)?
    };
    if !out.as_str().ends_with('\n') {
        out.try_push('\n')?;
    }
    Ok(out)
}

fn outcome_to_value<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> RenderValue<'a> {
    let mut root = DataMap::new_in(alloc);
    insert_text(&mut root, "query", meta.query, alloc)?;
    insert_text(&mut root, "root", meta.root_display, alloc)?;
    insert_u64(&mut root, "elapsed_ms", meta.elapsed_ms, alloc)?;
    insert_text(&mut root, "index_freshness", meta.index_freshness.as_str(), alloc)?;
    insert_u64(&mut root, "total_matches", u64::try_from(outcome.all_ranked.len()).unwrap_or(u64::MAX), alloc)?;
    insert_u64(
        &mut root,
        "shown_matches",
        u64::try_from(outcome.top_dirs.len().saturating_add(outcome.top_results.len()))
            .unwrap_or(u64::MAX),
        alloc,
    )?;
    insert_u64(&mut root, "total_projects", u64::try_from(outcome.total_projects).unwrap_or(u64::MAX), alloc)?;
    insert_u64(&mut root, "files_scanned", stats.total_files_scanned, alloc)?;
    insert_u64(&mut root, "dirs_scanned", stats.total_dirs_scanned, alloc)?;
    insert_u64(&mut root, "files_read", stats.total_files_read, alloc)?;
    if let Some(spill) = meta.spill_path {
        insert_text(&mut root, "spill_file", spill, alloc)?;
    }

    let mut dirs_list = OwnVec::new_in(alloc);
    for d in outcome.top_dirs.iter() {
        dirs_list.try_push(hit_to_value(d, alloc)?).map_err(|err| err.why)?;
    }
    insert_val(&mut root, "dirs", Value::List(dirs_list), alloc)?;

    let mut res_list = OwnVec::new_in(alloc);
    for r in outcome.top_results.iter() {
        res_list.try_push(hit_to_value(r, alloc)?).map_err(|err| err.why)?;
    }
    insert_val(&mut root, "results", Value::List(res_list), alloc)?;

    // Compact LLM-first match distribution histograms (~80 tokens alongside top hits!).
    insert_val(&mut root, "facets", build_facets_value(outcome, alloc)?, alloc)?;

    Ok(Value::Map(root))
}

/// Maximum entries per facet histogram (`top_projects`, `top_exts`, `top_stems`).
const MAX_FACET_BUCKETS: usize = 5;

// Borrow labels directly from ranked hits. Only extensions are case-insensitive.
// Hash, equality and ranking ties all use the same bytes as the emitted label.
#[derive(Clone, Copy, Eq)]
struct FacetKey<'s, const FOLD: bool>(&'s str);

impl<const FOLD: bool> FacetKey<'_, FOLD> {
    fn bytes(self) -> impl Iterator<Item = u8> {
        self.0.bytes().map(|b| if FOLD { b.to_ascii_lowercase() } else { b })
    }
}

impl<const FOLD: bool> PartialEq for FacetKey<'_, FOLD> {
    fn eq(&self, other: &Self) -> bool {
        self.bytes().eq(other.bytes())
    }
}

impl<const FOLD: bool> Hash for FacetKey<'_, FOLD> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if FOLD {
            self.0.len().hash(state);
            for byte in self.bytes() {
                state.write_u8(byte);
            }
        } else {
            self.0.hash(state);
        }
    }
}

type Facets<'s, 'a, const FOLD: bool> = Map<FacetKey<'s, FOLD>, u64, FixedState, SharedAlloc<'a>>;

fn build_facets_value<'a>(
    outcome: &SearchOutcome<'_>,
    alloc: SharedAlloc<'a>,
) -> RenderValue<'a> {
    let mut projects: Facets<'_, '_, false> =
        Map::try_new(MapOpts { hasher: FixedState, alloc, capacity: Some(32) })?;
    let mut exts: Facets<'_, '_, true> =
        Map::try_new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) })?;
    let mut stems: Facets<'_, '_, false> =
        Map::try_new(MapOpts { hasher: FixedState, alloc, capacity: Some(32) })?;
    let mut scripts: Facets<'_, '_, false> =
        Map::try_new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) })?;

    for hit in outcome.all_ranked.iter() {
        if !hit.project_bucket.is_empty() {
            bump_facet(&mut projects, hit.project_bucket.as_str())?;
        }
        if hit.kind == EntryKind::Dir {
            bump_facet(&mut exts, "dir")?;
        } else {
            let (_, base) = split_path(hit.rel_path.as_str());
            match file_extension(base) {
                Some(ext) if !ext.is_empty() => {
                    bump_facet(&mut exts, ext)?;
                }
                Some(_) | None => bump_facet(&mut exts, "none")?,
            }
        }
        if !hit.canonical_stem.is_empty() {
            bump_facet(&mut stems, hit.canonical_stem.as_str())?;
        }
        bump_facet(&mut scripts, hit.script.as_str())?;
    }

    let mut facets = DataMap::new_in(alloc);
    insert_val(&mut facets, "top_projects", top_facet_list(&projects, MAX_FACET_BUCKETS, alloc)?, alloc)?;
    insert_val(&mut facets, "top_exts", top_facet_list(&exts, MAX_FACET_BUCKETS, alloc)?, alloc)?;
    insert_val(&mut facets, "top_stems", top_facet_list(&stems, MAX_FACET_BUCKETS, alloc)?, alloc)?;
    insert_val(&mut facets, "top_scripts", top_facet_list(&scripts, MAX_FACET_BUCKETS, alloc)?, alloc)?;
    Ok(Value::Map(facets))
}

fn bump_facet<'s, const FOLD: bool>(
    map: &mut Facets<'s, '_, FOLD>,
    key: &'s str,
) -> Result<(), AllocFailure> {
    let count = map.try_get_or_insert_with(&FacetKey::<FOLD>(key), |key| (*key, 0))?;
    *count = count.saturating_add(1);
    Ok(())
}

fn top_facet_list<'a, const FOLD: bool>(
    map: &Facets<'_, 'a, FOLD>,
    limit: usize,
    alloc: SharedAlloc<'a>,
) -> RenderValue<'a> {
    BrandedAlloc::scope(alloc, |cx| {
        let mut pairs = BrandedVec::try_with_capacity_in(cx, map.len())?;
        for (k, &cnt) in map.iter() {
            // Exactly one entry per key, with all space reserved above.
            pairs.push(cx, (*k, cnt));
        }
        pairs.as_mut_slice().sort_unstable_by(|a, b| {
            b.1.cmp(&a.1).then_with(|| a.0.bytes().cmp(b.0.bytes()))
        });
        let result = facet_entries(pairs.as_slice(), limit, alloc);
        pairs.free(cx);
        result
    })
}

fn facet_entries<'a, const FOLD: bool>(
    pairs: &[(FacetKey<'_, FOLD>, u64)],
    limit: usize,
    alloc: SharedAlloc<'a>,
) -> RenderValue<'a> {
    let mut list = OwnVec::new_in(alloc);
    for &(name, count) in pairs.iter().take(limit) {
        let mut entry = DataMap::new_in(alloc);
        let mut label = OwnString::try_from_str_in(name.0, alloc)?;
        if FOLD {
            label.as_mut_str().make_ascii_lowercase();
        }
        insert_val(&mut entry, "name", Value::Text(label), alloc)?;
        insert_u64(&mut entry, "count", count, alloc)?;
        list.try_push(Value::Map(entry)).map_err(|err| err.why)?;
    }
    Ok(Value::List(list))
}

#[test]
fn extension_facets_fold_before_counting_and_sort_ties() -> Result<(), RenderError<'static>> {
    let alloc = blaze_own::Heap::process().shared();
    let mut exts: Facets<'_, '_, true> =
        Map::try_new(MapOpts { hasher: FixedState, alloc, capacity: None })?;
    for key in ["RS", "rs", "tXT", "TxT", "ZIP"] {
        bump_facet(&mut exts, key)?;
    }
    let output = top_facet_list(&exts, 2, alloc)?;
    let entries = output.as_list().unwrap_or_default();
    assert_eq!(entries.len(), 2);
    for (entry, name) in entries.iter().zip(["rs", "txt"]) {
        assert_eq!(entry.get("name").and_then(Value::as_str), Some(name));
        assert_eq!(entry.get("count").and_then(Value::as_u64), Some(2));
    }
    Ok(())
}

fn hit_to_value<'a>(hit: &RankedHit<'_>, alloc: SharedAlloc<'a>) -> RenderValue<'a> {
    let mut m = DataMap::new_in(alloc);
    insert_text(&mut m, "kind", if hit.kind == EntryKind::Dir { "dir" } else { "file" }, alloc)?;
    insert_text(&mut m, "path", hit.rel_path.as_str(), alloc)?;
    insert_text(&mut m, "project", hit.project_bucket.as_str(), alloc)?;
    insert_text(&mut m, "script", hit.script.as_str(), alloc)?;
    insert_val(&mut m, "score", Value::Float(round2(hit.score)), alloc)?;
    let b = hit.breakdown;
    insert_val(&mut m, "lexical", Value::Float(round2(b.lexical)), alloc)?;
    insert_val(&mut m, "frecency", Value::Float(round2(b.frecency)), alloc)?;
    insert_val(&mut m, "navboost_vote", Value::Float(round2(b.navboost_vote)), alloc)?;
    insert_val(&mut m, "authority", Value::Float(round2(b.authority)), alloc)?;
    insert_val(&mut m, "rrf", Value::Float(round2(b.rrf)), alloc)?;
    insert_val(&mut m, "total", Value::Float(round2(b.total)), alloc)?;
    let tbuf = tags_text(hit.tags)?;
    insert_text(&mut m, "match", tbuf.as_str(), alloc)?;
    if let Some(first) = hit.snippets.first() {
        insert_u64(&mut m, "line", u64::from(first.line_no), alloc)?;
        insert_text(&mut m, "snippet", first.text.as_str(), alloc)?;
    }
    if hit.folded_similar > 0 {
        insert_u64(&mut m, "folded_similar", u64::from(hit.folded_similar), alloc)?;
    }
    Ok(Value::Map(m))
}

#[inline]
fn round2(x: f32) -> f64 {
    if !x.is_finite() {
        return 0.0;
    }
    // Match saturating i64 truncation. Both endpoints round to ±2^63 in f64.
    const LIMIT: f32 = 9_223_372_036_854_775_808.0;
    let scaled = (x * 100.0 + if x >= 0.0 { 0.5 } else { -0.5 }).clamp(-LIMIT, LIMIT);
    f64::from(scaled - scaled % 1.0) / 100.0
}

// One path tag, content, navboost and one match qualifier fit in 32 bytes.
fn tags_text(tags: MatchTags) -> Result<FixedString<32>, fmt::Error> {
    let mut out = FixedString::new();
    let mut first = true;
    let mut push = |label: &str| -> fmt::Result {
        if !first {
            out.write_char('+')?;
        }
        out.write_str(label)?;
        first = false;
        Ok(())
    };
    if tags.matched_dir {
        push("dir")?;
    } else if tags.matched_name {
        push("name")?;
    } else if tags.matched_path {
        push("path")?;
    }
    if tags.matched_content {
        push("content")?;
    }
    if tags.matched_navboost {
        push("navboost")?;
    }
    if tags.has_phrase {
        push("phrase")?;
    } else if tags.has_exact_token {
        push("exact")?;
    } else if tags.prefix_only {
        push("prefix")?;
    }
    Ok(out)
}

pub(crate) fn insert_val<'a>(
    map: &mut DataMap<SharedAlloc<'a>>,
    key: &str,
    val: Value<SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
) -> Result<(), RenderError<'a>> {
    let key = OwnString::try_from_str_in(key, alloc)?;
    map.insert_new(key, val).map_err(|taken| RenderError::Duplicate(taken.key))
}

pub(crate) fn insert_text<'a>(
    map: &mut DataMap<SharedAlloc<'a>>,
    key: &str,
    text: &str,
    alloc: SharedAlloc<'a>,
) -> Result<(), RenderError<'a>> {
    let value = OwnString::try_from_str_in(text, alloc)?;
    insert_val(map, key, Value::Text(value), alloc)
}

pub(crate) fn insert_u64<'a>(
    map: &mut DataMap<SharedAlloc<'a>>,
    key: &str,
    n: u64,
    alloc: SharedAlloc<'a>,
) -> Result<(), RenderError<'a>> {
    insert_val(map, key, Value::Int(Int::from_u64(n)), alloc)
}

/// Builds a clean, safe filename slug for the overflow spill file (e.g. `bfind-insta-story-a1b2c3.txt`).
pub fn try_spill_filename<'a>(query: &str, root: &str, alloc: SharedAlloc<'a>) -> Rendered<'a> {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(query.as_bytes());
    hasher.update(b"\0");
    hasher.update(root.as_bytes());
    let hex_bytes = hasher.finalize();

    let mut out = Output(OwnString::new_in(alloc));
    out.write_str("bfind-")?;
    let mut slug_len = 0usize;
    let mut last_dash = true;
    for &b in query.as_bytes() {
        if slug_len >= 28 {
            break;
        }
        let f = crate::tokenize::fold_ascii(b);
        if f.is_ascii_alphanumeric() {
            out.write_char(char::from(f))?;
            slug_len += 1;
            last_dash = false;
        } else if !last_dash {
            out.write_char('-')?;
            slug_len += 1;
            last_dash = true;
        }
    }
    if !last_dash {
        out.write_char('-')?;
    }
    for b in hex_bytes.iter().take(4) {
        write!(out, "{b:02x}")?;
    }
    out.write_str(".txt")?;
    Ok(out.0)
}
