//! Strongly typed numeric and relative-time range filters and unit parsers.
//!
//! Supports comparison operators (`<`, `<=`, `>`, `>=`, `=`), inclusive ranges (`a..b`, `a..=b`),
//! half-open ranges (`..b`, `a..`), exact values, and domain units:
//! - Sizes: `b`, `kb`/`k`/`kib`, `mb`/`m`/`mib`, `gb`/`g`/`gib`, `tb`/`t`/`tib` (including decimals like `1.5mb`)
//! - Relative age (`mtime:`): `s`/`sec`, `m`/`min`, `h`/`hr`/`hour`, `d`/`day`, `w`/`week`, `mo`/`month`, `y`/`year`
//! - Durations (`duration:`): `s`, `m`, `h`, plus `MM:SS` / `HH:MM:SS`
//! - Resolutions (`res:`): `480p`/`sd`, `720p`/`hd`, `1080p`/`fhd`, `1440p`/`qhd`/`2k`, `2160p`/`uhd`/`4k`, `4320p`/`8k`, or raw pixels
//! - Dimensions (`width:`, `height:`): integer pixels with optional `px`/`p` suffix
//! - Depth & pages: unsigned integers

use crate::error::ParseError;

// Leave room for separated digits, decimal units and both endpoints.
const MAX_RANGE_BYTES: usize = 256;

/// Closed, half-open, or open numeric range over `T`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NumRange<T> {
    pub min: Option<T>,
    pub max: Option<T>,
    pub min_inclusive: bool,
    pub max_inclusive: bool,
}

impl<T: Copy + Ord> NumRange<T> {
    /// Exact equality range `[v, v]`.
    #[inline]
    pub const fn exact(v: T) -> Self {
        Self { min: Some(v), max: Some(v), min_inclusive: true, max_inclusive: true }
    }

    /// Strict lower bound `(v, +inf)`.
    #[inline]
    pub const fn gt(v: T) -> Self {
        Self { min: Some(v), max: None, min_inclusive: false, max_inclusive: false }
    }

    /// Inclusive lower bound `[v, +inf)`.
    #[inline]
    pub const fn gte(v: T) -> Self {
        Self { min: Some(v), max: None, min_inclusive: true, max_inclusive: false }
    }

    /// Strict upper bound `(-inf, v)`.
    #[inline]
    pub const fn lt(v: T) -> Self {
        Self { min: None, max: Some(v), min_inclusive: false, max_inclusive: false }
    }

    /// Inclusive upper bound `(-inf, v]`.
    #[inline]
    pub const fn lte(v: T) -> Self {
        Self { min: None, max: Some(v), min_inclusive: false, max_inclusive: true }
    }

    /// Closed interval `[lo, hi]`.
    #[inline]
    pub const fn between(lo: T, hi: T) -> Self {
        Self { min: Some(lo), max: Some(hi), min_inclusive: true, max_inclusive: true }
    }

    /// Returns true if `value` lies within this range.
    #[inline]
    pub fn matches(&self, value: T) -> bool {
        let low_ok = match self.min {
            None => true,
            Some(lo) if self.min_inclusive => value >= lo,
            Some(lo) => value > lo,
        };
        let high_ok = match self.max {
            None => true,
            Some(hi) if self.max_inclusive => value <= hi,
            Some(hi) => value < hi,
        };
        low_ok && high_ok
    }

    /// Returns true if no value of `T` can satisfy this range (e.g. `min > max`).
    #[inline]
    pub fn is_contradictory(&self) -> bool {
        match (self.min, self.max) {
            (Some(lo), Some(hi)) => lo > hi || (lo == hi && (!self.min_inclusive || !self.max_inclusive)),
            (None, _) | (Some(_), None) => false,
        }
    }
}

/// Relative modification-time filter expressed in age seconds (`now_secs - mtime_secs`).
///
/// For example:
/// - `mtime:<7d` matches files modified less than 7 days ago (`age_secs < 604_800`).
/// - `mtime:>30d` matches files older than 30 days (`age_secs > 2_592_000`).
/// - `mtime:24h..7d` matches files between 24 hours and 7 days old.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimeRange {
    pub age_secs: NumRange<u64>,
}

impl TimeRange {
    #[inline]
    pub const fn from_age_secs(age_secs: NumRange<u64>) -> Self {
        Self { age_secs }
    }

    /// Evaluates against a precomputed age in seconds.
    #[inline]
    pub fn matches_age_secs(&self, age_secs: u64) -> bool {
        self.age_secs.matches(age_secs)
    }

    /// Evaluates against a file's Unix timestamp (`mtime_secs`) and an injected clock (`now_secs`).
    #[inline]
    pub fn matches_timestamp(&self, mtime_secs: u64, now_secs: u64) -> bool {
        self.age_secs.matches(now_secs.saturating_sub(mtime_secs))
    }
}

/// Domain-typed range filters supported in both human and LLM query modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeFilter {
    /// File byte size (`size:>1mb`, `size:10kb..2mb`, `size:<500b`).
    Size(NumRange<u64>),
    /// Relative modification age (`mtime:<7d`, `mtime:<24h`, `mtime:>30d`).
    Mtime(TimeRange),
    /// Directory traversal depth (`depth:<=3`, `depth:1..4`).
    Depth(NumRange<u32>),
    /// Media duration in seconds (`duration:>30s`, `duration:10s..2m`).
    Duration(NumRange<u64>),
    /// Standard vertical resolution (`res:>=1080p`, `res:4k`).
    Resolution(NumRange<u32>),
    /// Explicit pixel width (`width:>=1920`).
    Width(NumRange<u32>),
    /// Explicit pixel height (`height:>=1080`).
    Height(NumRange<u32>),
    /// Document/PDF page count (`pages:>5`, `pages:1..20`).
    Pages(NumRange<u32>),
}

impl RangeFilter {
    /// Canonical lowercase field prefix name for diagnostics and AST explanation.
    #[inline]
    pub const fn field_name(&self) -> &'static str {
        match self {
            Self::Size(_) => "size",
            Self::Mtime(_) => "mtime",
            Self::Depth(_) => "depth",
            Self::Duration(_) => "duration",
            Self::Resolution(_) => "res",
            Self::Width(_) => "width",
            Self::Height(_) => "height",
            Self::Pages(_) => "pages",
        }
    }
}

/// Generic range parser parameterized by a unit-specific scalar parser.
fn parse_generic_range<T: Copy + Ord>(
    raw: &str,
    offset: usize,
    field: &'static str,
    parse_atom: impl Fn(&str) -> Option<T>,
) -> Result<NumRange<T>, ParseError> {
    if raw.len() > MAX_RANGE_BYTES {
        return Err(ParseError::InvalidRange { offset, field, reason: "range exceeds 256 bytes" });
    }
    let s = raw.trim();
    if s.is_empty() {
        return Err(ParseError::InvalidRange { offset, field, reason: "empty range expression" });
    }

    // Comparison prefix operators: `>=`, `<=`, `>`, `<`, `=`.
    if let Some(rest) = s.strip_prefix(">=") {
        let v = parse_atom(rest.trim())
            .ok_or(ParseError::InvalidRange { offset, field, reason: "invalid lower bound after '>='" })?;
        return Ok(NumRange::gte(v));
    }
    if let Some(rest) = s.strip_prefix("<=") {
        let v = parse_atom(rest.trim())
            .ok_or(ParseError::InvalidRange { offset, field, reason: "invalid upper bound after '<='" })?;
        return Ok(NumRange::lte(v));
    }
    if let Some(rest) = s.strip_prefix('>') {
        let v = parse_atom(rest.trim())
            .ok_or(ParseError::InvalidRange { offset, field, reason: "invalid lower bound after '>'" })?;
        return Ok(NumRange::gt(v));
    }
    if let Some(rest) = s.strip_prefix('<') {
        let v = parse_atom(rest.trim())
            .ok_or(ParseError::InvalidRange { offset, field, reason: "invalid upper bound after '<'" })?;
        return Ok(NumRange::lt(v));
    }
    if let Some(rest) = s.strip_prefix('=') {
        let v = parse_atom(rest.trim())
            .ok_or(ParseError::InvalidRange { offset, field, reason: "invalid value after '='" })?;
        return Ok(NumRange::exact(v));
    }

    // Interval syntax: `a..=b`, `a..b`, `..=b`, `..b`, `a..`.
    if let Some((left_raw, tail)) = s.split_once("..") {
        let left = left_raw.trim();
        let right = tail.strip_prefix('=').unwrap_or(tail).trim();
        if (tail.starts_with('=') && right.is_empty()) || right.starts_with('.') {
            return Err(ParseError::InvalidRange { offset, field, reason: "invalid range end" });
        }
        if left.is_empty() && right.is_empty() {
            return Err(ParseError::InvalidRange { offset, field, reason: "range '..' requires at least one bound" });
        }
        let min = if left.is_empty() {
            None
        } else {
            Some(parse_atom(left).ok_or(ParseError::InvalidRange {
                offset,
                field,
                reason: "invalid range start",
            })?)
        };
        let max = if right.is_empty() {
            None
        } else {
            Some(parse_atom(right).ok_or(ParseError::InvalidRange {
                offset,
                field,
                reason: "invalid range end",
            })?)
        };
        let range = NumRange {
            min,
            max,
            min_inclusive: min.is_some(),
            max_inclusive: max.is_some(),
        };
        if range.is_contradictory() {
            return Err(ParseError::InvalidRange {
                offset,
                field,
                reason: "range minimum exceeds maximum",
            });
        }
        return Ok(range);
    }

    // Bare exact value.
    let v = parse_atom(s)
        .ok_or(ParseError::InvalidRange { offset, field, reason: "unrecognized value or unit" })?;
    Ok(NumRange::exact(v))
}

/// Splits `s` into a leading numeric prefix (`[0-9._]`) and a trailing unit suffix.
fn split_number_and_unit(s: &str) -> Option<(&str, &str)> {
    let idx = s
        .char_indices()
        .find(|&(_, ch)| !(ch.is_ascii_digit() || ch == '.' || ch == '_'))
        .map_or(s.len(), |(i, _)| i);
    s.split_at_checked(idx)
}

/// Parses a non-negative unsigned decimal number multiplied by `unit_scale` using pure integer math
/// (avoids float rounding errors on `u64` byte sizes and handles `1.5mb` cleanly).
fn parse_scaled_u64(num_str: &str, unit_scale: u64) -> Option<u64> {
    if num_str.is_empty() {
        return None;
    }
    let mut parts = num_str.split('.');
    let int_part = parts.next()?;
    let frac_part = parts.next();
    if parts.next().is_some() {
        return None;
    }
    if frac_part == Some("") || (int_part.is_empty() && frac_part.is_none()) {
        return None;
    }

    let whole: u64 = if int_part.is_empty() {
        0
    } else {
        parse_u64_digits(int_part)?
    };
    let whole_scaled = whole.checked_mul(unit_scale)?;

    let frac_scaled: u64 = match frac_part {
        None => 0,
        Some(frac) => {
            if !valid_digits(frac) {
                return None;
            }
            // Right-to-left decimal multiplication. The carry stays below unit_scale,
            // so even a long fractional part never needs a power-of-ten denominator.
            let mut carry = 0_u128;
            for ch in frac.chars().rev().filter(|&ch| ch != '_') {
                carry = (u128::from(ch.to_digit(10)?) * u128::from(unit_scale) + carry) / 10;
            }
            u64::try_from(carry).ok()?
        }
    };

    whole_scaled.checked_add(frac_scaled)
}

fn valid_digits(s: &str) -> bool {
    !s.is_empty() && !s.starts_with('_') && !s.ends_with('_') && !s.contains("__")
        && s.bytes().all(|b| b.is_ascii_digit() || b == b'_')
}

fn parse_u64_digits(s: &str) -> Option<u64> {
    if !valid_digits(s) {
        return None;
    }
    let mut acc: u64 = 0;
    for ch in s.chars().filter(|&ch| ch != '_') {
        let d = ch.to_digit(10)?;
        acc = acc.checked_mul(10)?.checked_add(u64::from(d))?;
    }
    Some(acc)
}

fn parse_u32_digits(s: &str) -> Option<u32> {
    parse_u64_digits(s).and_then(|v| u32::try_from(v).ok())
}

fn eq_ci(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
}

/// Parses a single size atom (e.g. `500b`, `10kb`, `1.5mb`, `2gb`) into bytes.
pub fn parse_size_bytes(raw: &str) -> Option<u64> {
    if raw.len() > MAX_RANGE_BYTES {
        return None;
    }
    let (num, unit) = split_number_and_unit(raw.trim())?;
    let scale: u64 = if unit.is_empty() || eq_ci(unit, "b") || eq_ci(unit, "byte") || eq_ci(unit, "bytes") {
        1
    } else if eq_ci(unit, "k") || eq_ci(unit, "kb") || eq_ci(unit, "kib") {
        1024
    } else if eq_ci(unit, "m") || eq_ci(unit, "mb") || eq_ci(unit, "mib") {
        1024 * 1024
    } else if eq_ci(unit, "g") || eq_ci(unit, "gb") || eq_ci(unit, "gib") {
        1024 * 1024 * 1024
    } else if eq_ci(unit, "t") || eq_ci(unit, "tb") || eq_ci(unit, "tib") {
        1024u64 * 1024 * 1024 * 1024
    } else {
        return None;
    };
    parse_scaled_u64(num, scale)
}

/// Parses a single duration/age atom (e.g. `30s`, `2m`, `24h`, `7d`, `2w`, `1mo`, `1y`, or `MM:SS` / `HH:MM:SS`) into seconds.
pub fn parse_seconds_atom(raw: &str, allow_calendar_units: bool) -> Option<u64> {
    if raw.len() > MAX_RANGE_BYTES {
        return None;
    }
    let s = raw.trim();
    if s.is_empty() {
        return None;
    }

    // Support `MM:SS` and `HH:MM:SS` clock durations (e.g. `duration:1:30..5:00`).
    if s.contains(':') {
        let mut iter = s.split(':');
        let a = parse_u64_digits(iter.next()?)?;
        let b = parse_u64_digits(iter.next()?)?;
        if b >= 60 {
            return None;
        }
        return match (iter.next(), iter.next()) {
            (None, _) => a.checked_mul(60)?.checked_add(b),
            (Some(c_str), None) => {
                let c = parse_u64_digits(c_str)?;
                if c >= 60 {
                    return None;
                }
                a.checked_mul(3600)?.checked_add(b.checked_mul(60)?)?.checked_add(c)
            }
            (Some(_), Some(_)) => None,
        };
    }

    let (num, unit) = split_number_and_unit(s)?;
    let scale: u64 = if unit.is_empty() || eq_ci(unit, "s") || eq_ci(unit, "sec") || eq_ci(unit, "secs") {
        1
    } else if eq_ci(unit, "m") || eq_ci(unit, "min") || eq_ci(unit, "mins") {
        60
    } else if eq_ci(unit, "h") || eq_ci(unit, "hr") || eq_ci(unit, "hrs") || eq_ci(unit, "hour") || eq_ci(unit, "hours")
    {
        3600
    } else if allow_calendar_units && (eq_ci(unit, "d") || eq_ci(unit, "day") || eq_ci(unit, "days")) {
        86_400
    } else if allow_calendar_units && (eq_ci(unit, "w") || eq_ci(unit, "wk") || eq_ci(unit, "week") || eq_ci(unit, "weeks")) {
        7 * 86_400
    } else if allow_calendar_units && (eq_ci(unit, "mo") || eq_ci(unit, "mon") || eq_ci(unit, "month") || eq_ci(unit, "months")) {
        30 * 86_400
    } else if allow_calendar_units && (eq_ci(unit, "y") || eq_ci(unit, "yr") || eq_ci(unit, "year") || eq_ci(unit, "years")) {
        365 * 86_400
    } else {
        return None;
    };
    parse_scaled_u64(num, scale)
}

/// Parses a single vertical resolution atom (`1080p`, `720p`, `4k`, `8k`, `fhd`, `uhd`, `2160`) into vertical pixels.
pub fn parse_resolution_atom(raw: &str) -> Option<u32> {
    if raw.len() > MAX_RANGE_BYTES {
        return None;
    }
    let s = raw.trim();
    if eq_ci(s, "sd") {
        return Some(480);
    }
    if eq_ci(s, "hd") {
        return Some(720);
    }
    if eq_ci(s, "fhd") {
        return Some(1080);
    }
    if eq_ci(s, "qhd") || eq_ci(s, "2k") {
        return Some(1440);
    }
    if eq_ci(s, "uhd") || eq_ci(s, "4k") {
        return Some(2160);
    }
    if eq_ci(s, "8k") {
        return Some(4320);
    }
    let (num, unit) = split_number_and_unit(s)?;
    if unit.is_empty() || eq_ci(unit, "p") || eq_ci(unit, "px") {
        return parse_u32_digits(num);
    }
    None
}

/// Parses a pixel dimension atom (`1920`, `1920px`, `1080p`).
fn parse_dimension_atom(raw: &str) -> Option<u32> {
    let (num, unit) = split_number_and_unit(raw.trim())?;
    if unit.is_empty() || eq_ci(unit, "px") || eq_ci(unit, "p") {
        parse_u32_digits(num)
    } else {
        None
    }
}

/// Parses `size:` range (`>1mb`, `10kb..2mb`, `<500b`).
pub fn parse_size_range(raw: &str, offset: usize) -> Result<NumRange<u64>, ParseError> {
    parse_generic_range(raw, offset, "size", parse_size_bytes)
}

/// Parses `mtime:` range (`<7d`, `<24h`, `>30d`, `1h..7d`).
pub fn parse_mtime_range(raw: &str, offset: usize) -> Result<TimeRange, ParseError> {
    let age_secs = parse_generic_range(raw, offset, "mtime", |atom| parse_seconds_atom(atom, true))?;
    Ok(TimeRange::from_age_secs(age_secs))
}

/// Parses `depth:` range (`<=3`, `1..4`, `3`).
pub fn parse_depth_range(raw: &str, offset: usize) -> Result<NumRange<u32>, ParseError> {
    parse_generic_range(raw, offset, "depth", parse_u32_digits)
}

/// Parses `duration:` range (`>30s`, `10s..2m`, `1:30..5:00`).
pub fn parse_duration_range(raw: &str, offset: usize) -> Result<NumRange<u64>, ParseError> {
    parse_generic_range(raw, offset, "duration", |atom| parse_seconds_atom(atom, true))
}

/// Parses `res:` range (`>=1080p`, `4k`, `720p..4k`).
pub fn parse_resolution_range(raw: &str, offset: usize) -> Result<NumRange<u32>, ParseError> {
    parse_generic_range(raw, offset, "res", parse_resolution_atom)
}

/// Parses `width:` or `height:` range (`>=1920`, `1080..2160`).
pub fn parse_dimension_range(
    raw: &str,
    offset: usize,
    field: &'static str,
) -> Result<NumRange<u32>, ParseError> {
    parse_generic_range(raw, offset, field, parse_dimension_atom)
}

/// Parses `pages:` range (`>5`, `1..20`).
pub fn parse_pages_range(raw: &str, offset: usize) -> Result<NumRange<u32>, ParseError> {
    parse_generic_range(raw, offset, "pages", parse_u32_digits)
}
