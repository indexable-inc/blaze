//! Zero-allocation `#![no_std]` output formatters for `blaze-bench`:
//! - [`format_blaze_tab`]: canonical LLM/CI-first `blaze-tab` tabular output (`[[cols]; [rows]]`,
//!   using `_` for absent silicon deltas).
//! - [`format_markdown_table`]: crisp GitHub PR / `$GITHUB_STEP_SUMMARY` Markdown summary table
//!   with speedup %, confidence interval, p-value, code-bytes delta, static silicon uop/latency
//!   delta, and final gate verdict.
//!
//! Uses a fixed-capacity ASCII byte buffer [`ReportBuf`] with zero `core::fmt`, zero heap
//! allocation, zero `as` casts, and zero panics.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use crate::harness::BenchRunResult;
use crate::math::{f64_to_i64_floor, f64_to_i64_round, fabs, u64_to_f64};
use crate::stats::BenchVerdict;

/// One named benchmark entry rendered by [`format_blaze_tab`] and [`format_markdown_table`].
#[derive(Clone, Copy, Debug)]
pub struct BenchReportRow<'a> {
    pub name: &'a str,
    pub result: &'a BenchRunResult,
}

/// Fixed-capacity UTF-8 text buffer written without heap allocation or `core::fmt`.
#[derive(Clone, Copy, Debug)]
pub struct ReportBuf<const N: usize> {
    bytes: [u8; N],
    len: usize,
    truncated: bool,
}

impl<const N: usize> ReportBuf<N> {
    /// Creates an empty report buffer.
    pub const fn new() -> Self {
        Self { bytes: [0u8; N], len: 0, truncated: false }
    }

    /// Number of valid UTF-8 bytes written so far.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if zero bytes have been written.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// True if any write exceeded capacity `N`.
    #[inline]
    pub const fn is_truncated(&self) -> bool {
        self.truncated
    }

    /// Valid UTF-8 view of the formatted report (truncation always stops on a UTF-8 boundary).
    #[inline]
    pub fn as_str(&self) -> &str {
        let Some(bytes) = self.bytes.get(..self.len) else { return "" };
        match core::str::from_utf8(bytes) {
            Ok(s) => s,
            Err(_) => "",
        }
    }

    #[inline]
    fn push_byte(&mut self, b: u8) {
        if self.truncated {
            return;
        }
        if let Some(slot) = self.bytes.get_mut(self.len) {
            *slot = b;
            self.len = self.len.strict_add(1);
        } else {
            self.truncated = true;
        }
    }

    fn push_str(&mut self, s: &str) {
        if self.truncated {
            return;
        }
        let bytes = s.as_bytes();
        let end = self.len.saturating_add(bytes.len());
        if let Some(dst) = self.bytes.get_mut(self.len..end) {
            dst.copy_from_slice(bytes);
            self.len = end;
            return;
        }
        // Preserve UTF-8 validity even when truncating mid-string.
        let mut char_buf = [0u8; 4];
        for ch in s.chars() {
            let encoded = ch.encode_utf8(&mut char_buf).as_bytes();
            if self.len.saturating_add(encoded.len()) > N {
                break;
            }
            for &b in encoded {
                self.push_byte(b);
            }
        }
        self.truncated = true;
    }

    fn push_unsigned(&mut self, value: impl Into<u128>) {
        let mut n = value.into();
        if n == 0 {
            self.push_byte(b'0');
            return;
        }
        let mut tmp = [0u8; 39];
        let mut count = 0usize;
        for slot in &mut tmp {
            let digit = n % 10;
            *slot = b'0' | match u8::try_from(digit) {
                Ok(d) => d,
                Err(_) => 0,
            };
            n /= 10;
            count = count.strict_add(1);
            if n == 0 {
                break;
            }
        }
        for &digit in tmp.iter().take(count).rev() {
            self.push_byte(digit);
        }
    }

    fn push_i64_signed(&mut self, n: i64, always_plus: bool) {
        if n < 0 {
            self.push_byte(b'-');
            self.push_unsigned(n.unsigned_abs());
        } else {
            if always_plus && n > 0 {
                self.push_byte(b'+');
            }
            self.push_unsigned(n.unsigned_abs());
        }
    }

    /// Formats `val` with fixed `decimals` digits (`2` or `6`), optional leading `+` for positive.
    fn push_fixed(&mut self, val: f64, decimals: u32, always_plus: bool) {
        if val.is_nan() {
            self.push_str("nan");
            return;
        }
        if val.is_infinite() {
            if val < 0.0 {
                self.push_str("-inf");
            } else {
                self.push_str("inf");
            }
            return;
        }
        let scale_u64 = match decimals {
            2 => 100u64,
            4 => 10_000u64,
            6 => 1_000_000u64,
            _ => 100u64,
        };
        // All doubles from 2^52 up are integral. Even a valid u64 timing
        // (or its percentage change) can exceed i64 before decimal scaling.
        let magnitude = fabs(val);
        let (whole, frac) = if magnitude >= 4_503_599_627_370_496.0 {
            let bits = magnitude.to_bits();
            let shift = (bits >> 52).strict_sub(1023 + 52);
            let Ok(shift @ 0..=75) = u32::try_from(shift) else {
                self.push_str("overflow");
                return;
            };
            let mantissa = (bits & 0x000f_ffff_ffff_ffff) | (1u64 << 52);
            (u128::from(mantissa).strict_shl(shift), 0)
        } else {
            // Scaling the whole number can lose low integer bits even below 2^52.
            let integer = f64_to_i64_floor(magnitude).unsigned_abs();
            let fraction = magnitude - u64_to_f64(integer);
            let rounded = f64_to_i64_round(fraction * u64_to_f64(scale_u64)).unsigned_abs();
            (u128::from(integer).strict_add(u128::from(rounded / scale_u64)), rounded % scale_u64)
        };
        let nonzero = whole != 0 || frac != 0;
        let is_neg = val < 0.0 && nonzero;
        if is_neg {
            self.push_byte(b'-');
        } else if always_plus && nonzero {
            self.push_byte(b'+');
        }
        self.push_unsigned(whole);
        self.push_byte(b'.');

        // Zero-pad fractional part to `decimals` digits.
        let mut div = scale_u64 / 10;
        while div > 0 {
            let d = (frac / div) % 10;
            self.push_byte(
                b'0' | match u8::try_from(d) {
                    Ok(v) => v,
                    Err(_) => 0,
                },
            );
            div /= 10;
        }
    }

    /// Writes a `blaze-tab` text cell: bare when safe identifier/path, double-quoted otherwise.
    fn push_tab_text(&mut self, s: &str) {
        if is_bare_tab_ident(s) {
            self.push_str(s);
            return;
        }
        self.push_byte(b'"');
        let mut char_buf = [0u8; 4];
        for ch in s.chars() {
            match ch {
                '"' => self.push_str("\\\""),
                '\\' => self.push_str("\\\\"),
                '\n' => self.push_str("\\n"),
                '\r' => self.push_str("\\r"),
                '\t' => self.push_str("\\t"),
                _ => self.push_str(ch.encode_utf8(&mut char_buf)),
            }
        }
        self.push_byte(b'"');
    }

    /// Writes a Markdown cell escaping pipe characters and newlines.
    fn push_md_text(&mut self, s: &str) {
        let mut char_buf = [0u8; 4];
        for ch in s.chars() {
            match ch {
                '|' => self.push_str("\\|"),
                '\n' | '\r' => self.push_byte(b' '),
                _ => self.push_str(ch.encode_utf8(&mut char_buf)),
            }
        }
    }
}

impl<const N: usize> Default for ReportBuf<N> {
    fn default() -> Self {
        Self::new()
    }
}

fn is_bare_tab_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if matches!(s, "null" | "true" | "false" | "inf" | "nan" | "_") {
        return false;
    }
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    for &b in bytes {
        if !(b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'/' | b':' | b'-')) {
            return false;
        }
    }
    true
}

/// Formats `rows` as canonical `blaze-tab` tabular data for LLM and CI machine parsing.
///
/// Absent silicon deltas are encoded with the `blaze-tab` absent sentinel `_`.
pub fn format_blaze_tab<const N: usize>(rows: &[BenchReportRow<'_>]) -> ReportBuf<N> {
    let mut out = ReportBuf::<N>::new();
    out.push_str(
        "[[name verdict speedup_pct ci_low_pct ci_high_pct p_value baseline_ns candidate_ns pairs batch_iters uops_delta latency_delta code_bytes_delta];",
    );
    for row in rows {
        let s = &row.result.stats;
        out.push_str("\n  [");
        out.push_tab_text(row.name);
        out.push_byte(b' ');
        out.push_str(s.verdict.as_str());
        out.push_byte(b' ');
        out.push_fixed(s.speedup_pct, 2, false);
        out.push_byte(b' ');
        out.push_fixed(s.ci.lower_speedup_pct, 2, false);
        out.push_byte(b' ');
        out.push_fixed(s.ci.upper_speedup_pct, 2, false);
        out.push_byte(b' ');
        out.push_fixed(s.wilcoxon.two_sided_p, 6, false);
        out.push_byte(b' ');
        out.push_fixed(s.baseline_median_ns, 2, false);
        out.push_byte(b' ');
        out.push_fixed(s.candidate_median_ns, 2, false);
        out.push_byte(b' ');
        out.push_unsigned(match u64::try_from(s.pair_count) {
            Ok(v) => v,
            Err(_) => u64::MAX,
        });
        out.push_byte(b' ');
        out.push_unsigned(row.result.batch_iters);
        out.push_byte(b' ');
        match s.silicon_delta {
            Some(delta) => {
                out.push_i64_signed(delta.uops_delta, false);
                out.push_byte(b' ');
                out.push_i64_signed(delta.critical_path_delta, false);
                out.push_byte(b' ');
                out.push_i64_signed(delta.code_bytes_delta, false);
            }
            None => {
                out.push_str("_ _ _");
            }
        }
        out.push_byte(b']');
    }
    out.push_str("]\n");
    out
}

/// Formats `rows` as a crisp Markdown PR / `$GITHUB_STEP_SUMMARY` comparison table.
pub fn format_markdown_table<const N: usize>(rows: &[BenchReportRow<'_>]) -> ReportBuf<N> {
    let mut out = ReportBuf::<N>::new();
    let uniform_ci_bps = uniform_confidence_bps(rows);
    out.push_str("| Benchmark | Speedup | ");
    match uniform_ci_bps {
        Some(bps) if bps % 100 == 0 => {
            out.push_unsigned(u64::from(bps / 100));
            out.push_str("% CI");
        }
        Some(bps) => {
            out.push_fixed(f64::from(bps) / 100.0, 2, false);
            out.push_str("% CI");
        }
        None => {
            out.push_str("CI");
        }
    }
    out.push_str(
        " | p-value | Baseline (ns) | Candidate (ns) | Code Bytes | Silicon (uops / lat) | Verdict |\n",
    );
    out.push_str(
        "|---|---:|---:|---:|---:|---:|---:|---:|---|\n",
    );
    for row in rows {
        let s = &row.result.stats;
        out.push_str("| `");
        out.push_md_text(row.name);
        out.push_str("` | ");
        out.push_fixed(s.speedup_pct, 2, true);
        out.push_str("% | [");
        out.push_fixed(s.ci.lower_speedup_pct, 2, true);
        out.push_str("%, ");
        out.push_fixed(s.ci.upper_speedup_pct, 2, true);
        out.push_str("%] | ");
        if s.wilcoxon.two_sided_p < 0.000_001 {
            out.push_str("<0.000001");
        } else {
            out.push_fixed(s.wilcoxon.two_sided_p, 6, false);
        }
        out.push_str(" | ");
        out.push_fixed(s.baseline_median_ns, 2, false);
        out.push_str(" | ");
        out.push_fixed(s.candidate_median_ns, 2, false);
        out.push_str(" | ");
        match s.silicon_delta {
            Some(delta) => {
                out.push_i64_signed(delta.code_bytes_delta, true);
                out.push_str(" B | ");
                out.push_i64_signed(delta.uops_delta, true);
                out.push_str(" / ");
                out.push_i64_signed(delta.critical_path_delta, true);
                out.push_str(" cyc | ");
            }
            None => {
                out.push_str("n/a | n/a | ");
            }
        }
        let badge = match s.verdict {
            BenchVerdict::Faster => "**PASS (Faster)**",
            BenchVerdict::Equivalent => "PASS (Equivalent)",
            BenchVerdict::Slower => "**FAIL (Slower)**",
            BenchVerdict::Inconclusive => "HOLD (Inconclusive)",
        };
        out.push_str(badge);
        out.push_str(" |\n");
    }
    out
}

fn uniform_confidence_bps(rows: &[BenchReportRow<'_>]) -> Option<u32> {
    let first = rows.first()?.result.stats.ci.confidence_level_bps;
    for row in rows {
        if row.result.stats.ci.confidence_level_bps != first {
            return None;
        }
    }
    Some(first)
}

#[cfg(test)]
#[test]
fn fixed_preserves_large_integers_and_carries_fractional_rounding() {
    let mut buf = ReportBuf::<64>::new();
    buf.push_fixed(4_503_599_627_370_495.0, 2, false);
    buf.push_byte(b' ');
    buf.push_fixed(-1.999, 2, false);
    buf.push_byte(b' ');
    buf.push_fixed(1.125, 2, false);
    assert_eq!(buf.as_str(), "4503599627370495.00 -2.00 1.13");
}

#[cfg(test)]
#[test]
fn wide_times_and_percentages_do_not_clip_to_scaled_i64() {
    let mut buf = ReportBuf::<80>::new();
    let max_time = crate::math::u64_to_f64(u64::MAX);
    buf.push_fixed(max_time, 2, false);
    buf.push_byte(b' ');
    buf.push_fixed(-100.0 * max_time, 2, true);
    assert_eq!(buf.as_str(), "18446744073709551616.00 -1844674407370955161600.00");
}

#[cfg(test)]
#[test]
fn truncated_report_retains_only_a_utf8_prefix() {
    let mut buf = ReportBuf::<4>::new();
    buf.push_str("ab🦀");
    buf.push_byte(b'x');
    buf.push_str("y");
    assert!(buf.is_truncated());
    assert_eq!(buf.as_str(), "ab");
}
