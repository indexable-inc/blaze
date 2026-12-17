//! Blaze's clean terminal display & layout rendering library (`blaze-report::ui`).
//!
//! Replaces raw unwrapped CLI stderr walls with:
//! - **Human-readable units**: `fmt_bytes` (`705.8 MiB`, `2.97 GiB`), `fmt_count` (`1,234`),
//!   `fmt_duration_ns` (`452 µs`, `4.02 s`), `fmt_rate_per_core` (`143.1 MB/s/core`), and
//!   `fmt_delta_pct` (`-94.2%`).
//! - **ANSI-aware word wrapping** (`wrap_words`): wraps at words with hanging indents.
//! - **Collapsible `NoticeGroup`**: turns N repetitive notices (such as multiple stale cache
//!   stores) into one crisp summary block with a single action hint.
//! - **Aligned `Table`** & **styled `RunFooter`** using [`crate::palette`]'s WCAG-AA semantic tokens.
//! - **Previous-run ledger (`RunRecord` / `RunComparison`)**: deterministic binary persistence
//!   and run-over-run trend tables (`duration`, `cache hit %`, `memory`, `throughput/core`).

use core::fmt;

use crate::palette::{Depth, Ground, Token, sgr};
use crate::render::{Caps, safe};

/// Wrapping accepts already styled lines. Preserve numeric SGR and complete OSC 8
/// links only. Plain fields go directly through safe() before they are styled.
fn decorated(text: &str, links: bool) -> std::borrow::Cow<'_, str> {
    use crate::frame::text::{chunks, is_sgr, needs_escape};
    if !text.contains('\x1b') {
        return safe(text);
    }
    let mut out = String::with_capacity(text.len().min(4096));
    let mut styled = false;
    let mut linked = false;
    for part in chunks(text) {
        let link = links && part.strip_prefix("\x1b]8;")
            .and_then(|s| s.strip_suffix("\x1b\\").or_else(|| s.strip_suffix('\x07')))
            .is_some_and(|s| s.contains(';') && !s.contains(needs_escape));
        if link {
            linked = !matches!(part, "\x1b]8;;\x1b\\" | "\x1b]8;;\x07");
            out.push_str(part);
        } else if is_sgr(part) {
            styled = !matches!(part, "\x1b[m" | "\x1b[0m");
            out.push_str(part);
        } else {
            out.push_str(&safe(part));
        }
    }
    if styled {
        out.push_str("\x1b[0m");
    }
    if linked {
        out.push_str("\x1b]8;;\x1b\\");
    }
    std::borrow::Cow::Owned(out)
}

// Each half and its binary scale are exact. Only the final addition rounds.
fn display_number(value: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    let high = u32::from_le_bytes([e, f, g, h]);
    let low = u32::from_le_bytes([a, b, c, d]);
    f64::from(high) * 4_294_967_296.0 + f64::from(low)
}

/// Formats a byte count cleanly with binary IEC units (`B`, `KiB`, `MiB`, `GiB`, `TiB`).
pub fn fmt_bytes(bytes: u64) -> String {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * KIB;
    const GIB: u64 = 1024 * MIB;
    const TIB: u64 = 1024 * GIB;
    if bytes < KIB {
        format!("{bytes} B")
    } else if bytes < MIB {
        format!("{:.1} KiB", display_number(bytes) / display_number(KIB))
    } else if bytes < GIB {
        format!("{:.1} MiB", display_number(bytes) / display_number(MIB))
    } else if bytes < TIB {
        format!("{:.2} GiB", display_number(bytes) / display_number(GIB))
    } else {
        format!("{:.2} TiB", display_number(bytes) / display_number(TIB))
    }
}

/// Formats an integer with ASCII thousands separators (`1,234,567`).
pub fn fmt_count(n: u64) -> String {
    let raw = n.to_string();
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(26); // 20 decimal digits and six separators for u64::MAX.
    for (i, &b) in bytes.iter().enumerate() {
        if i > 0 && (bytes.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(char::from(b));
    }
    out
}

/// Formats a nanosecond duration cleanly (`ns`, `µs`, `ms`, `s`, `m s`).
pub fn fmt_duration_ns(ns: u64) -> String {
    if ns < 1_000 {
        format!("{ns} ns")
    } else if ns < 1_000_000 {
        format!("{:.1} µs", display_number(ns) / 1_000.0)
    } else if ns < 1_000_000_000 {
        format!("{:.1} ms", display_number(ns) / 1_000_000.0)
    } else if ns < 60_000_000_000 {
        format!("{:.2} s", display_number(ns) / 1_000_000_000.0)
    } else {
        let secs = ns / 1_000_000_000;
        let mins = secs / 60;
        let rem = secs % 60;
        format!("{mins}m {rem:02}s")
    }
}

/// Formats per-core throughput (`MB/s/core` or `GB/s/core`) explicitly naming core count (Rule 84).
pub fn fmt_rate_per_core(bytes: u64, ns: u64, cores: u32) -> String {
    let c = f64::from(cores.max(1));
    let secs = display_number(ns.max(1)) / 1_000_000_000.0;
    let mb_per_s_core = (display_number(bytes) / 1_000_000.0) / secs / c;
    if mb_per_s_core >= 1000.0 {
        format!("{:.2} GB/s/core ({} cores)", mb_per_s_core / 1000.0, cores.max(1))
    } else {
        format!("{:.1} MB/s/core ({} cores)", mb_per_s_core, cores.max(1))
    }
}

/// Formats a percentage change from `prev` to `cur` (e.g. `"-42.5%"` or `"+12.0%"`).
pub fn fmt_delta_pct(prev: u64, cur: u64) -> String {
    if prev == 0 {
        return String::from("n/a");
    }
    let baseline = display_number(prev);
    let delta = ((display_number(cur) - baseline) / baseline) * 100.0;
    if delta >= 0.0 {
        format!("+{delta:.1}%")
    } else {
        format!("{delta:.1}%")
    }
}

/// Display columns after removing CSI and OSC sequences.
pub fn visible_width(text: &str) -> usize {
    let heap = blaze_own::Erased::new(std::alloc::Global);
    with alloc = heap.handle() {
        crate::frame::text::columns(text)
    }
}

/// Wraps `text` cleanly on word boundaries to `max_cols`, prefixing the first line with
/// `first_prefix` and continuation lines with `hang_prefix`. Never splits mid-word unless a
/// single token exceeds the available line width. If a prefix would take the entire
/// row, put the label on its own rows and omit any full-width continuation indent.
pub fn wrap_words(text: &str, max_cols: usize, first_prefix: &str, hang_prefix: &str) -> String {
    let heap = blaze_own::Erased::new(std::alloc::Global);
    with alloc = heap.handle() {
        wrap_in(text, max_cols, first_prefix, hang_prefix)
    }
}

fn wrap_in(text: &str, max_cols: usize, first_prefix: &str, hang_prefix: &str) -> String using alloc: blaze_own::Alloc<'_> {
    use crate::frame::text::{columns, styled_rows};

    if max_cols == 0 {
        return String::new();
    }
    let first_prefix = &*decorated(first_prefix, true);
    let hang_prefix = &*decorated(hang_prefix, true);
    let mut out = String::with_capacity(text.len().min(4096) + 32);
    let hang_width = columns(hang_prefix);
    let (hang_prefix, rest) = if hang_width >= max_cols {
        ("", max_cols)
    } else {
        (hang_prefix, max_cols - hang_width)
    };
    let label_width = columns(first_prefix);
    let mut initial = label_width < max_cols;
    let first = if initial {
        max_cols - label_width
    } else {
        styled_rows(first_prefix, max_cols, max_cols, |line, _| {
            if !out.is_empty() {
                out.push('\n');
            }
            out.push_str(line);
        });
        if text.is_empty() {
            return out;
        }
        rest
    };
    // As with split_whitespace, input line endings and tabs separate words. A raw
    // tab would move to a terminal-dependent stop and invalidate the measured width.
    let normalized;
    let breaks = ['\r', '\n', '\t'];
    let text = if text.contains(breaks) {
        normalized = text.replace("\r\n", " ").replace(breaks, " ");
        normalized.as_str()
    } else {
        text
    };
    styled_rows(&decorated(text, true), first, rest, |line, _| {
        if initial {
            out.push_str(first_prefix);
            initial = false;
        } else {
            out.push('\n');
            out.push_str(hang_prefix);
        }
        out.push_str(line);
    });
    out
}

/// Lightweight styled writer over `blaze-report`'s WCAG-AA palette (`Depth` + `Ground`).
pub struct Theme {
    pub depth: Depth,
    pub ground: Ground,
    pub width: usize,
}

impl Theme {
    pub fn from_caps(caps: &Caps) -> Theme {
        Theme {
            depth: if caps.color { Depth::True } else { Depth::None },
            ground: Ground::Dark,
            // Some terminals report zero before the first resize. Keep notices visible.
            width: caps.width.filter(|&cols| cols != 0).map_or(Self::PLAIN.width, usize::from).min(120),
        }
    }

    pub const PLAIN: Theme = Theme { depth: Depth::None, ground: Ground::Dark, width: 88 };

    /// Wraps `text` in the ANSI SGR sequence for `token`, or returns plain `text` when `Depth::None`.
    pub fn paint(&self, token: Token, text: &str) -> String {
        let text = safe(text);
        let code = sgr(token, self.depth, self.ground);
        if code.is_empty() {
            text.into_owned()
        } else {
            format!("\x1b[{code}m{text}\x1b[0m")
        }
    }

    /// Renders a clean compact notice line with semantic badge + word-wrapped body.
    pub fn notice(&self, badge: &str, token: Token, body: &str) -> String {
        let prefix = format!("  {}  ", self.paint(token, badge));
        let hang = " ".repeat(visible_width(&prefix));
        wrap_words(&safe(body), self.width, &prefix, &hang)
    }

    /// Renders a collapsible group of related items (e.g., stale cache stores) as one scannable
    /// block instead of N repetitive paragraphs.
    pub fn notice_group(
        &self,
        badge: &str,
        token: Token,
        headline: &str,
        items: &[(&str, &str)],
        action: Option<&str>,
    ) -> String {
        let mut out = String::new();
        let header = format!("  {}  {}", self.paint(token, badge), self.paint(Token::Emphasis, headline));
        out.push_str(&header);
        out.push('\n');

        // A single overlong path must not add its length in spaces to every other row.
        let max_left = items.iter().map(|(l, _)| visible_width(&safe(l)))
            .filter(|&cols| cols <= self.width.saturating_sub(6)).max().unwrap_or(0);
        let gutter = self.paint(Token::Dim, "│");
        for (idx, (left, right)) in items.iter().enumerate() {
            let branch = if idx + 1 == items.len() && action.is_none() {
                self.paint(Token::Dim, "└")
            } else {
                gutter.clone()
            };
            let pad = max_left.saturating_sub(visible_width(&safe(left)));
            out.push_str("  ");
            out.push_str(&branch);
            out.push(' ');
            out.push_str(&self.paint(Token::Path, left));
            out.push_str(&" ".repeat(pad));
            out.push_str("  ");
            out.push_str(&self.paint(Token::Dim, right));
            out.push('\n');
        }
        if let Some(hint) = action {
            let corner = self.paint(Token::Dim, "└");
            let first = format!("  {corner} ");
            let hang = "    ";
            out.push_str(&wrap_words(&safe(hint), self.width, &first, hang));
            out.push('\n');
        }
        out
    }

    /// Renders a crisp, low-noise run summary footer (`blaze run · 106 compiled · 0 cached · 4.02 s`).
    pub fn run_footer(
        &self,
        command: &str,
        compiled: usize,
        cached: usize,
        unkeyed: usize,
        duration_ns: Option<u64>,
    ) -> String {
        let dot = self.paint(Token::Dim, "·");
        let mut parts = Vec::new();
        parts.push(self.paint(Token::Success, command));
        if compiled > 0 {
            parts.push(format!(
                "{} {}",
                self.paint(Token::Number, &fmt_count(u64::try_from(compiled).unwrap_or(u64::MAX))),
                self.paint(Token::Dim, "compiled")
            ));
        }
        if cached > 0 || compiled == 0 {
            parts.push(format!(
                "{} {}",
                self.paint(Token::Cached, &fmt_count(u64::try_from(cached).unwrap_or(u64::MAX))),
                self.paint(Token::Dim, "cached")
            ));
        }
        if unkeyed > 0 {
            parts.push(format!(
                "{} {}",
                self.paint(Token::Warning, &fmt_count(u64::try_from(unkeyed).unwrap_or(u64::MAX))),
                self.paint(Token::Dim, "unkeyed")
            ));
        }
        if let Some(ns) = duration_ns {
            parts.push(self.paint(Token::Dim, &fmt_duration_ns(ns)));
        }
        let sep = format!(" {dot} ");
        format!("  {}", parts.join(&sep))
    }

    fn cell<'a>(&self, text: &'a str) -> std::borrow::Cow<'a, str> {
        if self.depth == Depth::None { safe(text) } else { decorated(text, false) }
    }

    /// Renders an auto-aligned multi-column table (headers + rows), respecting ANSI widths.
    pub fn table(&self, headers: &[&str], rows: &[Vec<String>], right_align: &[bool]) -> String {
        let cols = headers.len();
        if cols == 0 {
            return String::new();
        }
        let mut widths: Vec<usize> = headers.iter().map(|h| visible_width(&safe(h)).min(self.width)).collect();
        for row in rows {
            for (column, cell) in widths.iter_mut().zip(row) {
                let width = visible_width(&self.cell(cell));
                // Keep outliers whole without padding every row to their size.
                if width <= self.width {
                    *column = (*column).max(width);
                }
            }
        }
        let mut out = String::new();
        out.push_str("  ");
        for (c, (h, &width)) in headers.iter().zip(&widths).enumerate() {
            if c > 0 {
                out.push_str("  ");
            }
            let pad = width.saturating_sub(visible_width(&safe(h)));
            if right_align.get(c).copied().unwrap_or(false) {
                out.push_str(&" ".repeat(pad));
                out.push_str(&self.paint(Token::Dim, h));
            } else {
                out.push_str(&self.paint(Token::Dim, h));
                out.push_str(&" ".repeat(pad));
            }
        }
        out.push('\n');
        let rule_len: usize = widths.iter().sum::<usize>() + (cols.saturating_sub(1)) * 2;
        out.push_str("  ");
        out.push_str(&self.paint(Token::Dim, &"─".repeat(rule_len)));
        out.push('\n');
        for row in rows {
            out.push_str("  ");
            for (c, &width) in widths.iter().enumerate() {
                if c > 0 {
                    out.push_str("  ");
                }
                let cell = &*self.cell(row.get(c).map(String::as_str).unwrap_or(""));
                let pad = width.saturating_sub(visible_width(cell));
                if right_align.get(c).copied().unwrap_or(false) {
                    out.push_str(&" ".repeat(pad));
                    out.push_str(cell);
                } else {
                    out.push_str(cell);
                    out.push_str(&" ".repeat(pad));
                }
            }
            out.push('\n');
        }
        out
    }
}

// ---- Previous-Runs Telemetry Ledger (`RunRecord` / `RunComparison`) -------------------------

/// Compact summary of one historical Blaze run, stored for run-over-run trend inspection.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RunRecord {
    pub run_id: u64,
    pub timestamp_unix_s: u64,
    pub duration_ns: u64,
    pub compiled: u32,
    pub cached: u32,
    pub peak_rss_bytes: u64,
    pub bytes_processed: u64,
    pub cores: u32,
}

impl RunRecord {
    pub const WIRE_LEN: usize = 56;

    /// Encodes this record as 56 little-endian bytes (fixed-width for O(1) slice indexing).
    pub fn to_bytes(self) -> [u8; Self::WIRE_LEN] {
        let mut b = [0u8; Self::WIRE_LEN];
        let fields = self.run_id.to_le_bytes().into_iter()
            .chain(self.timestamp_unix_s.to_le_bytes())
            .chain(self.duration_ns.to_le_bytes())
            .chain(self.compiled.to_le_bytes())
            .chain(self.cached.to_le_bytes())
            .chain(self.peak_rss_bytes.to_le_bytes())
            .chain(self.bytes_processed.to_le_bytes())
            .chain(self.cores.to_le_bytes());
        for (slot, byte) in b.iter_mut().zip(fields) {
            *slot = byte;
        }
        // 4 bytes reserved (0)
        b
    }

    /// Decode exactly one record, including its four reserved zero bytes.
    pub fn from_bytes(b: &[u8]) -> Option<RunRecord> {
        if b.len() != Self::WIRE_LEN || b.get(52..)?.iter().any(|&byte| byte != 0) {
            return None;
        }
        Some(RunRecord {
            run_id: u64::from_le_bytes(b.get(0..8)?.try_into().ok()?),
            timestamp_unix_s: u64::from_le_bytes(b.get(8..16)?.try_into().ok()?),
            duration_ns: u64::from_le_bytes(b.get(16..24)?.try_into().ok()?),
            compiled: u32::from_le_bytes(b.get(24..28)?.try_into().ok()?),
            cached: u32::from_le_bytes(b.get(28..32)?.try_into().ok()?),
            peak_rss_bytes: u64::from_le_bytes(b.get(32..40)?.try_into().ok()?),
            bytes_processed: u64::from_le_bytes(b.get(40..48)?.try_into().ok()?),
            cores: u32::from_le_bytes(b.get(48..52)?.try_into().ok()?),
        })
    }

    /// Cache hit percentage (`0..=100`).
    pub fn cache_hit_pct(&self) -> u32 {
        let total = u64::from(self.compiled) + u64::from(self.cached);
        if total == 0 {
            100
        } else {
            u32::try_from((u64::from(self.cached) * 100) / total).unwrap_or(100)
        }
    }
}

/// Renders a clean comparison table of recent runs, highlighting improvements and regressions.
pub fn render_run_history(theme: &Theme, runs: &[RunRecord]) -> String {
    let headers = ["run", "time", "delta", "cache", "rss", "rate/core"];
    let right_align = [true, true, true, true, true, true];
    let mut rows = Vec::with_capacity(runs.len().min(256));
    let mut previous = None;
    for r in runs {
        let delta = if let Some(prev) = previous {
            let text = fmt_delta_pct(prev, r.duration_ns);
            let tok = if r.duration_ns <= prev { Token::Success } else { Token::Failure };
            theme.paint(tok, &text)
        } else {
            theme.paint(Token::Dim, "base")
        };
        previous = Some(r.duration_ns);
        let total = u64::from(r.compiled) + u64::from(r.cached);
        let cache = format!("{}% ({}/{total})", r.cache_hit_pct(), r.cached);
        let rate = if r.bytes_processed > 0 {
            fmt_rate_per_core(r.bytes_processed, r.duration_ns, r.cores)
        } else {
            String::from("—")
        };
        rows.push(vec![
            format!("#{}", r.run_id),
            theme.paint(Token::Number, &fmt_duration_ns(r.duration_ns)),
            delta,
            theme.paint(Token::Cached, &cache),
            fmt_bytes(r.peak_rss_bytes),
            rate,
        ]);
    }
    theme.table(&headers, &rows, &right_align)
}

impl fmt::Display for RunRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "run #{} · {} · {} compiled / {} cached · rss {}",
            self.run_id,
            fmt_duration_ns(self.duration_ns),
            self.compiled,
            self.cached,
            fmt_bytes(self.peak_rss_bytes)
        )
    }
}
