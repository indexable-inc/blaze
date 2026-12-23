//! The live status ([`crate::RunStatus`]'s [`StatusFrame`]) as the bytes one terminal takes:
//! the only place an escape sequence is made. A pure function of the frame and what the
//! terminal does, written to any `fmt::Write` the driver hands in (a fixed [`LineBuf`] in
//! blaze-cli), so it allocates nothing and the tests read the bytes a driver would write
//! without a terminal.

use core::fmt;
use core::fmt::Write as _;

use blaze_report::{palette::Token, terminal::Terminal};

use crate::osc_progress::{OscProgress, write_osc_progress};
use crate::run_line::{LineBuf, StatusBlock, StatusFrame, StatusGroup, StatusLine, WorkKind};
use crate::test_tui::{TestTuiAction, encode_test_tui_action};

/// The run's live line ([`crate::RunStatus`]) as the bytes a terminal takes, onto `out`.
///
/// A draw is one synchronized update at the cursor, which it leaves where it was: the cursor
/// saved (DECSC), autowrap off (DECAWM: a line that met the margin would wrap, and its rest be
/// a line the erase does not reach), the text in at most `cols - 1` columns, the rest of the
/// line erased (EL), autowrap back on, the cursor restored (DECRC). Nothing scrolls and no
/// line feed is written, so the text a program left on the line, mid-line or not, stays where
/// it is. An erase is EL from the cursor: what the draw wrote, and nothing before it.
pub fn encode_status(frame: &StatusFrame<'_>, terminal: &Terminal, out: &mut dyn fmt::Write) -> fmt::Result {
    match frame {
        StatusFrame::Remote { cols: 0, .. } => Ok(()),
        StatusFrame::Draw(line) if line.cols == 0 => Ok(()),
        StatusFrame::DrawBlock(block) if block.cols == 0 => Ok(()),
        StatusFrame::Remote { label, cols, unicode } => {
            out.write_str("\x1b[?2026h\x1b[?7l\r\x1b[2K")?;
            let end = if *unicode { "…" } else { "..." };
            let room = usize::from(*cols).saturating_sub(1);
            styled(out, terminal, Token::Dim, |out| {
                let used = fitting(out, label, room.saturating_sub(columns(end)))?;
                fitting(out, end, room.strict_sub(used)).map(drop)
            })?;
            out.write_str("\x1b[?7h\x1b[?2026l")
        }
        StatusFrame::EraseRemote => out.write_str("\r\x1b[2K"),
        StatusFrame::Erase => {
            out.write_str("\x1b[K")?;
            write_osc_progress(out, OscProgress::Clear, terminal.progress, terminal.tmux)
        }
        StatusFrame::EraseLines(rows) => {
            encode_erase_lines(*rows, out)?;
            write_osc_progress(out, OscProgress::Clear, terminal.progress, terminal.tmux)
        }
        StatusFrame::Draw(line) => {
            out.write_str("\x1b[?2026h\x1b7\x1b[?7l")?;
            status_text(line, terminal, out)?;
            out.write_str("\x1b[K\x1b[?7h\x1b8\x1b[?2026l")?;
            write_osc_progress(out, osc_progress(line.progress, 100), terminal.progress, terminal.tmux)
        }
        StatusFrame::DrawBlock(block) => {
            encode_block(block, terminal, out)?;
            let cap = block.progress_cap.min(10).strict_mul(10);
            let cap = if block.active > 0 { cap.min(99) } else { cap };
            write_osc_progress(out, osc_progress(block.progress, cap), terminal.progress, terminal.tmux)
        }
        StatusFrame::EnterAltScreen(dash) | StatusFrame::DrawDashboard(dash) => {
            if dash.rows == 0 || dash.cols == 0 {
                return Ok(());
            }
            let enter = matches!(frame, StatusFrame::EnterAltScreen(_))
                .then_some(dash.prev_inline_rows.min(dash.rows));
            alt_frame(out, enter, |out| crate::dashboard::encode_dashboard(dash, terminal, out))?;
            let osc = if dash.snapshot.total == 0 {
                OscProgress::Indeterminate
            } else {
                OscProgress::Normal(dash.progress_percent())
            };
            write_osc_progress(out, osc, terminal.progress, terminal.tmux)
        }
        StatusFrame::EnterTestTui(tui) => {
            encode_test_tui_action(&TestTuiAction::EnterAltScreen(*tui), terminal, out)
        }
        StatusFrame::DrawTestTui(tui) => {
            encode_test_tui_action(&TestTuiAction::DrawAltScreen(*tui), terminal, out)
        }
        StatusFrame::DrawTestInline { frame, prev_rows } => {
            encode_test_tui_action(&TestTuiAction::DrawInline { frame: *frame, prev_rows: *prev_rows }, terminal, out)
        }
        StatusFrame::LeaveAltScreen => {
            out.write_str("\x1b[?25h\x1b[?7h\x1b[?1049l")?;
            write_osc_progress(out, OscProgress::Clear, terminal.progress, terminal.tmux)
        }
    }
}

fn osc_progress(progress: Option<(u32, u32)>, cap: u8) -> OscProgress {
    match progress {
        Some((done, total)) if total > 0 => {
            let pct = u64::from(done.min(total)).strict_mul(100).strict_div(u64::from(total));
            OscProgress::Normal(u8::try_from(pct).unwrap_or(100).min(cap))
        }
        Some(_) | None => OscProgress::Indeterminate,
    }
}

pub(super) fn spinner(elapsed_ms: u64) -> &'static str {
    const SPINNER: [&str; 10] = ["⠋ ", "⠙ ", "⠹ ", "⠸ ", "⠼ ", "⠴ ", "⠦ ", "⠧ ", "⠇ ", "⠏ "];
    let idx = usize::try_from((elapsed_ms / 80) % 10).unwrap_or(0);
    SPINNER.get(idx).copied().unwrap_or("▶ ")
}

fn write_bar(
    out: &mut dyn fmt::Write,
    done: u32,
    total: u32,
    unicode: bool,
    width: u8,
    cap: u8,
) -> fmt::Result {
    let done = done.min(total);
    let filled = u64::from(done).strict_mul(u64::from(width)).checked_div(u64::from(total)).ok_or(fmt::Error)?;
    let filled = u8::try_from(filled).unwrap_or(0).min(cap);
    let (full, empty) = if unicode { ('█', '░') } else { ('#', '.') };
    out.write_char('[')?;
    for i in 0..width {
        out.write_char(if i < filled { full } else { empty })?;
    }
    write!(out, "] {done}/{total}")
}

pub(super) fn encode_erase_lines(rows: u16, out: &mut dyn fmt::Write) -> fmt::Result {
    if rows <= 1 {
        return erase_rows(rows, out);
    }
    out.write_str("\x1b[?2026h")?;
    erase_rows(rows, out)?;
    out.write_str("\x1b[?2026l")
}

fn erase_rows(rows: u16, out: &mut dyn fmt::Write) -> fmt::Result {
    if rows == 0 {
        return Ok(());
    }
    if rows == 1 {
        return out.write_str("\x1b[K");
    }
    out.write_str("\r\x1b[2K")?;
    for _ in 1..rows {
        out.write_str("\r\n\x1b[2K")?;
    }
    write!(out, "\r\x1b[{}A", rows - 1)
}

/// One synchronized update covers the old inline rows, screen switch and first paint.
/// DEC 2026 does not nest, so erasing here must not end the update early.
pub(super) fn alt_frame(
    out: &mut dyn fmt::Write,
    enter_from_rows: Option<u16>,
    render: impl FnOnce(&mut dyn fmt::Write) -> fmt::Result,
) -> fmt::Result {
    out.write_str("\x1b[?2026h")?;
    if let Some(rows) = enter_from_rows {
        erase_rows(rows, out)?;
        out.write_str("\x1b[?1049h\x1b[?25l")?;
    }
    out.write_str("\x1b[?7l\x1b[H")?;
    render(out)?;
    out.write_str("\x1b[?7h\x1b[?2026l")
}

/// Formats `ms` as a compact live timer (`0.4s`, `42.1s`, `2m05s`).
pub(super) fn write_timer(out: &mut dyn fmt::Write, ms: u64) -> fmt::Result {
    match ms {
        0..60_000 => write!(out, "{}.{}s", ms / 1000, ms % 1000 / 100),
        _ => write!(out, "{}m{:02}s", ms / 60_000, ms % 60_000 / 1000),
    }
}

/// Renders a multi-line [`StatusBlock`] in place, erasing any extra stale lines left from
/// `block.prev_rows`, and always returning the cursor to row 0, column 0.
fn encode_block(block: &StatusBlock<'_>, terminal: &Terminal, out: &mut dyn fmt::Write) -> fmt::Result {
    let new_rows = block.rows();
    let max_rows = new_rows.max(block.prev_rows);
    if max_rows <= 1 {
        out.write_str("\x1b[?2026h\x1b7\x1b[?7l")?;
        block_summary(block, terminal, out)?;
        return out.write_str("\x1b[K\x1b[?7h\x1b8\x1b[?2026l");
    }
    out.write_str("\x1b[?2026h\x1b[?7l\r")?;
    block_summary(block, terminal, out)?;
    out.write_str("\x1b[K")?;
    let count = usize::from(block.group_count);
    for slot in block.groups.iter().take(count) {
        if let Some(group) = slot {
            out.write_str("\r\n")?;
            block_group_row(block, group, terminal, out)?;
            out.write_str("\x1b[K")?;
        }
    }
    for _ in new_rows..max_rows {
        out.write_str("\r\n\x1b[2K")?;
    }
    write!(out, "\r\x1b[{}A\x1b[?7h\x1b[?2026l", max_rows.saturating_sub(1))
}

/// Line 0 of [`StatusBlock`]: `⠋ blaze build rg (release)  [████████░░] 482/538  14.2s  (12 active)`.
fn block_summary(block: &StatusBlock<'_>, terminal: &Terminal, out: &mut dyn fmt::Write) -> fmt::Result {
    let budget = usize::from(block.cols).saturating_sub(1);
    if budget == 0 {
        return Ok(());
    }
    let glyph = if block.unicode { spinner(block.elapsed_ms) } else { "> " };
    let prefix = "blaze ";

    let target = block.target.filter(|s| !s.is_empty());

    let mut bar = LineBuf::<64>::new();
    let (mid, mid_token) = match block.progress {
        Some((done, total)) if total > 0 => {
            let cap = block.progress_cap.min(if block.active > 0 { 9 } else { 10 });
            write_bar(&mut bar, done, total, block.unicode, 10, cap)?;
            (bar.as_str(), Token::Number)
        }
        Some(_) | None => (block.verb, Token::Dim),
    };

    let mut time = LineBuf::<24>::new();
    write_timer(&mut time, block.elapsed_ms)?;

    let mut active = LineBuf::<24>::new();
    if block.active > 0 {
        write!(active, "({} active)", block.active)?;
    }

    let glyph_w = columns(glyph);
    let cmd_w = crate::row_width([prefix.len(), columns(block.command)])?;
    let head = crate::row_width([glyph_w, cmd_w])?;
    if head > budget {
        let mut used = fitting(out, glyph, budget)?;
        used = used.strict_add(fitting(out, prefix, budget.strict_sub(used))?);
        return fitting(out, block.command, budget.strict_sub(used)).map(drop);
    }

    let target_w = target.map_or(0, |t| columns(t).strict_add(1));
    let time_w = columns(time.as_str());
    let mid_w = columns(mid);
    let active_w = columns(active.as_str());

    let show_time = crate::row_width([head, 2, time_w])? <= budget;
    let mut used = crate::row_width([head, if show_time { time_w.strict_add(2) } else { 0 }])?;
    let show_target = target_w > 0 && crate::row_width([used, target_w])? <= budget;
    if show_target {
        used = used.strict_add(target_w);
    }
    let show_mid = mid_w > 0 && crate::row_width([used, 2, mid_w])? <= budget;
    if show_mid {
        used = crate::row_width([used, 2, mid_w])?;
    }
    let show_active = active_w > 0 && crate::row_width([used, 2, active_w])? <= budget;

    painted(out, terminal, Token::Running, glyph)?;
    styled(out, terminal, Token::Emphasis, |out| {
        out.write_str(prefix)?;
        fitting(out, block.command, usize::MAX).map(drop)
    })?;
    if let Some(target_str) = target.filter(|_| show_target) {
        out.write_char(' ')?;
        painted(out, terminal, Token::Code, target_str)?;
    }
    if show_mid {
        out.write_str("  ")?;
        painted(out, terminal, mid_token, mid)?;
    }
    if show_time {
        out.write_str("  ")?;
        painted(out, terminal, Token::Dim, time.as_str())?;
    }
    if show_active {
        out.write_str("  ")?;
        painted(out, terminal, Token::Dim, active.as_str())?;
    }
    Ok(())
}

/// One category row of [`StatusBlock`], strictly within `cols - 1` columns:
/// `  build.rs    librocksdb-sys · cc/c++ (42.1s), openssl-sys (3.2s)  [external]`.
fn block_group_row(
    block: &StatusBlock<'_>,
    group: &StatusGroup<'_>,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let budget = usize::from(block.cols).saturating_sub(1);
    if budget == 0 {
        return Ok(());
    }
    let label = group.kind.label(block.verb);
    let label_token = match group.kind {
        WorkKind::BuildScript => Token::Warning,
        WorkKind::Fetch | WorkKind::ProcMacro => Token::Waiting,
        WorkKind::Blaze => Token::Running,
    };
    let label_w = columns(label);
    let pad = 10usize.saturating_sub(label_w);
    let prefix_w = crate::row_width([2, label_w, pad, 2])?;
    if prefix_w >= budget {
        let used = fitting(out, "  ", budget)?;
        return fitting(out, label, budget.strict_sub(used)).map(drop);
    }

    // Build optional right-hand suffix (`  [external]` for build.rs, `  · <hint>` for Blaze).
    // A dashboard root cause can exceed the inline hint's byte limit. Measure and
    // write the borrowed text directly so a failed copy cannot leave just the separator.
    let (sep, suffix, suffix_token) = match group.kind {
        WorkKind::BuildScript => ("", "  [external]", Token::Warning),
        WorkKind::Blaze => match block.hint.filter(|s| !s.is_empty()) {
            Some(hint) => (if block.unicode { "  · " } else { "  - " }, hint, Token::Dim),
            None => ("", "", Token::Dim),
        },
        WorkKind::Fetch | WorkKind::ProcMacro => ("", "", Token::Dim),
    };

    let avail = budget.strict_sub(prefix_w);
    let text_w = columns(suffix);
    let suffix_w = crate::row_width([columns(sep), text_w])?;
    let show_suffix = text_w > 0 && avail >= crate::row_width([suffix_w, 16])?;
    let items_room = if show_suffix { avail.strict_sub(suffix_w) } else { avail };

    out.write_str("  ")?;
    painted(out, terminal, label_token, label)?;
    for _ in 0..(crate::row_width([pad, 2])?) {
        out.write_char(' ')?;
    }

    let count = usize::from(group.count);
    let ellipsis = if block.unicode { "…" } else { "..." };
    let ellipsis_w = columns(ellipsis);
    let mut used = 0usize;
    let mut shown = 0usize;
    let item_token = match group.kind {
        WorkKind::BuildScript => Token::Emphasis,
        WorkKind::Fetch | WorkKind::ProcMacro | WorkKind::Blaze => Token::Code,
    };
    let time_token = match group.kind {
        WorkKind::BuildScript => Token::Warning,
        WorkKind::Fetch | WorkKind::ProcMacro | WorkKind::Blaze => Token::Dim,
    };

    for item in group.items.iter().take(count).flatten() {
        let mut timer = LineBuf::<24>::new();
        if item.elapsed_ms >= 100 {
            timer.write_str(" (")?;
            write_timer(&mut timer, item.elapsed_ms)?;
            timer.write_char(')')?;
        }
        let name_w = columns(item.label);
        let timer_w = columns(timer.as_str());
        let item_w = crate::row_width([name_w, timer_w])?;

        if shown > 0 {
            // Only the first item may be truncated.
            if crate::row_width([used, 2, item_w])? > items_room {
                break;
            }
            out.write_str(", ")?;
            used = used.strict_add(2);
        }
        if item_w <= items_room {
            painted(out, terminal, item_token, item.label)?;
            used = used.strict_add(name_w);
        } else if items_room > ellipsis_w {
            let keep_timer = timer_w > 0 && items_room >= crate::row_width([timer_w, ellipsis_w, 2])?;
            let keep = items_room.strict_sub(ellipsis_w).strict_sub(if keep_timer { timer_w } else { 0 });
            used = used.strict_add(styled(out, terminal, item_token, |out| {
                let wrote = fitting(out, item.label, keep)?;
                out.write_str(ellipsis)?;
                Ok(wrote.strict_add(ellipsis_w))
            })?);
            if !keep_timer {
                shown = shown.strict_add(1);
                continue;
            }
        } else {
            used = used.strict_add(fitting(out, item.label, items_room)?);
            shown = shown.strict_add(1);
            continue;
        }
        if !timer.as_str().is_empty() {
            painted(out, terminal, time_token, timer.as_str())?;
            used = used.strict_add(timer_w);
        }
        shown = shown.strict_add(1);
    }

    let omitted = usize::from(group.extra).saturating_add(count.saturating_sub(shown));
    if omitted > 0 {
        let mut plus = LineBuf::<16>::new();
        write!(plus, " +{omitted}")?;
        let plus_w = columns(plus.as_str());
        if crate::row_width([used, plus_w])? <= items_room {
            painted(out, terminal, Token::Dim, plus.as_str())?;
        }
    }

    if show_suffix {
        styled(out, terminal, suffix_token, |out| {
            out.write_str(sep)?;
            fitting(out, suffix, text_w).map(drop)
        })?;
    }
    Ok(())
}

fn cluster_width(cluster: &str) -> Option<usize> {
    if cluster.chars().any(char::is_control) { None } else { Some(blaze_unicode::str_width(cluster)) }
}

/// Measure the same whole clusters that `fitting` emits.
pub(super) fn columns(text: &str) -> usize {
    if text.is_ascii() {
        return text.bytes().filter(|b| !b.is_ascii_control()).count();
    }
    blaze_unicode::graphemes(text).filter_map(cluster_width).sum()
}

/// `text`'s characters that fit in `room` columns, control characters left out: the columns
/// written.
pub(super) fn fitting(out: &mut dyn fmt::Write, text: &str, room: usize) -> Result<usize, fmt::Error> {
    let mut used = 0usize;
    if text.is_ascii() && !text.bytes().any(|b| b.is_ascii_control()) {
        let end = room.min(text.len());
        out.write_str(text.get(..end).ok_or(fmt::Error)?)?;
        return Ok(end);
    }
    for cluster in blaze_unicode::graphemes(text) {
        let Some(w) = cluster_width(cluster) else { continue };
        if w > room.strict_sub(used) {
            break;
        }
        out.write_str(cluster)?;
        used = used.strict_add(w);
    }
    Ok(used)
}

/// `text` in `token`'s colour on `terminal` (none on a terminal without colour).
pub(super) fn painted(out: &mut dyn fmt::Write, terminal: &Terminal, token: Token, text: &str) -> fmt::Result {
    styled(out, terminal, token, |out| fitting(out, text, usize::MAX).map(drop))
}

pub(super) fn styled<T>(
    out: &mut dyn fmt::Write,
    terminal: &Terminal,
    token: Token,
    render: impl FnOnce(&mut dyn fmt::Write) -> Result<T, fmt::Error>,
) -> Result<T, fmt::Error> {
    let code = terminal.sgr(token);
    if code.is_empty() {
        return render(out);
    }
    write!(out, "\x1b[{code}m")?;
    let result = render(out)?;
    out.write_str("\x1b[0m")?;
    Ok(result)
}

/// Drop whole clusters from the front until the remaining suffix fits.
pub(super) fn fitting_tail(text: &str, room: usize) -> &str {
    let mut remaining = columns(text);
    let mut tail = text;
    for cluster in blaze_unicode::graphemes(text) {
        // Skip bare path separators, never the base of a combining cluster.
        if remaining <= room && cluster != ":" {
            break;
        }
        remaining = remaining.saturating_sub(cluster_width(cluster).unwrap_or(0));
        tail = tail.get(cluster.len()..).unwrap_or("");
    }
    tail
}

/// `path` in `room` columns: whole when it fits, else its first segment, the ellipsis and as
/// much of its end as fits (`std::…stdio::_print`); `cut` when its start was dropped already.
fn fit_path(out: &mut dyn fmt::Write, path: &str, cut: bool, room: usize, ellipsis: &str) -> fmt::Result {
    let (whole, e) = (columns(path), columns(ellipsis));
    if !cut && whole <= room {
        return fitting(out, path, room).map(drop);
    }
    if cut && crate::row_width([whole, e])? <= room {
        out.write_str(ellipsis)?;
        return fitting(out, path, room.strict_sub(e)).map(drop);
    }
    let (head, rest) = match path.split_inclusive("::").next() {
        Some(head) if !cut && head.ends_with("::") && crate::row_width([columns(head), e, 4])? <= room => {
            (head, path.strip_prefix(head).ok_or(fmt::Error)?)
        }
        Some(_) | None => ("", path),
    };
    let tail_room = room.saturating_sub(crate::row_width([columns(head), e])?);
    let tail = fitting_tail(rest, tail_room);
    fitting(out, head, usize::MAX)?;
    out.write_str(ellipsis)?;
    fitting(out, tail, tail_room).map(drop)
}

/// The line's text in at most `cols - 1` columns: the glyph and the word, the path, the
/// counts, the time. What does not fit goes: the path first (cut in its middle, then left out
/// when fewer than 8 columns are left for it), then the counts, then the time, then the word's
/// end.
fn status_text(line: &StatusLine<'_>, terminal: &Terminal, out: &mut dyn fmt::Write) -> fmt::Result {
    let budget = usize::from(line.cols).saturating_sub(1);
    let (glyph, sep, ellipsis) = match (line.unicode, line.progress.is_some()) {
        (true, true) => (spinner(line.elapsed_ms), " · ", "…"),
        (true, false) => ("▶ ", " · ", "…"),
        (false, _) => ("> ", " - ", "..."),
    };
    // 12 three-byte blocks, brackets, a space, two u32 counts and a slash.
    let mut counts = LineBuf::<64>::new();
    match line.progress {
        Some((done, total)) if total > 0 => {
            write_bar(&mut counts, done, total, line.unicode, 12, 12)?;
        }
        Some(_) | None => match (line.made, line.found) {
            (0, 0) => {}
            (made, 0) => write!(counts, "{made} made")?,
            (0, found) => write!(counts, "{found} found")?,
            (made, found) => write!(counts, "{made} made, {found} found")?,
        },
    }
    let mut time = LineBuf::<24>::new();
    write_timer(&mut time, line.elapsed_ms)?;
    let head = crate::row_width([columns(glyph), columns(line.word)])?;
    if head > budget {
        let used = fitting(out, glyph, budget)?;
        return fitting(out, line.word, budget.strict_sub(used)).map(drop);
    }
    let sep_w = columns(sep);
    let time_w = crate::row_width([sep_w, time.as_str().len()])?;
    let counts_w = match counts.as_str() {
        "" => 0,
        text => crate::row_width([sep_w, columns(text)])?,
    };
    let show_time = crate::row_width([head, time_w])? <= budget;
    let show_counts = counts_w > 0 && crate::row_width([head, counts_w, if show_time { time_w } else { 0 }])? <= budget;
    let fixed = crate::row_width([head, if show_counts { counts_w } else { 0 }, if show_time { time_w } else { 0 }])?;
    painted(out, terminal, Token::Running, glyph)?;
    painted(out, terminal, Token::Emphasis, line.word)?;
    let room = budget.saturating_sub(crate::row_width([fixed, 1])?);
    if let Some(path) = line.path.filter(|_| room >= 8) {
        out.write_char(' ')?;
        styled(out, terminal, Token::Code, |out| fit_path(out, path, line.cut, room, ellipsis))?;
    }
    if show_counts {
        out.write_str(sep)?;
        painted(out, terminal, Token::Dim, counts.as_str())?;
    }
    if show_time {
        out.write_str(sep)?;
        painted(out, terminal, Token::Dim, time.as_str())?;
    }
    Ok(())
}
