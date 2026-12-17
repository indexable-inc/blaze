//! Pure sans-IO unit tests for the full-screen adaptive TUI dashboard (`#![no_std]`, zero alloc):
//! - Golden layout, 18-worker visibility, external-first / slowest-first ordering, heat coloring,
//!   and exact `┬`/`│`/`┴` divider alignment at `80×24`, `140×40`, and `200×50`.
//! - Exhaustive width × height × color × unicode invariant sweep (`str_width(row) < cols`, zero
//!   `\x1b[2J`).
//! - Zero-flash fast-exit guarantee (`0ms`, `21ms`, `120ms`, `199ms` -> 0 bytes; `200ms` ->
//!   `EnterAltScreen`).
//! - Resize transitions (`140×40 -> 80×24 -> 50×12 -> 140×40`).
//! - Throughput ring + sparkline determinism (Unicode `▁▂▃▄▅▆▇█` and ASCII `._-=#`).
//! - Clean `LeaveAltScreen` + OSC 9;4 clear on `Step::Started`, `Step::Says`, and `finish()`.

use core::fmt::Write as _;

use blaze_report::{
    Caps as ReportCaps,
    palette::{Depth, Ground, Token},
    terminal::Terminal,
};

use crate::{
    ALT_SCREEN_QUIET_MS, Caps, Command, CoreUtilization, CrateProgress, DashboardFrame, DashboardSnapshot,
    LEAVE_ALT_EMERGENCY, LayoutMode, LineBuf, MAX_CORES, PhaseProgress, PhaseState, RunStatus, RunStatusOpts,
    SlowItem, StatusFrame, Step, ThroughputRing, WaitReason, WorkKind, WorkerLane, elapsed_heat_token,
    encode_status,
};

const ENCODED_CAP: usize = 65_536;
const PLAIN_CAP: usize = 32_768;

#[test]
fn inline_strings_keep_wire_text_but_filter_controls_on_display() {
    let src = "a\x1b\x07\x08\r\n\u{9b}\u{9d}\x7f界";
    let fixed = crate::FixedStr::<32>::new(src);
    let slot = crate::SlotStr::<32>::from_prefix(src);
    assert_eq!(fixed.as_str(), src);
    assert_eq!(slot.as_str(), src);
    let mut out = LineBuf::<32>::new();
    write!(out, "{fixed}/{slot}").expect("display fits");
    assert_eq!(out.as_str(), "a界/a界");
}

fn truecolor_terminal(progress: bool, tmux: bool) -> Terminal {
    Terminal {
        caps: ReportCaps { color: true, links: false, width: Some(140) },
        progress,
        tmux,
        colors: Depth::True,
        ground: Ground::Dark,
        ..Terminal::PIPE
    }
}

fn dash_status(cols: u16, rows: u16, unicode: bool) -> RunStatus {
    RunStatus::new(RunStatusOpts {
        caps: Caps { live: true, cols, rows, unicode },
        command: Command::Build,
    })
}

/// Strips CSI (`\x1b[...<alpha>`) and OSC (`\x1b]...\x07`) and DCS (`\x1bP...\x1b\\`) escape
/// sequences from `raw`, returning only the visible characters and `\r\n` row breaks.
pub(super) fn strip_escapes(raw: &str) -> LineBuf<PLAIN_CAP> {
    let mut out = LineBuf::<PLAIN_CAP>::new();
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == 0x1b && i + 1 < bytes.len() {
            match bytes[i + 1] {
                b'[' => {
                    i += 2;
                    while i < bytes.len() && !bytes[i].is_ascii_alphabetic() {
                        i += 1;
                    }
                    if i < bytes.len() {
                        i += 1;
                    }
                    continue;
                }
                b']' => {
                    i += 2;
                    while i < bytes.len() && bytes[i] != 0x07 {
                        i += 1;
                    }
                    if i < bytes.len() {
                        i += 1;
                    }
                    continue;
                }
                b'P' => {
                    i += 2;
                    while i + 1 < bytes.len() && !(bytes[i] == 0x1b && bytes[i + 1] == b'\\') {
                        i += 1;
                    }
                    i = (i + 2).min(bytes.len());
                    continue;
                }
                _ => {
                    i += 2;
                    continue;
                }
            }
        }
        // Advance one UTF-8 scalar from `raw[i..]`.
        if let Some(ch) = raw[i..].chars().next() {
            out.write_char(ch).expect("plain buffer fits");
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

/// Builds a rich, realistic 18-worker build snapshot (1 build.rs, 1 fetch, 1 proc-macro,
/// 15 Blaze workers with heat-tiered elapsed times, active + blocked crates, 6 phases, slowest).
fn sample_18_worker_snapshot() -> DashboardSnapshot {
    let mut snap = DashboardSnapshot {
        verb: "building",
        elapsed_ms: 14_200,
        done: 482,
        total: 538,
        progress_cap: 100,
        cached_count: 192,
        active_workers: 18,
        total_workers: 18,
        rss_bytes: 1_450_000_000,
        peak_rss_bytes: 1_820_000_000,
        errors: 0,
        warnings: 2,
        ..DashboardSnapshot::EMPTY
    };
    snap.set_viewer_url("http://127.0.0.1:4123/trace");
    snap.set_top_root_cause("waiting on librocksdb-sys build.rs");

    assert!(snap.push_phase(PhaseProgress::new("fetch", PhaseState::Done, 48, 48, 800)));
    assert!(snap.push_phase(PhaseProgress::new("build.rs", PhaseState::Blocked, 3, 4, 12_400)));
    assert!(snap.push_phase(PhaseProgress::new("names", PhaseState::Done, 120, 120, 1_100)));
    assert!(snap.push_phase(PhaseProgress::new("bodies", PhaseState::Active, 310, 420, 6_300)));
    assert!(snap.push_phase(PhaseProgress::new("codegen", PhaseState::Active, 172, 538, 4_900)));
    assert!(snap.push_phase(PhaseProgress::new("link", PhaseState::Pending, 0, 1, 0)));

    assert!(snap.push_crate(CrateProgress::active("reth-node-core", 82, 100, 4_200, 4)));
    assert!(snap.push_crate(CrateProgress::active("tempo-consensus", 45, 90, 3_100, 3)));
    assert!(snap.push_crate(CrateProgress::active("revm-interpreter", 64, 80, 1_900, 3)));
    assert!(snap.push_crate(CrateProgress::active("alloy-primitives", 30, 40, 700, 2)));
    assert!(snap.push_crate(CrateProgress::blocked(
        "reth-db",
        8_400,
        WaitReason::build_script("librocksdb-sys"),
    )));
    assert!(snap.push_crate(CrateProgress::blocked(
        "reth-provider",
        6_100,
        WaitReason::dep("reth-db"),
    )));
    assert!(snap.push_crate(CrateProgress::blocked(
        "tempo-rpc",
        2_400,
        WaitReason::proc_macro("serde_derive"),
    )));

    // Push workers intentionally out of order to verify external-first + slowest-first sorting.
    assert!(snap.push_worker(WorkerLane::new(WorkKind::Blaze, "alloy-primitives", "body u256::mul", 200)));
    assert!(snap.push_worker(WorkerLane::new(WorkKind::Blaze, "reth-node-core", "codegen engine::run", 3_800)));
    assert!(snap.push_worker(WorkerLane::new(WorkKind::ProcMacro, "serde_derive", "expand Deserialize", 2_400)));
    assert!(snap.push_worker(WorkerLane::new(WorkKind::Blaze, "tempo-consensus", "body block::verify", 1_600)));
    assert!(snap.push_worker(WorkerLane::new(WorkKind::BuildScript, "librocksdb-sys", "cc/c++ rocksdb", 12_400)));
    assert!(snap.push_worker(WorkerLane::new(WorkKind::Fetch, "tokio", "unpack crate", 900)));

    // Add 12 more Blaze workers (total = 18 active workers) with unique names `worker_01`..`worker_12`.
    let extra_workers: [(&str, &str, u64); 12] = [
        ("worker_01", "codegen::emit_a", 2_900),
        ("worker_02", "codegen::emit_b", 2_500),
        ("worker_03", "codegen::emit_c", 2_100),
        ("worker_04", "bodies::check_d", 1_800),
        ("worker_05", "bodies::check_e", 1_400),
        ("worker_06", "bodies::check_f", 1_100),
        ("worker_07", "bodies::check_g", 800),
        ("worker_08", "bodies::check_h", 600),
        ("worker_09", "names::resolve_i", 400),
        ("worker_10", "names::resolve_j", 300),
        ("worker_11", "names::resolve_k", 150),
        ("worker_12", "names::resolve_l", 100),
    ];
    for (cname, label, ms) in extra_workers {
        assert!(snap.push_worker(WorkerLane::new(WorkKind::Blaze, cname, label, ms)));
    }
    assert_eq!(snap.workers().len(), 18);

    assert!(snap.push_slowest(SlowItem::new(WorkKind::BuildScript, "librocksdb-sys", 12_400)));
    assert!(snap.push_slowest(SlowItem::new(WorkKind::Blaze, "reth-node-core::engine", 3_800)));
    assert!(snap.push_slowest(SlowItem::new(WorkKind::ProcMacro, "serde_derive", 2_400)));
    assert!(snap.push_slowest(SlowItem::new(WorkKind::Blaze, "tempo-consensus::verify", 1_600)));

    snap
}

fn encode_frame(frame: &StatusFrame<'_>, terminal: &Terminal) -> LineBuf<ENCODED_CAP> {
    let mut out = LineBuf::<ENCODED_CAP>::new();
    encode_status(frame, terminal, &mut out).expect("encoded frame fits buffer");
    out
}

/// Visual column index of the first occurrence of `target` in `row`.
fn visual_col_of(row: &str, target: char) -> Option<usize> {
    let mut col = 0usize;
    for ch in row.chars() {
        if ch == target {
            return Some(col);
        }
        col += blaze_unicode::char_width(ch).unwrap_or(0);
    }
    None
}

#[test]
fn golden_wide_140x40_shows_all_18_workers_aligned_dividers_and_heat_colors() {
    let mut status = dash_status(140, 40, true);
    let snap = sample_18_worker_snapshot();
    status.see(0, Step::Target("reth (release)"));
    status.see(0, Step::Workers(18));
    status.see(500, Step::Dashboard(&snap));

    let frame = status.frame().expect("frame at 500ms");
    assert!(matches!(frame, StatusFrame::EnterAltScreen(_)));

    let term = truecolor_terminal(true, false);
    let raw = encode_frame(&frame, &term);
    let raw_str = raw.as_str();

    // Must enter alt screen, hide cursor, use sync output, OSC 9;4, and NEVER emit ED `\x1b[2J`.
    assert!(raw_str.starts_with("\x1b[?2026h\x1b[?1049h\x1b[?25l\x1b[?7l\x1b[H"));
    assert!(!raw_str.contains("\x1b[2J"), "ED \\x1b[2J is forbidden (tmux scrollback corruption)");
    assert!(raw_str.contains("\x1b]9;4;1;89\x07"), "expected OSC 9;4 Normal(89): {raw_str:?}");

    // Verify heat-color SGR tokens appear for <0.5s (Dim), 0.5..2.0s (Warning), and >=2.0s (Failure).
    assert_eq!(elapsed_heat_token(200), Token::Dim);
    assert_eq!(elapsed_heat_token(1_100), Token::Warning);
    assert_eq!(elapsed_heat_token(2_500), Token::Failure);
    let dim_sgr = term.sgr(Token::Dim);
    let warn_sgr = term.sgr(Token::Warning);
    let fail_sgr = term.sgr(Token::Failure);
    assert!(raw_str.contains(dim_sgr), "missing Dim SGR");
    assert!(raw_str.contains(warn_sgr), "missing Warning SGR");
    assert!(raw_str.contains(fail_sgr), "missing Failure SGR");

    let plain = strip_escapes(raw_str);
    let expected_left_w = LayoutMode::wide_left_width(140);
    assert_eq!(expected_left_w, 58);

    let mut row_count = 0usize;
    let mut saw_top_t = false;
    let mut saw_bot_t = false;
    let mut body_pipes = 0usize;
    for (idx, row) in plain.as_str().split("\r\n").enumerate() {
        let w = blaze_unicode::str_width(row);
        assert!(w < 140, "row {idx} width {w} >= 140: {row:?}");
        if idx == 4 {
            assert_eq!(visual_col_of(row, '┬'), Some(expected_left_w), "row 4 top junction: {row:?}");
            saw_top_t = true;
        } else if (5..37).contains(&idx) {
            assert_eq!(visual_col_of(row, '│'), Some(expected_left_w), "row {idx} pipe: {row:?}");
            body_pipes += 1;
        } else if idx == 37 {
            assert_eq!(visual_col_of(row, '┴'), Some(expected_left_w), "row 37 bot junction: {row:?}");
            saw_bot_t = true;
        }
        row_count += 1;
    }
    assert_eq!(row_count, 40, "expected exact 40 rendered rows");
    assert!(saw_top_t && saw_bot_t && body_pipes == 32);

    let text = plain.as_str();
    // Header & phase pipeline & bottom strip content.
    assert!(text.contains("blaze build reth (release)"));
    assert!(text.contains("18/18 cores"));
    assert!(text.contains("482/538 (89%)"));
    assert!(text.contains("CRATES & FRONTIER"));
    assert!(text.contains("WORKERS (18/18)"));
    assert!(text.contains("← build.rs(librocksdb-sys)"));
    assert!(text.contains("← dep(reth-db)"));
    assert!(text.contains("Slowest:"));
    assert!(text.contains("0 errors"));
    assert!(text.contains("2 warnings"));
    assert!(text.contains("http://127.0.0.1:4123/trace"));

    // ALL 18 workers must be visible with ZERO `+N more workers` truncation.
    assert!(!text.contains("more workers"), "18 workers must fit on 140x40 without truncation");
    for expected in [
        "[build.rs] librocksdb-sys",
        "[fetch]    tokio",
        "[proc-mac] serde_derive",
        "reth-node-core",
        "tempo-consensus",
        "alloy-primitives",
        "worker_01",
        "worker_02",
        "worker_03",
        "worker_04",
        "worker_05",
        "worker_06",
        "worker_07",
        "worker_08",
        "worker_09",
        "worker_10",
        "worker_11",
        "worker_12",
    ] {
        assert!(text.contains(expected), "missing worker {expected:?} in 140x40 output");
    }

    // Verify external workers are pinned BEFORE Blaze workers, and Blaze workers sorted slowest-first.
    let pos_build = text.find("[build.rs] librocksdb-sys").expect("build.rs worker");
    let pos_fetch = text.find("[fetch]    tokio").expect("fetch worker");
    let pos_proc = text.find("[proc-mac] serde_derive").expect("proc-macro worker");
    let pos_w01 = text.find("worker_01").expect("worker_01 (2.9s)");
    let pos_w06 = text.find("worker_06").expect("worker_06 (1.1s)");
    let pos_w12 = text.find("worker_12").expect("worker_12 (0.1s)");
    assert!(pos_build < pos_fetch, "build.rs must precede fetch");
    assert!(pos_fetch < pos_proc, "fetch must precede proc-macro");
    assert!(pos_proc < pos_w01, "external workers must precede Blaze workers");
    assert!(pos_w01 < pos_w06 && pos_w06 < pos_w12, "Blaze workers must be sorted slowest-first");
}

#[test]
fn golden_medium_80x24_stacks_workers_above_crates_with_compact_pipeline() {
    let mut status = dash_status(80, 24, true);
    let snap = sample_18_worker_snapshot();
    status.see(500, Step::Dashboard(&snap));
    let frame = status.frame().expect("medium frame");
    let StatusFrame::EnterAltScreen(dash) = frame else {
        panic!("expected EnterAltScreen at 80x24");
    };
    assert_eq!(dash.layout(), LayoutMode::Medium);

    let raw = encode_frame(&frame, &Terminal::PIPE);
    assert!(!raw.as_str().contains("\x1b[2J"));
    let plain = strip_escapes(raw.as_str());
    let mut row_count = 0usize;
    let mut workers_row = None;
    let mut crates_row = None;
    for (idx, row) in plain.as_str().split("\r\n").enumerate() {
        let w = blaze_unicode::str_width(row);
        assert!(w < 80, "80x24 row {idx} width {w} >= 80: {row:?}");
        assert!(!row.contains('┬') && !row.contains('│') && !row.contains('┴'), "medium mode must not split");
        if row.contains("WORKERS (18/18)") {
            workers_row = Some(idx);
        }
        if row.contains("CRATES & FRONTIER") {
            crates_row = Some(idx);
        }
        // Compact phase pipeline on row 3 omits per-phase counts (`310/420`).
        if idx == 3 {
            assert!(row.contains("✓ fetch") && row.contains("▶ bodies"));
            assert!(!row.contains("310/420"), "compact pipeline should drop per-phase counts on cols < 110: {row:?}");
        }
        row_count += 1;
    }
    assert_eq!(row_count, 24);
    let w_row = workers_row.expect("WORKERS header");
    let c_row = crates_row.expect("CRATES header");
    assert!(w_row < c_row, "workers section ({w_row}) must be stacked above crates ({c_row})");
    // ~65% workers of 16 body rows = 10 rows (rows 5..15), crates starts at row 15.
    assert_eq!(w_row, 5);
    assert_eq!(c_row, 15);
}

#[test]
fn golden_wide_200x50_caps_left_pane_at_64_and_fits_width() {
    let mut status = dash_status(200, 50, true);
    let snap = sample_18_worker_snapshot();
    status.see(500, Step::Dashboard(&snap));
    let frame = status.frame().expect("200x50 frame");
    let raw = encode_frame(&frame, &truecolor_terminal(false, false));
    assert!(!raw.as_str().contains("\x1b[2J"));
    let plain = strip_escapes(raw.as_str());
    let mut rows = 0usize;
    for (idx, row) in plain.as_str().split("\r\n").enumerate() {
        let w = blaze_unicode::str_width(row);
        assert!(w < 200, "200x50 row {idx} width {w} >= 200");
        if idx == 4 {
            assert_eq!(visual_col_of(row, '┬'), Some(64));
        } else if (5..47).contains(&idx) {
            assert_eq!(visual_col_of(row, '│'), Some(64));
        } else if idx == 47 {
            assert_eq!(visual_col_of(row, '┴'), Some(64));
        }
        rows += 1;
    }
    assert_eq!(rows, 50);
    assert!(!plain.as_str().contains("more workers"));
}

#[test]
fn exhaustive_sweep_holds_width_invariant_and_never_emits_ed_2j() {
    let snap = sample_18_worker_snapshot();
    let mut ring = ThroughputRing::EMPTY;
    for step in 0..10u64 {
        ring.record(step * 500, u32::try_from(step * 25).unwrap_or(0));
    }
    let plain_term = Terminal::PIPE;
    let color_term = truecolor_terminal(true, false);

    let widths: [u16; 14] = [0, 1, 2, 10, 30, 59, 60, 79, 80, 109, 110, 111, 140, 200];
    let heights: [u16; 9] = [0, 1, 5, 13, 14, 17, 18, 24, 40];

    for cols in widths {
        for rows in heights {
            for unicode in [true, false] {
                let dash = DashboardFrame {
                    command: "build",
                    target: Some("ripgrep-workspace-binary (release)"),
                    snapshot: &snap,
                    throughput: &ring,
                    elapsed_ms: 14_200,
                    drift_ms: 200,
                    progress_cap: 100,
                    total_workers: 18,
                    prev_inline_rows: 0,
                    cols,
                    rows,
                    unicode,
                };
                let frame = StatusFrame::DrawDashboard(dash);
                for term in [&plain_term, &color_term] {
                    let raw = encode_frame(&frame, term);
                    let raw_str = raw.as_str();
                    if cols == 0 || rows == 0 {
                        assert!(raw_str.is_empty());
                        continue;
                    }
                    assert!(!raw_str.contains("\x1b[2J"), "ED \\x1b[2J emitted at {cols}x{rows}");
                    assert!(raw_str.contains("\x1b[?2026h") && raw_str.contains("\x1b[?2026l"));
                    let stripped = strip_escapes(raw_str);
                    for (r_idx, row) in stripped.as_str().split("\r\n").enumerate() {
                        let w = blaze_unicode::str_width(row);
                        assert!(
                            w < usize::from(cols).max(1),
                            "{cols}x{rows} unicode={unicode} row {r_idx}: width {w} >= {cols}: {row:?}"
                        );
                        if !unicode {
                            assert!(
                                row.is_ascii(),
                                "{cols}x{rows} ASCII mode emitted non-ASCII on row {r_idx}: {row:?}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn zero_flash_fast_exit_emits_zero_bytes_before_200ms() {
    assert_eq!(ALT_SCREEN_QUIET_MS, 200);
    let snap = sample_18_worker_snapshot();

    // Fast exits at 0ms, 21ms, 120ms, 150ms, 199ms must emit ZERO frames / ZERO bytes.
    for exit_ms in [0u64, 21, 120, 150, 199] {
        let mut status = dash_status(140, 40, true);
        status.see(0, Step::Dashboard(&snap));
        status.at(exit_ms);
        assert_eq!(status.frame(), None, "flashed before 200ms at {exit_ms}ms");
        assert_eq!(status.next_ms(), Some(ALT_SCREEN_QUIET_MS), "wrong wakeup at {exit_ms}ms");
        assert!(!status.is_drawn());
        assert!(!status.in_alt_screen());
        assert_eq!(status.finish(), None, "fast exit at {exit_ms}ms should emit 0 bytes on finish");
    }

    // At exactly 200ms, enters alt screen cleanly.
    let mut slow = dash_status(140, 40, true);
    slow.see(0, Step::Dashboard(&snap));
    slow.at(199);
    assert_eq!(slow.frame(), None);
    slow.at(ALT_SCREEN_QUIET_MS);
    assert!(matches!(slow.frame(), Some(StatusFrame::EnterAltScreen(_))));
    assert!(slow.in_alt_screen());
    assert!(slow.is_drawn());
}

#[test]
fn resize_transitions_wide_medium_compact_and_back_to_wide() {
    let mut status = dash_status(140, 40, true);
    let snap = sample_18_worker_snapshot();
    status.see(0, Step::Dashboard(&snap));

    // 1. Wide (140x40) at 200ms -> EnterAltScreen(Wide).
    status.at(200);
    let Some(StatusFrame::EnterAltScreen(wide)) = status.frame() else {
        panic!("expected EnterAltScreen at 140x40");
    };
    assert_eq!(wide.layout(), LayoutMode::Wide);
    assert_eq!(wide.prev_inline_rows, 0);
    assert!(status.in_alt_screen());

    // 2. Resize to Medium (80x24) at 250ms -> DrawDashboard(Medium), staying in alt-screen.
    status.resize_size(80, 24);
    status.at(250);
    let Some(StatusFrame::DrawDashboard(med)) = status.frame() else {
        panic!("expected DrawDashboard at 80x24");
    };
    assert_eq!(med.layout(), LayoutMode::Medium);
    assert!(status.in_alt_screen());

    // 3. Resize to Compact (50x12) at 300ms -> LeaveAltScreen, then DrawBlock inline fallback.
    status.resize_size(50, 12);
    status.at(300);
    assert_eq!(status.frame(), Some(StatusFrame::LeaveAltScreen));
    assert!(!status.in_alt_screen());
    assert!(!status.is_drawn());
    assert_eq!(status.next_ms(), Some(300));

    let inline_frame = status.frame().expect("compact inline DrawBlock");
    let StatusFrame::DrawBlock(block) = inline_frame else {
        panic!("expected inline DrawBlock in compact 50x12 fallback");
    };
    let inline_rows = block.rows();
    assert!(inline_rows >= 2);
    // Inline block must fit width 50 (encode before re-borrowing `status`).
    let raw_inline = encode_frame(&inline_frame, &Terminal::PIPE);
    assert!(status.is_drawn());
    assert!(!status.in_alt_screen());
    let stripped_inline = strip_escapes(raw_inline.as_str());
    for row in stripped_inline.as_str().split("\r\n") {
        assert!(blaze_unicode::str_width(row) < 50, "compact row overflow: {row:?}");
    }

    // 4. Resize back to Wide (140x40) at 350ms -> EnterAltScreen(Wide) erasing prior inline rows.
    status.resize_size(140, 40);
    status.at(350);
    let reenter = status.frame().expect("re-enter alt screen at 140x40");
    let StatusFrame::EnterAltScreen(wide2) = reenter else {
        panic!("expected EnterAltScreen when returning to 140x40");
    };
    assert_eq!(wide2.layout(), LayoutMode::Wide);
    assert_eq!(wide2.prev_inline_rows, inline_rows);
    let raw_reenter = encode_frame(&reenter, &Terminal::PIPE);
    assert!(status.in_alt_screen());
    let erase_pos = raw_reenter.as_str().find("\x1b[2K").expect("must erase stale inline block first");
    let alt_pos = raw_reenter.as_str().find("\x1b[?1049h").expect("must enter alt screen");
    assert!(erase_pos < alt_pos, "inline erase must precede alt-screen enter");
    assert!(raw_reenter.as_str().starts_with("\x1b[?2026h"));
    assert!(raw_reenter.as_str().ends_with("\x1b[?2026l"));
    assert_eq!(raw_reenter.as_str().matches("\x1b[?2026h").count(), 1);
    assert_eq!(raw_reenter.as_str().matches("\x1b[?2026l").count(), 1);
}

#[test]
fn crate_percent_and_bar_hold_back_together_until_workers_finish() {
    let mut snap = DashboardSnapshot::EMPTY;
    assert!(snap.push_crate(CrateProgress::active("busy", u32::MAX, u32::MAX, 500, 1)));
    assert!(snap.push_crate(CrateProgress::active("finished", u32::MAX, u32::MAX, 500, 0)));
    let mut status = dash_status(140, 24, false);
    status.see(500, Step::Dashboard(&snap));
    let frame = status.frame().expect("dashboard frame");
    let raw = encode_frame(&frame, &Terminal::PIPE);
    let plain = strip_escapes(raw.as_str());
    let mut rows = plain.as_str().split("\r\n");
    let busy = rows.find(|row| row.contains("busy")).expect("busy crate");
    assert!(busy.contains("#######.  99%"));
    let finished = rows.find(|row| row.contains("finished")).expect("finished crate");
    assert!(finished.contains("######## 100%"));
}

#[test]
fn progress_scaling_preserves_full_width_and_holdback_at_integer_limits() {
    let cells = usize::MAX / 8;
    assert_eq!(crate::bar_eighths(u32::MAX, u32::MAX, 100, false, cells), cells * 8);
    assert_eq!(crate::bar_eighths(u32::MAX, u32::MAX, 100, true, cells), cells * 8 - 1);
    assert_eq!(crate::bar_eighths(u32::MAX, u32::MAX, 50, false, cells), cells * 4);
}

#[test]
fn throughput_ring_and_sparkline_are_deterministic() {
    let mut ring = ThroughputRing::new();
    assert_eq!(ring.items_per_sec(), 0);

    // Steady 10 items per 500ms bucket = 20 items/s.
    ring.record(0, 0);
    ring.record(500, 10);
    ring.record(1_000, 20);
    ring.record(1_500, 30);
    ring.record(2_000, 40);
    assert_eq!(ring.items_per_sec(), 20);
    assert_eq!(ring.items_per_sec_x10(), 200);

    // Monotonic ramp across buckets -> sparkline rises to full peak at the newest bucket.
    let mut ramp = ThroughputRing::new();
    ramp.record(0, 0);
    ramp.record(500, 10);
    ramp.record(1_000, 30);
    ramp.record(1_500, 70);
    ramp.record(2_000, 150);

    let mut uni = LineBuf::<64>::new();
    ramp.write_sparkline(8, true, &mut uni).expect("fits");
    assert_eq!(uni.as_str().chars().count(), 8);
    assert_eq!(uni.as_str().chars().next(), Some('▁'), "idle history should be lowest level: {:?}", uni.as_str());
    assert_eq!(uni.as_str().chars().last(), Some('█'), "peak bucket should be full block: {:?}", uni.as_str());
    for ch in uni.as_str().chars() {
        assert!("▁▂▃▄▅▆▇█".contains(ch), "unexpected unicode sparkline char {ch:?}");
    }

    let mut asc = LineBuf::<32>::new();
    ramp.write_sparkline(8, false, &mut asc).expect("fits");
    assert_eq!(asc.as_str().len(), 8);
    assert_eq!(asc.as_str().chars().next(), Some('.'));
    assert_eq!(asc.as_str().chars().last(), Some('#'));
    for ch in asc.as_str().chars() {
        assert!("._-=#".contains(ch), "unexpected ascii sparkline char {ch:?}");
    }

    // Determinism: identical call produces identical bytes.
    let mut uni2 = LineBuf::<64>::new();
    ramp.write_sparkline(8, true, &mut uni2).expect("fits");
    assert_eq!(uni.as_str(), uni2.as_str());

    // Stall for 3 seconds (6 empty buckets) decays recent rate cleanly to 0/s.
    ramp.advance(5_000);
    assert_eq!(ramp.items_per_sec(), 0);

    // Counter drop (e.g. phase reset) never panics or wraps around.
    ramp.record(5_500, 5);
    assert_eq!(ramp.items_per_sec(), 0);
}

#[test]
fn started_says_and_finish_leave_alt_screen_and_clear_osc94() {
    assert_eq!(LEAVE_ALT_EMERGENCY, b"\x1b[?25h\x1b[?7h\x1b[?1049l\x1b]9;4;0\x07");

    let snap = sample_18_worker_snapshot();
    let direct_term = truecolor_terminal(true, false);
    let tmux_term = truecolor_terminal(true, true);

    // 1. `Step::Says` leaves alt screen, clears OSC 9;4, holds, and re-enters on next Dashboard.
    let mut s1 = dash_status(140, 40, true);
    s1.see(0, Step::Dashboard(&snap));
    s1.at(250);
    assert!(matches!(s1.frame(), Some(StatusFrame::EnterAltScreen(_))));
    s1.see(300, Step::Says);
    let leave = s1.frame().expect("LeaveAltScreen on Says");
    assert_eq!(leave, StatusFrame::LeaveAltScreen);
    let raw_direct = encode_frame(&leave, &direct_term);
    assert_eq!(raw_direct.as_str(), "\x1b[?25h\x1b[?7h\x1b[?1049l\x1b]9;4;0\x07");
    let raw_tmux = encode_frame(&leave, &tmux_term);
    assert_eq!(raw_tmux.as_str(), "\x1b[?25h\x1b[?7h\x1b[?1049l\x1bPtmux;\x1b\x1b]9;4;0\x07\x1b\\");
    let raw_pipe = encode_frame(&leave, &Terminal::PIPE);
    assert_eq!(raw_pipe.as_str(), "\x1b[?25h\x1b[?7h\x1b[?1049l");
    assert!(!s1.is_drawn() && !s1.in_alt_screen());

    // Held while `Says` is active.
    s1.at(1_000);
    assert_eq!(s1.frame(), None);
    assert_eq!(s1.next_ms(), None);

    // New `Step::Dashboard` re-enters alt screen.
    s1.see(1_100, Step::Dashboard(&snap));
    assert!(matches!(s1.frame(), Some(StatusFrame::EnterAltScreen(_))));

    // `finish()` leaves alt screen once, then emits nothing.
    assert_eq!(s1.finish(), Some(StatusFrame::LeaveAltScreen));
    assert!(!s1.is_drawn() && !s1.in_alt_screen());
    assert_eq!(s1.finish(), None);

    // 2. `Step::Started` leaves alt screen and never re-enters alt screen (inline fallback for waits).
    let mut s2 = dash_status(140, 40, true);
    s2.see(0, Step::Dashboard(&snap));
    s2.at(250);
    assert!(matches!(s2.frame(), Some(StatusFrame::EnterAltScreen(_))));
    s2.see(300, Step::Started);
    assert_eq!(s2.frame(), Some(StatusFrame::LeaveAltScreen));
    assert!(!s2.in_alt_screen());

    s2.see(1_000, Step::Waits);
    s2.see(1_000, Step::Resolving { path: Some("app::handler") });
    s2.at(1_200);
    assert!(matches!(s2.frame(), Some(StatusFrame::Draw(_))), "post-Started waits must stay inline");
    assert!(!s2.in_alt_screen());
}

#[test]
fn workers_step_progress_cap_and_live_timer_drift_work_together() {
    let mut snap = DashboardSnapshot {
        verb: "checking",
        elapsed_ms: 400,
        done: 100,
        total: 100,
        progress_cap: 100,
        active_workers: 2,
        total_workers: 0,
        ..DashboardSnapshot::EMPTY
    };
    assert!(snap.push_worker(WorkerLane::new(WorkKind::Blaze, "core", "bodies", 1_000)));

    let mut status = dash_status(140, 40, true);
    status.see(0, Step::Workers(16));
    status.see(0, Step::ProgressCap(7));
    status.see(400, Step::Dashboard(&snap));

    let Some(StatusFrame::EnterAltScreen(first)) = status.frame() else {
        panic!("expected EnterAltScreen");
    };
    assert_eq!(first.effective_total_workers(), 16);
    assert_eq!(first.progress_percent(), 70);
    assert_eq!(first.drift_ms, 0);

    // Advance 300ms without a new snapshot: live drift ticks worker timer smoothly to 1.3s.
    status.at(700);
    let Some(StatusFrame::DrawDashboard(ticked)) = status.frame() else {
        panic!("expected ticked DrawDashboard");
    };
    assert_eq!(ticked.drift_ms, 300);
    let raw = encode_frame(&StatusFrame::DrawDashboard(ticked), &Terminal::PIPE);
    let plain = strip_escapes(raw.as_str());
    assert!(plain.as_str().contains("WORKERS (2/16)"), "missing Step::Workers count: {:?}", plain.as_str());
    assert!(plain.as_str().contains("1.3s"), "missing drifted worker timer: {:?}", plain.as_str());
}

#[test]
fn breadcrumb_never_chops_stage_names_mid_word_and_header_separates_capped_pct() {
    // Reproduces the exact 7-stage `blaze check` snapshot from the screenshot:
    // `✓ units › ✓ scripts › ✓ outlines › ▶ names › ✓ heads › ◦ bodies › ◦ lints`
    // with `7565/7760` items planned so far and `progress_cap = 70` (downstream stages pending).
    let mut snap = DashboardSnapshot {
        verb: "checking",
        elapsed_ms: 8_400,
        done: 7_565,
        total: 7_760,
        progress_cap: 70,
        cached_count: 4_120,
        active_workers: 13,
        total_workers: 18,
        rss_bytes: 980_000_000,
        peak_rss_bytes: 1_120_000_000,
        ..DashboardSnapshot::EMPTY
    };
    assert!(snap.push_phase(PhaseProgress::new("units", PhaseState::Done, 42, 42, 120)));
    assert!(snap.push_phase(PhaseProgress::new("scripts", PhaseState::Done, 8, 8, 350)));
    assert!(snap.push_phase(PhaseProgress::new("outlines", PhaseState::Done, 910, 910, 620)));
    assert!(snap.push_phase(PhaseProgress::new("names", PhaseState::Active, 7_565, 7_760, 4_200)));
    assert!(snap.push_phase(PhaseProgress::new("heads", PhaseState::Done, 480, 480, 900)));
    assert!(snap.push_phase(PhaseProgress::new("bodies", PhaseState::Pending, 0, 0, 0)));
    assert!(snap.push_phase(PhaseProgress::new("lints", PhaseState::Pending, 0, 0, 0)));

    let loads_18: [u8; 18] = [95, 91, 82, 88, 70, 94, 80, 90, 86, 58, 79, 93, 89, 2, 14, 1, 92, 68];
    snap.core_util = CoreUtilization::from_os_pct(&loads_18);

    let term = truecolor_terminal(true, false);
    for cols in [60u16, 70, 72, 80, 100, 140] {
        for unicode in [true, false] {
            let mut status = RunStatus::new(RunStatusOpts {
                caps: Caps { live: true, cols, rows: 24, unicode },
                command: Command::Check,
            });
            status.see(500, Step::Dashboard(&snap));
            let frame = status.frame().expect("frame at 500ms");
            let raw = encode_frame(&frame, &term);
            let plain = strip_escapes(raw.as_str());
            let text = plain.as_str();

            // Width & ASCII invariants hold on every single row.
            for (r_idx, row) in text.split("\r\n").enumerate() {
                let w = blaze_unicode::str_width(row);
                assert!(w < usize::from(cols), "cols={cols} row {r_idx} overflow {w}: {row:?}");
                if !unicode {
                    assert!(row.is_ascii(), "cols={cols} ASCII row {r_idx} non-ASCII: {row:?}");
                }
            }

            // Bug 1: NEVER chop `"lints"` mid-word into `"lin"`!
            let pipeline_row = text.split("\r\n").nth(4).expect("pipeline row");
            assert!(
                pipeline_row.contains("lints"),
                "cols={cols} unicode={unicode} chopped 'lints': {pipeline_row:?}"
            );
            assert!(
                pipeline_row.contains("names") && pipeline_row.contains("bodies"),
                "cols={cols} unicode={unicode} missing core stages: {pipeline_row:?}"
            );
            if cols <= 72 {
                let expected_collapsed = if unicode { "✓ ×3" } else { "ok x3" };
                assert!(
                    pipeline_row.contains(expected_collapsed),
                    "cols={cols} unicode={unicode} should collapse completed prefix to {expected_collapsed:?}: {pipeline_row:?}"
                );
            }

            // Bug 2: NEVER emit contradictory `7565/7760 (70%)`!
            let progress_row = text.split("\r\n").nth(1).expect("progress row");
            assert!(
                !progress_row.contains("7565/7760 (70%)"),
                "contradictory capped progress header at cols={cols}: {progress_row:?}"
            );
            assert!(
                progress_row.contains("70%") && progress_row.contains("names 7565/7760"),
                "expected honest separated progress header at cols={cols}: {progress_row:?}"
            );
            if cols >= 95 {
                assert!(
                    progress_row.contains("70% overall"),
                    "expected explicit '70% overall' on wide cols={cols}: {progress_row:?}"
                );
            }

            // Core meter row (row 2) appears with live cores strip and zero overflow.
            let core_row = text.split("\r\n").nth(2).expect("core meter row");
            assert!(
                core_row.contains("cores [") && core_row.contains('%'),
                "missing core meter strip at cols={cols}: {core_row:?}"
            );
        }
    }
}

#[test]
fn dashboard_with_core_meter_handles_1_8_18_64_128_cores_across_widths() {
    let term = truecolor_terminal(true, false);
    for core_count in [1usize, 8, 18, 64, 128] {
        let mut snap = sample_18_worker_snapshot();
        let mut samples = [0u8; MAX_CORES];
        for (i, slot) in samples.iter_mut().take(core_count).enumerate() {
            *slot = u8::try_from((i * 23 + 7) % 101).unwrap_or(50);
        }
        snap.core_util = CoreUtilization::from_os_pct(&samples[..core_count]);

        for cols in [60u16, 80, 100, 140] {
            let mut status = dash_status(cols, 30, true);
            status.see(500, Step::Dashboard(&snap));
            let frame = status.frame().expect("frame");
            let raw = encode_frame(&frame, &term);
            assert!(!raw.as_str().contains("\x1b[2J"));
            let plain = strip_escapes(raw.as_str());
            let mut rows = 0usize;
            for (r_idx, row) in plain.as_str().split("\r\n").enumerate() {
                let w = blaze_unicode::str_width(row);
                assert!(
                    w < usize::from(cols),
                    "cores={core_count} cols={cols} row {r_idx} overflow {w}: {row:?}"
                );
                rows += 1;
            }
            assert_eq!(rows, 30);
            let core_row = plain.as_str().split("\r\n").nth(2).expect("core row");
            assert!(
                core_row.contains("cores [") && core_row.contains('%'),
                "cores={core_count} cols={cols} core row malformed: {core_row:?}"
            );
        }
    }
}

#[test]
fn golden_blaze_check_header_with_18_core_meter_and_clean_breadcrumb() {
    let mut snap = DashboardSnapshot {
        verb: "checking",
        elapsed_ms: 8_400,
        done: 7_565,
        total: 7_760,
        progress_cap: 70,
        cached_count: 4_120,
        active_workers: 13,
        total_workers: 18,
        rss_bytes: 980_000_000,
        peak_rss_bytes: 1_120_000_000,
        ..DashboardSnapshot::EMPTY
    };
    assert!(snap.push_phase(PhaseProgress::new("units", PhaseState::Done, 42, 42, 120)));
    assert!(snap.push_phase(PhaseProgress::new("scripts", PhaseState::Done, 8, 8, 350)));
    assert!(snap.push_phase(PhaseProgress::new("outlines", PhaseState::Done, 910, 910, 620)));
    assert!(snap.push_phase(PhaseProgress::new("names", PhaseState::Active, 7_565, 7_760, 4_200)));
    assert!(snap.push_phase(PhaseProgress::new("heads", PhaseState::Done, 480, 480, 900)));
    assert!(snap.push_phase(PhaseProgress::new("bodies", PhaseState::Pending, 0, 0, 0)));
    assert!(snap.push_phase(PhaseProgress::new("lints", PhaseState::Pending, 0, 0, 0)));
    // 18-core Apple Silicon load profile: 13 active cores, aggregate 74%.
    let loads_18: [u8; 18] = [96, 94, 82, 92, 70, 95, 81, 90, 88, 60, 80, 94, 91, 2, 14, 1, 93, 72];
    snap.core_util = CoreUtilization::from_os_pct(&loads_18);

    // 1. Wide 110-col header: full stages + 70% overall · names 7565/7760 + 18-core bar + peak.
    let mut wide = RunStatus::new(RunStatusOpts {
        caps: Caps { live: true, cols: 110, rows: 24, unicode: true },
        command: Command::Check,
    });
    wide.see(0, Step::Target("blaze"));
    wide.see(8_400, Step::Dashboard(&snap));
    let wide_frame = wide.frame().expect("wide frame");
    let wide_raw = encode_frame(&wide_frame, &Terminal::PIPE);
    let wide_plain = strip_escapes(wide_raw.as_str());
    let wide_rows: [&str; 6] = {
        let mut it = wide_plain.as_str().split("\r\n");
        core::array::from_fn(|_| it.next().unwrap_or(""))
    };
    assert!(wide_rows[0].contains("blaze check blaze") && wide_rows[0].contains("13/18 cores"));
    assert!(wide_rows[1].contains("70% overall · names 7565/7760") && wide_rows[1].contains("cache 54%"));
    assert_eq!(wide_rows[2], " cores [██▇█▆█▇██▅▇██▁▂▁█▆] 72% · 16/18 active · peak 96%");
    assert!(wide_rows[4].contains("✓ units") && wide_rows[4].contains("▶ names") && wide_rows[4].contains("◦ lints"));

    // 2. Narrow 72-col header (exact width where `"lints"` previously chopped to `"lin"`):
    //    collapses leading 3 completed stages to `✓ ×3` so every stage name stays whole.
    let mut narrow = RunStatus::new(RunStatusOpts {
        caps: Caps { live: true, cols: 72, rows: 24, unicode: true },
        command: Command::Check,
    });
    narrow.see(0, Step::Target("blaze"));
    narrow.see(8_400, Step::Dashboard(&snap));
    let narrow_frame = narrow.frame().expect("narrow frame");
    let narrow_raw = encode_frame(&narrow_frame, &Terminal::PIPE);
    let narrow_plain = strip_escapes(narrow_raw.as_str());
    let narrow_rows: [&str; 6] = {
        let mut it = narrow_plain.as_str().split("\r\n");
        core::array::from_fn(|_| it.next().unwrap_or(""))
    };
    assert!(narrow_rows[1].contains("70% · names 7565/7760"));
    assert_eq!(narrow_rows[2], " cores [██▇█▆█▇██▅▇██▁▂▁█▆] 72% · 16/18 active");
    assert_eq!(narrow_rows[4], " ✓ ×3 › ▶ names › ✓ heads › ◦ bodies › ◦ lints");
}
