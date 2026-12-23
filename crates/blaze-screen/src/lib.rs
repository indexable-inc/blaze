//! What `blaze build`, `run`, `check` and `test` show while they work (docs/terminal.md, "While
//! `run` works"): the events a command says as it goes ([`Step`], to one [`Watch`]), the one
//! sans-IO core that turns them and the injected clock into the live status as data
//! ([`RunStatus`], answering [`StatusFrame`]s), and the pure encoder that makes a frame the
//! bytes one terminal takes ([`encode_status`], for `blaze_report::terminal::Terminal`). A
//! driver (blaze-cli's `run_line`) reads the terminal and the environment, hands them in
//! ([`Caps`], [`live`], [`unicode`]) and writes the bytes; nothing here owns a terminal, a
//! clock, a thread or a file, and nothing here allocates.

#![no_std]
#![forbid(unsafe_code)]
// `#![blaze::sans_io]` marks a sans-IO core for `blaze::sans_io_core`; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

mod caps;
mod command;
mod core_meter;
mod dashboard;
mod encode;
pub mod live_slot;
mod osc_progress;
mod run_line;
pub mod split_pane;
mod test_tui;
pub mod theme;
pub mod top_view;

/// Combine independently measured parts before emitting a terminal row.
fn row_width<const N: usize>(parts: [usize; N]) -> Result<usize, core::fmt::Error> {
    parts.into_iter().try_fold(0usize, |sum, part| sum.checked_add(part).ok_or(core::fmt::Error))
}

#[test]
fn row_width_reports_overflow() {
    assert_eq!(row_width([usize::MAX, 0]), Ok(usize::MAX));
    assert_eq!(row_width([usize::MAX, 1]), Err(core::fmt::Error));
}

fn copy_prefix(dst: &mut [u8], src: &str, limit: usize) -> usize {
    let end = src.floor_char_boundary(dst.len().min(limit));
    let (Some(target), Some(prefix)) = (dst.get_mut(..end), src.get(..end)) else {
        return 0;
    };
    target.copy_from_slice(prefix.as_bytes());
    end
}

fn utf8_tail(src: &str, limit: usize) -> &str {
    let start = src.ceil_char_boundary(src.len().saturating_sub(limit));
    src.get(start..).unwrap_or("")
}

fn stored_str(bytes: &[u8], len: usize) -> &str {
    bytes.get(..len).and_then(|s| core::str::from_utf8(s).ok()).unwrap_or("")
}

const fn u16_to_usize(value: u16) -> usize {
    let [lo, hi] = value.to_le_bytes();
    #[cfg(target_pointer_width = "16")]
    let bytes = [lo, hi];
    #[cfg(target_pointer_width = "32")]
    let bytes = [lo, hi, 0, 0];
    #[cfg(target_pointer_width = "64")]
    let bytes = [lo, hi, 0, 0, 0, 0, 0, 0];
    usize::from_le_bytes(bytes)
}

const fn u16_to_u32(value: u16) -> u32 {
    let [lo, hi] = value.to_le_bytes();
    u32::from_le_bytes([lo, hi, 0, 0])
}

#[cfg(test)]
mod dashboard_tests;

pub use caps::{Caps, alt_screen, live, unicode};
pub use command::Command;
pub use core_meter::{
    CORE_ACTIVE_THRESHOLD_PCT, CoreSampleSource, CoreUtilization, MAX_CORES, WORKER_DUTY_WINDOW,
    WorkerDutyTracker, core_load_glyph, core_load_heat_token, write_core_meter,
};
pub use dashboard::{
    CRATE_NAME_BYTES, CrateProgress, DashboardFrame, DashboardSnapshot, FixedStr, LayoutMode, MAX_CRATES,
    MAX_PHASES, MAX_SLOWEST, MAX_WORKERS, PHASE_NAME_BYTES, PhaseProgress, PhaseState, ROOT_CAUSE_BYTES,
    SLOW_LABEL_BYTES, SlowItem, THROUGHPUT_BUCKET_MS, THROUGHPUT_BUCKETS, ThroughputRing, URL_BYTES,
    WAIT_DETAIL_BYTES, WORKER_LABEL_BYTES, WaitReason, WorkerLane, bar_eighths, elapsed_heat_token,
};
pub use encode::encode_status;
pub use osc_progress::{
    OSC_PROGRESS_CLEAR, OscProgress, supports_osc_progress, supports_osc_progress_with_tmux, write_osc_progress,
};
pub use run_line::{
    ALT_SCREEN_QUIET_MS, ActiveGroupRef, ActiveItemRef, Activity, Answered, ERASE_REMOTE_EMERGENCY,
    HINT_BYTES, ITEM_LABEL_BYTES,
    LEAVE_ALT_EMERGENCY, LineBuf, MAX_GROUP_ITEMS, PATH_BYTES, RUN_EVERY_MS, RUN_QUIET_MS, RunStatus,
    RunStatusOpts, STATUS_VERB_WIDTH, Stage, StatusBlock, StatusFrame, StatusGroup, StatusItem, StatusLine,
    StatusVerb, Step, TARGET_BYTES, Unwatched, WORK_KINDS, Watch, WorkKind, WorkerCounts,
    write_command_line, write_elapsed_secs, write_status_line,
};
pub use split_pane::{
    ActiveWorkerSlots, DEFAULT_DOCK_ROWS, JitTier, LEAVE_SPLIT_EMERGENCY, MAX_DOCK_ROWS, MAX_DOCK_WORKERS,
    MAX_HUD_CORES, MIN_DOCK_ROWS, MIN_SPLIT_COLS, MIN_SPLIT_ROWS, MIN_TOP_ROWS, OUTPUT_RING_CAP, OutputRing,
    PaneSize, RunTelemetry, SPARKLINE_LEN, SPLIT_GRACE_MS, SparklineRing, SplitGeometry, SplitMode, SplitPane,
    SplitPaneOpts, SplitSink, SplitStep, WORKER_SYM_BYTES, WorkerSlot, hud_block_glyph, io_bps_to_pct,
    split_pane_allowed,
};
pub use live_slot::{
    LIVE_FLAG_AOT, LIVE_FLAG_JIT, LIVE_FLAG_LIVE_RELOAD, LIVE_SLOT_MAGIC, LIVE_SLOT_VERSION,
    LiveKind, LiveSlot, SLOT_BYTES, SLOT_PHASE_BYTES, SLOT_TARGET_BYTES, SLOT_WORKSPACE_BYTES,
    SlotStr,
};
pub use theme::{Rgb, Theme, ThemeParseError, ThemeParseErrorKind, ThemePreset};
pub use top_view::{
    DEFAULT_TOP_INTERVAL_MS, ENTER_TOP_ALT, HostSnapshot, LEAVE_TOP_ALT, MAX_TOP_INTERVAL_MS,
    MAX_TOP_PROCS, MIN_TOP_INTERVAL_MS, TOP_SPARKLINE_LEN, TopAction, TopKey, TopProcRow,
    TopSnapshot, TopSort, TopView, TopViewOpts, format_bytes_short, parse_key_bytes,
};
pub use test_tui::{
    CompletedTestKind, CompletedTestRow, FAIL_REASON_BYTES, FailedPreview, MAX_FAILED_PREVIEW,
    MAX_RECENT_COMPLETED, MAX_RUNNING_TESTS, MAX_SUITES, RecentTestRow, RunningSlotKind, RunningTestSlot,
    SLOW_TEST_ALERT_MS, SLOW_TEST_WARN_MS, SUITE_NAME_BYTES, SuiteRow, SuiteState, TEST_NAME_BYTES,
    TestOutcome, TestTui, TestTuiAction, TestTuiFrame, TestTuiLayout, TestTuiOpts, TestTuiSnapshot,
    encode_test_tui_action, encode_test_tui_frame, format_completed_test_line, format_test_summary_line,
    test_elapsed_heat_token,
};
