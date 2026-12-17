//! `blaze run`'s live status line (docs/terminal.md, "While `run` works"): blaze-screen's
//! sans-IO [`RunStatus`] fed the run's events (it is the [`Watch`] the run is handed) and the
//! command's clock, its frames written to the error stream. Only here are bytes of the line
//! written; the run's parent, its loop and the request say what happens and never draw.
//!
//! Two threads, one lock. The command's own thread tells each event as it happens, and writes
//! at once a frame the event makes due: so the erase that [`Step::Started`], [`Step::Answers`]
//! and [`Step::Says`] call for is on the terminal before the program starts, before the answer
//! frees it, before the command's own line. A ticker thread, started for the command and
//! joined before it returns, writes the frames time makes due (the first after
//! [`blaze_screen::RUN_QUIET_MS`], the timer's tenths, a need waited on), and nothing else; it
//! sleeps on a named signal until the core's next time or an event that moves it earlier, and
//! at most [`IDLE`] (rule 18). Every write is made holding the lock, so two frames never mix.
//!
//! Off a terminal (a pipe, a file, `CI`, `TERM=dumb`, `BLAZE_UI=plain`: blaze-screen `live`)
//! the run is handed [`Unwatched`] and no thread is started.

use core::cell::RefCell;
use core::fmt::{self, Write as _};
use core::time::Duration;

use blaze_core::lock::{Lock, Signal};
use blaze_report::frame::Choice;
use blaze_report::frame::plain::View;
use blaze_report::terminal::{self, Color, Config, Terminal};
use blaze_screen::{
    Caps, Command, LEAVE_ALT_EMERGENCY, LineBuf, OSC_PROGRESS_CLEAR, OscProgress, RunStatus, RunStatusOpts,
    StatusFrame, StatusVerb, Step, Unwatched, Watch, encode_status, supports_osc_progress_with_tmux,
    write_command_line, write_elapsed_secs, write_osc_progress, write_status_line,
};
use bstd::clock::{Clock, Instant};
use bstd::cx::CxSpawn;
use bstd::env::Env;
use bstd::out::{Out, OutError};
use bstd::{Cx, Stopped};

/// Why run_line.rs drops an error on purpose ([`bstd::error::ignored`]).
#[derive(Clone, Copy)]
enum Ignore {
    /// A later refused read of an environment variable, after the first was kept (`LineOpts::from_env`).
    AfterFirstRefusal,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::AfterFirstRefusal => "after-first-refusal: the first variable the command's `Env` may not read is the error `LineOpts::from_env` returns once the line is made; a later one comes after the command is already refused",
        }
    }
}

/// The longest the ticker sleeps with nothing due; it reads the terminal's width when it wakes.
const IDLE: Duration = Duration::from_secs(1);
/// Cadence (ms) for live per-core CPU & per-worker-slot utilization sampling on the ticker thread.
const CORE_SAMPLE_EVERY_MS: u64 = 200;
/// The ticker's own context's scratch: it allocates nothing.
const TICKER_SCRATCH: usize = 1 << 16;
/// The widest line drawn: a full-screen truecolor `200x50` frame fits [`FRAME_BYTES`].
const MOST_COLS: u16 = 512;
const FRAME_BYTES: usize = 65536;
/// Bounded wait slice when `ProgressSink::see` waits for the ticker to flush an erase.
const ERASE_WAIT: Duration = Duration::from_millis(50);
/// Maximum UTF-8 bytes kept for the package name in a `Finished` line.
const LAUNCH_PKG_BYTES: usize = 128;
/// Maximum UTF-8 bytes kept for the formatted `` `<bin> <args...>` `` command line.
const LAUNCH_CMD_BYTES: usize = 1024;
/// Stack buffer for the persistent checking line.
const STATUS_BYTES: usize = 2048;
/// Default interval between periodic plain-text `blaze build` per-phase heartbeat lines off-TTY.
const DEFAULT_PLAIN_BUILD_EVERY: Duration = Duration::from_secs(2);
/// Minimum stage duration (ms) before emitting a plain-text `blaze build: finished <stage>` line.
const SLOW_STAGE_MS: u64 = 2_000;
/// Stack buffer for one zero-ANSI plain-text `blaze build` heartbeat line (including `🚨 1c-stall`).
const PLAIN_BUILD_LINE_BYTES: usize = 512;

/// Why the live line failed: said when the command ends (the run itself went on).
#[derive(Debug)]
pub(crate) enum RunLineError {
    /// The ticker's thread did not start.
    Ticker { kind: std::io::ErrorKind },
    /// The ticker's context was refused.
    Context(Stopped),
    /// A frame did not fit [`FRAME_BYTES`] (the line is cut to [`MOST_COLS`]: blaze's bug).
    Encode,
    /// A frame's write to the error stream failed.
    Out(OutError),
}

impl fmt::Display for RunLineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RunLineError::Ticker { kind } => write!(f, "blaze run: the live status line's thread did not start: {kind}"),
            RunLineError::Context(why) => write!(f, "blaze run: the live status line's thread got no context: {why}"),
            RunLineError::Encode => write!(f, "blaze run: a frame of the live status line did not fit its {FRAME_BYTES} bytes (run_line.rs)"),
            RunLineError::Out(why) => write!(f, "blaze run: the live status line could not be written: {why}"),
        }
    }
}

impl core::error::Error for RunLineError {}

/// What the inline status is drawn on, read at the command's edge.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LineOpts {
    /// The error stream is a terminal a live status block can be redrawn on (blaze-screen `live`),
    /// and neither `--view json`/`agent` nor `--status-every` suppressed it.
    pub live: bool,
    /// Whether the full-screen alternate-screen dashboard is allowed (`blaze_screen::alt_screen`:
    /// `live` is true and `BLAZE_UI` did not opt out via `"inline"` or `"plain"`).
    pub alt_screen: bool,
    pub caps: Caps,
    pub terminal: Terminal,
    pub command: Command,
    pub view: View,
}

impl LineOpts {
    /// From `env`'s environment variables, whether `err` is a terminal and its size, `--color`,
    /// which command runs, `--view`, and whether `--status-every` is active. A variable the
    /// command's `Env` may not read, or a name no variable has, is the error naming it (main.rs
    /// `env_var`, the first one read), never read as unset (rule 3).
    pub(crate) fn from_env(env: Option<&Env>, err: &Out, color: Choice, command: Command, view: View, status_every: bool) -> Result<LineOpts, crate::CliError> {
        // blaze-screen names the variables it reads as it reads them (`var` answers an
        // `Option`), so the first refused variable name is kept here and re-queried once the line
        // is made (`env_var` is pure over `env` and `name`).
        let refused: core::cell::RefCell<Option<String>> = core::cell::RefCell::new(None);
        let var = |name: &str| -> Option<String> {
            match crate::env_var(env, name) {
                Ok(value) => value.map(String::from),
                // The first refused name is kept; `env_var` is re-run on it below to return its
                // exact `CliError`, while errors inside the `Fn` closure end by name.
                Err(error) => {
                    let mut slot = refused.borrow_mut();
                    if slot.is_none() {
                        *slot = Some(String::from(name));
                    }
                    bstd::error::ignored(error, Ignore::AfterFirstRefusal);
                    None
                }
            }
        };
        let line = Self::new(&var, err, color, command, view, status_every);
        if let Some(name) = refused.into_inner() {
            let _ = crate::env_var(env, &name)?;
        }
        Ok(line)
    }

    /// From the command's variables (`var`, read through `Env` by the caller), whether
    /// `err` is a terminal and its size, `--color`, the command, `--view`, and `--status-every`.
    pub(crate) fn new(var: &dyn Fn(&str) -> Option<String>, err: &Out, color: Choice, command: Command, view: View, status_every: bool) -> LineOpts {
        let on_terminal = err.is_terminal();
        let view_allows = matches!(view, View::Person);
        let live = blaze_screen::live(var, on_terminal) && view_allows && !status_every;
        let alt_screen = blaze_screen::alt_screen(var, live);
        let size = err.size();
        let cols = size.map_or(80, |size| size.cols).min(MOST_COLS);
        let rows = size.map_or(24, |size| size.rows);
        let config = Config {
            color: match color {
                Choice::Auto => Color::Auto,
                Choice::Always => Color::Always,
                Choice::Never => Color::Never,
            },
            ..Config::DEFAULT
        };
        let mut terminal = terminal::detect(&config, var, on_terminal, Some(cols));
        terminal.progress = live
            && config.progress == terminal::Auto::Auto
            && supports_osc_progress_with_tmux(var, on_terminal, config.tmux_passthrough);
        LineOpts {
            live,
            alt_screen,
            caps: Caps { live, cols, rows, unicode: blaze_screen::unicode(var) },
            terminal,
            command,
            view,
        }
    }
}

/// Persistent Cargo-style status line configuration for `blaze run` on stderr.
#[derive(Clone, Copy, Debug)]
pub(crate) struct StatusOpts {
    remote: bool,
    /// Emit persistent `Checking` / `Finished` / `Running` lines on stderr (`Command::Run`,
    /// `View::Person`, `!quiet`), both on TTYs (colored) and non-TTYs (plain).
    pub enabled: bool,
    pub terminal: Terminal,
}

impl StatusOpts {
    pub(crate) const OFF: StatusOpts = StatusOpts { remote: false, enabled: false, terminal: Terminal::PIPE };
    pub(crate) const REMOTE: StatusOpts = StatusOpts { remote: true, ..Self::OFF };

    /// Enables Cargo-style persistent stderr status lines for human-facing non-quiet `blaze run`.
    pub(crate) fn for_run(command: Command, view: View, quiet: bool, terminal: Terminal) -> StatusOpts {
        StatusOpts { remote: false, enabled: command == Command::Run && matches!(view, View::Person) && !quiet, terminal }
    }
}

/// Truncates `text` to the longest UTF-8 prefix fitting in `max_bytes`.
fn truncate_utf8(text: &str, max_bytes: usize) -> &str {
    if text.len() <= max_bytes {
        return text;
    }
    let mut take = max_bytes;
    while take > 0 && !text.is_char_boundary(take) {
        take -= 1;
    }
    &text[..take]
}

/// Bounded inline writer that caps output at `N - 4` bytes and flags truncation cleanly.
struct CappedLine<const N: usize> {
    buf: LineBuf<N>,
    truncated: bool,
}

impl<const N: usize> CappedLine<N> {
    const fn new() -> Self {
        Self { buf: LineBuf::new(), truncated: false }
    }
}

impl<const N: usize> fmt::Write for CappedLine<N> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.truncated {
            return Ok(());
        }
        let limit = N.saturating_sub(4);
        let room = limit.saturating_sub(self.buf.as_bytes().len());
        if s.len() <= room {
            let _ = self.buf.write_str(s);
        } else {
            let _ = self.buf.write_str(truncate_utf8(s, room));
            self.truncated = true;
        }
        Ok(())
    }
}

/// Resolved target metadata saved once `run_package::Program` is picked and emitted atomically
/// on `Step::Started` right after erasing the inline TUI and right before spawning the child.
struct LaunchInfo {
    package: LineBuf<LAUNCH_PKG_BYTES>,
    cmd: LineBuf<LAUNCH_CMD_BYTES>,
}

impl LaunchInfo {
    fn new(package: &str, bin: &str, args: &[&str]) -> Self {
        let mut pkg_buf = LineBuf::<LAUNCH_PKG_BYTES>::new();
        let _ = pkg_buf.write_str(truncate_utf8(package, LAUNCH_PKG_BYTES));
        let mut capped = CappedLine::<LAUNCH_CMD_BYTES>::new();
        let _ = write_command_line(&mut capped, bin, args);
        if capped.truncated {
            let _ = capped.buf.write_str("...");
        }
        Self { package: pkg_buf, cmd: capped.buf }
    }
}

fn write_checking_line(cx: &Cx, err: &Out, terminal: &Terminal, failed: &mut Option<RunLineError>, target: &str) {
    if failed.is_some() {
        return;
    }
    let mut buf = LineBuf::<STATUS_BYTES>::new();
    let trimmed = truncate_utf8(target, 512);
    if write_status_line(&mut buf, terminal, StatusVerb::Checking, format_args!("{trimmed}")).is_err() {
        *failed = Some(RunLineError::Encode);
        return;
    }
    if let Err(why) = err.write_all(cx, buf.as_bytes()).and_then(|()| err.flush(cx)) {
        *failed = Some(RunLineError::Out(why));
    }
}

fn write_started_lines(
    cx: &Cx,
    err: &Out,
    terminal: &Terminal,
    failed: &mut Option<RunLineError>,
    launch: &LaunchInfo,
    elapsed_ms: u64,
) {
    if failed.is_some() {
        return;
    }
    let mut dur = LineBuf::<32>::new();
    if write_elapsed_secs(&mut dur, elapsed_ms).is_err() {
        *failed = Some(RunLineError::Encode);
        return;
    }
    let erased = blaze_own::Erased::new(cx.frame());
    let alloc = erased.handle();
    let mut lines = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
    let mut buf = crate::grant_spec::TryStringWriter::new(&mut lines);
    let mut command = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
    use blaze_report::palette::Depth;
    let caps = match terminal.depth() {
        Depth::None => blaze_report::frame::Caps::LINES,
        Depth::Ansi16 | Depth::Ansi256 | Depth::True => blaze_report::frame::Caps::ANSI,
    };
    with alloc = alloc { blaze_report::frame::code(&mut command.0, launch.cmd.as_str(), caps); }
    let pkg = launch.package.as_str();
    let finished_ok = if pkg.is_empty() {
        write_status_line(&mut buf, terminal, StatusVerb::Finished, format_args!("in {}", dur.as_str()))
    } else {
        write_status_line(&mut buf, terminal, StatusVerb::Finished, format_args!("{pkg} in {}", dur.as_str()))
    };
    if finished_ok.is_err()
        || write_status_line(&mut buf, terminal, StatusVerb::Running, format_args!("{}", command.as_str())).is_err()
    {
        *failed = Some(RunLineError::Encode);
        return;
    }
    if let Err(why) = err.write_all(cx, lines.0.as_bytes()).and_then(|()| err.flush(cx)) {
        *failed = Some(RunLineError::Out(why));
    }
}

/// Reusable heap-allocated [`FRAME_BYTES`] frame buffer held inside [`Shared`] so wide
/// `200x50` truecolor dashboard frames never overflow `RunLineError::Encode` and never bloat
/// thread stacks.
struct FrameBuf {
    bytes: std::boxed::Box<[u8]>,
    len: usize,
}

impl FrameBuf {
    fn new(cap: usize) -> Self {
        Self { bytes: std::vec![0u8; cap].into_boxed_slice(), len: 0 }
    }

    fn clear(&mut self) {
        self.len = 0;
    }

    fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl fmt::Write for FrameBuf {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let end = self.len.checked_add(s.len()).ok_or(fmt::Error)?;
        let Some(room) = self.bytes.get_mut(self.len..end) else {
            return Err(fmt::Error);
        };
        room.copy_from_slice(s.as_bytes());
        self.len = end;
        Ok(())
    }
}

/// What both threads touch, behind [`Line::shared`].
struct Shared<'a> {
    core: RunStatus,
    err: &'a Out,
    terminal: Terminal,
    status: StatusOpts,
    launch: Option<LaunchInfo>,
    /// Reusable heap-allocated `FRAME_BYTES` frame encoder buffer (never stack-allocated).
    frame_buf: FrameBuf,
    /// Whether the alternate screen is allowed by environment (`BLAZE_UI` not `"inline"`/`"plain"`).
    allow_alt_screen: bool,
    /// Whether `EnterAltScreen` or `EnterTestTui` has been written to `err` and not yet balanced
    /// by `LeaveAltScreen` or [`LEAVE_ALT_EMERGENCY`].
    alt_screen_written: bool,
    /// Whether an active OSC 9;4 progress bar was emitted and must be cleared (`\x1b]9;4;0\x07`)
    /// on exit, error, Ctrl-C, or panic unwind.
    osc_progress_written: bool,
    /// The first failure; nothing more is written after it.
    failed: Option<RunLineError>,
}

impl Shared<'_> {
    /// The frame due now, if any, written.
    fn due(&mut self, cx: &Cx) {
        let Shared { core, err, terminal, frame_buf, alt_screen_written, osc_progress_written, failed, .. } = self;
        if let Some(frame) = core.frame() {
            put(cx, err, terminal, frame_buf, alt_screen_written, osc_progress_written, failed, &frame);
        }
    }

    /// Emits `Finished` and `Running` once when `Step::Started` fires (after `due` erased the TUI).
    fn emit_started(&mut self, cx: &Cx, elapsed_ms: u64) {
        if !self.status.enabled {
            return;
        }
        let Some(launch) = self.launch.take() else {
            return;
        };
        let Shared { err, status, failed, .. } = self;
        write_started_lines(cx, err, &status.terminal, failed, &launch, elapsed_ms);
    }
}

/// `frame` written to `err` through the reusable heap `frame_buf`. Once a non-exit write fails
/// (`failed.is_some()`), further draws are skipped; however, [`StatusFrame::LeaveAltScreen`] is
/// ALWAYS attempted while `*alt_screen_written` is true so the terminal is never left stuck in
/// the alternate screen.
#[expect(clippy::too_many_arguments, reason = "internal frame writer keeping lock borrows split")]
fn put(
    cx: &Cx,
    err: &Out,
    terminal: &Terminal,
    frame_buf: &mut FrameBuf,
    alt_screen_written: &mut bool,
    osc_progress_written: &mut bool,
    failed: &mut Option<RunLineError>,
    frame: &StatusFrame<'_>,
) {
    let is_leave_alt = matches!(frame, StatusFrame::LeaveAltScreen);
    let is_clear = matches!(frame, StatusFrame::LeaveAltScreen | StatusFrame::EraseRemote | StatusFrame::Erase | StatusFrame::EraseLines(_));
    if failed.is_some() && !matches!(frame, StatusFrame::EraseRemote) && !(is_leave_alt && *alt_screen_written) {
        return;
    }
    if matches!(frame, StatusFrame::EnterAltScreen(_) | StatusFrame::EnterTestTui(_)) {
        // Mark entered before writing so even a partial write triggers emergency restore on drop.
        *alt_screen_written = true;
    }
    if terminal.progress && !is_clear && !matches!(frame, StatusFrame::Remote { .. }) {
        *osc_progress_written = true;
    }
    frame_buf.clear();
    if encode_status(frame, terminal, frame_buf).is_err() {
        if is_leave_alt && *alt_screen_written
            && err.write_all(cx, LEAVE_ALT_EMERGENCY).and_then(|()| err.flush(cx)).is_ok()
        {
            *alt_screen_written = false;
            *osc_progress_written = false;
        }
        if failed.is_none() {
            *failed = Some(RunLineError::Encode);
        }
        return;
    }
    match err.write_all(cx, frame_buf.as_bytes()).and_then(|()| err.flush(cx)) {
        Ok(()) => {
            if is_leave_alt {
                *alt_screen_written = false;
            }
            if is_clear {
                *osc_progress_written = false;
            }
        }
        Err(why) => {
            if matches!(frame, StatusFrame::Remote { .. } | StatusFrame::EraseRemote) {
                // A short write may have stopped after disabling wrap or before clearing the row.
                // Preserve the first error even if the stream refuses recovery too.
                _ = err.write_all(cx, blaze_screen::ERASE_REMOTE_EMERGENCY).and_then(|()| err.flush(cx));
            }
            if failed.is_none() {
                *failed = Some(RunLineError::Out(why));
            }
        }
    }
}

/// The line: the core and the error stream behind one lock, the ticker's signal, the erase
/// acknowledgement signal, and the clock the times are read from (milliseconds since `began`).
struct Line<'a> {
    shared: Lock<Shared<'a>>,
    woken: Signal,
    erased: Signal,
    clock: &'a Clock,
    began: Instant,
}

/// Zero-allocation, bounded live per-core OS CPU & per-worker-slot duty sampler driven on the
/// TUI ticker thread every [`CORE_SAMPLE_EVERY_MS`] ms.
struct CoreLoadSampler {
    prev_ticks: [blaze_sys::CoreTicks; blaze_sys::MAX_CORES],
    prev_count: usize,
    has_prev: bool,
    last_sample_ms: Option<u64>,
    worker_duty: blaze_screen::WorkerDutyTracker,
}

impl CoreLoadSampler {
    fn new() -> Self {
        let mut prev_ticks = [blaze_sys::CoreTicks::ZERO; blaze_sys::MAX_CORES];
        let (prev_count, has_prev) = match blaze_sys::sample_per_core_ticks(&mut prev_ticks) {
            Ok(n) => (n, n > 0),
            Err(_) => (0, false),
        };
        Self {
            prev_ticks,
            prev_count,
            has_prev,
            last_sample_ms: None,
            worker_duty: blaze_screen::WorkerDutyTracker::EMPTY,
        }
    }

    fn is_due(&self, now_ms: u64) -> bool {
        match self.last_sample_ms {
            None => now_ms >= CORE_SAMPLE_EVERY_MS,
            Some(prev) => now_ms.saturating_sub(prev) >= CORE_SAMPLE_EVERY_MS,
        }
    }

    fn sample(
        &mut self,
        now_ms: u64,
        workers: Option<blaze_screen::WorkerCounts>,
    ) -> Option<blaze_screen::CoreUtilization> {
        self.last_sample_ms = Some(now_ms);
        let mut util = blaze_screen::CoreUtilization::EMPTY;

        if let Some(wc) = workers {
            self.worker_duty.record_active_count(usize::from(wc.active), usize::from(wc.total));
            let mut wpcts = [0u8; blaze_screen::MAX_WORKERS];
            let wn = usize::from(self.worker_duty.write_pct(&mut wpcts)).min(blaze_screen::MAX_WORKERS);
            if wn > 0 {
                util.set_worker_busy_pct(&wpcts[..wn]);
            }
        }

        let mut curr = [blaze_sys::CoreTicks::ZERO; blaze_sys::MAX_CORES];
        if let Ok(n @ 1..) = blaze_sys::sample_per_core_ticks(&mut curr) {
            if self.has_prev && self.prev_count == n {
                let mut pcts = [0u8; blaze_sys::MAX_CORES];
                let got = blaze_sys::compute_per_core_pct(&self.prev_ticks[..n], &curr[..n], &mut pcts);
                if got > 0 {
                    util.set_os_pct(&pcts[..got]);
                }
            }
            self.prev_ticks[..n].copy_from_slice(&curr[..n]);
            self.prev_count = n;
            self.has_prev = true;
        }

        if util.is_empty() { None } else { Some(util) }
    }
}

impl Line<'_> {
    fn now_ms(&self) -> u64 {
        let since = self.clock.now().since(self.began).unwrap_or(Duration::ZERO);
        u64::try_from(since.as_millis()).unwrap_or(u64::MAX)
    }

    /// The ticker's loop: what time makes due written, until the line is over.
    fn tick(&self, spawner: &CxSpawn) {
        let cx = match spawner.cx(Duration::MAX, TICKER_SCRATCH) {
            Ok(cx) => cx,
            Err(why) => {
                let mut shared = self.shared.lock();
                if shared.failed.is_none() {
                    shared.failed = Some(RunLineError::Context(why));
                }
                self.erased.notify_all();
                return;
            }
        };
        // CPU deltas invalidate a dashboard frame, but a remote label only changes on phase
        // transitions and resize. Do not keep repainting the same row on telemetry ticks.
        let remote = self.shared.lock().status.remote;
        let mut sampler = (!remote).then(CoreLoadSampler::new);
        let mut shared = self.shared.lock();
        while !shared.core.is_over() {
            let now = self.now_ms();
            if let Some(sampler) = sampler.as_mut().filter(|sample| sample.is_due(now)) {
                let workers = shared.core.worker_counts();
                drop(shared);
                let sampled = sampler.sample(now, workers);
                shared = self.shared.lock();
                if shared.core.is_over() {
                    break;
                }
                if let Some(util) = sampled {
                    shared.core.set_core_utilization(util);
                }
            }
            shared.core.at(now);
            if let Some(size) = shared.err.size() {
                let rows = if shared.allow_alt_screen { size.rows } else { size.rows.min(13) };
                shared.core.resize_size(size.cols.min(MOST_COLS), rows);
            }
            shared.due(&cx);
            if !shared.core.is_drawn() {
                self.erased.notify_all();
            }
            let max_sleep = if shared.core.worker_counts().is_some() {
                Duration::from_millis(CORE_SAMPLE_EVERY_MS)
            } else {
                IDLE
            };
            let wait = shared
                .core
                .next_ms()
                .map_or(max_sleep, |at| Duration::from_millis(at.saturating_sub(now).max(1)));
            self.woken.wait_for(&mut shared, wait.min(max_sleep));
        }
        self.erased.notify_all();
    }

    /// The line over: erased (or alternate screen left) if on the terminal, OSC 9;4 cleared,
    /// the ticker told to end, the first failure returned. A second call writes nothing once the
    /// terminal is clean.
    fn finish(&self, cx: &Cx) -> Result<(), RunLineError> {
        let mut shared = self.shared.lock();
        let Shared { core, err, terminal, frame_buf, alt_screen_written, osc_progress_written, failed, .. } = &mut *shared;
        if let Some(frame) = core.finish() {
            put(cx, err, terminal, frame_buf, alt_screen_written, osc_progress_written, failed, &frame);
        }
        // Guarantee the alternate screen and OSC 9;4 progress bar are ALWAYS cleared on normal
        // exit, error `?`, Ctrl-C, and panic unwind even if a prior error left flags set.
        if *alt_screen_written {
            _ = err.write_all(cx, LEAVE_ALT_EMERGENCY).and_then(|()| err.flush(cx));
            *alt_screen_written = false;
            *osc_progress_written = false;
        } else if *osc_progress_written {
            let mut clear_buf = LineBuf::<64>::new();
            let bytes = if write_osc_progress(&mut clear_buf, OscProgress::Clear, true, terminal.tmux).is_ok() {
                clear_buf.as_bytes()
            } else {
                OSC_PROGRESS_CLEAR
            };
            _ = err.write_all(cx, bytes).and_then(|()| err.flush(cx));
            *osc_progress_written = false;
        }
        self.woken.notify_all();
        self.erased.notify_all();
        failed.take().map_or(Ok(()), Err)
    }
}

/// The sink the run is handed, on the command's thread with its context.
struct Watching<'l, 'a> {
    line: &'l Line<'a>,
    cx: &'l Cx,
}

impl Watch for Watching<'_, '_> {
    fn see(&self, step: Step<'_>) {
        let now = self.line.now_ms();
        let mut shared = self.line.shared.lock();
        let before = shared.core.next_ms();
        shared.core.see(now, step);
        shared.due(self.cx);
        if !shared.core.is_drawn() {
            self.line.erased.notify_all();
        }
        if matches!(step, Step::Started) {
            shared.emit_started(self.cx, now);
        }
        // The ticker is woken only when the event moved its next time earlier.
        if shared.core.next_ms().map_or(false, |at| before.map_or(true, |was| at < was)) {
            self.line.woken.notify_one();
        }
    }

    fn paths(&self) -> bool {
        true
    }
}

/// Non-TTY persistent status sink (no ticker thread, no inline TUI redraws).
struct PlainState {
    launch: Option<LaunchInfo>,
    failed: Option<RunLineError>,
}

struct PlainStatus<'l, 'a> {
    cx: &'l Cx,
    err: &'a Out,
    clock: &'a Clock,
    began: Instant,
    status: StatusOpts,
    state: RefCell<PlainState>,
}

impl PlainStatus<'_, '_> {
    fn now_ms(&self) -> u64 {
        let since = self.clock.now().since(self.began).unwrap_or(Duration::ZERO);
        u64::try_from(since.as_millis()).unwrap_or(u64::MAX)
    }

    fn checking(&self, target: &str) {
        if !self.status.enabled {
            return;
        }
        let mut state = self.state.borrow_mut();
        write_checking_line(self.cx, self.err, &self.status.terminal, &mut state.failed, target);
    }

    fn set_launch(&self, package: &str, bin: &str, args: &[&str]) {
        if !self.status.enabled {
            return;
        }
        self.state.borrow_mut().launch = Some(LaunchInfo::new(package, bin, args));
    }

    fn finish(&self) -> Result<(), RunLineError> {
        self.state.borrow_mut().failed.take().map_or(Ok(()), Err)
    }
}

impl Watch for PlainStatus<'_, '_> {
    fn see(&self, step: Step<'_>) {
        if !self.status.enabled || !matches!(step, Step::Started) {
            return;
        }
        let now = self.now_ms();
        let mut state = self.state.borrow_mut();
        let Some(launch) = state.launch.take() else {
            return;
        };
        write_started_lines(self.cx, self.err, &self.status.terminal, &mut state.failed, &launch, now);
    }

    fn paths(&self) -> bool {
        false
    }
}

enum StatusTarget<'l, 'a> {
    Off,
    Live { line: &'l Line<'a>, cx: &'l Cx },
    Plain { plain: &'l PlainStatus<'l, 'a> },
}

/// Handle for emitting persistent Cargo-style `blaze run` stderr status lines without
/// interleaving with the live inline TUI or the child process.
pub(crate) struct RunStatusOut<'l, 'a> {
    target: StatusTarget<'l, 'a>,
}

impl RunStatusOut<'_, '_> {
    pub(crate) const NONE: RunStatusOut<'static, 'static> = RunStatusOut { target: StatusTarget::Off };

    /// Set the one remote phase label. A cached source tree only arms the label in case
    /// the image turns out to need compilation.
    pub(crate) fn remote_phase(&self, label: &str, active: bool) {
        if let StatusTarget::Live { line, cx } = self.target {
            let mut shared = line.shared.lock();
            shared.core.remote_phase(line.now_ms(), label, active);
            shared.due(cx);
            line.woken.notify_one();
        }
    }

    /// Writes `    Checking <target>` to stderr (erasing any active live TUI first).
    pub(crate) fn checking(&self, target: &str) {
        match self.target {
            StatusTarget::Off => {}
            StatusTarget::Live { line, cx } => {
                let now = line.now_ms();
                let mut shared = line.shared.lock();
                if !shared.status.enabled {
                    return;
                }
                shared.core.see(now, Step::Says);
                shared.due(cx);
                let Shared { err, status, failed, .. } = &mut *shared;
                write_checking_line(cx, err, &status.terminal, failed, target);
            }
            StatusTarget::Plain { plain } => plain.checking(target),
        }
    }

    /// Registers the resolved binary target and arguments so `Step::Started` emits
    /// `    Finished <package> in <X.XXs>` and ``     Running `<bin> <args...>` ``
    /// atomically right after erasing the inline TUI and right before spawning the child.
    pub(crate) fn set_launch(&self, package: &str, bin: &str, args: &[&str]) {
        match self.target {
            StatusTarget::Off => {}
            StatusTarget::Live { line, .. } => {
                let mut shared = line.shared.lock();
                if shared.status.enabled {
                    shared.launch = Some(LaunchInfo::new(package, bin, args));
                }
            }
            StatusTarget::Plain { plain } => plain.set_launch(package, bin, args),
        }
    }
}

/// Ends the line on every way out of [`watched`]'s work, an unwind too: the ticker then ends
/// and the scope's join returns.
struct Over<'l, 'a> {
    line: &'l Line<'a>,
    cx: &'l Cx,
}

impl Drop for Over<'_, '_> {
    fn drop(&mut self) {
        // On the way out after `watched` finished, this writes nothing; on an unwind, the
        // panic is the command's error, and the erase is all that is wanted of it.
        _ = self.line.finish(self.cx);
    }
}

/// Thread-safe progress sink for background watchers (e.g. `engine_status::watched`): updates
/// `RunStatus` and wakes the ticker thread to draw the next frame without touching `Cx`.
pub(crate) struct ProgressSink<'l, 'a> {
    line: Option<&'l Line<'a>>,
}

impl ProgressSink<'_, '_> {
    pub(crate) const NONE: ProgressSink<'static, 'static> = ProgressSink { line: None };
}

impl Watch for ProgressSink<'_, '_> {
    fn see(&self, step: Step<'_>) {
        let Some(line) = self.line else { return };
        let now = line.now_ms();
        let mut shared = line.shared.lock();
        shared.core.see(now, step);
        line.woken.notify_one();
        // When clearing before command/diagnostic output, wait until the ticker has actually
        // flushed the erase frame to stderr so lines never interleave.
        if matches!(step, Step::Says | Step::Started | Step::Answers) {
            let mut spins = 0u8;
            while shared.core.is_drawn() && !shared.core.is_over() && shared.failed.is_none() && spins < 20 {
                line.erased.wait_for(&mut shared, ERASE_WAIT);
                spins += 1;
            }
        }
    }

    fn paths(&self) -> bool {
        self.line.is_some()
    }
}

/// Mutable state behind [`PlainBuildSink`]'s single lock: tracks active stage timing, periodic
/// progress cadence, and the first write failure.
struct PlainBuildState {
    stage: Option<&'static str>,
    check_reported: bool,
    stage_started_ms: u64,
    last_emit_ms: Option<u64>,
    stopped: bool,
    failed: Option<RunLineError>,
}

/// Zero-ANSI, thread-safe 2-second per-phase heartbeat and slow-stage progress sink for non-TTY
/// `blaze build` (piped/CI/agent stderr or explicit `--status-every`). Emits crisp
/// `blaze build: N/M | check ... | opt ... | codegen ... | commit ... | link ... | RSS [🚨 1c-stall: ...]`
/// heartbeats every `every_ms` (default 2s) and `blaze build: finished <stage> in <X.Xs>` whenever
/// a stage exceeds [`SLOW_STAGE_MS`], staying completely silent on fast builds.
pub(crate) struct PlainBuildSink<'l, 'a> {
    spawner: &'l CxSpawn,
    err: &'a Out,
    clock: &'a Clock,
    began: Instant,
    every_ms: u64,
    telemetry: std::sync::Arc<crate::code_pool::BuildTelemetry>,
    state: Lock<PlainBuildState>,
    stop_signal: Signal,
}

const _: () = {
    const fn assert_sync<T: Sync>() {}
    assert_sync::<PlainBuildSink<'static, 'static>>();
};

impl<'l, 'a> PlainBuildSink<'l, 'a> {
    fn new(
        spawner: &'l CxSpawn,
        err: &'a Out,
        clock: &'a Clock,
        every_ms: u64,
        telemetry: std::sync::Arc<crate::code_pool::BuildTelemetry>,
    ) -> Self {
        Self {
            spawner,
            err,
            clock,
            began: clock.now(),
            every_ms: every_ms.max(1),
            telemetry,
            state: Lock::new(
                "run.line.plain_build",
                PlainBuildState {
                    stage: None,
                    check_reported: false,
                    stage_started_ms: 0,
                    last_emit_ms: None,
                    stopped: false,
                    failed: None,
                },
            ),
            stop_signal: Signal::new("run.line.plain_build.stop"),
        }
    }

    fn now_ms(&self) -> u64 {
        let since = self.clock.now().since(self.began).unwrap_or(Duration::ZERO);
        u64::try_from(since.as_millis()).unwrap_or(u64::MAX)
    }

    fn write_line(&self, failed: &mut Option<RunLineError>, args: fmt::Arguments<'_>) {
        if failed.is_some() {
            return;
        }
        let mut buf = LineBuf::<PLAIN_BUILD_LINE_BYTES>::new();
        if fmt::write(&mut buf, args).is_err() || buf.write_str("\n").is_err() {
            *failed = Some(RunLineError::Encode);
            return;
        }
        let wcx = match self.spawner.cx(Duration::MAX, TICKER_SCRATCH) {
            Ok(cx) => cx,
            Err(why) => {
                *failed = Some(RunLineError::Context(why));
                return;
            }
        };
        if let Err(why) = self.err.write_all(&wcx, buf.as_bytes()).and_then(|()| self.err.flush(&wcx)) {
            *failed = Some(RunLineError::Out(why));
        }
    }

    fn emit_heartbeat(&self, failed: &mut Option<RunLineError>) {
        if failed.is_some() {
            return;
        }
        let snap = self.telemetry.snapshot_live();
        let mut buf = LineBuf::<PLAIN_BUILD_LINE_BYTES>::new();
        if crate::code_pool::format_heartbeat_line(&snap, &mut buf).is_err() || buf.write_str("\n").is_err() {
            *failed = Some(RunLineError::Encode);
            return;
        }
        let wcx = match self.spawner.cx(Duration::MAX, TICKER_SCRATCH) {
            Ok(cx) => cx,
            Err(why) => {
                *failed = Some(RunLineError::Context(why));
                return;
            }
        };
        if let Err(why) = self.err.write_all(&wcx, buf.as_bytes()).and_then(|()| self.err.flush(&wcx)) {
            *failed = Some(RunLineError::Out(why));
        }
    }

    fn maybe_emit_due(&self, state: &mut PlainBuildState, now_ms: u64) {
        let since_emit = now_ms.saturating_sub(state.last_emit_ms.unwrap_or(state.stage_started_ms));
        if since_emit >= self.every_ms {
            state.last_emit_ms = Some(now_ms);
            self.emit_heartbeat(&mut state.failed);
        }
    }

    /// Background 2-second heartbeat ticker for non-simulated runs: catches silent 1-core stalls
    /// (such as long `store::commit`, `link`, or `engine_check` phases that emit no `Step::Activity`).
    fn tick_heartbeat(&self) {
        let wait = Duration::from_millis(self.every_ms);
        let mut state = self.state.lock();
        while !state.stopped && state.failed.is_none() {
            self.stop_signal.wait_for(&mut state, wait);
            if state.stopped || state.failed.is_some() {
                break;
            }
            if state.stage.is_some() {
                let now_ms = self.now_ms();
                self.maybe_emit_due(&mut state, now_ms);
            }
        }
    }

    fn maybe_finish_stage(&self, state: &mut PlainBuildState, now_ms: u64) {
        let Some(prev) = state.stage else {
            return;
        };
        let stage_ms = now_ms.saturating_sub(state.stage_started_ms);
        if stage_ms >= SLOW_STAGE_MS {
            let tenths = stage_ms.saturating_add(50) / 100;
            self.write_line(
                &mut state.failed,
                format_args!("blaze build: finished {prev} in {}.{}s", tenths / 10, tenths % 10),
            );
        }
    }

    fn transition_stage(&self, state: &mut PlainBuildState, next: &'static str, now_ms: u64) {
        if state.stage == Some(next) {
            return;
        }
        self.maybe_finish_stage(state, now_ms);
        state.stage = Some(next);
        state.stage_started_ms = now_ms;
        state.last_emit_ms = Some(now_ms);
    }

    fn stop_ticker(&self) {
        let mut state = self.state.lock();
        state.stopped = true;
        self.stop_signal.notify_all();
    }

    fn finish(&self) -> Result<(), RunLineError> {
        let now_ms = self.now_ms();
        let mut state = self.state.lock();
        state.stopped = true;
        self.stop_signal.notify_all();
        self.maybe_finish_stage(&mut state, now_ms);
        state.stage = None;
        let _ = self.telemetry.finish_snapshot();
        state.failed.take().map_or(Ok(()), Err)
    }
}

/// Ensures [`PlainBuildSink`]'s scoped heartbeat ticker always wakes and exits even if `work` unwinds.
struct PlainBuildOver<'s, 'l, 'a>(&'s PlainBuildSink<'l, 'a>);

impl Drop for PlainBuildOver<'_, '_, '_> {
    fn drop(&mut self) {
        self.0.stop_ticker();
    }
}

impl Watch for PlainBuildSink<'_, '_> {
    fn see(&self, step: Step<'_>) {
        let now_ms = self.now_ms();
        let mut state = self.state.lock();
        match step {
            Step::Began(stage) => {
                state.check_reported = false;
                let word = stage.word();
                self.transition_stage(&mut state, word, now_ms);
                self.telemetry.set_active(
                    crate::code_pool::BuildPhase::from_stage_word(word),
                    1,
                    word,
                );
            }
            Step::Activity(act) => {
                state.check_reported = false;
                self.transition_stage(&mut state, act.verb, now_ms);
                let workers = act.active.max(1);
                if let Some((done, total)) = act.progress {
                    self.telemetry.set_progress(u64::from(done), u64::from(total));
                }
                let top_span = act
                    .groups
                    .first()
                    .and_then(|g| g.items.first())
                    .map(|it| it.label)
                    .filter(|s| !s.is_empty())
                    .or(act.hint)
                    .unwrap_or(act.verb);
                let phase = crate::code_pool::BuildPhase::from_stage_word(act.verb);
                self.telemetry.set_active(phase, workers, top_span);
                self.maybe_emit_due(&mut state, now_ms);
            }
            Step::Dashboard(snap) => {
                // The check watcher keeps publishing while the coordinator saves the
                // answer after reporting diagnostics. This is still the same check.
                state.check_reported &= snap.verb == "checking";
                let stage = if state.check_reported {
                    "finalizing check"
                } else {
                    snap.verb
                };
                self.transition_stage(&mut state, stage, now_ms);
                let workers = u32::from(snap.active_workers).max(1);
                if snap.total > 0 {
                    self.telemetry.set_progress(u64::from(snap.done), u64::from(snap.total));
                }
                let phase = crate::code_pool::BuildPhase::from_stage_word(snap.verb);
                self.telemetry.set_active(phase, workers, snap.top_root_cause().unwrap_or(stage));
                self.maybe_emit_due(&mut state, now_ms);
            }
            Step::Progress { stage, done, total, .. } => {
                state.check_reported = false;
                self.transition_stage(&mut state, stage, now_ms);
                self.telemetry.set_progress(u64::from(done), u64::from(total));
                let phase = crate::code_pool::BuildPhase::from_stage_word(stage);
                self.telemetry.set_active(phase, 1, stage);
                self.maybe_emit_due(&mut state, now_ms);
            }
            Step::Says => {
                self.maybe_finish_stage(&mut state, now_ms);
                if state.stage == Some("checking") {
                    state.check_reported = true;
                }
                state.stage = None;
                self.telemetry.set_active(crate::code_pool::BuildPhase::Idle, 0, "");
            }
            Step::Target(_)
            | Step::Placed { .. }
            | Step::Resolving { .. }
            | Step::Answered(_)
            | Step::Started
            | Step::Waits
            | Step::Answers
            | Step::ProgressCap(_)
            | Step::TestTui(_)
            | Step::Workers(_) => {}
        }
    }

    fn paths(&self) -> bool {
        true
    }
}

/// `blaze build` progress wrapper: installs command-scoped [`crate::code_pool::BuildTelemetry`]
/// for live per-phase counters, `.blaze/profile.txt`, and `--stats`; uses the live inline TUI on
/// interactive TTYs (`opts.live`), [`PlainBuildSink`] with 2-second heartbeats + `🚨 1c-stall`
/// detection when `!opts.live && !quiet && matches!(opts.view, View::Person)`, and [`Unwatched`]
/// otherwise.
pub(crate) fn watched_build<R>(
    cx: &Cx,
    err: &Out,
    clock: &Clock,
    opts: LineOpts,
    every: Option<Duration>,
    quiet: bool,
    work: impl FnOnce(&dyn Watch, &(dyn Watch + Sync)) -> R,
) -> Result<R, RunLineError> {
    let telemetry = std::sync::Arc::new(crate::code_pool::BuildTelemetry::new(clock.clone()));
    let _telemetry_guard = crate::code_pool::ActiveTelemetryGuard::install(std::sync::Arc::clone(&telemetry));
    if opts.live {
        return watched(cx, err, clock, opts, work);
    }
    if !quiet && matches!(opts.view, View::Person) {
        let spawner = cx.spawner();
        let every_ms = u64::try_from(every.unwrap_or(DEFAULT_PLAIN_BUILD_EVERY).as_millis())
            .unwrap_or(u64::MAX)
            .max(1);
        let sink = PlainBuildSink::new(&spawner, err, clock, every_ms, telemetry);
        if cx.is_simulated() {
            let got = work(&sink, &sink);
            return sink.finish().map(|()| got);
        }
        return std::thread::scope(|scope| {
            std::thread::Builder::new()
                .name(std::string::String::from("blaze build heartbeat"))
                .spawn_scoped(scope, || sink.tick_heartbeat())
                .map_err(|why| RunLineError::Ticker { kind: why.kind() })?;
            let over = PlainBuildOver(&sink);
            let got = work(&sink, &sink);
            let done = sink.finish();
            drop(over);
            done.map(|()| got)
        });
    }
    Ok(work(&Unwatched, &ProgressSink::NONE))
}

/// `work` run with the live inline TUI sink when `opts` says the error stream is a live terminal,
/// else with [`Unwatched`]: the inline TUI is erased and its thread joined before this returns, on
/// every path. `Err` only when the line itself failed (the work's value is then dropped: the
/// command ends with that error, rule 3).
pub(crate) fn watched<R>(
    cx: &Cx,
    err: &Out,
    clock: &Clock,
    opts: LineOpts,
    work: impl FnOnce(&dyn Watch, &(dyn Watch + Sync)) -> R,
) -> Result<R, RunLineError> {
    watched_run(cx, err, clock, opts, StatusOpts::OFF, |watch, bg, _| work(watch, bg))
}

/// Like [`watched`], additionally coordinating persistent Cargo-style `blaze run` stderr status
/// lines (`Checking`, `Finished`, `Running`) behind the same lock as the live inline TUI on TTYs
/// and directly on `err` off TTYs (without spawning a ticker thread).
pub(crate) fn watched_run<R>(
    cx: &Cx,
    err: &Out,
    clock: &Clock,
    opts: LineOpts,
    status: StatusOpts,
    work: impl FnOnce(&dyn Watch, &(dyn Watch + Sync), &RunStatusOut<'_, '_>) -> R,
) -> Result<R, RunLineError> {
    if !opts.live {
        if !status.enabled {
            return Ok(work(&Unwatched, &ProgressSink::NONE, &RunStatusOut::NONE));
        }
        let plain = PlainStatus {
            cx,
            err,
            clock,
            began: clock.now(),
            status,
            state: RefCell::new(PlainState { launch: None, failed: None }),
        };
        let status_out = RunStatusOut { target: StatusTarget::Plain { plain: &plain } };
        let got = work(&plain, &ProgressSink::NONE, &status_out);
        return plain.finish().map(|()| got);
    }
    let spawner = cx.spawner();
    let allow_alt_screen = opts.alt_screen && opts.live;
    let mut caps = opts.caps;
    if !allow_alt_screen {
        // `BLAZE_UI=inline` keeps the compact inline `StatusBlock` even on wide/tall terminals
        // (`LayoutMode::Compact` is selected whenever `rows < 14`, while still fitting all 4 `WorkKind`s).
        caps.rows = caps.rows.min(13);
    }
    let core = if status.remote {
        RunStatus::remote(caps)
    } else {
        RunStatus::new(RunStatusOpts { caps, command: opts.command })
    };
    let line = Line {
        shared: Lock::new(
            "run.line",
            Shared {
                core,
                err,
                terminal: opts.terminal,
                status,
                launch: None,
                frame_buf: FrameBuf::new(FRAME_BYTES),
                allow_alt_screen,
                alt_screen_written: false,
                osc_progress_written: false,
                failed: None,
            },
        ),
        woken: Signal::new("run.line.due"),
        erased: Signal::new("run.line.erased"),
        clock,
        began: clock.now(),
    };
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name(std::string::String::from("blaze run line"))
            .spawn_scoped(scope, || line.tick(&spawner))
            .map_err(|why| RunLineError::Ticker { kind: why.kind() })?;
        let over = Over { line: &line, cx };
        let bg = ProgressSink { line: Some(&line) };
        let status_out = if status.enabled || status.remote {
            RunStatusOut { target: StatusTarget::Live { line: &line, cx } }
        } else {
            RunStatusOut { target: StatusTarget::Off }
        };
        let got = work(&Watching { line: &line, cx }, &bg, &status_out);
        let done = line.finish(cx);
        drop(over);
        done.map(|()| got)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::term::{Size, Tty};

    /// A variable the status line reads that the command's `Env` may not read is the error
    /// naming it, never read as unset: before, a narrowed `Env` drew the line as if `TERM`,
    /// `NO_COLOR` and the rest were unset. With `refused.set` removed from `from_env`, the
    /// narrowed read answers `Ok` and the first assert fails.
    #[test]
    fn a_status_line_variable_the_env_may_not_read_is_an_error() {
        // A terminal, so every variable the line is drawn by is read.
        let tty = Io::simulated(SimWorld::new(4, Limits::USUAL));
        tty.script(|host| {
            host.ttys[1] = Tty::Terminal(Some(Size { cols: 100, rows: 24 }));
        }).expect("sim host");
        let err = tty.need_err().expect("err");
        let vars = bstd::env::Vars::from_pairs_in(&[("TERM", "dumb")], blaze_own::testing::heap().shared());
        let whole = Env::from_vars(vars);
        let home = bstd::env::VarName::new("HOME").expect("a name");
        let narrowed = whole.only(core::slice::from_ref(&home));
        match LineOpts::from_env(Some(&narrowed), &err, Choice::Auto, Command::Check, View::Person, false) {
            Err(crate::CliError::EnvNotAllowed(_)) => {}
            other => panic!("a narrowed Env must refuse the status line's variables, got {:?}", other.map(|line| line.live)),
        }
        // An allowed read, and no grant (which reads nothing).
        bstd::test::expect_ok(LineOpts::from_env(Some(&whole), &err, Choice::Auto, Command::Check, View::Person, false));
        bstd::test::expect_ok(LineOpts::from_env(None, &err, Choice::Auto, Command::Check, View::Person, false));
    }

    #[test]
    fn non_tty_and_machine_views_disable_inline_tui() {
        let pipe = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let err = pipe.need_err().expect("err");
        let opts = LineOpts::new(&|_| None, &err, Choice::Auto, Command::Check, View::Person, false);
        assert!(!opts.live, "non-TTY stderr must never paint inline TUI");

        let tty_io = Io::simulated(SimWorld::new(2, Limits::USUAL));
        tty_io.script(|host| {
            host.ttys[1] = Tty::Terminal(Some(Size { cols: 100, rows: 24 }));
        }).expect("sim host");
        let tty_err = tty_io.need_err().expect("err");

        let person = LineOpts::new(&|_| None, &tty_err, Choice::Auto, Command::Check, View::Person, false);
        assert!(person.live, "TTY person view enables inline TUI");
        assert_eq!((person.caps.cols, person.caps.rows), (100, 24));

        let json = LineOpts::new(&|_| None, &tty_err, Choice::Auto, Command::Check, View::Json, false);
        assert!(!json.live, "--view json must disable inline TUI");

        let agent = LineOpts::new(&|_| None, &tty_err, Choice::Auto, Command::Check, View::Agent, false);
        assert!(!agent.live, "--view agent must disable inline TUI");

        let status_every = LineOpts::new(&|_| None, &tty_err, Choice::Auto, Command::Check, View::Person, true);
        assert!(!status_every.live, "--status-every must disable ANSI inline TUI");
    }

    #[test]
    fn fast_command_on_tty_writes_zero_stderr_bytes() {
        let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        io.script(|host| {
            host.ttys[1] = Tty::Terminal(Some(Size { cols: 100, rows: 24 }));
        }).expect("sim host");
        let cx = io.cx(Duration::from_secs(5), 1 << 20).expect("cx");
        let err = io.need_err().expect("err");
        let clock = io.need_clock().expect("clock");
        let opts = LineOpts::new(&|_| None, &err, Choice::Auto, Command::Check, View::Person, false);
        assert!(opts.live);
        let result = watched(&cx, &err, &clock, opts, |watch, _bg| {
            watch.see(Step::Began(blaze_screen::Stage::Checking));
            42u32
        });
        assert_eq!(result.expect("watched ok"), 42);
        let stderr_len = io.script(|host| host.err.len()).expect("sim host");
        assert_eq!(stderr_len, 0, "fast command under grace delay must write 0 bytes to stderr");
    }

    #[test]
    fn remote_run_has_no_persistent_status_on_pipes_or_warm_terminals() {
        for tty in [false, true] {
            let io = Io::simulated(SimWorld::new(15, Limits::USUAL));
            if tty {
                io.script(|host| {
                    host.ttys[1] = Tty::Terminal(Some(Size { cols: 80, rows: 24 }));
                }).expect("sim host");
            }
            let cx = io.cx(Duration::from_secs(5), 1 << 20).expect("cx");
            let err = io.need_err().expect("err");
            let clock = io.need_clock().expect("clock");
            let opts = LineOpts::new(&|_| None, &err, Choice::Auto, Command::Run, View::Person, false);
            assert_eq!(opts.live, tty);
            watched_run(&cx, &err, &clock, opts, StatusOpts::REMOTE, |watch, _, out| {
                out.remote_phase("Building ripgrep (3e85c6c) from source", !tty);
                out.checking("ripgrep");
                watch.see(Step::Began(blaze_screen::Stage::Checking));
                out.set_launch("ripgrep", "rg", &["ends up underfull"]);
                watch.see(Step::Started);
            }).expect("remote run");
            assert_eq!(io.script(|host| host.err.len()).expect("sim host"), 0);
        }
    }

    #[test]
    fn run_status_lines_emit_on_tty_with_color_and_on_pipe_without_ansi() {
        // Non-TTY (piped/CI/agent): plain right-aligned verbs, zero ANSI escape sequences.
        let pipe = Io::simulated(SimWorld::new(11, Limits::USUAL));
        let cx = pipe.cx(Duration::from_secs(5), 1 << 20).expect("cx");
        let err = pipe.need_err().expect("err");
        let clock = pipe.need_clock().expect("clock");
        let opts = LineOpts::new(&|_| None, &err, Choice::Auto, Command::Run, View::Person, false);
        assert!(!opts.live);
        let status = StatusOpts::for_run(Command::Run, View::Person, false, opts.terminal);
        assert!(status.enabled);
        let got = watched_run(&cx, &err, &clock, opts, status, |watch, _bg, out| {
            out.checking("hello");
            watch.see(Step::Began(blaze_screen::Stage::Checking));
            out.set_launch("hello", "hello", &["--port", "8080"]);
            watch.see(Step::Started);
            7u32
        })
        .expect("watched_run ok");
        assert_eq!(got, 7);
        let pipe_err = pipe
            .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
            .expect("sim host");
        assert!(!pipe_err.contains('\x1b'), "non-TTY stderr must contain zero ANSI escapes: {pipe_err:?}");
        assert!(pipe_err.contains("    Checking hello\n"), "missing Checking line: {pipe_err:?}");
        assert!(pipe_err.contains("    Finished hello in "), "missing Finished line: {pipe_err:?}");
        assert!(pipe_err.contains("     Running `hello --port 8080`\n"), "missing Running line: {pipe_err:?}");

        // TTY (color-capable): Cargo-style ANSI bold-green Checking, Finished, and Running.
        let tty = Io::simulated(SimWorld::new(12, Limits::USUAL));
        tty.script(|host| {
            host.ttys[1] = Tty::Terminal(Some(Size { cols: 100, rows: 24 }));
        })
        .expect("sim host");
        let cx = tty.cx(Duration::from_secs(5), 1 << 20).expect("cx");
        let err = tty.need_err().expect("err");
        let clock = tty.need_clock().expect("clock");
        let opts = LineOpts::new(
            &|k| (k == "COLORTERM").then(|| String::from("truecolor")),
            &err,
            Choice::Auto,
            Command::Run,
            View::Person,
            false,
        );
        assert!(opts.live);
        assert!(opts.terminal.caps.color);
        assert_eq!(opts.terminal.colors, blaze_report::palette::Depth::True);
        let status = StatusOpts::for_run(Command::Run, View::Person, false, opts.terminal);
        assert!(status.enabled);
        watched_run(&cx, &err, &clock, opts, status, |watch, _bg, out| {
            out.checking("scripts (rules)");
            watch.see(Step::Began(blaze_screen::Stage::Checking));
            out.set_launch("scripts", "rules", &["write"]);
            watch.see(Step::Started);
        })
        .expect("watched_run tty ok");
        let tty_err = tty
            .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
            .expect("sim host");
        assert!(
            tty_err.contains("    \x1b[1;32mChecking\x1b[0m scripts (rules)\n"),
            "missing bold-green Checking: {tty_err:?}"
        );
        assert!(
            tty_err.contains("    \x1b[1;32mFinished\x1b[0m scripts in "),
            "missing bold-green Finished: {tty_err:?}"
        );
        assert!(
            tty_err.contains("     \x1b[1;32mRunning\x1b[0m ")
                && tty_err.contains("rules write")
                && !tty_err.contains('`'),
            "missing bold-green Running: {tty_err:?}"
        );
    }

    #[test]
    fn run_status_lines_suppressed_by_quiet_and_machine_views() {
        for (is_tty, view, quiet, cmd) in [
            (false, View::Person, true, Command::Run),
            (true, View::Person, true, Command::Run),
            (false, View::Json, false, Command::Run),
            (true, View::Json, false, Command::Run),
            (false, View::Agent, false, Command::Run),
            (true, View::Agent, false, Command::Run),
            (false, View::Person, false, Command::Test),
            (false, View::Person, false, Command::Check),
        ] {
            let io = Io::simulated(SimWorld::new(20, Limits::USUAL));
            if is_tty {
                io.script(|host| {
                    host.ttys[1] = Tty::Terminal(Some(Size { cols: 100, rows: 24 }));
                })
                .expect("sim host");
            }
            let cx = io.cx(Duration::from_secs(5), 1 << 20).expect("cx");
            let err = io.need_err().expect("err");
            let clock = io.need_clock().expect("clock");
            let base = LineOpts::new(&|_| None, &err, Choice::Auto, cmd, view, false);
            let opts = LineOpts { live: base.live && !quiet, ..base };
            let status = StatusOpts::for_run(cmd, view, quiet, opts.terminal);
            assert!(!status.enabled, "status must be off for tty={is_tty} view={view:?} quiet={quiet} cmd={cmd:?}");
            watched_run(&cx, &err, &clock, opts, status, |watch, _bg, out| {
                out.checking("hello");
                watch.see(Step::Began(blaze_screen::Stage::Checking));
                out.set_launch("hello", "hello", &[]);
                watch.see(Step::Started);
            })
            .expect("watched_run ok");
            let stderr_len = io.script(|host| host.err.len()).expect("sim host");
            assert_eq!(stderr_len, 0, "expected 0 stderr bytes for tty={is_tty} view={view:?} quiet={quiet} cmd={cmd:?}");
        }
    }

    #[test]
    fn run_status_lines_omit_finished_and_running_when_aborted_before_start() {
        let io = Io::simulated(SimWorld::new(30, Limits::USUAL));
        let cx = io.cx(Duration::from_secs(5), 1 << 20).expect("cx");
        let err = io.need_err().expect("err");
        let clock = io.need_clock().expect("clock");
        let opts = LineOpts::new(&|_| None, &err, Choice::Auto, Command::Run, View::Person, false);
        let status = StatusOpts::for_run(Command::Run, View::Person, false, opts.terminal);
        watched_run(&cx, &err, &clock, opts, status, |watch, _bg, out| {
            out.checking("broken");
            watch.see(Step::Began(blaze_screen::Stage::Checking));
            out.set_launch("broken", "broken", &[]);
            // Early error return before `Step::Started` is ever reached.
        })
        .expect("watched_run ok");
        let stderr = io
            .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
            .expect("sim host");
        assert_eq!(stderr, "    Checking broken\n");
    }

    #[test]
    fn plain_build_sink_emits_zero_ansi_periodic_and_slow_stage_lines_off_tty() {
        let io = Io::simulated(SimWorld::new(41, Limits::USUAL));
        let cx = io.cx(Duration::from_secs(60), 1 << 20).expect("cx");
        let err = io.need_err().expect("err");
        let clock = io.need_clock().expect("clock");
        let opts = LineOpts::new(&|_| None, &err, Choice::Auto, Command::Build, View::Person, false);
        assert!(!opts.live);

        let got = watched_build(&cx, &err, &clock, opts, Some(Duration::from_secs(5)), false, |watch, bg| {
            assert!(bg.paths(), "PlainBuildSink must opt into progress events");
            watch.see(Step::Began(blaze_screen::Stage::Checking));
            clock.sleep(&cx, Duration::from_secs(3)).expect("sleep 3s");
            let items = [blaze_screen::ActiveItemRef { label: "app", elapsed_ms: 0 }];
            let groups = [blaze_screen::ActiveGroupRef {
                kind: blaze_screen::WorkKind::Blaze,
                items: &items,
                extra: 0,
            }];
            bg.see(Step::Activity(blaze_screen::Activity {
                verb: "compiling",
                progress: Some((0, 100)),
                active: 4,
                hint: Some("lowering"),
                groups: &groups,
            }));
            clock.sleep(&cx, Duration::from_secs(5)).expect("sleep 5s");
            bg.see(Step::Activity(blaze_screen::Activity {
                verb: "compiling",
                progress: Some((40, 100)),
                active: 4,
                hint: Some("lowering"),
                groups: &groups,
            }));
            clock.sleep(&cx, Duration::from_secs(3)).expect("sleep 3s");
            watch.see(Step::Says);
            99u32
        })
        .expect("watched_build ok");
        assert_eq!(got, 99);

        let stderr = io
            .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
            .expect("sim host");
        assert!(!stderr.contains('\x1b'), "PlainBuildSink must emit zero ANSI escapes: {stderr:?}");
        assert!(stderr.contains("blaze build: finished checking in 3.0s\n"), "missing checking finish: {stderr:?}");
        assert!(
            stderr.contains("blaze build: 40/100 | check 3.0s (1c) | opt 0.0s | codegen 5.0s (4c) | commit 0.0s | link 0.0s |"),
            "missing periodic per-phase heartbeat line: {stderr:?}"
        );
        assert!(
            stderr.contains("\u{1f6a8} 1c-stall: check/checking (3.0s)"),
            "expected 1c-stall tag for 3s single-core checking phase: {stderr:?}"
        );
        assert!(stderr.contains("blaze build: finished compiling in 8.0s\n"), "missing compiling finish: {stderr:?}");

        // Fast build, quiet, and machine views stay silent off-TTY.
        for (view, quiet, sleep_ms) in [
            (View::Person, false, 500u64),
            (View::Person, true, 6_000u64),
            (View::Json, false, 6_000u64),
            (View::Agent, false, 6_000u64),
        ] {
            let quiet_io = Io::simulated(SimWorld::new(42, Limits::USUAL));
            let qcx = quiet_io.cx(Duration::from_secs(60), 1 << 20).expect("cx");
            let qerr = quiet_io.need_err().expect("err");
            let qclock = quiet_io.need_clock().expect("clock");
            let qopts = LineOpts::new(&|_| None, &qerr, Choice::Auto, Command::Build, view, false);
            watched_build(&qcx, &qerr, &qclock, qopts, Some(Duration::from_secs(5)), quiet, |watch, _bg| {
                watch.see(Step::Began(blaze_screen::Stage::Checking));
                qclock.sleep(&qcx, Duration::from_millis(sleep_ms)).expect("sleep");
                watch.see(Step::Says);
            })
            .expect("watched_build quiet ok");
            let len = quiet_io.script(|host| host.err.len()).expect("sim host");
            assert_eq!(len, 0, "expected 0 stderr bytes for view={view:?} quiet={quiet} sleep_ms={sleep_ms}");
        }
    }

    #[test]
    fn alt_screen_leaves_cleanly_on_step_started_before_child_handoff() {
        let io = Io::simulated(SimWorld::new(51, Limits::USUAL));
        io.script(|host| {
            host.ttys[1] = Tty::Terminal(Some(Size { cols: 120, rows: 30 }));
        })
        .expect("sim host");
        let cx = io.cx(Duration::from_secs(5), 1 << 20).expect("cx");
        let err = io.need_err().expect("err");
        let clock = io.need_clock().expect("clock");
        let opts = LineOpts::new(
            &|k| (k == "COLORTERM").then(|| String::from("truecolor")),
            &err,
            Choice::Auto,
            Command::Run,
            View::Person,
            false,
        );
        assert!(opts.live);
        assert!(opts.alt_screen);
        let status = StatusOpts::for_run(Command::Run, View::Person, false, opts.terminal);
        assert!(status.enabled);

        let mut snap = blaze_screen::DashboardSnapshot::EMPTY;
        snap.verb = "checking";
        snap.done = 10;
        snap.total = 40;
        snap.active_workers = 4;
        snap.total_workers = 16;
        _ = snap.push_phase(blaze_screen::PhaseProgress::new("bodies", blaze_screen::PhaseState::Active, 10, 40, 250));
        _ = snap.push_worker(blaze_screen::WorkerLane::new(blaze_screen::WorkKind::Blaze, "", "app::main", 250));

        let got = watched_run(&cx, &err, &clock, opts, status, |watch, _bg, out| {
            out.set_launch("app", "app", &["--serve"]);
            clock.sleep(&cx, Duration::from_millis(250)).expect("sleep past ALT_SCREEN_QUIET_MS");
            watch.see(Step::Dashboard(&snap));

            let mid = io
                .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
                .expect("sim host");
            assert!(mid.contains("\x1b[?1049h"), "expected EnterAltScreen sequence:\n{mid:?}");
            assert!(!mid.contains("\x1b[?1049l"), "must remain in alt-screen before Step::Started:\n{mid:?}");

            // Signal child handoff: must leave alt-screen BEFORE returning and BEFORE Running line.
            watch.see(Step::Started);
            let at_handoff = io
                .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
                .expect("sim host");
            let enter_pos = at_handoff.rfind("\x1b[?1049h").expect("EnterAltScreen present");
            let leave_pos = at_handoff.rfind("\x1b[?1049l").expect("LeaveAltScreen before child handoff");
            assert!(leave_pos > enter_pos, "LeaveAltScreen must follow EnterAltScreen before child starts");
            let running_pos = at_handoff.find("Running").expect("Running line emitted after leaving alt-screen");
            assert!(running_pos > leave_pos, "Running line must land on primary screen after LeaveAltScreen");
            77u32
        })
        .expect("watched_run ok");
        assert_eq!(got, 77);
    }

    #[test]
    fn alt_screen_leaves_cleanly_on_panic_unwind_via_over_drop() {
        let io = Io::simulated(SimWorld::new(52, Limits::USUAL));
        io.script(|host| {
            host.ttys[1] = Tty::Terminal(Some(Size { cols: 200, rows: 50 }));
        })
        .expect("sim host");
        let cx = io.cx(Duration::from_secs(5), 1 << 20).expect("cx");
        let err = io.need_err().expect("err");
        let clock = io.need_clock().expect("clock");
        let opts = LineOpts::new(
            &|k| (k == "COLORTERM").then(|| String::from("truecolor")),
            &err,
            Choice::Auto,
            Command::Check,
            View::Person,
            false,
        );
        assert!(opts.live);
        assert!(opts.alt_screen);

        // Wide 200x50 truecolor frame with 32 active workers also verifies the 65536-byte FrameBuf
        // never overflows with `RunLineError::Encode`.
        let mut snap = blaze_screen::DashboardSnapshot::EMPTY;
        snap.verb = "checking";
        snap.done = 120;
        snap.total = 400;
        snap.active_workers = 32;
        snap.total_workers = 32;
        snap.rss_bytes = 512 * 1024 * 1024;
        snap.peak_rss_bytes = 768 * 1024 * 1024;
        _ = snap.push_phase(blaze_screen::PhaseProgress::new("bodies", blaze_screen::PhaseState::Active, 120, 400, 500));
        for i in 0..32u32 {
            let mut label = LineBuf::<64>::new();
            _ = write!(label, "crate_{i:02}::module::check_body_{i:02}");
            _ = snap.push_worker(blaze_screen::WorkerLane::new(
                blaze_screen::WorkKind::Blaze,
                "",
                label.as_str(),
                u64::from(i + 1) * 100,
            ));
        }

        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            watched(&cx, &err, &clock, opts, |watch, _bg| {
                clock.sleep(&cx, Duration::from_millis(250)).expect("sleep past ALT_SCREEN_QUIET_MS");
                watch.see(Step::Dashboard(&snap));
                let mid = io
                    .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
                    .expect("sim host");
                assert!(mid.contains("\x1b[?1049h"), "expected EnterAltScreen before panic");
                panic!("simulated panic inside watched");
            })
        }));
        assert!(caught.is_err(), "panic inside watched must propagate to catch_unwind");

        let stderr = io
            .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
            .expect("sim host");
        let enter_pos = stderr.rfind("\x1b[?1049h").expect("EnterAltScreen present");
        let leave_pos = stderr.rfind("\x1b[?1049l").expect("Over::drop must emit LeaveAltScreen on unwind");
        assert!(leave_pos > enter_pos, "LeaveAltScreen must follow EnterAltScreen after panic unwind");
        assert!(stderr.contains("\x1b[?25h"), "cursor visibility must be restored on unwind");
    }

    #[test]
    fn plain_build_sink_handles_dashboard_and_workers_without_ansi() {
        let io = Io::simulated(SimWorld::new(53, Limits::USUAL));
        let cx = io.cx(Duration::from_secs(60), 1 << 20).expect("cx");
        let err = io.need_err().expect("err");
        let clock = io.need_clock().expect("clock");
        let opts = LineOpts::new(&|_| None, &err, Choice::Auto, Command::Build, View::Person, false);
        assert!(!opts.live);

        let mut snap = blaze_screen::DashboardSnapshot::EMPTY;
        snap.verb = "checking";
        snap.done = 25;
        snap.total = 100;
        snap.active_workers = 18;
        snap.total_workers = 18;

        watched_build(&cx, &err, &clock, opts, Some(Duration::from_secs(5)), false, |watch, bg| {
            bg.see(Step::Workers(18));
            bg.see(Step::Dashboard(&snap));
            clock.sleep(&cx, Duration::from_secs(5)).expect("sleep 5s");
            let mut next = snap;
            next.done = 60;
            bg.see(Step::Dashboard(&next));
            watch.see(Step::Says);
        })
        .expect("watched_build ok");

        let stderr = io
            .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
            .expect("sim host");
        assert!(!stderr.contains('\x1b'), "PlainBuildSink must emit zero ANSI escapes: {stderr:?}");
        assert!(
            stderr.contains("blaze build: 60/100 | check 5.0s (18c) | opt 0.0s | codegen 0.0s | commit 0.0s | link 0.0s |"),
            "missing periodic Dashboard per-phase heartbeat line: {stderr:?}"
        );
        assert!(
            !stderr.contains("1c-stall"),
            "18-core parallel checking must not trigger 1c-stall: {stderr:?}"
        );
        assert!(
            stderr.contains("blaze build: finished checking in 5.0s\n"),
            "missing finished checking line: {stderr:?}"
        );
    }

    #[test]
    fn plain_build_dashboard_after_diagnostics_reports_check_finalization() {
        let io = Io::simulated(SimWorld::new(55, Limits::USUAL));
        let cx = io.cx(Duration::from_secs(60), 1 << 20).expect("cx");
        let err = io.need_err().expect("err");
        let clock = io.need_clock().expect("clock");
        let opts = LineOpts::new(&|_| None, &err, Choice::Auto, Command::Build, View::Person, false);
        let mut snap = blaze_screen::DashboardSnapshot::EMPTY;
        snap.verb = "checking";
        snap.set_top_root_cause("saving answer");
        watched_build(&cx, &err, &clock, opts, Some(Duration::from_secs(2)), false, |watch, bg| {
            watch.see(Step::Began(blaze_screen::Stage::Checking));
            clock.sleep(&cx, Duration::from_secs(3)).expect("check");
            watch.see(Step::Says);
            watch.see(Step::Says);
            bg.see(Step::Dashboard(&snap));
            clock.sleep(&cx, Duration::from_secs(2)).expect("save");
            bg.see(Step::Dashboard(&snap));
            watch.see(Step::Says);
            snap.verb = "compiling";
            bg.see(Step::Dashboard(&snap));
            snap.verb = "checking";
            bg.see(Step::Dashboard(&snap));
            clock.sleep(&cx, Duration::from_secs(2)).expect("next check");
            watch.see(Step::Began(blaze_screen::Stage::Crates));
        })
        .expect("watched_build ok");
        let stderr = io
            .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
            .expect("sim host");
        assert_eq!(stderr.matches("finished checking").count(), 2, "{stderr}");
        assert!(stderr.contains("finished checking in 3.0s"), "{stderr}");
        assert!(stderr.contains("finished checking in 2.0s"), "{stderr}");
        assert_eq!(stderr.matches("finished finalizing check in 2.0s").count(), 1, "{stderr}");
        assert!(stderr.contains("1c-stall: check/saving answer (2.0s)"), "{stderr}");
    }

    #[test]
    fn test_tui_ghostty_osc94_loading_cached_vs_compiling_and_clear_on_unwind() {
        let io = Io::simulated(SimWorld::new(54, Limits::USUAL));
        io.script(|host| {
            host.ttys[1] = Tty::Terminal(Some(Size { cols: 140, rows: 24 }));
        })
        .expect("sim host");
        let cx = io.cx(Duration::from_secs(5), 1 << 20).expect("cx");
        let err = io.need_err().expect("err");
        let clock = io.need_clock().expect("clock");
        let ghostty_env = |k: &str| match k {
            "GHOSTTY_RESOURCES_DIR" => Some(String::from("/Applications/Ghostty.app/Contents/Resources")),
            "COLORTERM" => Some(String::from("truecolor")),
            "LANG" => Some(String::from("en_US.UTF-8")),
            _ => None,
        };
        let opts = LineOpts::new(&ghostty_env, &err, Choice::Auto, Command::Test, View::Person, false);
        assert!(opts.live);
        assert!(opts.terminal.progress, "Ghostty TTY must enable OSC 9;4 progress");

        // CI / NO_COLOR / non-TTY must strictly disable OSC 9;4 even under Ghostty.
        let ci_opts = LineOpts::new(
            &|k| match k {
                "GHOSTTY_RESOURCES_DIR" => Some(String::from("/r")),
                "CI" => Some(String::from("true")),
                _ => None,
            },
            &err,
            Choice::Auto,
            Command::Test,
            View::Person,
            false,
        );
        assert!(!ci_opts.live && !ci_opts.terminal.progress);
        let nocolor_opts = LineOpts::new(
            &|k| match k {
                "GHOSTTY_RESOURCES_DIR" => Some(String::from("/r")),
                "NO_COLOR" => Some(String::from("1")),
                _ => None,
            },
            &err,
            Choice::Auto,
            Command::Test,
            View::Person,
            false,
        );
        assert!(!nocolor_opts.terminal.progress, "NO_COLOR must disable OSC 9;4 progress");

        // Drive Step::TestTui with cached JIT load (`loading cached`), then new compile (`compiling`),
        // then simulate a panic unwind to verify LeaveAltScreen + OSC 9;4 clear on Drop.
        let mut snap = blaze_screen::TestTuiSnapshot::EMPTY;
        snap.target = blaze_screen::FixedStr::new("ripgrep");
        snap.total_tests = 20;
        snap.passed = 5;
        snap.worker_slots = 8;
        snap.push_suite(blaze_screen::SuiteRow::new("ripgrep/bin/rg", 20));

        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            watched(&cx, &err, &clock, opts, |watch, _bg| {
                clock.sleep(&cx, Duration::from_millis(200)).expect("sleep past 150ms grace");
                watch.see(Step::TestTui(&snap));
                watch.see(Step::Answered(blaze_screen::Answered::Found));
                watch.see(Step::Resolving { path: Some("ripgrep::flags::parse") });
                clock.sleep(&cx, Duration::from_millis(80)).expect("tick");
                watch.see(Step::TestTui(&snap));
                let mid = io
                    .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
                    .expect("sim host");
                assert!(mid.contains("\x1b[?1049h"), "expected EnterTestTui alt-screen");
                assert!(mid.contains("\x1b]9;4;1;25\x07"), "expected OSC 9;4 Normal(25): {mid:?}");
                assert!(mid.contains("loading cached"), "made==0 && found>0 must show loading cached: {mid:?}");
                assert!(!mid.contains("compiling"), "must NOT show compiling when made==0");

                // Now compile a new symbol -> switches honestly to "compiling".
                watch.see(Step::Answered(blaze_screen::Answered::Made));
                clock.sleep(&cx, Duration::from_millis(80)).expect("tick");
                watch.see(Step::TestTui(&snap));
                let mid2 = io
                    .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
                    .expect("sim host");
                assert!(mid2.contains("compiling"), "made>0 must show compiling: {mid2:?}");
                panic!("simulated abort during blaze test");
            })
        }));
        assert!(caught.is_err());

        let stderr = io
            .script(|host| std::string::String::from_utf8_lossy(&host.err).into_owned())
            .expect("sim host");
        let enter_pos = stderr.rfind("\x1b[?1049h").expect("entered alt-screen");
        let leave_pos = stderr.rfind("\x1b[?1049l").expect("Over::drop must leave alt-screen");
        let clear_pos = stderr.rfind("\x1b]9;4;0\x07").expect("Over::drop must emit OSC 9;4 clear");
        assert!(leave_pos > enter_pos && clear_pos > enter_pos);
    }

    #[test]
    fn core_load_sampler_samples_os_cpu_and_worker_duty_cycle() {
        let mut sampler = CoreLoadSampler::new();
        assert!(!sampler.is_due(0));
        assert!(!sampler.is_due(199));
        assert!(sampler.is_due(200));

        // Brief real work so live OS scheduler ticks advance cleanly on macOS / Linux.
        let mut acc = 0u64;
        for i in 0..100_000u64 {
            acc = acc.wrapping_add(i.wrapping_mul(17));
        }
        core::hint::black_box(acc);
        std::thread::sleep(Duration::from_millis(20));

        let util = sampler
            .sample(200, Some(blaze_screen::WorkerCounts { active: 13, total: 18 }))
            .expect("sampler produces CoreUtilization");
        assert_eq!(util.worker_slot_count, 18);
        assert_eq!(util.worker_aggregate_pct(), Some(72));
        #[cfg(any(target_os = "macos", target_os = "linux"))]
        {
            assert_eq!(util.source, blaze_screen::CoreSampleSource::OsCpu);
            assert!(util.count > 0, "expected real OS core count > 0");
            assert!(util.aggregate_pct() <= 100);
        }
        assert!(!sampler.is_due(399));
        assert!(sampler.is_due(400));
    }
}
