//! Thin host OS driver for `blaze_screen::split_pane::SplitPane` (Rule 14: all layout,
//! `< 150 ms` grace buffering, `DECSTBM` scroll-region management, thermal theme rendering, and
//! bottom dock formatting live in `blaze-screen`; all PTY/`TIOCSWINSZ`/CPU/process syscalls live
//! in `blaze-sys`, Rule 87).
//!
//! When both stdout and stderr are live TTYs (and `NO_COLOR`, `CI`, `TERM=dumb`, and
//! `BLAZE_UI=plain` are absent, and terminal size is at least `6×20`), [`SplitPaneDriver`]
//! allocates a child PTY at the exact top-pane dimensions (`total_rows - dock_rows`), routes child
//! stdout/stderr through it, multiplexes the non-blocking PTY master fd into `drive_tiered`'s
//! `poll` loop, samples per-core CPU + child process footprint/CPU/I/O/threads on the ~100 ms
//! tick (zero extra threads, zero subprocesses, < 50 µs/sample), handles `SIGWINCH` resizes
//! immediately via `TIOCSWINSZ`, and guarantees clean scrollback-preserving teardown on exit,
//! `Ctrl-C`, error, or panic unwind via [`Drop`].

use core::fmt;
use core::time::Duration;

use blaze_report::terminal::Terminal;
#[cfg(unix)]
use blaze_report::terminal::{self, Color, Config};
#[cfg(unix)]
use blaze_screen::split_pane_allowed;
use blaze_screen::{
    ActiveWorkerSlots, Caps, JitTier, LEAVE_SPLIT_EMERGENCY, OUTPUT_RING_CAP, RunTelemetry, SplitMode,
    SplitPane, SplitPaneOpts, SplitSink, Theme, ThemePreset,
};
use blaze_sys::Fd;
#[cfg(unix)]
use blaze_sys::{Errno, WindowSize};
use bstd::Deadline;
use bstd::env::Env;
#[cfg(unix)]
use bstd::env::VarName;
use bstd::out::Out;

/// Maximum non-blocking PTY read chunks drained per loop turn (Rule 18 bounded turn).
#[cfg(unix)]
const MAX_DRAIN_CHUNKS_PER_TURN: usize = 64;
/// Stack read buffer per non-blocking PTY master read.
#[cfg(unix)]
const PTY_READ_BUF: usize = 8192;
/// Bounded `EINTR`/`EAGAIN` write retries when flushing output to the host terminal (Rule 18).
#[cfg(unix)]
const MAX_WRITE_SPINS: usize = 256;
/// Minimum interval between live OS telemetry samples in milliseconds (~10 Hz, < 50 µs/sample).
const TELEMETRY_SAMPLE_MS: u64 = 100;
/// Maximum byte length read from `~/.config/blaze/theme.toml` (Rule 18 bounded read).
#[cfg(unix)]
const MAX_THEME_TOML_BYTES: usize = 8192;

/// Interface driven by `own_process::drive_tiered` for live JIT dock updates and child PTY
/// streaming. Implemented by [`SplitPaneDriver`] in production and [`NoopJitDock`] in
/// deterministic `SimChild` tests.
pub(crate) trait JitDock {
    /// Whether resolving human-readable symbol names for active workers is worthwhile.
    fn wants_labels(&self) -> bool;

    /// Whether this dock owns JIT progress presentation (suppressing legacy inline `Step::Waits`
    /// cursor-colliding draws on stderr).
    fn handles_jit_ui(&self) -> bool;

    /// Records the total worker pool size (`compile_workers + tier_up_workers`).
    fn set_total_workers(&mut self, total: u16);

    /// Marks `(worker_id, tier)` actively compiling `symbol` at `now_ms`.
    fn begin_worker(&mut self, worker_id: u16, tier: JitTier, symbol: &str, now_ms: u64);

    /// Marks `(worker_id, tier)` finished at `now_ms`.
    fn end_worker(&mut self, worker_id: u16, tier: JitTier, compiled: bool, now_ms: u64);

    /// Records a symbol served from cache or compiled on demand.
    fn record_symbol(&mut self, tier: JitTier, now_ms: u64);

    /// Non-blocking PTY master descriptor to multiplex into `wait_ready_or_wake_fd`, if any.
    fn pty_master_fd(&self) -> Option<Fd>;

    /// Next absolute deadline (relative to `origin`) when a grace expiry or dock refresh is due.
    fn next_deadline(&self, origin: Duration) -> Deadline;

    /// Drains any pending PTY child bytes, applies any `SIGWINCH` resize, and ticks dock redraws.
    fn pump(&mut self, now_ms: u64, winch: bool);

    /// Performs final PTY drain and scrollback-preserving teardown (`on_exit`). Idempotent.
    fn finish(&mut self);
}

/// Zero-overhead no-op [`JitDock`] used by deterministic `SimChild` DST tests.
pub(crate) struct NoopJitDock;

impl JitDock for NoopJitDock {
    fn wants_labels(&self) -> bool {
        false
    }

    fn handles_jit_ui(&self) -> bool {
        false
    }

    fn set_total_workers(&mut self, _total: u16) {}

    fn begin_worker(&mut self, _worker_id: u16, _tier: JitTier, _symbol: &str, _now_ms: u64) {}

    fn end_worker(&mut self, _worker_id: u16, _tier: JitTier, _compiled: bool, _now_ms: u64) {}

    fn record_symbol(&mut self, _tier: JitTier, _now_ms: u64) {}

    fn pty_master_fd(&self) -> Option<Fd> {
        None
    }

    fn next_deadline(&self, _origin: Duration) -> Deadline {
        Deadline::NEVER
    }

    fn pump(&mut self, _now_ms: u64, _winch: bool) {}

    fn finish(&mut self) {}
}

struct VecByteSink<'a>(&'a mut std::vec::Vec<u8>);

impl SplitSink for VecByteSink<'_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> fmt::Result {
        self.0.extend_from_slice(bytes);
        Ok(())
    }
}

/// Zero-allocation, bounded host & child-process OS telemetry sampler over `blaze-sys` (Rule 87).
/// Runs inline on the existing ~100 ms `SplitPaneDriver::pump` tick with zero extra threads and
/// zero subprocesses.
struct HudTelemetrySampler {
    child_pid: Option<i32>,
    prev_cores: [blaze_sys::CoreTicks; blaze_sys::MAX_CORES],
    prev_core_count: usize,
    has_prev_cores: bool,
    prev_proc: Option<blaze_sys::ProcTelemetry>,
    last_sample_ms: Option<u64>,
}

impl HudTelemetrySampler {
    fn new() -> HudTelemetrySampler {
        HudTelemetrySampler {
            child_pid: None,
            prev_cores: [blaze_sys::CoreTicks::ZERO; blaze_sys::MAX_CORES],
            prev_core_count: 0,
            has_prev_cores: false,
            prev_proc: None,
            last_sample_ms: None,
        }
    }

    /// Records `child_pid` so the first `poll_sample(now_ms)` initializes baseline counters and
    /// timestamps in the polling clock's own epoch (avoiding any startup-skew throughput spike).
    fn attach_child(&mut self, pid: u32) {
        let Ok(raw_pid) = i32::try_from(pid) else {
            return;
        };
        if raw_pid <= 0 {
            return;
        }
        self.child_pid = Some(raw_pid);
        self.prev_proc = None;
        self.has_prev_cores = false;
        self.last_sample_ms = None;
    }

    /// Samples host per-core CPU deltas and child process footprint/CPU/I/O/threads when at least
    /// [`TELEMETRY_SAMPLE_MS`] ms have elapsed since the previous sample.
    fn poll_sample(&mut self, now_ms: u64) -> Option<RunTelemetry> {
        if let Some(prev_ms) = self.last_sample_ms
            && now_ms.saturating_sub(prev_ms) < TELEMETRY_SAMPLE_MS
        {
            return None;
        }
        let elapsed_ms = self.last_sample_ms.map_or(0, |prev| now_ms.saturating_sub(prev));
        self.last_sample_ms = Some(now_ms);

        let mut out = RunTelemetry::EMPTY;
        let mut any = false;

        let mut curr_cores = [blaze_sys::CoreTicks::ZERO; blaze_sys::MAX_CORES];
        if let Ok(n) = blaze_sys::sample_per_core_ticks(&mut curr_cores)
            && n > 0
        {
            if self.has_prev_cores && self.prev_core_count == n {
                let mut pcts = [0u8; blaze_sys::MAX_CORES];
                let got = blaze_sys::compute_per_core_pct(&self.prev_cores[..n], &curr_cores[..n], &mut pcts);
                if got > 0 {
                    out.set_core_busy_pct(&pcts[..got]);
                    any = true;
                }
            }
            self.prev_cores[..n].copy_from_slice(&curr_cores[..n]);
            self.prev_core_count = n;
            self.has_prev_cores = true;
        }

        if let Some(pid) = self.child_pid
            && let Ok(curr_proc) = blaze_sys::sample_proc_telemetry(pid)
        {
            out.phys_footprint_bytes = curr_proc.phys_footprint_bytes;
            out.thread_count = u16::try_from(curr_proc.threads).unwrap_or(u16::MAX);
            if let Some(prev_proc) = self.prev_proc
                && elapsed_ms > 0
            {
                let rates = blaze_sys::compute_proc_rates(prev_proc, curr_proc, elapsed_ms);
                out.proc_cpu_pct = rates.proc_cpu_pct;
                out.io_read_bps = rates.io_read_bps;
                out.io_write_bps = rates.io_write_bps;
            }
            self.prev_proc = Some(curr_proc);
            any = true;
        }

        if any { Some(out) } else { None }
    }
}

/// Thin host driver coupling `blaze_screen::SplitPane` to `blaze_sys::tty` and `blaze_sys`
/// telemetry.
pub(crate) struct SplitPaneDriver {
    pane: std::boxed::Box<SplitPane<OUTPUT_RING_CAP>>,
    workers: ActiveWorkerSlots,
    sampler: HudTelemetrySampler,
    terminal: Terminal,
    #[cfg(unix)]
    pty_master: Option<blaze_sys::posix::io::OwnedFd>,
    #[cfg(unix)]
    host_tty: Fd,
    out_buf: std::vec::Vec<u8>,
    last_now_ms: u64,
    finished: bool,
}

impl SplitPaneDriver {
    /// Probes terminal capabilities once from `env`, `out`, and `err`. When split-pane mode is
    /// eligible (`stdout` & `stderr` are TTYs, not `NO_COLOR`/`CI`/`TERM=dumb`/`BLAZE_UI=plain`,
    /// and terminal dimensions >= `6×20`), allocates a PTY via `blaze_sys::tty::openpty` sized to
    /// the top scroll region and returns `(driver, Some(pty_slave))`.
    ///
    /// When ineligible, returns `(driver_in_passthrough, None)` without opening a PTY.
    #[cfg(unix)]
    pub(crate) fn prepare(
        env: &Env,
        out: &Out,
        err: &Out,
    ) -> Result<(SplitPaneDriver, Option<blaze_sys::posix::io::OwnedFd>), blaze_sys::tty::TtyError> {
        let var = |name: &str| -> Option<&str> {
            let key = VarName::new(name).ok()?;
            env.get(&key).ok().flatten()
        };
        let stdout_tty = out.is_terminal();
        let stderr_tty = err.is_terminal();
        let allowed = split_pane_allowed(var, stdout_tty, stderr_tty);
        let no_color = var("NO_COLOR").is_some_and(|v| !v.is_empty());
        let host_tty = Fd::new(1);
        let size = blaze_sys::tty::get_winsize(host_tty)
            .ok()
            .or_else(|| err.size().map(|s| WindowSize { cols: s.cols, rows: s.rows }))
            .unwrap_or(WindowSize { cols: 80, rows: 24 });
        let unicode = blaze_screen::unicode(var);
        let caps = Caps { live: allowed, cols: size.cols, rows: size.rows, unicode };
        let terminal = if allowed {
            let cfg = Config { color: Color::Auto, ..Config::DEFAULT };
            terminal::detect(&cfg, |k| var(k).map(std::string::String::from), true, Some(size.cols))
        } else {
            Terminal::PIPE
        };
        let theme = if allowed { resolve_hud_theme(var) } else { Theme::GRUVBOX };

        let opts = SplitPaneOpts { theme, ..SplitPaneOpts::new(caps, no_color) };
        let pane = std::boxed::Box::new(SplitPane::<OUTPUT_RING_CAP>::new(opts, 0));

        let (pty_master, pty_slave) = if pane.mode() == SplitMode::Grace {
            let init = pane.initial_child_size();
            let pair = blaze_sys::tty::openpty(WindowSize { rows: init.rows, cols: init.cols })?;
            (Some(pair.master), Some(pair.slave))
        } else {
            (None, None)
        };

        Ok((
            SplitPaneDriver {
                pane,
                workers: ActiveWorkerSlots::EMPTY,
                sampler: HudTelemetrySampler::new(),
                terminal,
                pty_master,
                host_tty,
                out_buf: std::vec::Vec::with_capacity(4096),
                last_now_ms: 0,
                finished: false,
            },
            pty_slave,
        ))
    }

    #[cfg(not(unix))]
    pub(crate) fn prepare(
        _env: &Env,
        _out: &Out,
        _err: &Out,
    ) -> Result<(SplitPaneDriver, Option<()>), blaze_sys::tty::TtyError> {
        Ok((Self::passthrough(), None))
    }

    /// Preserve the child's own streams without probing or claiming a terminal.
    pub(crate) fn passthrough() -> Self {
        let pane = std::boxed::Box::new(SplitPane::<OUTPUT_RING_CAP>::new(
            SplitPaneOpts::new(Caps::PIPE, true),
            0,
        ));
        Self {
            pane,
            workers: ActiveWorkerSlots::EMPTY,
            sampler: HudTelemetrySampler::new(),
            terminal: Terminal::PIPE,
            #[cfg(unix)]
            pty_master: None,
            #[cfg(unix)]
            host_tty: Fd::new(1),
            out_buf: std::vec::Vec::new(),
            last_now_ms: 0,
            finished: false,
        }
    }

    /// Attaches the spawned child process PID for live footprint/CPU/I/O/thread telemetry.
    pub(crate) fn set_child_pid(&mut self, pid: u32) {
        if matches!(self.pane.mode(), SplitMode::Grace | SplitMode::Active) {
            self.sampler.attach_child(pid);
        }
    }

    /// Current sans-IO split mode (`PassThrough`, `Grace`, `Active`, or `Finished`).
    #[cfg(test)]
    pub(crate) fn mode(&self) -> SplitMode {
        self.pane.mode()
    }

    fn flush_out(&mut self) {
        if self.out_buf.is_empty() {
            return;
        }
        #[cfg(unix)]
        {
            write_all_fd(self.host_tty, &self.out_buf);
        }
        self.out_buf.clear();
    }

    #[cfg(unix)]
    fn drain_pty_chunks(&mut self, now_ms: u64, max_chunks: usize) {
        let Some(master_fd) = self.pty_master.as_ref().map(|f| f.fd()) else {
            return;
        };
        let mut buf = [0u8; PTY_READ_BUF];
        for _ in 0..max_chunks {
            match blaze_sys::posix::io::read(master_fd, &mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    let mut sink = VecByteSink(&mut self.out_buf);
                    let _ = self.pane.on_child_output(
                        now_ms,
                        &buf[..n],
                        &self.workers,
                        &self.terminal,
                        &mut sink,
                    );
                    self.flush_out();
                }
                Err(Errno::Again | Errno::Intr) => break,
                // On Linux/macOS, reading PTY master after slave closes yields `EIO`.
                Err(Errno::Io | _) => break,
            }
        }
    }
}

impl JitDock for SplitPaneDriver {
    fn wants_labels(&self) -> bool {
        matches!(self.pane.mode(), SplitMode::Grace | SplitMode::Active)
    }

    fn handles_jit_ui(&self) -> bool {
        matches!(self.pane.mode(), SplitMode::Grace | SplitMode::Active)
    }

    fn set_total_workers(&mut self, total: u16) {
        self.workers.set_total_workers(total);
    }

    fn begin_worker(&mut self, worker_id: u16, tier: JitTier, symbol: &str, now_ms: u64) {
        self.last_now_ms = self.last_now_ms.max(now_ms);
        self.workers.begin_worker(worker_id, tier, symbol, now_ms);
    }

    fn end_worker(&mut self, worker_id: u16, tier: JitTier, compiled: bool, now_ms: u64) {
        self.last_now_ms = self.last_now_ms.max(now_ms);
        self.workers.end_worker(worker_id, tier, compiled);
    }

    fn record_symbol(&mut self, tier: JitTier, now_ms: u64) {
        self.last_now_ms = self.last_now_ms.max(now_ms);
        self.workers.record_symbol(tier);
    }

    fn pty_master_fd(&self) -> Option<Fd> {
        #[cfg(unix)]
        {
            self.pty_master.as_ref().map(|f| f.fd())
        }
        #[cfg(not(unix))]
        {
            None
        }
    }

    fn next_deadline(&self, origin: Duration) -> Deadline {
        match self.pane.next_deadline_ms() {
            Some(ms) => Deadline::after(origin, Duration::from_millis(ms)),
            None => Deadline::NEVER,
        }
    }

    fn pump(&mut self, now_ms: u64, winch: bool) {
        // A resized local pane can still own a PTY in passthrough mode and must drain it.
        if self.finished || (self.pane.mode() == SplitMode::PassThrough && self.pty_master_fd().is_none()) {
            return;
        }
        #[cfg(not(unix))]
        let _ = winch;
        self.last_now_ms = self.last_now_ms.max(now_ms);
        #[cfg(unix)]
        {
            if winch
                && let Ok(ws) = blaze_sys::tty::get_winsize(self.host_tty)
            {
                let mut sink = VecByteSink(&mut self.out_buf);
                if let Ok(step) = self.pane.on_resize(
                    now_ms,
                    ws.rows,
                    ws.cols,
                    &self.workers,
                    &self.terminal,
                    &mut sink,
                ) {
                    if let Some(child_sz) = step.child_winsize
                        && let Some(master_fd) = self.pty_master.as_ref().map(|f| f.fd())
                    {
                        let _ = blaze_sys::tty::set_winsize(
                            master_fd,
                            WindowSize { rows: child_sz.rows, cols: child_sz.cols },
                        );
                    }
                }
                self.flush_out();
            }
            self.drain_pty_chunks(now_ms, MAX_DRAIN_CHUNKS_PER_TURN);
        }
        let sampled = if matches!(self.pane.mode(), SplitMode::Grace | SplitMode::Active) {
            self.sampler.poll_sample(now_ms)
        } else {
            None
        };
        let mut sink = VecByteSink(&mut self.out_buf);
        let _ = self
            .pane
            .on_tick(now_ms, &self.workers, sampled.as_ref(), &self.terminal, &mut sink);
        self.flush_out();
    }

    fn finish(&mut self) {
        if self.finished {
            return;
        }
        self.finished = true;
        #[cfg(unix)]
        {
            // Drain any final bytes still buffered in the kernel PTY using `last_now_ms` so a
            // fast `< 150 ms` exit stays inside the grace window and never flashes split-pane.
            let at = self.last_now_ms;
            self.drain_pty_chunks(at, MAX_DRAIN_CHUNKS_PER_TURN);
        }
        let mut sink = VecByteSink(&mut self.out_buf);
        let ok = self.pane.on_exit(&mut sink).is_ok();
        if !ok && self.pane.mode() == SplitMode::Active {
            self.out_buf.extend_from_slice(LEAVE_SPLIT_EMERGENCY);
        }
        self.flush_out();
    }
}

impl Drop for SplitPaneDriver {
    fn drop(&mut self) {
        if !self.finished {
            self.finish();
        }
    }
}

/// Resolves a user [`Theme`] and [`ThemePreset`] via `blaze_screen::Theme::load` (Rule 30: one
/// theme-loading path shared by `blaze run` split-pane HUD and `blaze top`):
/// 1. Starts from [`Theme::GRUVBOX`].
/// 2. Applies optional `~/.config/blaze/theme.toml` (or `$XDG_CONFIG_HOME/blaze/theme.toml`).
/// 3. Applies `BLAZE_THEME=<preset>` if set.
/// 4. Applies optional CLI `--theme <preset>` override.
pub(crate) fn load_user_theme<'a>(
    var: impl Fn(&str) -> Option<&'a str>,
    cli_override: Option<&str>,
) -> Result<(Theme, ThemePreset), blaze_screen::ThemeParseError> {
    #[cfg(unix)]
    let mut raw = [0u8; MAX_THEME_TOML_BYTES];
    #[cfg(unix)]
    let toml_text: Option<&str> = {
        let mut path_buf = [0u8; 512];
        build_theme_config_path(&var, &mut path_buf)
            .and_then(|path| read_bounded_file(path, &mut raw))
            .and_then(|len| core::str::from_utf8(&raw[..len]).ok())
    };
    #[cfg(not(unix))]
    let toml_text: Option<&str> = None;

    Theme::load(toml_text, var("BLAZE_THEME"), cli_override)
}

#[cfg(unix)]
fn resolve_hud_theme<'a>(var: impl Fn(&str) -> Option<&'a str>) -> Theme {
    match load_user_theme(var, None) {
        Ok((theme, _)) => theme,
        Err(_) => Theme::GRUVBOX,
    }
}

#[cfg(unix)]
fn build_theme_config_path<'a, 'b>(
    var: &impl Fn(&str) -> Option<&'a str>,
    buf: &'b mut [u8; 512],
) -> Option<blaze_sys::Path<'b>> {
    let (base, suffix) = if let Some(xdg) = var("XDG_CONFIG_HOME").filter(|s| !s.is_empty()) {
        (xdg.as_bytes(), b"/blaze/theme.toml" as &[u8])
    } else if let Some(home) = var("HOME").filter(|s| !s.is_empty()) {
        (home.as_bytes(), b"/.config/blaze/theme.toml" as &[u8])
    } else {
        return None;
    };
    let total = base.len().saturating_add(suffix.len()).saturating_add(1);
    if total > buf.len() {
        return None;
    }
    buf[..base.len()].copy_from_slice(base);
    buf[base.len()..base.len() + suffix.len()].copy_from_slice(suffix);
    buf[base.len() + suffix.len()] = 0;
    blaze_sys::Path::from_bytes_with_nul(&buf[..total])
}

#[cfg(unix)]
fn read_bounded_file(path: blaze_sys::Path<'_>, buf: &mut [u8]) -> Option<usize> {
    use blaze_sys::posix::io::{OpenFlags, open, read};
    let fd = open(path, OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0).ok()?;
    let mut len = 0usize;
    let mut reads = 0usize;
    while len < buf.len() && reads < 16 {
        match read(fd.fd(), &mut buf[len..]) {
            Ok(0) => break,
            Ok(n) => len = len.saturating_add(n).min(buf.len()),
            Err(Errno::Intr) => {}
            Err(_) => return None,
        }
        reads += 1;
    }
    Some(len)
}

/// Bounded write-all helper over `blaze_sys::posix::io::write` (Rule 18, zero `std::io` panic).
#[cfg(unix)]
pub(crate) fn write_all_fd(fd: Fd, mut bytes: &[u8]) {
    let mut spins = 0usize;
    while !bytes.is_empty() && spins < MAX_WRITE_SPINS {
        match blaze_sys::posix::io::write(fd, bytes) {
            Ok(0) => break,
            Ok(n) => {
                bytes = &bytes[n..];
                spins = 0;
            }
            Err(Errno::Intr | Errno::Again) => {
                spins += 1;
            }
            Err(_) => break,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::term::{Size, Tty};

    #[test]
    fn non_tty_prepare_enters_passthrough_without_opening_pty() {
        let io = Io::simulated(SimWorld::new(17, Limits::USUAL));
        let env = io.env().expect("env");
        let out = io.need_out().expect("stdout");
        let err = io.need_err().expect("stderr");
        let (mut driver, slave) = SplitPaneDriver::prepare(&env, &out, &err).expect("prepare");
        assert!(slave.is_none(), "non-TTY must never allocate a PTY");
        assert_eq!(driver.mode(), SplitMode::PassThrough);
        assert!(!driver.handles_jit_ui());
        assert!(!driver.wants_labels());
        assert!(driver.pty_master_fd().is_none());
        assert_eq!(driver.next_deadline(Duration::ZERO), Deadline::NEVER);
        driver.set_total_workers(18);
        driver.begin_worker(0, JitTier::Jit, "app::main", 10);
        driver.pump(200, false);
        driver.end_worker(0, JitTier::Jit, true, 210);
        driver.finish();
        assert_eq!(driver.mode(), SplitMode::Finished);
    }

    #[test]
    fn no_color_on_tty_prepare_enters_passthrough_without_opening_pty() {
        let io = Io::simulated(SimWorld::new(19, Limits::USUAL));
        io.script(|host| {
            host.ttys[0] = Tty::Terminal(Some(Size { cols: 100, rows: 30 }));
            host.ttys[1] = Tty::Terminal(Some(Size { cols: 100, rows: 30 }));
        })
        .expect("sim host");
        let vars = bstd::env::Vars::from_pairs_in(&[("NO_COLOR", "1")], blaze_own::testing::heap().shared());
        let env = Env::from_vars(vars);
        let out = io.need_out().expect("stdout");
        let err = io.need_err().expect("stderr");
        let (driver, slave) = SplitPaneDriver::prepare(&env, &out, &err).expect("prepare");
        assert!(slave.is_none(), "NO_COLOR must force passthrough with zero PTY allocation");
        assert_eq!(driver.mode(), SplitMode::PassThrough);
        assert!(!driver.handles_jit_ui());
    }

    #[test]
    fn explicit_passthrough_stays_silent_after_the_grace_period() {
        let mut driver = SplitPaneDriver::passthrough();
        driver.begin_worker(0, JitTier::Jit, "app::main", 1);
        driver.pump(5_000, true);
        assert_eq!(driver.mode(), SplitMode::PassThrough);
        assert_eq!(driver.next_deadline(Duration::ZERO), Deadline::NEVER);
        assert!(driver.pty_master_fd().is_none());
        assert!(driver.out_buf.is_empty());
        assert!(!driver.handles_jit_ui());
    }

    #[test]
    fn noop_jit_dock_is_inert() {
        let mut dock = NoopJitDock;
        assert!(!dock.wants_labels());
        assert!(!dock.handles_jit_ui());
        assert!(dock.pty_master_fd().is_none());
        assert_eq!(dock.next_deadline(Duration::ZERO), Deadline::NEVER);
        dock.set_total_workers(8);
        dock.begin_worker(0, JitTier::Opt, "foo::bar", 0);
        dock.end_worker(0, JitTier::Opt, true, 10);
        dock.record_symbol(JitTier::Jit, 15);
        dock.pump(200, true);
        dock.finish();
    }
}
