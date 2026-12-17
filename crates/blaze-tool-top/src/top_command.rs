//! `blaze top`: stateless, themeable, `btop`-grade live fleet monitor for ALL running Blaze
//! builds, checks, tests, and `blaze run` programs — plus an LLM-first `< 5 ms` `--once`
//! structured snapshot mode (`--format tab` / `--format json`).
//!
//! Architecture:
//! - **Zero daemon, stateless records:** scans `<blaze_home>/v2/live/*.slot` (auto-reaping dead or
//!   PID-reused entries via `blaze-sys`), then enriches every live slot with live OS footprint,
//!   RSS, CPU%, thread count, and disk I/O throughput via `blaze_sys::sample_proc_telemetry`.
//! - **Interactive TUI (`--format tui`, default on TTY):** thin host driver over
//!   `blaze_screen::TopView` + `blaze_screen::Theme::load` + `blaze_sys::tty::TermiosGuard` +
//!   `blaze_sys::posix::io::poll`.
//! - **LLM-first structured output (`--once` or off-TTY, default `--format tab`, optional
//!   `--format json`):** zero ANSI escapes, deterministic `bstd::tab` / `bstd::json` over one
//!   canonical `bstd::data::Value`.

use blaze_own::cap::String;
use blaze_own::{Alloc, Erased};
use blaze_report::terminal::{self, Color, Config, Terminal};
use blaze_screen::{
    DEFAULT_TOP_INTERVAL_MS, HostSnapshot, MAX_TOP_INTERVAL_MS,
    MAX_TOP_PROCS, MIN_TOP_INTERVAL_MS, Theme, ThemePreset, TopProcRow, TopSnapshot,
    TopSort, TopView, TopViewOpts,
};
use blaze_sys::{CoreTicks, MAX_CORES, ProcTelemetry};
#[cfg(unix)]
use blaze_screen::{ENTER_TOP_ALT, LEAVE_TOP_ALT, TopAction, parse_key_bytes};
#[cfg(unix)]
use blaze_sys::{Fd, Timespec};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::ParseOutcome;
use bstd::data::{Int, Map, Value};
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::Fs;
use bstd::mem::Frame;
use bstd::out::Out;

use blaze_tool_rt::entry::CliError;
use blaze_tool_rt::guarded::{Guarded, guard};
#[cfg(unix)]
use blaze_tool_rt::entry::check_cancelled;
use blaze_tool_rt::monitor::{LiveDirectory, load_user_theme};

use crate::live_slot::scan_and_reap_live_slots;

/// Output presentation mode for `blaze top`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TopFormat {
    Tui,
    Tab,
    Json,
}

impl TopFormat {
    fn parse(raw: &str) -> Option<TopFormat> {
        let s = raw.trim();
        if s.eq_ignore_ascii_case("tui") {
            Some(TopFormat::Tui)
        } else if s.eq_ignore_ascii_case("tab") {
            Some(TopFormat::Tab)
        } else if s.eq_ignore_ascii_case("json") {
            Some(TopFormat::Json)
        } else {
            None
        }
    }
}

/// Parsed CLI options for `blaze top`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct TopCliOpts<'a> {
    once: bool,
    format: TopFormat,
    theme_override: Option<&'a str>,
    interval_ms: u64,
    sort: TopSort,
}

/// Previous per-PID telemetry baseline for instantaneous CPU% and disk I/O rate deltas.
#[derive(Clone, Copy, Debug)]
struct PrevPidSample {
    pid: u32,
    start_time_ns: u64,
    telemetry: ProcTelemetry,
}

/// Stateful host & fleet sampler computing per-core CPU% and per-PID CPU%/IO deltas across ticks.
struct FleetSampler {
    prev_cores: [CoreTicks; MAX_CORES],
    prev_core_count: usize,
    has_prev_cores: bool,
    prev_pids: [Option<PrevPidSample>; MAX_TOP_PROCS],
    last_sample_ms: Option<u64>,
}

impl FleetSampler {
    fn new() -> FleetSampler {
        FleetSampler {
            prev_cores: [CoreTicks::ZERO; MAX_CORES],
            prev_core_count: 0,
            has_prev_cores: false,
            prev_pids: [None; MAX_TOP_PROCS],
            last_sample_ms: None,
        }
    }

    fn sample(
        &mut self,
        cx: &Cx,
        live_dir: &LiveDirectory<'_>,
        frame: &Frame,
    ) -> Result<TopSnapshot, CliError> {
        let now_ms = blaze_sys::wall_clock_ms();
        if now_ms == 0 {
            return Err(CliError::Text { what: "blaze top: cannot read wall clock" });
        }
        #[cfg(unix)]
        let tick_ms = {
            use blaze_sys::posix::io::{ClockId, clock_gettime};
            let t = clock_gettime(ClockId::Monotonic)
                .map_err(|err| CliError::context("blaze top: cannot sample monotonic time", err))?;
            let sec = u64::try_from(t.sec)
                .map_err(|err| CliError::context("blaze top: invalid monotonic seconds", err))?;
            let nsec = u64::try_from(t.nsec)
                .map_err(|err| CliError::context("blaze top: invalid monotonic nanoseconds", err))?;
            sec.saturating_mul(1000).saturating_add(nsec / 1_000_000)
        };
        #[cfg(not(unix))]
        let tick_ms = now_ms;
        let elapsed_ms = self.last_sample_ms.map_or(0, |prev| tick_ms.saturating_sub(prev));
        self.last_sample_ms = Some(tick_ms);

        let mut snap = TopSnapshot::empty(now_ms);
        snap.host = self.sample_host(now_ms)?;

        let mut next_pids = [None; MAX_TOP_PROCS];
        let erased = Erased::new(frame);
        let (slots, _reaped) = scan_and_reap_live_slots(cx, live_dir, frame, erased.handle())?;
        // Both generations are in numeric PID order. Merge once, checking
        // start time before using a baseline for a potentially recycled PID.
        let mut previous = self.prev_pids.iter().flatten().peekable();
        let mut destinations = next_pids.iter_mut();
        for mut slot in slots {
            let pid = i32::try_from(slot.pid)
                .map_err(|err| CliError::context("blaze top: invalid PID", err))?;
            let sample = blaze_sys::sample_proc_telemetry(pid);
            if !blaze_sys::process_identity_matches(slot.pid, slot.start_time_ns) {
                continue; // Exited or reused during the sample.
            }
            let curr = sample.map_err(|err| CliError::UsageText(blaze_tool_rt::cli_util::format_usage_text(
                &format_args!("blaze top: cannot sample PID {pid}: {err}"),
            )))?;
            slot.footprint_bytes = curr.phys_footprint_bytes;
            slot.rss_bytes = curr.rss_bytes;
            slot.read_bytes = curr.disk_read_bytes;
            slot.write_bytes = curr.disk_write_bytes;
            slot.threads = curr.threads;

            while previous.next_if(|p| p.pid < slot.pid).is_some() {}
            let mut io_read_bps = 0;
            let mut io_write_bps = 0;
            if let Some(prev) = previous.peek().filter(|p| {
                // A zero timestamp means the publisher could not establish
                // identity. Two such samples can belong to different processes.
                elapsed_ms > 0 && slot.start_time_ns != 0
                    && p.pid == slot.pid && p.start_time_ns == slot.start_time_ns
            }) {
                slot.cpu_pct_x10 = blaze_sys::compute_proc_cpu_x10(prev.telemetry, curr, elapsed_ms);
                let rates = blaze_sys::compute_proc_rates(prev.telemetry, curr, elapsed_ms);
                io_read_bps = rates.io_read_bps;
                io_write_bps = rates.io_write_bps;
            }
            let dst = destinations.next()
                .ok_or(CliError::Text { what: "blaze top: PID sample capacity exceeded" })?;
            *dst = Some(PrevPidSample {
                pid: slot.pid,
                start_time_ns: slot.start_time_ns,
                telemetry: curr,
            });
            let uptime_ms = now_ms.saturating_sub(slot.started_ms);
            snap.push_proc(TopProcRow { slot, io_read_bps, io_write_bps, uptime_ms });
        }
        self.prev_pids = next_pids;
        Ok(snap)
    }

    fn sample_host(&mut self, now_ms: u64) -> Result<HostSnapshot, CliError> {
        let mut host = HostSnapshot::EMPTY;
        host.clock_hms = blaze_sys::display_clock_hms(now_ms);

        let mut curr_cores = [CoreTicks::ZERO; MAX_CORES];
        let n = blaze_sys::sample_per_core_ticks(&mut curr_cores)
            .map_err(|err| CliError::context("blaze top: cannot sample CPU ticks", err))?;
        let invalid_count = || CliError::Text { what: "blaze top: invalid CPU count" };
        let current = curr_cores.get(..n).filter(|ticks| !ticks.is_empty()).ok_or_else(invalid_count)?;
        let previous = self.prev_cores.get_mut(..n).ok_or_else(invalid_count)?;
        let mut pcts = [0u8; MAX_CORES];
        if self.has_prev_cores && self.prev_core_count == n {
            if blaze_sys::compute_per_core_pct(previous, current, &mut pcts) != n {
                return Err(CliError::Text { what: "blaze top: inconsistent CPU sample count" });
            }
        }
        host.set_core_busy_pct(pcts.get(..n).ok_or_else(invalid_count)?);
        for (dst, &ticks) in previous.iter_mut().zip(current) {
            *dst = ticks;
        }
        self.prev_core_count = n;
        self.has_prev_cores = true;

        let mem = blaze_sys::sample_host_mem()
            .map_err(|err| CliError::context("blaze top: cannot sample host memory", err))?;
        host.mem_total_bytes = mem.total_bytes;
        host.mem_used_bytes = mem.used_bytes;
        host.swap_used_bytes = mem.swap_used_bytes;
        host.swap_total_bytes = mem.swap_total_bytes;

        host.load_avg_x100 = blaze_sys::sample_load_avg_x100()
            .ok_or(CliError::Text { what: "blaze top: cannot sample load average" })?;

        Ok(host)
    }
}

/// Top-level CLI entry point for `blaze top`.
pub(crate) fn command(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let Some(opts) = parse_top_opts(cx, args, out, frame)? else { return Ok(Status::OK) };

    let env_error = core::cell::Cell::new(None);
    let var = |name: &str| -> Option<&str> {
        match blaze_tool_rt::cli_util::env_var(env, name) {
            Ok(value) => value,
            Err(err) => {
                env_error.set(Some(err));
                None
            }
        }
    };
    let (theme, preset) = load_user_theme(&var, opts.theme_override)
        .map_err(|err| CliError::UsageText(blaze_tool_rt::cli_util::format_usage_text(&err)))?;

    if let Some(err) = env_error.take() {
        return Err(err.into());
    }
    let live_dir = LiveDirectory::open(cx, fs, env)?;
    let mut sampler = FleetSampler::new();

    if opts.once || opts.format != TopFormat::Tui {
        let snap = sampler.sample(cx, &live_dir, frame)?;
        let erased = Erased::new(frame);
        let alloc = erased.handle();
        match opts.format {
            TopFormat::Tab => out.line(cx, render_snapshot_tab(&snap, opts.sort, alloc)?.as_str())?,
            TopFormat::Json => out.line(cx, render_snapshot_json(&snap, opts.sort, alloc)?.as_str())?,
            TopFormat::Tui => {
                // `--once --format tui`: render a single static TUI frame and exit cleanly.
                let mut view = TopView::new(TopViewOpts {
                    theme,
                    preset,
                    sort: opts.sort,
                    sort_desc: !matches!(opts.sort, TopSort::Pid),
                    interval_ms: opts.interval_ms,
                    unicode: blaze_screen::unicode(&var),
                });
                view.update(snap);
                let (cols, rows) = query_terminal_size(out);
                let terminal = detect_terminal(&var, out.is_terminal(), cols);
                if let Some(err) = env_error.take() {
                    return Err(err.into());
                }
                let mut rendered = guard(String::new(), alloc);
                view.render(cols, rows, &terminal, &theme, &mut rendered)
                    .map_err(|err| CliError::context("blaze top: cannot render terminal frame", err))?;
                out.line(cx, rendered.as_str())?;
            }
        };
        out.flush(cx)?;
        return Ok(Status::OK);
    }

    let unicode = blaze_screen::unicode(&var);
    let terminal = detect_terminal(&var, true, query_terminal_size(out).0);
    if let Some(err) = env_error.take() {
        return Err(err.into());
    }
    run_interactive_tui(cx, terminal, unicode, out, &live_dir, &mut sampler, theme, preset, opts)
}

fn parse_top_opts<'a>(
    cx: &Cx,
    args: &'a Args,
    out: &Out,
    frame: &Frame,
) -> Result<Option<TopCliOpts<'a>>, CliError> {
    let erased = blaze_own::Erased::new(frame);
    let parsed = match blaze_tool_rt::entry::parse(args, erased.handle())? {
        ParseOutcome::Matched(m) => m,
        ParseOutcome::Help { .. } => {
            blaze_tool_rt::entry::print_help(cx, Some("top"), out)?;
            return Ok(None);
        }
        ParseOutcome::Version { name, version } => {
            out.line(cx, format_args!("{name} {version}"))?;
            return Ok(None);
        }
    };

    let once_flag = parsed.flag("once");
    let once = once_flag || !out.is_terminal();

    let format = match parsed.opt("format") {
        Some(raw) => TopFormat::parse(raw)
            .ok_or_else(|| CliError::Usage("`blaze top --format` must be `tui`, `tab`, or `json`"))?,
        None => {
            if once {
                TopFormat::Tab
            } else {
                TopFormat::Tui
            }
        }
    };

    let theme_override = parsed.opt("theme");
    let interval_ms = match parsed.opt("interval-ms") {
        Some(raw) => {
            let ms = raw
                .parse::<u64>()
                .map_err(|err| CliError::UsageText(blaze_tool_rt::cli_util::format_usage_text(
                    &format_args!("`blaze top --interval-ms` expects a positive integer: {err}"),
                )))?;
            ms.clamp(MIN_TOP_INTERVAL_MS, MAX_TOP_INTERVAL_MS)
        }
        None => DEFAULT_TOP_INTERVAL_MS,
    };

    let sort = match parsed.opt("sort") {
        Some(raw) => TopSort::parse(raw).ok_or_else(|| {
            CliError::Usage("`blaze top --sort` must be `cpu`, `footprint`, `io`, `pid`, or `uptime`")
        })?,
        None => TopSort::Cpu,
    };

    Ok(Some(TopCliOpts { once, format, theme_override, interval_ms, sort }))
}

// TopView pads every row to the viewport. Bound both axes before a
// synthetic 65535 x 65535 winsize can exhaust the task frame.
fn viewport(cols: u16, rows: u16) -> (u16, u16) {
    (cols.clamp(20, 1024), rows.clamp(6, 512))
}

fn query_terminal_size(out: &Out) -> (u16, u16) {
    #[cfg(unix)]
    if let Ok(ws) = blaze_sys::tty::get_winsize(Fd::new(1)) {
        if ws.cols > 0 && ws.rows > 0 {
            return viewport(ws.cols, ws.rows);
        }
    }
    if let Some(sz) = out.size() {
        return viewport(sz.cols, sz.rows);
    }
    (120, 36)
}

fn detect_terminal<'a>(var: impl Fn(&str) -> Option<&'a str>, tty: bool, cols: u16) -> Terminal {
    if !tty {
        return Terminal::PIPE;
    }
    let cfg = Config { color: Color::Auto, ..Config::DEFAULT };
    terminal::detect(&cfg, |k| var(k).map(Into::into), true, Some(cols))
}

fn run_interactive_tui(
    cx: &Cx,
    terminal: Terminal,
    unicode: bool,
    out: &Out,
    live_dir: &LiveDirectory<'_>,
    sampler: &mut FleetSampler,
    theme: Theme,
    preset: ThemePreset,
    opts: TopCliOpts<'_>,
) -> Result<Status, CliError> {
    #[cfg(not(unix))]
    {
        let _ = (cx, terminal, unicode, out, live_dir, sampler, theme, preset, opts);
        return Err(CliError::Usage("interactive `blaze top` TUI requires a Unix TTY; pass `--once --format tab`"));
    }

    #[cfg(unix)]
    {
        use blaze_sys::posix::io::{PollEvents, PollFd, poll, read};
        use blaze_sys::tty::{RawMode, TermiosGuard};

        let mut terminal = terminal;
        let stdin_fd = Fd::new(0);
        let stdout_fd = Fd::new(1);
        let _raw_guard = TermiosGuard::enter_raw(stdin_fd, RawMode::PassThrough)
            .map_err(|err| CliError::UsageText(blaze_tool_rt::cli_util::format_usage_text(
                &format_args!("`blaze top` interactive mode requires a TTY on stdin; pass `--once`: {err:?}"),
            )))?;
        // Arm restoration before even a partial write can change the terminal.
        let _alt_guard = bstd::safety::ScopeGuard::new(stdout_fd, |fd| {
            blaze_tool_rt::monitor::write_all_fd(fd, LEAVE_TOP_ALT);
        });
        out.write_all(cx, ENTER_TOP_ALT)?;
        out.flush(cx)?;

        let mut view = TopView::new(TopViewOpts {
            theme,
            preset,
            sort: opts.sort,
            sort_desc: !matches!(opts.sort, TopSort::Pid),
            interval_ms: opts.interval_ms,
            unicode,
        });

        let erased = Erased::new(cx.frame());
        let alloc = erased.handle();
        let mut frame_buf = with alloc = alloc { guard(String::with_capacity(16 * 1024), alloc) };
        let mut scratch = Frame::with_reserve(256 * 1024, bstd::mem::Tag::Other)
            .map_err(|err| CliError::context("blaze top: cannot allocate scratch frame", err))?;

        // Initial sample + immediate draw
        let first = sampler.sample(cx, live_dir, &scratch)?;
        view.update(first);
        scratch.reset();

        loop {
            check_cancelled()?;

            let (cols, rows) = query_terminal_size(out);
            terminal.caps.width = Some(cols);
            let active_theme = view.theme();
            frame_buf.0.truncate(0);
            view.render(cols, rows, &terminal, &active_theme, &mut frame_buf)
                .map_err(|err| CliError::context("blaze top: cannot render terminal frame", err))?;
            out.write_all(cx, frame_buf.as_bytes())?;
            out.flush(cx)?;

            let ts = Timespec::from_duration(core::time::Duration::from_millis(view.interval_ms()));
            let mut fds = [PollFd::new(stdin_fd, PollEvents::IN)];
            match poll(&mut fds, Some(ts)) {
                Ok(n) if n > 0 => {
                    let mut input = [0u8; 32];
                    let read_n = match read(stdin_fd, &mut input) {
                        Ok(0) => return Err(CliError::Text { what: "blaze top: terminal disconnected" }),
                        Ok(n) => n,
                        Err(blaze_sys::Errno::Intr | blaze_sys::Errno::Again) => continue,
                        Err(err) => return Err(CliError::context("blaze top: terminal read failed", err)),
                    };
                    let mut slice = input.get(..read_n)
                        .ok_or(CliError::Text { what: "blaze top: invalid terminal read length" })?;
                    while let Some((&byte, rest)) = slice.split_first() {
                        // PassThrough disables ISIG. Preserve the sibling runner's
                        // SIGINT exit status before the view folds Ctrl-C into Quit.
                        if byte == 0x03 {
                            return Err(CliError::Interrupted(bstd::procs::By::Interrupt));
                        }
                        if let Some((key, consumed)) = parse_key_bytes(slice) {
                            if matches!(view.handle_key(key), TopAction::Quit) {
                                return Ok(Status::OK);
                            }
                            slice = slice.get(consumed..).filter(|tail| tail.len() < slice.len())
                                .ok_or(CliError::Text { what: "blaze top: invalid key length" })?;
                        } else {
                            slice = rest;
                        }
                    }
                }
                Ok(_) => {
                    let snap = sampler.sample(cx, live_dir, &scratch)?;
                    view.update(snap);
                    scratch.reset();
                }
                Err(blaze_sys::Errno::Intr) => {
                    // Signal (e.g. SIGWINCH or SIGINT) — loop top checks cancellation & redraws!
                }
                Err(err) => return Err(CliError::context("blaze top: terminal poll failed", err)),
            }
        }
    }
}

/// Builds the canonical `bstd::data::Value` shared by BOTH `--format tab` and `--format json`.
pub(crate) fn build_snapshot_value<'a>(
    snap: &TopSnapshot,
    sort: TopSort,
    alloc: Alloc<'a>,
) -> Value<Alloc<'a>> {
    // Map keys, text and lists must match the serializer's Value<Alloc> representation.
    use blaze_own::{String, Vec};
    let sort_desc = !matches!(sort, TopSort::Pid);
    let mut view = TopView::new(TopViewOpts { sort, sort_desc, ..TopViewOpts::DEFAULT });
    view.update(*snap);
    let mut order = [0usize; MAX_TOP_PROCS];
    let count = view.sorted_indices(&mut order);

    let mut host = Map::new_in(alloc);
    host.insert(String::from_str_in("cpu_pct", alloc), Value::Int(Int::from_u64(u64::from(snap.host.cpu_total_pct))));
    host.insert(String::from_str_in("cores", alloc), Value::Int(Int::from_u64(u64::from(snap.host.core_count))));
    host.insert(String::from_str_in("mem_used_bytes", alloc), Value::Int(Int::from_u64(snap.host.mem_used_bytes)));
    host.insert(String::from_str_in("mem_total_bytes", alloc), Value::Int(Int::from_u64(snap.host.mem_total_bytes)));
    host.insert(String::from_str_in("mem_used_pct", alloc), Value::Int(Int::from_u64(u64::from(snap.host.mem_used_pct()))));
    host.insert(String::from_str_in("swap_used_bytes", alloc), Value::Int(Int::from_u64(snap.host.swap_used_bytes)));
    host.insert(String::from_str_in("swap_total_bytes", alloc), Value::Int(Int::from_u64(snap.host.swap_total_bytes)));
    let [l1, l5, l15] = snap.host.load_avg_x100;
    host.insert(String::from_str_in("load_1m", alloc), Value::Float(f64::from(l1) / 100.0));
    host.insert(String::from_str_in("load_5m", alloc), Value::Float(f64::from(l5) / 100.0));
    host.insert(String::from_str_in("load_15m", alloc), Value::Float(f64::from(l15) / 100.0));

    let (proc_count, total_read_bps, total_write_bps) = snap.iter_procs().fold(
        (0u64, 0u64, 0u64),
        |(n, read, write), p| (n + 1, read.saturating_add(p.io_read_bps), write.saturating_add(p.io_write_bps)),
    );

    let mut summary = Map::new_in(alloc);
    summary.insert(String::from_str_in("procs", alloc), Value::Int(Int::from_u64(proc_count)));
    summary.insert(
        String::from_str_in("total_cpu_pct", alloc),
        Value::Float(f64::from(snap.total_cpu_pct_x10()) / 10.0),
    );
    summary.insert(
        String::from_str_in("total_footprint_bytes", alloc),
        Value::Int(Int::from_u64(snap.total_footprint_bytes())),
    );
    summary.insert(
        String::from_str_in("total_rss_bytes", alloc),
        Value::Int(Int::from_u64(snap.total_rss_bytes())),
    );
    summary.insert(String::from_str_in("total_io_read_bps", alloc), Value::Int(Int::from_u64(total_read_bps)));
    summary.insert(String::from_str_in("total_io_write_bps", alloc), Value::Int(Int::from_u64(total_write_bps)));

    let mut procs = Vec::with_capacity_in(count, alloc);
    for &idx in order.iter().take(count) {
        let Some(row) = snap.proc_at(idx) else {
            continue;
        };
        let mut p = Map::new_in(alloc);
        p.insert(String::from_str_in("pid", alloc), Value::Int(Int::from_u64(u64::from(row.slot.pid))));
        p.insert(String::from_str_in("ppid", alloc), Value::Int(Int::from_u64(u64::from(row.slot.ppid))));
        p.insert(String::from_str_in("kind", alloc), Value::Text(String::from_str_in(row.slot.kind.label(), alloc)));
        p.insert(String::from_str_in("target", alloc), Value::Text(String::from_str_in(row.slot.target_str(), alloc)));
        p.insert(String::from_str_in("phase", alloc), Value::Text(String::from_str_in(row.slot.phase_str(), alloc)));
        p.insert(String::from_str_in("cpu_pct", alloc), Value::Float(f64::from(row.slot.cpu_pct_x10) / 10.0));
        p.insert(String::from_str_in("footprint_bytes", alloc), Value::Int(Int::from_u64(row.slot.footprint_bytes)));
        p.insert(String::from_str_in("rss_bytes", alloc), Value::Int(Int::from_u64(row.slot.rss_bytes)));
        p.insert(String::from_str_in("io_read_bps", alloc), Value::Int(Int::from_u64(row.io_read_bps)));
        p.insert(String::from_str_in("io_write_bps", alloc), Value::Int(Int::from_u64(row.io_write_bps)));
        p.insert(String::from_str_in("read_bytes", alloc), Value::Int(Int::from_u64(row.slot.read_bytes)));
        p.insert(String::from_str_in("write_bytes", alloc), Value::Int(Int::from_u64(row.slot.write_bytes)));
        p.insert(String::from_str_in("threads", alloc), Value::Int(Int::from_u64(u64::from(row.slot.threads))));
        p.insert(String::from_str_in("tasks_done", alloc), Value::Int(Int::from_u64(u64::from(row.slot.tasks_done))));
        p.insert(String::from_str_in("tasks_total", alloc), Value::Int(Int::from_u64(u64::from(row.slot.tasks_total))));
        p.insert(String::from_str_in("uptime_ms", alloc), Value::Int(Int::from_u64(row.uptime_ms)));
        p.insert(
            String::from_str_in("workspace", alloc),
            Value::Text(String::from_str_in(row.slot.workspace_str(), alloc)),
        );
        procs.push(Value::Map(p));
    }

    let mut root = Map::new_in(alloc);
    root.insert(String::from_str_in("schema", alloc), Value::Int(Int::from_u64(1)));
    root.insert(String::from_str_in("timestamp_ms", alloc), Value::Int(Int::from_u64(snap.now_ms)));
    root.insert(String::from_str_in("host", alloc), Value::Map(host));
    root.insert(String::from_str_in("summary", alloc), Value::Map(summary));
    root.insert(String::from_str_in("processes", alloc), Value::List(procs));
    Value::Map(root)
}

/// Serializes `snap` into compact LLM-first `blaze-tab` format (zero ANSI escapes).
pub(crate) fn render_snapshot_tab<'f>(
    snap: &TopSnapshot,
    sort: TopSort,
    alloc: Alloc<'f>,
) -> Result<Guarded<'f, String>, CliError> {
    let value = build_snapshot_value(snap, sort, alloc);
    let mut text = guard(String::new(), alloc);
    with alloc = alloc {
        bstd::tab::write_into(&value, &mut text.0, bstd::tab::WriteOptions::PRETTY)
            .map_err(|err| CliError::context("blaze top: failed to encode blaze-tab snapshot", err))?;
    }
    Ok(text)
}

/// Serializes `snap` into deterministic RFC-8259 JSON (zero ANSI escapes).
pub(crate) fn render_snapshot_json<'f>(
    snap: &TopSnapshot,
    sort: TopSort,
    alloc: Alloc<'f>,
) -> Result<Guarded<'f, String>, CliError> {
    let value = build_snapshot_value(snap, sort, alloc);
    let text = with alloc = alloc {
        bstd::json::to_string_planted(&value, bstd::json::WriteOptions::COMPACT, blaze_own::planted::NoPlant)
            .map_err(|err| CliError::context("blaze top: failed to encode JSON snapshot", err))?
    };
    Ok(guard(text, alloc))
}

#[cfg(test)]
mod tests {
    use super::{
        Args, Env, Erased, Frame, MAX_TOP_INTERVAL_MS, MIN_TOP_INTERVAL_MS, Status, TopProcRow,
        TopSnapshot, TopSort, Value, command, parse_top_opts, render_snapshot_json,
        render_snapshot_tab, viewport,
    };
    use blaze_screen::{LIVE_FLAG_JIT, LiveKind, LiveSlot};

    #[test]
    fn viewport_bounds_extreme_terminal_sizes() {
        assert_eq!(viewport(0, 0), (20, 6));
        assert_eq!(viewport(120, 36), (120, 36));
        assert_eq!(viewport(u16::MAX, u16::MAX), (1024, 512));
    }

    #[test]
    fn interval_clamps_to_documented_bounds_and_rejects_overflow() {
        use bstd::io::{Io, Limits, SimWorld};

        let io = Io::simulated(SimWorld::new(85, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(out) = io.need_out() else { panic!("stdout") };
        let alloc = blaze_own::testing::heap().shared();
        let parse = |ms: &str| {
            let words = ["blaze", "top", "--interval-ms", ms];
            let args = Args::from_list(bstd::args::ArgList::from_slices_in(&words, alloc));
            parse_top_opts(&cx, &args, &out, cx.frame()).map(|opts| opts.map(|o| o.interval_ms))
        };
        assert!(matches!(parse("0"), Ok(Some(MIN_TOP_INTERVAL_MS))));
        assert!(matches!(parse("18446744073709551615"), Ok(Some(MAX_TOP_INTERVAL_MS))));
        assert!(parse("18446744073709551616").is_err());
    }

    fn fixture_snapshot() -> TopSnapshot {
        let mut snap = TopSnapshot::empty(1_764_800_123_456);
        snap.host.set_core_busy_pct(&[20, 40, 60, 80]);
        snap.host.mem_total_bytes = 32 * 1024 * 1024 * 1024;
        snap.host.mem_used_bytes = 16 * 1024 * 1024 * 1024;
        snap.host.load_avg_x100 = [150, 125, 110];

        let mut a = LiveSlot {
            pid: 2001,
            ppid: 100,
            kind: LiveKind::Build,
            flags: LIVE_FLAG_JIT,
            cpu_pct_x10: 645,
            threads: 12,
            footprint_bytes: 256 * 1024 * 1024,
            rss_bytes: 300 * 1024 * 1024,
            read_bytes: 10_000_000,
            write_bytes: 2_000_000,
            tasks_done: 50,
            tasks_total: 80,
            ..LiveSlot::EMPTY
        };
        a.set_target("blaze-cli");
        a.set_phase("bodies");
        a.set_workspace("/Volumes/Projects/blaze");

        let mut b = LiveSlot {
            pid: 2002,
            ppid: 100,
            kind: LiveKind::Test,
            flags: LIVE_FLAG_JIT,
            cpu_pct_x10: 120,
            threads: 6,
            footprint_bytes: 64 * 1024 * 1024,
            rss_bytes: 72 * 1024 * 1024,
            read_bytes: 1_000_000,
            write_bytes: 500_000,
            tasks_done: 10,
            tasks_total: 10,
            ..LiveSlot::EMPTY
        };
        b.set_target("blaze-screen");
        b.set_phase("running");
        b.set_workspace("/Volumes/Projects/blaze");

        snap.push_proc(TopProcRow { slot: a, io_read_bps: 4_000_000, io_write_bps: 1_000_000, uptime_ms: 8_500 });
        snap.push_proc(TopProcRow { slot: b, io_read_bps: 500_000, io_write_bps: 0, uptime_ms: 2_100 });
        snap
    }

    #[test]
    fn snapshot_tab_and_json_emit_zero_ansi_and_round_trip() {
        let Ok(frame) = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let snap = fixture_snapshot();

        let Ok(tab_text) = render_snapshot_tab(&snap, TopSort::Cpu, alloc) else { panic!("render tab") };
        assert!(!tab_text.as_str().contains('\x1b'), "tab output must contain zero ANSI escapes");
        assert!(tab_text.as_str().contains("blaze-cli"));
        assert!(tab_text.as_str().contains("blaze-screen"));
        let Ok(parsed_tab) = bstd::tab::read(tab_text.as_bytes(), bstd::tab::Limits::SHIPPED, alloc) else {
            panic!("tab output must parse cleanly via bstd::tab::read")
        };
        assert!(matches!(&parsed_tab, Value::Map(root)
            if root.get("host").is_some() && root.get("summary").is_some() && root.get("processes").is_some()));

        let Ok(json_text) = render_snapshot_json(&snap, TopSort::Cpu, alloc) else { panic!("render JSON") };
        assert!(!json_text.as_str().contains('\x1b'), "json output must contain zero ANSI escapes");
        let Ok(parsed_json) = bstd::json::read_in(json_text.as_bytes(), bstd::json::Limits::SHIPPED, alloc) else {
            panic!("json output must parse cleanly via bstd::json::read_in")
        };
        assert!(matches!(&parsed_json, Value::Map(root)
            if matches!(root.get("processes"), Some(Value::List(procs)) if procs.len() == 2)));
    }

    #[test]
    fn command_once_emits_valid_tab_and_json_over_live_slot() {
        use bstd::io::{Io, Limits, SimWorld};

        let make_args = |seed: u64, words: &[&str]| {
            let mut world = SimWorld::new(seed, Limits::USUAL);
            world.args = words.iter().map(|&s| s.into()).collect();
            let io = Io::simulated(world);
            let Ok(args) = io.need_args() else { panic!("args") };
            (io, args)
        };

        let vars = bstd::env::Vars::from_pairs_in(
            &[("BLAZE_HOME", "/blaze-home"), ("PWD", "/Volumes/Projects/blaze")],
            blaze_own::testing::heap().shared(),
        );
        let env = Env::from_vars(vars);

        // 1. Default off-TTY `--once` emits compact `blaze-tab` with our live slot present.
        let (io, args_tab) = make_args(83, &["blaze", "top", "--once"]);
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("cx") };
        let Ok(fs) = io.need_fs() else { panic!("fs") };
        let _guard = blaze_tool_rt::monitor::LiveSlotGuard::enter(
            &cx,
            &fs,
            Some(&env),
            blaze_screen::LiveKind::Build,
            blaze_screen::LIVE_FLAG_JIT,
            "blaze-top-e2e",
            "/Volumes/Projects/blaze",
            "emit",
        );

        let frame = cx.frame();
        let erased = Erased::new(frame);
        let alloc = erased.handle();

        let Ok(out_tab) = io.need_out() else { panic!("stdout") };
        let Ok(st) = command(&cx, &args_tab, &fs, Some(&env), &out_tab) else { panic!("blaze top --once") };
        assert_eq!(st, Status::OK);
        let Some(tab_bytes) = io.script(|host| host.out.clone()) else { panic!("sim stdout") };
        let Ok(tab_str) = core::str::from_utf8(&tab_bytes) else { panic!("utf8 tab") };
        assert!(!tab_str.contains('\x1b'));
        assert!(tab_str.contains("blaze-top-e2e"), "expected live slot in tab output:\n{tab_str}");
        assert!(bstd::tab::read(tab_str.as_bytes(), bstd::tab::Limits::SHIPPED, alloc).is_ok(),
            "e2e tab output parses");

        // 2. Explicit `--once --format json` emits deterministic JSON with our live slot present.
        let (io_json, args_json) = make_args(84, &["blaze", "top", "--once", "--format", "json"]);
        let Ok(cx_j) = io_json.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("cx_j") };
        let Ok(fs_j) = io_json.need_fs() else { panic!("fs_j") };
        let _guard_j = blaze_tool_rt::monitor::LiveSlotGuard::enter(
            &cx_j,
            &fs_j,
            Some(&env),
            blaze_screen::LiveKind::Run,
            blaze_screen::LIVE_FLAG_JIT,
            "demo-bin",
            "/Volumes/Projects/blaze",
            "running",
        );
        let Ok(out_json) = io_json.need_out() else { panic!("stdout json") };
        let Ok(st_j) = command(&cx_j, &args_json, &fs_j, Some(&env), &out_json) else {
            panic!("blaze top --once --format json")
        };
        assert_eq!(st_j, Status::OK);
        let Some(json_bytes) = io_json.script(|host| host.out.clone()) else { panic!("sim json stdout") };
        let Ok(json_str) = core::str::from_utf8(&json_bytes) else { panic!("utf8 json") };
        assert!(!json_str.contains('\x1b'));
        assert!(json_str.contains("demo-bin"), "expected live slot in json output:\n{json_str}");
        assert!(bstd::json::read_in(json_str.as_bytes(), bstd::json::Limits::SHIPPED, alloc).is_ok(),
            "e2e json output parses");
    }
}
