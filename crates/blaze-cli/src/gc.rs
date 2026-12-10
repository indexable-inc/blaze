//! `blaze gc [--max-gb <N> | --max-bytes <N>] [--dry-run] [--all-formats] [--background]`:
//! bounded disk-space maintenance for the global plain store under `<HOME>/.blaze/store`.
//!
//! - Compacts/sweeps segments and runs S3-FIFO root eviction (down to the 75% low watermark
//!   whenever committed and live bytes exceed the 85% high watermark of the budget, default
//!   12 GiB; configurable via `BLAZE_STORE_MAX_BYTES`, `BLAZE_STORE_MAX_GB`, or `--max-gb`).
//! - Removes stale old-format store directories (`f5s2`, legacy format-4 files directly in
//!   `v2/store/`) untouched for longer than `forms::EXPIRY_DAYS` (or all other-format stores
//!   immediately with `--all-formats`) cleanly via `bstd::fs`, never touching the active
//!   `STORE_DIR` (`f5s3`) or `CACHEDIR.TAG`.
//! - When spawned detached by `after_answer_printed` (`--background`), lowers thread QoS to
//!   `QOS_CLASS_BACKGROUND` (macOS) / nice 19 + idle IO (Linux) and acquires a non-blocking
//!   exclusive advisory lock (`v2/store/gc.lock`) so at most one background GC runs at a time
//!   and foreground CLI exit is never delayed.

use core::fmt;

use blaze_cas::plain::{DEFAULT_MAX_STORE_BYTES, ExclusiveLock, Liveness, MIN_MAX_STORE_BYTES, NoPidCheck, OsPidCheck, PidCheck, Settings, Sliced};
use blaze_core::FileName;
use blaze_keyed::store::StoreError;
use bstd::args::Args;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Dir, EntryKind, Fs, ReadWrite};
use bstd::host::Host;
use bstd::out::Out;
use bstd::path::Path;
use bstd::rng::Rng;

use crate::CliError;
use crate::clean::{SweepPlant, remove_other};
use crate::store::plain_place::{Facts, PlaceError, STORE_DIR, STORE_ROOT, StoreAlloc, forms};
use crate::store::{Home, StoreFailure, TRUSTED_BUILDER, nonce};

/// Why gc.rs drops an error on purpose ([`bstd::error::ignored`]).
#[derive(Clone, Copy)]
enum Ignore {
    /// A background gc not started, warned on stderr; the command's own work goes on.
    BackgroundGcWarned,
    /// Best-effort cleanup of a process's own or stale dead-PID session lease file under
    /// `store/locks/`; if already removed concurrently, dead-PID probing still reaps it.
    SessionLeaseCleanup,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::BackgroundGcWarned => "background-gc-warned: the background gc is not started and that is warned on stderr with its cause; the command's own answer does not depend on it, and a refused warning line has nowhere else to go",
            Ignore::SessionLeaseCleanup => "session-lease-cleanup: best-effort unlink of a session lease file under store/locks/ on process exit or dead-PID reaping; concurrent removal or ENOENT is harmless",
        }
    }
}

/// `error`, warned on stderr (`said`: that line's write), handed to [`bstd::error::ignored`]
/// with the write's own refusal: the background gc is skipped, by name.
#[track_caller]
fn warned<#[blaze::linear] E>(error: E, said: Result<(), bstd::out::OutError>) {
    bstd::error::ignored(error, Ignore::BackgroundGcWarned);
    if let Err(unsaid) = said {
        bstd::error::ignored(unsaid, Ignore::BackgroundGcWarned);
    }
}

/// Environment variable configuring the store byte budget directly in bytes (`0` = unlimited).
pub(crate) const ENV_MAX_BYTES: &str = "BLAZE_STORE_MAX_BYTES";

/// Environment variable configuring the store byte budget in GiB (`0` = unlimited).
pub(crate) const ENV_MAX_GB: &str = "BLAZE_STORE_MAX_GB";

/// Lock file beneath `v2/store/` ensuring at most one GC process runs at a time.
const GC_LOCK_LEAF: &str = "gc.lock";

/// Directory beneath `<HOME>/.blaze/` holding per-process active reader/writer session leases
/// (`session-<pid>-<nonce>.lease`) so background GC never unlinks segments or freshly written
/// records while a live `blaze` or `blaze jit-exec` process is warming up or reading them.
pub(crate) const STORE_LOCKS_DIR: &str = "store/locks";

/// Minimum mtime/retirement grace window (10 minutes) enforced whenever any live `blaze` process
/// holds a session lease under [`STORE_LOCKS_DIR`].
pub(crate) const ACTIVE_SESSION_GRACE_NS: u64 = 10 * 60 * 1_000_000_000;

/// Maximum bytes read from a session lease file (`pid=<u32>\nopened_ns=<u64>\n`).
const SESSION_LEASE_READ_MOST: u64 = 256;

/// Live-process session lease guard stored on [`Home`]: writes
/// `<HOME>/.blaze/store/locks/session-<pid>-<nonce>.lease` before opening the store and removes
/// it on explicit [`SessionLease::release`] (before spawning background GC) or on [`Drop`].
pub(crate) struct SessionLease {
    rel_path: blaze_own::String<StoreAlloc>,
    /// NUL-terminated host path (`<HOME>/.blaze/store/locks/session-<pid>-<nonce>.lease\0`) for
    /// best-effort drop cleanup if the process unwinds/exits before [`SessionLease::release`].
    host_path_nul: Option<blaze_own::String<StoreAlloc>>,
    released: bool,
}

impl SessionLease {
    /// Explicitly removes this session lease file through `blaze_dir` so a subsequent
    /// `blaze gc --background` spawned by this exiting process does not treat it as still active.
    pub(crate) fn release(&mut self, cx: &Cx, blaze_dir: &Dir<ReadWrite>) {
        if self.released {
            return;
        }
        self.released = true;
        if let Ok(path) = Path::new(self.rel_path.as_str())
            && let Err(error) = blaze_dir.remove(cx, &path, bstd::fs::Durable::No)
        {
            bstd::error::ignored(error, Ignore::SessionLeaseCleanup);
        }
        self.host_path_nul = None;
    }

    #[cfg(test)]
    pub(crate) fn rel_path(&self) -> &str {
        self.rel_path.as_str()
    }
}

impl Drop for SessionLease {
    fn drop(&mut self) {
        if self.released {
            return;
        }
        self.released = true;
        #[cfg(unix)]
        if let Some(path) = self.host_path_nul.take()
            && let Some(sys_path) = blaze_sys::Path::from_bytes_with_nul(path.as_bytes())
            && let Err(error) = blaze_sys::posix::proc::unlink_at(
                blaze_sys::posix::io::CWD,
                sys_path,
                blaze_sys::posix::proc::Unlink::File,
            )
        {
            bstd::error::ignored(error, Ignore::SessionLeaseCleanup);
        }
    }
}

/// Publishes a live-process session lease file under `<HOME>/.blaze/store/locks/`.
pub(crate) fn acquire_session_lease(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    host_store_root: Option<&str>,
    pid: u32,
    nonce: u64,
    opened_ns: u64,
    alloc: StoreAlloc,
) -> Result<SessionLease, CliError> {
    let frame = cx.frame();
    let leaf = bstd::mem::format_in!(frame, "session-{pid}-{nonce:016x}.lease");
    let rel = bstd::mem::format_in!(frame, "{STORE_LOCKS_DIR}/{}", leaf.as_str());
    let payload = bstd::mem::format_in!(frame, "pid={pid}\nopened_ns={opened_ns}\n");
    let path = Path::new(rel.as_str())?;
    blaze_dir.publish(cx, &path, bstd::fs::Content::bytes(payload.as_str().as_bytes()), bstd::fs::Durable::No)?;
    let mut rel_path = blaze_own::String::new_in(alloc);
    rel_path.push_str(rel.as_str());
    let host_path_nul = host_store_root.map(|root| {
        let mut full = blaze_own::String::new_in(alloc);
        full.push_str(root.trim_end_matches('/'));
        full.push_str("/locks/");
        full.push_str(leaf.as_str());
        full.push('\0');
        full
    });
    Ok(SessionLease { rel_path, host_path_nul, released: false })
}

/// Pure parser for `<HOME>/.blaze/store/locks/session-<pid>-<nonce>.lease` contents.
pub(crate) fn parse_session_lease(bytes: &[u8]) -> Option<(u32, u64)> {
    let text = core::str::from_utf8(bytes).ok()?;
    let mut pid: Option<u32> = None;
    let mut opened_ns: Option<u64> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("pid=") {
            let parsed = rest.trim().parse::<u32>().ok()?;
            if parsed > 0 {
                pid = Some(parsed);
            }
        } else if let Some(rest) = line.strip_prefix("opened_ns=") {
            opened_ns = Some(rest.trim().parse::<u64>().ok()?);
        }
    }
    Some((pid?, opened_ns?))
}

/// Pure parser for the PID embedded in a `session-<pid>-<nonce>.lease` file name.
fn parse_session_lease_name_pid(name: &str) -> Option<u32> {
    let rest = name.strip_prefix("session-")?.strip_suffix(".lease")?;
    let (pid_str, _nonce) = rest.split_once('-')?;
    let pid = pid_str.parse::<u32>().ok()?;
    (pid > 0).then_some(pid)
}

/// Result of scanning `<HOME>/.blaze/store/locks/` for live `blaze` process session leases.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct ActiveSessions {
    pub(crate) live_count: u32,
    /// Earliest open timestamp across all live `blaze` sessions (`None` when none are active).
    pub(crate) oldest_opened_ns: Option<u64>,
    /// Number of dead-PID stale session lease files reaped during this scan.
    pub(crate) stale_reaped: u32,
}

impl ActiveSessions {
    /// Effective protection floor for GC unlinking and aux LRU eviction: when any live session
    /// exists, protects every record/segment modified or retired at or after
    /// `min(oldest_active_session_opened_ns, now_ns - ACTIVE_SESSION_GRACE_NS)`.
    pub(crate) fn pin_cutoff_ns(self, now_ns: u64) -> Option<u64> {
        self.oldest_opened_ns.map(|oldest| oldest.min(now_ns.saturating_sub(ACTIVE_SESSION_GRACE_NS)))
    }
}

/// Scans `<HOME>/.blaze/store/locks/` for live session leases, reaping dead-PID stale files
/// (unless `dry_run`) and conservatively preserving unreadable or unknown-liveness leases within
/// [`blaze_cas::plain::LEASE_NS`].
pub(crate) fn scan_session_leases(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    now_ns: u64,
    self_pid: Option<u32>,
    probe: &impl PidProbe,
    dry_run: bool,
) -> ActiveSessions {
    let mut out = ActiveSessions::default();
    let Ok(locks_root) = Path::new(STORE_LOCKS_DIR) else {
        return out;
    };
    let entries = match blaze_dir.entries(cx, &locks_root) {
        Ok(Some(entries)) => entries,
        Ok(None) => return out,
        Err(_) => {
            // Unreadable locks directory: conservatively pin the recent grace window.
            out.live_count = 1;
            out.oldest_opened_ns = Some(now_ns.saturating_sub(ACTIVE_SESSION_GRACE_NS));
            return out;
        }
    };
    let frame = cx.frame();
    let mut buf = bstd::mem::Bytes::new_in(frame, "gc session lease read");
    let limit = entries.len().min(AUX_SWEEP_MOST);
    for i in 0..limit {
        if entries.kind(i) != EntryKind::File {
            continue;
        }
        let name = entries.name(i);
        if name.ends_with(".bstd-new") || !name.starts_with("session-") || !name.ends_with(".lease") {
            continue;
        }
        let Ok(path) = entries.path(i) else {
            continue;
        };
        let look = entries.look(i);
        let mtime_ns = match look.kind {
            EntryKind::File | EntryKind::Dir | EntryKind::Link | EntryKind::Other => look.modified_ns,
            EntryKind::Gone => continue,
            EntryKind::Unknown => match blaze_dir.stat(cx, &path) {
                Ok(Some(st)) => st.stamp.modified_ns,
                Ok(None) => continue,
                Err(_) => now_ns,
            },
        };
        let parsed = if entries.len_of(i) <= SESSION_LEASE_READ_MOST {
            buf.clear();
            match blaze_dir.read_all(cx, &path, &mut buf) {
                Ok(_) => parse_session_lease(buf.as_slice()),
                Err(_) => None,
            }
        } else {
            None
        };
        let (pid_opt, opened_ns) = match parsed {
            Some((pid, opened)) => (Some(pid), opened.min(mtime_ns)),
            None => (parse_session_lease_name_pid(name), mtime_ns),
        };
        if pid_opt.is_some() && pid_opt == self_pid {
            continue;
        }
        let state = pid_opt.map(|pid| probe.probe(pid));
        match state {
            Some(PidState::Alive) => {
                out.live_count = out.live_count.saturating_add(1);
                out.oldest_opened_ns = Some(out.oldest_opened_ns.map_or(opened_ns, |cur| cur.min(opened_ns)));
            }
            Some(PidState::Dead) => {
                if !dry_run
                    && let Err(error) = blaze_dir.remove(cx, &path, bstd::fs::Durable::No)
                {
                    bstd::error::ignored(error, Ignore::SessionLeaseCleanup);
                }
                out.stale_reaped = out.stale_reaped.saturating_add(1);
            }
            Some(PidState::Unknown) | None => {
                if now_ns.saturating_sub(mtime_ns) < blaze_cas::plain::LEASE_NS {
                    out.live_count = out.live_count.saturating_add(1);
                    out.oldest_opened_ns = Some(out.oldest_opened_ns.map_or(opened_ns, |cur| cur.min(opened_ns)));
                } else {
                    if !dry_run
                        && let Err(error) = blaze_dir.remove(cx, &path, bstd::fs::Durable::No)
                    {
                        bstd::error::ignored(error, Ignore::SessionLeaseCleanup);
                    }
                    out.stale_reaped = out.stale_reaped.saturating_add(1);
                }
            }
        }
    }
    out
}

/// Maximum compaction/sweep slices per `blaze gc` invocation (rule 18: bounded progress).
const GC_SLICES_MOST: u32 = 1024;
/// Maximum manifest-refresh retries when a compaction slice aborts due to a concurrent
/// foreground commit touching a candidate segment or renewing a root across worktrees (rule 18).
const GC_CONFLICT_RETRIES_MOST: u32 = 8;

/// Arguments passed to the detached background GC helper.
#[cfg(unix)]
const BG_GC_ARGS: [&str; 2] = ["gc", "--background"];

/// Usage text for `blaze gc`.
const USAGE: &str = "`blaze gc` takes [--max-gb <N>] [--max-bytes <N>] [--dry-run] [--all-formats] [--background]";

/// Why `blaze gc` or budget configuration refused (rule 19).
#[derive(Debug)]
pub enum GcError {
    /// Invalid budget in an environment variable or CLI flag.
    InvalidBudget { source: &'static str, why: &'static str },
    /// Failed to acquire the exclusive GC lock file.
    Lock(StoreError),
    /// Failed to lower thread QoS to background class on macOS.
    #[cfg(target_os = "macos")]
    Qos(blaze_core::threads::qos::QosError),
    /// Failed to lower thread CPU/IO priority for background GC on Linux.
    #[cfg(target_os = "linux")]
    Priority { call: &'static str, errno: blaze_sys::Errno },
}

impl fmt::Display for GcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GcError::InvalidBudget { source, why } => write!(f, "store budget {source}: {why}"),
            GcError::Lock(error) => write!(f, "blaze gc: lock under .blaze/{STORE_ROOT}/{GC_LOCK_LEAF}: {error}"),
            #[cfg(target_os = "macos")]
            GcError::Qos(error) => write!(f, "blaze gc --background: {error}"),
            #[cfg(target_os = "linux")]
            GcError::Priority { call, errno } => write!(f, "blaze gc --background: {call} failed with {errno}"),
        }
    }
}

/// Parsed options for `blaze gc`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct GcOpts {
    /// Explicit budget override in bytes (`Some(0)` = unlimited; `None` = env or default).
    pub(crate) max_store_bytes: Option<u64>,
    pub(crate) dry_run: bool,
    pub(crate) all_formats: bool,
    pub(crate) background: bool,
}

/// Summary of one `blaze gc` execution (used for output and tests).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct GcSummary {
    /// True if another GC process already held `gc.lock` and this run exited early.
    pub(crate) skipped_locked: bool,
    pub(crate) bytes_before: u64,
    pub(crate) bytes_after: u64,
    pub(crate) cap_bytes: u64,
    pub(crate) slices: u32,
    pub(crate) merge_passes: u32,
    pub(crate) evicted_roots: u32,
    pub(crate) files_unlinked: u32,
    pub(crate) other_forms_removed: u32,
    pub(crate) other_forms_bytes: u64,
    pub(crate) aux_files_removed: u32,
    pub(crate) aux_bytes_freed: u64,
    /// Auxiliary entries kept unjudged because a list, stat, read or remove of them failed
    /// (`AuxSummary::unread`), said on the error stream.
    pub(crate) aux_unread: u32,
}

/// Parses `BLAZE_STORE_MAX_BYTES` and `BLAZE_STORE_MAX_GB` values cleanly at the CLI edge.
/// - `0` means unlimited (`Some(0)` -> `Settings::cap_bytes()` yields `u64::MAX`).
/// - Non-zero values are clamped to at least [`MIN_MAX_STORE_BYTES`] (1 GiB).
/// - `BLAZE_STORE_MAX_BYTES` takes precedence over `BLAZE_STORE_MAX_GB`.
/// - Unset/empty yields `Ok(None)` (uses [`DEFAULT_MAX_STORE_BYTES`] = 12 GiB).
pub(crate) fn parse_budget_values(max_bytes: Option<&str>, max_gb: Option<&str>) -> Result<Option<u64>, GcError> {
    if let Some(raw) = max_bytes.map(str::trim).filter(|s| !s.is_empty()) {
        let parsed = raw
            .parse::<u64>()
            .map_err(|_| GcError::InvalidBudget { source: ENV_MAX_BYTES, why: "must be a non-negative integer number of bytes (0 = unlimited)" })?;
        return Ok(Some(if parsed == 0 { 0 } else { parsed.max(MIN_MAX_STORE_BYTES) }));
    }
    if let Some(raw) = max_gb.map(str::trim).filter(|s| !s.is_empty()) {
        let gb = raw
            .parse::<u64>()
            .map_err(|_| GcError::InvalidBudget { source: ENV_MAX_GB, why: "must be a non-negative integer number of GiB (0 = unlimited)" })?;
        return Ok(Some(if gb == 0 { 0 } else { gb.saturating_mul(1 << 30).max(MIN_MAX_STORE_BYTES) }));
    }
    Ok(None)
}

/// Reads the store byte budget from `bstd::env::Env` at the CLI edge (rule 75).
pub(crate) fn budget_from_env(env: Option<&Env>) -> Result<Option<u64>, CliError> {
    if env.is_none() {
        return Ok(None);
    }
    parse_budget_values(crate::env_var(env, ENV_MAX_BYTES)?, crate::env_var(env, ENV_MAX_GB)?).map_err(CliError::Gc)
}

/// Parses CLI arguments after `blaze gc`.
pub(crate) fn parse_args<'a>(mut words: impl Iterator<Item = &'a str>) -> Result<GcOpts, CliError> {
    let mut opts = GcOpts::default();
    while let Some(word) = words.next() {
        match word {
            "--dry-run" => opts.dry_run = true,
            "--all-formats" => opts.all_formats = true,
            "--background" => opts.background = true,
            "--max-gb" => {
                let raw = words.next().ok_or_else(|| CliError::Usage(USAGE))?;
                opts.max_store_bytes = Some(parse_max_gb_flag(raw)?);
            }
            "--max-bytes" => {
                let raw = words.next().ok_or_else(|| CliError::Usage(USAGE))?;
                opts.max_store_bytes = Some(parse_max_bytes_flag(raw)?);
            }
            other => {
                if let Some(rest) = other.strip_prefix("--max-gb=") {
                    opts.max_store_bytes = Some(parse_max_gb_flag(rest)?);
                } else if let Some(rest) = other.strip_prefix("--max-bytes=") {
                    opts.max_store_bytes = Some(parse_max_bytes_flag(rest)?);
                } else {
                    return Err(CliError::Usage(USAGE));
                }
            }
        }
    }
    Ok(opts)
}

fn parse_max_gb_flag(raw: &str) -> Result<u64, CliError> {
    let gb = raw
        .trim()
        .parse::<u64>()
        .map_err(|_| CliError::Gc(GcError::InvalidBudget { source: "--max-gb", why: "must be a non-negative integer number of GiB (0 = unlimited)" }))?;
    Ok(if gb == 0 { 0 } else { gb.saturating_mul(1 << 30).max(MIN_MAX_STORE_BYTES) })
}

fn parse_max_bytes_flag(raw: &str) -> Result<u64, CliError> {
    raw.trim()
        .parse::<u64>()
        .map_err(|_| CliError::Gc(GcError::InvalidBudget { source: "--max-bytes", why: "must be a non-negative integer number of bytes (0 = unlimited)" }))
}

/// Detached background GC spawner carried by [`Home`] so `after_answer_printed` can spawn
/// `blaze gc --background` in a new session (`POSIX_SPAWN_SETSID` / `setsid`) without blocking
/// CLI exit.
pub(crate) enum BgGc {
    None,
    #[cfg(unix)]
    Detached {
        spawner: bstd::procs::Spawner,
        exe: blaze_own::String<StoreAlloc>,
        home_env_key: &'static str,
        home_env_val: blaze_own::String<StoreAlloc>,
        max_store_bytes: Option<u64>,
    },
}

impl BgGc {
    /// Captures the detached spawner when running on a real native Unix host with a known
    /// executable and `BLAZE_HOME`/`HOME`; returns [`BgGc::None`] in tests or simulated worlds.
    #[cfg(unix)]
    pub(crate) fn detached(
        cx: &Cx,
        host: &Host,
        home: Option<crate::store::HomeRoot<'_>>,
        max_store_bytes: Option<u64>,
        alloc: StoreAlloc,
    ) -> BgGc {
        if cfg!(test) || cx.is_simulated() {
            return BgGc::None;
        }
        let (Ok(spawner), Ok(exe_path), Some(home_root)) = (host.spawner(), host.exe(), home) else {
            return BgGc::None;
        };
        let mut exe = blaze_own::String::new_in(alloc);
        exe.push_str(&exe_path);
        let (home_env_key, raw_val) = match home_root {
            crate::store::HomeRoot::BlazeHome(bh) => (blaze_paths::env_vars::BLAZE_HOME, bh),
            crate::store::HomeRoot::UserHome(uh) => (blaze_paths::env_vars::HOME, uh),
        };
        let mut home_env_val = blaze_own::String::new_in(alloc);
        home_env_val.push_str(raw_val);
        BgGc::Detached { spawner, exe, home_env_key, home_env_val, max_store_bytes }
    }

    #[cfg(not(unix))]
    pub(crate) fn detached(
        _cx: &Cx,
        _host: &Host,
        _home: Option<crate::store::HomeRoot<'_>>,
        _max_store_bytes: Option<u64>,
        _alloc: StoreAlloc,
    ) -> BgGc {
        BgGc::None
    }

    /// Whether this handle can spawn a detached background GC helper.
    pub(crate) fn is_detached(&self) -> bool {
        !matches!(self, BgGc::None)
    }

    /// Spawns detached `blaze gc --background` in a new session with `/dev/null` stdio when no
    /// other GC process currently holds `v2/store/gc.lock`. Returns `true` if a child was spawned,
    /// `false` if skipped (non-detached handle or GC already active). Never waits for the child.
    pub(crate) fn spawn(&self, cx: &Cx, blaze_dir: &Dir<ReadWrite>, err: &Out) -> bool {
        match self {
            BgGc::None => false,
            #[cfg(unix)]
            BgGc::Detached { spawner, exe, home_env_key, home_env_val, max_store_bytes } => {
                // Fast non-blocking probe of `gc.lock`: skip spawning a duplicate `blaze gc`
                // process on every rapid edit while an existing background GC is already running.
                match gc_lock_is_free(cx, blaze_dir) {
                    Ok(true) => {}
                    Ok(false) => return false,
                    Err(error) => {
                        let said = err.line(cx, format_args!("blaze: warning: failed to probe background gc lock: {error}"));
                        warned(error, said);
                        return false;
                    }
                }
                let frame = cx.frame();
                let budget_text = max_store_bytes.map(|b| bstd::mem::format_in!(frame, "{b}"));
                let two_vars = budget_text.as_ref().map(|val| [(*home_env_key, home_env_val.as_str()), (ENV_MAX_BYTES, val.as_str())]);
                let one_var = [(*home_env_key, home_env_val.as_str())];
                let env: &[(&str, &str)] = match &two_vars {
                    Some(pair) => pair.as_slice(),
                    None => one_var.as_slice(),
                };
                let spec = bstd::procs::DetachedSpec { program: exe.as_str(), args: &BG_GC_ARGS, env, dir: home_env_val.as_str() };
                if let Err(error) = spawner.start_detached(cx, &spec) {
                    let said = err.line(cx, format_args!("blaze: warning: failed to start detached background gc: {error}"));
                    warned(error, said);
                    return false;
                }
                true
            }
        }
    }
}

/// Non-blocking check of whether `v2/store/gc.lock` is currently unheld by another GC process.
/// Immediately releases the probe lock if free so a newly spawned `blaze gc --background` can
/// acquire it; returns `Ok(false)` when contended (another GC is already running), or `Err` on
/// lock-path/I/O failure.
pub(crate) fn gc_lock_is_free(cx: &Cx, blaze_dir: &Dir<ReadWrite>) -> Result<bool, CliError> {
    Ok(try_acquire_gc_lock(cx, blaze_dir)?.is_some())
}

/// Acquires the non-blocking exclusive GC lock at `<HOME>/.blaze/store/gc.lock`.
/// Returns `Ok(None)` when another GC process already holds the lock.
pub(crate) fn try_acquire_gc_lock(cx: &Cx, blaze_dir: &Dir<ReadWrite>) -> Result<Option<ExclusiveLock<bstd::io::LentDriver>>, CliError> {
    let store_root = Path::new(STORE_ROOT)?;
    let driver = blaze_dir.lend(&store_root);
    let frame = cx.frame();
    let lock_path = bstd::mem::format_in!(frame, "{}/{GC_LOCK_LEAF}", driver.dir().as_str());
    let file = FileName::new(lock_path.as_str()).ok_or_else(|| CliError::Text { what: "gc lock path is not a valid relative file name" })?;
    ExclusiveLock::try_acquire(driver, file).map_err(|error| CliError::Gc(GcError::Lock(error)))
}

/// Top-level entry for `blaze gc`.
#[expect(clippy::too_many_arguments, reason = "gc command edge: each argument one specific capability")]
pub(crate) fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
    err: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let mut opts = parse_args(args.each().skip(2))?;
    if opts.max_store_bytes.is_none() {
        opts.max_store_bytes = budget_from_env(env)?;
    }
    let home_root = crate::store::HomeRoot::from_env(env)?;
    let _summary = run_with(cx, fs, host, clock, rng, home_root, opts, out, err, heap)?;
    Ok(Status::OK)
}

/// Core `blaze gc` execution, parameterized by `home_root` and `opts` for direct testing on both
/// native and simulated worlds.
#[expect(clippy::too_many_arguments, reason = "gc runner edge: each argument one specific capability")]
pub(crate) fn run_with(
    cx: &Cx,
    fs: &Fs,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    home_root: Option<crate::store::HomeRoot<'_>>,
    opts: GcOpts,
    out: &Out,
    err: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<GcSummary, CliError> {
    let probe = OsPidProbe;
    run_with_probe(cx, fs, host, clock, rng, home_root, opts, &probe, out, err, heap)
}

/// Core `blaze gc` execution with an injected [`PidProbe`] seam (rule 78) so deterministic tests
/// can verify live-process session leases and dead-PID lease reaping without OS PID flakiness.
#[expect(clippy::too_many_arguments, reason = "gc runner edge: each argument one specific capability or seam")]
pub(crate) fn run_with_probe(
    cx: &Cx,
    fs: &Fs,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    home_root: Option<crate::store::HomeRoot<'_>>,
    opts: GcOpts,
    probe: &impl PidProbe,
    out: &Out,
    err: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<GcSummary, CliError> {
    #[cfg(target_os = "macos")]
    let _qos = if opts.background {
        Some(blaze_core::threads::qos::Lowered::at_most(blaze_core::threads::qos::Qos::Background).map_err(|e| CliError::Gc(GcError::Qos(e)))?)
    } else {
        None
    };
    #[cfg(target_os = "linux")]
    if opts.background && !cx.is_simulated() {
        // Lower CPU priority to nice 19 and I/O priority to idle class via raw Linux syscalls in
        // `blaze-sys` (zero libc imports) so detached `blaze gc --background` on 128-core servers
        // never steals CPU or disk bandwidth from foreground compiles.
        blaze_sys::linux::task::setpriority(blaze_sys::linux::task::PriorityOf::Process, 0, 19)
            .map_err(|errno| CliError::Gc(GcError::Priority { call: "setpriority(PRIO_PROCESS, 0, 19)", errno }))?;
        blaze_sys::linux::task::ioprio_set(blaze_sys::linux::task::IoPriority::IDLE)
            .map_err(|errno| CliError::Gc(GcError::Priority { call: "ioprio_set(IOPRIO_CLASS_IDLE)", errno }))?;
    }

    let home = Home::of(cx, fs, home_root)?;
    let settings = Settings {
        max_store_bytes: opts.max_store_bytes,
        trusted_writer: TRUSTED_BUILDER,
        ..Settings::default()
    };
    let cap_bytes = settings.cap_bytes();
    let now_ns = clock.wall().as_ns();

    // Acquire non-blocking exclusive GC lock unless --dry-run.
    let _lock = if !opts.dry_run {
        match try_acquire_gc_lock(cx, home.dir())? {
            Some(lock) => Some(lock),
            None => {
                if !opts.background {
                    out.line(cx, format_args!("blaze gc: another gc process is already running"))?;
                }
                return Ok(GcSummary { skipped_locked: true, cap_bytes, ..GcSummary::default() });
            }
        }
    } else {
        None
    };

    let store_path = Path::new(STORE_DIR)?;
    let store_exists = home.dir().stat(cx, &store_path).map_err(|error| CliError::Store(StoreFailure::Look { folder: STORE_DIR, error }))?.is_some();

    let boot = crate::store::boot_or_said(cx, host, err)?;
    let facts = Facts { boot, nonce: nonce(rng) };

    let pid = host.pid();
    let self_pid = (!cx.is_simulated() && pid > 0).then_some(pid);
    let user_home_str = home_root.and_then(crate::store::HomeRoot::user_home_dir);
    if opts.dry_run {
        return run_dry(cx, &home, user_home_str, &settings, facts, store_exists, now_ns, self_pid, opts.all_formats, probe, out, heap);
    }

    let mut summary = GcSummary { cap_bytes, ..GcSummary::default() };

    if store_exists {
        #[cfg(target_os = "macos")]
        if let Some(store_root_abs) = home.host_store_root() {
            crate::store::plain_place::exclude_store_from_backup(store_root_abs)?;
        }
        let mut remaining_slices = GC_SLICES_MOST;
        let mut totals = Sliced::default();
        // Open the store ONCE: on a compaction conflict (`slice.aborted`), `Plain` refreshes its
        // manifest in-place and maps only delta segments from the concurrent writer so all
        // existing segment `mmap`s and `ReachCache` survive across conflict retries.
        let lent = home.open_store_with_liveness(&settings, facts, Liveness::Reached, heap.alloc())?;
        // This process holds `gc.lock` exclusively, so no concurrent GC can unlink segments while
        // it runs multi-slice compaction past `GRACE_NS`.
        lent.set_session_pinned(true);
        if !cx.is_simulated() {
            lent.set_pid(host.pid());
        }
        let pid_check: &dyn PidCheck = if cx.is_simulated() { &NoPidCheck } else { &OsPidCheck };
        let _reclaimed = lent.reclaim_dead_leases(pid_check);
        summary.bytes_before = lent.total_bytes();
        for attempt in 0..=GC_CONFLICT_RETRIES_MOST {
            crate::check_cancelled()?;
            let cur_now_ns = clock.wall().as_ns();
            let active_sessions = scan_session_leases(cx, home.dir(), cur_now_ns, self_pid, probe, false);
            lent.set_external_reader_since(active_sessions.pin_cutoff_ns(cur_now_ns));
            let par = crate::store::CxPar::new(cx);
            let ran = if opts.background {
                lent.compact_par(remaining_slices, &par)
            } else {
                lent.compact_foreground_par(remaining_slices, &par)
            }
            .map_err(|error| CliError::Store(StoreFailure::Place(PlaceError::Lent(error))))?;
            let mut aborted = false;
            for slice in &ran {
                if slice.aborted {
                    aborted = true;
                } else {
                    totals = totals.and(*slice);
                    if slice.segments > 0 || slice.evicted_roots > 0 || slice.removed > 0 || slice.orphans > 0 {
                        summary.slices += 1;
                        remaining_slices = remaining_slices.saturating_sub(1);
                    }
                }
            }
            if aborted && remaining_slices > 0 && attempt < GC_CONFLICT_RETRIES_MOST {
                // `Plain` already adopted the newer manifest and mapped delta segments in-place;
                // re-probe any newly discovered same-boot leases and retry compaction directly.
                let _ = lent.reclaim_dead_leases(pid_check);
                continue;
            }
            break;
        }
        // Refresh live session leases before the final metadata-only unlink slice so any newly
        // started `blaze` / `blaze jit-exec` process pins its open generation and recent writes.
        let cur_now_ns = clock.wall().as_ns();
        let active_sessions = scan_session_leases(cx, home.dir(), cur_now_ns, self_pid, probe, false);
        lent.set_external_reader_since(active_sessions.pin_cutoff_ns(cur_now_ns));
        // Ensure any older retired files whose `GRACE_NS` elapsed before or during compaction
        // are unlinked via a zero-conflict metadata-only slice before exiting.
        if lent
            .plan_gc()
            .map_err(|error| CliError::Store(StoreFailure::Place(PlaceError::Lent(error))))?
            .retired_ready
            > 0
        {
            let par = crate::store::CxPar::new(cx);
            let cleanup = if opts.background {
                lent.compact_par(1, &par)
            } else {
                lent.compact_foreground_par(1, &par)
            }
            .map_err(|error| CliError::Store(StoreFailure::Place(PlaceError::Lent(error))))?;
            for slice in &cleanup {
                if !slice.aborted {
                    totals = totals.and(*slice);
                    if slice.segments > 0 || slice.evicted_roots > 0 || slice.removed > 0 || slice.orphans > 0 {
                        summary.slices += 1;
                    }
                }
            }
        }
        // Seal unsealed local segments so post-reboot opens verify them in O(1) without full
        // BLAKE3 re-hashing. Up to 2 passes: pass 1 stamps any earlier-boot segments checked
        // during `map_all` onto the current boot; pass 2 barrier-seals them.
        for _ in 0..2u8 {
            crate::check_cancelled()?;
            let sealed = if opts.background {
                lent.seal()
            } else {
                lent.seal_foreground()
            }
            .map_err(|error| CliError::Store(StoreFailure::Place(PlaceError::Lent(error))))?;
            if !sealed || !lent.needs_seal() {
                break;
            }
        }
        summary.bytes_after = lent.total_bytes();
        drop(lent);
        summary.evicted_roots = totals.evicted_roots;
        summary.merge_passes = totals.merge_passes;
        summary.files_unlinked = totals.removed;
    }

    // Clean stale old-format store directories (e.g. f5s2, legacy format <=4 files in v2/store/).
    let root = Path::new(STORE_ROOT)?;
    let found = forms::list(cx, home.dir(), &root)?;
    for form in found.iter() {
        if !opts.all_formats && !forms::expired(form, now_ns) {
            continue;
        }
        let gone = remove_other(cx, home.dir(), &root, form, SweepPlant::None).map_err(CliError::Clean)?;
        summary.other_forms_removed += 1;
        summary.other_forms_bytes = summary.other_forms_bytes.saturating_add(gone.bytes);
        if !opts.background {
            out.line(
                cx,
                format_args!(
                    "removed old-format store ~/.blaze/{}{}: {} files, {} freed",
                    gone.path,
                    if matches!(form.kind, forms::FormKind::Legacy) { " (format <=4)" } else { "" },
                    gone.files,
                    blaze_report::ui::fmt_bytes(gone.bytes),
                ),
            )?;
        }
    }

    // Sweep dead-PID telemetry rings / build summaries (`runs/`), orphaned test temp dirs
    // (`test/tmp/`), expired legacy run record files (`run/records/`), and evicted CAS binary
    // snapshots (`bins/`, preserving `current`, `previous`, and last K = 5). When the store
    // budget is unlimited (`BLAZE_STORE_MAX_GB=0` / `--max-gb 0`), auxiliary caches are swept by
    // age only (no byte-cap eviction of live `build-script/files` outputs).
    let aux_now_ns = clock.wall().as_ns();
    let aux = sweep_aux_for_budget_in_home(cx, home.dir(), user_home_str, aux_now_ns, summary.cap_bytes, probe, false, AuxSweepPlant::None);
    summary.aux_files_removed = aux.files;
    summary.aux_bytes_freed = aux.bytes;
    summary.aux_unread = aux.unread;

    if !opts.background {
        let active_freed = summary.bytes_before.saturating_sub(summary.bytes_after);
        let budget_label = format_budget(cx, summary.cap_bytes);
        out.line(
            cx,
            format_args!(
                "blaze gc: store ~/.blaze/{STORE_DIR}: {} -> {} ({} freed; budget {}); {} slices, {} merge passes, {} roots evicted, {} files unlinked",
                blaze_report::ui::fmt_bytes(summary.bytes_before),
                blaze_report::ui::fmt_bytes(summary.bytes_after),
                blaze_report::ui::fmt_bytes(active_freed),
                budget_label.as_str(),
                summary.slices,
                summary.merge_passes,
                summary.evicted_roots,
                summary.files_unlinked,
            ),
        )?;
        if summary.other_forms_removed > 0 {
            out.line(
                cx,
                format_args!(
                    "blaze gc: removed {} old-format store(s), {} freed",
                    summary.other_forms_removed,
                    blaze_report::ui::fmt_bytes(summary.other_forms_bytes),
                ),
            )?;
        }
        if summary.aux_files_removed > 0 {
            out.line(
                cx,
                format_args!(
                    "blaze gc: swept {} stale run/temp file(s), {} freed",
                    summary.aux_files_removed,
                    blaze_report::ui::fmt_bytes(summary.aux_bytes_freed),
                ),
            )?;
        }
    }
    if summary.aux_unread > 0 {
        err.line(
            cx,
            format_args!(
                "blaze gc: {} run/temp/cache entr(ies) could not be listed, statted, read or removed, and were kept unjudged",
                summary.aux_unread,
            ),
        )?;
    }
    Ok(summary)
}

#[expect(clippy::too_many_arguments, reason = "dry-run gc helper: each argument one capability or option")]
fn run_dry(
    cx: &Cx,
    home: &Home,
    home_str: Option<&str>,
    settings: &Settings,
    facts: Facts,
    store_exists: bool,
    now_ns: u64,
    self_pid: Option<u32>,
    all_formats: bool,
    probe: &impl PidProbe,
    out: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<GcSummary, CliError> {
    let cap_bytes = settings.cap_bytes();
    let budget_label = format_budget(cx, cap_bytes);
    let mut summary = GcSummary { cap_bytes, ..GcSummary::default() };

    if store_exists {
        let lent = home.open_store_with_liveness(settings, facts, Liveness::Reached, heap.alloc())?;
        let active_sessions = scan_session_leases(cx, home.dir(), now_ns, self_pid, probe, true);
        lent.set_external_reader_since(active_sessions.pin_cutoff_ns(now_ns));
        let pid_check: &dyn PidCheck = if cx.is_simulated() { &NoPidCheck } else { &OsPidCheck };
        let _reclaimed = lent.reclaim_dead_leases(pid_check);
        let plan = lent.plan_gc().map_err(|error| CliError::Store(StoreFailure::Place(PlaceError::Lent(error))))?;
        summary.bytes_before = plan.total_bytes;
        summary.bytes_after = plan.total_bytes.saturating_sub(plan.reclaimable_bytes);
        summary.evicted_roots = plan.evict_roots;
        summary.files_unlinked = plan.retired_ready;
        out.line(
            cx,
            format_args!(
                "blaze gc (dry-run): store ~/.blaze/{STORE_DIR}: {} total, {} live, ~{} reclaimable (budget {}, watermarks {}/{})",
                blaze_report::ui::fmt_bytes(plan.total_bytes),
                blaze_report::ui::fmt_bytes(plan.live_bytes),
                blaze_report::ui::fmt_bytes(plan.reclaimable_bytes),
                budget_label.as_str(),
                format_budget(cx, plan.low_watermark_bytes).as_str(),
                format_budget(cx, plan.high_watermark_bytes).as_str(),
            ),
        )?;
        out.line(
            cx,
            format_args!(
                "blaze gc (dry-run): {} segments, {} roots ({} expired, {} to evict), {} retired files ready to unlink",
                plan.segments, plan.total_roots, plan.expired_roots, plan.evict_roots, plan.retired_ready,
            ),
        )?;
    } else {
        out.line(
            cx,
            format_args!("blaze gc (dry-run): store ~/.blaze/{STORE_DIR}: absent (budget {})", budget_label.as_str()),
        )?;
    }

    let root = Path::new(STORE_ROOT)?;
    let found = forms::list(cx, home.dir(), &root)?;
    for form in found.iter() {
        let would_remove = all_formats || forms::expired(form, now_ns);
        if would_remove {
            summary.other_forms_removed += 1;
            summary.other_forms_bytes = summary.other_forms_bytes.saturating_add(form.bytes);
        }
        let action = if would_remove { "would remove" } else { "kept within grace period" };
        match form.kind {
            forms::FormKind::Legacy => out.line(
                cx,
                format_args!(
                    "blaze gc (dry-run): {action} ~/.blaze/{STORE_ROOT} (format <=4 · {} files · {})",
                    form.files,
                    blaze_report::ui::fmt_bytes(form.bytes),
                ),
            )?,
            forms::FormKind::Folder(name) => out.line(
                cx,
                format_args!(
                    "blaze gc (dry-run): {action} ~/.blaze/{STORE_ROOT}/{} ({} files · {})",
                    name.as_str(),
                    form.files,
                    blaze_report::ui::fmt_bytes(form.bytes),
                ),
            )?,
        }
    }

    let aux = sweep_aux_for_budget_in_home(cx, home.dir(), home_str, now_ns, summary.cap_bytes, probe, true, AuxSweepPlant::None);
    summary.aux_files_removed = aux.files;
    summary.aux_bytes_freed = aux.bytes;
    summary.aux_unread = aux.unread;
    if aux.files > 0 {
        out.line(
            cx,
            format_args!(
                "blaze gc (dry-run): would sweep {} stale run/temp file(s), {}",
                aux.files,
                blaze_report::ui::fmt_bytes(aux.bytes),
            ),
        )?;
    }
    if aux.unread > 0 {
        out.line(
            cx,
            format_args!("blaze gc (dry-run): {} run/temp/cache entr(ies) could not be listed, statted or read, and would be kept unjudged", aux.unread),
        )?;
    }

    Ok(summary)
}

fn format_budget<'f>(cx: &'f Cx, bytes: u64) -> bstd::mem::String<&'f bstd::mem::Frame> {
    let frame = cx.frame();
    if bytes == u64::MAX {
        bstd::mem::format_in!(frame, "unlimited")
    } else {
        bstd::mem::format_in!(frame, "{}", blaze_report::ui::fmt_bytes(bytes))
    }
}

// ---- Auxiliary directory sweeps (`runs`, `test/tmp`, `run/records`, `bins`) ----

/// Runs directory beneath `<HOME>/.blaze`.
const RUNS_DIR: &str = "runs";
/// Test temporary root beneath `<HOME>/.blaze`.
const TEST_TMP_DIR: &str = "test/tmp";
/// Legacy run records / native dylib directory beneath `<HOME>/.blaze`.
const RUN_RECORDS_DIR: &str = "run/records";
/// Native unit work root (`<cmd>/{pkg,out,deps,facts,jobs}/...`) beneath `<HOME>/.blaze`.
const NATIVE_WORK_DIR: &str = blaze_paths::home::names::NATIVE_WORK;
/// Build-script emitted file cache beneath `<HOME>/.blaze`.
const BUILD_SCRIPT_FILES_DIR: &str = "build-script/files";
/// Immutable on-disk ELF inode records beneath `<HOME>/.blaze` (swept independently of
/// `build-script/records` so individual records expire past `CACHE_EXPIRY_NS` and evict LRU).
const ELF_INODE_RECORDS_DIR: &str = "build-script/records/elf-inodes-v1";
/// Fetched dependency source records beneath `<HOME>/.blaze`.
const SOURCES_DIR: &str = blaze_paths::home::names::SOURCES;
/// Compiled proc-macro module cache beneath `<HOME>/.blaze`.
const PROC_MACRO_COMPILED_DIR: &str = "proc-macro/compiled";
/// Proc-macro expansion record cache beneath `<HOME>/.blaze`.
const PROC_MACRO_EXPANSIONS_DIR: &str = "proc-macro/expansions";
/// Immutable CAS Blaze binary snapshot shelf beneath `<HOME>/.blaze`.
const BINS_DIR: &str = blaze_paths::home::names::BINS;
/// Retired legacy directories beneath `<HOME>/.blaze` that this blaze never reads or writes
/// (layout.rs `Scope::All` retired rows; store.rs `OLD_HOME`).
const LEGACY_RETIRED_DIRS: [&str; 3] = ["shared", "own", "daemon"];
/// Scratch temporary directory root (`~/.blaze/t/`) holding `bd-*` / `*-<pid>-*` scratch dirs.
const SCRATCH_TMP_DIR: &str = "t";
/// Toolchain shelf root beneath `<HOME>/.blaze`.
const TOOLCHAIN_DIR: &str = blaze_paths::home::names::TOOLCHAIN;
/// Remaining rebuildable cache directories (never touching `modules/` bootstrap dirs) expired at
/// [`CACHE_EXPIRY_NS`] (`ROOT_LIFE_NS` = 14 days, matching store root lifetime).
const CACHE_EXPIRY_DIRS: [&str; 4] = [
    "build-script/compiled",
    "build-script/records",
    BUILD_SCRIPT_FILES_DIR,
    blaze_paths::home::names::SDK_ANSWERS,
];
/// Tightened size caps for auxiliary directories under `<HOME>/.blaze/` so total disk footprint
/// stays bounded. When a directory exceeds its cap, oldest-mtime entries evict down to 75%.
pub(crate) const BUILD_SCRIPT_FILES_MAX_BYTES: u64 = 4 << 30;
pub(crate) const NATIVE_WORK_MAX_BYTES: u64 = 2 << 30;
pub(crate) const RUN_RECORDS_MAX_BYTES: u64 = 2 << 30;
pub(crate) const SOURCES_MAX_BYTES: u64 = 2 << 30;
pub(crate) const PROC_MACRO_MAX_BYTES: u64 = 1 << 30;
pub(crate) const ELF_INODE_RECORDS_MAX_BYTES: u64 = 16 << 20;
/// Stale age threshold (24 hours) for non-PID scratch directories under `~/.blaze/t/`.
pub(crate) const SCRATCH_STALE_NS: u64 = 24 * 3600 * 1_000_000_000;
/// Low-watermark percentage (75%) after an auxiliary LRU sweep (matches store GC watermarks).
const AUX_LOW_WATERMARK_PCT: u64 = 75;
/// Total directory entries visited across one auxiliary size-budget scan (rule 18).
const AUX_BUDGET_VISIT_MOST: usize = 65_536;
/// Maximum file/directory removal operations performed across one auxiliary GC pass (rule 18:
/// shared cap prevents nested-loop multiplication across directory trees).
pub(crate) const AUX_OPS_MOST: usize = 16_384;

/// Size-budget caps (in bytes; `0` = age-only) for the three largest auxiliary directories.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct AuxCaps {
    pub(crate) build_script_files: u64,
    pub(crate) native_work: u64,
    pub(crate) run_records: u64,
}

impl AuxCaps {
    pub(crate) const DEFAULT: AuxCaps = AuxCaps {
        build_script_files: BUILD_SCRIPT_FILES_MAX_BYTES,
        native_work: NATIVE_WORK_MAX_BYTES,
        run_records: RUN_RECORDS_MAX_BYTES,
    };

    /// Age-only auxiliary caps (`0` = no byte-budget eviction) used when `BLAZE_STORE_MAX_GB=0` /
    /// `--max-gb 0` sets an unlimited store budget.
    pub(crate) const UNBOUNDED: AuxCaps = AuxCaps {
        build_script_files: 0,
        native_work: 0,
        run_records: 0,
    };
}

/// Bounded budgets for one auxiliary GC sweep (rule 18: bounded progress).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct AuxLimits {
    pub(crate) caps: AuxCaps,
    /// Shared maximum removal/tree-expansion operations across the entire auxiliary sweep.
    pub(crate) max_ops: usize,
    /// Maximum directory entries visited during byte-budget scans per capped directory.
    pub(crate) max_visits: usize,
}

impl AuxLimits {
    pub(crate) const DEFAULT: AuxLimits = AuxLimits {
        caps: AuxCaps::DEFAULT,
        max_ops: AUX_OPS_MOST,
        max_visits: AUX_BUDGET_VISIT_MOST,
    };
}

/// Target low-watermark byte budget (75% of `cap`) for auxiliary LRU eviction.
const fn aux_low_watermark(cap: u64) -> u64 {
    (cap / 100)
        .saturating_mul(AUX_LOW_WATERMARK_PCT)
        .saturating_add(((cap % 100).saturating_mul(AUX_LOW_WATERMARK_PCT)) / 100)
}
/// Maximum bytes read when verifying the active `PINNED` toolchain manifest (typically ~64 KiB).
const TOOLCHAIN_MANIFEST_MOST: u64 = 8 << 20;
/// Expiry window for cache directories and superseded toolchain packs (14 days = `ROOT_LIFE_NS`).
pub(crate) const CACHE_EXPIRY_NS: u64 = blaze_cas::plain::ROOT_LIFE_NS;

/// Maximum entries inspected per auxiliary directory in one GC pass (rule 18).
const AUX_SWEEP_MOST: usize = 4096;
/// Maximum depth when removing an orphaned temp directory iteratively (rule 18).
const TREE_DEPTH_MOST: usize = 32;
/// Maximum bytes read from a `.meta` file when checking its PID.
const META_READ_MOST: u64 = 64 << 10;
/// Grace period for dead-PID telemetry rings while a live viewer holds `viewer.lock` (4x viewer's
/// 15s `collect_after`).
pub(crate) const VIEWER_DEAD_GRACE_NS: u64 = 60 * 1_000_000_000;
/// Fallback age threshold for `.telem` / temp dirs whose `.meta` or PID is missing/unparseable.
pub(crate) const ORPHAN_GRACE_NS: u64 = 3600 * 1_000_000_000;
/// Maximum historical `.build.json` summaries retained in `v2/runs/` (matches viewer's `builds_most`).
const BUILDS_KEEP_MOST: usize = 64;
/// Maximum age for `.build.json` summaries and unreferenced `v2/run/records/` files (7 days).
pub(crate) const AUX_EXPIRY_NS: u64 = 7 * 86_400 * 1_000_000_000;

/// Process liveness state reported by [`PidProbe`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PidState {
    Alive,
    Dead,
    Unknown,
}

/// Process liveness seam (rule 78) so auxiliary GC sweeps run deterministically under `SimWorld`.
pub(crate) trait PidProbe {
    fn probe(&self, pid: u32) -> PidState;
}

/// Native Unix PID probe via `kill(pid, 0)` (safe, allocation-free).
pub(crate) struct OsPidProbe;

impl PidProbe for OsPidProbe {
    fn probe(&self, pid: u32) -> PidState {
        #[cfg(unix)]
        {
            let Ok(pid_i32) = i32::try_from(pid) else {
                return PidState::Unknown;
            };
            if pid_i32 <= 0 {
                return PidState::Dead;
            }
            match blaze_sys::posix::signal::kill(pid_i32, 0) {
                Ok(()) | Err(blaze_sys::Errno::Perm) => PidState::Alive,
                Err(blaze_sys::Errno::Srch) => PidState::Dead,
                Err(_) => PidState::Unknown,
            }
        }
        #[cfg(windows)]
        {
            match blaze_sys::windows::threading::is_process_alive(pid) {
                Ok(true) => PidState::Alive,
                Ok(false) => PidState::Dead,
                Err(_) => PidState::Unknown,
            }
        }
        #[cfg(not(any(unix, windows)))]
        {
            let _ = pid;
            PidState::Unknown
        }
    }
}

/// Planted bug controls for auxiliary GC DST tests (rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum AuxSweepPlant {
    None,
    /// Planted bug: treats `PidState::Alive` as `Dead`, proving the test oracle catches live-run
    /// deletion.
    #[cfg(test)]
    IgnorePidAlive,
    /// Planted bug: ignores the active `PINNED` toolchain pack set, proving the test oracle
    /// catches active-pack deletion.
    #[cfg(test)]
    IgnoreActiveToolchain,
    /// Planted bug: ignores live session leases under `store/locks/`, proving the test oracle
    /// catches active/recently-written record unlinking while a live process runs.
    #[cfg(test)]
    IgnoreSessionLease,
}

/// Counts from an auxiliary directory sweep.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct AuxSummary {
    pub(crate) files: u32,
    pub(crate) bytes: u64,
    /// Entries the sweep could not list, stat, read or remove: kept, never judged as old or
    /// dead from a failed read, and counted so the run says so (`blaze gc`'s output) instead of
    /// passing over them quietly (rule 3).
    pub(crate) unread: u32,
}

impl AuxSummary {
    /// One entry the sweep could not list, stat, read or remove (see `unread`).
    fn unread_one(&mut self) {
        self.unread = self.unread.saturating_add(1);
    }
}

/// Pure parser for `pid=<u32>` inside a run's `.meta` file (`viewer/pump.rs` format).
pub(crate) fn parse_meta_pid(bytes: &[u8]) -> Option<u32> {
    let text = core::str::from_utf8(bytes).ok()?;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("pid=") {
            let pid = rest.trim().parse::<u32>().ok()?;
            return (pid > 0).then_some(pid);
        }
    }
    None
}

/// Pure parser for leading `<pid>-...` directory names under `v2/test/tmp/` and `v2/native-work/`.
pub(crate) fn parse_pid_prefix(name: &str) -> Option<u32> {
    let (head, _) = name.split_once('-')?;
    let pid = head.parse::<u32>().ok()?;
    (pid > 0).then_some(pid)
}

/// Pure parser for a process ID embedded in a `v2/native-work/` entry name:
/// - `<64-hex>-<pid>-<seq>` or `<64-hex>-<pid>-<seq>.lock` (native unit run folders/locks,
///   `blaze-proc-macro/src/native_unit.rs`);
/// - `<pid>-<rest>` (PID-prefixed temp directories).
/// Returns `None` for legacy key-only names without a PID (e.g. `oldkey`).
pub(crate) fn parse_native_work_pid(name: &str) -> Option<u32> {
    let stem = name.strip_suffix(".lock").unwrap_or(name);
    if let Some(prefix) = stem.get(..64)
        && stem.as_bytes().get(64) == Some(&b'-')
        && blaze_hex::decode_lower_array::<32>(prefix.as_bytes()).is_ok()
        && let Some(rest) = stem.get(65..)
        && let Some((pid_str, seq_str)) = rest.split_once('-')
        && seq_str.parse::<u64>().is_ok()
    {
        let pid = pid_str.parse::<u32>().ok()?;
        return (pid > 0).then_some(pid);
    }
    parse_pid_prefix(stem)
}

/// Pure parser for a process ID embedded in a `~/.blaze/t/` scratch entry name:
/// - `<64-hex>-<pid>-<seq>[.lock]` or `<pid>-<rest>` (same as [`parse_native_work_pid`]);
/// - `<prefix>-<pid>-<suffix>[.lock]` (e.g. `bd-4242-0`, `work-4242-tmp`).
pub(crate) fn parse_scratch_pid(name: &str) -> Option<u32> {
    if let Some(pid) = parse_native_work_pid(name) {
        return Some(pid);
    }
    let stem = name.strip_suffix(".lock").unwrap_or(name);
    let (head, _tail) = stem.rsplit_once('-')?;
    if let Some((_, pid_str)) = head.rsplit_once('-')
        && let Ok(pid) = pid_str.parse::<u32>()
        && pid > 0
    {
        return Some(pid);
    }
    if let Some((_, rest)) = stem.split_once('-')
        && let Some((pid_str, _)) = rest.split_once('-')
        && let Ok(pid) = pid_str.parse::<u32>()
        && pid > 0
    {
        return Some(pid);
    }
    None
}

fn effective_pid_state(pid_state: Option<PidState>, plant: AuxSweepPlant) -> Option<PidState> {
    match (pid_state, plant) {
        #[cfg(test)]
        (Some(PidState::Alive), AuxSweepPlant::IgnorePidAlive) => Some(PidState::Dead),
        (state, _) => state,
    }
}

/// Sans-IO decision for whether a run's `.telem`/`.meta` pair should be swept.
pub(crate) fn should_sweep_run(
    pid_state: Option<PidState>,
    viewer_active: bool,
    mtime_ns: u64,
    now_ns: u64,
    plant: AuxSweepPlant,
) -> bool {
    let age_ns = now_ns.saturating_sub(mtime_ns);
    match effective_pid_state(pid_state, plant) {
        Some(PidState::Alive) => false,
        Some(PidState::Dead) => !viewer_active || age_ns >= VIEWER_DEAD_GRACE_NS,
        Some(PidState::Unknown) | None => age_ns >= ORPHAN_GRACE_NS,
    }
}

/// Probes whether a live telemetry viewer currently holds `LOCK_SH` on `<HOME>/.blaze/runs/viewer.lock`.
/// Fast path: 1 `stat` syscall returning `false` when `viewer.lock` does not exist (never creates it).
pub(crate) fn viewer_lock_is_held(cx: &Cx, blaze_dir: &Dir<ReadWrite>) -> bool {
    let frame = cx.frame();
    let rel_str = bstd::mem::format_in!(frame, "{RUNS_DIR}/{}", blaze_launch::telemetry::VIEWER_LOCK_LEAF);
    let Ok(rel) = Path::new(rel_str.as_str()) else {
        return false;
    };
    match blaze_dir.stat(cx, &rel) {
        Ok(None) => return false,
        Ok(Some(_)) => {}
        Err(_) => return true,
    }
    let Ok(runs_root) = Path::new(RUNS_DIR) else {
        return true;
    };
    let driver = blaze_dir.lend(&runs_root);
    let lock_path = bstd::mem::format_in!(frame, "{}/{}", driver.dir().as_str(), blaze_launch::telemetry::VIEWER_LOCK_LEAF);
    let Some(file) = FileName::new(lock_path.as_str()) else {
        return true;
    };
    match ExclusiveLock::try_acquire(driver, file) {
        Ok(Some(lock)) => {
            drop(lock);
            false
        }
        Ok(None) | Err(_) => true,
    }
}

#[inline]
fn take_op(ops_budget: &mut usize) -> bool {
    if *ops_budget == 0 {
        return false;
    }
    *ops_budget -= 1;
    true
}

/// Shared bounded state for one auxiliary GC sweep (rule 18: one shared `ops_budget` prevents
/// nested directory loops from multiplying work).
struct AuxSweepCtx {
    now_ns: u64,
    limits: AuxLimits,
    sources_cap: u64,
    proc_macro_cap: u64,
    /// Effective mtime protection cutoff from active session leases under `store/locks/`
    /// (`min(oldest_active_session_opened_ns, now_ns - ACTIVE_SESSION_GRACE_NS)`). Entries
    /// modified at or after this cutoff are NEVER unlinked by LRU eviction or expiry sweeps.
    active_pin_since_ns: Option<u64>,
    dry_run: bool,
    plant: AuxSweepPlant,
    ops_budget: usize,
    summary: AuxSummary,
}

impl AuxSweepCtx {
    fn new(
        now_ns: u64,
        limits: AuxLimits,
        sources_cap: u64,
        proc_macro_cap: u64,
        active_pin_since_ns: Option<u64>,
        dry_run: bool,
        plant: AuxSweepPlant,
    ) -> Self {
        Self {
            now_ns,
            limits,
            sources_cap,
            proc_macro_cap,
            active_pin_since_ns,
            dry_run,
            plant,
            ops_budget: limits.max_ops,
            summary: AuxSummary::default(),
        }
    }

    #[inline]
    fn is_mtime_pinned(&self, mtime_ns: u64) -> bool {
        #[cfg(test)]
        if self.plant == AuxSweepPlant::IgnoreSessionLease {
            return false;
        }
        self.active_pin_since_ns.is_some_and(|pin| mtime_ns >= pin)
    }

    #[inline]
    fn exhausted(&self) -> bool {
        self.ops_budget == 0
    }

    fn remove_file(&mut self, cx: &Cx, blaze_dir: &Dir<ReadWrite>, path: &Path, len: u64) {
        self.remove_by(len, || blaze_dir.remove(cx, path, bstd::fs::Durable::No).is_ok());
    }

    /// One removal of `len` bytes by `remove` (whether it removed), charged to the op budget:
    /// counted as freed, or as unread when it failed. A dry run removes nothing and counts it.
    fn remove_by(&mut self, len: u64, remove: impl FnOnce() -> bool) {
        if !take_op(&mut self.ops_budget) {
            return;
        }
        if self.dry_run || remove() {
            self.summary.files = self.summary.files.saturating_add(1);
            self.summary.bytes = self.summary.bytes.saturating_add(len);
        } else {
            self.summary.unread_one();
        }
    }

    /// `path`'s modified stamp; `None` when it is gone or its stat failed, the failure counted
    /// (`AuxSummary::unread`): the caller keeps the entry, never judging it old from a failed read.
    fn modified_ns(&mut self, cx: &Cx, blaze_dir: &Dir<ReadWrite>, path: &Path) -> Option<u64> {
        match blaze_dir.stat(cx, path) {
            Ok(stat) => stat.map(|stat| stat.stamp.modified_ns),
            Err(_) => {
                self.summary.unread_one();
                None
            }
        }
    }

    /// Entry `i`'s modified stamp from an already-fetched [`bstd::fs::Entries`] listing
    /// (`getattrlistbulk` on macOS, `fstatat` on Linux, disk inode in `Sim`), avoiding a second
    /// `stat()` syscall per entry. Falls back to [`Self::modified_ns`] only when the listing
    /// reported [`bstd::fs::EntryKind::Unknown`] so unreadable entries are surfaced and counted
    /// in `AuxSummary::unread` rather than treated as epoch `0`.
    fn entry_modified_ns(
        &mut self,
        cx: &Cx,
        blaze_dir: &Dir<ReadWrite>,
        entries: &bstd::fs::Entries,
        i: usize,
        path: &Path,
    ) -> Option<u64> {
        use bstd::fs::EntryKind;
        let look = entries.look(i);
        match look.kind {
            EntryKind::File | EntryKind::Dir | EntryKind::Link | EntryKind::Other => Some(look.modified_ns),
            EntryKind::Gone => None,
            EntryKind::Unknown => self.modified_ns(cx, blaze_dir, path),
        }
    }

    fn remove_tree(&mut self, cx: &Cx, blaze_dir: &Dir<ReadWrite>, path: &Path) -> AuxSummary {
        let gone = remove_tree_budgeted(cx, blaze_dir, path, self.dry_run, &mut self.ops_budget);
        self.summary.files = self.summary.files.saturating_add(gone.files);
        self.summary.bytes = self.summary.bytes.saturating_add(gone.bytes);
        self.summary.unread = self.summary.unread.saturating_add(gone.unread);
        gone
    }
}

/// Best-effort bounded iterative removal of a directory tree beneath `root` (handles files,
/// symlinks, and special nodes like sockets/FIFOs left by sandboxed tests in `$TMPDIR`).
pub(crate) fn remove_tree_best_effort(cx: &Cx, root: &Dir<ReadWrite>, path: &Path) -> AuxSummary {
    let mut ops_budget = AUX_SWEEP_MOST;
    remove_tree_budgeted(cx, root, path, false, &mut ops_budget)
}

fn remove_tree_budgeted(cx: &Cx, root: &Dir<ReadWrite>, start: &Path, dry_run: bool, ops_budget: &mut usize) -> AuxSummary {
    use bstd::fs::{Durable, EntryKind};
    let mut summary = AuxSummary::default();
    if *ops_budget == 0 {
        return summary;
    }
    let frame = cx.frame();
    let mut stack: blaze_own::Vec<(bstd::mem::String<&bstd::mem::Frame>, bool, usize), &bstd::mem::Frame> = blaze_own::Vec::new_in(frame);
    stack.push((bstd::mem::format_in!(frame, "{}", start.as_str()), false, 0));
    while let Some((dir_str, expanded, depth)) = stack.pop() {
        let Ok(dir_path) = Path::new(dir_str.as_str()) else {
            summary.unread_one();
            continue;
        };
        if expanded {
            if !dry_run {
                // Harmless: a folder still holding entries (the op budget ran out, or one was
                // not removed, already counted in `unread`) stays for the next gc; its
                // children were each counted, so nothing is passed over unsaid.
                let _ = root.remove_dir(cx, &dir_path, Durable::No);
            }
            continue;
        }
        if !take_op(ops_budget) {
            continue;
        }
        stack.push((dir_str, true, depth));
        let entries = match root.entries(cx, &dir_path) {
            Ok(Some(entries)) => entries,
            // Gone since it was listed: nothing of it to remove.
            Ok(None) => continue,
            Err(_) => {
                summary.unread_one();
                continue;
            }
        };
        for i in 0..entries.len() {
            if *ops_budget == 0 {
                break;
            }
            let Ok(child) = entries.path(i) else {
                summary.unread_one();
                continue;
            };
            match entries.kind(i) {
                EntryKind::Dir => {
                    if depth < TREE_DEPTH_MOST {
                        stack.push((bstd::mem::format_in!(frame, "{}", child.as_str()), false, depth + 1));
                    }
                }
                EntryKind::File | EntryKind::Link | EntryKind::Other | EntryKind::Unknown => {
                    if !take_op(ops_budget) {
                        break;
                    }
                    let len = entries.len_of(i);
                    if dry_run || root.remove(cx, &child, Durable::No).is_ok() {
                        summary.files = summary.files.saturating_add(1);
                        summary.bytes = summary.bytes.saturating_add(len);
                    } else {
                        summary.unread_one();
                    }
                }
                EntryKind::Gone => {}
            }
        }
    }
    summary
}

/// One candidate entry considered by an auxiliary directory's size-budget LRU sweep.
struct AuxEntry {
    mtime_ns: u64,
    bytes: u64,
    is_dir: bool,
    path: Path,
}

/// Bounded iterative byte-size measurement for a directory tree beneath `root`, charging a shared
/// `visit_budget` so one GC pass never performs unbounded directory traversal (rule 18).
/// Returns `None` if `visit_budget` ran out mid-tree so callers never enqueue undercounted
/// `0`-byte placeholders into LRU eviction.
fn measure_tree_bytes(cx: &Cx, root: &Dir<ReadWrite>, start: &Path, visit_budget: &mut usize) -> Option<u64> {
    use bstd::fs::EntryKind;
    if *visit_budget == 0 {
        return None;
    }
    let frame = cx.frame();
    let mut stack: blaze_own::Vec<(bstd::mem::String<&bstd::mem::Frame>, usize), &bstd::mem::Frame> = blaze_own::Vec::new_in(frame);
    stack.push((bstd::mem::format_in!(frame, "{}", start.as_str()), 0));
    let mut total = 0u64;
    while let Some((dir_str, depth)) = stack.pop() {
        if *visit_budget == 0 {
            return None;
        }
        *visit_budget -= 1;
        let Ok(dir_path) = Path::new(dir_str.as_str()) else {
            continue;
        };
        let Ok(Some(entries)) = root.entries(cx, &dir_path) else {
            continue;
        };
        for i in 0..entries.len() {
            if *visit_budget == 0 {
                return None;
            }
            match entries.kind(i) {
                EntryKind::Dir => {
                    if depth < TREE_DEPTH_MOST
                        && let Ok(child) = entries.path(i)
                    {
                        stack.push((bstd::mem::format_in!(frame, "{}", child.as_str()), depth + 1));
                    }
                }
                EntryKind::File | EntryKind::Link | EntryKind::Other | EntryKind::Unknown => {
                    *visit_budget -= 1;
                    total = total.saturating_add(entries.len_of(i));
                }
                EntryKind::Gone => {}
            }
        }
    }
    Some(total)
}

/// Evicts oldest-mtime entries from `entries` when `total_bytes > cap_bytes`, reclaiming down to
/// the 75% low watermark (`aux_low_watermark(cap_bytes)`). Deterministic tie-breaking by path.
fn evict_aux_lru(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    entries: &mut blaze_own::Vec<AuxEntry, &bstd::mem::Frame>,
    mut total_bytes: u64,
    cap_bytes: u64,
    ctx: &mut AuxSweepCtx,
) {
    if cap_bytes == 0 || total_bytes <= cap_bytes || ctx.exhausted() {
        return;
    }
    let target = aux_low_watermark(cap_bytes);
    entries.sort_by(|a, b| a.mtime_ns.cmp(&b.mtime_ns).then_with(|| a.path.as_str().cmp(b.path.as_str())));
    for entry in entries.iter() {
        if total_bytes <= target || ctx.exhausted() {
            break;
        }
        if ctx.is_mtime_pinned(entry.mtime_ns) {
            continue;
        }
        if entry.is_dir {
            let gone = ctx.remove_tree(cx, blaze_dir, &entry.path);
            total_bytes = total_bytes.saturating_sub(entry.bytes.max(gone.bytes));
        } else {
            ctx.remove_file(cx, blaze_dir, &entry.path, entry.bytes);
            total_bytes = total_bytes.saturating_sub(entry.bytes);
        }
    }
}

/// Sweeps stale files in `v2/runs/`, `v2/test/tmp/`, `v2/run/records/`, `v2/native-work/`,
/// `v2/proc-macro/{compiled,expansions}`, `v2/build-script/{compiled,records,files}`,
/// `v2/sdk-answers/`, and superseded loose packs in `v2/toolchain/`.
pub(crate) fn sweep_aux_with(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    now_ns: u64,
    probe: &impl PidProbe,
    dry_run: bool,
    plant: AuxSweepPlant,
) -> AuxSummary {
    sweep_aux_with_caps(cx, blaze_dir, now_ns, AuxCaps::DEFAULT, probe, dry_run, plant)
}

/// [`sweep_aux_with`] honoring the store's resolved `cap_bytes`: when `cap_bytes == u64::MAX`
/// (unlimited via `BLAZE_STORE_MAX_GB=0`, `BLAZE_STORE_MAX_BYTES=0`, or `--max-gb 0`), auxiliary
/// caches sweep by age only so live `build-script/files` artifacts are never LRU-evicted.
#[allow(dead_code, reason = "called by gc_tests without explicit home_abs")]
pub(crate) fn sweep_aux_for_budget(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    now_ns: u64,
    cap_bytes: u64,
    probe: &impl PidProbe,
    dry_run: bool,
    plant: AuxSweepPlant,
) -> AuxSummary {
    sweep_aux_for_budget_in_home(cx, blaze_dir, None, now_ns, cap_bytes, probe, dry_run, plant)
}

#[expect(clippy::too_many_arguments, reason = "aux sweep entry parameterized by optional host home for bin shelf retention")]
pub(crate) fn sweep_aux_for_budget_in_home(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    home_abs: Option<&str>,
    now_ns: u64,
    cap_bytes: u64,
    probe: &impl PidProbe,
    dry_run: bool,
    plant: AuxSweepPlant,
) -> AuxSummary {
    if cap_bytes == u64::MAX {
        sweep_aux_inner_in_home(
            cx,
            blaze_dir,
            home_abs,
            now_ns,
            AuxLimits { caps: AuxCaps::UNBOUNDED, ..AuxLimits::DEFAULT },
            0,
            0,
            probe,
            dry_run,
            plant,
        )
    } else {
        sweep_aux_inner_in_home(
            cx,
            blaze_dir,
            home_abs,
            now_ns,
            AuxLimits::DEFAULT,
            SOURCES_MAX_BYTES,
            PROC_MACRO_MAX_BYTES,
            probe,
            dry_run,
            plant,
        )
    }
}

/// [`sweep_aux_with`] with explicit size-budget [`AuxCaps`] (parameterized for deterministic tests).
pub(crate) fn sweep_aux_with_caps(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    now_ns: u64,
    caps: AuxCaps,
    probe: &impl PidProbe,
    dry_run: bool,
    plant: AuxSweepPlant,
) -> AuxSummary {
    sweep_aux_with_limits(cx, blaze_dir, now_ns, AuxLimits { caps, ..AuxLimits::DEFAULT }, probe, dry_run, plant)
}

/// [`sweep_aux_with`] with explicit [`AuxLimits`] (size caps + bounded per-sweep work cap).
pub(crate) fn sweep_aux_with_limits(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    now_ns: u64,
    limits: AuxLimits,
    probe: &impl PidProbe,
    dry_run: bool,
    plant: AuxSweepPlant,
) -> AuxSummary {
    sweep_aux_inner(cx, blaze_dir, now_ns, limits, SOURCES_MAX_BYTES, PROC_MACRO_MAX_BYTES, probe, dry_run, plant)
}

#[expect(clippy::too_many_arguments, reason = "internal aux sweep entry parameterized by all directory caps")]
fn sweep_aux_inner(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    now_ns: u64,
    limits: AuxLimits,
    sources_cap: u64,
    proc_macro_cap: u64,
    probe: &impl PidProbe,
    dry_run: bool,
    plant: AuxSweepPlant,
) -> AuxSummary {
    sweep_aux_inner_in_home(cx, blaze_dir, None, now_ns, limits, sources_cap, proc_macro_cap, probe, dry_run, plant)
}

#[expect(clippy::too_many_arguments, reason = "internal aux sweep entry parameterized by all directory caps and optional home")]
fn sweep_aux_inner_in_home(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    home_abs: Option<&str>,
    now_ns: u64,
    limits: AuxLimits,
    sources_cap: u64,
    proc_macro_cap: u64,
    probe: &impl PidProbe,
    dry_run: bool,
    plant: AuxSweepPlant,
) -> AuxSummary {
    let active_pin_since_ns =
        scan_session_leases(cx, blaze_dir, now_ns, None, probe, dry_run).pin_cutoff_ns(now_ns);
    let mut ctx = AuxSweepCtx::new(
        now_ns,
        limits,
        sources_cap,
        proc_macro_cap,
        active_pin_since_ns,
        dry_run,
        plant,
    );
    sweep_runs(cx, blaze_dir, probe, &mut ctx);
    sweep_test_tmp(cx, blaze_dir, probe, &mut ctx);
    sweep_scratch_tmp(cx, blaze_dir, probe, &mut ctx);
    sweep_legacy_dirs(cx, blaze_dir, &mut ctx);
    sweep_run_records(cx, blaze_dir, &mut ctx);
    sweep_native_work(cx, blaze_dir, probe, &mut ctx);
    sweep_expired_dirs_shared_cap(
        cx,
        blaze_dir,
        &[PROC_MACRO_COMPILED_DIR, PROC_MACRO_EXPANSIONS_DIR],
        CACHE_EXPIRY_NS,
        ctx.proc_macro_cap,
        &mut ctx,
    );
    sweep_expired_dirs_shared_cap(cx, blaze_dir, &[SOURCES_DIR], CACHE_EXPIRY_NS, ctx.sources_cap, &mut ctx);
    sweep_expired_dirs_shared_cap(
        cx,
        blaze_dir,
        &[ELF_INODE_RECORDS_DIR],
        CACHE_EXPIRY_NS,
        ELF_INODE_RECORDS_MAX_BYTES,
        &mut ctx,
    );
    for dir in CACHE_EXPIRY_DIRS {
        if ctx.exhausted() {
            break;
        }
        let cap = if dir == BUILD_SCRIPT_FILES_DIR { limits.caps.build_script_files } else { 0 };
        sweep_expired_dirs_shared_cap(cx, blaze_dir, &[dir], CACHE_EXPIRY_NS, cap, &mut ctx);
    }
    sweep_toolchain_packs_ctx(cx, blaze_dir, blaze_toolchain::PINNED, &mut ctx);
    sweep_bin_shelf(cx, blaze_dir, home_abs, &mut ctx);
    ctx.summary
}

/// Sweeps evicted CAS binary snapshots under `<HOME>/.blaze/bins/`, ALWAYS preserving `current`,
/// `previous`, and the `DEFAULT_KEEP_RECENT` (5) most recent snapshots as GC roots so rollback
/// targets are never evicted (`bin_shelf::list_retained_hashes`).
fn sweep_bin_shelf(cx: &Cx, blaze_dir: &Dir<ReadWrite>, home_abs: Option<&str>, ctx: &mut AuxSweepCtx) {
    use bstd::fs::EntryKind;
    if ctx.exhausted() {
        return;
    }
    let Ok(bins_root) = Path::new(BINS_DIR) else {
        return;
    };
    let Ok(Some(entries)) = blaze_dir.entries(cx, &bins_root) else {
        return;
    };
    let limit = entries.len().min(AUX_SWEEP_MOST.min(ctx.limits.max_visits));
    if !cx.is_simulated()
        && let Some(home_str) = home_abs
    {
        let retained = match crate::bin_shelf::list_retained_hashes(
            std::path::Path::new(home_str),
            crate::bin_shelf::DEFAULT_KEEP_RECENT,
            cx.frame().arena().alloc(),
        ) {
            Ok(list) => list,
            Err(_) => {
                ctx.summary.unread_one();
                return;
            }
        };
        for i in 0..limit {
            if ctx.exhausted() {
                break;
            }
            if entries.kind(i) != EntryKind::Dir {
                continue;
            }
            let name = entries.name(i);
            if !crate::bin_shelf::is_snapshot_hash_name(name) {
                continue;
            }
            if retained.binary_search_by(|h| h.as_str().cmp(name)).is_ok() {
                continue;
            }
            let Ok(path) = entries.path(i) else {
                continue;
            };
            let _ = ctx.remove_tree(cx, blaze_dir, &path);
        }
        return;
    }

    // Simulated world fallback (no host symlink path): keep newest `DEFAULT_KEEP_RECENT` 16-hex dirs.
    let frame = cx.frame();
    let mut snapshots: blaze_own::Vec<(u64, &str, Path), &bstd::mem::Frame> = blaze_own::Vec::new_in(frame);
    for i in 0..limit {
        if entries.kind(i) != EntryKind::Dir {
            continue;
        }
        let name = entries.name(i);
        if !crate::bin_shelf::is_snapshot_hash_name(name) {
            continue;
        }
        let Ok(path) = entries.path(i) else {
            continue;
        };
        let Some(mtime_ns) = ctx.entry_modified_ns(cx, blaze_dir, &entries, i, &path) else {
            continue;
        };
        snapshots.push((mtime_ns, name, path));
    }
    snapshots.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(a.1)));
    for (_, _, path) in snapshots.into_iter().skip(crate::bin_shelf::DEFAULT_KEEP_RECENT) {
        if ctx.exhausted() {
            break;
        }
        let _ = ctx.remove_tree(cx, blaze_dir, &path);
    }
}

/// The `v2/runs/` sweep over the real folder: the thin driver of [`sweep_runs_in`], its whole
/// decision core (rule 14; the DST `gc::tests::runs_dst` drives the same core over a model home).
fn sweep_runs(cx: &Cx, blaze_dir: &Dir<ReadWrite>, probe: &impl PidProbe, ctx: &mut AuxSweepCtx) {
    let viewer_active = viewer_lock_is_held(cx, blaze_dir);
    let folder = RunsOnDisk {
        cx,
        blaze_dir,
        meta_buf: core::cell::RefCell::new(bstd::mem::Bytes::new_in(cx.frame(), "gc run meta read")),
        listed: core::cell::RefCell::new(None),
    };
    sweep_runs_in(cx.frame(), &folder, probe, viewer_active, ctx, blaze_own::planted::NoPlant);
}

/// What one read of a `v2/runs/` entry answered, as the sweep's core takes it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Seen<T> {
    Got(T),
    /// Not there (removed since it was listed): nothing of it to judge.
    Gone,
    /// The read failed: the entry is kept and counted (`AuxSummary::unread`), never judged from
    /// a default (rule 3).
    Failed,
}

impl<T> Seen<T> {
    fn map<U>(self, f: impl FnOnce(T) -> U) -> Seen<U> {
        match self {
            Seen::Got(value) => Seen::Got(f(value)),
            Seen::Gone => Seen::Gone,
            Seen::Failed => Seen::Failed,
        }
    }
}

/// A `v2/runs/` file's stat as the sweep's core reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Stamp {
    pub(crate) modified_ns: u64,
    pub(crate) len: u64,
}

/// One file of the `v2/runs/` listing.
pub(crate) struct RunsFile<'f> {
    pub(crate) name: bstd::mem::String<&'f bstd::mem::Frame>,
    pub(crate) len: u64,
}

/// What the `v2/runs/` sweep asks of its folder, by leaf name: the seam its core
/// ([`sweep_runs_in`]) is written over, the real folder ([`RunsOnDisk`]) one side and the DST's
/// model home the other.
pub(crate) trait RunsFolder {
    /// The folder's files; `Gone` when the folder is not there.
    fn files<'f>(&self, frame: &'f bstd::mem::Frame) -> Seen<blaze_own::Vec<RunsFile<'f>, &'f bstd::mem::Frame>>;
    fn stamp(&self, name: &str) -> Seen<Stamp>;
    /// The `pid=` line of the `.meta` `name` (`None`: it has none).
    fn read_pid(&self, name: &str) -> Seen<Option<u32>>;
    /// Removes the file `name`; whether it was removed.
    fn remove(&self, name: &str) -> bool;
}

/// `<HOME>/.blaze/runs/` on the file system.
struct RunsOnDisk<'a> {
    cx: &'a Cx,
    blaze_dir: &'a Dir<ReadWrite>,
    meta_buf: core::cell::RefCell<bstd::mem::Bytes<'a>>,
    listed: core::cell::RefCell<Option<bstd::fs::Entries>>,
}

impl RunsOnDisk<'_> {
    fn path(&self, name: &str) -> Option<Path> {
        let rel = bstd::mem::format_in!(self.cx.frame(), "{RUNS_DIR}/{name}");
        Path::new(rel.as_str()).ok()
    }
}

impl RunsFolder for RunsOnDisk<'_> {
    fn files<'f>(&self, frame: &'f bstd::mem::Frame) -> Seen<blaze_own::Vec<RunsFile<'f>, &'f bstd::mem::Frame>> {
        use bstd::fs::EntryKind;
        let Ok(root) = Path::new(RUNS_DIR) else { return Seen::Failed };
        let entries = match self.blaze_dir.entries(self.cx, &root) {
            Ok(Some(entries)) => entries,
            Ok(None) => return Seen::Gone,
            Err(_) => return Seen::Failed,
        };
        let mut files = blaze_own::Vec::new_in(frame);
        for i in 0..entries.len() {
            if entries.kind(i) == EntryKind::File {
                files.push(RunsFile { name: bstd::mem::format_in!(frame, "{}", entries.name(i)), len: entries.len_of(i) });
            }
        }
        *self.listed.borrow_mut() = Some(entries);
        Seen::Got(files)
    }

    fn stamp(&self, name: &str) -> Seen<Stamp> {
        use bstd::fs::EntryKind;
        if let Some(entries) = self.listed.borrow().as_ref()
            && let Some(i) = entries.find(name)
        {
            let look = entries.look(i);
            match look.kind {
                EntryKind::File | EntryKind::Dir | EntryKind::Link | EntryKind::Other => {
                    return Seen::Got(Stamp { modified_ns: look.modified_ns, len: look.len });
                }
                EntryKind::Gone => return Seen::Gone,
                EntryKind::Unknown => {}
            }
        }
        let Some(path) = self.path(name) else { return Seen::Failed };
        match self.blaze_dir.stat(self.cx, &path) {
            Ok(Some(stat)) => Seen::Got(Stamp { modified_ns: stat.stamp.modified_ns, len: stat.len }),
            Ok(None) => Seen::Gone,
            Err(_) => Seen::Failed,
        }
    }

    fn read_pid(&self, name: &str) -> Seen<Option<u32>> {
        let Some(path) = self.path(name) else { return Seen::Failed };
        let mut buf = self.meta_buf.borrow_mut();
        buf.clear();
        match self.blaze_dir.read_all(self.cx, &path, &mut buf) {
            Ok(_) => Seen::Got(parse_meta_pid(buf.as_slice())),
            Err(_) => Seen::Failed,
        }
    }

    fn remove(&self, name: &str) -> bool {
        self.path(name).is_some_and(|path| self.blaze_dir.remove(self.cx, &path, bstd::fs::Durable::No).is_ok())
    }
}

/// The bugs the `v2/runs/` DST plants in [`sweep_runs_in`] (blaze_own::planted, D165), each
/// one line of the core restored to what it was before c9159d8762 or broken by hand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum RunsPlant {
    None,
    /// [`runs_stamp`]: a failed stat is judged as modified at 0 (the old `map_or(0, ..)`), so the
    /// entry looks ancient.
    FailedStatIsEpoch,
    /// [`runs_should_sweep`]: an owner that is not known alive (no `pid=`, an unknown probe) is
    /// judged dead.
    UnknownOwnerIsDead,
    /// [`runs_unread`]: an entry kept for a failed read is not counted.
    UnreadNotCounted,
}

impl blaze_own::planted::Plants for RunsPlant {}

/// One entry kept for a failed read, counted.
fn runs_unread(ctx: &mut AuxSweepCtx, plant: impl blaze_own::planted::Planted<RunsPlant>) {
    if !plant.has(RunsPlant::UnreadNotCounted) {
        ctx.summary.unread_one();
    }
}

/// The modified stamp an entry is judged by; `None` when it is gone or its stat failed (counted).
fn runs_stamp(ctx: &mut AuxSweepCtx, seen: Seen<u64>, plant: impl blaze_own::planted::Planted<RunsPlant>) -> Option<u64> {
    match seen {
        Seen::Got(modified_ns) => Some(modified_ns),
        Seen::Gone => None,
        Seen::Failed if plant.has(RunsPlant::FailedStatIsEpoch) => Some(0),
        Seen::Failed => {
            runs_unread(ctx, plant);
            None
        }
    }
}

fn runs_should_sweep(pid_state: Option<PidState>, viewer_active: bool, mtime_ns: u64, ctx: &AuxSweepCtx, plant: impl blaze_own::planted::Planted<RunsPlant>) -> bool {
    let pid_state = if plant.has(RunsPlant::UnknownOwnerIsDead) && pid_state != Some(PidState::Alive) { Some(PidState::Dead) } else { pid_state };
    should_sweep_run(pid_state, viewer_active, mtime_ns, ctx.now_ns, ctx.plant)
}

/// The `v2/runs/` sweep's decision core over `folder` (rule 14): sweeps dead or orphaned
/// `.telem`/`.meta` pairs and orphaned `.meta`s by [`should_sweep_run`], and keeps the newest
/// [`BUILDS_KEEP_MOST`] `.build.json` summaries within [`AUX_EXPIRY_NS`] (a live run's never
/// judged). An entry a list, stat or read of which fails is kept and counted
/// (`AuxSummary::unread`), never judged old (a stamp of 0) or unowned from the failure; the
/// reads of one entry stop at its first failure, so each failure is counted once.
fn sweep_runs_in(
    frame: &bstd::mem::Frame,
    folder: &impl RunsFolder,
    probe: &impl PidProbe,
    viewer_active: bool,
    ctx: &mut AuxSweepCtx,
    plant: impl blaze_own::planted::Planted<RunsPlant>,
) {
    if ctx.exhausted() {
        return;
    }
    let files = match folder.files(frame) {
        Seen::Got(files) => files,
        Seen::Gone => return,
        Seen::Failed => {
            runs_unread(ctx, plant);
            return;
        }
    };
    let limit = files.len().min(AUX_SWEEP_MOST.min(ctx.limits.max_visits));
    let files = &files[..limit];
    let mut builds: blaze_own::Vec<(u64, &str, u64), &bstd::mem::Frame> = blaze_own::Vec::new_in(frame);
    let mut alive_stems: blaze_own::Vec<&str, &bstd::mem::Frame> = blaze_own::Vec::new_in(frame);
    let mut telem_stems: blaze_own::Vec<&str, &bstd::mem::Frame> = blaze_own::Vec::new_in(frame);

    // Pass 1: sweep dead/orphaned `.telem` + `.meta` pairs and record alive stems.
    for file in files {
        if ctx.exhausted() {
            return;
        }
        let name = file.name.as_str();
        if name == blaze_launch::telemetry::VIEWER_LOCK_LEAF || name.ends_with(".bstd-new") {
            continue;
        }
        let Some(stem) = name.strip_suffix(".telem") else {
            continue;
        };
        telem_stems.push(stem);
        // A ring whose stamp or `.meta` cannot be read is kept and counted: a failed read is
        // never taken as an old stamp (0) or an unknown owner, which would sweep a live run's ring.
        let Some(telem_mtime) = runs_stamp(ctx, folder.stamp(name).map(|stamp| stamp.modified_ns), plant) else {
            continue;
        };
        let meta_name = bstd::mem::format_in!(frame, "{stem}.meta");
        let meta = match folder.stamp(meta_name.as_str()) {
            Seen::Got(stamp) => Some(stamp),
            Seen::Gone => None,
            Seen::Failed => {
                runs_unread(ctx, plant);
                continue;
            }
        };
        let (meta, pid) = match meta {
            Some(stamp) if stamp.len <= META_READ_MOST => match folder.read_pid(meta_name.as_str()) {
                Seen::Got(pid) => (Some(stamp), pid),
                // Gone between its stat and its read: the ring alone is judged.
                Seen::Gone => (None, None),
                Seen::Failed => {
                    runs_unread(ctx, plant);
                    continue;
                }
            },
            // Larger than a `.meta` is written: its owner is not known, by its size, not a failure.
            meta => (meta, None),
        };
        let pid_state = pid.map(|p| probe.probe(p));
        let mtime_ns = meta.map_or(telem_mtime, |stamp| telem_mtime.max(stamp.modified_ns));
        if runs_should_sweep(pid_state, viewer_active, mtime_ns, ctx, plant) {
            ctx.remove_by(file.len, || folder.remove(name));
            if let Some(stamp) = meta {
                ctx.remove_by(stamp.len, || folder.remove(meta_name.as_str()));
            }
        } else if pid_state == Some(PidState::Alive) {
            alive_stems.push(stem);
        }
    }

    // Pass 2: sweep orphaned `.meta` (no sibling `.telem`) and collect `.build.json` summaries.
    for file in files {
        if ctx.exhausted() {
            return;
        }
        let name = file.name.as_str();
        if let Some(stem) = name.strip_suffix(".meta") {
            if telem_stems.iter().any(|s| *s == stem) {
                continue;
            }
            let Some(mtime_ns) = runs_stamp(ctx, folder.stamp(name).map(|stamp| stamp.modified_ns), plant) else {
                continue;
            };
            let pid = if file.len <= META_READ_MOST {
                match folder.read_pid(name) {
                    Seen::Got(pid) => pid,
                    Seen::Gone => continue,
                    Seen::Failed => {
                        runs_unread(ctx, plant);
                        continue;
                    }
                }
            } else {
                None
            };
            let pid_state = pid.map(|p| probe.probe(p));
            if runs_should_sweep(pid_state, viewer_active, mtime_ns, ctx, plant) {
                ctx.remove_by(file.len, || folder.remove(name));
            }
        } else if let Some(stem) = name.strip_suffix(".build.json") {
            if alive_stems.iter().any(|s| *s == stem) {
                continue;
            }
            let Some(mtime_ns) = runs_stamp(ctx, folder.stamp(name).map(|stamp| stamp.modified_ns), plant) else {
                continue;
            };
            builds.push((mtime_ns, name, file.len));
        }
    }

    // Keep at most the newest `BUILDS_KEEP_MOST` `.build.json` summaries within `AUX_EXPIRY_NS`.
    builds.sort_by(|a, b| b.0.cmp(&a.0));
    for (idx, &(mtime_ns, name, len)) in builds.iter().enumerate() {
        if ctx.exhausted() {
            break;
        }
        let expired = ctx.now_ns.saturating_sub(mtime_ns) >= AUX_EXPIRY_NS;
        if idx >= BUILDS_KEEP_MOST || expired {
            ctx.remove_by(len, || folder.remove(name));
        }
    }
}

fn sweep_test_tmp(cx: &Cx, blaze_dir: &Dir<ReadWrite>, probe: &impl PidProbe, ctx: &mut AuxSweepCtx) {
    use bstd::fs::EntryKind;
    if ctx.exhausted() {
        return;
    }
    let Ok(tmp_root) = Path::new(TEST_TMP_DIR) else {
        return;
    };
    let Ok(Some(entries)) = blaze_dir.entries(cx, &tmp_root) else {
        return;
    };
    let limit = entries.len().min(AUX_SWEEP_MOST.min(ctx.limits.max_visits));
    for i in 0..limit {
        if ctx.exhausted() {
            break;
        }
        if entries.kind(i) != EntryKind::Dir {
            continue;
        }
        let Ok(path) = entries.path(i) else {
            continue;
        };
        let Some(mtime_ns) = ctx.entry_modified_ns(cx, blaze_dir, &entries, i, &path) else {
            continue;
        };
        let pid_state = parse_pid_prefix(entries.name(i)).map(|p| probe.probe(p));
        if should_sweep_run(pid_state, false, mtime_ns, ctx.now_ns, ctx.plant) {
            let _ = ctx.remove_tree(cx, blaze_dir, &path);
        }
    }
}

/// Sweeps dead-PID or >24h stale scratch entries (`bd-*` / `*-<pid>-*` / `<pid>-*`) under
/// `~/.blaze/t/` safely without ever touching live PIDs.
fn sweep_scratch_tmp(cx: &Cx, blaze_dir: &Dir<ReadWrite>, probe: &impl PidProbe, ctx: &mut AuxSweepCtx) {
    use bstd::fs::EntryKind;
    if ctx.exhausted() {
        return;
    }
    let Ok(scratch_root) = Path::new(SCRATCH_TMP_DIR) else {
        return;
    };
    let Ok(Some(entries)) = blaze_dir.entries(cx, &scratch_root) else {
        return;
    };
    let limit = entries.len().min(AUX_SWEEP_MOST.min(ctx.limits.max_visits));
    for i in 0..limit {
        if ctx.exhausted() {
            break;
        }
        let name = entries.name(i);
        if name.ends_with(".bstd-new") {
            continue;
        }
        let pid = parse_scratch_pid(name);
        if pid.is_none() && !name.starts_with("bd-") {
            continue;
        }
        let pid_state = effective_pid_state(pid.map(|p| probe.probe(p)), ctx.plant);
        if pid_state == Some(PidState::Alive) {
            continue;
        }
        let Ok(path) = entries.path(i) else {
            continue;
        };
        let dead = pid_state == Some(PidState::Dead);
        let stale = if dead {
            true
        } else {
            let Some(mtime_ns) = ctx.entry_modified_ns(cx, blaze_dir, &entries, i, &path) else {
                continue;
            };
            ctx.now_ns.saturating_sub(mtime_ns) >= SCRATCH_STALE_NS
        };
        if !stale {
            continue;
        }
        match entries.kind(i) {
            EntryKind::Dir => {
                let _ = ctx.remove_tree(cx, blaze_dir, &path);
            }
            EntryKind::File | EntryKind::Link | EntryKind::Other | EntryKind::Unknown => {
                ctx.remove_file(cx, blaze_dir, &path, entries.len_of(i));
            }
            EntryKind::Gone => {}
        }
    }
}

/// Sweeps retired legacy directories (`shared`, `own`, `daemon`) beneath `<HOME>/.blaze` that
/// this blaze never reads or writes, checking `EntryKind::Dir` so symlinks are never followed.
fn sweep_legacy_dirs(cx: &Cx, blaze_dir: &Dir<ReadWrite>, ctx: &mut AuxSweepCtx) {
    use bstd::fs::EntryKind;
    if ctx.exhausted() {
        return;
    }
    let Ok(entries) = blaze_dir.own_entries(cx) else {
        return;
    };
    let limit = entries.len().min(AUX_SWEEP_MOST.min(ctx.limits.max_visits));
    for i in 0..limit {
        if ctx.exhausted() {
            break;
        }
        if entries.kind(i) != EntryKind::Dir {
            continue;
        }
        let Ok(path) = entries.path(i) else {
            continue;
        };
        if LEGACY_RETIRED_DIRS.contains(&path.as_str()) {
            let _ = ctx.remove_tree(cx, blaze_dir, &path);
        }
    }
}

fn sweep_run_records(cx: &Cx, blaze_dir: &Dir<ReadWrite>, ctx: &mut AuxSweepCtx) {
    use bstd::fs::EntryKind;
    if ctx.exhausted() {
        return;
    }
    let Ok(rec_root) = Path::new(RUN_RECORDS_DIR) else {
        return;
    };
    let Ok(Some(entries)) = blaze_dir.entries(cx, &rec_root) else {
        return;
    };
    let cap_bytes = ctx.limits.caps.run_records;
    let frame = cx.frame();
    let mut kept: blaze_own::Vec<AuxEntry, &bstd::mem::Frame> = blaze_own::Vec::new_in(frame);
    let mut total_bytes = 0u64;
    let limit = entries.len().min(ctx.limits.max_visits);
    for i in 0..limit {
        if ctx.exhausted() {
            return;
        }
        if entries.kind(i) != EntryKind::File {
            continue;
        }
        let name = entries.name(i);
        if name.ends_with(".bstd-new") {
            continue;
        }
        let Ok(path) = entries.path(i) else {
            continue;
        };
        let len = entries.len_of(i);
        let Some(mtime_ns) = ctx.entry_modified_ns(cx, blaze_dir, &entries, i, &path) else {
            continue;
        };
        if ctx.now_ns.saturating_sub(mtime_ns) >= AUX_EXPIRY_NS && !ctx.is_mtime_pinned(mtime_ns) {
            ctx.remove_file(cx, blaze_dir, &path, len);
        } else if cap_bytes > 0 {
            total_bytes = total_bytes.saturating_add(len);
            kept.push(AuxEntry { mtime_ns, bytes: len, is_dir: false, path });
        }
    }
    evict_aux_lru(cx, blaze_dir, &mut kept, total_bytes, cap_bytes, ctx);
}

/// Sweeps stale entries under `v2/native-work/`:
/// - Top-level PID-prefixed temp dirs (`<pid>-...`) whose PID is dead;
/// - Dead-PID jobserver FIFOs under `<cmd>/jobs/<pid>` (never touching live FIFOs or applying LRU);
/// - Expired shim snapshots under `<cmd>/fact-shim/` past `CACHE_EXPIRY_NS` (never LRU-evicted
///   so an active command's shared shim binary is never deleted mid-build);
/// - Work trees/locks under `<cmd>/{pkg,out,deps,facts}/<key>-<pid>-<seq>[.lock]`: live PIDs are
///   ALWAYS preserved (never expired or LRU-evicted), dead PIDs are swept immediately as crash
///   debris, and legacy non-PID entries use 7-day expiry plus oldest-mtime LRU above `cap_bytes`.
fn sweep_native_work(cx: &Cx, blaze_dir: &Dir<ReadWrite>, probe: &impl PidProbe, ctx: &mut AuxSweepCtx) {
    use bstd::fs::EntryKind;
    if ctx.exhausted() {
        return;
    }
    let Ok(work_root) = Path::new(NATIVE_WORK_DIR) else {
        return;
    };
    let Ok(Some(cmds)) = blaze_dir.entries(cx, &work_root) else {
        return;
    };
    let cap_bytes = ctx.limits.caps.native_work;
    let frame = cx.frame();
    let mut kept: blaze_own::Vec<AuxEntry, &bstd::mem::Frame> = blaze_own::Vec::new_in(frame);
    let mut total_bytes = 0u64;
    let mut visit_budget = ctx.limits.max_visits;
    let cmd_limit = cmds.len().min(64);
    for c in 0..cmd_limit {
        if ctx.exhausted() {
            return;
        }
        if cmds.kind(c) != EntryKind::Dir {
            continue;
        }
        let Ok(cmd_path) = cmds.path(c) else {
            continue;
        };
        if let Some(pid) = parse_pid_prefix(cmds.name(c)) {
            if effective_pid_state(Some(probe.probe(pid)), ctx.plant) == Some(PidState::Dead) {
                let _ = ctx.remove_tree(cx, blaze_dir, &cmd_path);
            }
            continue;
        }
        let Ok(Some(buckets)) = blaze_dir.entries(cx, &cmd_path) else {
            continue;
        };
        let bucket_limit = buckets.len().min(64);
        for b in 0..bucket_limit {
            if ctx.exhausted() {
                return;
            }
            if buckets.kind(b) != EntryKind::Dir {
                continue;
            }
            let bucket_name = buckets.name(b);
            let Ok(bucket_path) = buckets.path(b) else {
                continue;
            };
            let Ok(Some(items)) = blaze_dir.entries(cx, &bucket_path) else {
                continue;
            };
            let item_limit = items.len().min(AUX_SWEEP_MOST.min(ctx.limits.max_visits));
            if bucket_name == "jobs" {
                for i in 0..item_limit {
                    if ctx.exhausted() {
                        return;
                    }
                    let Ok(item_path) = items.path(i) else {
                        continue;
                    };
                    let Some(mtime_ns) = ctx.entry_modified_ns(cx, blaze_dir, &items, i, &item_path) else {
                        continue;
                    };
                    let pid = items.name(i).parse::<u32>().ok().filter(|p| *p > 0);
                    let pid_state = pid.map(|p| probe.probe(p));
                    if should_sweep_run(pid_state, false, mtime_ns, ctx.now_ns, ctx.plant) {
                        ctx.remove_file(cx, blaze_dir, &item_path, items.len_of(i));
                    }
                }
            } else if bucket_name == "fact-shim" {
                // Content-addressed shim binaries are shared across all scripts of a running
                // command: never subject to LRU eviction, only expired past `CACHE_EXPIRY_NS`.
                for i in 0..item_limit {
                    if ctx.exhausted() {
                        return;
                    }
                    if items.name(i).ends_with(".bstd-new") {
                        continue;
                    }
                    let Ok(item_path) = items.path(i) else {
                        continue;
                    };
                    let Some(mtime_ns) = ctx.entry_modified_ns(cx, blaze_dir, &items, i, &item_path) else {
                        continue;
                    };
                    if ctx.now_ns.saturating_sub(mtime_ns) < CACHE_EXPIRY_NS {
                        continue;
                    }
                    match items.kind(i) {
                        EntryKind::Dir => {
                            let _ = ctx.remove_tree(cx, blaze_dir, &item_path);
                        }
                        EntryKind::File | EntryKind::Link => {
                            ctx.remove_file(cx, blaze_dir, &item_path, items.len_of(i));
                        }
                        _ => {}
                    }
                }
            } else {
                for i in 0..item_limit {
                    if ctx.exhausted() {
                        return;
                    }
                    let name = items.name(i);
                    if name.ends_with(".bstd-new") {
                        continue;
                    }
                    let pid_state = effective_pid_state(parse_native_work_pid(name).map(|p| probe.probe(p)), ctx.plant);
                    if pid_state == Some(PidState::Alive) {
                        continue;
                    }
                    let Ok(item_path) = items.path(i) else {
                        continue;
                    };
                    let dead_pid = pid_state == Some(PidState::Dead);
                    let mtime_ns = if dead_pid {
                        0
                    } else {
                        let Some(mtime_ns) = ctx.entry_modified_ns(cx, blaze_dir, &items, i, &item_path) else {
                            continue;
                        };
                        mtime_ns
                    };
                    let remove_now = dead_pid || (ctx.now_ns.saturating_sub(mtime_ns) >= AUX_EXPIRY_NS && !ctx.is_mtime_pinned(mtime_ns));
                    match items.kind(i) {
                        EntryKind::Dir => {
                            if remove_now {
                                let _ = ctx.remove_tree(cx, blaze_dir, &item_path);
                            } else if cap_bytes > 0
                                && let Some(bytes) = measure_tree_bytes(cx, blaze_dir, &item_path, &mut visit_budget)
                            {
                                total_bytes = total_bytes.saturating_add(bytes);
                                kept.push(AuxEntry { mtime_ns, bytes, is_dir: true, path: item_path });
                            }
                        }
                        EntryKind::File | EntryKind::Link => {
                            let len = items.len_of(i);
                            if remove_now {
                                ctx.remove_file(cx, blaze_dir, &item_path, len);
                            } else if cap_bytes > 0 {
                                total_bytes = total_bytes.saturating_add(len);
                                kept.push(AuxEntry { mtime_ns, bytes: len, is_dir: false, path: item_path });
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    evict_aux_lru(cx, blaze_dir, &mut kept, total_bytes, cap_bytes, ctx);
}

/// Sweeps files and subdirectories directly under every directory in `rel_dirs` untouched past
/// `expiry_ns`, and when `cap_bytes > 0`, also runs a combined oldest-mtime LRU sweep across
/// `rel_dirs` down to 75% of `cap_bytes`.
fn sweep_expired_dirs_shared_cap(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    rel_dirs: &[&str],
    expiry_ns: u64,
    cap_bytes: u64,
    ctx: &mut AuxSweepCtx,
) {
    use bstd::fs::EntryKind;
    if ctx.exhausted() {
        return;
    }
    let frame = cx.frame();
    let mut kept: blaze_own::Vec<AuxEntry, &bstd::mem::Frame> = blaze_own::Vec::new_in(frame);
    let mut total_bytes = 0u64;
    let mut visit_budget = ctx.limits.max_visits;
    // Flat content-addressed areas like `v2/build-script/files` and `v2/sources` can hold tens of
    // thousands of files: scan up to `max_visits` when size-budgeted so entries past 4096 are still accounted.
    let entry_cap = if cap_bytes > 0 { ctx.limits.max_visits } else { AUX_SWEEP_MOST.min(ctx.limits.max_visits) };
    for &rel_dir in rel_dirs {
        if ctx.exhausted() {
            return;
        }
        let Ok(dir_path) = Path::new(rel_dir) else {
            continue;
        };
        let Ok(Some(entries)) = blaze_dir.entries(cx, &dir_path) else {
            continue;
        };
        let limit = entries.len().min(entry_cap);
        for i in 0..limit {
            if ctx.exhausted() {
                return;
            }
            let name = entries.name(i);
            if name.ends_with(".bstd-new") {
                continue;
            }
            let Ok(path) = entries.path(i) else {
                continue;
            };
            let Some(mtime_ns) = ctx.entry_modified_ns(cx, blaze_dir, &entries, i, &path) else {
                continue;
            };
            let expired = ctx.now_ns.saturating_sub(mtime_ns) >= expiry_ns && !ctx.is_mtime_pinned(mtime_ns);
            match entries.kind(i) {
                EntryKind::Dir => {
                    if expired {
                        let _ = ctx.remove_tree(cx, blaze_dir, &path);
                    } else if cap_bytes > 0
                        && let Some(bytes) = measure_tree_bytes(cx, blaze_dir, &path, &mut visit_budget)
                    {
                        total_bytes = total_bytes.saturating_add(bytes);
                        kept.push(AuxEntry { mtime_ns, bytes, is_dir: true, path });
                    }
                }
                EntryKind::File | EntryKind::Link => {
                    let len = entries.len_of(i);
                    if expired {
                        ctx.remove_file(cx, blaze_dir, &path, len);
                    } else if cap_bytes > 0 {
                        total_bytes = total_bytes.saturating_add(len);
                        kept.push(AuxEntry { mtime_ns, bytes: len, is_dir: false, path });
                    }
                }
                _ => {}
            }
        }
    }
    evict_aux_lru(cx, blaze_dir, &mut kept, total_bytes, cap_bytes, ctx);
}

/// Sweeps superseded loose 64-hex pack/manifest files under `v2/toolchain/` that are NOT
/// referenced by `pinned`'s verified manifest and have been untouched past [`CACHE_EXPIRY_NS`].
/// Never touches `clang/`, any subdirectory, non-64-hex files, or anything when the active
/// manifest is absent/unreadable.
#[cfg(test)]
pub(crate) fn sweep_toolchain_packs(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    pinned: blaze_toolchain::ToolchainId,
    now_ns: u64,
    dry_run: bool,
    plant: AuxSweepPlant,
) -> AuxSummary {
    let mut ctx = AuxSweepCtx::new(now_ns, AuxLimits::DEFAULT, SOURCES_MAX_BYTES, PROC_MACRO_MAX_BYTES, None, dry_run, plant);
    sweep_toolchain_packs_ctx(cx, blaze_dir, pinned, &mut ctx);
    ctx.summary
}

fn sweep_toolchain_packs_ctx(cx: &Cx, blaze_dir: &Dir<ReadWrite>, pinned: blaze_toolchain::ToolchainId, ctx: &mut AuxSweepCtx) {
    if ctx.exhausted() {
        return;
    }
    let frame = cx.frame();
    let pinned_hex_bytes = crate::fetch::key_hex(&blaze_ids::ContentId(pinned.0));
    let Ok(pinned_hex) = core::str::from_utf8(&pinned_hex_bytes) else {
        return;
    };
    let manifest_rel = bstd::mem::format_in!(frame, "{TOOLCHAIN_DIR}/{pinned_hex}");
    let Ok(manifest_path) = Path::new(manifest_rel.as_str()) else {
        return;
    };
    // Every early return below sweeps no pack (the safe side); one that is a failed read or a
    // refused manifest is counted (`AuxSummary::unread`) so the run says it was not judged.
    let st = match blaze_dir.stat(cx, &manifest_path) {
        Ok(Some(st)) => st,
        Ok(None) => return,
        Err(_) => {
            ctx.summary.unread_one();
            return;
        }
    };
    if st.len > TOOLCHAIN_MANIFEST_MOST {
        ctx.summary.unread_one();
        return;
    }
    let mut buf = bstd::mem::Bytes::new_in(frame, "gc toolchain manifest read");
    if blaze_dir.read_all(cx, &manifest_path, &mut buf).is_err() {
        ctx.summary.unread_one();
        return;
    }
    let Ok(view) = blaze_toolchain::ToolchainView::open(buf.as_slice(), pinned) else {
        ctx.summary.unread_one();
        return;
    };
    #[cfg(test)]
    let ignore_active = ctx.plant == AuxSweepPlant::IgnoreActiveToolchain;
    #[cfg(not(test))]
    let ignore_active = {
        let _ = ctx.plant;
        false
    };
    let keep = with alloc = blaze_own::Alloc::of(frame) {
        let mut keep = crate::guarded::Scratch::new();
        if !ignore_active {
            keep.push(pinned.0);
            for krate in view.crates() {
                keep.push(krate.pack);
            }
            keep.sort_unstable();
            crate::guarded::dedup_sorted(&mut keep);
        }
        keep
    };
    let Ok(tc_root) = Path::new(TOOLCHAIN_DIR) else {
        return;
    };
    let Ok(Some(entries)) = blaze_dir.entries(cx, &tc_root) else {
        return;
    };
    let limit = entries.len().min(AUX_SWEEP_MOST.min(ctx.limits.max_visits));
    for i in 0..limit {
        if ctx.exhausted() {
            break;
        }
        if entries.kind(i) != EntryKind::File {
            continue;
        }
        // A 64-lowercase-hex digest file name.
        let Ok(digest) = blaze_hex::decode_lower_array::<32>(entries.name(i).as_bytes()) else {
            continue;
        };
        if keep.binary_search(&digest).is_ok() {
            continue;
        }
        let Ok(path) = entries.path(i) else {
            continue;
        };
        let Some(mtime_ns) = ctx.entry_modified_ns(cx, blaze_dir, &entries, i, &path) else {
            continue;
        };
        if ctx.now_ns.saturating_sub(mtime_ns) < CACHE_EXPIRY_NS {
            continue;
        }
        ctx.remove_file(cx, blaze_dir, &path, entries.len_of(i));
    }
}

/// Default budget constant re-exported for tests.
#[cfg(test)]
pub(crate) const DEFAULT_BUDGET: u64 = DEFAULT_MAX_STORE_BYTES;

#[cfg(test)]
#[path = "gc_tests.rs"]
mod tests;

#[cfg(test)]
mod unified_gc_tests {
    use core::time::Duration;

    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::path::Path;
    use bstd::test::BUDGET;

    use super::{
        AuxLimits, AuxSweepPlant, BUILD_SCRIPT_FILES_MAX_BYTES, CACHE_EXPIRY_NS, DEFAULT_BUDGET,
        NATIVE_WORK_MAX_BYTES, PROC_MACRO_MAX_BYTES, PidProbe, PidState, RUN_RECORDS_MAX_BYTES,
        SCRATCH_STALE_NS, SOURCES_MAX_BYTES, forms, parse_scratch_pid, sweep_aux_inner, sweep_aux_with,
    };
    use crate::store::Home;

    struct FixedPids<'a>(&'a [u32]);

    impl PidProbe for FixedPids<'_> {
        fn probe(&self, pid: u32) -> PidState {
            if self.0.contains(&pid) { PidState::Alive } else { PidState::Dead }
        }
    }

    #[test]
    fn unified_gc_budget_and_expiry_constants_are_tightened() {
        assert_eq!(DEFAULT_BUDGET, 12 << 30);
        assert_eq!(BUILD_SCRIPT_FILES_MAX_BYTES, 4 << 30);
        assert_eq!(NATIVE_WORK_MAX_BYTES, 2 << 30);
        assert_eq!(RUN_RECORDS_MAX_BYTES, 2 << 30);
        assert_eq!(SOURCES_MAX_BYTES, 2 << 30);
        assert_eq!(PROC_MACRO_MAX_BYTES, 1 << 30);
        assert_eq!(forms::EXPIRY_DAYS, 3);
    }

    #[test]
    fn gc_sweeps_sources_proc_macro_lru_legacy_dirs_and_scratch_tmp_protecting_live_pids() {
        assert_eq!(parse_scratch_pid("bd-1001-0"), Some(1001));
        assert_eq!(parse_scratch_pid("bd-2002-foo-bar"), Some(2002));
        assert_eq!(parse_scratch_pid("work-3003-9"), Some(3003));
        assert_eq!(parse_scratch_pid("4004-tmp"), Some(4004));
        assert_eq!(
            parse_scratch_pid("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef-5005-1"),
            Some(5005)
        );
        assert_eq!(parse_scratch_pid("bd-orphan"), None);
        assert_eq!(parse_scratch_pid("bd-0-1"), None);
        assert_eq!(parse_scratch_pid("notes.txt"), None);

        let io = Io::simulated(SimWorld::new(88, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let clock = io.need_clock().expect("clock");
        let home = match Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))) {
            Ok(home) => home,
            Err(why) => panic!("home failed: {why}"),
        };
        let put = |rel: &str, bytes: &[u8]| {
            home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
        };

        // 1. Legacy retired dirs (`shared`, `own`, `daemon`).
        put("shared/old.seg", &[1u8; 40]);
        put("own/old.pack", &[2u8; 40]);
        put("daemon/1234.sock", &[3u8; 16]);

        // 2. Scratch dirs under `~/.blaze/t/`: live PID, dead PID, no-PID `bd-*`, and unrelated file.
        put("t/bd-1001-0/a.o", &[4u8; 32]);
        put("t/work-1001-1/b.o", &[4u8; 32]);
        put("t/bd-2002-0/dead.o", &[5u8; 32]);
        put("t/work-2002-1/dead.o", &[5u8; 32]);
        put("t/bd-orphan/stale.o", &[6u8; 32]);
        put("t/keep.txt", b"not-a-scratch-dir");

        // 3. `sources` (3 x 100B age-ordered) and `proc-macro/{compiled,expansions}` (3 x 100B
        //    combined age-ordered), plus bootstrap `proc-macro/modules/` (never touched).
        put("proc-macro/modules/boot.wasm", &[9u8; 100]);
        put("sources/src-old", &[1u8; 100]);
        put("proc-macro/compiled/pm-old.cwasm", &[2u8; 100]);
        clock.sleep(&cx, Duration::from_millis(50)).expect("sleep 1");
        put("sources/src-mid", &[3u8; 100]);
        put("proc-macro/expansions/pm-mid.exp", &[4u8; 100]);
        clock.sleep(&cx, Duration::from_millis(50)).expect("sleep 2");
        put("sources/src-new", &[5u8; 100]);
        put("proc-macro/compiled/pm-new.cwasm", &[6u8; 100]);

        let now_ns = clock.wall().as_ns();
        let probe = FixedPids(&[1001]);

        // Dry-run mutates nothing.
        let dry = sweep_aux_inner(&cx, home.dir(), now_ns, AuxLimits::DEFAULT, 200, 200, &probe, true, AuxSweepPlant::None);
        assert_eq!(dry.files, 9, "3 legacy + 2 dead scratch + 2 old sources + 2 old proc-macro");
        assert!(home.dir().stat(&cx, &Path::new("shared/old.seg").expect("p")).expect("s").is_some());

        // Real sweep at t=now_ns:
        // - sweeps all 3 legacy dirs;
        // - sweeps dead-PID scratch dirs (`bd-2002-0`, `work-2002-1`), keeps live-PID scratch dirs
        //   (`bd-1001-0`, `work-1001-1`), fresh `bd-orphan`, and `keep.txt`;
        // - LRU-evicts oldest 2 entries in `sources` (cap 200 -> low 150) and oldest 2 across
        //   `proc-macro/{compiled,expansions}` (cap 200 -> low 150), keeping newest + modules.
        let swept = sweep_aux_inner(&cx, home.dir(), now_ns, AuxLimits::DEFAULT, 200, 200, &probe, false, AuxSweepPlant::None);
        assert_eq!(swept.files, 9);
        for gone in [
            "shared",
            "own",
            "daemon",
            "t/bd-2002-0",
            "t/work-2002-1",
            "sources/src-old",
            "sources/src-mid",
            "proc-macro/compiled/pm-old.cwasm",
            "proc-macro/expansions/pm-mid.exp",
        ] {
            assert!(home.dir().stat(&cx, &Path::new(gone).expect("p")).expect("s").is_none(), "expected swept: {gone}");
        }
        for kept in [
            "t/bd-1001-0/a.o",
            "t/work-1001-1/b.o",
            "t/bd-orphan/stale.o",
            "t/keep.txt",
            "sources/src-new",
            "proc-macro/compiled/pm-new.cwasm",
            "proc-macro/modules/boot.wasm",
        ] {
            assert!(home.dir().stat(&cx, &Path::new(kept).expect("p")).expect("s").is_some(), "expected kept: {kept}");
        }

        // Past 24h (`SCRATCH_STALE_NS`): `t/bd-orphan` is swept while live PIDs and `keep.txt` survive!
        let after_24h = now_ns.saturating_add(SCRATCH_STALE_NS).saturating_add(1_000_000_000);
        let stale = sweep_aux_with(&cx, home.dir(), after_24h, &probe, false, AuxSweepPlant::None);
        assert_eq!(stale.files, 1, "only >24h stale bd-orphan swept");
        assert!(home.dir().stat(&cx, &Path::new("t/bd-orphan").expect("p")).expect("s").is_none());
        assert!(home.dir().stat(&cx, &Path::new("t/bd-1001-0/a.o").expect("p")).expect("s").is_some(), "live PID scratch survives >24h");
        assert!(home.dir().stat(&cx, &Path::new("t/work-1001-1/b.o").expect("p")).expect("s").is_some(), "live PID scratch survives >24h");
        assert!(home.dir().stat(&cx, &Path::new("t/keep.txt").expect("p")).expect("s").is_some(), "non-scratch file untouched");

        // Past 14d (`CACHE_EXPIRY_NS`): remaining `sources` and `proc-macro/compiled` expire,
        // while `proc-macro/modules/boot.wasm` and live PID scratch dirs still survive.
        let after_14d = now_ns.saturating_add(CACHE_EXPIRY_NS).saturating_add(1_000_000_000);
        let expired = sweep_aux_with(&cx, home.dir(), after_14d, &probe, false, AuxSweepPlant::None);
        assert_eq!(expired.files, 2, "expired src-new + pm-new.cwasm swept at 14d");
        assert!(home.dir().stat(&cx, &Path::new("sources/src-new").expect("p")).expect("s").is_none());
        assert!(home.dir().stat(&cx, &Path::new("proc-macro/compiled/pm-new.cwasm").expect("p")).expect("s").is_none());
        assert!(home.dir().stat(&cx, &Path::new("proc-macro/modules/boot.wasm").expect("p")).expect("s").is_some());

        // Planted-bug control (rule 43): ignoring PidState::Alive deletes the 2 live scratch dirs.
        let planted = sweep_aux_with(&cx, home.dir(), after_14d, &probe, false, AuxSweepPlant::IgnorePidAlive);
        assert_eq!(planted.files, 2, "planted bug control must delete both live-PID scratch dirs");
        assert!(home.dir().stat(&cx, &Path::new("t/bd-1001-0").expect("p")).expect("s").is_none());
        assert!(home.dir().stat(&cx, &Path::new("t/work-1001-1").expect("p")).expect("s").is_none());
    }

    #[test]
    fn gc_sweeps_elf_inode_records_on_expiry_and_lru_cap() {
        assert_eq!(super::ELF_INODE_RECORDS_MAX_BYTES, 16 << 20);
        let io = Io::simulated(SimWorld::new(91, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let clock = io.need_clock().expect("clock");
        let home = match Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))) {
            Ok(home) => home,
            Err(why) => panic!("home failed: {why}"),
        };
        let dir = super::ELF_INODE_RECORDS_DIR;
        let put = |name: &str, bytes: &[u8]| {
            let rel = std::format!("{dir}/{name}");
            home.dir()
                .publish(&cx, &Path::new(&rel).expect("path"), Content::bytes(bytes), Durable::No)
                .expect("publish");
        };
        put("old-rec", &[1u8; 200]);
        clock.sleep(&cx, Duration::from_millis(50)).expect("sleep 1");
        put("mid-rec", &[2u8; 200]);
        clock.sleep(&cx, Duration::from_millis(50)).expect("sleep 2");
        put("new-rec", &[3u8; 200]);

        let now_ns = clock.wall().as_ns();
        let probe = FixedPids(&[]);

        // Direct LRU cap check on `elf-inodes-v1` (cap 400B -> 75% low watermark 300B -> evicts oldest 2).
        let mut lru_ctx = super::AuxSweepCtx::new(now_ns, AuxLimits::DEFAULT, SOURCES_MAX_BYTES, PROC_MACRO_MAX_BYTES, None, false, AuxSweepPlant::None);
        super::sweep_expired_dirs_shared_cap(&cx, home.dir(), &[dir], CACHE_EXPIRY_NS, 400, &mut lru_ctx);
        assert_eq!(lru_ctx.summary.files, 2, "oldest 2 elf-inodes-v1 records must evict under cap");
        assert!(home.dir().stat(&cx, &Path::new(&std::format!("{dir}/old-rec")).expect("p")).expect("s").is_none());
        assert!(home.dir().stat(&cx, &Path::new(&std::format!("{dir}/mid-rec")).expect("p")).expect("s").is_none());
        assert!(home.dir().stat(&cx, &Path::new(&std::format!("{dir}/new-rec")).expect("p")).expect("s").is_some());

        // Past 14d (`CACHE_EXPIRY_NS`), full `sweep_aux_with` expires the remaining `elf-inodes-v1` record.
        let after_14d = now_ns.saturating_add(CACHE_EXPIRY_NS).saturating_add(1_000_000_000);
        let expired = sweep_aux_with(&cx, home.dir(), after_14d, &probe, false, AuxSweepPlant::None);
        assert!(expired.files >= 1, "remaining expired elf-inodes-v1 record must be swept");
        assert!(home.dir().stat(&cx, &Path::new(&std::format!("{dir}/new-rec")).expect("p")).expect("s").is_none());
    }

    #[test]
    fn entry_modified_ns_and_runs_on_disk_match_stat_via_entries_look() {
        use super::{RunsFolder, RunsOnDisk, Seen};

        let io = Io::simulated(SimWorld::new(92, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let clock = io.need_clock().expect("clock");
        let home = match Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))) {
            Ok(home) => home,
            Err(why) => panic!("home failed: {why}"),
        };
        let put = |rel: &str, bytes: &[u8]| {
            home.dir()
                .publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No)
                .expect("publish");
        };

        put("sources/oldest", &[1u8; 64]);
        put("runs/r1.telem", &[2u8; 32]);
        clock.sleep(&cx, Duration::from_millis(50)).expect("sleep 1");
        put("sources/newest", &[3u8; 64]);
        put("runs/r1.meta", b"pid=42\n");
        put("store/f5s2/head", b"old-head");
        put("store/.metadata_never_index", b"");

        let now_ns = clock.wall().as_ns();
        let mut ctx = super::AuxSweepCtx::new(now_ns, AuxLimits::DEFAULT, SOURCES_MAX_BYTES, PROC_MACRO_MAX_BYTES, None, false, AuxSweepPlant::None);
        let entries = home.dir().entries(&cx, &Path::new("sources").expect("p")).expect("entries").expect("some");
        assert_eq!(entries.len(), 2);
        for i in 0..entries.len() {
            let path = entries.path(i).expect("path");
            let from_look = ctx.entry_modified_ns(&cx, home.dir(), &entries, i, &path);
            let from_stat = ctx.modified_ns(&cx, home.dir(), &path);
            assert_eq!(from_look, from_stat, "Entries::look mtime must equal stat mtime for {}", path.as_str());
            assert_eq!(from_look, Some(entries.look(i).modified_ns));
        }

        // RunsOnDisk populates cached Entries in `files()` and serves `stamp()` from `Entries::look`.
        let runs = RunsOnDisk {
            cx: &cx,
            blaze_dir: home.dir(),
            meta_buf: core::cell::RefCell::new(bstd::mem::Bytes::new_in(cx.frame(), "test runs meta")),
            listed: core::cell::RefCell::new(None),
        };
        let Seen::Got(listed) = runs.files(cx.frame()) else {
            panic!("expected Seen::Got from RunsOnDisk::files");
        };
        assert_eq!(listed.len(), 2);
        for name in ["r1.telem", "r1.meta"] {
            let expected = home
                .dir()
                .stat(&cx, &Path::new(&std::format!("runs/{name}")).expect("p"))
                .expect("stat")
                .expect("exists");
            assert_eq!(
                runs.stamp(name),
                Seen::Got(super::Stamp { modified_ns: expected.stamp.modified_ns, len: expected.len }),
                "RunsOnDisk::stamp via Entries::look must match stat for {name}"
            );
        }

        // `forms::list` uses `Entries::look` for folder & head mtimes and ignores `.metadata_never_index`.
        let forms_root = match forms::root() {
            Ok(root) => root,
            Err(why) => panic!("forms::root failed: {why}"),
        };
        let other_forms = match forms::list(&cx, home.dir(), &forms_root) {
            Ok(forms) => forms,
            Err(why) => panic!("forms::list failed: {why}"),
        };
        assert_eq!(other_forms.len(), 1, ".metadata_never_index must not appear as a legacy store");
        let f5s2 = other_forms.iter().next().expect("f5s2 form");
        let dir_st = home.dir().stat(&cx, &Path::new("store/f5s2").expect("p")).expect("stat").expect("dir");
        let head_st = home.dir().stat(&cx, &Path::new("store/f5s2/head").expect("p")).expect("stat").expect("head");
        assert_eq!(f5s2.used_ns, dir_st.stamp.modified_ns.max(head_st.stamp.modified_ns));
    }
}
