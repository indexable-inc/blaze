//! Thin native macOS telemetry & `.app` Retina icon driver over [`blaze_sysmon`].
//!
//! Zero external subprocesses (`ps`, `top`, `ioreg`, `sips` are never spawned):
//! - Per-core CPU ticks, Activity Monitor-exact memory (`internal - purgeable`, wired,
//!   compressed, cached), swap, boottime uptime, load average, Mach timebase, process inventory,
//!   physical footprint, CPU nanoseconds, disk I/O, threads, CWD, command lines, and POSIX signals
//!   routed through [`blaze_sys::macos_proc`]
//! - Apple Silicon GPU model, core count, device/renderer/tiler utilization, VRAM, and per-process
//!   GPU time + active command queues via `IOKit.framework` (`IOAccelerator` & child
//!   `AGXDeviceUserClient` `AppUsage` entries) + `CoreFoundation.framework`
//! - Persistent 48×48 Retina `.app` icon PNG disk cache (`~/Library/Caches/blaze-shell/app_icons/`)
//!   extracted lazily via `NSWorkspace::sharedWorkspace().iconForFile(...)` + `CoreGraphics` +
//!   `ImageIO`, bumping [`app_icon_revision`] on completion so the UI repaints cleanly.

use std::collections::HashMap;
#[cfg(target_os = "macos")]
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use core::sync::atomic::{AtomicU64, Ordering};
#[cfg(target_os = "macos")]
use core::sync::atomic::AtomicUsize;
use std::sync::{Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use blaze_own::{Alloc, DropWith};
use blaze_sysmon::{RawSnapshot, ShellPanePid, SysMonEngine};

static MONOTONIC_EPOCH: OnceLock<Instant> = OnceLock::new();
static APP_ICON_REVISION: AtomicU64 = AtomicU64::new(0);
#[cfg(target_os = "macos")]
static ACTIVE_ICON_WORKERS: AtomicUsize = AtomicUsize::new(0);
static APP_ICON_CACHE: OnceLock<Mutex<HashMap<String, Option<String>>>> = OnceLock::new();
#[cfg(target_os = "macos")]
static APP_ICON_IN_FLIGHT: OnceLock<Mutex<HashSet<String>>> = OnceLock::new();

#[cfg(target_os = "macos")]
const MAX_CONCURRENT_ICON_WORKERS: usize = 4;
const MAX_CACHED_APP_ICONS: usize = 512;
const PROCARGS2_MAX_LEN: usize = 256 * 1024;

/// Monotonic nanoseconds elapsed since this process's telemetry epoch (never jumps backwards).
fn monotonic_now_ns() -> u64 {
    let epoch = MONOTONIC_EPOCH.get_or_init(Instant::now);
    u64::try_from(epoch.elapsed().as_nanos()).unwrap_or(u64::MAX)
}

/// Monotonic revision bumped whenever an `.app` Retina icon finishes caching to disk.
pub fn app_icon_revision() -> u64 {
    APP_ICON_REVISION.load(Ordering::Acquire)
}

/// Persistent disk cache directory for extracted `.app` bundle icons
/// (`~/Library/Caches/blaze-shell/app_icons` on macOS, or `$XDG_CACHE_HOME/blaze-shell/app_icons`),
/// matching [`crate::git_meta_driver::avatar_cache_dir`].
pub fn app_icon_cache_dir() -> Option<PathBuf> {
    let avatars_dir = crate::git_meta_driver::avatar_cache_dir()?;
    Some(avatars_dir.parent()?.join("app_icons"))
}

/// Deterministic 64-bit FNV-1a hash formatted as 16 lowercase hex chars for cache filenames.
fn fnv1a_64_hex(input: &str) -> String {
    format!("{:016x}", blaze_hash::fnv1a_64(input.as_bytes()))
}

/// Parse a PID from an IOKit `IOUserClientCreator` string such as `"pid 465, WindowServer"`.
pub fn parse_creator_pid(creator: &str) -> Option<u32> {
    let (_, rest) = creator.split_once("pid ")?;
    let digits_len = rest
        .bytes()
        .take_while(|b| b.is_ascii_digit())
        .count();
    if digits_len == 0 {
        return None;
    }
    rest.get(..digits_len)?.parse::<u32>().ok()
}

/// Parse a macOS `sysctl([CTL_KERN, KERN_PROCARGS2, pid])` byte buffer into a concise
/// displayable command line (at most 120 chars, using the basename of `argv[0]`).
pub fn parse_kern_procargs2(buf: &[u8]) -> String {
    const MAX_ARGS: usize = 64;
    const MAX_CMDLINE_CHARS: usize = 120;

    if buf.len() > PROCARGS2_MAX_LEN {
        return String::new();
    }
    let [a, b, c, d, tail @ ..] = buf else {
        return String::new();
    };
    let raw_argc = i32::from_ne_bytes([*a, *b, *c, *d]);
    if raw_argc <= 0 {
        return String::new();
    }
    let argc = usize::try_from(raw_argc).unwrap_or(MAX_ARGS).min(MAX_ARGS);

    // Skip the NUL-terminated `exec_path` immediately following `argc`.
    let fields = tail.split(|&byte| byte == 0).skip(1);
    // Ignore alignment padding before argv[0]. Subsequent empty arguments count toward argc.
    let mut args: Vec<String> = Vec::with_capacity(argc.min(16));
    for (arg_idx, field) in fields.skip_while(|field| field.is_empty()).take(argc).enumerate() {
        let raw = String::from_utf8_lossy(field);
        if !raw.is_empty() {
            if arg_idx == 0 {
                let display = Path::new(raw.as_ref())
                    .file_name()
                    .and_then(|s| s.to_str())
                    .filter(|s| !s.is_empty())
                    .unwrap_or(raw.as_ref());
                args.push(display.to_owned());
            } else {
                args.push(raw.into_owned());
            }
        }
    }

    let joined = args.join(" ");
    if joined.chars().count() <= MAX_CMDLINE_CHARS {
        return joined;
    }
    let mut truncated: String = joined.chars().take(MAX_CMDLINE_CHARS - 1).collect();
    while truncated.ends_with(' ') {
        truncated.pop();
    }
    truncated.push('…');
    truncated
}

/// Read the displayable command line (`argv[0]` basename + arguments, <= 120 chars) for `pid`.
///
/// On macOS this queries `sysctl([CTL_KERN, KERN_PROCARGS2, pid])` directly with zero subprocesses.
/// Intended for small result sets (such as the top 16 folder processes).
pub fn read_proc_cmdline(pid: u32) -> String {
    #[cfg(target_os = "macos")]
    {
        macos::read_proc_cmdline(pid)
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = pid;
        String::new()
    }
}

/// Capture a complete system telemetry snapshot (CPU cores, memory, swap, GPU, per-process metrics,
/// load average, and uptime) in one native FFI pass with zero subprocesses.
pub fn sample_snapshot(alloc: Alloc<'static>) -> RawSnapshot {
    let timestamp_ns = monotonic_now_ns();
    let wall_time_secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());

    #[cfg(target_os = "macos")]
    {
        let cores = with alloc = alloc { macos::sample_cores() };
        let (mem, load_avg, uptime_secs) = macos::sample_memory_and_host();
        let (gpu, gpu_by_pid) = with alloc = alloc { macos::sample_macos_gpu() };
        let processes = with alloc = alloc { macos::sample_processes(&gpu_by_pid) };
        RawSnapshot {
            timestamp_ns,
            wall_time_secs,
            cores,
            mem,
            gpu,
            processes,
            load_avg,
            uptime_secs,
        }
    }

    #[cfg(not(target_os = "macos"))]
    {
        use blaze_own::cap::Vec;
        use blaze_sysmon::{RawGpuSample, RawMemSample};

        let _ = alloc;
        RawSnapshot {
            timestamp_ns,
            wall_time_secs,
            cores: Vec::new(),
            mem: RawMemSample::default(),
            gpu: RawGpuSample::empty(),
            processes: Vec::new(),
            load_avg: [0.0; 3],
            uptime_secs: 0,
        }
    }
}

/// Look up a cached 48×48 Retina PNG icon for a macOS `.app` bundle path, or schedule bounded
/// background extraction via `NSWorkspace` + `CoreGraphics` + `ImageIO`.
///
/// - O(1) in-memory map hit with zero disk IO once resolved.
/// - Immediate disk-cache hit when `~/Library/Caches/blaze-shell/app_icons/<fnv1a>.png` already
///   exists and is non-empty.
/// - On cache miss, spawns at most `MAX_CONCURRENT_ICON_WORKERS` background extractor threads and
///   bumps [`app_icon_revision`] once the PNG is atomically persisted to disk.
pub fn lookup_or_cache_app_icon(app_bundle_path: &str) -> Option<String> {
    if app_bundle_path.is_empty() {
        return None;
    }

    let cache = APP_ICON_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(entry) = guard.get(app_bundle_path) {
            return entry.clone();
        }
    }

    let cache_dir = app_icon_cache_dir()?;
    let hash_hex = fnv1a_64_hex(app_bundle_path);
    let target_path = cache_dir.join(format!("{hash_hex}.png"));

    if fs::metadata(&target_path).is_ok_and(|meta| meta.is_file() && meta.len() > 0) {
        let path_str = target_path.to_string_lossy().into_owned();
        if let Ok(mut guard) = cache.lock() {
            if guard.len() >= MAX_CACHED_APP_ICONS {
                guard.clear();
            }
            guard.insert(app_bundle_path.to_owned(), Some(path_str.clone()));
        }
        return Some(path_str);
    }

    #[cfg(target_os = "macos")]
    {
        let in_flight = APP_ICON_IN_FLIGHT.get_or_init(|| Mutex::new(HashSet::new()));
        let inserted = match in_flight.lock() {
            Ok(mut set) => set.insert(app_bundle_path.to_owned()),
            Err(_) => false,
        };
        if !inserted {
            return None;
        }

        // Acquire a bounded background worker slot without exceeding MAX_CONCURRENT_ICON_WORKERS.
        let acquired = ACTIVE_ICON_WORKERS.fetch_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
            if cur < MAX_CONCURRENT_ICON_WORKERS {
                Some(cur + 1)
            } else {
                None
            }
        });
        if acquired.is_err() {
            if let Ok(mut set) = in_flight.lock() {
                set.remove(app_bundle_path);
            }
            return None;
        }

        let bundle_owned = app_bundle_path.to_owned();
        let spawned = std::thread::Builder::new()
            .name("blaze-app-icon".to_owned())
            .spawn(move || {
                struct WorkerSlotGuard<'a> {
                    bundle: &'a str,
                }
                impl Drop for WorkerSlotGuard<'_> {
                    fn drop(&mut self) {
                        if let Some(set) = APP_ICON_IN_FLIGHT.get() {
                            if let Ok(mut guard) = set.lock() {
                                guard.remove(self.bundle);
                            }
                        }
                        ACTIVE_ICON_WORKERS.fetch_sub(1, Ordering::AcqRel);
                    }
                }
                let _guard = WorkerSlotGuard {
                    bundle: &bundle_owned,
                };

                let result = match macos::render_app_icon_png_bytes(&bundle_owned) {
                    Some(bytes) if !bytes.is_empty() => {
                        if let Err(e) = crate::config::replace_cache(&target_path, &bytes) {
                            // A transient write failure says nothing about the bundle's icon.
                            eprintln!("blaze-shell: cannot write {}: {e}", target_path.display());
                            return;
                        }
                        Some(target_path.to_string_lossy().into_owned())
                    }
                    Some(_) | None => None,
                };
                let cache = APP_ICON_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
                if let Ok(mut guard) = cache.lock() {
                    if guard.len() >= MAX_CACHED_APP_ICONS {
                        guard.clear();
                    }
                    guard.insert(bundle_owned.clone(), result.clone());
                }
                if result.is_some() {
                    APP_ICON_REVISION.fetch_add(1, Ordering::Release);
                }
            });

        if spawned.is_err() {
            if let Ok(mut set) = in_flight.lock() {
                set.remove(app_bundle_path);
            }
            ACTIVE_ICON_WORKERS.fetch_sub(1, Ordering::AcqRel);
        }
    }

    None
}

/// Send `SIGTERM` (`sigkill = false`) or `SIGKILL` (`sigkill = true`) to a target process ID.
///
/// Refuses `pid == 0` or values exceeding `i32::MAX` so POSIX `kill(0, sig)` / `kill(-1, sig)`
/// can never broadcast to a process group.
pub fn send_process_signal(pid: u32, sigkill: bool) -> Result<(), SignalError> {
    if pid == 0 {
        return Err(SignalError::PidZero);
    }
    let Ok(raw_pid) = i32::try_from(pid) else {
        return Err(SignalError::PidOutOfRange { pid });
    };

    const SIGKILL: i32 = 9;
    const SIGTERM: i32 = 15;
    let sig = if sigkill { SIGKILL } else { SIGTERM };
    let signal = if sigkill { "SIGKILL" } else { "SIGTERM" };

    #[cfg(target_os = "macos")]
    {
        blaze_sys::macos_proc::kill_pid(raw_pid, sig).map_err(|errno| SignalError::Kill { signal, pid, errno })
    }

    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        blaze_sys::posix::signal::kill(raw_pid, sig).map_err(|errno| SignalError::Kill { signal, pid, errno })
    }

    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = (raw_pid, sig, signal);
        Err(SignalError::Unsupported { pid })
    }
}

/// Why [`send_process_signal`] sent nothing.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SignalError {
    /// pid 0 is the caller's process group (and `kernel_task`): never signalled.
    PidZero,
    /// A pid past POSIX `pid_t`'s range (`i32::MAX`), which `kill` would read as a group.
    PidOutOfRange { pid: u32 },
    /// `kill(pid, signal)` failed.
    Kill { signal: &'static str, pid: u32, errno: blaze_sys::Errno },
    /// This target has no `kill` in blaze-sys.
    Unsupported { pid: u32 },
}

impl blaze_text::Show for SignalError {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        use blaze_text::Writes;
        match *self {
            SignalError::PidZero => _ = out.str("refusing to signal pid 0 (process group / kernel_task)"),
            SignalError::PidOutOfRange { pid } => {
                _ = out.str("pid ").int(pid).str(" exceeds POSIX pid_t range (i32::MAX)")
            }
            SignalError::Kill { signal, pid, errno } => {
                _ = out
                    .str("failed to send ")
                    .str(signal)
                    .str(" to pid ")
                    .int(pid)
                    .str(": ")
                    .str(errno.name())
                    .str(" (")
                    .int(errno.raw())
                    .str("): ")
                    .str(errno.what())
            }
            SignalError::Unsupported { pid } => {
                _ = out.str("send_process_signal(pid=").int(pid).str(") is unsupported on this platform")
            }
        }
    }
}

/// The bridge `{}` callers need: the text is `Show`'s.
impl core::fmt::Display for SignalError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

// -----------------------------------------------------------------------------
// Background non-blocking folder process watcher (zero-block UI polling)
// -----------------------------------------------------------------------------

/// Owned UI-ready description of one process associated with a watched folder.
#[derive(Clone, Debug, PartialEq)]
pub struct FolderProcItem {
    pub pid: u32,
    pub ppid: u32,
    pub name: String,
    pub cwd: String,
    pub rel_dir: String,
    pub exe_path: String,
    pub cmdline: String,
    pub parent_name: String,
    pub app_icon_path: Option<String>,
    pub origin_app_name: String,
    pub origin_app_icon_path: Option<String>,
    pub origin_chain: String,
    pub cpu_pct: f32,
    pub gpu_pct: f32,
    pub mem_bytes: u64,
    pub threads: u32,
    pub uptime_secs: u64,
    pub is_hot: bool,
    pub via_descendant: bool,
    pub shell_pane: Option<ShellPanePid>,
}

/// Owned UI snapshot of all active processes rooted under one watched folder.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct FolderProcSnapshot {
    pub folder: String,
    pub items: Vec<FolderProcItem>,
    pub total_cpu_pct: f32,
    pub total_gpu_pct: f32,
    pub total_mem_bytes: u64,
    pub is_hot: bool,
    pub primary_name: String,
}

const MAX_WATCHED_FOLDERS: usize = 8;
const FOLDER_POLL_ACTIVE_TTL: Duration = Duration::from_secs(10);
const FOLDER_SAMPLE_INTERVAL: Duration = Duration::from_millis(1400);
const FOLDER_IDLE_WAIT: Duration = Duration::from_secs(5);

struct WatchedFolder {
    pane_roots: Vec<ShellPanePid>,
    last_polled: Instant,
}

struct WatchState {
    folders: std::collections::BTreeMap<String, WatchedFolder>,
    /// Incremented whenever a brand-new folder is registered or polling resumes after idle.
    wake_seq: u64,
}

struct FolderProcWatcher {
    cache: Mutex<HashMap<String, FolderProcSnapshot>>,
    watch: Mutex<WatchState>,
    wake: Condvar,
}

impl FolderProcWatcher {
    fn new() -> Self {
        Self {
            cache: Mutex::new(HashMap::new()),
            watch: Mutex::new(WatchState {
                folders: std::collections::BTreeMap::new(),
                wake_seq: 0,
            }),
            wake: Condvar::new(),
        }
    }
}

static FOLDER_PROC_REVISION: AtomicU64 = AtomicU64::new(0);
static FOLDER_PROC_WATCHER: OnceLock<FolderProcWatcher> = OnceLock::new();
static FOLDER_PROC_WORKER_STARTED: Mutex<bool> = Mutex::new(false);

/// Monotonic revision bumped whenever the background folder process sampler refreshes its cache.
pub fn folder_proc_revision() -> u64 {
    FOLDER_PROC_REVISION.load(Ordering::Acquire)
}

/// Immediately wake the background folder-process sampler (e.g. after killing a PID from the popover)
/// and optimistically strip `killed_pid` from all cached folder snapshots so UI updates in 0ms.
pub fn notify_folder_proc_killed(killed_pid: u32) {
    if let Some(watcher) = FOLDER_PROC_WATCHER.get() {
        if let Ok(mut cache) = watcher.cache.lock() {
            for snap in cache.values_mut() {
                snap.items.retain(|it| it.pid != killed_pid);
                snap.total_cpu_pct = snap.items.iter().map(|it| it.cpu_pct).sum();
                snap.total_gpu_pct = snap.items.iter().map(|it| it.gpu_pct).sum();
                snap.total_mem_bytes = snap
                    .items
                    .iter()
                    .fold(0u64, |acc, it| acc.saturating_add(it.mem_bytes));
                snap.is_hot = snap.total_cpu_pct >= 25.0
                    || snap.total_gpu_pct >= 15.0
                    || snap.items.iter().any(|it| it.is_hot);
                snap.primary_name = snap
                    .items
                    .first()
                    .map(|it| it.name.clone())
                    .unwrap_or_default();
            }
        }
        if let Ok(mut state) = watcher.watch.lock() {
            state.wake_seq = state.wake_seq.wrapping_add(1);
            watcher.wake.notify_all();
        }
        FOLDER_PROC_REVISION.fetch_add(1, Ordering::Release);
    }
}

/// Resolve version-only executable basenames like `~/.local/share/claude/versions/2.1.332`
/// to their parent tool name (`"claude"`) so Starship pills, popovers, and `top` stay readable.
fn friendly_versioned_exe_name<'a>(chosen_name: &'a str, exe_path: &'a str) -> &'a str {
    let looks_like_version = !chosen_name.is_empty()
        && chosen_name.bytes().any(|b| b.is_ascii_digit())
        && chosen_name
            .bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'-' | b'_'));
    if looks_like_version {
        if let Some(tool) = exe_path
            .rsplit_once("/versions/")
            .and_then(|(prefix, _)| prefix.rsplit('/').next())
            .filter(|tool| !tool.is_empty())
        {
            return tool;
        }
    }
    chosen_name
}

/// Zero-block O(1) lookup of active processes running inside `folder`.
///
/// Registers `(folder, pane_roots)` into a bounded watch table (at most 8 active folders) and
/// lazily starts a single background sampler thread (`blaze-folder-procs`) that refreshes every
/// 1.4s while polled and parks cleanly when idle for more than 10s. Registering a brand-new folder
/// wakes the sampler immediately so directory switches update promptly.
pub fn poll_folder_procs(folder: &str, pane_roots: &[ShellPanePid]) -> FolderProcSnapshot {
    if folder.is_empty() {
        return FolderProcSnapshot::default();
    }

    let watcher = FOLDER_PROC_WATCHER.get_or_init(FolderProcWatcher::new);
    let now = Instant::now();
    let mut should_wake = false;

    if let Ok(mut state) = watcher.watch.lock() {
        if let Some(entry) = state.folders.get_mut(folder) {
            if now.duration_since(entry.last_polled) > FOLDER_POLL_ACTIVE_TTL {
                should_wake = true;
            }
            entry.last_polled = now;
            if entry.pane_roots.as_slice() != pane_roots {
                entry.pane_roots.clear();
                entry.pane_roots.extend_from_slice(pane_roots);
            }
            if should_wake {
                state.wake_seq = state.wake_seq.wrapping_add(1);
            }
        } else {
            // Evict the least-recently-polled folder when the watch table reaches its cap.
            if state.folders.len() >= MAX_WATCHED_FOLDERS {
                if let Some(oldest_key) = state
                    .folders
                    .iter()
                    .min_by_key(|(_, v)| v.last_polled)
                    .map(|(k, _)| k.clone())
                {
                    state.folders.remove(&oldest_key);
                }
            }
            state.folders.insert(
                folder.to_owned(),
                WatchedFolder {
                    pane_roots: pane_roots.to_vec(),
                    last_polled: now,
                },
            );
            state.wake_seq = state.wake_seq.wrapping_add(1);
            should_wake = true;
        }
    }

    {
        let mut started = FOLDER_PROC_WORKER_STARTED.lock().unwrap_or_else(|e| e.into_inner());
        if !*started {
            match std::thread::Builder::new()
                .name("blaze-folder-procs".to_owned())
                .spawn(folder_proc_worker_loop)
            {
                Ok(_) => *started = true,
                Err(e) => eprintln!("blaze-shell: cannot start folder sampler: {e}"),
            }
        }
    }

    if should_wake {
        watcher.wake.notify_one();
    }

    if let Ok(cache) = watcher.cache.lock() {
        if let Some(snap) = cache.get(folder) {
            return snap.clone();
        }
    }

    FolderProcSnapshot {
        folder: folder.to_owned(),
        ..FolderProcSnapshot::default()
    }
}

fn folder_proc_worker_loop() {
    let alloc = Alloc::global();
    let mut engine = SysMonEngine::new_in(alloc);
    let own_pid = std::process::id();

    loop {
        let Some(watcher) = FOLDER_PROC_WATCHER.get() else {
            return;
        };

        // Snapshot recently-polled folders and park cleanly when nothing has been polled for 10s.
        let (active, observed_wake_seq): (Vec<(String, Vec<ShellPanePid>)>, u64) = {
            let Ok(mut state) = watcher.watch.lock() else {
                return;
            };
            let now = Instant::now();
            state
                .folders
                .retain(|_, w| now.duration_since(w.last_polled) <= FOLDER_POLL_ACTIVE_TTL);

            if state.folders.is_empty() {
                let seq = state.wake_seq;
                let Ok((awake, _)) = watcher.wake.wait_timeout_while(
                    state,
                    FOLDER_IDLE_WAIT,
                    |s| s.wake_seq == seq && s.folders.is_empty(),
                ) else {
                    return;
                };
                state = awake;
                let now = Instant::now();
                state
                    .folders
                    .retain(|_, w| now.duration_since(w.last_polled) <= FOLDER_POLL_ACTIVE_TTL);
                if state.folders.is_empty() {
                    continue;
                }
            }
            let list = state
                .folders
                .iter()
                .take(MAX_WATCHED_FOLDERS)
                .map(|(k, v)| (k.clone(), v.pane_roots.clone()))
                .collect();
            (list, state.wake_seq)
        };

        let raw = sample_snapshot(alloc);
        engine.ingest(raw);

        let mut updated: Vec<(String, FolderProcSnapshot)> =
            Vec::with_capacity(active.len().min(MAX_WATCHED_FOLDERS));
        for (folder, roots) in &active {
            let summary = with alloc = alloc { engine.folder_processes_in(folder, own_pid, roots) };
            let mut items = Vec::with_capacity(summary.entries.len().min(256));
            for entry in summary.entries.iter() {
                let app_icon_path = entry
                    .app_bundle_path
                    .as_ref()
                    .and_then(|p| lookup_or_cache_app_icon(p.as_str()));
                let origin_app_icon_path = entry
                    .origin_app_bundle_path
                    .as_ref()
                    .and_then(|p| lookup_or_cache_app_icon(p.as_str()));
                let cmdline = read_proc_cmdline(entry.pid);
                items.push(FolderProcItem {
                    pid: entry.pid,
                    ppid: entry.ppid,
                    name: entry.name.as_str().to_owned(),
                    cwd: entry.cwd.as_str().to_owned(),
                    rel_dir: entry.rel_dir.as_str().to_owned(),
                    exe_path: entry.exe_path.as_str().to_owned(),
                    cmdline,
                    parent_name: entry.parent_name.as_str().to_owned(),
                    app_icon_path,
                    origin_app_name: entry.origin_app_name.as_str().to_owned(),
                    origin_app_icon_path,
                    origin_chain: entry.origin_chain.as_str().to_owned(),
                    cpu_pct: entry.cpu_pct,
                    gpu_pct: entry.gpu_pct,
                    mem_bytes: entry.mem_bytes,
                    threads: entry.threads,
                    uptime_secs: entry.uptime_secs,
                    is_hot: entry.is_hot,
                    via_descendant: entry.via_descendant,
                    shell_pane: entry.shell_pane.clone(),
                });
            }
            updated.push((
                folder.clone(),
                FolderProcSnapshot {
                    folder: summary.folder.as_str().to_owned(),
                    items,
                    total_cpu_pct: summary.total_cpu_pct,
                    total_gpu_pct: summary.total_gpu_pct,
                    total_mem_bytes: summary.total_mem_bytes,
                    is_hot: summary.is_hot,
                    primary_name: summary.primary_name.as_str().to_owned(),
                },
            ));
            summary.drop_with(alloc);
        }

        if let Ok(mut cache) = watcher.cache.lock() {
            cache.retain(|k, _| active.iter().any(|(af, _)| af == k));
            for (k, v) in updated {
                cache.insert(k, v);
            }
        }
        FOLDER_PROC_REVISION.fetch_add(1, Ordering::Release);

        // Sleep 1.4s between ticks, waking immediately if a brand-new folder is registered.
        let Ok(state) = watcher.watch.lock() else { return };
        if watcher.wake.wait_timeout_while(state, FOLDER_SAMPLE_INTERVAL, |s| {
            s.wake_seq == observed_wake_seq
        }).is_err() {
            return;
        }
    }
}

#[cfg(target_os = "macos")]
mod macos {
    use std::collections::HashMap;
    use core::ffi::{c_char, c_void};
    use core::mem::size_of;
    use std::path::Path;
    use core::ptr::{NonNull, null, null_mut};
    use std::sync::OnceLock;
    use std::time::{SystemTime, UNIX_EPOCH};

    use blaze_own::{Alloc, cap};
    use blaze_sys::macos_proc;
    use blaze_sysmon::{
        CoreTicks, RawGpuSample, RawMemSample, RawProcess, extract_app_bundle_path,
    };
    use blaze_objc::{Id, cls, msg0, msg1, msg3, pool, sel};
    use crate::graphics::{
        CGBitmapContextCreate, CGColorSpaceCreateDeviceRGB, CGContext, CGContextDrawImage,
        CGContextSetInterpolationQuality, CGImage, CGPoint, CGRect, CGSize, CFString,
        CFStringGetLength, Cf, CFArray, CFArrayGetCount, CFArrayGetValueAtIndex, CFType,
        CFDictionary as Properties, CFGetTypeID, CFNumber, CFNumberGetTypeID, CFNumberGetValue,
    };

    use super::{PROCARGS2_MAX_LEN, parse_creator_pid, parse_kern_procargs2};

    // -------------------------------------------------------------------------
    // Buffer caps and Apple Framework UI/GPU constants
    // -------------------------------------------------------------------------

    const MAX_CPU_CORES: usize = 512;
    const PROCARGS2_STACK_LEN: usize = 8192;
    const MAXPATHLEN: usize = 1024;
    const PROC_PIDPATHINFO_MAXSIZE: usize = 4096;

    const KERN_SUCCESS: i32 = 0;
    const K_IO_MAIN_PORT_DEFAULT: u32 = 0;
    const K_CF_STRING_ENCODING_UTF8: u32 = 0x0800_0100;

    /// kCGImageAlphaPremultipliedLast with the default byte order.
    const K_CG_BITMAP_RGBA8_PREMULTIPLIED: u32 = 1;
    /// Target Retina @2x icon canvas (48×48 device pixels for 24×24 pt slots).
    const ICON_RETINA_PX: u16 = 48;

    #[repr(C)]
    struct Data([u8; 0]);
    #[repr(C)]
    struct Destination([u8; 0]);

    // SAFETY: CFIndex and CFNumberType are signed machine words, CFTypeID is
    // unsigned and Boolean is an unsigned byte. Get results borrow the container.
    #[link(name = "CoreFoundation", kind = "framework")]
    unsafe extern "C" {
        fn CFArrayGetTypeID() -> usize;
        fn CFStringGetTypeID() -> usize;
        fn CFStringGetMaximumSizeForEncoding(length: isize, encoding: u32) -> isize;
        fn CFStringGetCString(s: &CFString, buffer: *mut c_char, size: isize, encoding: u32) -> u8;
        fn CFDataCreateMutable(allocator: *const c_void, capacity: isize) -> Option<NonNull<Data>>;
        fn CFDataGetLength(data: &Data) -> isize;
        fn CFDataGetBytePtr(data: &Data) -> *const u8;
    }

    #[link(name = "AppKit", kind = "framework")]
    unsafe extern "C" {}

    // SAFETY: Create returns a retained snapshot of the bitmap context.
    #[link(name = "CoreGraphics", kind = "framework")]
    unsafe extern "C" {
        fn CGBitmapContextCreateImage(context: &CGContext) -> Option<NonNull<CGImage>>;
    }

    // SAFETY: IOKit uses 32-bit Mach ports, kern_return_t and option bits,
    // and returns a retained property-list dictionary through its out pointer.
    #[link(name = "IOKit", kind = "framework")]
    unsafe extern "C" {
        fn IOServiceMatching(name: *const c_char) -> *mut c_void;
        /// Consumes one reference to `matching` even on failure.
        fn IOServiceGetMatchingServices(
            main_port: u32,
            matching: *mut c_void,
            existing: *mut u32,
        ) -> i32;
        fn IOIteratorNext(iterator: u32) -> u32;
        fn IORegistryEntryCreateCFProperties(
            entry: u32,
            properties: *mut *mut Properties,
            allocator: *const c_void,
            options: u32,
        ) -> i32;
        fn IORegistryEntryGetChildIterator(
            entry: u32,
            plane: *const c_char,
            iterator: *mut u32,
        ) -> i32;
        fn IOObjectRelease(object: u32) -> i32;
    }

    // SAFETY: ImageIO destinations are CF objects. Create returns a nullable
    // owned reference and Finalize returns C bool.
    #[link(name = "ImageIO", kind = "framework")]
    unsafe extern "C" {
        fn CGImageDestinationCreateWithData(
            data: &Data,
            uti_type: &CFString,
            count: usize,
            options: *const c_void,
        ) -> Option<NonNull<Destination>>;
        fn CGImageDestinationAddImage(idst: &Destination, image: &CGImage, properties: *const c_void);
        fn CGImageDestinationFinalize(idst: &Destination) -> bool;
    }

    // -------------------------------------------------------------------------
    // Owned IOKit handles
    // -------------------------------------------------------------------------

    struct IoObjectGuard(u32);
    impl Drop for IoObjectGuard {
        fn drop(&mut self) {
            if self.0 != 0 {
                // SAFETY: `self.0` is an owned `io_object_t` handle from IOKit.
                let status = unsafe { IOObjectRelease(self.0) };
                if status != 0 {
                    use std::io::Write;
                    let _ = writeln!(std::io::stderr(), "blaze-shell: IOObjectRelease({}) failed: {status}", self.0);
                }
            }
        }
    }

    impl IoObjectGuard {
        fn properties(&self) -> Option<Cf<Properties>> {
            let mut raw = null_mut();
            // SAFETY: self owns a live registry entry and raw is a writable out pointer.
            let status = unsafe {
                IORegistryEntryCreateCFProperties(self.0, &raw mut raw, null(), 0)
            };
            if status != KERN_SUCCESS {
                return None;
            }
            // SAFETY: Create returns +1 ownership of a dictionary of CFString
            // keys and property-list objects. Check for null before taking it.
            Some(unsafe { Cf::from_raw(NonNull::new(raw)?) })
        }
    }

    fn property<'a>(dict: &'a Properties, key: &str) -> Option<&'a CFType> {
        // SAFETY: These are immutable IOKit snapshots of string keys and CF values.
        unsafe { dict.property(key) }
    }

    fn property_integer(dict: &Properties, key: &str) -> Option<i64> {
        let item = property(dict, key)?;
        // SAFETY: Check the dynamic type before reading kCFNumberSInt64Type (4).
        unsafe {
            if CFGetTypeID(item) != CFNumberGetTypeID() {
                return None;
            }
            let number = &*core::ptr::from_ref(item).cast::<CFNumber>();
            let mut value = 0i64;
            let ok = CFNumberGetValue(number, 4, (&raw mut value).cast());
            (ok != 0).then_some(value)
        }
    }

    fn usage_entries(dict: &Properties) -> Option<impl Iterator<Item = &Properties>> {
        let item = property(dict, "AppUsage")?;
        // SAFETY: The snapshot owns the immutable array, its count cannot change,
        // and all entries are CF property-list values. Borrow only dictionaries.
        unsafe {
            if CFGetTypeID(item) != CFArrayGetTypeID() {
                return None;
            }
            let array = &*core::ptr::from_ref(item).cast::<CFArray>();
            Some((0..CFArrayGetCount(array)).filter_map(move |index| {
                let value = CFArrayGetValueAtIndex(array, index);
                value.cast::<CFType>().as_ref()?.dictionary()
            }))
        }
    }

    fn property_string(dict: &Properties, key: &str) -> Option<String> {
        let item = property(dict, key)?;
        // SAFETY: Check the runtime type before borrowing from the snapshot.
        let cf = unsafe {
            if CFGetTypeID(item) != CFStringGetTypeID() {
                return None;
            }
            &*core::ptr::from_ref(item).cast::<CFString>()
        };
        let char_len = CFStringGetLength(cf);
        if char_len <= 0 {
            return Some(String::new());
        }
        // SAFETY: char_len is a live CF string length.
        let max_bytes = unsafe { CFStringGetMaximumSizeForEncoding(char_len, K_CF_STRING_ENCODING_UTF8) };
        let capacity = max_bytes.checked_add(1)?;
        let buf_len = usize::try_from(capacity).ok()?;
        if buf_len == 0 || buf_len > 64 * 1024 {
            return None;
        }
        let mut buf = vec![0u8; buf_len];
        // SAFETY: buf provides buf_len writable bytes including the terminator.
        let ok = unsafe {
            CFStringGetCString(cf, buf.as_mut_ptr().cast::<c_char>(), capacity, K_CF_STRING_ENCODING_UTF8) != 0
        };
        if !ok {
            return None;
        }
        let nul = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
        Some(String::from_utf8_lossy(buf.get(..nul)?).into_owned())
    }

    // -------------------------------------------------------------------------
    // Mach timebase (cached once per process)
    // -------------------------------------------------------------------------

    fn cached_mach_timebase() -> (u32, u32) {
        static TIMEBASE: OnceLock<(u32, u32)> = OnceLock::new();
        *TIMEBASE.get_or_init(|| match macos_proc::mach_timebase() {
            Ok(tb) if tb.numer > 0 && tb.denom > 0 => (tb.numer, tb.denom),
            Ok(_) | Err(_) => (1, 1),
        })
    }

    // -------------------------------------------------------------------------
    // 1. Per-core CPU ticks (via `blaze_sys::macos_proc`)
    // -------------------------------------------------------------------------

    pub(super) fn sample_cores() -> cap::Vec<CoreTicks> using alloc: Alloc<'_> {
        let mut raw = [const {
            macos_proc::CpuCoreTicks {
                user: 0,
                system: 0,
                idle: 0,
                nice: 0,
            }
        }; MAX_CPU_CORES];
        let Ok(count) = macos_proc::cpu_core_ticks(&mut raw) else {
            return cap::Vec::new();
        };
        let n = count.min(raw.len());
        let mut vec = cap::Vec::with_capacity(n);
        for core in raw.iter().take(n) {
            vec.push(CoreTicks {
                user: u64::from(core.user),
                system: u64::from(core.system),
                idle: u64::from(core.idle),
                nice: u64::from(core.nice),
            });
        }
        vec
    }

    // -------------------------------------------------------------------------
    // 2. Memory, Swap, Uptime, Load Average (via `blaze_sys::macos_proc`)
    // -------------------------------------------------------------------------

    pub(super) fn sample_memory_and_host() -> (RawMemSample, [f32; 3], u64) {
        let mem = match macos_proc::vm_mem_info() {
            Ok(vm) => RawMemSample {
                total_bytes: vm.total_bytes,
                app_bytes: vm.app_bytes,
                wired_bytes: vm.wired_bytes,
                compressed_bytes: vm.compressed_bytes,
                cached_bytes: vm.cached_bytes,
                swap_used_bytes: vm.swap_used_bytes,
                swap_total_bytes: vm.swap_total_bytes,
            },
            Err(_) => RawMemSample {
                total_bytes: 0,
                app_bytes: 0,
                wired_bytes: 0,
                compressed_bytes: 0,
                cached_bytes: 0,
                swap_used_bytes: 0,
                swap_total_bytes: 0,
            },
        };

        let uptime_secs = macos_proc::boot_time_secs()
            .ok()
            .and_then(|boot_secs| {
                let now = SystemTime::now().duration_since(UNIX_EPOCH).ok()?.as_secs();
                Some(now.saturating_sub(boot_secs))
            })
            .unwrap_or(0);

        let load_avg = match macos_proc::load_average() {
            Ok(raw) => raw.map(crate::finite_f32),
            Err(_) => [0.0; 3],
        };

        (mem, load_avg, uptime_secs)
    }

    // -------------------------------------------------------------------------
    // 3. Apple Silicon GPU Telemetry (System + Per-Process via IOKit)
    // -------------------------------------------------------------------------

    pub(super) fn sample_macos_gpu() -> (RawGpuSample, HashMap<u32, (u64, u32)>)
        using alloc: Alloc<'_>
    {
        let mut gpu = RawGpuSample::empty();
        let mut gpu_by_pid: HashMap<u32, (u64, u32)> = HashMap::new();

        // SAFETY: `c"IOAccelerator"` is a valid NUL-terminated C string.
        let matching = unsafe { IOServiceMatching(c"IOAccelerator".as_ptr()) };
        if matching.is_null() {
            return (gpu, gpu_by_pid);
        }

        let mut raw_iter: u32 = 0;
        // SAFETY: `IOServiceGetMatchingServices` always consumes one reference to `matching`.
        let kr = unsafe {
            IOServiceGetMatchingServices(K_IO_MAIN_PORT_DEFAULT, matching, &raw mut raw_iter)
        };
        if kr != KERN_SUCCESS || raw_iter == 0 {
            return (gpu, gpu_by_pid);
        }
        let iter = IoObjectGuard(raw_iter);
        let mut primary_filled = false;

        loop {
            // SAFETY: `iter.0` is an active `io_iterator_t`.
            let raw_service = unsafe { IOIteratorNext(iter.0) };
            if raw_service == 0 {
                break;
            }
            let service = IoObjectGuard(raw_service);

            // Read accelerator-level properties (model, gpu-core-count, PerformanceStatistics).
            if !primary_filled {
                if let Some(props) = service.properties() {
                    if let Some(model) = property_string(&props, "model") {
                        gpu.model.clear();
                        gpu.model.push_str(&model);
                    }
                    if let Some(cores) = property_integer(&props, "gpu-core-count")
                        .filter(|&cores| cores > 0)
                    {
                        gpu.core_count = u32::try_from(cores).unwrap_or(u32::MAX);
                    }
                    if let Some(stats) = property(&props, "PerformanceStatistics")
                        .and_then(CFType::dictionary)
                    {
                        let percent = |key: &str| property(stats, key).and_then(CFType::number);
                        let bytes = |key: &str| property_integer(stats, key)
                            .and_then(|v| u64::try_from(v).ok());
                        if let Some(v) = percent("Device Utilization %") {
                            gpu.device_util_pct = crate::finite_f32(v);
                        }
                        if let Some(v) = percent("Renderer Utilization %") {
                            gpu.renderer_util_pct = crate::finite_f32(v);
                        }
                        if let Some(v) = percent("Tiler Utilization %") {
                            gpu.tiler_util_pct = crate::finite_f32(v);
                        }
                        if let Some(v) = bytes("In use system memory") {
                            gpu.vram_in_use_bytes = v;
                        }
                        if let Some(v) = bytes("Alloc system memory") {
                            gpu.vram_alloc_bytes = v;
                        }
                    }
                    primary_filled = !gpu.model.as_str().is_empty() || gpu.core_count > 0;
                }
            }

            // Walk `AGXDeviceUserClient` children to accumulate per-PID GPU time & command queues.
            let mut raw_child_iter: u32 = 0;
            // SAFETY: `service.0` is a valid registry entry and `c"IOService"` is NUL-terminated.
            let ckr = unsafe {
                IORegistryEntryGetChildIterator(
                    service.0,
                    c"IOService".as_ptr(),
                    &raw mut raw_child_iter,
                )
            };
            if ckr == KERN_SUCCESS && raw_child_iter != 0 {
                let child_iter = IoObjectGuard(raw_child_iter);
                loop {
                    // SAFETY: `child_iter.0` is an active `io_iterator_t`.
                    let raw_child = unsafe { IOIteratorNext(child_iter.0) };
                    if raw_child == 0 {
                        break;
                    }
                    let child = IoObjectGuard(raw_child);

                    let Some(cprops) = child.properties() else {
                        continue;
                    };
                    let Some(creator) = property_string(&cprops, "IOUserClientCreator") else {
                        continue;
                    };
                    let Some(pid) = parse_creator_pid(&creator) else {
                        continue;
                    };
                    let queues = property_integer(&cprops, "CommandQueueCount")
                        .filter(|&v| v > 0)
                        .map_or(0u32, |v| u32::try_from(v).unwrap_or(u32::MAX));

                    let mut client_gpu_ns: u64 = 0;
                    if let Some(entries) = usage_entries(&cprops) {
                        for values in entries {
                            if let Some(ns) = property_integer(values, "accumulatedGPUTime")
                                .and_then(|ns| u64::try_from(ns).ok())
                            {
                                client_gpu_ns = client_gpu_ns.saturating_add(ns);
                            }
                        }
                    }

                    let entry = gpu_by_pid.entry(pid).or_insert((0, 0));
                    entry.0 = entry.0.saturating_add(client_gpu_ns);
                    entry.1 = entry.1.saturating_add(queues);
                }
            }
        }

        (gpu, gpu_by_pid)
    }

    // -------------------------------------------------------------------------
    // 4. Processes via `blaze_sys::macos_proc`
    // -------------------------------------------------------------------------

    fn c_bytes_to_str(bytes: &[u8]) -> &str {
        let nul = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
        core::str::from_utf8(bytes.get(..nul).unwrap_or_default()).unwrap_or("")
    }

    pub(super) fn sample_processes(
        gpu_by_pid: &HashMap<u32, (u64, u32)>,
    ) -> cap::Vec<RawProcess> using alloc: Alloc<'_> {
        let (tb_numer, tb_denom) = cached_mach_timebase();
        let to_ns = |ticks: u64| {
            macos_proc::ticks_to_ns(
                ticks,
                macos_proc::MachTimebase {
                    numer: tb_numer,
                    denom: tb_denom,
                },
            )
        };

        let Ok(estimated) = macos_proc::count_all_pids() else {
            return cap::Vec::new();
        };
        if estimated == 0 {
            return cap::Vec::new();
        }

        let cap = estimated.saturating_add(128).min(65_536);
        let mut pids = vec![0i32; cap];
        let Ok(actual_count) = macos_proc::list_all_pids(&mut pids) else {
            return cap::Vec::new();
        };
        if actual_count == 0 {
            return cap::Vec::new();
        }
        let count = actual_count.min(pids.len());

        let mut out = cap::Vec::with_capacity(count);
        let mut path_buf = [0u8; PROC_PIDPATHINFO_MAXSIZE];
        let mut cwd_buf = [0u8; MAXPATHLEN];

        for &raw_pid in pids.iter().take(count) {
            // Skip PID 0 (`kernel_task`) and PID 1 (`launchd`) so top-level apps sit cleanly at
            // depth 0 in `top` while root bridge processes like `/usr/bin/login` stay in the tree.
            if raw_pid <= 1 {
                continue;
            }
            let pid = raw_pid.unsigned_abs();

            // Keep the selected kernel record alive while borrowing its name.
            let bsd_info = macos_proc::proc_bsd_info(raw_pid);
            let kinfo_basic;
            let (proc_pid, ppid, uid, start_time_secs, bsd_name, bsd_comm, trunc_cap) =
                match &bsd_info {
                    Ok(bsd) => (
                        bsd.pid,
                        bsd.ppid,
                        bsd.uid,
                        bsd.start_time_secs,
                        core::str::from_utf8(bsd.name_bytes()).unwrap_or(""),
                        c_bytes_to_str(&bsd.comm),
                        31usize,
                    ),
                    Err(_) => {
                        kinfo_basic = macos_proc::proc_kinfo_basic(raw_pid);
                        let Ok(ki) = &kinfo_basic else { continue };
                        (
                            ki.pid,
                            ki.ppid,
                            0,
                            ki.start_time_secs,
                            core::str::from_utf8(ki.name_bytes()).unwrap_or(""),
                            "",
                            16usize,
                        )
                    }
                };

            // Executable path & `.app` bundle path.
            let exe_path_str = match macos_proc::proc_exe_path(raw_pid, &mut path_buf) {
                Ok(0) | Err(_) => String::new(),
                Ok(len) => {
                    String::from_utf8_lossy(path_buf.get(..len).unwrap_or_default()).into_owned()
                }
            };
            let app_bundle_path =
                extract_app_bundle_path(&exe_path_str).map(|s| cap::String::from_str(s));

            // Prefer `pbi_name` (32 chars) over `pbi_comm` (16 chars); if the kernel name hit its
            // truncation cap and the executable basename extends it, use the full basename.
            let exe_basename = Path::new(&exe_path_str)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("");
            let chosen_name = if !bsd_name.is_empty() {
                if bsd_name.len() >= trunc_cap && exe_basename.starts_with(bsd_name) {
                    exe_basename
                } else {
                    bsd_name
                }
            } else if !bsd_comm.is_empty() {
                bsd_comm
            } else {
                exe_basename
            };
            let chosen_name = super::friendly_versioned_exe_name(chosen_name, &exe_path_str);

            // Task info (thread count, plus fallback RSS & CPU ticks when `proc_pid_rusage` gets EPERM).
            let task_info = macos_proc::proc_task_info(raw_pid).ok();
            let threads = task_info.as_ref().map_or(0, |t| t.threads);

            // Preferred Activity Monitor metrics via `proc_rusage_v4`.
            let (cpu_time_ns, mem_bytes, disk_read_bytes, disk_write_bytes) =
                if let Ok(ru) = macos_proc::proc_rusage_v4(raw_pid) {
                    let ticks = ru.user_time.saturating_add(ru.system_time);
                    (
                        to_ns(ticks),
                        ru.phys_footprint,
                        ru.disk_read_bytes,
                        ru.disk_write_bytes,
                    )
                } else if let Some(ref task) = task_info {
                    // Unprivileged fallback for root/other-UID processes where `proc_pid_rusage`
                    // returns EPERM but `PROC_PIDTASKINFO` still succeeded.
                    let ticks = task.total_user.saturating_add(task.total_system);
                    (to_ns(ticks), task.resident_size, 0, 0)
                } else {
                    (0, 0, 0, 0)
                };

            let (gpu_time_ns, gpu_queues) = gpu_by_pid.get(&pid).copied().unwrap_or((0, 0));

            // Process current working directory. Kernel / other-UID processes may return EPERM,
            // leaving `cwd` empty.
            let cwd = match macos_proc::proc_cwd(raw_pid, &mut cwd_buf) {
                Ok(0) | Err(_) => cap::String::new(),
                Ok(len) => {
                    cap::String::from_str(c_bytes_to_str(cwd_buf.get(..len).unwrap_or_default()))
                }
            };

            out.push(RawProcess {
                pid: proc_pid,
                ppid,
                uid,
                name: cap::String::from_str(chosen_name),
                exe_path: cap::String::from_str(&exe_path_str),
                cwd,
                app_bundle_path,
                cpu_time_ns,
                gpu_time_ns,
                gpu_queues,
                mem_bytes,
                disk_read_bytes,
                disk_write_bytes,
                threads,
                start_time_secs,
            });
        }

        out
    }

    /// Read a process's command line via `blaze_sys::macos_proc::proc_args2`.
    ///
    /// Uses an 8 KiB stack buffer for typical processes (0 heap allocations) and probes the exact
    /// kernel buffer size first so processes with large environments (> 8 KiB) still parse cleanly
    /// (XNU returns zeroed tail bytes if `oldlen < p_argslen`).
    pub(super) fn read_proc_cmdline(pid: u32) -> String {
        if pid == 0 {
            return String::new();
        }
        let Ok(raw_pid) = i32::try_from(pid) else {
            return String::new();
        };
        let Ok(needed) = macos_proc::proc_args2_len(raw_pid) else {
            return String::new();
        };
        if !(size_of::<i32>()..=PROCARGS2_MAX_LEN).contains(&needed) {
            return String::new();
        }

        if needed <= PROCARGS2_STACK_LEN {
            let mut stack_buf = [0u8; PROCARGS2_STACK_LEN];
            let Ok(size) = macos_proc::proc_args2(raw_pid, &mut stack_buf) else {
                return String::new();
            };
            if size == 0 {
                return String::new();
            }
            parse_kern_procargs2(stack_buf.get(..size).unwrap_or_default())
        } else {
            let mut heap_buf = vec![0u8; needed];
            let Ok(size) = macos_proc::proc_args2(raw_pid, &mut heap_buf) else {
                return String::new();
            };
            if size == 0 {
                return String::new();
            }
            parse_kern_procargs2(heap_buf.get(..size).unwrap_or_default())
        }
    }

    // -------------------------------------------------------------------------
    // 5. macOS `.app` Retina Icon Extraction (NSWorkspace -> 48×48 PNG cache)
    // -------------------------------------------------------------------------

    pub(super) fn render_app_icon_png_bytes(app_bundle_path: &str) -> Option<Vec<u8>> {
        pool(|| {
            let path = NonNull::new(blaze_objc::ns_string_from_str(app_bundle_path))?;
            let side = f64::from(ICON_RETINA_PX);
            let canvas = CGRect {
                origin: CGPoint { x: 0.0, y: 0.0 },
                size: CGSize { width: side, height: side },
            };
            let mut proposed = canvas;
            // SAFETY: The autorelease pool holds the path and NSImage through drawing.
            // The context and hints are nil. NSImage owns the returned CGImage.
            let cg_img = unsafe {
                let workspace: Id = msg0(cls(c"NSWorkspace"), sel(c"sharedWorkspace"));
                let icon: Id = msg1(workspace, sel(c"iconForFile:"), path.as_ptr());
                let raw: *const CGImage = msg3(
                    icon,
                    sel(c"CGImageForProposedRect:context:hints:"),
                    &raw mut proposed,
                    null_mut::<c_void>(),
                    null_mut::<c_void>(),
                );
                raw.as_ref()?
            };

            let pixels = usize::from(ICON_RETINA_PX);
            // SAFETY: Both Create calls transfer one reference. CoreGraphics
            // allocates the backing store for 48 rows of 48 RGBA8 pixels.
            let ctx = unsafe {
                let cs = Cf::from_raw(CGColorSpaceCreateDeviceRGB()?);
                Cf::from_raw(CGBitmapContextCreate(
                    null_mut(), pixels, pixels, 8, pixels * 4, &cs, K_CG_BITMAP_RGBA8_PREMULTIPLIED,
                )?)
            };
            CGContextSetInterpolationQuality(&ctx, 3); // kCGInterpolationHigh
            CGContextDrawImage(&ctx, canvas, cg_img);
            // SAFETY: Create returns owned references or null.
            let scaled = unsafe { Cf::from_raw(CGBitmapContextCreateImage(&ctx)?) };
            let out_data = unsafe { Cf::from_raw(CFDataCreateMutable(null(), 0)?) };
            let png_uti = CFString::new("public.png")?;
            // SAFETY: the exclusively owned data and PNG type outlive the
            // destination. Create transfers one reference on non-null success.
            let dest = unsafe {
                let raw = CGImageDestinationCreateWithData(&out_data, &png_uti, 1, null())?;
                Cf::from_raw(raw)
            };
            // SAFETY: dest is a live ImageIO destination for exactly one
            // image. scaled remains alive until after finalization.
            let finalized = unsafe {
                CGImageDestinationAddImage(&dest, &scaled, null());
                CGImageDestinationFinalize(&dest)
            };
            drop(dest);
            if !finalized {
                return None;
            }
            // SAFETY: The only writer is gone. The retained data keeps its
            // contiguous byte storage live until after the copy.
            unsafe {
                let len = usize::try_from(CFDataGetLength(&out_data)).ok()?;
                let ptr = CFDataGetBytePtr(&out_data);
                if len == 0 || ptr.is_null() {
                    return None;
                }
                Some(core::slice::from_raw_parts(ptr, len).to_vec())
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{
        SignalError, fnv1a_64_hex, friendly_versioned_exe_name, parse_creator_pid,
        parse_kern_procargs2, send_process_signal,
    };
    #[cfg(target_os = "macos")]
    use super::{DropWith, fs, read_proc_cmdline, sample_snapshot};

    #[test]
    fn parse_creator_pid_extracts_valid_pids_and_rejects_malformed() {
        assert_eq!(parse_creator_pid("pid 465, WindowServer"), Some(465));
        assert_eq!(parse_creator_pid("pid 1"), Some(1));
        assert_eq!(
            parse_creator_pid("  pid 4201, Google Chrome Helper (GPU)"),
            Some(4201)
        );
        assert_eq!(parse_creator_pid("pid 0, kernel_task"), Some(0));
        assert_eq!(parse_creator_pid("WindowServer"), None);
        assert_eq!(parse_creator_pid("pid abc, WindowServer"), None);
        assert_eq!(parse_creator_pid("pid "), None);
        assert_eq!(parse_creator_pid(""), None);
        assert_eq!(parse_creator_pid("pid 99999999999999999999, overflow"), None);
    }

    #[test]
    fn friendly_versioned_exe_name_maps_claude_versions_to_claude() {
        assert_eq!(
            friendly_versioned_exe_name(
                "2.1.332",
                "/Users/me/.local/share/claude/versions/2.1.332"
            ),
            "claude"
        );
        assert_eq!(
            friendly_versioned_exe_name("bun", "/opt/homebrew/bin/bun"),
            "bun"
        );
        assert_eq!(
            friendly_versioned_exe_name("python3.13", "/usr/bin/python3.13"),
            "python3.13"
        );
    }

    #[test]
    fn fnv1a_64_hex_is_deterministic_and_16_chars() {
        let a = fnv1a_64_hex("/System/Applications/Calculator.app");
        let b = fnv1a_64_hex("/System/Applications/Calculator.app");
        let c = fnv1a_64_hex("/Applications/Safari.app");
        assert_eq!(a, b);
        assert_ne!(a, c);
        assert_eq!(a.len(), 16);
        assert!(a.bytes().all(|b| b.is_ascii_hexdigit()));
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn mach_ticks_to_ns_handles_large_values_without_overflow() {
        use blaze_sys::macos_proc::{MachTimebase, ticks_to_ns};

        // Apple Silicon 24 MHz counter: numer=125, denom=3.
        assert_eq!(ticks_to_ns(3, MachTimebase { numer: 125, denom: 3 }), 125);
        assert_eq!(
            ticks_to_ns(24_000_000, MachTimebase { numer: 125, denom: 3 }),
            1_000_000_000
        );
        // Large tick count that would overflow u64 * 125 without u128 intermediate math.
        let huge_ticks = u64::MAX / 10;
        assert_eq!(
            ticks_to_ns(huge_ticks, MachTimebase { numer: 125, denom: 3 }),
            u64::MAX
        );
    }

    #[test]
    fn send_process_signal_refuses_pid_zero() {
        assert!(send_process_signal(0, false) == Err(SignalError::PidZero));
        assert!(send_process_signal(0, true) == Err(SignalError::PidZero));
        assert!(send_process_signal(u32::MAX, true) == Err(SignalError::PidOutOfRange { pid: u32::MAX }));
    }

    #[test]
    fn parse_kern_procargs2_extracts_argv_basenames_and_truncates() {
        fn build_procargs2(
            argc: i32,
            exec_path: &str,
            pad_nuls: usize,
            argv: &[&str],
            envp: &[&str],
        ) -> Vec<u8> {
            let mut out = Vec::new();
            out.extend_from_slice(&argc.to_ne_bytes());
            out.extend_from_slice(exec_path.as_bytes());
            out.extend(core::iter::repeat(0u8).take(pad_nuls.max(1)));
            for arg in argv {
                out.extend_from_slice(arg.as_bytes());
                out.push(0);
            }
            for env in envp {
                out.extend_from_slice(env.as_bytes());
                out.push(0);
            }
            out
        }

        // Standard macOS layout: argv[0] path compacted to basename, NUL padding skipped, envp ignored.
        let buf = build_procargs2(
            2,
            "/opt/homebrew/bin/nu",
            5,
            &["/opt/homebrew/bin/nu", "--login"],
            &["SECRET_TOKEN=must-not-leak"],
        );
        assert_eq!(parse_kern_procargs2(&buf), "nu --login");

        // Empty args are skipped while still counting toward `argc` so `envp` is never read.
        let buf_empty_arg = build_procargs2(
            3,
            "/usr/bin/cargo",
            3,
            &["/usr/bin/cargo", "", "test"],
            &["HOME=/Users/dev"],
        );
        assert_eq!(parse_kern_procargs2(&buf_empty_arg), "cargo test");

        // Plain argv[0] without slashes stays intact.
        let buf_plain = build_procargs2(2, "/bin/zsh", 1, &["-zsh", "-i"], &[]);
        assert_eq!(parse_kern_procargs2(&buf_plain), "-zsh -i");

        // Long command line (including multi-byte UTF-8) truncates cleanly to <= 120 chars.
        let long_arg = "α".repeat(150);
        let buf_long = build_procargs2(2, "/usr/bin/python3", 2, &["/usr/bin/python3", &long_arg], &[]);
        let parsed_long = parse_kern_procargs2(&buf_long);
        assert!(parsed_long.chars().count() <= 120);
        assert!(parsed_long.starts_with("python3 "));
        assert!(parsed_long.ends_with('…'));

        // `argc` above 64 is clamped cleanly without panicking.
        let many_args: Vec<&str> = core::iter::once("/usr/bin/tool")
            .chain(core::iter::repeat("x").take(80))
            .collect();
        let buf_many = build_procargs2(100, "/usr/bin/tool", 2, &many_args, &["ENV=1"]);
        let parsed_many = parse_kern_procargs2(&buf_many);
        assert!(parsed_many.chars().count() <= 120);
        assert!(parsed_many.starts_with("tool x x"));

        // Malformed / short / non-positive-argc inputs return empty string.
        assert_eq!(parse_kern_procargs2(&[]), "");
        assert_eq!(parse_kern_procargs2(&[1, 0, 0]), "");
        assert_eq!(
            parse_kern_procargs2(&build_procargs2(0, "/bin/sh", 2, &["/bin/sh"], &["A=1"])),
            ""
        );
        assert_eq!(
            parse_kern_procargs2(&build_procargs2(-3, "/bin/sh", 2, &["/bin/sh"], &[])),
            ""
        );
        assert_eq!(parse_kern_procargs2(&[1, 0, 0, 0, b'/', b'a']), "");
        assert_eq!(parse_kern_procargs2(&[1, 0, 0, 0, 0, 0, 0, 0]), "");
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn read_proc_cmdline_returns_current_process_cmdline() {
        let cmdline = read_proc_cmdline(std::process::id());
        assert!(
            !cmdline.is_empty(),
            "expected KERN_PROCARGS2 to return non-empty cmdline for current process"
        );
        assert!(cmdline.chars().count() <= 120);
        assert!(read_proc_cmdline(0).is_empty());
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn live_sample_snapshot_populates_real_host_telemetry() {
        let alloc = blaze_own::testing::heap().alloc();
        let s1 = sample_snapshot(alloc);
        let s2 = sample_snapshot(alloc);

        assert!(s2.timestamp_ns >= s1.timestamp_ns, "timestamp must be monotonic");
        assert!(s1.wall_time_secs > 0, "expected non-zero Unix wall time");
        assert!(!s1.cores.is_empty(), "expected at least one CPU core");
        assert!(s1.mem.total_bytes > 0, "expected non-zero total RAM");
        assert!(s1.uptime_secs > 0, "expected non-zero host uptime");

        let my_pid = std::process::id();
        let Some(me) = s1.processes.iter().find(|p| p.pid == my_pid) else {
            panic!("expected current test process in process list");
        };
        assert!(
            me.start_time_secs > 0 && me.start_time_secs <= s1.wall_time_secs.saturating_add(1),
            "expected valid pbi_start_tvsec for current process"
        );
        assert!(
            !me.cwd.as_str().is_empty(),
            "expected PROC_PIDVNODEPATHINFO to populate current process cwd"
        );
        if let Ok(expected) = std::env::current_dir().and_then(fs::canonicalize) {
            if let Ok(actual) = fs::canonicalize(me.cwd.as_str()) {
                assert_eq!(
                    actual, expected,
                    "current process cwd from PROC_PIDVNODEPATHINFO should match current_dir"
                );
            }
        }
        s2.drop_with(alloc);
        s1.drop_with(alloc);
    }
}
