//! Tier-2 confined native proc-macro host (`NativeBinServer` and `NativeBinPool`).
//!
//! Runs Blaze-compiled standalone native proc-macro executables (`native.bin`, zero `rustc`, zero
//! `rust-analyzer-proc-macro-srv`, zero `dlopen`) inside a read-only OS sandbox (Landlock +
//! seccomp on Linux via `bstd::procs::hermetic::start_served_read_only` ->
//! `Spawner::start_served_confined`; Seatbelt on macOS) over inherited `CHILD_FD` (fd 3), speaking
//! the bounded binary protocol in [`crate::native_bin_proto`] and driving
//! [`crate::server::Server`] identically to the wasm64 host (`host.rs`).

#![expect(
    clippy::disallowed_types,
    reason = "a std Mutex and Condvar bound concurrent one-shot worker slots across expansion threads, matching hook.rs and host.rs"
)]

use core::{fmt, time::Duration};
use std::{
    path::Path,
    sync::{Condvar, Mutex},
    thread,
};

use blaze_core::{
    linked::channel::{Channel, ChannelError, Message as ChanMessage, PREFIX},
    wait::{Clock, Deadline},
};
use blaze_expand::{Edition, ProcCall, ProcLimit, Produced, ReadAnswer, ReadKind, Reads};
use blaze_own::{AString, AVec, Alloc, Arc as OwnArc, Share as _, SharedAlloc, String as OwnString, Vec as OwnVec};
use bstd::{
    fs::{Dir, ReadWrite},
    io::Io,
    mem::TASK_FRAME,
    procs::{
        Input, Output, ParentDeath, RunChild as _, RunError, RunSpec, Served, Streams,
        Waited as RunWaited,
        hermetic::{Budget, Fault, Over, Stop, check_served_budget},
    },
    sync::PublishOnce,
};
#[cfg(target_os = "linux")]
use bstd::procs::hermetic::{VerifiedExec, start_served_read_only_with_exec};

use crate::{
    host::{CallError, Limits},
    module::Exported,
    native_bin_proto::{
        ChildMsg, HostMsg, MAGIC, MAX_DISPATCHES, MAX_FRAME_BYTES, PROTO_VERSION, ProtoError,
        decode_child_body, encode_host_frame, validate_hello,
    },
    sandbox::{
        Files, MaterializedCheck, Package, Sandbox, SnapshotOutcome, SnapshotThreads,
        snapshot_disk_tree, verify_materialized_listed_tree,
    },
    server::{Outcome, ProduceError, Server, ServerError, Tracked},
};

/// Default handshake timeout when launching a confined `native.bin` worker.
pub const DEFAULT_HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(10);

/// Default per-expansion wall-clock timeout.
pub const DEFAULT_CALL_TIMEOUT: Duration = Duration::from_secs(60);

/// Default maximum concurrent one-shot confined workers executing simultaneously.
pub const DEFAULT_MAX_WORKERS: usize = 16;

/// Default process-lifetime CPU limit (`RLIMIT_CPU`) for a one-shot confined worker.
pub const DEFAULT_WORKER_CPU_BUDGET: Duration = Duration::from_secs(300);

/// Default process-lifetime virtual address space limit (`RLIMIT_AS`, 8 GiB) for multi-threaded
/// workers (e.g. `tokio`/`mio` running local offline tasks).
pub const DEFAULT_WORKER_MEMORY_BUDGET: u64 = 8 << 30;

/// Maximum filesystem entries snapshotted into [`Reads`] per expansion across granted read-only
/// roots before marking the expansion uncacheable (rule 18 & rule 21).
pub const MAX_GRANTED_SNAPSHOT_ENTRIES: usize = 16_384;

/// Maximum bytes streamed from any single regular file during a granted-root snapshot before
/// marking the expansion uncacheable (rule 18: bounded memory and I/O).
pub const MAX_GRANTED_SNAPSHOT_FILE_BYTES: u64 = 8 * 1024 * 1024;

/// Maximum cumulative bytes streamed across all files during a granted-root snapshot before
/// marking the expansion uncacheable (rule 18: bounded memory and I/O).
pub const MAX_GRANTED_SNAPSHOT_TOTAL_BYTES: u64 = 64 * 1024 * 1024;

/// Sentinel [`ReadKind::ProcMacro`] subject attached to [`Produced::reads`] whenever a confined
/// `native.bin` expansion is uncacheable (snapshot cap exceeded, FIFO/special file, symlink
/// escape, or mid-expansion workspace file mutation). Because `blaze-expand`'s `Reads::askable()`
/// rejects any `ReadKind::ProcMacro` read and `answer_now` rejects this subject as unknown,
/// neither `blaze-expand`/`blaze-scope` nor `ProcMacros` can ever persist or reuse an uncacheable
/// expansion (rule 21).
pub const UNCACHEABLE_SUBJECT: &str = "uncacheable:native-bin";

/// Output of one Tier-2 `native.bin` expansion, together with whether its granted-tree read
/// snapshot completed within bounds and is therefore safe to persist in the expansion cache.
pub struct NativeBinExpand<'a> {
    pub produced: Produced<'a>,
    pub cacheable: bool,
}

/// Configuration bounds for [`NativeBinServer`] and [`NativeBinPool`].
#[derive(Clone, Copy, Debug)]
pub struct NativeBinConfig {
    pub handshake_timeout: Duration,
    pub call_timeout: Duration,
    pub max_frame_bytes: u32,
    pub max_dispatches: u64,
    pub max_workers: usize,
    pub worker_budget: Budget,
    pub snapshot_max_entries: usize,
    pub snapshot_max_file_bytes: u64,
    pub snapshot_max_total_bytes: u64,
}

impl NativeBinConfig {
    pub const STANDARD: Self = Self {
        handshake_timeout: DEFAULT_HANDSHAKE_TIMEOUT,
        call_timeout: DEFAULT_CALL_TIMEOUT,
        max_frame_bytes: MAX_FRAME_BYTES,
        max_dispatches: MAX_DISPATCHES,
        max_workers: DEFAULT_MAX_WORKERS,
        worker_budget: Budget {
            cpu: DEFAULT_WORKER_CPU_BUDGET,
            memory: DEFAULT_WORKER_MEMORY_BUDGET,
            steps: None,
        },
        snapshot_max_entries: MAX_GRANTED_SNAPSHOT_ENTRIES,
        snapshot_max_file_bytes: MAX_GRANTED_SNAPSHOT_FILE_BYTES,
        snapshot_max_total_bytes: MAX_GRANTED_SNAPSHOT_TOTAL_BYTES,
    };
}

/// Real host read-only paths corresponding to the virtual package mount, used to answer
/// `CARGO_MANIFEST_DIR` / `CARGO_MANIFEST_PATH` / `CurrentDir` for native filesystem reads while
/// still recording machine-independent virtual digests in [`Reads`] (rule 25).
#[derive(Clone, Copy, Default, Debug)]
pub struct NativePaths<'a> {
    pub manifest_dir: Option<&'a str>,
    pub workspace_root: Option<&'a str>,
}

/// Result of receiving one length-prefixed frame from a [`NativeBinTransport`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecvFrame {
    Whole { len: usize },
    Closed,
    Deadline,
}

/// Low-level transport error from a [`NativeBinTransport`].
#[derive(Debug)]
pub enum TransportError {
    Channel(ChannelError),
    Run(RunError),
    Budget(ProcLimit, OwnString<SharedAlloc<'static>>),
}

impl fmt::Display for TransportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TransportError::Channel(err) => write!(f, "{err}"),
            TransportError::Run(err) => write!(f, "{err}"),
            TransportError::Budget(_, why) => f.write_str(why.as_str()),
        }
    }
}

/// Maximum synchronous reap grace after `SIGKILL` before handing an uninterruptible (`D`-state)
/// worker off to the pool's persistent background reaper thread so callers never hang past their
/// deadline.
const MAX_REAP_GRACE: Duration = Duration::from_millis(250);

/// Maximum queued uninterruptible (`D`-state) workers awaiting asynchronous reap before
/// [`NativeBinPool::expand`] refuses new worker spawns (preventing unbounded handle accumulation).
const MAX_STUCK_REAP_QUEUE: usize = 64;

/// Non-blocking poll interval used by the persistent background reaper thread while uninterruptible
/// (`D`-state) workers remain queued.
const REAPER_POLL_INTERVAL: Duration = Duration::from_millis(25);

/// Bidirectional framed IPC transport seam for [`NativeBinServer`].
pub trait NativeBinTransport {
    fn now(&self) -> Duration;

    fn send_frame(&mut self, framed: &[u8], deadline: Deadline) -> Result<(), TransportError>;

    fn recv_frame(
        &mut self,
        into: &mut OwnVec<u8, SharedAlloc<'static>>,
        max_frame: u32,
        deadline: Deadline,
    ) -> Result<RecvFrame, TransportError>;

    fn shutdown_and_reap(self)
    where
        Self: Sized,
    {
        let deadline = Deadline::after(self.now(), MAX_REAP_GRACE);
        self.shutdown_and_reap_by(deadline);
    }

    fn shutdown_and_reap_by(self, deadline: Deadline);
}

/// Non-blocking reap seam for the persistent pool-owned asynchronous reaper.
trait Reapable: Send + 'static {
    /// Polls once without blocking (`Deadline::after(now, ZERO)`). Returns `None` once the worker
    /// has exited and been reaped, or `Some(self)` if it is still uninterruptible (`D`-state).
    fn try_reap(self) -> Option<Self>
    where
        Self: Sized;
}

impl Reapable for Served {
    fn try_reap(self) -> Option<Self> {
        let now = self.now();
        match self.kill_by(Deadline::after(now, Duration::ZERO)) {
            Ok(RunWaited::Running(stuck)) => Some(stuck),
            Ok(RunWaited::Ended(_)) | Err(_) => None,
        }
    }
}

struct PoolState<T: Reapable> {
    core: PoolCore,
    stuck_reaps: OwnVec<T, SharedAlloc<'static>>,
    reaper_running: bool,
    pool_dropped: bool,
    #[cfg(test)]
    fail_spawn: bool,
}

struct PoolShared<T: Reapable> {
    state: Mutex<PoolState<T>>,
    slot_ready: Condvar,
    reaper_wake: Condvar,
}

impl<T: Reapable> PoolShared<T> {
    fn new(max_workers: usize) -> OwnArc<Self, SharedAlloc<'static>> {
        let shared = native_shared_alloc();
        OwnArc::new_in(
            Self {
                state: Mutex::new(PoolState {
                    core: PoolCore::new(max_workers, PoolPlant::None),
                    stuck_reaps: OwnVec::new_in(shared),
                    reaper_running: false,
                    pool_dropped: false,
                    #[cfg(test)]
                    fail_spawn: false,
                }),
                slot_ready: Condvar::new(),
                reaper_wake: Condvar::new(),
            },
            shared,
        )
    }
}

fn spawn_reaper_thread<T: Reapable>(shared: &OwnArc<PoolShared<T>, SharedAlloc<'static>>) {
    #[cfg(test)]
    {
        if crate::host::lock(&shared.state).fail_spawn {
            crate::host::lock(&shared.state).reaper_running = false;
            return;
        }
    }
    let worker_shared = shared.share();
    let spawned = thread::Builder::new()
        .name("blaze-pm-reaper".into())
        .spawn(move || reaper_loop(worker_shared));
    if spawned.is_err() {
        // Leave all queued handles safely inside `stuck_reaps` (never dropped on caller thread,
        // never leaked via `mem::forget`); later sweeps will reap them non-blockingly and retry
        // starting the background reaper thread.
        crate::host::lock(&shared.state).reaper_running = false;
    }
}

fn reaper_loop<T: Reapable>(shared: OwnArc<PoolShared<T>, SharedAlloc<'static>>) {
    let alloc = native_shared_alloc();
    loop {
        let batch = {
            let mut guard = crate::host::lock(&shared.state);
            if guard.stuck_reaps.is_empty() {
                if guard.pool_dropped {
                    guard.reaper_running = false;
                    return;
                }
                let (mut next, _) = match shared
                    .reaper_wake
                    .wait_timeout(guard, Duration::from_millis(200))
                {
                    Ok(pair) => pair,
                    Err(poisoned) => poisoned.into_inner(),
                };
                if next.stuck_reaps.is_empty() {
                    next.reaper_running = false;
                    return;
                }
                core::mem::replace(&mut next.stuck_reaps, OwnVec::new_in(alloc))
            } else {
                core::mem::replace(&mut guard.stuck_reaps, OwnVec::new_in(alloc))
            }
        };

        let mut remaining = OwnVec::new_in(alloc);
        for item in batch {
            if let Some(still_stuck) = item.try_reap() {
                remaining.push(still_stuck);
            }
        }

        let mut guard = crate::host::lock(&shared.state);
        for item in remaining {
            guard.stuck_reaps.push(item);
        }
        if !guard.stuck_reaps.is_empty() {
            let _ = shared.reaper_wake.wait_timeout(guard, REAPER_POLL_INTERVAL);
        }
    }
}

/// Non-blockingly polls every queued stuck worker, ensures the single persistent reaper thread is
/// running whenever any stuck worker remains, and returns the remaining queued count.
fn sweep_stuck_reaps<T: Reapable>(shared: &OwnArc<PoolShared<T>, SharedAlloc<'static>>) -> usize {
    let alloc = native_shared_alloc();
    let batch = {
        let mut guard = crate::host::lock(&shared.state);
        if guard.stuck_reaps.is_empty() {
            return 0;
        }
        core::mem::replace(&mut guard.stuck_reaps, OwnVec::new_in(alloc))
    };
    let mut still_stuck = OwnVec::new_in(alloc);
    for item in batch {
        if let Some(stuck) = item.try_reap() {
            still_stuck.push(stuck);
        }
    }
    let (count, should_spawn, should_wake) = {
        let mut guard = crate::host::lock(&shared.state);
        for item in still_stuck {
            guard.stuck_reaps.push(item);
        }
        let count = guard.stuck_reaps.len();
        if count == 0 {
            (0, false, false)
        } else if !guard.reaper_running {
            guard.reaper_running = true;
            (count, true, false)
        } else {
            (count, false, true)
        }
    };
    if should_spawn {
        spawn_reaper_thread(shared);
    } else if should_wake {
        shared.reaper_wake.notify_one();
    }
    count
}

/// Retains `stuck` inside `shared.stuck_reaps` BEFORE attempting reaper-thread startup so thread
/// creation failures can never synchronously drop `stuck` on the caller thread or leak it via
/// `mem::forget`.
fn enqueue_stuck_reap<T: Reapable>(
    shared: &OwnArc<PoolShared<T>, SharedAlloc<'static>>,
    stuck: T,
) {
    let (should_spawn, should_wake) = {
        let mut guard = crate::host::lock(&shared.state);
        guard.stuck_reaps.push(stuck);
        if !guard.reaper_running {
            guard.reaper_running = true;
            (true, false)
        } else {
            (false, true)
        }
    };
    if should_spawn {
        spawn_reaper_thread(shared);
    } else if should_wake {
        shared.reaper_wake.notify_one();
    }
}

/// Production transport backed by a confined [`bstd::procs::Served`] child process.
pub struct ServedTransport {
    served: Served,
    budget: Budget,
    reaper: Option<OwnArc<PoolShared<Served>, SharedAlloc<'static>>>,
}

impl ServedTransport {
    pub fn new(served: Served, budget: Budget) -> Self {
        Self { served, budget, reaper: None }
    }

    fn with_reaper(
        mut self,
        reaper: OwnArc<PoolShared<Served>, SharedAlloc<'static>>,
    ) -> Self {
        self.reaper = Some(reaper);
        self
    }

    fn check_budget(&self) -> Result<(), TransportError> {
        match check_served_budget(self.served.id(), self.budget) {
            Ok(_) => Ok(()),
            Err(Fault::Stopped(Stop::Budget(Over::Cpu { used, most }))) => Err(TransportError::Budget(
                ProcLimit::Fuel,
                fmt_err(format_args!("native proc-macro exceeded CPU budget ({used:?} > {most:?})")),
            )),
            Err(Fault::Stopped(Stop::Budget(Over::Memory { used, most }))) => Err(TransportError::Budget(
                ProcLimit::Memory,
                fmt_err(format_args!("native proc-macro exceeded memory budget ({used} > {most} bytes)")),
            )),
            Err(other) => Err(TransportError::Budget(
                ProcLimit::Fuel,
                fmt_err(format_args!("native proc-macro budget check failed: {other:?}")),
            )),
        }
    }
}

impl NativeBinTransport for ServedTransport {
    fn now(&self) -> Duration {
        self.served.now()
    }

    fn send_frame(&mut self, framed: &[u8], deadline: Deadline) -> Result<(), TransportError> {
        self.check_budget()?;
        self.served.send(framed, deadline).map_err(TransportError::Run)
    }

    fn recv_frame(
        &mut self,
        into: &mut OwnVec<u8, SharedAlloc<'static>>,
        max_frame: u32,
        deadline: Deadline,
    ) -> Result<RecvFrame, TransportError> {
        #[cfg(target_os = "macos")]
        {
            const METER_SLICE: Duration = Duration::from_millis(100);
            loop {
                self.check_budget()?;
                let now = self.served.now();
                if deadline.passed(now) {
                    return Ok(RecvFrame::Deadline);
                }
                let slice_end = Deadline::after(now, METER_SLICE).min(deadline);
                match self.served.recv_message(into, max_frame, slice_end) {
                    Ok(ChanMessage::Whole { len }) => {
                        self.check_budget()?;
                        return Ok(RecvFrame::Whole { len });
                    }
                    Ok(ChanMessage::Closed) => return Ok(RecvFrame::Closed),
                    Ok(ChanMessage::Deadline) => {
                        if deadline.passed(self.served.now()) {
                            return Ok(RecvFrame::Deadline);
                        }
                    }
                    Err(err) => return Err(TransportError::Run(err)),
                }
            }
        }
        #[cfg(not(target_os = "macos"))]
        {
            self.check_budget()?;
            match self.served.recv_message(into, max_frame, deadline) {
                Ok(ChanMessage::Whole { len }) => Ok(RecvFrame::Whole { len }),
                Ok(ChanMessage::Closed) => Ok(RecvFrame::Closed),
                Ok(ChanMessage::Deadline) => Ok(RecvFrame::Deadline),
                Err(err) => Err(TransportError::Run(err)),
            }
        }
    }

    fn shutdown_and_reap_by(self, deadline: Deadline) {
        let now = self.served.now();
        let reap_deadline = Deadline::after(now, MAX_REAP_GRACE).min(deadline);
        let reaper = self.reaper;
        match self.served.kill_by(reap_deadline) {
            Ok(RunWaited::Ended(_)) => {}
            Ok(RunWaited::Running(stuck)) => {
                // Worker is still uninterruptible (`D`-state) past `reap_deadline` after `SIGKILL`.
                // Retain it inside the pool's persistent async reaper queue so the caller returns
                // within its deadline without blocking in `waitpid` and without `mem::forget`.
                if let Some(pool_shared) = reaper {
                    enqueue_stuck_reap(&pool_shared, stuck);
                } else {
                    let _ = stuck.kill();
                }
            }
            Err(_) => {}
        }
    }
}

/// In-process transport backed by a raw [`Channel`] and caller-provided [`Clock`] (used for
/// loopback socketpair tests with zero subprocesses).
pub struct ChannelTransport<C: Clock> {
    channel: Channel,
    clock: C,
}

impl<C: Clock> ChannelTransport<C> {
    pub fn new(channel: Channel, clock: C) -> Self {
        Self { channel, clock }
    }
}

impl<C: Clock> NativeBinTransport for ChannelTransport<C> {
    fn now(&self) -> Duration {
        self.clock.now()
    }

    fn send_frame(&mut self, framed: &[u8], deadline: Deadline) -> Result<(), TransportError> {
        self.channel
            .send(framed, deadline, &self.clock)
            .map_err(TransportError::Channel)
    }

    fn recv_frame(
        &mut self,
        into: &mut OwnVec<u8, SharedAlloc<'static>>,
        max_frame: u32,
        deadline: Deadline,
    ) -> Result<RecvFrame, TransportError> {
        match self.channel.recv_message(into, max_frame, deadline, &self.clock) {
            Ok(ChanMessage::Whole { len }) => Ok(RecvFrame::Whole { len }),
            Ok(ChanMessage::Closed) => Ok(RecvFrame::Closed),
            Ok(ChanMessage::Deadline) => Ok(RecvFrame::Deadline),
            Err(err) => Err(TransportError::Channel(err)),
        }
    }

    fn shutdown_and_reap_by(self, _deadline: Deadline) {
        drop(self.channel);
    }
}

fn native_shared_alloc() -> SharedAlloc<'static> {
    SharedAlloc::global()
}

fn is_valid_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
}

struct TransportClock<'a, T: NativeBinTransport>(&'a T);

impl<T: NativeBinTransport> Clock for TransportClock<'_, T> {
    fn now(&self) -> Duration {
        self.0.now()
    }
}

struct BstdClock(bstd::clock::Clock);

impl Clock for BstdClock {
    fn now(&self) -> Duration {
        self.0.now().deadline().get()
    }
}

/// Verified pre-execution snapshot of all granted read-only roots, taken strictly BEFORE spawning
/// any untrusted `native.bin` process so ELF/Mach-O initializers never run against tampered listed
/// trees or un-snapshotted workspace state.
pub struct PreSnapshot {
    reads: Option<OwnVec<crate::sandbox::Read, SharedAlloc<'static>>>,
    is_listed_tree: bool,
}

#[expect(clippy::too_many_arguments, reason = "explicit sandbox, paths, roots, config, timeout, thread pool, and clock")]
fn take_disk_snapshot(
    sandbox: &Sandbox,
    paths: NativePaths<'_>,
    granted_rel_roots: &[&Path],
    cfg: NativeBinConfig,
    timeout: Duration,
    snapshot_threads: Option<&SnapshotThreads>,
    clock: &dyn Clock,
) -> SnapshotOutcome {
    if granted_rel_roots.is_empty() {
        return SnapshotOutcome::Complete(OwnVec::new_in(native_shared_alloc()));
    }
    // For `Files::Listed` / `Files::Repo`, snapshot the ACTUAL materialized directory on disk
    // that the confined worker reads (never just the in-memory listing bytes).
    if matches!(sandbox.package().files, Files::Listed(_) | Files::Repo { .. })
        && let Some(dir) = paths.workspace_root.or(paths.manifest_dir)
    {
        return snapshot_disk_tree(
            Path::new(dir),
            granted_rel_roots,
            cfg.snapshot_max_entries,
            cfg.snapshot_max_file_bytes,
            cfg.snapshot_max_total_bytes,
            Some(timeout),
            snapshot_threads,
            clock,
        );
    }
    sandbox.snapshot_granted_roots(
        granted_rel_roots,
        cfg.snapshot_max_entries,
        cfg.snapshot_max_file_bytes,
        cfg.snapshot_max_total_bytes,
        Some(timeout),
        snapshot_threads,
        clock,
    )
}

fn snapshot_timeout_err() -> CallError {
    CallError::Limit {
        limit: ProcLimit::Fuel,
        why: fmt_err(format_args!("native proc-macro snapshot timed out"))
            .as_str()
            .into(),
    }
}

/// Performs pre-execution granted-tree snapshotting and (for `Files::Listed` / `Files::Repo`)
/// verifies that the actual materialized directory on disk matches the immutable in-memory listing
/// before any worker process is spawned or given `Expand`.
#[expect(clippy::too_many_arguments, reason = "explicit sandbox, paths, roots, config, timeout, thread pool, and clock")]
fn prepare_pre_snapshot(
    sandbox: &Sandbox,
    paths: NativePaths<'_>,
    granted_rel_roots: &[&Path],
    cfg: NativeBinConfig,
    timeout: Duration,
    snapshot_threads: Option<&SnapshotThreads>,
    clock: &dyn Clock,
) -> Result<PreSnapshot, CallError> {
    let deadline = Deadline::after(clock.now(), timeout);
    let remaining = || deadline.left(clock.now());
    let is_listed_tree = !granted_rel_roots.is_empty()
        && matches!(sandbox.package().files, Files::Listed(_) | Files::Repo { .. })
        && paths.workspace_root.or(paths.manifest_dir).is_some();

    let reads = if is_listed_tree {
        let expected_outcome = sandbox.snapshot_granted_roots(
            granted_rel_roots,
            cfg.snapshot_max_entries,
            cfg.snapshot_max_file_bytes,
            cfg.snapshot_max_total_bytes,
            Some(remaining()),
            snapshot_threads,
            clock,
        );
        let disk_outcome = take_disk_snapshot(
            sandbox,
            paths,
            granted_rel_roots,
            cfg,
            remaining(),
            snapshot_threads,
            clock,
        );
        match (expected_outcome, disk_outcome) {
            (SnapshotOutcome::TimedOut, _) | (_, SnapshotOutcome::TimedOut) => {
                return Err(snapshot_timeout_err());
            }
            (SnapshotOutcome::Complete(expected), SnapshotOutcome::Complete(pre)) => {
                if pre != expected {
                    return Err(CallError::Refused(
                        fmt_err(format_args!(
                            "materialized package directory does not match expected package files; refusing native proc-macro execution"
                        ))
                        .as_str()
                        .into(),
                    ));
                }
                Some(pre)
            }
            (SnapshotOutcome::Complete(_), SnapshotOutcome::Uncacheable)
            | (SnapshotOutcome::Uncacheable, SnapshotOutcome::Complete(_)) => {
                return Err(CallError::Refused(
                    fmt_err(format_args!(
                        "materialized package directory failed integrity check against expected package files; refusing native proc-macro execution"
                    ))
                    .as_str()
                    .into(),
                ));
            }
            (SnapshotOutcome::Uncacheable, SnapshotOutcome::Uncacheable) => {
                let Some(disk_dir) = paths.workspace_root.or(paths.manifest_dir) else {
                    return Err(CallError::Refused(
                        fmt_err(format_args!(
                            "materialized package directory missing for listed package; refusing native proc-macro execution"
                        ))
                        .as_str()
                        .into(),
                    ));
                };
                match verify_materialized_listed_tree(
                    Path::new(disk_dir),
                    &sandbox.package().files,
                    Some(remaining()),
                    snapshot_threads,
                    clock,
                ) {
                    MaterializedCheck::Matched => None,
                    MaterializedCheck::TimedOut => return Err(snapshot_timeout_err()),
                    MaterializedCheck::Mismatch => {
                        return Err(CallError::Refused(
                            fmt_err(format_args!(
                                "materialized package directory does not match expected package files; refusing native proc-macro execution"
                            ))
                            .as_str()
                            .into(),
                        ));
                    }
                }
            }
        }
    } else {
        match take_disk_snapshot(
            sandbox,
            paths,
            granted_rel_roots,
            cfg,
            remaining(),
            snapshot_threads,
            clock,
        ) {
            SnapshotOutcome::TimedOut => return Err(snapshot_timeout_err()),
            SnapshotOutcome::Uncacheable => None,
            SnapshotOutcome::Complete(pre) => Some(pre),
        }
    };
    Ok(PreSnapshot { reads, is_listed_tree })
}

#[cfg(target_os = "linux")]
fn verify_and_seal_native_bin(
    root_dir: &Dir<ReadWrite>,
    cx: &bstd::cx::Cx,
    bin_path: &Path,
    expected_sha256: &str,
    alloc: Alloc<'_>,
) -> Result<VerifiedExec, CallError> {
    verify_and_seal_native_bin_with_limit(
        root_dir,
        cx,
        bin_path,
        expected_sha256,
        crate::module::MAX_NATIVE_BIN_BYTES,
        alloc,
    )
}

#[cfg(target_os = "linux")]
fn verify_and_seal_native_bin_with_limit(
    root_dir: &Dir<ReadWrite>,
    cx: &bstd::cx::Cx,
    bin_path: &Path,
    expected_sha256: &str,
    max_bin_bytes: u64,
    alloc: Alloc<'_>,
) -> Result<VerifiedExec, CallError> {
    if !is_valid_sha256_hex(expected_sha256) {
        return Err(CallError::Refused(
            fmt_err(format_args!(
                "invalid expected SHA-256 digest `{expected_sha256}` for native proc-macro binary"
            ))
            .as_str()
            .into(),
        ));
    }
    let Some(bin_str) = bin_path.to_str() else {
        return Err(err_text(format_args!("native proc-macro binary path is not valid UTF-8")).into());
    };
    let Some(rel_str) = bin_str.strip_prefix('/') else {
        return Err(CallError::Refused(
            fmt_err(format_args!(
                "native proc-macro binary path `{bin_str}` must be absolute before verification"
            ))
            .as_str()
            .into(),
        ));
    };
    let rel = bstd::path::Path::new(rel_str).map_err(|err| {
        CallError::Refused(
            fmt_err(format_args!("invalid native proc-macro binary path `{bin_str}`: {err:?}"))
                .as_str()
                .into(),
        )
    })?;
    let mut hasher = blaze_sha256::Sha256::new();
    let verified = VerifiedExec::open_and_seal_bounded(cx, root_dir, &rel, max_bin_bytes, |chunk| {
        hasher.update(chunk);
    })
    .map_err(|err| match err {
        bstd::procs::hermetic::VerifiedExecError::TooLarge { limit } => CallError::Refused(
            fmt_err(format_args!(
                "native proc-macro binary `{bin_str}` exceeded maximum allowed size of {limit} bytes"
            ))
            .as_str()
            .into(),
        ),
        bstd::procs::hermetic::VerifiedExecError::Stopped(_) => call_timeout_err(),
        other => err_text(format_args!(
            "failed to open and seal native proc-macro binary `{bin_str}`: {other:?}"
        ))
        .into(),
    })?;
    let found_hex = blaze_hex::encode_in(&hasher.finish(), alloc);
    if found_hex.as_str() != expected_sha256 {
        return Err(CallError::Refused(
            fmt_err(format_args!(
                "native proc-macro binary SHA-256 mismatch for `{bin_str}` (expected {expected_sha256}, found {})",
                found_hex.as_str()
            ))
            .as_str()
            .into(),
        ));
    }
    Ok(verified)
}

fn call_timeout_err() -> CallError {
    CallError::Limit {
        limit: ProcLimit::Fuel,
        why: fmt_err(format_args!("native proc-macro call timed out"))
            .as_str()
            .into(),
    }
}

#[cfg(not(target_os = "linux"))]
fn unsupported_verified_exec_error(bin_str: &str) -> CallError {
    CallError::Refused(
        fmt_err(format_args!(
            "confined Tier-2 native proc-macro execution for `{bin_str}` requires fd-bound verified exec (currently supported on Linux via kernel-sealed memfd + execveat)"
        ))
        .as_str()
        .into(),
    )
}

fn fmt_err(args: fmt::Arguments<'_>) -> OwnString<SharedAlloc<'static>> {
    let mut out = OwnString::new_in(native_shared_alloc());
    let _ = fmt::Write::write_fmt(&mut out, args);
    out
}

fn err_text(args: fmt::Arguments<'_>) -> impl Into<crate::host::CallError> {
    CallError::Failed(fmt_err(args).as_str().into())
}

fn proto_to_call_error(err: ProtoError) -> CallError {
    match err {
        ProtoError::FrameTooLarge { len, max } => CallError::Limit {
            limit: ProcLimit::Output,
            why: fmt_err(format_args!(
                "native proc-macro frame of {len} bytes exceeded limit of {max} bytes"
            ))
            .as_str()
            .into(),
        },
        other => CallError::Failed(
            fmt_err(format_args!("native proc-macro protocol error: {other}"))
                .as_str()
                .into(),
        ),
    }
}

fn server_err_to_call_error(err: ServerError) -> CallError {
    match err {
        ServerError::Limit(limit) => CallError::Limit {
            limit,
            why: fmt_err(format_args!("{err}")).as_str().into(),
        },
        ServerError::Position { .. }
        | ServerError::FileUnknown { .. }
        | ServerError::FileOfDefSite
        | ServerError::FileOfMadeCall
        | ServerError::FileOfMadeToken => {
            CallError::Refused(fmt_err(format_args!("{err}")).as_str().into())
        }
        other => CallError::Failed(
            fmt_err(format_args!("its request was not the bridge's: {other}"))
                .as_str()
                .into(),
        ),
    }
}

fn strip_path_prefix<'a>(path: &'a str, prefix: &str) -> Option<&'a str> {
    let trimmed = prefix.trim_end_matches('/');
    if path == trimmed {
        return Some("");
    }
    let rest = path.strip_prefix(trimmed)?;
    rest.strip_prefix('/')
}

fn remap_tracked_path<'a>(
    path: &str,
    package: &Package,
    paths: NativePaths<'_>,
    alloc: Alloc<'a>,
) -> AString<'a> {
    let mut out = AString::new_in(alloc);
    if let Some(mdir) = paths.manifest_dir
        && let Some(rel) = strip_path_prefix(path, mdir)
    {
        let cwd = package.cwd();
        out.push_str(&cwd);
        if !rel.is_empty() {
            out.push('/');
            out.push_str(rel);
        }
        return out;
    }
    if let Some(wroot) = paths.workspace_root
        && let Some(rel) = strip_path_prefix(path, wroot)
    {
        out.push_str(package.files.seen().mount());
        if !rel.is_empty() {
            out.push('/');
            out.push_str(rel);
        }
        return out;
    }
    if !path.starts_with('/') {
        let cwd = package.cwd();
        out.push_str(&cwd);
        let rel = path.strip_prefix("./").unwrap_or(path);
        if !rel.is_empty() && rel != "." {
            out.push('/');
            out.push_str(rel);
        }
        return out;
    }
    out.push_str(path);
    out
}

/// Returns `true` if any produced token or diagnostic text leaks one of the host checkout paths
/// in `paths` (rule 25: machine paths must never enter cached macro outputs).
fn contains_host_path(produced: &Produced<'_>, paths: NativePaths<'_>) -> bool {
    let needles = [paths.manifest_dir, paths.workspace_root];
    for host_dir in needles.into_iter().flatten() {
        let trimmed = host_dir.trim_end_matches('/');
        if trimmed.len() <= 1 {
            continue;
        }
        let needle_bytes = trimmed.as_bytes();
        if produced
            .text
            .as_slice()
            .windows(needle_bytes.len())
            .any(|w| w == needle_bytes)
        {
            return true;
        }
        for idx in 0..produced.tokens.tokens().len() {
            if produced.tokens.text_at(idx).contains(trimmed) {
                return true;
            }
        }
    }
    false
}

/// Host driver for a single one-shot confined Tier-2 native proc-macro worker over a
/// [`NativeBinTransport`]. Each worker executes at most one expansion and is then terminated and
/// reaped so process globals (`static AtomicUsize`, `OnceLock`, thread-locals) can never leak
/// state across expansions (rule 25).
pub struct NativeBinServer<T: NativeBinTransport> {
    transport: T,
    inbox: OwnVec<u8, SharedAlloc<'static>>,
    outbox: OwnVec<u8, SharedAlloc<'static>>,
    handshook: bool,
    used: bool,
    snapshot_threads: Option<SnapshotThreads>,
    config: NativeBinConfig,
}

impl<T: NativeBinTransport> NativeBinServer<T> {
    pub fn new(transport: T, config: NativeBinConfig) -> Self {
        let shared = native_shared_alloc();
        Self {
            transport,
            inbox: OwnVec::new_in(shared),
            outbox: OwnVec::new_in(shared),
            handshook: false,
            used: false,
            snapshot_threads: None,
            config,
        }
    }

    fn with_snapshot_threads(mut self, threads: SnapshotThreads) -> Self {
        self.snapshot_threads = Some(threads);
        self
    }

    /// Consumes the server and returns its underlying transport (for testing).
    pub fn into_transport(self) -> T {
        self.transport
    }

    /// Sends a best-effort `Shutdown` frame and kills/reaps the worker within [`MAX_REAP_GRACE`],
    /// retiring an uninterruptible (`D`-state) worker asynchronously if it does not exit in time.
    pub fn shutdown(self) {
        let deadline = Deadline::after(self.transport.now(), MAX_REAP_GRACE);
        self.shutdown_by(deadline);
    }

    /// Sends a best-effort `Shutdown` frame (if `deadline` has not already passed) and kills/reaps
    /// the worker bounded by `deadline`, retiring an uninterruptible (`D`-state) child to a
    /// bounded async reaper thread so the caller never hangs past `deadline`.
    pub fn shutdown_by(mut self, deadline: Deadline) {
        let now = self.transport.now();
        if !deadline.passed(now) {
            self.outbox.clear();
            if encode_host_frame(&HostMsg::Shutdown, &mut self.outbox, self.config.max_frame_bytes).is_ok() {
                let send_deadline = Deadline::after(now, Duration::from_millis(25)).min(deadline);
                let _ = self.transport.send_frame(self.outbox.as_slice(), send_deadline);
            }
        }
        self.transport.shutdown_and_reap_by(deadline);
    }

    fn send_msg(&mut self, msg: &HostMsg<'_>, deadline: Deadline) -> Result<(), CallError> {
        self.outbox.clear();
        encode_host_frame(msg, &mut self.outbox, self.config.max_frame_bytes)
            .map_err(proto_to_call_error)?;
        self.transport
            .send_frame(self.outbox.as_slice(), deadline)
            .map_err(|err| match err {
                TransportError::Budget(limit, why) => CallError::Limit { limit, why: why.as_str().into() },
                other => err_text(format_args!(
                    "failed sending frame to native proc-macro worker: {other}"
                ))
                .into(),
            })
    }

    fn recv_next_body<'a>(
        &mut self,
        deadline: Deadline,
        body_out: &mut OwnVec<u8, Alloc<'a>>,
    ) -> Result<(), CallError> {
        let frame_len = match self
            .transport
            .recv_frame(&mut self.inbox, self.config.max_frame_bytes, deadline)
        {
            Ok(RecvFrame::Whole { len }) => len,
            Ok(RecvFrame::Closed) => {
                return Err(err_text(format_args!(
                    "native proc-macro worker closed channel before replying"
                ))
                .into());
            }
            Ok(RecvFrame::Deadline) => {
                return Err(CallError::Limit {
                    limit: ProcLimit::Fuel,
                    why: fmt_err(format_args!("native proc-macro worker timed out"))
                        .as_str()
                        .into(),
                });
            }
            Err(TransportError::Budget(limit, why)) => {
                return Err(CallError::Limit { limit, why: why.as_str().into() });
            }
            Err(TransportError::Channel(ChannelError::TooLong { len, most })) => {
                return Err(CallError::Limit {
                    limit: ProcLimit::Output,
                    why: fmt_err(format_args!(
                        "native proc-macro frame of {len} bytes exceeded limit of {most} bytes"
                    ))
                    .as_str()
                    .into(),
                });
            }
            Err(err) => {
                return Err(err_text(format_args!("native proc-macro channel error: {err}")).into());
            }
        };
        let Some(body) = self.inbox.get(PREFIX..frame_len) else {
            return Err(err_text(format_args!(
                "native proc-macro worker returned malformed frame length {frame_len}"
            ))
            .into());
        };
        body_out.clear();
        body_out.try_reserve(body.len()).map_err(|_| {
            err_text(format_args!("out of memory buffering native proc-macro frame")).into()
        })?;
        body_out.extend_from_slice(body);
        self.inbox.drain(..frame_len);
        Ok(())
    }

    /// Performs the versioned `Hello` / `HelloAck` handshake with the worker.
    pub fn handshake(&mut self, alloc: Alloc<'_>) -> Result<(), CallError> {
        let deadline = Deadline::after(self.transport.now(), self.config.handshake_timeout);
        self.handshake_by(deadline, alloc)
    }

    fn handshake_by(&mut self, deadline: Deadline, alloc: Alloc<'_>) -> Result<(), CallError> {
        if self.handshook {
            return Ok(());
        }
        if deadline.passed(self.transport.now()) {
            return Err(call_timeout_err());
        }
        self.send_msg(&HostMsg::Hello { magic: MAGIC, version: PROTO_VERSION }, deadline)?;
        let mut body = OwnVec::new_in(alloc);
        self.recv_next_body(deadline, &mut body)?;
        let msg = decode_child_body(body.as_slice()).map_err(proto_to_call_error)?;
        match msg {
            ChildMsg::HelloAck { magic, version } => {
                validate_hello(magic, version).map_err(proto_to_call_error)?;
                self.handshook = true;
                Ok(())
            }
            other => Err(err_text(format_args!(
                "expected HelloAck from native proc-macro worker, got {other:?}"
            ))
            .into()),
        }
    }

    /// Runs one proc-macro expansion against this worker, driving [`Server`] and [`Sandbox`]
    /// identically to `host.rs` and returning [`NativeBinExpand`] with full `TokenOrigin` hygiene,
    /// `ProcDiagnostic`, complete granted-tree filesystem read tracking, and host-path leak checks.
    #[expect(clippy::too_many_arguments, reason = "explicit host inputs, sandbox, limits, paths, granted roots, and allocators (rule 75)")]
    pub fn expand<'a>(
        &mut self,
        export: &Exported,
        call: &ProcCall<'_>,
        edition: Edition,
        sandbox: Sandbox,
        limits: Limits,
        paths: NativePaths<'_>,
        granted_rel_roots: &[&Path],
        scratch: Alloc<'static>,
        alloc: Alloc<'a>,
    ) -> Result<NativeBinExpand<'a>, CallError> {
        self.expand_with_pre(
            export,
            call,
            edition,
            sandbox,
            limits,
            paths,
            granted_rel_roots,
            None,
            None,
            scratch,
            alloc,
        )
    }

    #[expect(clippy::too_many_arguments, reason = "explicit host inputs, sandbox, limits, paths, granted roots, optional pre-snapshot, optional shared deadline, and allocators")]
    fn expand_with_pre<'a>(
        &mut self,
        export: &Exported,
        call: &ProcCall<'_>,
        edition: Edition,
        mut sandbox: Sandbox,
        limits: Limits,
        paths: NativePaths<'_>,
        granted_rel_roots: &[&Path],
        pre_given: Option<PreSnapshot>,
        call_deadline: Option<Deadline>,
        scratch: Alloc<'static>,
        alloc: Alloc<'a>,
    ) -> Result<NativeBinExpand<'a>, CallError> {
        if self.used {
            return Err(CallError::Refused(
                fmt_err(format_args!(
                    "native proc-macro worker is one-shot and cannot be reused across expansions (rule 25)"
                ))
                .as_str()
                .into(),
            ));
        }
        self.used = true;
        let deadline =
            call_deadline.unwrap_or_else(|| Deadline::after(self.transport.now(), self.config.call_timeout));
        if !self.handshook {
            let hs_deadline =
                Deadline::after(self.transport.now(), self.config.handshake_timeout).min(deadline);
            self.handshake_by(hs_deadline, alloc)?;
        }
        let mut run_input = Default::default();
        let mut server = Server::new(edition, limits.server, call, scratch, &mut run_input)
            .map_err(server_err_to_call_error)?;

        let cfg = self.config;
        let snapshot_threads_owned = self.snapshot_threads.as_ref().map(SnapshotThreads::share);
        let snapshot_threads = snapshot_threads_owned.as_ref();

        let PreSnapshot { reads: pre_snapshot, is_listed_tree } = match pre_given {
            Some(pre) => pre,
            None => {
                let clock = TransportClock(&self.transport);
                let pre_left = deadline.left(clock.now());
                if pre_left.is_zero() {
                    return Err(call_timeout_err());
                }
                prepare_pre_snapshot(
                    &sandbox,
                    paths,
                    granted_rel_roots,
                    cfg,
                    pre_left,
                    snapshot_threads,
                    &clock,
                )?
            }
        };

        if deadline.passed(self.transport.now()) {
            return Err(call_timeout_err());
        }
        self.send_msg(
            &HostMsg::Expand { index: export.index, kind: export.kind, input: &run_input },
            deadline,
        )?;

        let mut body = OwnVec::new_in(alloc);
        let mut reply = Default::default();
        let mut dispatches: u64 = 0;

        let outcome = loop {
            self.recv_next_body(deadline, &mut body)?;
            let msg = decode_child_body(body.as_slice()).map_err(proto_to_call_error)?;
            match msg {
                ChildMsg::Dispatch { bytes } => {
                    dispatches = dispatches.saturating_add(1);
                    if dispatches > self.config.max_dispatches {
                        return Err(CallError::Limit {
                            limit: ProcLimit::Fuel,
                            why: fmt_err(format_args!(
                                "native proc-macro exceeded {} bridge dispatch limit",
                                self.config.max_dispatches
                            ))
                            .as_str()
                            .into(),
                        });
                    }
                    server
                        .dispatch(bytes, &mut reply)
                        .map_err(server_err_to_call_error)?;
                    let sent = self.send_msg(&HostMsg::Reply { bytes: &reply }, deadline);
                    reply.clear();
                    sent?;
                }
                ChildMsg::EnvVar { name } => {
                    let recorded = sandbox.var(name).map_err(CallError::EnvUnknown)?;
                    // Never leak machine checkout paths into the worker environment (rule 25):
                    // the worker's OS cwd IS `manifest_dir`, so `"."` and `"./Cargo.toml"` resolve
                    // every relative file read inside the sandbox identically across machines.
                    let answer: Option<&str> = match (name, paths.manifest_dir) {
                        ("CARGO_MANIFEST_DIR", Some(_)) => Some("."),
                        ("CARGO_MANIFEST_PATH", Some(_)) => Some("./Cargo.toml"),
                        _ => recorded.as_deref(),
                    };
                    self.send_msg(&HostMsg::EnvVal { value: answer }, deadline)?;
                }
                ChildMsg::CurrentDir => {
                    let virtual_cwd;
                    let dir = match paths.manifest_dir {
                        Some(_) => ".",
                        None => {
                            virtual_cwd = sandbox.package().cwd();
                            virtual_cwd.as_str()
                        }
                    };
                    self.send_msg(&HostMsg::CurrentDirVal { dir }, deadline)?;
                }
                ChildMsg::Output { bytes } => {
                    if bytes.len() > limits.output {
                        return Err(CallError::Limit {
                            limit: ProcLimit::Output,
                            why: fmt_err(format_args!(
                                "native proc-macro output of {} bytes exceeded limit of {} bytes",
                                bytes.len(),
                                limits.output
                            ))
                            .as_str()
                            .into(),
                        });
                    }
                    let outcome = server.outcome(bytes).map_err(|err| {
                        err_text(format_args!("its output is not the bridge's: {err}")).into()
                    })?;
                    break outcome;
                }
                ChildMsg::Panic { message } => {
                    break Outcome::Panicked(message.into());
                }
                ChildMsg::HelloAck { .. } => {
                    return Err(err_text(format_args!(
                        "unexpected HelloAck from native proc-macro worker during expansion"
                    ))
                    .into());
                }
            }
        };

        for tracked in core::mem::take(&mut server.tracked) {
            match tracked {
                Tracked::Env(name) => {
                    sandbox.var(&name).map_err(CallError::EnvUnknown)?;
                }
                Tracked::Path(path) => {
                    let remapped = remap_tracked_path(&path, sandbox.package(), paths, alloc);
                    if sandbox.track_path(remapped.as_str()).is_err()
                        && let Some((limit, why)) = sandbox.refused.take()
                    {
                        return Err(CallError::Limit { limit, why });
                    }
                }
            }
        }

        // Re-snapshot every granted read-only root AFTER the worker finishes and require an exact
        // match with `pre_snapshot` before attaching the reads and marking the expansion cacheable
        // (rule 21: any mid-expansion edit, add, delete, or symlink retarget forces `cacheable = false`;
        // for immutable materialized listed/repo packages, mid-expansion mutation refuses output).
        let post_clock = TransportClock(&self.transport);
        let post_timeout = deadline.left(post_clock.now());
        let cacheable = if let Some(pre) = pre_snapshot {
            match take_disk_snapshot(
                &sandbox,
                paths,
                granted_rel_roots,
                cfg,
                post_timeout,
                snapshot_threads,
                &post_clock,
            ) {
                SnapshotOutcome::TimedOut => return Err(snapshot_timeout_err()),
                SnapshotOutcome::Complete(post) if post == pre => {
                    sandbox.record_reads(pre);
                    true
                }
                SnapshotOutcome::Complete(_) | SnapshotOutcome::Uncacheable => {
                    if is_listed_tree {
                        return Err(CallError::Refused(
                            fmt_err(format_args!(
                                "materialized package directory mutated during native proc-macro execution; refusing output"
                            ))
                            .as_str()
                            .into(),
                        ));
                    }
                    false
                }
            }
        } else {
            if is_listed_tree
                && let Some(disk_dir) = paths.workspace_root.or(paths.manifest_dir)
            {
                match verify_materialized_listed_tree(
                    Path::new(disk_dir),
                    &sandbox.package().files,
                    Some(post_timeout),
                    snapshot_threads,
                    &post_clock,
                ) {
                    MaterializedCheck::Matched => {}
                    MaterializedCheck::TimedOut => return Err(snapshot_timeout_err()),
                    MaterializedCheck::Mismatch => {
                        return Err(CallError::Refused(
                            fmt_err(format_args!(
                                "materialized package directory mutated during native proc-macro execution; refusing output"
                            ))
                            .as_str()
                            .into(),
                        ));
                    }
                }
            }
            false
        };

        let mut reads = Reads::new_in(alloc);
        for read in &sandbox.reads {
            let answer = read.digest.map_or(ReadAnswer::Absent, ReadAnswer::Digest);
            reads
                .push(ReadKind::ProcMacro, &read.subject, answer)
                .map_err(|err| err_text(format_args!("its reads do not fit: {err:?}")).into())?;
        }
        if !cacheable {
            reads
                .push(ReadKind::ProcMacro, UNCACHEABLE_SUBJECT, ReadAnswer::Absent)
                .map_err(|err| err_text(format_args!("its reads do not fit: {err:?}")).into())?;
        }
        if let (true, Ok(file)) = (server.asked_file, call.file) {
            let answer = ReadAnswer::Digest(crate::sandbox::call_file_digest(file));
            reads
                .push(ReadKind::ProcMacro, crate::sandbox::CALL_FILE, answer)
                .map_err(|err| err_text(format_args!("its reads do not fit: {err:?}")).into())?;
        }

        let (handle, panicked) = match &outcome {
            Outcome::Tokens(handle) => (*handle, None),
            Outcome::Panicked(message) => (None, Some(message.as_str())),
        };
        let produced = server.produce(handle, panicked, reads, alloc).map_err(|err| match err {
            ProduceError::Server(ServerError::Limit(limit)) => CallError::Limit {
                limit,
                why: fmt_err(format_args!("{err:?}")).as_str().into(),
            },
            other => err_text(format_args!("its output does not make tokens: {other:?}")).into(),
        })?;
        if contains_host_path(&produced, paths) {
            return Err(CallError::Refused(
                fmt_err(format_args!(
                    "native proc-macro output leaked host checkout path (rule 25)"
                ))
                .as_str()
                .into(),
            ));
        }
        Ok(NativeBinExpand { produced, cacheable })
    }
}

/// Planted bug switches for deterministic simulation tests of [`PoolCore`] (rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PoolPlant {
    None,
    /// Control 1: ignores `max_workers` concurrency bound when issuing slots.
    DropConcurrencyCap,
    /// Control 2: reuses a previously retired worker ID across expansions (violating one-shot
    /// process isolation under rule 25).
    ReuseRetiredWorker,
}

/// One-shot concurrency slot checked out from [`PoolCore`]. Each slot carries a strictly unique
/// monotonic `worker_id` proving no worker process is ever reused across expansions (rule 25).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WorkerSlot {
    pub worker_id: u64,
}

/// Sans-IO bounded concurrency coordinator for one-shot confined Tier-2 workers.
///
/// Bounds concurrent live workers to `max_workers` while guaranteeing every expansion runs in a
/// fresh, unique one-shot worker process (never pooled or reused across expansions so mutable
/// process globals such as `static AtomicUsize`, `OnceLock`, or thread-locals can never leak
/// state between identically keyed calls, rule 25).
pub struct PoolCore {
    max_workers: usize,
    active: usize,
    next_worker_id: u64,
    retired_ids: OwnVec<u64, SharedAlloc<'static>>,
    plant: PoolPlant,
}

impl PoolCore {
    pub fn new(max_workers: usize, plant: PoolPlant) -> Self {
        Self {
            max_workers: max_workers.max(1),
            active: 0,
            next_worker_id: 1,
            retired_ids: OwnVec::new_in(native_shared_alloc()),
            plant,
        }
    }

    pub fn max_workers(&self) -> usize {
        self.max_workers
    }

    pub fn active(&self) -> usize {
        self.active
    }

    /// Attempts to check out a concurrency slot for a fresh one-shot worker. Returns `None` when
    /// `active >= max_workers`.
    pub fn try_acquire(&mut self) -> Option<WorkerSlot> {
        if self.plant != PoolPlant::DropConcurrencyCap && self.active >= self.max_workers {
            return None;
        }
        self.active += 1;
        if self.plant == PoolPlant::ReuseRetiredWorker
            && let Some(reused) = self.retired_ids.pop()
        {
            return Some(WorkerSlot { worker_id: reused });
        }
        let worker_id = self.next_worker_id;
        self.next_worker_id = self.next_worker_id.saturating_add(1);
        Some(WorkerSlot { worker_id })
    }

    /// Releases a concurrency slot after the one-shot worker has been synchronously killed and
    /// reaped.
    pub fn release(&mut self, slot: WorkerSlot) {
        self.active = self.active.saturating_sub(1);
        if self.plant == PoolPlant::ReuseRetiredWorker {
            self.retired_ids.push(slot.worker_id);
        }
    }
}

/// Deterministic SHA-256 digest of a canonically sorted, deduplicated set of read-only confinement
/// roots.
pub fn confined_roots_digest(sorted_unique_roots: &[&str]) -> [u8; 32] {
    let mut hasher = blaze_sha256::Sha256::new();
    hasher.update(b"blaze-native-bin-roots-v1\0");
    for root in sorted_unique_roots {
        hasher.update(root.as_bytes());
        hasher.update(b"\0");
    }
    hasher.finish()
}

struct SlotGuard<'a> {
    pool: &'a NativeBinPool,
    slot: Option<WorkerSlot>,
}

impl Drop for SlotGuard<'_> {
    fn drop(&mut self) {
        if let Some(slot) = self.slot.take() {
            crate::host::lock(&self.pool.shared.state).core.release(slot);
            self.pool.shared.slot_ready.notify_one();
        }
    }
}

/// Bounded concurrency runner for one-shot confined Tier-2 `native.bin` proc-macro workers.
///
/// Enforces at most `config.max_workers` live worker processes concurrently while spawning a
/// fresh confined process per expansion and unconditionally killing & reaping it after that single
/// expansion completes (zero cross-expansion global/TLS state leakage under rule 25, zero zombies).
pub struct NativeBinPool {
    config: NativeBinConfig,
    world: PublishOnce<(Io, Dir<ReadWrite>)>,
    shared: OwnArc<PoolShared<Served>, SharedAlloc<'static>>,
    snapshot_threads: SnapshotThreads,
}

impl Drop for NativeBinPool {
    fn drop(&mut self) {
        crate::host::lock(&self.shared.state).pool_dropped = true;
        self.shared.reaper_wake.notify_all();
    }
}

impl NativeBinPool {
    pub fn new(config: NativeBinConfig) -> Self {
        Self {
            config,
            world: PublishOnce::new(),
            shared: PoolShared::new(config.max_workers),
            snapshot_threads: SnapshotThreads::new(config.max_workers),
        }
    }

    pub fn standard() -> Self {
        Self::new(NativeBinConfig::STANDARD)
    }

    fn acquire_slot(&self, deadline: Deadline, clock: &dyn Clock) -> Result<SlotGuard<'_>, CallError> {
        let mut guard = crate::host::lock(&self.shared.state);
        loop {
            if let Some(slot) = guard.core.try_acquire() {
                return Ok(SlotGuard { pool: self, slot: Some(slot) });
            }
            let left = deadline.left(clock.now());
            if left.is_zero() {
                return Err(CallError::Limit {
                    limit: ProcLimit::Fuel,
                    why: fmt_err(format_args!(
                        "timed out waiting for confined native proc-macro worker slot"
                    ))
                    .as_str()
                    .into(),
                });
            }
            let (next_guard, _) = match self
                .shared
                .slot_ready
                .wait_timeout_while(guard, left, |state| {
                    state.core.active() >= state.core.max_workers()
                }) {
                Ok(pair) => pair,
                Err(poisoned) => poisoned.into_inner(),
            };
            guard = next_guard;
        }
    }

    fn world(&self) -> Result<&(Io, Dir<ReadWrite>), CallError> {
        if let Some(pair) = self.world.get() {
            return Ok(pair);
        }
        let pair = crate::record::native_world(Path::new("/")).map_err(|err| {
            err_text(format_args!(
                "failed to open native process world for Tier-2 proc macro: {err:?}"
            ))
            .into()
        })?;
        drop(self.world.set(pair));
        self.world.get().ok_or_else(|| {
            err_text(format_args!("native process world cell empty after publish")).into()
        })
    }

    #[expect(clippy::too_many_arguments, reason = "explicit binary, digest, roots, cwd, shared deadline, clock, and allocator")]
    fn spawn_worker(
        &self,
        bin_path: &Path,
        bin_str: &str,
        bin_sha256: &str,
        sorted_roots: &[&str],
        cwd: &str,
        call_deadline: Deadline,
        clock: &dyn Clock,
        alloc: Alloc<'_>,
    ) -> Result<NativeBinServer<ServedTransport>, CallError> {
        let remaining = call_deadline.left(clock.now());
        if remaining.is_zero() {
            return Err(call_timeout_err());
        }
        let (io, root_dir) = self.world()?;
        let host = io.need_host().map_err(|err| {
            err_text(format_args!(
                "native host capability unavailable for Tier-2 proc macro: {err}"
            ))
            .into()
        })?;
        let spawner = host.spawner().map_err(|err| {
            err_text(format_args!(
                "process spawner unavailable for Tier-2 proc macro: {err}"
            ))
            .into()
        })?;
        // Keep the task's wall-clock deadline equal to `remaining` alone: `worker_budget.cpu` is
        // consumed CPU time (enforced by RLIMIT_CPU / `check_served_budget`), NOT wall-clock time.
        let cx = io.cx(remaining, TASK_FRAME).map_err(|err| {
            err_text(format_args!(
                "failed to open task context for Tier-2 proc macro: {err}"
            ))
            .into()
        })?;

        #[cfg(target_os = "linux")]
        let transport = {
            let verified = verify_and_seal_native_bin(root_dir, &cx, bin_path, bin_sha256, alloc)?;
            let spec = RunSpec {
                program: bin_str,
                arg0: None,
                args: &[],
                env: &[],
                dir: cwd,
                streams: Streams {
                    stdin: Input::Null,
                    stdout: Output::Null,
                    stderr: Output::Null,
                },
                own_group: false,
                parent_death: ParentDeath::Channel,
            };
            let started = start_served_read_only_with_exec(
                &spawner,
                &cx,
                &spec,
                sorted_roots,
                self.config.worker_budget,
                Some(&verified),
                alloc,
            )
            .map_err(|fault| {
                err_text(format_args!(
                    "failed to start confined Tier-2 proc-macro worker `{bin_str}`: {fault:?}"
                ))
                .into()
            })?;
            ServedTransport::new(started.child, self.config.worker_budget)
                .with_reaper(self.shared.share())
        };

        #[cfg(not(target_os = "linux"))]
        let transport: ServedTransport = {
            let _ = (root_dir, bin_path, bin_sha256, spawner, cx, sorted_roots, cwd, alloc);
            return Err(unsupported_verified_exec_error(bin_str));
        };

        let mut server = NativeBinServer::new(transport, self.config)
            .with_snapshot_threads(self.snapshot_threads.share());
        let hs_deadline =
            Deadline::after(server.transport.now(), self.config.handshake_timeout).min(call_deadline);
        if let Err(err) = server.handshake_by(hs_deadline, alloc) {
            server.shutdown_by(call_deadline);
            return Err(err);
        }
        Ok(server)
    }

    /// Expands `export` inside a fresh one-shot confined worker bounded by `config.max_workers`
    /// concurrent slots, snapshotting & verifying granted trees strictly BEFORE spawning the
    /// worker, binding execution to `bin_sha256` (kernel-sealed `memfd` + `execveat` on Linux),
    /// carrying a single `call_deadline` across slot wait, pre-snapshot, spawn/handshake, and
    /// expansion, and unconditionally killing & reaping the worker before returning (rule 25).
    #[expect(clippy::too_many_arguments, reason = "explicit binary, roots, call, sandbox, limits, paths, granted roots, and allocators")]
    pub fn expand<'a>(
        &self,
        bin_path: &Path,
        bin_sha256: &str,
        read_roots: &[&str],
        granted_rel_roots: &[&Path],
        export: &Exported,
        call: &ProcCall<'_>,
        edition: Edition,
        sandbox: Sandbox,
        limits: Limits,
        paths: NativePaths<'_>,
        scratch: Alloc<'static>,
        alloc: Alloc<'a>,
    ) -> Result<NativeBinExpand<'a>, CallError> {
        let Some(bin_str) = bin_path.to_str() else {
            return Err(err_text(format_args!(
                "native proc-macro binary path is not valid UTF-8"
            ))
            .into());
        };
        if !is_valid_sha256_hex(bin_sha256) {
            return Err(CallError::Refused(
                fmt_err(format_args!(
                    "invalid expected SHA-256 digest `{bin_sha256}` for native proc-macro binary"
                ))
                .as_str()
                .into(),
            ));
        }
        let mut sorted_roots: AVec<'_, &str> = AVec::new_in(alloc);
        for &root in read_roots {
            if !root.is_empty() {
                sorted_roots.push(root);
            }
        }
        sorted_roots.sort_unstable();
        sorted_roots.dedup();
        let cwd = paths
            .manifest_dir
            .or(paths.workspace_root)
            .or_else(|| sorted_roots.first().copied())
            .unwrap_or("/");

        // Initialize the host clock eagerly and establish ONE shared `call_deadline` BEFORE
        // worker-slot acquisition so slot-wait time, pre-snapshot, worker spawn/handshake, and
        // expansion/post-snapshot all share a single `config.call_timeout` budget.
        let (io, _) = self.world()?;
        let io_clock = BstdClock(io.clock().ok_or_else(|| {
            err_text(format_args!(
                "native clock capability unavailable for Tier-2 proc macro"
            ))
            .into()
        })?);
        let call_deadline = Deadline::after(io_clock.now(), self.config.call_timeout);

        // Drain any previously stuck D-state workers that have exited, retry reaper startup if
        // an earlier thread spawn failed, and refuse new spawns if the stuck queue is saturated.
        if sweep_stuck_reaps(&self.shared) >= MAX_STUCK_REAP_QUEUE {
            return Err(CallError::Limit {
                limit: ProcLimit::Fuel,
                why: fmt_err(format_args!(
                    "confined native proc-macro pool has {MAX_STUCK_REAP_QUEUE} uninterruptible workers awaiting reap"
                ))
                .as_str()
                .into(),
            });
        }

        let _slot = self.acquire_slot(call_deadline, &io_clock)?;

        let pre_left = call_deadline.left(io_clock.now());
        if pre_left.is_zero() {
            return Err(call_timeout_err());
        }

        // Snapshot granted trees and verify any materialized listed/repo directory strictly BEFORE
        // spawning the worker so no untrusted executable or its static initializers can ever run
        // before pre-snapshot or against tampered files.
        let pre = prepare_pre_snapshot(
            &sandbox,
            paths,
            granted_rel_roots,
            self.config,
            pre_left,
            Some(&self.snapshot_threads),
            &io_clock,
        )?;

        let mut worker = self.spawn_worker(
            bin_path,
            bin_str,
            bin_sha256,
            sorted_roots.as_slice(),
            cwd,
            call_deadline,
            &io_clock,
            alloc,
        )?;
        let result = worker.expand_with_pre(
            export,
            call,
            edition,
            sandbox,
            limits,
            paths,
            granted_rel_roots,
            Some(pre),
            Some(call_deadline),
            scratch,
            alloc,
        );
        // Always retire, kill, and reap the worker after a single expansion within `call_deadline`:
        // never reuse a process across expansions (rule 25) and never block indefinitely on a
        // worker stuck in uninterruptible sleep (`D`-state).
        worker.shutdown_by(call_deadline);
        result
    }
}

#[cfg(test)]
mod tests {
    use std::io::{Read as _, Write as _};
    use std::os::fd::OwnedFd;
    use std::sync::Arc;
    use std::thread;

    use blaze_core::linked::channel;
    use blaze_expand::{Edition, ProcCall, ProcDiagnostic, ProcKind, ReadAnswer, ReadKind, lex};

    use super::*;
    use crate::{
        native_bin_proto::{
            FRAME_PREFIX_LEN, decode_host_body, encode_child_frame, split_frame,
        },
        package_env::PackageEnv,
        protocol::Method,
        sandbox::Files,
        wire::{Reader as WireReader, Writer as WireWriter},
    };

    struct TestClock(std::time::Instant);

    impl TestClock {
        fn new() -> Self {
            Self(std::time::Instant::now())
        }
    }

    impl Clock for TestClock {
        fn now(&self) -> Duration {
            self.0.elapsed()
        }
    }

    fn read_host_frame(fd: &mut std::fs::File, buf: &mut Vec<u8>) -> Option<Vec<u8>> {
        let mut chunk = [0u8; 4096];
        loop {
            if let Ok(Some((body, total))) = split_frame(buf, MAX_FRAME_BYTES) {
                let out = body.to_vec();
                buf.drain(..total);
                return Some(out);
            }
            match fd.read(&mut chunk) {
                Ok(0) => return None,
                Ok(n) => buf.extend_from_slice(&chunk[..n]),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(_) => return None,
            }
        }
    }

    fn try_write_child_msg(fd: &mut std::fs::File, msg: &ChildMsg<'_>) -> bool {
        let heap = blaze_own::testing::heap();
        let mut out = OwnVec::new_in(heap.alloc());
        encode_child_frame(msg, &mut out, MAX_FRAME_BYTES).expect("encode child");
        fd.write_all(out.as_slice()).is_ok()
    }

    fn write_child_msg(fd: &mut std::fs::File, msg: &ChildMsg<'_>) {
        assert!(try_write_child_msg(fd, msg), "write child");
    }

    fn make_test_package(env_vars: &[(&str, &str)], files: &[(&str, &'static [u8])]) -> Arc<Package> {
        let env = PackageEnv::set_only(
            env_vars
                .iter()
                .map(|&(k, v)| (k.to_owned(), v.to_owned()))
                .collect(),
        )
        .expect("PackageEnv");
        let listed: Vec<(String, crate::sandbox::ListedBytes)> = files
            .iter()
            .map(|&(p, b)| (p.to_owned(), crate::sandbox::ListedBytes::Static(b)))
            .collect();
        Arc::new(Package::new(Files::Listed(Arc::from(listed)), env).expect("Package"))
    }

    fn run_loopback_peer(
        peer_fn: impl FnOnce(std::fs::File) + Send + 'static,
        config: NativeBinConfig,
    ) -> (NativeBinServer<ChannelTransport<TestClock>>, thread::JoinHandle<()>) {
        let (parent, child_end) = channel::pair().expect("socketpair");
        let child_fd: OwnedFd = child_end.into_fd();
        let child_file = std::fs::File::from(child_fd);
        let handle = thread::spawn(move || peer_fn(child_file));
        let server = NativeBinServer::new(ChannelTransport::new(parent, TestClock::new()), config);
        (server, handle)
    }

    #[test]
    fn loopback_full_expansion_env_cwd_tracking_and_one_shot_isolation() {
        use std::sync::atomic::{AtomicBool, Ordering};
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let saw_second_expand = Arc::new(AtomicBool::new(false));
        let saw_second_expand_peer = Arc::clone(&saw_second_expand);

        let (mut server, handle) = run_loopback_peer(
            move |mut fd| {
                let mut buf = Vec::new();
                // 1. Handshake
                let body = read_host_frame(&mut fd, &mut buf).expect("hello");
                assert_eq!(
                    decode_host_body(&body),
                    Ok(HostMsg::Hello { magic: MAGIC, version: PROTO_VERSION })
                );
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });

                // 2. First Expand: reads env, cwd, tracks env & path, calls TsFromStr, returns Output
                let body = read_host_frame(&mut fd, &mut buf).expect("expand 1");
                let HostMsg::Expand { index, kind, input } = decode_host_body(&body).expect("decode expand 1") else {
                    panic!("expected Expand");
                };
                assert_eq!(index, 3);
                assert_eq!(kind, ProcKind::FnLike);
                assert!(input.len() >= 16);

                // Query CARGO_MANIFEST_DIR -> receives relative "." (zero host path leak!)
                write_child_msg(&mut fd, &ChildMsg::EnvVar { name: "CARGO_MANIFEST_DIR" });
                let b = read_host_frame(&mut fd, &mut buf).expect("env val");
                assert_eq!(
                    decode_host_body(&b),
                    Ok(HostMsg::EnvVal { value: Some(".") })
                );

                // Query CARGO_MANIFEST_PATH -> receives relative "./Cargo.toml" (zero host path leak!)
                write_child_msg(&mut fd, &ChildMsg::EnvVar { name: "CARGO_MANIFEST_PATH" });
                let b = read_host_frame(&mut fd, &mut buf).expect("env manifest path");
                assert_eq!(
                    decode_host_body(&b),
                    Ok(HostMsg::EnvVal { value: Some("./Cargo.toml") })
                );

                // Query SQLX_OFFLINE -> receives Some("true")
                write_child_msg(&mut fd, &ChildMsg::EnvVar { name: "SQLX_OFFLINE" });
                let b = read_host_frame(&mut fd, &mut buf).expect("env val 2");
                assert_eq!(decode_host_body(&b), Ok(HostMsg::EnvVal { value: Some("true") }));

                // Query CurrentDir -> receives relative "." (zero host path leak!)
                write_child_msg(&mut fd, &ChildMsg::CurrentDir);
                let b = read_host_frame(&mut fd, &mut buf).expect("cwd val");
                assert_eq!(
                    decode_host_body(&b),
                    Ok(HostMsg::CurrentDirVal { dir: "." })
                );

                // Bridge RPC: TrackPath using relative "./.sqlx/q.json" -> remaps to virtual `/package/.sqlx/q.json`
                let mut track_req = vec![Method::TrackPath as u8];
                WireWriter { out: &mut track_req }.str("./.sqlx/q.json");
                write_child_msg(&mut fd, &ChildMsg::Dispatch { bytes: &track_req });
                let _ = read_host_frame(&mut fd, &mut buf).expect("track_path reply");

                // Bridge RPC: TsFromStr("const ANSWER: u32 = 42;")
                let mut ts_req = vec![Method::TsFromStr as u8];
                WireWriter { out: &mut ts_req }.str("const ANSWER: u32 = 42;");
                write_child_msg(&mut fd, &ChildMsg::Dispatch { bytes: &ts_req });
                let rep = read_host_frame(&mut fd, &mut buf).expect("ts_from_str reply");
                let HostMsg::Reply { bytes: rep_bytes } = decode_host_body(&rep).expect("reply") else {
                    panic!("expected Reply");
                };
                let mut wr = WireReader::new(rep_bytes);
                assert_eq!(wr.u8().expect("ok"), 0);
                assert!(wr.some().expect("some"));
                let out_handle = wr.handle().expect("handle");

                // Encode Outcome::Tokens(Some(out_handle)): Ok(0), Some(0), handle
                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(true);
                ww.handle(out_handle);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });

                // 3. Next frame MUST be Shutdown — never a second Expand on the same worker!
                if let Some(body) = read_host_frame(&mut fd, &mut buf) {
                    match decode_host_body(&body) {
                        Ok(HostMsg::Shutdown) => {}
                        Ok(HostMsg::Expand { .. }) => saw_second_expand_peer.store(true, Ordering::SeqCst),
                        other => panic!("unexpected frame after first expand: {other:?}"),
                    }
                }
            },
            NativeBinConfig::STANDARD,
        );

        let mat_dir = std::env::temp_dir().join(format!("blaze-native-bin-full-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&mat_dir);
        std::fs::create_dir_all(mat_dir.join(".sqlx")).expect("mkdir .sqlx");
        std::fs::write(mat_dir.join(".sqlx/q.json"), b"{\"query\":\"SELECT 1\"}").expect("write q.json");
        let mat_dir_str = mat_dir.to_str().expect("utf8");

        let pkg = make_test_package(
            &[("SQLX_OFFLINE", "true")],
            &[(".sqlx/q.json", b"{\"query\":\"SELECT 1\"}")],
        );
        let export = Exported {
            index: 3,
            kind: ProcKind::FnLike,
            name: "query".to_owned(),
            helpers: Vec::new(),
        };
        let input = lex("SELECT 1", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };
        let paths = NativePaths { manifest_dir: Some(mat_dir_str), workspace_root: None };

        // Expansion 1: verifies tokens + tracked reads (with virtual machine-independent paths!)
        let root_slice = [Path::new("")];
        let exp1 = server
            .expand(&export, &call, Edition::E2021, Sandbox::new(Arc::clone(&pkg)), Limits::STANDARD, paths, &root_slice, heap.alloc(), alloc)
            .expect("expand 1");
        assert!(exp1.cacheable);
        let prod1 = exp1.produced;
        assert!(prod1.diagnostics.is_empty());
        assert_eq!(prod1.tokens.tokens().len(), 7); // const ANSWER : u32 = 42 ;
        let mut saw_env_sqlx = false;
        let mut saw_env_manifest = false;
        let mut saw_file_q = false;
        for entry in prod1.reads.list() {
            let subject = prod1.reads.subject(entry);
            assert_eq!(entry.kind, ReadKind::ProcMacro);
            assert!(!subject.contains(mat_dir_str), "host path must never leak into Reads: {subject}");
            if subject == "env:SQLX_OFFLINE" {
                saw_env_sqlx = true;
            } else if subject == "env:CARGO_MANIFEST_DIR" {
                saw_env_manifest = true;
            } else if subject == "file:.sqlx/q.json" {
                assert!(matches!(entry.answer, ReadAnswer::Digest(_)));
                saw_file_q = true;
            }
        }
        assert!(saw_env_sqlx && saw_env_manifest && saw_file_q, "expected env + tracked file reads");

        // Attempting a second expansion on the SAME `NativeBinServer` MUST be refused (one-shot)!
        let reuse_err = match server.expand(
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(Arc::clone(&pkg)),
            Limits::STANDARD,
            paths,
            &root_slice,
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("reusing a NativeBinServer across expansions must be refused"),
            Err(err) => err,
        };
        assert!(matches!(reuse_err, CallError::Refused(ref msg) if msg.contains("one-shot")));
        server.shutdown();
        handle.join().expect("peer thread");
        assert!(!saw_second_expand.load(Ordering::SeqCst), "worker must never receive a second Expand");

        // Separate fresh one-shot worker: macro panic becomes ProcDiagnostic cleanly!
        let (mut panic_srv, panic_h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let body = read_host_frame(&mut fd, &mut buf).expect("expand panic");
                assert!(matches!(decode_host_body(&body), Ok(HostMsg::Expand { index: 3, .. })));
                write_child_msg(&mut fd, &ChildMsg::Panic { message: "boom inside sqlx" });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            NativeBinConfig::STANDARD,
        );
        let prod2 = panic_srv
            .expand(&export, &call, Edition::E2021, Sandbox::new(Arc::clone(&pkg)), Limits::STANDARD, paths, &root_slice, heap.alloc(), alloc)
            .expect("expand panic")
            .produced;
        assert_eq!(prod2.diagnostics.len(), 1);
        assert!(matches!(prod2.diagnostics[0], ProcDiagnostic::Panicked { .. }));
        assert!(
            core::str::from_utf8(prod2.text.as_slice())
                .expect("utf8 diag text")
                .contains("boom inside sqlx")
        );
        panic_srv.shutdown();
        panic_h.join().expect("panic peer");

        // Two fresh one-shot workers executing the same stateful macro each start with counter = 0
        // and emit identical tokens (zero cross-expansion state leakage!).
        let run_stateful_oneshot = || -> Vec<String> {
            let (mut srv, h) = run_loopback_peer(
                |mut fd| {
                    let mut local_counter = 0u64;
                    let mut buf = Vec::new();
                    let _ = read_host_frame(&mut fd, &mut buf);
                    write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                    let _ = read_host_frame(&mut fd, &mut buf);
                    local_counter += 1;
                    let code = format!("const N: u64 = {local_counter};");
                    let mut ts_req = vec![Method::TsFromStr as u8];
                    WireWriter { out: &mut ts_req }.str(&code);
                    write_child_msg(&mut fd, &ChildMsg::Dispatch { bytes: &ts_req });
                    let rep = read_host_frame(&mut fd, &mut buf).expect("reply");
                    let HostMsg::Reply { bytes: rep_bytes } = decode_host_body(&rep).expect("reply") else {
                        panic!("expected Reply");
                    };
                    let mut wr = WireReader::new(rep_bytes);
                    assert_eq!(wr.u8().expect("ok"), 0);
                    assert!(wr.some().expect("some"));
                    let out_handle = wr.handle().expect("handle");
                    let mut out_bytes = Vec::new();
                    let mut ww = WireWriter { out: &mut out_bytes };
                    ww.ok(true);
                    ww.some(true);
                    ww.handle(out_handle);
                    write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                    let _ = read_host_frame(&mut fd, &mut buf);
                },
                NativeBinConfig::STANDARD,
            );
            let exp = srv
                .expand(&export, &call, Edition::E2021, Sandbox::new(Arc::clone(&pkg)), Limits::STANDARD, paths, &root_slice, heap.alloc(), alloc)
                .expect("stateful expand");
            let toks: Vec<String> = (0..exp.produced.tokens.tokens().len())
                .map(|i| exp.produced.tokens.text_at(i).to_owned())
                .collect();
            srv.shutdown();
            h.join().expect("join");
            toks
        };
        assert_eq!(run_stateful_oneshot(), run_stateful_oneshot(), "one-shot workers must produce identical tokens with zero cross-call state leakage");

        let _ = std::fs::remove_dir_all(&mat_dir);
    }

    #[test]
    fn loopback_rejects_bad_handshake_eof_unknown_env_and_dispatch_cap() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let pkg = make_test_package(&[], &[]);
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "m".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };

        // 1. Bad handshake version
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: 999 });
            },
            NativeBinConfig::STANDARD,
        );
        let err = srv.handshake(alloc).expect_err("version mismatch");
        assert!(matches!(err, CallError::Failed(ref msg) if msg.contains("version mismatch")));
        srv.shutdown();
        h.join().expect("join 1");

        // 2. Child exits / EOF mid-expansion
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                drop(fd);
            },
            NativeBinConfig::STANDARD,
        );
        let err = match srv.expand(
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(Arc::clone(&pkg)),
            Limits::STANDARD,
            NativePaths::default(),
            &[],
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("eof must fail"),
            Err(e) => e,
        };
        assert!(matches!(err, CallError::Failed(ref msg) if msg.contains("closed channel")));
        srv.shutdown();
        h.join().expect("join 2");

        // 3. Unknown env var refused with CallError::EnvUnknown
        let unknown_env = PackageEnv::new(
            Vec::new(),
            vec!["UNKNOWN_SECRET_VAR".to_owned()],
            Vec::new(),
        )
        .expect("env");
        let unknown_pkg = Arc::new(Package::new(Files::Listed(Arc::from([])), unknown_env).expect("pkg"));
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::EnvVar { name: "UNKNOWN_SECRET_VAR" });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            NativeBinConfig::STANDARD,
        );
        let err = match srv.expand(
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(unknown_pkg),
            Limits::STANDARD,
            NativePaths::default(),
            &[],
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("unknown env must refuse"),
            Err(e) => e,
        };
        assert!(matches!(err, CallError::EnvUnknown(ref e) if e.name == "UNKNOWN_SECRET_VAR"));
        srv.shutdown();
        h.join().expect("join 3");

        // 4. Bounded dispatch cap stops runaway child
        let mut tight = NativeBinConfig::STANDARD;
        tight.max_dispatches = 2;
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                for _ in 0..4 {
                    let mut req = vec![Method::TsFromStr as u8];
                    WireWriter { out: &mut req }.str("");
                    if !try_write_child_msg(&mut fd, &ChildMsg::Dispatch { bytes: &req }) {
                        break;
                    }
                    if read_host_frame(&mut fd, &mut buf).is_none() {
                        break;
                    }
                }
            },
            tight,
        );
        let err = match srv.expand(
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(Arc::clone(&pkg)),
            Limits::STANDARD,
            NativePaths::default(),
            &[],
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("dispatch cap must stop"),
            Err(e) => e,
        };
        assert!(matches!(err, CallError::Limit { limit: ProcLimit::Fuel, .. }));
        srv.shutdown();
        h.join().expect("join 4");

        // 5. Oversized frame header triggers Limit::Output immediately
        let mut small_frame = NativeBinConfig::STANDARD;
        small_frame.max_frame_bytes = 64;
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                let _ = fd.write_all(&1024u32.to_be_bytes());
            },
            small_frame,
        );
        let err = srv.handshake(alloc).expect_err("oversized frame must stop");
        assert!(matches!(err, CallError::Limit { limit: ProcLimit::Output, .. }));
        assert_eq!(FRAME_PREFIX_LEN, PREFIX);
        srv.shutdown();
        h.join().expect("join 5");
    }

    /// Deterministic Simulation Test (AGENTS.md rule 43) for `PoolCore` with an oracle and two
    /// planted-bug controls proving:
    /// - active concurrency NEVER exceeds `max_workers`,
    /// - NO worker ID is EVER reused across expansions (strict one-shot isolation, rule 25),
    /// - every checked-out slot is cleanly accounted for and released back to `active == 0`.
    fn run_pool_dst(seed: u64, plant: PoolPlant) -> Result<(), String> {
        use std::collections::BTreeSet;

        let max_workers = 4usize;
        let mut pool = PoolCore::new(max_workers, plant);
        let mut rng = seed ^ 0x9e37_79b9_7f4a_7c15;
        let mut next = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let mut seen_ids: BTreeSet<u64> = BTreeSet::new();
        let mut spawned = 0usize;
        let mut retired = 0usize;
        let mut active_slots: Vec<WorkerSlot> = Vec::new();

        for step in 0..400usize {
            let op = next() % 10;
            if op < 6 || active_slots.is_empty() {
                if let Some(slot) = pool.try_acquire() {
                    if !seen_ids.insert(slot.worker_id) {
                        return Err(format!(
                            "step {step}: worker ID {} reused across expansions (violates one-shot isolation)",
                            slot.worker_id
                        ));
                    }
                    spawned += 1;
                    active_slots.push(slot);
                }
            } else {
                let idx = (next() as usize) % active_slots.len();
                let slot = active_slots.swap_remove(idx);
                pool.release(slot);
                retired += 1;
            }

            if pool.active() > max_workers {
                return Err(format!(
                    "step {step}: active {} exceeded max_workers {max_workers}",
                    pool.active()
                ));
            }
            if pool.active() != active_slots.len() {
                return Err(format!(
                    "step {step}: active count mismatch: pool={} tracked={}",
                    pool.active(),
                    active_slots.len()
                ));
            }
            if spawned != retired + active_slots.len() {
                return Err(format!(
                    "step {step}: accounting mismatch: spawned={spawned}, retired={retired}, active={}",
                    active_slots.len()
                ));
            }
        }

        for slot in active_slots.drain(..) {
            pool.release(slot);
            retired += 1;
        }
        if pool.active() != 0 {
            return Err(format!("pool still has {} active slots after releasing all", pool.active()));
        }
        if retired != spawned {
            return Err(format!("leaked slots: spawned={spawned}, retired={retired}"));
        }
        Ok(())
    }

    #[test]
    fn pool_core_dst_passes_clean_and_catches_both_planted_bugs() {
        for seed in 1..=32u64 {
            run_pool_dst(seed, PoolPlant::None).unwrap_or_else(|e| panic!("seed {seed} failed: {e}"));
        }
        // Control 1: DropConcurrencyCap must fail the concurrency bound oracle.
        let cap_caught = (1..=16u64).any(|seed| run_pool_dst(seed, PoolPlant::DropConcurrencyCap).is_err());
        assert!(cap_caught, "DST oracle must catch PoolPlant::DropConcurrencyCap");
        // Control 2: ReuseRetiredWorker must fail the one-shot uniqueness oracle.
        let reuse_caught = (1..=16u64).any(|seed| run_pool_dst(seed, PoolPlant::ReuseRetiredWorker).is_err());
        assert!(reuse_caught, "DST oracle must catch PoolPlant::ReuseRetiredWorker");
    }

    #[test]
    fn loopback_tracks_untracked_fs_reads_and_invalidates_on_edit_add_delete() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let dir = std::env::temp_dir().join(format!("blaze-native-bin-reads-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join(".sqlx")).expect("mkdir");
        std::fs::write(dir.join("Cargo.toml"), b"[package]\nname=\"demo\"\n").expect("cargo toml");
        std::fs::write(dir.join(".sqlx/q1.json"), b"{\"sql\":\"SELECT 1\"}").expect("q1");

        let pkg = Arc::new(
            Package::new(Files::Folder(dir.clone()), PackageEnv::set_only(Vec::new()).expect("env"))
                .expect("Package"),
        );
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };

        // Peer produces output WITHOUT ever calling `TrackPath` (simulating direct `std::fs::read`).
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(false);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            NativeBinConfig::STANDARD,
        );
        let dir_str = dir.to_str().expect("utf8");
        let paths = NativePaths { manifest_dir: Some(dir_str), workspace_root: None };
        let exp = srv
            .expand(
                &export,
                &call,
                Edition::E2021,
                Sandbox::new(Arc::clone(&pkg)),
                Limits::STANDARD,
                paths,
                &[Path::new("")],
                heap.alloc(),
                alloc,
            )
            .expect("expand");
        assert!(exp.cacheable);
        srv.shutdown();
        h.join().expect("join");

        let all_reads_hold = |pkg: &Package, reads: &Reads<'_>| -> bool {
            reads.list().iter().all(|entry| {
                let subj = reads.subject(entry);
                let Ok(now) = crate::hook::read_now(pkg, subj) else { return false };
                now == entry.answer
            })
        };

        // 1. Unchanged directory -> every recorded read holds (cache HIT!).
        assert!(all_reads_hold(&pkg, &exp.produced.reads), "unchanged tree must validate");

        // 2. Modifying an UNTRACKED file inside the granted root invalidates cache!
        std::fs::write(dir.join(".sqlx/q1.json"), b"{\"sql\":\"SELECT 2\"}").expect("edit q1");
        assert!(!all_reads_hold(&pkg, &exp.produced.reads), "editing untracked file must invalidate reads");
        std::fs::write(dir.join(".sqlx/q1.json"), b"{\"sql\":\"SELECT 1\"}").expect("restore q1");
        assert!(all_reads_hold(&pkg, &exp.produced.reads), "restored file must validate again");

        // 3. Adding a new file inside the granted root invalidates cache via dir listing!
        std::fs::write(dir.join(".sqlx/q2.json"), b"{}").expect("add q2");
        assert!(!all_reads_hold(&pkg, &exp.produced.reads), "adding file must invalidate reads");
        std::fs::remove_file(dir.join(".sqlx/q2.json")).expect("rm q2");
        assert!(all_reads_hold(&pkg, &exp.produced.reads), "removing added file must validate again");

        // 4. Deleting an existing file invalidates cache!
        std::fs::remove_file(dir.join(".sqlx/q1.json")).expect("rm q1");
        assert!(!all_reads_hold(&pkg, &exp.produced.reads), "deleting file must invalidate reads");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn loopback_refuses_host_checkout_path_leak_in_tokens() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let pkg = make_test_package(&[], &[]);
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "leak".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };

        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);

                // Emit a string literal containing the host checkout path.
                let mut ts_req = vec![Method::TsFromStr as u8];
                WireWriter { out: &mut ts_req }.str("const P: &str = \"/home/ix/secret-checkout/pkg/data\";");
                write_child_msg(&mut fd, &ChildMsg::Dispatch { bytes: &ts_req });
                let rep = read_host_frame(&mut fd, &mut buf).expect("reply");
                let HostMsg::Reply { bytes: rep_bytes } = decode_host_body(&rep).expect("reply") else {
                    panic!("expected Reply");
                };
                let mut wr = WireReader::new(rep_bytes);
                assert_eq!(wr.u8().expect("ok"), 0);
                assert!(wr.some().expect("some"));
                let out_handle = wr.handle().expect("handle");

                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(true);
                ww.handle(out_handle);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            NativeBinConfig::STANDARD,
        );
        let paths = NativePaths {
            manifest_dir: Some("/home/ix/secret-checkout/pkg"),
            workspace_root: Some("/home/ix/secret-checkout"),
        };
        let err = match srv.expand(
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(pkg),
            Limits::STANDARD,
            paths,
            &[],
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("host path leak in tokens must be refused"),
            Err(e) => e,
        };
        assert!(matches!(err, CallError::Refused(ref msg) if msg.contains("leaked host checkout path")));
        srv.shutdown();
        h.join().expect("join");
    }

    #[test]
    fn loopback_marks_uncacheable_when_file_mutates_mid_expansion() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let dir = std::env::temp_dir().join(format!("blaze-native-bin-mid-edit-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join(".sqlx")).expect("mkdir");
        std::fs::write(dir.join(".sqlx/q1.json"), b"{\"sql\":\"SELECT 1\"}").expect("q1");

        let pkg = Arc::new(
            Package::new(Files::Folder(dir.clone()), PackageEnv::set_only(Vec::new()).expect("env"))
                .expect("Package"),
        );
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };

        let target_file = dir.join(".sqlx/q1.json");
        let (mut srv, h) = run_loopback_peer(
            move |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                // Simulate concurrent external edit between pre-snapshot and post-snapshot!
                std::fs::write(&target_file, b"{\"sql\":\"SELECT 999\"}").expect("mid-edit");
                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(false);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            NativeBinConfig::STANDARD,
        );
        let dir_str = dir.to_str().expect("utf8");
        let paths = NativePaths { manifest_dir: Some(dir_str), workspace_root: None };
        let exp = srv
            .expand(
                &export,
                &call,
                Edition::E2021,
                Sandbox::new(Arc::clone(&pkg)),
                Limits::STANDARD,
                paths,
                &[Path::new("")],
                heap.alloc(),
                alloc,
            )
            .expect("expand succeeds even when uncacheable");
        assert!(!exp.cacheable, "mid-expansion file mutation MUST set cacheable=false");
        assert!(
            exp.produced.reads.askable().is_err(),
            "uncacheable expansion MUST carry non-askable ProcMacro read so blaze-expand never persists it"
        );
        assert!(
            crate::hook::read_now(&pkg, UNCACHEABLE_SUBJECT).is_err(),
            "uncacheable sentinel subject must never validate as held"
        );
        srv.shutdown();
        h.join().expect("join");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn loopback_tracks_symlink_link_target_retarget_with_identical_len_and_bytes() {
        use std::os::unix::fs::symlink;
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let dir = std::env::temp_dir().join(format!("blaze-native-bin-symlink-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        // Two target files with EQUAL path lengths and IDENTICAL contents.
        std::fs::write(dir.join("a.sql"), b"SELECT 42").expect("a.sql");
        std::fs::write(dir.join("b.sql"), b"SELECT 42").expect("b.sql");
        symlink("a.sql", dir.join("link.sql")).expect("symlink a");

        let pkg = Arc::new(
            Package::new(Files::Folder(dir.clone()), PackageEnv::set_only(Vec::new()).expect("env"))
                .expect("Package"),
        );
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };

        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(false);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            NativeBinConfig::STANDARD,
        );
        let dir_str = dir.to_str().expect("utf8");
        let exp = srv
            .expand(
                &export,
                &call,
                Edition::E2021,
                Sandbox::new(Arc::clone(&pkg)),
                Limits::STANDARD,
                NativePaths { manifest_dir: Some(dir_str), workspace_root: None },
                &[Path::new("")],
                heap.alloc(),
                alloc,
            )
            .expect("expand");
        assert!(exp.cacheable);
        srv.shutdown();
        h.join().expect("join");

        let all_reads_hold = |pkg: &Package, reads: &Reads<'_>| -> bool {
            reads.list().iter().all(|entry| {
                let subj = reads.subject(entry);
                let Ok(now) = crate::hook::read_now(pkg, subj) else { return false };
                now == entry.answer
            })
        };
        assert!(
            exp.produced.reads.list().iter().any(|e| exp.produced.reads.subject(e) == "link:link.sql"),
            "granted-tree snapshot must record `link:link.sql` digest"
        );
        assert!(all_reads_hold(&pkg, &exp.produced.reads), "initial symlink must hold");

        // Retarget symlink to `b.sql` (same target length AND same bytes!) — `link:link.sql` MUST invalidate!
        std::fs::remove_file(dir.join("link.sql")).expect("rm link");
        symlink("b.sql", dir.join("link.sql")).expect("symlink b");
        assert!(
            !all_reads_hold(&pkg, &exp.produced.reads),
            "retargeting symlink to equal-length path with identical content must invalidate reads"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn loopback_marks_uncacheable_when_snapshot_byte_cap_exceeded() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let dir = std::env::temp_dir().join(format!("blaze-native-bin-byte-cap-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        // Write a 4 KiB file and set snapshot_max_file_bytes = 1024 so streaming short-circuits.
        std::fs::write(dir.join("big.bin"), vec![0xABu8; 4096]).expect("big.bin");

        let pkg = Arc::new(
            Package::new(Files::Folder(dir.clone()), PackageEnv::set_only(Vec::new()).expect("env"))
                .expect("Package"),
        );
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };

        let cfg = NativeBinConfig {
            snapshot_max_file_bytes: 1024,
            snapshot_max_total_bytes: 2048,
            ..NativeBinConfig::STANDARD
        };
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(false);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            cfg,
        );
        let dir_str = dir.to_str().expect("utf8");
        let exp = srv
            .expand(
                &export,
                &call,
                Edition::E2021,
                Sandbox::new(Arc::clone(&pkg)),
                Limits::STANDARD,
                NativePaths { manifest_dir: Some(dir_str), workspace_root: None },
                &[Path::new("")],
                heap.alloc(),
                alloc,
            )
            .expect("expand succeeds");
        assert!(!exp.cacheable, "exceeding snapshot byte cap MUST set cacheable=false");
        assert!(
            exp.produced.reads.askable().is_err(),
            "uncacheable expansion MUST carry non-askable ProcMacro read so blaze-expand never persists it"
        );
        srv.shutdown();
        h.join().expect("join");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn loopback_workspace_member_snapshots_only_manifest_dir_ignoring_huge_sibling() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let ws = std::env::temp_dir().join(format!("blaze-native-bin-ws-member-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&ws);
        std::fs::create_dir_all(ws.join("crates/app/.sqlx")).expect("mkdir app");
        std::fs::create_dir_all(ws.join("crates/unrelated")).expect("mkdir unrelated");
        std::fs::write(ws.join("crates/app/Cargo.toml"), b"[package]\nname=\"app\"\n").expect("app toml");
        std::fs::write(ws.join("crates/app/.sqlx/q1.json"), b"{\"sql\":\"SELECT 1\"}").expect("q1");
        // Huge unrelated sibling file exceeding the snapshot byte cap (4 KiB > 1 KiB cap):
        // must NOT trip the focal member's snapshot or prevent incremental caching!
        std::fs::write(ws.join("crates/unrelated/huge.bin"), vec![0xEEu8; 4096]).expect("huge sibling");

        let root = crate::script_sandbox::ScriptRoot::member("crates/app").expect("member root");
        let pkg = Arc::new(
            Package::new(
                Files::Member { workspace: ws.clone(), root },
                PackageEnv::set_only(Vec::new()).expect("env"),
            )
            .expect("Package"),
        );
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("crates/app/src/lib.rs"), call_path: blaze_expand::CallPath::Written };

        let cfg = NativeBinConfig {
            snapshot_max_file_bytes: 1024,
            snapshot_max_total_bytes: 2048,
            ..NativeBinConfig::STANDARD
        };
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                // Query CARGO_MANIFEST_DIR -> must receive "." (zero host paths)
                write_child_msg(&mut fd, &ChildMsg::EnvVar { name: "CARGO_MANIFEST_DIR" });
                let rep = read_host_frame(&mut fd, &mut buf).expect("env rep");
                assert_eq!(decode_host_body(&rep).expect("env"), HostMsg::EnvVal { value: Some(".") });
                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(false);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            cfg,
        );
        let app_dir = ws.join("crates/app");
        let exp = srv
            .expand(
                &export,
                &call,
                Edition::E2021,
                Sandbox::new(Arc::clone(&pkg)),
                Limits::STANDARD,
                NativePaths {
                    manifest_dir: Some(app_dir.to_str().expect("utf8")),
                    workspace_root: Some(ws.to_str().expect("utf8")),
                },
                &[Path::new("crates/app")],
                heap.alloc(),
                alloc,
            )
            .expect("expand");
        assert!(
            exp.cacheable,
            "member snapshot scoped to manifest_dir must stay cacheable despite huge unrelated workspace sibling"
        );
        srv.shutdown();
        h.join().expect("join");

        let all_reads_hold = |pkg: &Package, reads: &Reads<'_>| -> bool {
            reads.list().iter().all(|entry| {
                let subj = reads.subject(entry);
                let Ok(now) = crate::hook::read_now(pkg, subj) else { return false };
                now == entry.answer
            })
        };
        assert!(all_reads_hold(&pkg, &exp.produced.reads), "initial workspace member must hold");

        // Editing an unrelated sibling outside `crates/app` must NOT invalidate `crates/app` reads.
        std::fs::write(ws.join("crates/unrelated/huge.bin"), vec![0xFFu8; 4096]).expect("edit unrelated");
        assert!(
            all_reads_hold(&pkg, &exp.produced.reads),
            "unrelated sibling outside member manifest_dir must not be snapshotted or invalidate cache"
        );

        // Editing a file INSIDE the focal member's `manifest_dir` MUST invalidate cached reads!
        std::fs::write(ws.join("crates/app/.sqlx/q1.json"), b"{\"sql\":\"SELECT 2\"}").expect("edit q1");
        assert!(
            !all_reads_hold(&pkg, &exp.produced.reads),
            "editing file inside focal member manifest_dir must invalidate cached reads"
        );
        let _ = std::fs::remove_dir_all(&ws);
    }

    #[test]
    fn native_bin_pool_slot_semaphore_bounds_concurrency_and_times_out_when_saturated() {
        let cfg = NativeBinConfig {
            max_workers: 2,
            ..NativeBinConfig::STANDARD
        };
        let pool = NativeBinPool::new(cfg);
        let clock = TestClock::new();
        let s1 = pool.acquire_slot(Deadline::after(clock.now(), Duration::from_millis(200)), &clock).expect("slot 1");
        let s2 = pool.acquire_slot(Deadline::after(clock.now(), Duration::from_millis(200)), &clock).expect("slot 2");
        let id1 = s1.slot.expect("id1").worker_id;
        let id2 = s2.slot.expect("id2").worker_id;
        assert_ne!(id1, id2, "every slot must get a unique worker_id");

        // 3rd concurrent acquire must time out promptly when max_workers=2 is saturated.
        let err = match pool.acquire_slot(Deadline::after(clock.now(), Duration::from_millis(40)), &clock) {
            Ok(_) => panic!("saturated pool must time out"),
            Err(e) => e,
        };
        assert!(matches!(err, CallError::Limit { limit: ProcLimit::Fuel, .. }));

        // Dropping s1 releases its slot; next acquire succeeds with a brand-new worker_id (never id1!).
        drop(s1);
        let s3 = pool.acquire_slot(Deadline::after(clock.now(), Duration::from_millis(200)), &clock).expect("slot 3");
        let id3 = s3.slot.expect("id3").worker_id;
        assert_ne!(id3, id1, "retired worker ID must never be reused");
        assert_ne!(id3, id2, "live worker ID must never be reused");
        drop(s2);
        drop(s3);
        assert_eq!(crate::host::lock(&pool.shared.state).core.active(), 0);
    }

    #[cfg(unix)]
    #[test]
    fn loopback_fifo_in_granted_dir_returns_uncacheable_without_hanging() {
        use std::ffi::CString;
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let dir = std::env::temp_dir().join(format!("blaze-native-bin-fifo-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        std::fs::write(dir.join("ok.txt"), b"hello").expect("ok.txt");
        let fifo = dir.join("pipe.fifo");
        let c_fifo = CString::new(fifo.to_str().expect("utf8")).expect("cstr");
        // SAFETY: `c_fifo` is a valid NUL-terminated path passed to POSIX `mkfifo`.
        let rc = unsafe { libc::mkfifo(c_fifo.as_ptr(), 0o600) };
        assert_eq!(rc, 0, "mkfifo failed");

        let pkg = Arc::new(
            Package::new(Files::Folder(dir.clone()), PackageEnv::set_only(Vec::new()).expect("env"))
                .expect("Package"),
        );
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };

        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(false);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            NativeBinConfig::STANDARD,
        );
        let dir_str = dir.to_str().expect("utf8");
        let exp = srv
            .expand(
                &export,
                &call,
                Edition::E2021,
                Sandbox::new(Arc::clone(&pkg)),
                Limits::STANDARD,
                NativePaths { manifest_dir: Some(dir_str), workspace_root: None },
                &[Path::new("")],
                heap.alloc(),
                alloc,
            )
            .expect("expand with FIFO must complete immediately without hanging");
        assert!(!exp.cacheable, "FIFO in granted dir must mark expansion uncacheable");
        assert!(exp.produced.reads.askable().is_err(), "uncacheable expansion must not be askable/persistable");
        srv.shutdown();
        h.join().expect("join");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn loopback_expired_snapshot_deadline_returns_timeout_error() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let dir = std::env::temp_dir().join(format!("blaze-native-bin-snap-timeout-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        std::fs::write(dir.join("a.txt"), b"hello").expect("a.txt");

        let pkg = Arc::new(
            Package::new(Files::Folder(dir.clone()), PackageEnv::set_only(Vec::new()).expect("env"))
                .expect("Package"),
        );
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };

        let cfg = NativeBinConfig {
            call_timeout: Duration::ZERO,
            ..NativeBinConfig::STANDARD
        };
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                if read_host_frame(&mut fd, &mut buf).is_some() {
                    let _ = try_write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                    let _ = read_host_frame(&mut fd, &mut buf);
                }
            },
            cfg,
        );
        srv.handshake(alloc).expect("handshake");
        let dir_str = dir.to_str().expect("utf8");
        let err = match srv.expand(
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(Arc::clone(&pkg)),
            Limits::STANDARD,
            NativePaths { manifest_dir: Some(dir_str), workspace_root: None },
            &[Path::new("")],
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("zero call_timeout must time out snapshot"),
            Err(err) => err,
        };
        assert!(matches!(err, CallError::Limit { limit: ProcLimit::Fuel, .. }), "expected Fuel timeout, got {err:?}");
        srv.shutdown();
        h.join().expect("join");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn loopback_listed_package_snapshots_actual_materialized_dir_and_catches_tampering() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mat_dir = std::env::temp_dir().join(format!("blaze-native-bin-listed-mat-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&mat_dir);
        std::fs::create_dir_all(&mat_dir).expect("mkdir");
        std::fs::write(mat_dir.join("Cargo.toml"), b"[package]\nname=\"listed\"\n").expect("write");
        std::fs::write(mat_dir.join("data.txt"), b"v1").expect("write");

        let pkg = make_test_package(
            &[],
            &[
                ("Cargo.toml", b"[package]\nname=\"listed\"\n"),
                ("data.txt", b"v1"),
            ],
        );
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };
        let mat_str = mat_dir.to_str().expect("utf8");

        // 1. Clean materialized dir matching Files::Listed -> cacheable=true.
        let (mut srv, h) = run_loopback_peer(
            |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(false);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            NativeBinConfig::STANDARD,
        );
        let clean = srv
            .expand(
                &export,
                &call,
                Edition::E2021,
                Sandbox::new(Arc::clone(&pkg)),
                Limits::STANDARD,
                NativePaths { manifest_dir: Some(mat_str), workspace_root: None },
                &[Path::new("")],
                heap.alloc(),
                alloc,
            )
            .expect("clean listed expand");
        assert!(clean.cacheable, "clean materialized Files::Listed dir must be cacheable");
        srv.shutdown();
        h.join().expect("join");

        // 2. Tamper with a file inside the materialized dir BEFORE expansion -> MUST be refused
        //    BEFORE sending `Expand` so the worker NEVER executes against tampered files!
        use std::sync::atomic::{AtomicBool, Ordering};
        let worker_saw_expand = Arc::new(AtomicBool::new(false));
        let worker_saw_expand_peer = Arc::clone(&worker_saw_expand);
        std::fs::write(mat_dir.join("data.txt"), b"TAMPERED").expect("tamper");
        let (mut srv2, h2) = run_loopback_peer(
            move |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                while let Some(body) = read_host_frame(&mut fd, &mut buf) {
                    if matches!(decode_host_body(&body), Ok(HostMsg::Expand { .. })) {
                        worker_saw_expand_peer.store(true, Ordering::SeqCst);
                    }
                }
            },
            NativeBinConfig::STANDARD,
        );
        let err = match srv2.expand(
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(Arc::clone(&pkg)),
            Limits::STANDARD,
            NativePaths { manifest_dir: Some(mat_str), workspace_root: None },
            &[Path::new("")],
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("tampered materialized dir MUST be refused before execution"),
            Err(err) => err,
        };
        assert!(
            matches!(err, CallError::Refused(ref msg) if msg.contains("materialized package directory")),
            "expected CallError::Refused for tampered materialized dir, got {err:?}"
        );
        srv2.shutdown();
        h2.join().expect("join");
        assert!(
            !worker_saw_expand.load(Ordering::SeqCst),
            "worker MUST NEVER receive HostMsg::Expand when materialized dir is tampered pre-call"
        );

        // 3. Restore clean file, then tamper MID-expansion -> post-check MUST also refuse output!
        std::fs::write(mat_dir.join("data.txt"), b"v1").expect("restore");
        let tamper_path = mat_dir.join("data.txt");
        let (mut srv3, h3) = run_loopback_peer(
            move |mut fd| {
                let mut buf = Vec::new();
                let _ = read_host_frame(&mut fd, &mut buf);
                write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
                let _ = read_host_frame(&mut fd, &mut buf);
                std::fs::write(&tamper_path, b"MID-TAMPERED").expect("mid-tamper");
                let mut out_bytes = Vec::new();
                let mut ww = WireWriter { out: &mut out_bytes };
                ww.ok(true);
                ww.some(false);
                write_child_msg(&mut fd, &ChildMsg::Output { bytes: &out_bytes });
                let _ = read_host_frame(&mut fd, &mut buf);
            },
            NativeBinConfig::STANDARD,
        );
        let mid_err = match srv3.expand(
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(Arc::clone(&pkg)),
            Limits::STANDARD,
            NativePaths { manifest_dir: Some(mat_str), workspace_root: None },
            &[Path::new("")],
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("mid-call mutation of materialized listed dir MUST refuse output"),
            Err(err) => err,
        };
        assert!(
            matches!(mid_err, CallError::Refused(ref msg) if msg.contains("mutated during")),
            "expected CallError::Refused for mid-call tampering, got {mid_err:?}"
        );
        srv3.shutdown();
        h3.join().expect("join");

        let _ = std::fs::remove_dir_all(&mat_dir);
    }

    #[test]
    fn pool_refuses_tampered_listed_tree_before_spawning_worker() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mat_dir = std::env::temp_dir().join(format!("blaze-native-bin-pre-spawn-refuse-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&mat_dir);
        std::fs::create_dir_all(&mat_dir).expect("mkdir");
        std::fs::write(mat_dir.join("Cargo.toml"), b"[package]\nname=\"listed\"\n").expect("write");
        // Tamper on disk before calling `NativeBinPool::expand`.
        std::fs::write(mat_dir.join("data.txt"), b"TAMPERED-BEFORE-SPAWN").expect("write tampered");

        let pkg = make_test_package(
            &[],
            &[
                ("Cargo.toml", b"[package]\nname=\"listed\"\n"),
                ("data.txt", b"original-v1"),
            ],
        );
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };
        let mat_str = mat_dir.to_str().expect("utf8");

        let pool = NativeBinPool::standard();
        // Pass a nonexistent binary path: if `spawn_worker` ran before pre-snapshot verification,
        // `expand` would fail trying to open/seal the binary instead of refusing the tampered tree!
        let fake_bin = Path::new("/nonexistent/blaze-never-spawned-native.bin");
        let fake_sha = "a".repeat(64);
        let err = match pool.expand(
            fake_bin,
            &fake_sha,
            &[mat_str],
            &[Path::new("")],
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(pkg),
            Limits::STANDARD,
            NativePaths { manifest_dir: Some(mat_str), workspace_root: None },
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("tampered listed dir must refuse before spawning worker"),
            Err(err) => err,
        };
        assert!(
            matches!(err, CallError::Refused(ref msg) if msg.contains("materialized package directory")),
            "expected pre-spawn CallError::Refused for tampered listed tree, got {err:?}"
        );
        let _ = std::fs::remove_dir_all(&mat_dir);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn pool_refuses_corrupted_native_bin_and_binds_execution_to_sealed_memfd() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        let dir = std::env::temp_dir().join(format!("blaze-native-bin-verified-exec-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let real_sh = std::fs::canonicalize("/bin/sh").expect("canonicalize /bin/sh");
        let sh_bytes = std::fs::read(&real_sh).expect("read /bin/sh");
        let good_sha = blaze_hex::encode_in(&blaze_sha256::digest(&sh_bytes), alloc);

        let bin_path = dir.join("native.bin");
        std::fs::write(&bin_path, &sh_bytes).expect("write native.bin");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(&bin_path, std::fs::Permissions::from_mode(0o755)).expect("chmod");
        }

        let pkg = make_test_package(&[], &[]);
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };
        let pool = NativeBinPool::standard();

        // 1. Overwrite `native.bin` on disk AFTER pool construction -> `pool.expand` MUST refuse
        //    with `CallError::Refused` naming SHA-256 mismatch without executing tampered bytes!
        std::fs::write(&bin_path, b"TAMPERED-ON-DISK-BINARY").expect("tamper native.bin");
        let mismatch_err = match pool.expand(
            &bin_path,
            good_sha.as_str(),
            &[],
            &[],
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(Arc::clone(&pkg)),
            Limits::STANDARD,
            NativePaths::default(),
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("corrupted native.bin must be refused"),
            Err(err) => err,
        };
        assert!(
            matches!(mismatch_err, CallError::Refused(ref msg) if msg.contains("SHA-256 mismatch")),
            "expected SHA-256 mismatch refusal, got {mismatch_err:?}"
        );

        // 2. Restore valid `/bin/sh`, seal into kernel-immutable `VerifiedExec`, overwrite disk
        //    file with garbage AFTER sealing, verify sealed bytes stay intact, AND launch the
        //    sealed `memfd` live under Landlock + seccomp via `start_served_read_only_with_exec`!
        std::fs::write(&bin_path, &sh_bytes).expect("restore native.bin");
        let (io, root_dir) = pool.world().expect("pool world");
        let cx = io.cx(Duration::from_secs(10), TASK_FRAME).expect("cx");
        let verified = verify_and_seal_native_bin(root_dir, &cx, &bin_path, good_sha.as_str(), alloc)
            .expect("verify_and_seal_native_bin");

        // Corrupt on-disk binary after sealing — sealed `memfd` MUST remain immune!
        std::fs::write(&bin_path, b"GARBAGE-AFTER-SEAL").expect("overwrite after seal");
        let mut sealed_hasher = blaze_sha256::Sha256::new();
        verified
            .stream_chunks(&cx, |chunk| {
                sealed_hasher.update(chunk);
            })
            .expect("stream sealed");
        let sealed_hex = blaze_hex::encode_in(&sealed_hasher.finish(), alloc);
        assert_eq!(sealed_hex.as_str(), good_sha.as_str(), "sealed memfd must preserve verified bytes");

        // Launch the kernel-sealed `memfd` directly under Landlock + seccomp (`execveat(..., AT_EMPTY_PATH)`):
        // succeeds and exits 0 even though `bin_path` on disk now contains garbage!
        let spawner = io.need_host().expect("host").spawner().expect("spawner");
        let bin_str = bin_path.to_str().expect("utf8");
        let dir_str = dir.to_str().expect("utf8");
        let spec = RunSpec {
            program: bin_str,
            arg0: None,
            args: &["-c", "exit 0"],
            env: &[],
            dir: dir_str,
            streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
            own_group: false,
            parent_death: ParentDeath::Channel,
        };
        let started = start_served_read_only_with_exec(
            &spawner,
            &cx,
            &spec,
            &[dir_str],
            NativeBinConfig::STANDARD.worker_budget,
            Some(&verified),
            alloc,
        )
        .expect("sealed memfd must execute cleanly under Landlock + seccomp even after on-disk overwrite");
        let wait_deadline = Deadline::after(started.child.now(), Duration::from_secs(5));
        match started.child.wait(wait_deadline).expect("wait sealed child") {
            bstd::procs::Waited::Ended(reaped) => {
                assert_eq!(reaped.exit, bstd::procs::Exit::Exited(0), "sealed /bin/sh -c 'exit 0' must exit 0");
            }
            bstd::procs::Waited::Running(child) => {
                let _ = child.kill();
                panic!("sealed /bin/sh timed out");
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Time spent waiting to acquire a worker slot in `NativeBinPool` must be subtracted from the
    /// single `call_timeout` budget carried across slot acquisition, pre-snapshot, spawn/handshake,
    /// and expansion — total wall time is bounded by one `call_timeout`, never `2T` or `3T`.
    #[test]
    fn worker_slot_wait_is_subtracted_from_single_call_deadline() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let call_timeout = Duration::from_millis(180);
        let cfg = NativeBinConfig {
            max_workers: 1,
            call_timeout,
            handshake_timeout: call_timeout,
            ..NativeBinConfig::STANDARD
        };
        let pool = Arc::new(NativeBinPool::new(cfg));

        // Hold the sole worker slot for 100 ms; with a single 180 ms call_deadline created BEFORE
        // `acquire_slot`, only ~80 ms remain for the loopback worker's expansion. A worker that
        // stalls 140 ms must time out at ~180 ms total (NOT 100 + 180 = 280 ms!).
        let clock = TestClock::new();
        let call_deadline = Deadline::after(clock.now(), call_timeout);
        let started = std::time::Instant::now();

        let holder_pool = Arc::clone(&pool);
        let (tx, rx) = std::sync::mpsc::channel();
        let holder = thread::spawn(move || {
            let h_clock = TestClock::new();
            let _slot = holder_pool
                .acquire_slot(Deadline::after(h_clock.now(), Duration::from_secs(2)), &h_clock)
                .expect("holder acquires sole slot");
            tx.send(()).expect("signal acquired");
            thread::sleep(Duration::from_millis(100));
        });
        rx.recv().expect("holder holds slot");

        let _slot = pool
            .acquire_slot(call_deadline, &clock)
            .expect("caller acquires slot after 100 ms wait");
        let after_slot = started.elapsed();
        assert!(after_slot >= Duration::from_millis(85), "expected slot wait >= 85ms, got {after_slot:?}");

        let (parent, child_end) = channel::pair().expect("socketpair");
        let child_file = std::fs::File::from(child_end.into_fd());
        let peer = thread::spawn(move || {
            let mut fd = child_file;
            let mut buf = Vec::new();
            let _ = read_host_frame(&mut fd, &mut buf);
            let _ = try_write_child_msg(&mut fd, &ChildMsg::HelloAck { magic: MAGIC, version: PROTO_VERSION });
            let _ = read_host_frame(&mut fd, &mut buf);
            // Stall 140 ms (> ~80 ms remaining in shared deadline, < 180 ms fresh call_timeout).
            thread::sleep(Duration::from_millis(140));
            let _ = try_write_child_msg(&mut fd, &ChildMsg::Panic { message: "too late" });
        });
        let mut server = NativeBinServer::new(ChannelTransport::new(parent, clock), cfg);
        let pkg = make_test_package(&[], &[]);
        let export = Exported { index: 0, kind: ProcKind::FnLike, name: "q".to_owned(), helpers: Vec::new() };
        let input = lex("", Edition::E2021, alloc).expect("lex");
        let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: blaze_expand::CallPath::Written };
        let err = match server.expand_with_pre(
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(Arc::clone(&pkg)),
            Limits::STANDARD,
            NativePaths::default(),
            &[],
            None,
            Some(call_deadline),
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("expected shared call_deadline timeout after slot wait"),
            Err(err) => err,
        };
        let total = started.elapsed();
        server.shutdown();
        drop(_slot);
        holder.join().expect("holder join");
        peer.join().expect("peer join");
        assert!(
            matches!(err, CallError::Limit { limit: ProcLimit::Fuel, .. }),
            "expected Fuel timeout from shared deadline, got {err:?}"
        );
        assert!(
            total < Duration::from_millis(250),
            "slot wait was NOT subtracted from call_deadline: total={total:?} (expected ~180ms, not ~280ms)"
        );

        // Also exercise `NativeBinPool::expand` directly: hold the sole slot longer than
        // `call_timeout` (180 ms) and confirm `pool.expand` bounds the wait to one `call_timeout`.
        let holder_pool2 = Arc::clone(&pool);
        let (tx2, rx2) = std::sync::mpsc::channel();
        let holder2 = thread::spawn(move || {
            let h_clock = TestClock::new();
            let _slot = holder_pool2
                .acquire_slot(Deadline::after(h_clock.now(), Duration::from_secs(2)), &h_clock)
                .expect("holder2 acquires sole slot");
            tx2.send(()).expect("signal holder2");
            thread::sleep(Duration::from_millis(260));
        });
        rx2.recv().expect("holder2 holds slot");
        let t2 = std::time::Instant::now();
        let good_sha = "0".repeat(64);
        let pool_err = match pool.expand(
            Path::new("/nonexistent-native-bin"),
            &good_sha,
            &[],
            &[],
            &export,
            &call,
            Edition::E2021,
            Sandbox::new(pkg),
            Limits::STANDARD,
            NativePaths::default(),
            heap.alloc(),
            alloc,
        ) {
            Ok(_) => panic!("expected pool.expand slot timeout"),
            Err(err) => err,
        };
        let elapsed2 = t2.elapsed();
        holder2.join().expect("holder2 join");
        assert!(
            matches!(pool_err, CallError::Limit { limit: ProcLimit::Fuel, .. }),
            "expected Fuel timeout from pool.expand, got {pool_err:?}"
        );
        assert!(
            elapsed2 < Duration::from_millis(250),
            "pool.expand exceeded single call_timeout: {elapsed2:?}"
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn verify_and_seal_refuses_oversized_native_bin_without_allocating_past_cap() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let dir = std::env::temp_dir().join(format!("blaze-native-bin-oversized-seal-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let bin_path = dir.join("native.bin");
        let sparse = std::fs::File::create(&bin_path).expect("create sparse");
        sparse.set_len(256 * 1024).expect("set_len 256 KiB");
        drop(sparse);

        let pool = NativeBinPool::standard();
        let (io, root_dir) = pool.world().expect("pool world");
        let cx = io.cx(Duration::from_secs(10), TASK_FRAME).expect("cx");
        let dummy_sha = "0".repeat(64);
        let small_cap = 64 * 1024;
        let err = match verify_and_seal_native_bin_with_limit(
            root_dir,
            &cx,
            &bin_path,
            &dummy_sha,
            small_cap,
            alloc,
        ) {
            Ok(_) => panic!("oversized sparse native.bin must be refused"),
            Err(err) => err,
        };
        assert!(
            matches!(err, CallError::Refused(ref msg) if msg.contains("maximum allowed size")),
            "expected Refused size-limit error, got {err:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// `NativeBinPool::spawn_worker` must open its task context (`io.cx`) with the wall-clock
    /// `remaining` budget alone, never clamped by `worker_budget.cpu` (CPU time != wall time).
    #[cfg(target_os = "linux")]
    #[test]
    fn spawn_worker_task_deadline_uses_call_remaining_not_cpu_budget() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let real_sh = std::fs::canonicalize("/bin/sh").expect("canonicalize /bin/sh");
        let sh_bytes = std::fs::read(&real_sh).expect("read /bin/sh");
        let sh_sha = blaze_hex::encode_in(&blaze_sha256::digest(&sh_bytes), alloc);

        // With `worker_budget.cpu = 1 ns` (tiny CPU budget) and `call_timeout = 5 s` (ample wall
        // budget), clamping `io.cx` to `worker_budget.cpu` would immediately fail `open_and_seal`
        // with `CallError::Limit { limit: ProcLimit::Fuel, .. }`. Keeping `io.cx` on `remaining`
        // alone lets sealing and spawning complete normally (failing only when `/bin/sh` exits
        // without speaking the proc-macro bridge handshake).
        let cfg = NativeBinConfig {
            call_timeout: Duration::from_secs(5),
            handshake_timeout: Duration::from_secs(2),
            worker_budget: Budget {
                cpu: Duration::from_nanos(1),
                memory: DEFAULT_WORKER_MEMORY_BUDGET,
                steps: None,
            },
            ..NativeBinConfig::STANDARD
        };
        let pool = NativeBinPool::new(cfg);
        let (io, _) = pool.world().expect("pool world");
        let clock = BstdClock(io.clock().expect("clock"));
        let call_deadline = Deadline::after(clock.now(), cfg.call_timeout);
        let err = match pool.spawn_worker(
            &real_sh,
            real_sh.to_str().expect("utf8"),
            sh_sha.as_str(),
            &[],
            "/",
            call_deadline,
            &clock,
            alloc,
        ) {
            Ok(_) => panic!("/bin/sh is not a proc-macro worker"),
            Err(err) => err,
        };
        assert!(
            !matches!(err, CallError::Limit { limit: ProcLimit::Fuel, .. }),
            "task wall-clock deadline was wrongly clamped to worker_budget.cpu: {err:?}"
        );
    }

    /// `NativeBinServer::shutdown_by` and the pool-owned persistent reaper must:
    /// 1. Return within the caller's deadline without blocking on uninterruptible (`D`-state)
    ///    workers,
    /// 2. Retain many (20+) stuck handles in the single persistent reaper queue with zero
    ///    `mem::forget` and reap every single one once exitable, and
    /// 3. On reaper thread creation failure (`fail_spawn = true`), never synchronously drop the
    ///    unreaped handle on the caller's thread — keep it in the queue so a subsequent
    ///    non-blocking sweep or recovered reaper thread reaps it cleanly.
    #[test]
    fn shutdown_by_bounds_reap_wait_and_retires_uninterruptible_worker_asynchronously() {
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

        struct FakeStuckWorker {
            can_exit: Arc<AtomicBool>,
            reaped_count: Arc<AtomicUsize>,
            dropped_unreaped: Arc<AtomicBool>,
            reaped: bool,
        }

        impl Drop for FakeStuckWorker {
            fn drop(&mut self) {
                if !self.reaped {
                    self.dropped_unreaped.store(true, Ordering::SeqCst);
                }
            }
        }

        impl Reapable for FakeStuckWorker {
            fn try_reap(mut self) -> Option<Self> {
                if self.can_exit.load(Ordering::Acquire) {
                    self.reaped = true;
                    self.reaped_count.fetch_add(1, Ordering::SeqCst);
                    None
                } else {
                    Some(self)
                }
            }
        }

        struct StuckReapTransport {
            clock: TestClock,
            pool_shared: OwnArc<PoolShared<FakeStuckWorker>, SharedAlloc<'static>>,
            worker: FakeStuckWorker,
        }

        impl NativeBinTransport for StuckReapTransport {
            fn now(&self) -> Duration {
                self.clock.now()
            }

            fn send_frame(&mut self, _framed: &[u8], _deadline: Deadline) -> Result<(), TransportError> {
                Ok(())
            }

            fn recv_frame(
                &mut self,
                _into: &mut OwnVec<u8, SharedAlloc<'static>>,
                _max_frame: u32,
                _deadline: Deadline,
            ) -> Result<RecvFrame, TransportError> {
                Ok(RecvFrame::Closed)
            }

            fn shutdown_and_reap_by(self, deadline: Deadline) {
                let left = deadline.left(self.clock.now()).min(MAX_REAP_GRACE);
                if !left.is_zero() {
                    thread::sleep(left);
                }
                if let Some(stuck) = self.worker.try_reap() {
                    enqueue_stuck_reap(&self.pool_shared, stuck);
                }
            }
        }

        // 1. Enqueue 20 stuck handles (exceeding old 16-slot limit) through the single persistent
        //    reaper queue -> zero `mem::forget`, caller returns within deadline, all 20 reaped!
        let pool_shared = PoolShared::<FakeStuckWorker>::new(2);
        let can_exit = Arc::new(AtomicBool::new(false));
        let reaped_count = Arc::new(AtomicUsize::new(0));
        let dropped_unreaped = Arc::new(AtomicBool::new(false));

        let clock = TestClock::new();
        let deadline = Deadline::after(clock.now(), Duration::from_millis(50));
        let transport = StuckReapTransport {
            clock,
            pool_shared: pool_shared.share(),
            worker: FakeStuckWorker {
                can_exit: Arc::clone(&can_exit),
                reaped_count: Arc::clone(&reaped_count),
                dropped_unreaped: Arc::clone(&dropped_unreaped),
                reaped: false,
            },
        };
        let server = NativeBinServer::new(transport, NativeBinConfig::STANDARD);
        let t0 = std::time::Instant::now();
        server.shutdown_by(deadline);
        let shutdown_elapsed = t0.elapsed();
        assert!(
            shutdown_elapsed < Duration::from_millis(180),
            "shutdown_by blocked past deadline instead of queuing asynchronously: {shutdown_elapsed:?}"
        );
        for _ in 0..19 {
            enqueue_stuck_reap(
                &pool_shared,
                FakeStuckWorker {
                    can_exit: Arc::clone(&can_exit),
                    reaped_count: Arc::clone(&reaped_count),
                    dropped_unreaped: Arc::clone(&dropped_unreaped),
                    reaped: false,
                },
            );
        }
        assert_eq!(reaped_count.load(Ordering::SeqCst), 0);
        assert!(!dropped_unreaped.load(Ordering::SeqCst));

        // Release all 20 stuck workers: the single persistent reaper thread must reap every one.
        can_exit.store(true, Ordering::Release);
        let wait_start = std::time::Instant::now();
        while reaped_count.load(Ordering::SeqCst) < 20 {
            assert!(
                wait_start.elapsed() < Duration::from_secs(3),
                "persistent reaper did not reap all 20 queued workers (got {})",
                reaped_count.load(Ordering::SeqCst)
            );
            thread::sleep(Duration::from_millis(10));
        }
        assert!(!dropped_unreaped.load(Ordering::SeqCst), "no queued worker may be dropped unreaped");
        assert_eq!(crate::host::lock(&pool_shared.state).stuck_reaps.len(), 0);
        crate::host::lock(&pool_shared.state).pool_dropped = true;
        pool_shared.reaper_wake.notify_all();

        // 2. Simulated thread-spawn failure (`fail_spawn = true`): enqueue MUST NOT drop the
        //    unreaped handle on the caller thread, MUST retain it in `stuck_reaps`, and a
        //    subsequent non-blocking `sweep_stuck_reaps` once exitable MUST reap it cleanly!
        let fail_pool = PoolShared::<FakeStuckWorker>::new(1);
        crate::host::lock(&fail_pool.state).fail_spawn = true;
        let can_exit2 = Arc::new(AtomicBool::new(false));
        let reaped2 = Arc::new(AtomicUsize::new(0));
        let dropped_unreaped2 = Arc::new(AtomicBool::new(false));
        enqueue_stuck_reap(
            &fail_pool,
            FakeStuckWorker {
                can_exit: Arc::clone(&can_exit2),
                reaped_count: Arc::clone(&reaped2),
                dropped_unreaped: Arc::clone(&dropped_unreaped2),
                reaped: false,
            },
        );
        assert!(!dropped_unreaped2.load(Ordering::SeqCst), "spawn failure must NOT drop handle synchronously");
        assert_eq!(crate::host::lock(&fail_pool.state).stuck_reaps.len(), 1);
        assert!(!crate::host::lock(&fail_pool.state).reaper_running);
        assert_eq!(sweep_stuck_reaps(&fail_pool), 1);
        assert!(!dropped_unreaped2.load(Ordering::SeqCst));

        // Once the worker exits, a non-blocking sweep reaps it cleanly even while thread spawn
        // stays disabled!
        can_exit2.store(true, Ordering::Release);
        assert_eq!(sweep_stuck_reaps(&fail_pool), 0);
        assert_eq!(reaped2.load(Ordering::SeqCst), 1);
        assert!(!dropped_unreaped2.load(Ordering::SeqCst));

        // 3. On Linux, also verify `Served::kill_by` kills & reaps a live busy-loop confined
        //    worker cleanly within a bounded deadline.
        #[cfg(target_os = "linux")]
        {
            let heap = blaze_own::testing::heap();
            let alloc = heap.alloc();
            let real_sh = std::fs::canonicalize("/bin/sh").expect("canonicalize /bin/sh");
            let sh_bytes = std::fs::read(&real_sh).expect("read /bin/sh");
            let sh_sha = blaze_hex::encode_in(&blaze_sha256::digest(&sh_bytes), alloc);
            let pool = NativeBinPool::standard();
            let (io, root_dir) = pool.world().expect("pool world");
            let cx = io.cx(Duration::from_secs(10), TASK_FRAME).expect("cx");
            let verified = verify_and_seal_native_bin(root_dir, &cx, &real_sh, sh_sha.as_str(), alloc)
                .expect("seal /bin/sh");
            let spawner = io.need_host().expect("host").spawner().expect("spawner");
            let spec = RunSpec {
                program: real_sh.to_str().expect("utf8"),
                arg0: None,
                args: &["-c", "while true; do :; done"],
                env: &[],
                dir: "/",
                streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
                own_group: false,
                parent_death: ParentDeath::Channel,
            };
            let started = start_served_read_only_with_exec(
                &spawner,
                &cx,
                &spec,
                &[],
                NativeBinConfig::STANDARD.worker_budget,
                Some(&verified),
                alloc,
            )
            .expect("start confined busy loop");
            let reap_deadline = Deadline::after(started.child.now(), Duration::from_secs(2));
            let t_kill = std::time::Instant::now();
            match started.child.kill_by(reap_deadline).expect("kill_by") {
                RunWaited::Ended(reaped) => {
                    assert_eq!(reaped.exit, bstd::procs::Exit::Signaled(9));
                }
                RunWaited::Running(child) => {
                    let _ = child.kill();
                    panic!("expected busy-loop child to be reaped promptly by kill_by");
                }
            }
            assert!(t_kill.elapsed() < Duration::from_secs(1), "kill_by took too long");
        }
    }
}
