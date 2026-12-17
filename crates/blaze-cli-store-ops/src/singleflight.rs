//! Cross-worktree singleflight for remote/pack fetches (`fetch.<scope_hex16>.lock`).
//!
//! When N worktrees (or parallel `blaze` invocations sharing one `<home>/.blaze`) start cold at
//! the same moment against the same published set or pack closure, only ONE leader downloads from
//! the origin while the others wait on an OS exclusive flock (`ExclusiveLock::try_acquire` over
//! `STORE_ROOT`) with bounded exponential backoff (`Clock::sleep`, Rule 18).
//!
//! - **Sans-IO core (`SingleflightCore`):** owns the exact double-checked protocol
//!   (`CheckLocal -> TryLock -> ReloadLocal -> CheckLocal -> Fetch -> ReleaseLock`).
//! - **Crash-safe takeover:** OS advisory locks release automatically on process crash; a waiter
//!   acquires the lock, runs `ReloadLocal -> CheckLocal` (catching the leader-crashed-after-commit
//!   case with ZERO duplicate remote fetch!), and promotes itself to leader only if the commit
//!   never landed.
//! - **Bounded wait (Rule 18):** capped by both `max_wait_ns` and `max_polls`, returning typed
//!   `SingleflightError::TimedOut { scope, waited_ns, polls }`, never hanging.
//! - **DST proof (Rule 43):** `blaze-sim` tests race N worktrees with leader crash before/after
//!   commit, contention timeouts, and a `blaze_sim::control` check proving
//!   `SingleflightPlant::SkipRecheckAfterLock` is caught by the oracle.

use core::fmt;
use core::time::Duration;

use blaze_cas::plain::ExclusiveLock;
use blaze_cli_ui::util::metric;
use blaze_core::FileName;
use blaze_ids::ContentId;
use blaze_keyed::store::StoreError;
use blaze_cli_core::store_consts::STORE_ROOT;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::path::Path;

/// Planted bug switch for DST verification (Rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SingleflightPlant {
    None,
    /// Skips the post-lock `ReloadLocal -> CheckLocal` double-check: a waiter that wakes after
    /// the leader committed will redundantly re-fetch from the remote origin!
    SkipRecheckAfterLock,
}

/// Bounded wait parameters for `SingleflightCore` (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SingleflightConfig {
    /// First backoff sleep when contended (nanoseconds).
    pub initial_poll_ns: u64,
    /// Upper cap on a single backoff sleep (nanoseconds).
    pub max_poll_ns: u64,
    /// Total monotonic wait ceiling before returning `TimedOut` (nanoseconds).
    pub max_wait_ns: u64,
    /// Maximum contention poll cycles before returning `TimedOut`.
    pub max_polls: u32,
}

impl SingleflightConfig {
    /// Production default: 25 ms -> 500 ms backoff, 120 s total ceiling, 512 poll cap.
    pub const USUAL: SingleflightConfig = SingleflightConfig {
        initial_poll_ns: 25_000_000,
        max_poll_ns: 500_000_000,
        max_wait_ns: 120_000_000_000,
        max_polls: 512,
    };
}

/// Deterministic stack-allocated lock file leaf `fetch.<scope_hex16>.lock` (27 ASCII bytes).
pub fn lock_file_name(scope: &ContentId) -> [u8; 27] {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = [0u8; 27];
    out[0..6].copy_from_slice(b"fetch.");
    for i in 0..8 {
        let byte = scope.0[i];
        out[6 + i * 2] = HEX[usize::from(byte >> 4)];
        out[6 + i * 2 + 1] = HEX[usize::from(byte & 0x0f)];
    }
    out[22..27].copy_from_slice(b".lock");
    out
}

/// One action the driver performs on behalf of `SingleflightCore`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    /// Check whether the local store already holds the target scope/set.
    CheckLocal,
    /// Attempt non-blocking exclusive lock acquisition on `fetch.<scope_hex16>.lock`.
    TryLock,
    /// Contended: sleep via the explicit `Clock` until `until_ns` (monotonic ns since start).
    Sleep { until_ns: u64 },
    /// Refresh the local store's head/generation view from disk before re-checking.
    ReloadLocal,
    /// Holding the exclusive lock and confirmed still absent: execute the remote fetch.
    Fetch,
    /// Release the held exclusive lock before finishing.
    ReleaseLock,
    /// Terminal state with exact classification.
    Done(SingleflightOutcome),
}

/// Terminal classification of a singleflight run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SingleflightOutcome {
    /// Target was already present locally before contending on the lock.
    LocalHit,
    /// Another worktree fetched and committed while we waited; zero remote fetch here.
    WaitedForPeer { waited_ns: u64, polls: u32 },
    /// This process held the exclusive lock and fetched from the origin.
    Fetched { waited_ns: u64, polls: u32 },
    /// Bounded wait expired while another holder kept the lock (Rule 18).
    TimedOut { waited_ns: u64, polls: u32 },
    /// Fetch failed while holding the lock (lock was cleanly released first).
    FetchFailed,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    InitialCheck,
    Acquiring,
    WaitingForSleep,
    ReloadingAfterSleep,
    RecheckAfterSleep,
    ReloadingAfterLock,
    RecheckAfterLock,
    Fetching,
    Releasing { outcome: SingleflightOutcome },
    Finished(SingleflightOutcome),
}

/// Pure sans-IO cross-worktree singleflight state machine (zero IO, zero allocation).
#[derive(Clone, Copy, Debug)]
struct SingleflightCore {
    config: SingleflightConfig,
    plant: SingleflightPlant,
    phase: Phase,
    start_ns: u64,
    now_ns: u64,
    polls: u32,
    next_backoff_ns: u64,
    waited_any: bool,
    holds_lock: bool,
}

impl SingleflightCore {
    fn new(now_ns: u64, config: SingleflightConfig) -> Self {
        Self::planted(now_ns, config, SingleflightPlant::None)
    }

    fn planted(now_ns: u64, config: SingleflightConfig, plant: SingleflightPlant) -> Self {
        let initial = config.initial_poll_ns.max(1);
        Self {
            config,
            plant,
            phase: Phase::InitialCheck,
            start_ns: now_ns,
            now_ns,
            polls: 0,
            next_backoff_ns: initial,
            waited_any: false,
            holds_lock: false,
        }
    }

    fn next_step(&self) -> Step {
        match self.phase {
            Phase::InitialCheck | Phase::RecheckAfterSleep | Phase::RecheckAfterLock => Step::CheckLocal,
            Phase::Acquiring => Step::TryLock,
            Phase::WaitingForSleep => Step::Sleep { until_ns: self.now_ns.saturating_add(self.next_backoff_ns) },
            Phase::ReloadingAfterSleep | Phase::ReloadingAfterLock => Step::ReloadLocal,
            Phase::Fetching => Step::Fetch,
            Phase::Releasing { .. } => Step::ReleaseLock,
            Phase::Finished(outcome) => Step::Done(outcome),
        }
    }

    /// Feeds the result of `Step::CheckLocal`.
    fn on_local_check(&mut self, present: bool) {
        let waited_ns = self.now_ns.saturating_sub(self.start_ns);
        match self.phase {
            Phase::InitialCheck => {
                if present {
                    self.phase = Phase::Finished(SingleflightOutcome::LocalHit);
                } else {
                    self.phase = Phase::Acquiring;
                }
            }
            Phase::RecheckAfterSleep => {
                if present {
                    self.phase = Phase::Finished(SingleflightOutcome::WaitedForPeer { waited_ns, polls: self.polls });
                } else if waited_ns >= self.config.max_wait_ns || self.polls >= self.config.max_polls {
                    self.phase = Phase::Finished(SingleflightOutcome::TimedOut { waited_ns, polls: self.polls });
                } else {
                    self.phase = Phase::Acquiring;
                }
            }
            Phase::RecheckAfterLock => {
                if present {
                    let outcome = if self.waited_any {
                        SingleflightOutcome::WaitedForPeer { waited_ns, polls: self.polls }
                    } else {
                        SingleflightOutcome::LocalHit
                    };
                    self.phase = Phase::Releasing { outcome };
                } else {
                    self.phase = Phase::Fetching;
                }
            }
            Phase::Acquiring | Phase::WaitingForSleep | Phase::ReloadingAfterSleep | Phase::ReloadingAfterLock
            | Phase::Fetching | Phase::Releasing { .. } | Phase::Finished(_) => {}
        }
    }

    /// Feeds the result of `Step::TryLock`.
    fn on_lock_try(&mut self, acquired: bool, now_ns: u64) {
        self.now_ns = now_ns.max(self.now_ns);
        if self.phase != Phase::Acquiring {
            return;
        }
        if acquired {
            self.holds_lock = true;
            if self.plant == SingleflightPlant::SkipRecheckAfterLock {
                self.phase = Phase::Fetching;
            } else {
                self.phase = Phase::ReloadingAfterLock;
            }
            return;
        }
        let waited_ns = self.now_ns.saturating_sub(self.start_ns);
        if waited_ns >= self.config.max_wait_ns || self.polls >= self.config.max_polls {
            self.phase = Phase::Finished(SingleflightOutcome::TimedOut { waited_ns, polls: self.polls });
        } else {
            self.waited_any = true;
            self.phase = Phase::WaitingForSleep;
        }
    }

    /// Feeds the completion of `Step::Sleep`.
    fn on_slept(&mut self, now_ns: u64) {
        self.now_ns = now_ns.max(self.now_ns);
        if self.phase != Phase::WaitingForSleep {
            return;
        }
        self.polls = self.polls.saturating_add(1);
        let cap = self.config.max_poll_ns.max(self.config.initial_poll_ns.max(1));
        self.next_backoff_ns = self.next_backoff_ns.saturating_mul(2).min(cap);
        self.phase = Phase::ReloadingAfterSleep;
    }

    /// Feeds the completion of `Step::ReloadLocal`.
    fn on_reloaded(&mut self) {
        match self.phase {
            Phase::ReloadingAfterSleep => self.phase = Phase::RecheckAfterSleep,
            Phase::ReloadingAfterLock => self.phase = Phase::RecheckAfterLock,
            Phase::InitialCheck | Phase::Acquiring | Phase::WaitingForSleep | Phase::RecheckAfterSleep
            | Phase::RecheckAfterLock | Phase::Fetching | Phase::Releasing { .. } | Phase::Finished(_) => {}
        }
    }

    /// Feeds the completion of `Step::Fetch`.
    fn on_fetched(&mut self, ok: bool, now_ns: u64) {
        self.now_ns = now_ns.max(self.now_ns);
        if self.phase != Phase::Fetching {
            return;
        }
        let waited_ns = self.now_ns.saturating_sub(self.start_ns);
        let outcome = if ok {
            SingleflightOutcome::Fetched { waited_ns, polls: self.polls }
        } else {
            SingleflightOutcome::FetchFailed
        };
        self.phase = Phase::Releasing { outcome };
    }

    /// Feeds the completion of `Step::ReleaseLock`.
    fn on_released(&mut self) {
        if let Phase::Releasing { outcome } = self.phase {
            self.holds_lock = false;
            self.phase = Phase::Finished(outcome);
        }
    }
}

/// Typed error returned by the thin [`run_singleflight_dir`] driver.
#[derive(Debug)]
pub enum SingleflightError<E> {
    /// Bounded wait expired while another worktree held `fetch.<scope_hex16>.lock`.
    TimedOut { scope: ContentId, waited_ns: u64, polls: u32 },
    /// Lock file acquisition failed with a store I/O error.
    Lock(StoreError),
    /// The lock file path could not be formed beneath `STORE_ROOT`.
    LockPath,
    /// Terminal state and recorded operation result disagree.
    MissingResult,
    /// Sleeping via the explicit `Clock` was cancelled or failed.
    Sleep(bstd::clock::SleepError),
    /// The caller's `check_local`, `reload_local`, or `fetch` returned `Err(E)`.
    Inner(E),
}

impl<E: fmt::Display> fmt::Display for SingleflightError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SingleflightError::TimedOut { scope, waited_ns, polls } => write!(
                f,
                "singleflight timed out waiting for peer fetch of {} after {:.3} ms ({polls} polls)",
                blaze_hex::Hex(&scope.0[..8]),
                metric(*waited_ns) / 1e6,
            ),
            SingleflightError::Lock(e) => write!(f, "singleflight lock error: {e}"),
            SingleflightError::MissingResult => f.write_str("singleflight ended without a matching result"),
            SingleflightError::LockPath => f.write_str("singleflight lock path is not a valid relative file name"),
            SingleflightError::Sleep(e) => write!(f, "singleflight backoff wait interrupted: {e}"),
            SingleflightError::Inner(e) => fmt::Display::fmt(e, f),
        }
    }
}

/// Runs `SingleflightCore` over `<home>/.blaze` (`blaze_dir`) using an OS exclusive flock on
/// `<STORE_ROOT>/fetch.<scope_hex16>.lock` and explicit `Clock::sleep` backoff (Rules 18, 75).
///
/// - `check_local`: returns `Ok(Some(v))` when the local store already has the target, `Ok(None)` when absent.
/// - `reload_local`: refreshes the caller's view of committed store generations on disk.
/// - `fetch`: executed by the single lock holder; must commit its results before returning `Ok(v)`
///   so waiters immediately observe them on `ReloadLocal -> CheckLocal`.
#[expect(clippy::too_many_arguments, reason = "thin sans-IO driver wiring explicit clock, lock dir, and callbacks")]
pub fn run_singleflight_dir<T, E>(
    cx: &Cx,
    blaze_dir: &Dir<ReadWrite>,
    clock: &Clock,
    scope: ContentId,
    config: SingleflightConfig,
    mut check_local: impl FnMut() -> Result<Option<T>, E>,
    mut reload_local: impl FnMut() -> Result<(), E>,
    mut fetch: impl FnMut() -> Result<T, E>,
) -> Result<(T, SingleflightOutcome), SingleflightError<E>> {
    let _cx = cx.span("store singleflight: cross-worktree fetch coordination");
    let store_root = Path::new(STORE_ROOT).map_err(|_| SingleflightError::LockPath)?;
    let leaf_bytes = lock_file_name(&scope);
    let leaf = core::str::from_utf8(&leaf_bytes).map_err(|_| SingleflightError::LockPath)?;
    let start = clock.now();
    let elapsed_ns = |clock: &Clock| -> u64 {
        clock.elapsed(start).map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX))
    };

    let mut core = SingleflightCore::new(0, config);
    let mut held_lock: Option<ExclusiveLock<bstd::io::LentDriver>> = None;
    let mut result: Option<Result<T, E>> = None;

    loop {
        match core.next_step() {
            Step::CheckLocal => match check_local() {
                Ok(Some(v)) => {
                    result = Some(Ok(v));
                    core.on_local_check(true);
                }
                Ok(None) => {
                    core.on_local_check(false);
                }
                Err(e) => {
                    drop(held_lock.take());
                    return Err(SingleflightError::Inner(e));
                }
            },
            Step::TryLock => {
                let driver = blaze_dir.lend(&store_root);
                let frame = cx.frame();
                let lock_path = blaze_own::text::format(frame, core::format_args!("{}/{leaf}", driver.dir().as_str()));
                let file = FileName::new(lock_path.as_str()).ok_or(SingleflightError::LockPath)?;
                let acquired = match ExclusiveLock::try_acquire(driver, file) {
                    Ok(Some(lock)) => {
                        held_lock = Some(lock);
                        true
                    }
                    Ok(None) => false,
                    Err(e) => return Err(SingleflightError::Lock(e)),
                };
                core.on_lock_try(acquired, elapsed_ns(clock));
            }
            Step::Sleep { until_ns } => {
                let now = elapsed_ns(clock);
                let wait_ns = until_ns.saturating_sub(now);
                if wait_ns > 0 {
                    clock.sleep(cx, Duration::from_nanos(wait_ns)).map_err(SingleflightError::Sleep)?;
                }
                core.on_slept(elapsed_ns(clock));
            }
            Step::ReloadLocal => {
                if let Err(e) = reload_local() {
                    drop(held_lock.take());
                    return Err(SingleflightError::Inner(e));
                }
                core.on_reloaded();
            }
            Step::Fetch => match fetch() {
                Ok(v) => {
                    result = Some(Ok(v));
                    core.on_fetched(true, elapsed_ns(clock));
                }
                Err(e) => {
                    result = Some(Err(e));
                    core.on_fetched(false, elapsed_ns(clock));
                }
            },
            Step::ReleaseLock => {
                drop(held_lock.take());
                core.on_released();
            }
            Step::Done(outcome) => {
                drop(held_lock.take());
                match outcome {
                    SingleflightOutcome::TimedOut { waited_ns, polls } => {
                        return Err(SingleflightError::TimedOut { scope, waited_ns, polls });
                    }
                    SingleflightOutcome::FetchFailed => match result {
                        Some(Err(e)) => return Err(SingleflightError::Inner(e)),
                        Some(Ok(_)) | None => return Err(SingleflightError::MissingResult),
                    },
                    SingleflightOutcome::LocalHit
                    | SingleflightOutcome::WaitedForPeer { .. }
                    | SingleflightOutcome::Fetched { .. } => match result {
                        Some(Ok(v)) => return Ok((v, outcome)),
                        Some(Err(e)) => return Err(SingleflightError::Inner(e)),
                        None => return Err(SingleflightError::MissingResult),
                    },
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        SingleflightConfig, SingleflightCore, SingleflightOutcome, SingleflightPlant, Step, lock_file_name,
    };
    use blaze_ids::ContentId;
    use blaze_sim::{Broke, Config, Tape};

    #[test]
    fn lock_file_name_is_deterministic_27_byte_ascii() {
        let id = ContentId([0xab, 0xcd, 0x01, 0x23, 0x45, 0x67, 0x89, 0xef, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        let name = lock_file_name(&id);
        assert_eq!(&name, b"fetch.abcd0123456789ef.lock");
    }

    #[test]
    fn timeout_bounds_contended_wait() {
        let cfg = SingleflightConfig {
            initial_poll_ns: 10,
            max_poll_ns: 40,
            max_wait_ns: 100,
            max_polls: 16,
        };
        let mut core = SingleflightCore::new(0, cfg);
        let mut now = 0u64;
        loop {
            match core.next_step() {
                Step::CheckLocal => core.on_local_check(false),
                Step::TryLock => core.on_lock_try(false, now),
                Step::Sleep { until_ns } => {
                    assert!(until_ns > now);
                    now = until_ns;
                    core.on_slept(now);
                }
                Step::ReloadLocal => core.on_reloaded(),
                Step::Done(SingleflightOutcome::TimedOut { waited_ns, polls }) => {
                    assert!(waited_ns >= 100 || polls >= 16);
                    assert!(polls > 0);
                    break;
                }
                Step::Fetch | Step::ReleaseLock | Step::Done(
                    SingleflightOutcome::LocalHit | SingleflightOutcome::WaitedForPeer { .. }
                    | SingleflightOutcome::Fetched { .. } | SingleflightOutcome::FetchFailed,
                ) => panic!("unexpected step under continuous contention"),
            }
        }
    }

    /// Multi-worktree `blaze-sim` DST (Rule 43): races 2..=6 worktrees sharing one store with
    /// arbitrary interleavings, stale local views (requiring `ReloadLocal`), and leader crashes
    /// BOTH before commit (takeover must fetch!) and after commit (waiter must NOT re-fetch!).
    ///
    /// Invariants verified:
    /// 1. Mutual exclusion: never two simultaneous lock holders / remote fetches.
    /// 2. At-most-one committed fetch: ZERO redundant remote fetches after a commit has landed!
    /// 3. Crash-safe takeover: if leader crashes BEFORE commit, OS lock releases and a surviving
    ///    waiter fetches and commits; if leader crashes AFTER commit, surviving waiters observe
    ///    the committed state via `ReloadLocal -> CheckLocal` with 0 additional fetches!
    /// 4. Planted-bug control: `SingleflightPlant::SkipRecheckAfterLock` violates invariant #2
    ///    (caught deterministically by `blaze_sim::control`).
    fn singleflight_dst_case(tape: &Tape, plant: SingleflightPlant) -> Result<(), Broke> {
        let n_workers = 2 + usize::try_from(tape.below(5, "workers"))
            .map_err(|_| Broke::Oracle("worker draw exceeds usize".into()))?;
        let crash_mode = tape.below(3, "crash_mode");
        let crash_leader_before_commit = crash_mode == 1;
        let crash_leader_after_commit = crash_mode == 2;
        let cfg = SingleflightConfig {
            initial_poll_ns: 5,
            max_poll_ns: 20,
            max_wait_ns: 10_000,
            max_polls: 128,
        };

        struct Worker {
            core: SingleflightCore,
            seen_committed: bool,
            crashed: bool,
            done: Option<SingleflightOutcome>,
            wake_ns: u64,
        }

        let mut workers: std::vec::Vec<Worker> = (0..n_workers)
            .map(|_| Worker {
                core: SingleflightCore::planted(0, cfg, plant),
                seen_committed: false,
                crashed: false,
                done: None,
                wake_ns: 0,
            })
            .collect();

        let mut lock_holder: Option<usize> = None;
        let mut disk_committed = false;
        let mut fetches_started: u32 = 0;
        let mut fetches_after_commit: u32 = 0;
        let mut active_fetches: u32 = 0;
        let mut crash_budget = u8::from(crash_leader_before_commit || crash_leader_after_commit);
        let mut clock_ns: u64 = 0;

        for _tick in 0..2048 {
            let mut runnable: std::vec::Vec<usize> = std::vec::Vec::new();
            let mut next_wake: Option<u64> = None;
            for (i, w) in workers.iter().enumerate() {
                if w.crashed || w.done.is_some() {
                    continue;
                }
                if w.wake_ns <= clock_ns {
                    runnable.push(i);
                } else {
                    next_wake = Some(next_wake.map_or(w.wake_ns, |cur| cur.min(w.wake_ns)));
                }
            }
            if runnable.is_empty() {
                let Some(t) = next_wake else { break };
                clock_ns = t;
                continue;
            }
            let index = usize::try_from(tape.below(bstd::int::Cast::<usize, u64>::widen(runnable.len()), "pick"))
                .map_err(|_| Broke::Oracle("worker draw exceeds usize".into()))?;
            let pick = runnable[index];
            let step = workers[pick].core.next_step();
            match step {
                Step::CheckLocal => {
                    let present = workers[pick].seen_committed;
                    workers[pick].core.on_local_check(present);
                }
                Step::TryLock => {
                    let acquired = if lock_holder.is_none() {
                        lock_holder = Some(pick);
                        true
                    } else {
                        false
                    };
                    workers[pick].core.on_lock_try(acquired, clock_ns);
                }
                Step::Sleep { until_ns } => {
                    workers[pick].wake_ns = until_ns;
                    workers[pick].core.on_slept(until_ns);
                }
                Step::ReloadLocal => {
                    workers[pick].seen_committed = disk_committed;
                    workers[pick].core.on_reloaded();
                }
                Step::Fetch => {
                    if lock_holder != Some(pick) {
                        return Err(Broke::Oracle("fetch started without holding exclusive lock".into()));
                    }
                    active_fetches += 1;
                    if active_fetches > 1 {
                        return Err(Broke::Oracle("concurrent remote fetches broke mutual exclusion".into()));
                    }
                    fetches_started += 1;
                    if disk_committed {
                        fetches_after_commit += 1;
                    }
                    active_fetches -= 1;

                    if crash_budget > 0 && crash_leader_before_commit {
                        // Leader dies BEFORE commit; OS releases exclusive flock!
                        crash_budget -= 1;
                        workers[pick].crashed = true;
                        lock_holder = None;
                        continue;
                    }
                    // Leader commits to shared disk store!
                    disk_committed = true;
                    workers[pick].seen_committed = true;
                    if crash_budget > 0 && crash_leader_after_commit {
                        // Leader dies AFTER commit, before releasing lock explicitly; OS releases flock!
                        crash_budget -= 1;
                        workers[pick].crashed = true;
                        lock_holder = None;
                        continue;
                    }
                    workers[pick].core.on_fetched(true, clock_ns);
                }
                Step::ReleaseLock => {
                    if lock_holder != Some(pick) {
                        return Err(Broke::Oracle("release without holding lock".into()));
                    }
                    lock_holder = None;
                    workers[pick].core.on_released();
                }
                Step::Done(outcome) => {
                    workers[pick].done = Some(outcome);
                }
            }
        }

        // Verify oracle invariants across all survivors.
        if lock_holder.is_some() {
            return Err(Broke::Oracle("lock leaked after all workers finished".into()));
        }
        if fetches_after_commit > 0 {
            return Err(Broke::Oracle("redundant remote fetch after commit".into()));
        }
        let expected_fetches = 1 + u32::from(crash_leader_before_commit);
        if fetches_started > expected_fetches {
            return Err(Broke::Oracle("more fetches than allowed by crash budget".into()));
        }
        if !disk_committed {
            return Err(Broke::Oracle("no survivor committed after leader crash".into()));
        }
        for w in &workers {
            if w.crashed {
                continue;
            }
            match w.done {
                Some(SingleflightOutcome::Fetched { .. } | SingleflightOutcome::WaitedForPeer { .. } | SingleflightOutcome::LocalHit) => {}
                None | Some(SingleflightOutcome::TimedOut { .. } | SingleflightOutcome::FetchFailed) => {
                    return Err(Broke::Oracle("surviving worker did not reach success".into()));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn singleflight_dst_proves_single_fetch_crash_takeover_and_catches_planted_recheck_bug() {
        blaze_sim::check(Config::cases(200), |tape| singleflight_dst_case(tape, SingleflightPlant::None));

        // Planted-bug control (Rule 43): skipping post-lock `ReloadLocal -> CheckLocal` causes
        // a redundant fetch after commit and MUST be caught by the oracle!
        blaze_sim::control(
            Config::cases(200),
            SingleflightPlant::None,
            SingleflightPlant::SkipRecheckAfterLock,
            "redundant remote fetch after commit",
            singleflight_dst_case,
        );
    }
}
