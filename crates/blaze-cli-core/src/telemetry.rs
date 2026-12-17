//! Per-phase build telemetry and live 2-second `🚨 1c-stall` heartbeat formatting
//! for `blaze build` (`code_pool`, `engine_check`, `store::commit`, `lto`, `link`, `bundle`)
//! (Rules 11, 14, 16, 17, 18, 30).

use core::fmt::{self, Write as _};
use core::sync::atomic::{AtomicUsize, Ordering};
use core::time::Duration;
use std::sync::Arc;
use std::thread::{self, ThreadId};

use blaze_core::lock::Lock;
use blaze_emit::{TpdeStreamStats, tpde_stream_stats};
use blaze_own::CachePadded;
use bstd::clock::{Clock, Instant};

/// Single-core stall duration threshold (1.0 second).
pub const SINGLE_CORE_STALL_NS: u64 = 1_000_000_000;
/// Single-core stall share denominator: `stall_ns * 4 > elapsed_ns` (`> 25%` of total elapsed).
pub const SINGLE_CORE_STALL_SHARE_DEN: u64 = 4;

/// Maximum UTF-8 bytes kept in a fixed stack [`SpanLabel`].
const SPAN_LABEL_BYTES: usize = 64;

/// Zero-allocation stack string for active span / top-offender names in live heartbeats,
/// `.blaze/profile.txt`, and `--stats`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SpanLabel {
    bytes: [u8; SPAN_LABEL_BYTES],
    len: u8,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SpanLabel>() == 65);

impl SpanLabel {
    pub const EMPTY: Self = Self { bytes: [0u8; SPAN_LABEL_BYTES], len: 0 };

    pub fn of(text: &str) -> Self {
        let mut out = Self::EMPTY;
        if out.write_str(text).is_err() {
            return Self::EMPTY;
        }
        out
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        match self.bytes.get(..usize::from(self.len)).map(core::str::from_utf8) {
            Some(Ok(label)) => label,
            Some(Err(_)) | None => "<invalid span>",
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl Default for SpanLabel {
    fn default() -> Self {
        Self::EMPTY
    }
}

impl fmt::Debug for SpanLabel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Write for SpanLabel {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let start = usize::from(self.len);
        let room = SPAN_LABEL_BYTES.saturating_sub(start);
        if room == 0 {
            return Ok(());
        }
        let prefix = bstd::safety::truncate_utf8(s, room);
        let end = start + prefix.len();
        self.bytes.get_mut(start..end).ok_or(fmt::Error)?.copy_from_slice(prefix.as_bytes());
        self.len = u8::try_from(end).map_err(|_| fmt::Error)?;
        Ok(())
    }
}

/// Top-level `blaze build` phase buckets reported in the 2-second heartbeat, `.blaze/profile.txt`,
/// and `--stats`.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
#[repr(u8)]
pub enum BuildPhase {
    #[default]
    Idle = 0,
    Check = 1,
    Opt = 2,
    Codegen = 3,
    Commit = 4,
    Link = 5,
}

impl BuildPhase {
    pub const COUNT: usize = 6;

    #[inline]
    pub const fn from_u8(raw: u8) -> Self {
        match raw {
            1 => Self::Check,
            2 => Self::Opt,
            3 => Self::Codegen,
            4 => Self::Commit,
            5 => Self::Link,
            _ => Self::Idle,
        }
    }

    #[inline]
    const fn byte(self) -> u8 {
        match self {
            Self::Idle => 0,
            Self::Check => 1,
            Self::Opt => 2,
            Self::Codegen => 3,
            Self::Commit => 4,
            Self::Link => 5,
        }
    }

    #[inline]
    pub const fn index(self) -> usize {
        bstd::int::Cast::<u8, usize>::widen(self.byte())
    }

    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Idle => "idle",
            Self::Check => "check",
            Self::Opt => "opt",
            Self::Codegen => "codegen",
            Self::Commit => "commit",
            Self::Link => "link",
        }
    }

    /// Classifies a `blaze_screen` stage/verb string into its canonical [`BuildPhase`].
    pub fn from_stage_word(word: &str) -> Self {
        match word {
            "checking" | "check" | "crates" | "roots" | "body_ids" | "loading" => Self::Check,
            "optimizing" | "lto" | "opt" => Self::Opt,
            "compiling" | "codegen" | "lowering" | "warming" | "building" => Self::Codegen,
            "committing" | "commit" | "checkpoint" => Self::Commit,
            "linking" | "link" | "bundling" | "signing" => Self::Link,
            _ => Self::Codegen,
        }
    }
}

/// Immutable point-in-time snapshot of [`BuildTelemetry`] for formatting heartbeats,
/// `.blaze/profile.txt`, and `--stats`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct PhaseSnapshot {
    pub done: u64,
    pub total: u64,
    pub check_ns: u64,
    pub opt_ns: u64,
    pub codegen_ns: u64,
    /// Process-wide Fast AArch64 attempts during this interval, including retries.
    /// AIR/direct ISel successes bypass TPDE entirely and count in neither bucket.
    pub tpde_stream_hits: usize,
    pub tpde_stream_misses: usize,
    pub commit_ns: u64,
    pub link_ns: u64,
    pub check_workers: u32,
    pub opt_workers: u32,
    pub codegen_workers: u32,
    pub commit_workers: u32,
    pub link_workers: u32,
    pub active_phase: BuildPhase,
    pub active_workers: u32,
    pub active_phase_elapsed_ns: u64,
    pub active_span: SpanLabel,
    pub stall_phase: BuildPhase,
    pub stall_span: SpanLabel,
    pub stall_ns: u64,
    pub rss_bytes: u64,
    pub elapsed_ns: u64,
}

// 13 words, six u32 counters, two u8 phases and two 65-byte labels, rounded to eight.
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<PhaseSnapshot>() == 264);

impl PhaseSnapshot {
    // make_body_entry_with_vtables delegates non-direct Fast LIR to
    // emit_opt_record_routed. Both streaming and non-streaming records can report
    // Misel. Read the emitter's counters once per snapshot, never once per worker
    // (overlapping worker intervals would double-count the same attempts).
    fn with_tpde_interval(mut self, start: TpdeStreamStats, end: TpdeStreamStats) -> Self {
        self.tpde_stream_hits = end.hits.saturating_sub(start.hits);
        self.tpde_stream_misses = end.fallbacks.saturating_sub(start.fallbacks);
        self
    }

    /// Returns `Some((phase, span, stall_ns))` when a single-core stall is detected:
    /// - Either the currently active phase has `active_workers <= 1` and its continuous duration
    ///   exceeds `1.0s` OR `> 25%` of total elapsed time;
    /// - Or the longest completed single-core interval exceeded either threshold.
    pub fn active_1c_stall(&self) -> Option<(BuildPhase, SpanLabel, u64)> {
        if self.active_phase != BuildPhase::Idle && self.active_workers <= 1 {
            let live_ns = self.active_phase_elapsed_ns;
            let over_sec = live_ns > SINGLE_CORE_STALL_NS;
            let over_share = self.elapsed_ns > 0
                && live_ns > 0
                && live_ns.saturating_mul(SINGLE_CORE_STALL_SHARE_DEN) > self.elapsed_ns;
            if over_sec || over_share {
                let span = if self.active_span.is_empty() {
                    SpanLabel::of(self.active_phase.as_str())
                } else {
                    self.active_span
                };
                return Some((self.active_phase, span, live_ns));
            }
        }
        if self.stall_phase != BuildPhase::Idle && self.stall_ns > 0 {
            let over_sec = self.stall_ns > SINGLE_CORE_STALL_NS;
            let over_share = self.elapsed_ns > 0
                && self.stall_ns.saturating_mul(SINGLE_CORE_STALL_SHARE_DEN) > self.elapsed_ns;
            if over_sec || over_share {
                let span = if self.stall_span.is_empty() {
                    SpanLabel::of(self.stall_phase.as_str())
                } else {
                    self.stall_span
                };
                return Some((self.stall_phase, span, self.stall_ns));
            }
        }
        None
    }

    /// Returns `true` iff any phase counter recorded non-zero time or progress.
    pub fn has_activity(&self) -> bool {
        (self.check_ns | self.opt_ns | self.codegen_ns | self.commit_ns | self.link_ns | self.total) != 0
            || self.tpde_stream_hits != 0
            || self.tpde_stream_misses != 0
    }
}

/// One uninterrupted attribution interval. Worker changes within a class
/// affect the peak but do not restart a single-core stall.
#[derive(Clone, Copy, Default)]
struct ActivePhase {
    phase: BuildPhase,
    workers: u32,
    span: SpanLabel,
}

impl PhaseSnapshot {
    fn charge(&mut self, active: ActivePhase, elapsed_ns: u64) {
        let (elapsed, peak) = match active.phase {
            BuildPhase::Idle => return,
            BuildPhase::Check => (&mut self.check_ns, &mut self.check_workers),
            BuildPhase::Opt => (&mut self.opt_ns, &mut self.opt_workers),
            BuildPhase::Codegen => (&mut self.codegen_ns, &mut self.codegen_workers),
            BuildPhase::Commit => (&mut self.commit_ns, &mut self.commit_workers),
            BuildPhase::Link => (&mut self.link_ns, &mut self.link_workers),
        };
        *elapsed = elapsed.saturating_add(elapsed_ns);
        *peak = (*peak).max(active.workers);
    }
}

#[derive(Default)]
struct PhaseState {
    totals: PhaseSnapshot,
    active: ActivePhase,
    // Each live scope owns the attribution to restore when it becomes the top.
    scopes: Vec<(Arc<()>, ActivePhase)>,
    since_ns: u64,
}

impl PhaseState {
    fn update(&mut self, phase: BuildPhase, workers: u32, span: &str, now_ns: u64) -> ActivePhase {
        let span = if phase == self.active.phase && span.is_empty() {
            self.active.span
        } else {
            SpanLabel::of(span)
        };
        self.transition(ActivePhase { phase, workers, span }, now_ns)
    }

    fn transition(&mut self, next: ActivePhase, now_ns: u64) -> ActivePhase {
        let prev = self.active;
        if prev.phase != next.phase
            || (prev.workers <= 1) != (next.workers <= 1)
            || prev.span != next.span
        {
            let delta = now_ns.saturating_sub(self.since_ns);
            self.totals.charge(prev, delta);
            if prev.phase != BuildPhase::Idle && prev.workers <= 1 && delta > self.totals.stall_ns {
                self.totals.stall_ns = delta;
                self.totals.stall_phase = prev.phase;
                self.totals.stall_span = prev.span;
            }
            self.since_ns = now_ns;
        }
        // Remember even a transient peak within the same interval.
        self.totals.charge(next, 0);
        self.active = next;
        prev
    }

    fn snapshot(&self, now_ns: u64) -> PhaseSnapshot {
        let mut snapshot = self.totals;
        snapshot.elapsed_ns = now_ns;
        snapshot.active_phase = self.active.phase;
        snapshot.active_workers = self.active.workers;
        snapshot.active_span = self.active.span;
        if self.active.phase != BuildPhase::Idle {
            snapshot.active_phase_elapsed_ns = now_ns.saturating_sub(self.since_ns);
            snapshot.charge(self.active, snapshot.active_phase_elapsed_ns);
        }
        snapshot
    }
}

/// Shared phase counters. Sample the live clock under the same lock as the
/// transition so two concurrent writers cannot apply timestamps in reverse.
pub struct BuildTelemetry {
    clock: Clock,
    began: Instant,
    tpde_start: TpdeStreamStats,
    state: Lock<PhaseState>,
}

impl BuildTelemetry {
    pub fn new(clock: Clock) -> Self {
        let began = clock.now();
        Self {
            clock,
            began,
            tpde_start: tpde_stream_stats(),
            state: Lock::new("build.telemetry", PhaseState::default()),
        }
    }

    #[inline]
    pub fn now_ns(&self) -> u64 {
        let dur = self.clock.now().since(self.began).unwrap_or(Duration::ZERO);
        u64::try_from(dur.as_nanos()).unwrap_or(u64::MAX)
    }

    pub fn set_progress(&self, done: u64, total: u64) {
        let mut state = self.state.lock();
        state.totals.done = done;
        state.totals.total = total;
    }

    pub fn set_active(&self, phase: BuildPhase, workers: u32, span: &str) {
        self.state.lock().update(phase, workers, span, self.now_ns());
    }

    pub fn set_active_at(&self, phase: BuildPhase, workers: u32, span: &str, now_ns: u64) {
        self.state.lock().update(phase, workers, span, now_ns);
    }

    fn capture(&self, state: &PhaseState, now_ns: u64) -> PhaseSnapshot {
        state.snapshot(now_ns).with_tpde_interval(self.tpde_start, tpde_stream_stats())
    }

    /// Captures a consistent snapshot at a supplied time and resident size.
    pub fn snapshot_at(&self, now_ns: u64, rss_bytes: u64) -> PhaseSnapshot {
        let mut snapshot = self.capture(&self.state.lock(), now_ns);
        snapshot.rss_bytes = rss_bytes;
        snapshot
    }

    pub fn snapshot_live(&self) -> PhaseSnapshot {
        let mut snapshot = self.capture(&self.state.lock(), self.now_ns());
        snapshot.rss_bytes = live_rss_bytes();
        snapshot
    }

    /// Fold the final interval and copy the closing counters atomically.
    pub fn finish_snapshot(&self) -> PhaseSnapshot {
        let mut snapshot = {
            let mut state = self.state.lock();
            let now = self.now_ns();
            state.scopes.clear();
            state.transition(ActivePhase::default(), now);
            self.capture(&state, now)
        };
        snapshot.rss_bytes = live_rss_bytes();
        snapshot
    }
}

/// Current process footprint, or committed resident regions when unavailable.
pub fn live_rss_bytes() -> u64 {
    match blaze_mem::tag::resident() {
        Some(0) | None => blaze_mem::tag::snapshot().resident_committed(),
        Some(bytes) => bytes,
    }
}

struct Registration {
    thread: ThreadId,
    telemetry: Arc<BuildTelemetry>,
}

static ACTIVE_TELEMETRY_COUNT: CachePadded<AtomicUsize> = CachePadded::new(AtomicUsize::new(0));
static ACTIVE_BUILD_TELEMETRY: CachePadded<Lock<Vec<Arc<Registration>>>> =
    CachePadded::new(Lock::new("code_pool.active_build_telemetry", Vec::new()));

/// Each installation has its own identity, even for repeated installs of the
/// same build. Dropping an older guard never restores a stale registration.
pub struct ActiveTelemetryGuard {
    registration: Arc<Registration>,
}

impl ActiveTelemetryGuard {
    pub fn install(telemetry: Arc<BuildTelemetry>) -> Self {
        let registration = Arc::new(Registration { thread: thread::current().id(), telemetry });
        let mut active = ACTIVE_BUILD_TELEMETRY.lock();
        active.push(Arc::clone(&registration));
        ACTIVE_TELEMETRY_COUNT.store(active.len(), Ordering::Release);
        Self { registration }
    }
}

impl Drop for ActiveTelemetryGuard {
    fn drop(&mut self) {
        let mut active = ACTIVE_BUILD_TELEMETRY.lock();
        active.retain(|entry| !Arc::ptr_eq(entry, &self.registration));
        ACTIVE_TELEMETRY_COUNT.store(active.len(), Ordering::Release);
    }
}

fn current_telemetry() -> Option<Arc<BuildTelemetry>> {
    if ACTIVE_TELEMETRY_COUNT.load(Ordering::Acquire) == 0 {
        return None;
    }
    let thread = thread::current().id();
    let active = ACTIVE_BUILD_TELEMETRY.lock();
    // Prefer this command's registration. Pool workers inherit the latest live build.
    let entry = active.iter().rev().find(|entry| entry.thread == thread).or_else(|| active.last())?;
    Some(Arc::clone(&entry.telemetry))
}

pub fn active_telemetry_snapshot() -> Option<PhaseSnapshot> {
    current_telemetry().map(|t| t.snapshot_live())
}

/// Restores the newest surviving scope when the active scope exits.
pub struct ActivePhaseGuard {
    inner: Option<(Arc<BuildTelemetry>, Arc<()>)>,
}

impl ActivePhaseGuard {
    pub const NONE: Self = Self { inner: None };
}

pub fn enter_active_phase(phase: BuildPhase, workers: u32, span: &str) -> ActivePhaseGuard {
    let Some(telemetry) = current_telemetry() else {
        return ActivePhaseGuard::NONE;
    };
    let id = Arc::new(());
    {
        let mut state = telemetry.state.lock();
        let previous = state.update(phase, workers, span, telemetry.now_ns());
        state.scopes.push((Arc::clone(&id), previous));
    }
    ActivePhaseGuard { inner: Some((telemetry, id)) }
}

impl Drop for ActivePhaseGuard {
    fn drop(&mut self) {
        let Some((telemetry, id)) = self.inner.take() else { return };
        let mut state = telemetry.state.lock();
        let Some(index) = state.scopes.iter().rposition(|(key, _)| Arc::ptr_eq(key, &id)) else {
            return; // finish_snapshot already closed the interval.
        };
        let (_, previous) = state.scopes.remove(index);
        if let Some((_, restore)) = state.scopes.get_mut(index) {
            // The next newer scope must skip this one when it exits.
            *restore = previous;
        } else {
            state.transition(previous, telemetry.now_ns());
        }
    }
}

// ---------------------------------------------------------------------------
// Crisp 2s heartbeat & profile formatting
// ---------------------------------------------------------------------------

/// Formats a nanosecond duration compactly:
/// - `< 100ms` (`> 0`): two decimal places (`0.02s`)
/// - otherwise: one decimal place (`0.0s`, `0.4s`, `1.2s`, `12.8s`).
fn write_compact_secs(out: &mut impl fmt::Write, ns: u64) -> fmt::Result {
    if ns > 0 && ns < 100_000_000 {
        let hundredths = ns.saturating_add(5_000_000) / 10_000_000;
        let whole = hundredths / 100;
        let frac = hundredths % 100;
        return write!(out, "{whole}.{frac:02}s");
    }
    let tenths = ns.saturating_add(50_000_000) / 100_000_000;
    write!(out, "{}.{}s", tenths / 10, tenths % 10)
}

/// Formats bytes as compact GiB (`1.8G`) when `>= 1024 MiB`, else MiB (`512M`).
fn write_compact_rss(out: &mut impl fmt::Write, bytes: u64) -> fmt::Result {
    const GIB: u64 = 1024 * 1024 * 1024;
    const MIB: u64 = 1024 * 1024;
    if bytes >= GIB {
        let tenths = bytes.saturating_mul(10).saturating_add(GIB / 2) / GIB;
        write!(out, "{}.{}G", tenths / 10, tenths % 10)
    } else {
        let mib = bytes.saturating_add(MIB / 2) / MIB;
        write!(out, "{mib}M")
    }
}

fn write_phase_bucket(
    out: &mut impl fmt::Write,
    name: &str,
    ns: u64,
    workers: u32,
) -> fmt::Result {
    write!(out, "{name} ")?;
    write_compact_secs(out, ns)?;
    if workers > 0 && ns > 0 {
        write!(out, " ({workers}c)")?;
    }
    Ok(())
}

/// Formats the crisp single-line 2-second live heartbeat:
/// `blaze build: 1234/4000 | check 0.4s | opt 1.2s (16c) | codegen 2.8s (16c) | commit 0.02s (1c) | link 0.0s | 1.8G`
/// plus ` 🚨 1c-stall: <phase>/<span_name> (<secs>s)` whenever a single-core phase runs `> 1.0s`
/// or accounts for `> 25%` of total elapsed time.
pub fn format_heartbeat_line(snap: &PhaseSnapshot, out: &mut impl fmt::Write) -> fmt::Result {
    out.write_str("blaze build: ")?;
    if snap.total > 0 {
        write!(out, "{}/{}", snap.done, snap.total)?;
    } else {
        out.write_str(snap.active_phase.as_str())?;
    }
    out.write_str(" | ")?;
    write_phase_bucket(out, "check", snap.check_ns, snap.check_workers)?;
    out.write_str(" | ")?;
    write_phase_bucket(out, "opt", snap.opt_ns, snap.opt_workers)?;
    out.write_str(" | ")?;
    write_phase_bucket(out, "codegen", snap.codegen_ns, snap.codegen_workers)?;
    out.write_str(" | ")?;
    write_phase_bucket(out, "commit", snap.commit_ns, snap.commit_workers)?;
    out.write_str(" | ")?;
    write_phase_bucket(out, "link", snap.link_ns, snap.link_workers)?;
    out.write_str(" | ")?;
    write_compact_rss(out, snap.rss_bytes)?;
    if let Some((phase, span, stall_ns)) = snap.active_1c_stall() {
        write!(out, " \u{1f6a8} 1c-stall: {}/{} (", phase.as_str(), span.as_str())?;
        write_compact_secs(out, stall_ns)?;
        out.write_str(")")?;
    }
    Ok(())
}

/// Formats the structured phase counter summary line for `.blaze/profile.txt` and `--stats`.
pub fn format_profile_phase_line(
    snap: &PhaseSnapshot,
    prefix: &str,
    out: &mut impl fmt::Write,
) -> fmt::Result {
    out.write_str(prefix)?;
    out.write_str("check=")?;
    write_compact_secs(out, snap.check_ns)?;
    if snap.check_workers > 0 {
        write!(out, "({}c)", snap.check_workers)?;
    }
    out.write_str(" opt=")?;
    write_compact_secs(out, snap.opt_ns)?;
    if snap.opt_workers > 0 {
        write!(out, "({}c)", snap.opt_workers)?;
    }
    out.write_str(" codegen=")?;
    write_compact_secs(out, snap.codegen_ns)?;
    if snap.codegen_workers > 0 {
        write!(out, "({}c)", snap.codegen_workers)?;
    }
    out.write_str(" commit=")?;
    write_compact_secs(out, snap.commit_ns)?;
    if snap.commit_workers > 0 {
        write!(out, "({}c)", snap.commit_workers)?;
    }
    out.write_str(" link=")?;
    write_compact_secs(out, snap.link_ns)?;
    if snap.link_workers > 0 {
        write!(out, "({}c)", snap.link_workers)?;
    }
    let rss_mb_tenths = snap
        .rss_bytes
        .saturating_mul(10)
        .saturating_add(512 * 1024)
        / (1024 * 1024);
    write!(out, " rss_mb={}.{}", rss_mb_tenths / 10, rss_mb_tenths % 10)?;
    write!(
        out,
        " tpde_stream_hits={} tpde_stream_misses={}",
        snap.tpde_stream_hits, snap.tpde_stream_misses,
    )?;
    if let Some((phase, span, stall_ns)) = snap.active_1c_stall() {
        write!(out, " 1c_stall={}/{}(", phase.as_str(), span.as_str())?;
        write_compact_secs(out, stall_ns)?;
        out.write_str(")")?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use core::time::Duration;
    use std::sync::Arc;

    use blaze_emit::TpdeStreamStats;
    use bstd::io::{Io, Limits, SimWorld};

    use super::{
        ActiveTelemetryGuard, BuildPhase, BuildTelemetry, PhaseSnapshot, SpanLabel,
        current_telemetry, enter_active_phase, format_heartbeat_line, format_profile_phase_line,
    };

    #[test]
    fn build_snapshot_observes_fast_record_stream_and_fallback() -> Result<(), Box<dyn core::error::Error>> {
        use blaze_emit::{Arch, Machine, OptRecordAbiOpts, RoutinePlaces, emit_opt_record_routed};
        use blaze_ladder::code_records::InstanceNames;
        use blaze_lir::builder::{Param, Variadic};
        use blaze_lir::func::Conv;
        use blaze_lir::{BlockKind, Builder, Flags, Full, Op, Ty};

        let io = Io::simulated(SimWorld::new(72, Limits::USUAL));
        let telemetry = BuildTelemetry::new(io.need_clock()?);
        let alloc = blaze_own::testing::heap().alloc();
        let machine = Machine { arch: Arch::Arm64, os: blaze_tier::Os::MacOs, features: 0 };
        let names = InstanceNames { funcs: &[], statics: &[], c_statics: &[], vtables: &[], tls: &[] };
        let emit = |ty, op| -> Result<(), Box<dyn core::error::Error>> {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let lhs = b.param(ty);
            let rhs = b.param(ty);
            let result = b.binary(op, Flags::NONE, lhs, rhs);
            b.ret(&[result]);
            let func = b.finish_verified()?;
            let made = emit_opt_record_routed(
                func.verified(), &names, &RoutinePlaces::NONE,
                OptRecordAbiOpts::for_machine_fast(machine), &[], alloc,
            )?;
            assert!(!made.record.code.is_empty());
            Ok(())
        };
        // Other emitters may run concurrently. Each attempt must advance its bucket.
        let before = telemetry.snapshot_at(0, 0);
        emit(Ty::I64, Op::Add)?;
        let integer = telemetry.snapshot_at(1, 0);
        assert!(integer.tpde_stream_hits > before.tpde_stream_hits);
        emit(Ty::F64, Op::Fadd)?;
        assert!(telemetry.snapshot_at(2, 0).tpde_stream_misses > integer.tpde_stream_misses);
        Ok(())
    }

    #[test]
    fn tpde_attempts_exclude_prior_emissions_and_repeated_reads() -> core::fmt::Result {
        let start = TpdeStreamStats { hits: 7, fallbacks: 4, refused: 4, ..TpdeStreamStats::default() };
        let end = TpdeStreamStats {
            hits: 9,
            fallbacks: 7,
            refused: 5,
            encoding_limit: 1,
            incompatible_options: 1,
        };
        let empty = PhaseSnapshot::default().with_tpde_interval(start, start);
        assert!(!empty.has_activity());
        let snap = empty.with_tpde_interval(start, end);
        assert!(snap.has_activity());
        assert_eq!(snap.with_tpde_interval(start, end), snap);
        let mut line = std::string::String::new();
        format_profile_phase_line(&snap, "phase ticks  ", &mut line)?;
        assert!(line.contains("tpde_stream_hits=2 tpde_stream_misses=3"), "{line}");
        Ok(())
    }

    #[test]
    fn heartbeat_formats_per_phase_buckets_and_omits_stall_for_parallel_phases() -> core::fmt::Result {
        let snap = PhaseSnapshot {
            done: 1234,
            total: 4000,
            check_ns: 400_000_000,
            opt_ns: 1_200_000_000,
            codegen_ns: 2_800_000_000,
            commit_ns: 20_000_000,
            link_ns: 0,
            check_workers: 0,
            opt_workers: 16,
            codegen_workers: 16,
            commit_workers: 1,
            link_workers: 0,
            active_phase: BuildPhase::Codegen,
            active_workers: 16,
            active_phase_elapsed_ns: 2_800_000_000,
            active_span: SpanLabel::of("compile_body"),
            stall_phase: BuildPhase::Idle,
            stall_span: SpanLabel::EMPTY,
            stall_ns: 0,
            rss_bytes: (18u64 * 1024 * 1024 * 1024) / 10,
            elapsed_ns: 4_420_000_000,
            ..PhaseSnapshot::default()
        };
        let mut line = std::string::String::new();
        format_heartbeat_line(&snap, &mut line)?;
        assert_eq!(
            line,
            "blaze build: 1234/4000 | check 0.4s | opt 1.2s (16c) | codegen 2.8s (16c) | commit 0.02s (1c) | link 0.0s | 1.8G"
        );
        assert!(snap.active_1c_stall().is_none(), "16-core parallel phase must never trigger 1c-stall");
        Ok(())
    }

    #[test]
    fn heartbeat_flags_single_core_stall_over_1s_or_25_percent_share() -> core::fmt::Result {
        // Case 1: Active 1c commit running for 2.4s -> must append `🚨 1c-stall: commit/store::commit(2.4s)`.
        let stalled = PhaseSnapshot {
            done: 1234,
            total: 4000,
            check_ns: 400_000_000,
            opt_ns: 1_200_000_000,
            codegen_ns: 2_800_000_000,
            commit_ns: 2_400_000_000,
            link_ns: 0,
            check_workers: 1,
            opt_workers: 16,
            codegen_workers: 16,
            commit_workers: 1,
            link_workers: 0,
            active_phase: BuildPhase::Commit,
            active_workers: 1,
            active_phase_elapsed_ns: 2_400_000_000,
            active_span: SpanLabel::of("store::commit"),
            stall_phase: BuildPhase::Idle,
            stall_span: SpanLabel::EMPTY,
            stall_ns: 0,
            rss_bytes: 512 * 1024 * 1024,
            elapsed_ns: 6_800_000_000,
            ..PhaseSnapshot::default()
        };
        let mut line = std::string::String::new();
        format_heartbeat_line(&stalled, &mut line)?;
        assert!(
            line.contains("\u{1f6a8} 1c-stall: commit/store::commit (2.4s)"),
            "expected 1c-stall tag, got: {line}"
        );

        // Case 2: 1c phase under 1.0s (0.6s) but > 25% of 2.0s elapsed -> still flags 1c-stall.
        let share_stalled = PhaseSnapshot {
            done: 10,
            total: 100,
            commit_ns: 600_000_000,
            commit_workers: 1,
            active_phase: BuildPhase::Commit,
            active_workers: 1,
            active_phase_elapsed_ns: 600_000_000,
            active_span: SpanLabel::of("checkpoint"),
            elapsed_ns: 2_000_000_000,
            ..PhaseSnapshot::default()
        };
        let mut line2 = std::string::String::new();
        format_heartbeat_line(&share_stalled, &mut line2)?;
        assert!(
            line2.contains("\u{1f6a8} 1c-stall: commit/checkpoint (0.6s)"),
            "expected >25% share 1c-stall tag, got: {line2}"
        );
        Ok(())
    }

    #[test]
    fn same_phase_splits_only_on_worker_class_or_attribution_change() -> Result<(), Box<dyn core::error::Error>> {
        let io = Io::simulated(SimWorld::new(73, Limits::USUAL));
        let telemetry = BuildTelemetry::new(io.need_clock()?);
        telemetry.set_active_at(BuildPhase::Check, 16, "first", 0);
        telemetry.set_active_at(BuildPhase::Check, 4, "", 15);
        telemetry.set_active_at(BuildPhase::Check, 1, "", 20);
        telemetry.set_active_at(BuildPhase::Check, 0, "", 25);
        let live = telemetry.snapshot_at(30, 0);
        assert_eq!(live.check_ns, 30);
        assert_eq!(live.check_workers, 16);
        assert_eq!(live.active_phase_elapsed_ns, 10);
        assert_eq!(live.active_span.as_str(), "first");
        assert_eq!(live.stall_ns, 0);
        telemetry.set_active_at(BuildPhase::Check, 1, "second", 30);
        telemetry.set_active_at(BuildPhase::Check, 2, "", 34);
        let parallel = telemetry.snapshot_at(50, 0);
        assert_eq!(parallel.check_ns, 50);
        assert_eq!(parallel.active_phase_elapsed_ns, 16);
        assert_eq!(parallel.stall_span.as_str(), "first");
        assert_eq!(parallel.stall_ns, 10);
        Ok(())
    }

    #[test]
    fn nested_parallel_work_is_excluded_from_outer_stall() -> Result<(), Box<dyn core::error::Error>> {
        let io = Io::simulated(SimWorld::new(74, Limits::USUAL));
        let cx = io.cx(Duration::from_secs(30), 1 << 20)?;
        let clock = io.need_clock()?;
        let telemetry = Arc::new(BuildTelemetry::new(clock.clone()));
        let _active = ActiveTelemetryGuard::install(Arc::clone(&telemetry));
        {
            let _outer = enter_active_phase(BuildPhase::Check, 1, "");
            clock.sleep(&cx, Duration::from_millis(100))?;
            {
                let _inner = enter_active_phase(BuildPhase::Check, 8, "parallel");
                clock.sleep(&cx, Duration::from_secs(2))?;
            }
            assert!(telemetry.snapshot_live().active_span.is_empty());
            clock.sleep(&cx, Duration::from_millis(100))?;
        }
        let snap = telemetry.finish_snapshot();
        assert!(snap.check_ns >= 2_200_000_000);
        assert!(snap.stall_ns >= 100_000_000 && snap.stall_ns < 200_000_000);
        assert!(snap.stall_span.is_empty());
        Ok(())
    }

    #[test]
    fn overlapping_phases_restore_only_live_scopes() -> Result<(), Box<dyn core::error::Error>> {
        let io = Io::simulated(SimWorld::new(76, Limits::USUAL));
        let telemetry = Arc::new(BuildTelemetry::new(io.need_clock()?));
        let _active = ActiveTelemetryGuard::install(Arc::clone(&telemetry));
        telemetry.set_active(BuildPhase::Check, 1, "base");
        let outer = enter_active_phase(BuildPhase::Codegen, 8, "walk");
        let middle = enter_active_phase(BuildPhase::Commit, 1, "store");
        let inner = enter_active_phase(BuildPhase::Codegen, 8, "walk");
        drop(outer);
        assert_eq!(telemetry.snapshot_live().active_span.as_str(), "walk");
        drop(inner);
        assert_eq!(telemetry.snapshot_live().active_span.as_str(), "store");
        drop(middle);
        assert_eq!(telemetry.snapshot_live().active_span.as_str(), "base");
        Ok(())
    }

    #[test]
    fn repeated_installs_can_drop_out_of_order() -> Result<(), Box<dyn core::error::Error>> {
        let io = Io::simulated(SimWorld::new(75, Limits::USUAL));
        let first = Arc::new(BuildTelemetry::new(io.need_clock()?));
        let second = Arc::new(BuildTelemetry::new(io.need_clock()?));
        let older = ActiveTelemetryGuard::install(Arc::clone(&first));
        let _middle = ActiveTelemetryGuard::install(Arc::clone(&second));
        let newer = ActiveTelemetryGuard::install(Arc::clone(&first));
        drop(older);
        assert!(current_telemetry().is_some_and(|t| Arc::ptr_eq(&t, &first)));
        drop(newer);
        assert!(current_telemetry().is_some_and(|t| Arc::ptr_eq(&t, &second)));
        Ok(())
    }

    #[test]
    fn active_telemetry_accumulates_nested_phase_scopes_and_restores_outer_phase() -> Result<(), Box<dyn core::error::Error>> {
        let io = Io::simulated(SimWorld::new(71, Limits::USUAL));
        let cx = io.cx(Duration::from_secs(30), 1 << 20)?;
        let clock = io.need_clock()?;
        let telemetry = Arc::new(BuildTelemetry::new(clock.clone()));
        let _active = ActiveTelemetryGuard::install(Arc::clone(&telemetry));

        {
            let _codegen = enter_active_phase(BuildPhase::Codegen, 16, "walk");
            telemetry.set_progress(100, 500);
            clock.sleep(&cx, Duration::from_millis(500))?;
            {
                let _commit = enter_active_phase(BuildPhase::Commit, 1, "store::commit");
                clock.sleep(&cx, Duration::from_millis(1_500))?;
            }
            clock.sleep(&cx, Duration::from_millis(500))?;
        }
        let snap = telemetry.finish_snapshot();
        assert_eq!(snap.done, 100);
        assert_eq!(snap.total, 500);
        assert!(snap.codegen_ns >= 1_000_000_000, "codegen_ns={}", snap.codegen_ns);
        assert!(snap.commit_ns >= 1_500_000_000, "commit_ns={}", snap.commit_ns);
        assert_eq!(snap.codegen_workers, 16);
        assert_eq!(snap.commit_workers, 1);
        assert_eq!(snap.stall_phase, BuildPhase::Commit);
        assert_eq!(snap.stall_span.as_str(), "store::commit");
        assert!(snap.stall_ns >= 1_500_000_000);

        let mut prof = std::string::String::new();
        format_profile_phase_line(&snap, "phase ticks  ", &mut prof)?;
        assert!(prof.contains("codegen="), "{prof}");
        assert!(prof.contains("commit="), "{prof}");
        assert!(prof.contains("1c_stall=commit/store::commit("), "{prof}");
        Ok(())
    }
}
