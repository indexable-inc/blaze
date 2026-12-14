//! `blaze run` for every program (run.md piece 6 and "The cut to the lazy parent (D124)";
//! bottom.md section 11; decision D103): it runs in its own process, never inside blaze's: its
//! `process::exit` would end blaze, and its `argv` would be blaze's own.
//!
//! The steps, each a failure before the program's first instruction that ends `blaze run` with
//! `program::NOT_RUN` (125, main.rs) and names the step ([`OwnError`]):
//!
//! 1. the records folder under the home (`<HOME>/` [`crate::run_parent::RECORDS`]) and the
//!    lazy parent over the home's one store ([`crate::run_parent::Lazy`] over
//!    [`blaze_cli_store_ops::code_store::HomeCodeStore`]): NOTHING is built yet;
//! 2. today's start list placed and the entry line ([`crate::run_parent::ahead_of`]): the list's
//!    under today's certificate, else the roots' (the one front-end piece made before the start);
//! 3. the launcher found beside this binary ([`LAUNCHER`]);
//! 4. the launcher started with the program's `argv[0]` (the binary target's name), the words
//!    after `--`, the command's own environment plus the run mode's variables ([`start_env`]:
//!    the entry line, and the grants for a hosted program), the command's working directory,
//!    and the command's own terminal as its standard input, output and error;
//! 5. then the parent's loop ([`crate::run_loop::run_program`]), under D103's signal rules,
//!    each first call answered by one step of the record walk, until the program ends: its
//!    status is `blaze run`'s ([`crate::run_parent::status_of`]).
//!
//! THE START LIST (start_list.rs; run.md stage 7, D124). Look up the exact program, certificate,
//! target and producer before spawning. Today's list permits placement before the first need
//! ([`crate::run_parent::Needs::place_ahead`]). On a miss, a previous descriptor can suggest
//! symbols. Only groups proven closed under today's dependency digest can cross certificates
//! without a fresh workspace check. The parent
//! records its first answers as the program runs, and at exit the list of them is written
//! under today's certificate with today's entry line, unless it equals the one held. A list
//! that does not read (an older form, torn bytes) is said on the error stream, the run starts
//! as with none, and today's list replaces it at exit; a list that could not be written is said
//! there too, after the program's end, and the program's status stands (the run is over; the
//! list is a hint).
//!
//! THE ONE WAIT WITHOUT A DEADLINE (D103, rule 18's named exemption): the program's lifetime
//! is the user's (a server runs for days), so the loop's run has no deadline of its own
//! ([`crate::run_loop::Bounds::run`]); each of its waits is still one tick long, and every
//! step of the parent's own work keeps its bound (the start, a write of answers, the grace
//! after a forwarded SIGTERM). The span it runs in says so: [`PROGRAM_SPAN`].

pub(crate) mod cache;
pub(crate) mod compile;

pub(crate) use cache::{
    opt_deps_ptr_key, opt_ptr_key, opt_ptr_key_with_inlined, portable_opt_machine, save_opt_cas,
    save_opt_cas_public, save_opt_cas_with_inlined, scan_exit_image,
};
use cache::{
    CachedLir, ImageOptScan, LirProbe, OPT_CODE_REC_DOMAIN, OPT_DEPS_REC_DOMAIN, OPT_INLINED_DEPS_MAGIC,
    OptLookup, blzlir_base_ptr_key, decode_opt_inlined_deps_in, load_opt_cas, load_opt_cas_for_machine_with_deps,
    opt_machine, resolve_image_opt_override,
};

use core::cell::{Cell, RefCell};
use core::fmt;
use core::num::NonZeroU32;
use core::time::Duration;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace};
use blaze_code::record::Symbol as CodeSymbol;
use blaze_tier::record::{VerifiedRecordBytes, read as read_record, read_preverified};
use blaze_core::Driver;
use blaze_emit::{Isa, Os};
use blaze_hash::{BuildKeyHasher, ByHash};
use blaze_ids::{ContentId, Hasher, LtHash16, LtHashMap};
use blaze_keyed::kind::ReservedTag;
use blaze_ladder::Covariant;
use blaze_ladder::front2::program::WorldImage;
use blaze_ladder::body_ids::{BodyIds, Form};
#[cfg(test)]
use blaze_ladder::code_records::CodeStore;
use blaze_ladder::code_records::{Builder, CodeKey, EntryError, TierName, export_machine};
use blaze_ladder::run::make_one::export_lto::{ExportLtoMachine, LtoProducerId};
use blaze_ladder::run::special::EntryForm;
use blaze_launch::Slot;
use blaze_launch::grants::{self, GrantsError, MOST_BYTES};
use blaze_launch::wire::run::{Needed, Symbol as WireSymbol, Up};
use blaze_launch::wire::tier_up::{
    MAX_INFLIGHT_TIERUP, TIER_UP_CALL_THRESHOLD, TierUpDown, TierUpReady, TierUpUp,
    is_tier_up_frame, iter_heat_entries,
};
use blaze_launch::wire::{LONGEST_FRAME, List, RecordId, split};
use blaze_mem::Arena;
use blaze_own::cap::{Soa, Vec as CapVec};
use blaze_own::pod;
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, LinearGuard, SharedAlloc, Vec,
};
use blaze_run::jit_sched::{
    DemandFailWhy, JitConfig, JitEffect, JitEvent, JitScheduler, JitWorkerId, RunId, TierUpWorkerId, Waiter,
};
use blaze_run::first_call::Symbol as RunSymbol;
use blaze_run::warm_reuse::{
    CertMatch, CheckpointDelta, CurrentSlotSpec, PlacedSlotRecord, PlacedTier, PrevWarmImage,
    WarmCheckpoint, WarmImageIdentity, WarmLaunchAction, WarmReuseError, WarmSlotIndex,
    plan_checkpoint, plan_warm_launch,
};
use blaze_run::{Nanos, SlotId, ThreadId};
use blaze_screen::{JitTier, Step, Watch};
use blaze_typeck::ItemKey;
use bstd::Cx;
use bstd::Deadline;
use bstd::clock::Clock;
use bstd::env::VarName;
use bstd::io::Missing;
use bstd::cap::Map as CapMap;
use bstd::mem::Frame;
use bstd::path::Path;
use bstd::procs::{
    ChannelError, ForegroundGuard, Message, ParentDeath, ParentSignals, Relay, RelayAct, RunChild, RunError,
    RunFault, RunSpec, Spawner, Started, Streams, WakePipe, Waited,
};

use crate::boot_image::{
    BootImageBuild, BootImageMissReason, BootImageOutcome, BootImagePublishOutcome,
    SLOT_FLAG_NO_TIERUP, SLOT_FLAG_OPT, OptOverride, opt_digest_of,
};
use blaze_run::guarded::GuardedVec;
use crate::guarded::Scratch;
use crate::code_pool::{
    BUILT_LIR_CACHE_MAGIC, BlzlirBodyCache, CachedLirTierPool, CachedLirWork, CodePool, CompileError,
    CompileSuccess, DepBodyIrPool, DepBodyIrRecord, LirKeyCtx, PoolClock, RunCratesSource,
    TierUpOutcome, TierUpWork, TieredJitError, TieredJitPool, WALK_END_WAIT,
    Locality, ReachableRoots, ReachableWave, scan_blzlir_direct_callees,
};
use blaze_cli_store_ops::code_store::HomeCodeStore;
use crate::engine_body_record::WorkerTypedBatch;
use crate::host_grants::{HostGrantError, host_grant};
use crate::program::Launch;
use crate::run_bytes::{Chosen, Delivery};
use crate::run_loop::{self, Bounds, FlushAct, LoopError, OutFlush, Ran};
use crate::run_parent::{
    self, ExecutedSym, Front, Lazy, Needs, ParentError, PgoWeights, PooledLookup, Publication, RECORDS,
    RecordsDir, Resolve, SpeculatedSym, WireOut, status_of, wire_out,
};
use crate::split_pane_driver::{JitDock, SplitPaneDriver};
use crate::start_list;
use crate::store::plain_place::StoreAlloc;

/// Why own_process.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A record for the next run (the verified cache, the PGO profile, the start list, the
    /// program's or the toolchain's root) not kept after the program ended, said on stderr.
    KeptAfterRun,
    /// A stderr line that failed before the run's own error was returned in its place, or after
    /// an earlier failed line was kept ([`keep_unsaid`]).
    Unsaid,
    /// An OSR request needs the baseline code record as input.
    OsrSourceUnavailable,
    /// Demand hints only prioritize speculative work on the next launch.
    DemandHintUnavailable,
    /// Withdrawing speculative in-flight walk jobs when switching modes or after the child exited.
    WithdrawInFlight,
    AfterFirstTierFailure,
    ShutdownReported,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::KeptAfterRun => "kept-after-run: the program has ended and its status is the answer; the failure is said on stderr by name, and the next run builds or verifies what was not kept (the module doc: the list is a hint)",
            Ignore::Unsaid => "unsaid: a line to stderr failed while the run's own outcome was still to be returned; the run's error, or the first failed line when the run did not fail, is returned instead",
            Ignore::OsrSourceUnavailable => "osr-source-unavailable: the baseline code record could not be read, so this OSR request ends and the active loop continues",
            Ignore::DemandHintUnavailable => "demand-hint-unavailable: the launch can discover demand without a saved symbol order",
            Ignore::WithdrawInFlight => "withdraw-in-flight: abandoning speculative in-flight walk jobs when switching to serial mode or after child exit failed; the run's own outcome is preserved",
            Ignore::AfterFirstTierFailure => "after-first-tier-failure: the first callback failure already prevents publication and is reported after draining the workers",
            Ignore::ShutdownReported => "shutdown-reported: the run failure takes precedence over a secondary shutdown diagnostic",
        }
    }
}

/// Keeps `told`'s failure in `unsaid`: the first failed stderr line kept, a later one ignored by
/// name ([`Ignore::Unsaid`]).
fn keep_unsaid(unsaid: &mut Option<bstd::out::OutError>, told: Result<(), bstd::out::OutError>) {
    if let Err(why) = told {
        match *unsaid {
            None => *unsaid = Some(why),
            Some(_) => bstd::error::ignored(why, Ignore::Unsaid),
        }
    }
}

/// Sans-IO decision for whether a finished `blaze run` should unlink its `.telem` and `.meta`
/// files immediately on child exit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RunCleanup {
    UnlinkTelemAndMeta,
    KeepForViewer,
}

/// One of the run viewer's files written into `v2/runs/`, its outcome counted in `files`.
fn publish_run_file(cx: &Cx, dir: &bstd::fs::Dir<bstd::fs::ReadWrite>, name: &str, body: &[u8], files: &mut run_parent::TelemetryFiles) {
    match Path::new(name).map(|rel| dir.publish(cx, &rel, bstd::fs::Content::bytes(body), bstd::fs::Durable::No)) {
        Ok(Ok(_)) => files.written = files.written.saturating_add(1),
        Ok(Err(_)) | Err(_) => files.unwritten = files.unwritten.saturating_add(1),
    }
}

fn decide_run_cleanup(open: blaze_run::viewer::OpenExplore, viewer_active: bool) -> RunCleanup {
    match (open, viewer_active) {
        (blaze_run::viewer::OpenExplore::No, false) => RunCleanup::UnlinkTelemAndMeta,
        (blaze_run::viewer::OpenExplore::Open, _) | (_, true) => RunCleanup::KeepForViewer,
    }
}

/// The span the parent's loop runs in: the wait for the program's end, which D103 exempts from
/// a deadline (the module's doc says why).
pub(crate) const PROGRAM_SPAN: &str = "blaze run: the program to exit (no deadline: the program's lifetime is the user's, D103)";

/// The launcher's file name, beside this binary (crates/blaze-launcher, `[[bin]] name`).
pub(crate) const LAUNCHER: &str = blaze_paths::LAUNCHER_BIN;

std::thread_local! {
    static FLEET_ORIGIN: core::cell::RefCell<Option<crate::store::NamedOrigin>> = const {
        core::cell::RefCell::new(None)
    };
}

/// Carries the command's signed origin to its synchronous program start.
pub(crate) fn with_fleet_origin<T>(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    heap: &'static blaze_own::Heap,
    run: impl FnOnce() -> Result<T, crate::CliError>,
) -> Result<T, crate::CliError> {
    let Some(signer) = crate::env_var(env, "BLAZE_REMOTE_CACHE_FLEET_KEY")? else {
        return run();
    };
    let flags = crate::parse_flags_in(args, cx.frame(), |_| {})?;
    // An explicit Windows JIT run always builds the served records locally.
    if flags.offline || (flags.subcommand == "run" && flags.jit) {
        return run();
    }
    let endpoint = crate::env_var(env, "BLAZE_REMOTE_CACHE_FLEET_ORIGIN")?
        .or(flags.remote_cache)
        .or(crate::env_var(env, "BLAZE_REMOTE_CACHE")?);
    let Some(endpoint) = endpoint else {
        return run();
    };
    let origin = crate::store::NamedOrigin::of(cx, fs, net, Some(endpoint), Some(signer), heap)?;
    let previous = FLEET_ORIGIN.with(|slot| slot.replace(origin));
    let _restore = bstd::safety::ScopeGuard::new(previous, |previous| {
        FLEET_ORIGIN.with(|slot| drop(slot.replace(previous)));
    });
    run()
}

#[derive(Default)]
struct FleetJumpStartStats {
    jump_start_hits: u32,
    pgo_hits: u32,
    code_record_hits: u32,
    rejected_untrusted: u32,
}

impl fmt::Display for FleetJumpStartStats {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            out,
            "jump_start_hits={} pgo_hits={} code_record_hits={} rejected_untrusted={}",
            self.jump_start_hits, self.pgo_hits, self.code_record_hits, self.rejected_untrusted,
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FleetBinding {
    ptr: CasKey,
    rec: CasKey,
    manifest: bool,
}

impl FleetJumpStartStats {
    fn count_used(&mut self, warmed: &[FleetBinding], first: &[(CasKey, CasKey)], later: &[(CasKey, CasKey)], alloc: Alloc<'_>) {
        let mut unused = ByHash::with_capacity_in(warmed.len(), alloc);
        for binding in warmed.iter().filter(|binding| !binding.manifest) {
            unused.insert(binding.ptr.0.0, binding.rec);
        }
        self.jump_start_hits = 0;
        for &(ptr, rec) in first.iter().chain(later) {
            if unused.get(&ptr.0.0) == Some(&rec) && unused.remove(&ptr.0.0).is_some() {
                self.jump_start_hits += 1;
            }
        }
    }
}

fn fleet_snapshot_key(program: CasKey, isa: Isa, features: u64, producer: LtoProducerId) -> ContentId {
    let mut hash = Hasher::new("blaze-cli fleet tier1 snapshot 2");
    hash.id(&program.0).part(&opt_ptr_key([0; 32], [0; 32], isa, features, producer).0.0);
    hash.finish()
}

/// Both code and its inline dependency manifest use the Code tag. Authenticate each
/// in its own content domain before the first write to the receiving store.
fn fleet_binding(ptr: CasKey, bytes: &[u8], isa: Isa, alloc: Alloc<'_>) -> Result<FleetBinding, &'static str> {
    let manifest = bytes.starts_with(&OPT_INLINED_DEPS_MAGIC);
    let domain = if manifest {
        decode_opt_inlined_deps_in(bytes, alloc).ok_or("fleet inline dependencies failed verification")?;
        OPT_DEPS_REC_DOMAIN
    } else {
        let view = read_record(bytes).map_err(|_| "fleet Tier-1 record failed verification")?;
        if !cache::opt_target_matches(isa, view.is_x86_64()) {
            return Err("fleet Tier-1 record failed verification");
        }
        OPT_CODE_REC_DOMAIN
    };
    Ok(FleetBinding { ptr, rec: CasKey(ContentId::of(domain, bytes)), manifest })
}

// The signed snapshot reader returns static diagnostics. Distinguish conflicts
// from missing or malformed pointers and preserve the failed store operation.
fn fleet_store_error(why: LentError) -> &'static str {
    match why {
        LentError::Store { doing, .. } => doing,
        LentError::TwoValues { .. } => "fleet cache record conflicts with stored bytes",
        LentError::Arena { .. } | LentError::ArenaReserve { .. } => "fleet cache store allocation failed",
        LentError::NotWritable { .. } => "fleet cache namespace is read only",
        LentError::PointerTag { .. } => "fleet cache record has the wrong kind",
        LentError::PointsAtNothing { .. } | LentError::TargetGone { .. } => "fleet cache pointer target is missing",
        LentError::TargetTag { .. } => "fleet cache pointer target has the wrong tag",
        LentError::PointerForm { .. } => "fleet cache pointer is malformed",
    }
}

/// The signed index authenticates the program and machine lookup key.
fn hydrate_fleet_pgo<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    program: CasKey,
    isa: Isa,
    bytes: &[u8],
    alloc: Alloc<'_>,
    stats: &mut FleetJumpStartStats,
    warmed: &mut GuardedVec<'_, FleetBinding>,
) -> Result<(), &'static str> {
    let mut records = with alloc = alloc { Scratch::new() };
    let verified = (|| {
        // Header followed by one BPG3 payload and up to 4096 pointer/address/payload rows.
        let header = bytes.get(..48).ok_or("fleet snapshot header is truncated")?;
        if &header[..8] != b"BZFLPG02" || bytes.len() > (16 << 20) {
            return Err("fleet snapshot magic or length is invalid");
        }
        let pgo_len = usize::try_from(u32::from_le_bytes(header[8..12].try_into().map_err(|_| "invalid fleet field")?))
            .map_err(|_| "fleet length exceeds address space")?;
        let count = u32::from_le_bytes(header[12..16].try_into().map_err(|_| "invalid fleet field")?);
        if count == 0 || count > 4096 {
            return Err("fleet snapshot code record count is invalid");
        }
        let pgo_rec = CasKey(ContentId(header[16..48].try_into().map_err(|_| "invalid fleet field")?));
        let payload = bytes.get(48..).ok_or("fleet PGO is truncated")?;
        let pgo = payload.get(..pgo_len).ok_or("fleet PGO is truncated")?;
        let mut rest = payload.get(pgo_len..).ok_or("fleet PGO is truncated")?;
        crate::pgo_store::verify_pgo_record(pgo_rec, pgo, alloc).map_err(|_| "fleet BPG3 record failed verification")?;
        let mut previous = None;
        for _ in 0..count {
            let row = rest.get(..68).ok_or("fleet code record header is truncated")?;
            let ptr = CasKey(ContentId(row[..32].try_into().map_err(|_| "invalid fleet field")?));
            let rec = CasKey(ContentId(row[32..64].try_into().map_err(|_| "invalid fleet field")?));
            let len = usize::try_from(u32::from_le_bytes(row[64..68].try_into().map_err(|_| "invalid fleet field")?))
                .map_err(|_| "fleet length exceeds address space")?;
            let payload = rest.get(68..).ok_or("fleet code record is truncated")?;
            let code = payload.get(..len).ok_or("fleet code record is truncated")?;
            let tail = payload.get(len..).ok_or("fleet code record is truncated")?;
            let binding = fleet_binding(ptr, code, isa, alloc)?;
            if previous.map_or(false, |prior| prior >= ptr.0) || rec != binding.rec {
                return Err("fleet Tier-1 record failed verification");
            }
            previous = Some(ptr.0);
            with alloc = alloc { records.push((binding, code)); }
            rest = tail;
        }
        if !rest.is_empty() {
            return Err("fleet snapshot contains trailing bytes");
        }
        if records.iter().all(|(binding, _)| binding.manifest) {
            return Err("fleet snapshot contains no optimized code");
        }
        Ok((pgo_rec, pgo))
    })();
    let (pgo_rec, pgo) = match verified {
        Ok(found) => found,
        Err(why) => {
            stats.rejected_untrusted += 1;
            return Err(why);
        }
    };
    for &(binding, code) in records.iter() {
        let FleetBinding { ptr, rec, manifest } = binding;
        let tag = ReservedTag::Code.tag();
        let absent = match lent.get(&ptr) {
            Ok(None) => true,
            Ok(Some(held)) => {
                if manifest || held.tag != tag || held.namespace != Namespace::PUBLIC || held.bytes != code {
                    return Err("fleet optimized code conflicts with a stored record");
                }
                false
            }
            Err(LentError::PointerTag { .. }) => match lent.pointed(tag, &ptr) {
                Err(LentError::TargetTag { .. }) => {
                    if manifest {
                        return Err("fleet manifest pointer target has the wrong tag");
                    }
                    match load_opt_cas(lent, ptr, isa).map_err(fleet_store_error)? {
                        OptLookup::Hit((_, _, proof)) if proof.bytes() == code => false,
                        OptLookup::Hit(_) | OptLookup::Malformed | OptLookup::Miss | OptLookup::RejectedDependency => {
                            return Err("fleet optimized code conflicts with a stored extent");
                        }
                    }
                }
                Ok(Some(target)) if !manifest && target != rec => return Err("fleet optimized code conflicts with a stored pointer"),
                Ok(Some(_)) => false,
                Ok(None) | Err(LentError::TargetGone { .. }) => true,
                Err(err) => return Err(fleet_store_error(err)),
            },
            Err(why) => return Err(fleet_store_error(why)),
        };
        if absent {
            lent.put(&rec, Namespace::LOCAL, tag, code).map_err(fleet_store_error)?;
            lent.point(tag, &ptr, &rec).map_err(fleet_store_error)?;
            warmed.push(binding);
            stats.code_record_hits += u32::from(!manifest);
        }
    }
    let tag = ReservedTag::Drive.tag();
    lent.put(&pgo_rec, Namespace::LOCAL, tag, pgo).map_err(fleet_store_error)?;
    lent.point(tag, &program, &pgo_rec).map_err(fleet_store_error)?;
    stats.pgo_hits += 1;
    Ok(())
}

#[cfg(any(test, feature = "publish"))]
fn seal_fleet_pgo<'a, D: Driver>(
    signer: &blaze_remote::Signer,
    lent: &Lent<D, StoreAlloc>,
    snapshot: ContentId,
    pgo_rec: CasKey,
    isa: Isa,
    pairs: &[(CasKey, CasKey)],
    alloc: Alloc<'a>,
) -> Result<Vec<blaze_remote::read::Sealed<'a>, Alloc<'a>>, &'static str> {
    let pgo = lent.get(&pgo_rec).map_err(fleet_store_error)?
        .ok_or("fleet PGO record disappeared")?.bytes;
    crate::pgo_store::verify_pgo_record(pgo_rec, pgo, alloc).map_err(|_| "fleet PGO failed verification")?;
    let mut keys = GuardedVec::new_in(alloc);
    keys.extend_from_slice(pairs);
    keys.sort_unstable_by_key(|&(ptr, _)| ptr.0);
    keys.dedup_by(|a, b| a.0 == b.0);
    let mut body = GuardedVec::new_in(alloc);
    body.extend_from_slice(b"BZFLPG02");
    body.extend_from_slice(&u32::try_from(pgo.len()).map_err(|_| "fleet PGO is too large")?.to_le_bytes());
    body.extend_from_slice(&0u32.to_le_bytes());
    body.extend_from_slice(&pgo_rec.0.0);
    body.extend_from_slice(pgo);
    // Pointer order is unrelated to dependency order. Reserve every BZSI row
    // before admitting any code, so the cap cannot strand an inlined caller.
    let mut rows = GuardedVec::with_capacity_in(keys.len(), alloc);
    let mut code_slots = 4096u32;
    let mut room = (16usize << 20).checked_sub(body.len()).ok_or("fleet profile exceeds the snapshot cap")?;
    for &(ptr, key) in keys.iter() {
        // A promoted function can supersede the inline manifest loaded on startup.
        // Publish the current selector even if the input also held an older version.
        let tag = ReservedTag::Code.tag();
        let key = if ptr == key {
            key
        } else {
            match lent.pointed(tag, &ptr) {
                Ok(target) => target.ok_or("fleet publication pointer disappeared")?,
                Err(LentError::TargetTag { .. }) => {
                    let OptLookup::Hit((_, _, proof)) = load_opt_cas(lent, ptr, isa).map_err(fleet_store_error)? else {
                        return Err("fleet publication code extent failed verification");
                    };
                    // Fleet addresses raw records in the wire domain. The
                    // mapping's root is local and never goes on the wire.
                    let bytes = proof.bytes();
                    let size = bytes.len().checked_add(68).ok_or("fleet publication extent is too large")?;
                    rows.push((ptr, ptr, bytes, false, size));
                    continue;
                }
                Err(why) => return Err(fleet_store_error(why)),
            }
        };
        let record = lent.get(&key).map_err(fleet_store_error)?.ok_or("fleet publication record disappeared")?;
        if record.tag != tag || (key == ptr && record.namespace != Namespace::PUBLIC) {
            return Err("fleet publication record disagrees with its key or tag");
        }
        let manifest = record.bytes.starts_with(&OPT_INLINED_DEPS_MAGIC);
        let size = record.bytes.len().checked_add(68).ok_or("fleet publication record is too large")?;
        if manifest {
            code_slots = code_slots.checked_sub(1).ok_or("too many fleet inline manifests")?;
            room = room.checked_sub(size).ok_or("fleet inline manifests exceed the snapshot cap")?;
        }
        rows.push((ptr, key, record.bytes, manifest, size));
    }
    let mut count = 0u32;
    let mut has_code = false;
    for &(ptr, key, bytes, manifest, size) in rows.iter() {
        if !manifest {
            if code_slots == 0 || size > room {
                continue;
            }
            has_code = true;
            code_slots -= 1;
            room -= size;
        }
        let binding = fleet_binding(ptr, bytes, isa, alloc)?;
        if (key != ptr && binding.rec != key) || (key == ptr && manifest) {
            return Err("fleet publication record disagrees with its content address");
        }
        body.extend_from_slice(&ptr.0.0);
        body.extend_from_slice(&binding.rec.0.0);
        body.extend_from_slice(&u32::try_from(bytes.len()).map_err(|_| "fleet publication record is too large")?.to_le_bytes());
        body.extend_from_slice(bytes);
        count += 1;
    }
    if !has_code {
        return Ok(Vec::new_in(alloc));
    }
    body.get_mut(12..16).ok_or("fleet snapshot header is truncated")?.copy_from_slice(&count.to_le_bytes());
    let reference = blaze_keyed::exec::RecordRef { key: snapshot, tag: ReservedTag::Drive.tag() };
    let segment = blaze_remote::segment::make(Namespace::PUBLIC, &[(reference, body.as_slice())], alloc)
        .map_err(|_| "fleet publication segment could not be sealed")?;
    blaze_remote::read::publish(Namespace::PUBLIC, lent.wall_ns(), signer, &[segment.as_slice()], 64, alloc)
        .map_err(|_| "fleet publication could not be signed")
}

#[cfg(feature = "publish")]
fn publish_fleet_pgo(
    cx: &Cx,
    output: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    objects: &[blaze_remote::read::Sealed<'_>],
) -> Result<(), &'static str> {
    use blaze_remote::read::Object;

    // Publish the discovery objects last, after all of the content they reference is present.
    for object in objects.iter().filter(|it| !matches!(it.object, Object::Head | Object::Prefix))
        .chain(objects.iter().filter(|it| matches!(it.object, Object::Head | Object::Prefix)))
    {
        let name = object.object.name();
        let path = Path::new(name.as_str()).map_err(|_| "fleet publication object name was refused")?;
        output.publish(cx, &path, bstd::fs::Content::bytes(&object.bytes), bstd::fs::Durable::No)
            .map_err(|_| "fleet publication write failed")?;
    }
    Ok(())
}

/// The program's working directory: the command's own (`.` as the start resolves it in this
/// process), as `cargo run` and every shell give a program.
const WORKING_DIR: &str = ".";

/// Why `blaze run` could not run the program in a process of its own. Every one comes before
/// the program's first instruction, or is the parent's own failure while serving it.
#[derive(Debug)]
pub enum OwnError {
    /// The records, the records folder, or a first call.
    Parent(ParentError),
    /// Starting it, serving it, or the parent's signals (D103).
    Loop(LoopError),
    /// The command's world lacks what a run needs (`env`, `fs`, `host`, `exe`, `spawner`).
    Missing(Missing),
    /// This binary's own path has no folder to find the launcher in.
    NoLauncherFolder { exe: std::boxed::Box<str, std::alloc::Global> },
    /// The launcher at `launcher` (beside `exe`) could not be started; `there` says whether a
    /// file is at that path, looked at once the start failed ([`Beside`]).
    NotStarted { launcher: std::boxed::Box<str, std::alloc::Global>, exe: std::boxed::Box<str, std::alloc::Global>, there: Beside, error: bstd::procs::RunError },
    /// `count` `--grant` given to a program whose entry is `form`, not bstd's hosted entry:
    /// only a hosted program is handed grants (its host table); refused, never dropped.
    GrantsNotHosted { count: usize, form: EntryForm },
    /// A `--grant` a hosted program cannot be given (host_grants.rs).
    HostGrant(HostGrantError),
    /// The grants do not fit `BLAZE_LAUNCH_GRANTS` (blaze-launch grants.rs).
    Grants(GrantsError),
    /// The start list could not be read from the store (the store's own refusal).
    StartList(crate::start_list::ListError),
    ReadStartList(crate::start_list::ReadError),
    /// The persisted `BPG1` PGO profile could not be read or failed integrity verification (Rule 3).
    Pgo(crate::pgo_store::PgoStoreError),
    FleetJumpStart(&'static str),
    FleetRead(crate::store::ReadVerifiedError),
    WarmPlan(&'static str),
    OptStore(LentError),
    WorkerStore(LentError),
    Root(crate::store::roots::RootError),
    PersistCode(blaze_ladder::code_records::StoreError),
    BootImage(crate::boot_image::BootImageError),
    /// `--open` was passed, but live telemetry is unavailable for this run.
    OpenWithoutTelemetry { why: &'static str },
    /// A line on the command's error stream.
    Out(bstd::out::OutError),
    /// A variable's name blaze reads (`HOME`, `BLAZE_NO_TELEMETRY`) is not a name.
    EnvName(bstd::env::VarNameError),
    /// The command's env may not read a variable the run reads: refused, never taken as unset.
    EnvNotAllowed(bstd::env::NotAllowed),
    /// Compiler-enforced capability sandbox setup or manifest emission failed (`cap_sandbox.rs`).
    CapSandbox(blaze_own::fixed::FixedString<256>),
}

/// The command's variable `name` (`None`: unset); one the env may not read is an error.
fn own_var<'e>(env: &'e bstd::env::Env, name: &str) -> Result<Option<&'e str>, OwnError> {
    let key = VarName::new(name).map_err(OwnError::EnvName)?;
    env.get(&key).map_err(OwnError::EnvNotAllowed)
}

impl fmt::Display for OwnError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "could not start the program";
        match self {
            OwnError::FleetJumpStart(error) => f.write_str(error),
            OwnError::FleetRead(error) => fmt::Display::fmt(error, f),
            OwnError::WarmPlan(error) => write!(f, "{rule}: could not prepare the cached program: {error}"),
            OwnError::OptStore(error) => write!(f, "{rule}: optimized code or scan epoch in the store: {error}"),
            OwnError::WorkerStore(error) => write!(f, "blaze run: persisting a worker body record failed: {error}"),
            OwnError::Root(error) => write!(f, "blaze run: {error}"),
            OwnError::PersistCode(error) => write!(f, "blaze run: refreshing persisted code entries before rooting failed: {error}"),
            OwnError::BootImage(error) => write!(f, "blaze run: warm boot image: {error}"),
            OwnError::Parent(error) => write!(f, "{error}"),
            OwnError::Loop(error) => write!(f, "{error}"),
            OwnError::Missing(missing) => write!(f, "{rule}: {missing}"),
            OwnError::NoLauncherFolder { exe } => write!(f, "{rule}: this binary's path `{exe}` has no folder, and `{LAUNCHER}` is looked for beside it"),
            OwnError::NotStarted { launcher, exe, there, error } => match there {
                Beside::Absent if exe.is_empty() => write!(f, "{rule}: missing explicit launcher `{launcher}`: {error}"),
                Beside::Absent => write!(f, "{rule}: no `{LAUNCHER}` beside `{exe}` (looked for at `{launcher}`): {error}. Reinstall Blaze to restore the launcher."),
                Beside::Present => write!(f, "{rule}: `{launcher}` failed to start: {error}"),
                Beside::NotLooked(why) => write!(f, "{rule}: `{launcher}` failed to start: {error}. Could not check the file: {why}"),
            },
            OwnError::GrantsNotHosted { count, form } => write!(
                f,
                "{rule}: {count} named grant(s) require a hosted program. Remove the named grants for this `{}` entry.",
                form.word()
            ),
            OwnError::HostGrant(error) => write!(f, "{rule}: {error}"),
            OwnError::Grants(error) => write!(f, "{rule}: {error}"),
            OwnError::StartList(error) => write!(f, "{rule}: {error}"),
            OwnError::ReadStartList(error) => write!(f, "{rule}: {error}"),
            OwnError::Pgo(error) => write!(f, "{rule}: {error}"),
            OwnError::OpenWithoutTelemetry { why } => write!(f, "`--open` needs live telemetry. {why}. Run again without `--open`."),
            OwnError::Out(error) => write!(f, "`blaze run`: the error stream: {error}"),
            OwnError::EnvName(error) => write!(f, "{rule}: {error}"),
            OwnError::EnvNotAllowed(error) => write!(f, "{rule}: {error}"),
            OwnError::CapSandbox(msg) => f.write_str(msg.as_str()),
        }
    }
}

impl core::error::Error for OwnError {}

/// Whether a file is at the launcher's path, looked at only after its start failed (one stat,
/// on the error's path alone: a start that works costs nothing more).
#[derive(Debug)]
pub enum Beside {
    Absent,
    Present,
    /// The folder or the stat was refused: the refusal's words.
    NotLooked(std::boxed::Box<str, std::alloc::Global>),
}

/// Looks at `launcher` (an absolute path, [`launcher_beside`]): its folder is opened as a tree
/// of its own (bstd `Fs::home` over the folder's parent, the folder's name beneath it) and the
/// file's name is stat'ed there.
fn beside(cx: &Cx, fs: &bstd::fs::Fs, launcher: &str, frame: &Frame) -> Beside {
    let not_looked = |why: &dyn fmt::Display| Beside::NotLooked(std::boxed::Box::from(blaze_own::text::format(frame, core::format_args!("{why}")).as_str()));
    let Some((folder, file)) = blaze_paths::split_parent(launcher) else { return not_looked(&"the path has no folder") };
    let Some((parent, name)) = blaze_paths::split_parent(folder) else { return not_looked(&"the folder is not an absolute path") };
    let parent = if parent.is_empty() { "/" } else { parent };
    let (name, file) = match (Path::new(name), Path::new(file)) {
        (Ok(name), Ok(file)) => (name, file),
        (Err(why), _) | (_, Err(why)) => return not_looked(&why),
    };
    let dir = match fs.home(cx, parent, &name) {
        Ok(dir) => dir,
        Err(why) => return not_looked(&why),
    };
    match dir.stat(cx, &file) {
        Ok(Some(_)) => Beside::Present,
        Ok(None) => Beside::Absent,
        Err(why) => not_looked(&why),
    }
}

/// Loads persisted cross-run `BPG1` PGO weights into `tier_table` and returns the CAS record key
/// for `pgo_key`:
/// - `Ok(None)` when no key was supplied, no profile is stored yet, or its target expired;
/// - `Ok(Some(rec_key))` when a valid `BPG1` record exists;
/// - `Err(OwnError::Pgo(_))` on any store read error or corrupt `BPG1` record (Rule 3).
fn load_pgo_weights_into_table<'id, 'a, D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    pgo_key: Option<&CasKey>,
    tier_table: &mut SymbolTierTable<'id, '_>,
    brand_alloc: &BrandedAlloc<'id, Alloc<'_>>,
    scratch: Alloc<'a>,
) -> Result<Option<CasKey>, OwnError> {
    let Some(key) = pgo_key else {
        return Ok(None);
    };
    let Some((rec_key, bytes)) = crate::pgo_store::load_pgo(lent, key).map_err(OwnError::Pgo)? else {
        return Ok(None);
    };
    // The scheduler ranks candidates only on launches that need discovery.
    let profile = blaze_lir::pgo::PgoSiteTable::decode(bytes, scratch)
        .map_err(|why| OwnError::Pgo(crate::pgo_store::PgoStoreError::Decode(why)))?;
    for row in profile.body_entries() {
        if row.weight >= crate::pgo_store::PGO_WARMUP_MIN_WEIGHT {
            tier_table.set_pgo_weight(brand_alloc, row.body.0, row.weight);
        }
    }
    Ok(Some(rec_key))
}

/// Loads persisted cross-run `BPG1` PGO weights for `pgo_key` (retained for unit tests).
#[cfg(test)]
fn load_pgo_weights_in<'a, D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    pgo_key: Option<&CasKey>,
    alloc: Alloc<'a>,
) -> Result<Option<ByHash<[u8; 32], u64, Alloc<'a>>>, OwnError> {
    let Some(key) = pgo_key else {
        return Ok(None);
    };
    let Some((_rec_key, bytes)) = crate::pgo_store::load_pgo(lent, key).map_err(OwnError::Pgo)? else {
        return Ok(None);
    };
    let map = crate::pgo_store::hot_symbols_in(bytes, alloc)
        .map_err(|why| OwnError::Pgo(crate::pgo_store::PgoStoreError::Decode(why)))?;
    Ok((!map.is_empty()).then_some(map))
}

/// The launcher's path: [`LAUNCHER`] in the folder of `exe`, this binary's own path.
pub(crate) fn launcher_beside<'f>(exe: &str, frame: &'f Frame) -> Result<bstd::mem::String<&'f Frame>, OwnError> {
    let Some((folder, _)) = blaze_paths::split_parent(exe) else {
        return Err(OwnError::NoLauncherFolder { exe: std::boxed::Box::from(exe) });
    };
    let sep = blaze_paths::preferred_sep(exe);
    Ok(blaze_own::text::format(frame, core::format_args!("{folder}{sep}{LAUNCHER}")))
}

/// Optional overrides used when `blaze jit-exec` boots a built JIT-on-call executable directly:
/// - `launcher`: spawn the built executable itself (`./out`) with `BLAZE_LAUNCH_FD=3` so
///   `std::env::current_exe()` inside the program resolves to `./out` rather than `blaze-launcher`;
/// - `arg0`: forward the caller's exact `argv[0]`;
/// - `store_home`: locate [`crate::run_parent::RECORDS`] and [`blaze_paths::home::RUN`] even when the caller cleared
///   `HOME` via `env_clear()`, without injecting `HOME` into the child process's environment;
/// - `pgo_key`: CAS pointer key for persisting the program's cross-run `BPG1` PGO profile on exit.
#[derive(Clone, Copy, Default)]
pub(crate) struct OwnOverrides<'a> {
    pub(crate) launcher: Option<&'a str>,
    pub(crate) arg0: Option<&'a str>,
    pub(crate) store_home: Option<crate::store::HomeRoot<'a>>,
    pub(crate) pgo_key: Option<blaze_cas::Key>,
    /// Checkout-path-free program shape keying portable `.blzpgo` export and `SotaScanEpoch`.
    pub(crate) pgo_shape: Option<blaze_ids::ContentId>,
    /// Verified external `--pgo-profile <path.blzpgo>` bytes merged via join-semilattice.
    pub(crate) external_blzpgo: Option<&'a [u8]>,
    /// BLAKE3 digest of `external_blzpgo` (Rule 74 verified).
    pub(crate) external_blzpgo_digest: Option<[u8; 32]>,
    /// True when executing an untrusted remote GitHub checkout (`remote_checkout.rs`).
    pub(crate) is_remote: bool,
    /// Canonical absolute workspace root for local capability sandbox preset.
    pub(crate) workspace_root: Option<&'a str>,
    /// Verified `BZST01` streaming bundle `.blzcap` capability manifest digest when launched via stream exec.
    pub(crate) stream_cap_manifest_digest: Option<[u8; 32]>,
}

/// Monotonic per-program SOTA CAS scan epoch (Rule 73 newtype).
///
/// Advances when a run adds optimized code or changes its inline dependency manifest.
/// Rooting cached hits leaves an unchanged image reusable even with `opt_slot_count == 0`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct SotaScanEpoch(pub(crate) u32);

impl SotaScanEpoch {
    pub(crate) const INITIAL: SotaScanEpoch = SotaScanEpoch(1);

    #[inline]
    fn next(self) -> Result<SotaScanEpoch, OwnError> {
        self.0.checked_add(1).map(SotaScanEpoch).ok_or_else(|| OwnError::WarmPlan("SOTA scan epoch exhausted"))
    }
}

const WARM_META_PTR_DOMAIN: &str = "blaze-cli warm launch meta ptr 3";
const WARM_META_REC_DOMAIN: &str = "blaze-cli warm launch meta rec 3";
const SOTA_EPOCH_PTR_DOMAIN: &str = "blaze-cli sota scan epoch ptr 1";
const SOTA_EPOCH_REC_DOMAIN: &str = "blaze-cli sota scan epoch rec 1";
const WARM_ABI_DOMAIN: &str = "blaze-cli warm image target abi 1";
const WARM_PGO_DOMAIN: &str = "blaze-cli warm image pgo digest 1";
const WARM_META_LEN: usize = 166 + 32 * (BOOT_IMAGE_REPUBLISH_MIN_PROMOTIONS - 1);

/// Scheduling hints only. The manifest binds every baseline key. Replay must
/// still resolve today's selector, inline dependencies and publication targets.
/// A full buffer is an exit-only signal to fold the overlay into a new slab.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct BootOverlay {
    // Rebuilt by decode through insert. Wire order remains the replay order.
    fingerprint: LtHash16,
    symbols: [[u8; 32]; BOOT_IMAGE_REPUBLISH_MIN_PROMOTIONS],
    len: usize,
}

impl BootOverlay {
    fn entries(&self) -> &[[u8; 32]] {
        &self.symbols[..self.len]
    }

    fn insert(&mut self, symbol: [u8; 32]) {
        if self.len < self.symbols.len() && !self.entries().contains(&symbol) {
            self.fingerprint.add_item(&LtHash16::of_item("blaze-cli boot overlay symbol 1", &symbol));
            self.symbols[self.len] = symbol;
            self.len += 1;
        }
    }
}

// Stable metadata tags. The omission count itself follows from the bound slot set.
const GROUP_OMISSIONS: [Option<BootImageMissReason>; 5] = [
    None,
    Some(BootImageMissReason::MissingCode),
    Some(BootImageMissReason::MovedCode),
    Some(BootImageMissReason::MissingDatum),
    Some(BootImageMissReason::MissingVtable),
];

/// Compact persisted identity accompanying a `BZEX01` `WarmBootImage` (zero stored allocators).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct WarmLaunchMeta {
    pub(crate) manifest: [u8; 32],
    pub(crate) image: [u8; 32],
    pub(crate) identity: blaze_run::warm_reuse::WarmImageIdentity,
    pub(crate) closed_crates_digest: [u8; 32],
    first_omission: Option<BootImageMissReason>,
    overlay: BootOverlay,
}

impl WarmLaunchMeta {
    fn encode(&self) -> Result<[u8; WARM_META_LEN], OwnError> {
        let mut out = [0u8; WARM_META_LEN];
        out[0..32].copy_from_slice(&self.identity.target_abi_digest);
        out[32..64].copy_from_slice(&self.identity.pgo_digest);
        out[64..68].copy_from_slice(&self.identity.sota_tier_epoch.to_le_bytes());
        out[68..100].copy_from_slice(&self.closed_crates_digest);
        out[100..132].copy_from_slice(&self.manifest);
        out[132..164].copy_from_slice(&self.image);
        let tag = GROUP_OMISSIONS.iter().position(|reason| *reason == self.first_omission)
            .ok_or_else(|| OwnError::WarmPlan("invalid group omission"))?;
        out[164] = u8::try_from(tag).map_err(|_| OwnError::WarmPlan("group omission tag overflow"))?;
        if self.overlay.len >= BOOT_IMAGE_REPUBLISH_MIN_PROMOTIONS {
            return Err(OwnError::WarmPlan("full boot overlay requires publication"));
        }
        out[165] = u8::try_from(self.overlay.len).map_err(|_| OwnError::WarmPlan("boot overlay length"))?;
        for (dst, symbol) in out[166..].chunks_exact_mut(32).zip(self.overlay.entries()) {
            dst.copy_from_slice(symbol);
        }
        Ok(out)
    }

    pub(crate) fn decode(bytes: &[u8]) -> Option<WarmLaunchMeta> {
        if bytes.len() != WARM_META_LEN {
            return None;
        }
        let mut target_abi_digest = [0u8; 32];
        let mut pgo_digest = [0u8; 32];
        let mut epoch_bytes = [0u8; 4];
        let mut closed_crates_digest = [0u8; 32];
        target_abi_digest.copy_from_slice(bytes.get(0..32)?);
        pgo_digest.copy_from_slice(bytes.get(32..64)?);
        epoch_bytes.copy_from_slice(bytes.get(64..68)?);
        closed_crates_digest.copy_from_slice(bytes.get(68..100)?);
        let mut overlay = BootOverlay::default();
        let count = usize::from(bytes[165]);
        for row in bytes[166..].chunks_exact(32).take(count) {
            overlay.insert(row.try_into().ok()?);
        }
        if overlay.len != count || bytes[166 + count * 32..].iter().any(|&b| b != 0) {
            return None;
        }
        Some(WarmLaunchMeta {
            overlay,
            manifest: bytes.get(100..132)?.try_into().ok()?,
            image: bytes.get(132..164)?.try_into().ok()?,
            first_omission: *GROUP_OMISSIONS.get(usize::from(bytes[164]))?,
            identity: blaze_run::warm_reuse::WarmImageIdentity {
                target_abi_digest,
                pgo_digest,
                sota_tier_epoch: u32::from_le_bytes(epoch_bytes),
            },
            closed_crates_digest,
        })
    }
}

pub(crate) fn warm_meta_ptr_key(img_key: crate::boot_image::ImageKey) -> CasKey {
    let mut h = Hasher::new(WARM_META_PTR_DOMAIN);
    h.id(&img_key.0);
    CasKey(h.finish())
}

pub(crate) fn sota_epoch_ptr_key(program_shape: blaze_ids::ContentId) -> CasKey {
    let mut h = Hasher::new(SOTA_EPOCH_PTR_DOMAIN);
    h.id(&program_shape);
    CasKey(h.finish())
}

pub(crate) fn load_sota_scan_epoch<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    program_shape: Option<blaze_ids::ContentId>,
) -> Result<SotaScanEpoch, OwnError> {
    let Some(shape) = program_shape else {
        return Ok(SotaScanEpoch::INITIAL);
    };
    let ptr = sota_epoch_ptr_key(shape);
    let tag = ReservedTag::Drive.tag();
    let rec_key = match lent.pointed(tag, &ptr) {
        Ok(Some(rec)) => rec,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(SotaScanEpoch::INITIAL),
        Err(why) => return Err(OwnError::OptStore(why)),
    };
    let held = lent.get(&rec_key).map_err(OwnError::OptStore)?
        .ok_or_else(|| OwnError::WarmPlan("missing SOTA scan epoch record"))?;
    let raw = held.bytes.try_into().map_err(|_| OwnError::WarmPlan("invalid SOTA scan epoch length"))?;
    if rec_key != CasKey(ContentId::of(SOTA_EPOCH_REC_DOMAIN, held.bytes)) {
        return Err(OwnError::WarmPlan("SOTA scan epoch digest mismatch"));
    }
    let val = u32::from_le_bytes(raw);
    if val == 0 {
        return Err(OwnError::WarmPlan("zero SOTA scan epoch"));
    }
    Ok(SotaScanEpoch(val))
}

pub(crate) fn save_sota_scan_epoch<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    program_shape: blaze_ids::ContentId,
    epoch: SotaScanEpoch,
) -> Result<(CasKey, CasKey), OwnError> {
    let ptr = sota_epoch_ptr_key(program_shape);
    let bytes = epoch.0.to_le_bytes();
    let rec = CasKey(blaze_ids::ContentId::of(SOTA_EPOCH_REC_DOMAIN, &bytes));
    let tag = ReservedTag::Drive.tag();
    lent.put(&rec, Namespace::LOCAL, tag, &bytes).map_err(OwnError::OptStore)?;
    lent.point(tag, &ptr, &rec).map_err(OwnError::OptStore)?;
    Ok((ptr, rec))
}

/// Rebuilding a program root must keep its epoch alive even when all optimized code was cached.
fn finish_sota_scan_epoch<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    shape: Option<ContentId>,
    epoch: SotaScanEpoch,
    wrote_new_opt: bool,
    walked: &mut std::vec::Vec<CasKey, StoreAlloc>,
) -> Result<SotaScanEpoch, OwnError> {
    let Some(shape) = shape else { return Ok(epoch) };
    if wrote_new_opt {
        if load_sota_scan_epoch(lent, Some(shape))? != epoch {
            return Err(OwnError::WarmPlan("SOTA epoch changed during promotion"));
        }
        let next = epoch.next()?;
        let (ptr, rec) = save_sota_scan_epoch(lent, shape, next)?;
        walked.extend_from_slice(&[ptr, rec]);
        return Ok(next);
    }
    let ptr = sota_epoch_ptr_key(shape);
    match lent.pointed(ReservedTag::Drive.tag(), &ptr) {
        Ok(Some(rec)) => walked.extend_from_slice(&[ptr, rec]),
        Ok(None) | Err(LentError::TargetGone { .. }) => {}
        Err(why) => return Err(OwnError::OptStore(why)),
    }
    Ok(epoch)
}

/// Two processes can both publish N+1 from N. The store unions concurrent
/// index additions under the flip lock. Neither writer's single-index
/// checkpoint then matches the merged root. A subsequent scan covers both.
fn sota_scan_root(shape: ContentId) -> crate::store::roots::RootName {
    crate::store::roots::RootName::warm_boot_image(&sota_epoch_ptr_key(shape).0)
}

fn publish_sota_writes<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    shape: ContentId,
    base: Option<CasKey>,
    epoch: SotaScanEpoch,
    bindings: &LtHashMap,
) -> Result<CasKey, OwnError> {
    use blaze_cas::plain::{IndexedRootUnion, ROOT_LIFE_NS};

    let mut hash = Hasher::new("blaze-cli SOTA scan writes 2");
    hash.id(&shape).part(&epoch.0.to_le_bytes());
    compile::optional_digest(&mut hash, base.map(|key| key.0.0));
    let count = u64::try_from(bindings.len()).map_err(|_| OwnError::WarmPlan("SOTA binding count overflow"))?;
    hash.part(&count.to_le_bytes());
    hash.id(&bindings.finalize("blaze-cli SOTA scan bindings 1"));
    let marker = hash.finish();
    let key = CasKey(ContentId::of("blaze-cli SOTA scan marker 1", &marker.0));
    lent.put(&key, Namespace::LOCAL, ReservedTag::Drive.tag(), &marker.0).map_err(OwnError::OptStore)?;
    let indexes = [lent.index(&[key]).map_err(OwnError::OptStore)?];
    let union = IndexedRootUnion { indexes: &indexes, added: &indexes, expected_base: base };
    lent.root_through_union(sota_scan_root(shape).as_str(), union, ROOT_LIFE_NS).map_err(OwnError::OptStore)
}

/// A start-list datum names bytes, not the entry that carries them. Reach does not
/// follow CAS pointers. Keep both endpoints of each live binding, including a
/// vtable whose containing function was never called. Unkeyed data has no binding.
fn retain_datum_entries<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    record: &[u8; 32],
    keys: &mut std::vec::Vec<CasKey, StoreAlloc>,
) -> Result<(), LentError> {
    use crate::run_bytes::{RECORD_OF, VTABLE_OF, pointer};
    for domain in [RECORD_OF, VTABLE_OF] {
        let ptr = CasKey(pointer(domain, record).0);
        match lent.pointed(ReservedTag::Code.tag(), &ptr) {
            Ok(Some(entry)) => keys.extend_from_slice(&[ptr, entry]),
            Ok(None) | Err(LentError::TargetGone { .. }) => {}
            Err(why) => return Err(why),
        }
    }
    Ok(())
}

fn root_worker_put<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    key: CasKey,
    class: blaze_ladder::code_records::CodeClass,
    bytes: &[u8],
    program: &mut std::vec::Vec<CasKey, StoreAlloc>,
    toolchain: &mut std::vec::Vec<CasKey, StoreAlloc>,
) -> Result<(), OwnError> {
    use blaze_keyed::store::Put;
    use blaze_ladder::code_records::CodeClass;
    // Lent deduplicates staged and committed records and refuses different bytes under one key.
    let ns = crate::engine_body_record::namespace_for_class(class);
    let wrote = match lent.put(&key, ns, ReservedTag::Drive.tag(), bytes).map_err(OwnError::WorkerStore)? {
        Put::Written => true,
        Put::Same => false,
        Put::Other => return Err(OwnError::WorkerStore(LentError::Store {
            doing: "saving a code record",
            why: blaze_keyed::store::StoreError::Unfinished { what: "record put reported a conflict without its details" },
        })),
    };
    match class {
        CodeClass::Program => program.push(key),
        CodeClass::Toolchain if wrote || crate::store::TRUSTED_BUILDER => toolchain.push(key),
        CodeClass::Toolchain => {}
    }
    Ok(())
}

fn load_warm_launch_meta<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    img_key: crate::boot_image::ImageKey,
) -> Result<Option<(WarmLaunchMeta, (CasKey, CasKey))>, OwnError> {
    let ptr = warm_meta_ptr_key(img_key);
    let rec = match lent.pointed(ReservedTag::Drive.tag(), &ptr) {
        Ok(Some(rec)) => rec,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(OwnError::OptStore(why)),
    };
    let Some(held) = lent.get(&rec).map_err(OwnError::OptStore)? else { return Ok(None) };
    if CasKey(ContentId::of(WARM_META_REC_DOMAIN, held.bytes)) != rec {
        return Err(OwnError::WarmPlan("warm metadata digest mismatch"));
    }
    let meta = WarmLaunchMeta::decode(held.bytes).ok_or_else(|| OwnError::WarmPlan("invalid warm metadata"))?;
    if meta.manifest != img_key.0.0 {
        return Err(OwnError::WarmPlan("warm metadata manifest mismatch"));
    }
    Ok(Some((meta, (ptr, rec))))
}

fn save_warm_launch_meta<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    img_key: crate::boot_image::ImageKey,
    meta: WarmLaunchMeta,
) -> Result<(CasKey, CasKey), OwnError> {
    let ptr = warm_meta_ptr_key(img_key);
    let bytes = meta.encode()?;
    // Overlay-only exits do not pass through boot_image::save_record.
    lent.set_commit_durability(blaze_cas::plain::CommitDurability::Full);
    let rec = CasKey(ContentId::of(WARM_META_REC_DOMAIN, &bytes));
    let tag = ReservedTag::Drive.tag();
    lent.put(&rec, Namespace::LOCAL, tag, &bytes).map_err(OwnError::OptStore)?;
    lent.point(tag, &ptr, &rec).map_err(OwnError::OptStore)?;
    Ok((ptr, rec))
}

/// Computes deterministic target ABI digest for [`blaze_run::warm_reuse::WarmImageIdentity`].
pub(crate) fn warm_target_abi_digest(
    isa: Isa,
    features: u64,
    geom: crate::boot_image::Geometry,
    native_library: Option<[u8; 32]>,
) -> [u8; 32] {
    let os_byte = isa.os.tier().key_byte();
    let mut h = Hasher::new(WARM_ABI_DOMAIN);
    h.update(&[os_byte, u8::from(isa.lse)]);
    h.update(&features.to_le_bytes());
    h.update(&geom.page_size.to_le_bytes());
    h.update(&geom.area_start.to_le_bytes());
    compile::optional_digest(&mut h, native_library);
    h.finish().0
}

/// Computes deterministic PGO identity digest covering CAS `BPG1` record key, persisted home
/// `.blzpgo` digest, optional external profile and concurrent optimizer writes.
pub(crate) fn warm_pgo_digest(
    bpg1_rec: Option<CasKey>,
    home_blzpgo_digest: Option<[u8; 32]>,
    external_blzpgo_digest: Option<[u8; 32]>,
    sota_root: Option<CasKey>,
) -> [u8; 32] {
    if bpg1_rec.is_none() && home_blzpgo_digest.is_none() && external_blzpgo_digest.is_none() && sota_root.is_none() {
        return [0u8; 32];
    }
    let mut h = Hasher::new(WARM_PGO_DOMAIN);
    compile::optional_digest(&mut h, bpg1_rec.map(|key| key.0.0));
    compile::optional_digest(&mut h, home_blzpgo_digest);
    compile::optional_digest(&mut h, external_blzpgo_digest);
    compile::optional_digest(&mut h, sota_root.map(|key| key.0.0));
    h.finish().0
}

/// Discovery across workspace edits. This names a candidate descriptor and
/// its proof cache, never a list that can be placed under today's certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LaunchHint {
    name: start_list::ListName,
    verified: ContentId,
}

impl LaunchHint {
    const RECORD: &str = "blaze run previous descriptor record 1";

    fn pointer(shape: ContentId, closed: &[u8; 32], producer: ContentId) -> CasKey {
        let mut hash = Hasher::new("blaze run previous descriptor pointer 1");
        hash.id(&shape).update(closed).id(&producer);
        CasKey(hash.finish())
    }

    fn load<D: Driver>(lent: &Lent<D, StoreAlloc>, ptr: CasKey) -> Result<Option<Self>, OwnError> {
        let store = |why| OwnError::StartList(start_list::ListError::Store(why));
        let rec = match lent.pointed(ReservedTag::Drive.tag(), &ptr) {
            Ok(Some(rec)) => rec,
            Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
            Err(why) => return Err(store(why)),
        };
        let Some(held) = lent.get(&rec).map_err(store)? else { return Ok(None) };
        let Ok([name, verified]) = pod::from_bytes::<[[u8; 32]; 2]>(held.bytes) else {
            return Err(OwnError::WarmPlan("invalid previous descriptor hint length"));
        };
        if ContentId::of(Self::RECORD, held.bytes) != rec.0 {
            return Err(OwnError::WarmPlan("previous descriptor hint digest mismatch"));
        }
        Ok(Some(Self { name: start_list::ListName::from_id(ContentId(*name)), verified: ContentId(*verified) }))
    }

    fn save<D: Driver>(self, lent: &Lent<D, StoreAlloc>, ptr: CasKey) -> Result<(), LentError> {
        let ids = [self.name.id().0, self.verified.0];
        let bytes = pod::bytes_of_slice(&ids);
        let rec = CasKey(ContentId::of(Self::RECORD, bytes));
        let tag = ReservedTag::Drive.tag();
        lent.put(&rec, Namespace::LOCAL, tag, bytes)?;
        lent.point(tag, &ptr, &rec)?;
        Ok(())
    }
}

/// The program shape includes workspace, crate, package, binary and root.
/// Only the target OS and architecture qualify it here. Neither the producer
/// nor the exact launch certificate participates in this advisory pointer.
#[derive(Clone, Copy)]
struct DemandHint(CasKey);

impl DemandHint {
    const RECORD: &str = "blaze run demand symbols 1";

    fn target(shape: ContentId, isa: Isa) -> Self {
        let arch: u8 = match isa.arch {
            blaze_emit::Arch::Arm64 => 1,
            blaze_emit::Arch::X86_64 => 2,
            blaze_emit::Arch::Nvptx64 => 3,
            blaze_emit::Arch::Amdgpu => 4,
        };
        let os: u8 = match isa.os {
            Os::MacOs => 1,
            Os::Linux => 2,
        };
        let mut hash = Hasher::new("blaze run target demand pointer 1");
        hash.id(&shape).update(&[arch, os]);
        Self(CasKey(hash.finish()))
    }

    fn load<'s, D: Driver>(self, lent: &'s Lent<D, StoreAlloc>) -> Option<&'s [[u8; 32]]> {
        let rec = match lent.pointed(ReservedTag::Drive.tag(), &self.0) {
            Ok(rec) => rec?,
            Err(why) => {
                bstd::error::ignored(why, Ignore::DemandHintUnavailable);
                return None;
            }
        };
        let bytes = match lent.get(&rec) {
            Ok(held) => held?.bytes,
            Err(why) => {
                bstd::error::ignored(why, Ignore::DemandHintUnavailable);
                return None;
            }
        };
        let Ok(symbols) = pod::cast_slice::<u8, [u8; 32]>(bytes) else { return None };
        if symbols.is_empty() || symbols.len() > run_parent::DEMAND_LIMIT
            || ContentId::of(Self::RECORD, bytes) != rec.0
        {
            return None;
        }
        Some(symbols)
    }

    fn save<D: Driver>(self, lent: &Lent<D, StoreAlloc>, symbols: &[[u8; 32]]) -> Option<[CasKey; 2]> {
        if symbols.is_empty() || symbols.len() > run_parent::DEMAND_LIMIT {
            return None;
        }
        let bytes = pod::bytes_of_slice(symbols);
        let rec = CasKey(ContentId::of(Self::RECORD, bytes));
        let tag = ReservedTag::Drive.tag();
        if let Err(why) = lent.put(&rec, Namespace::LOCAL, tag, bytes) {
            bstd::error::ignored(why, Ignore::DemandHintUnavailable);
            return None;
        }
        if let Err(why) = lent.point(tag, &self.0, &rec) {
            bstd::error::ignored(why, Ignore::DemandHintUnavailable);
            return None;
        }
        Some([self.0, rec])
    }
}

/// Indexed by launch descriptor. These rows only prioritize
/// speculative work. No key from this index can authorize code placement.
fn slot_index_ptr(name: start_list::ListName) -> CasKey {
    CasKey(ContentId::of("blaze-cli warm symbol index pointer 1", &name.id().0))
}

const SLOT_INDEX_RECORD_DOMAIN: &str = "blaze-cli warm symbol index record 1";

fn slot_index_keys<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    name: start_list::ListName,
) -> Result<Option<(CasKey, CasKey)>, LentError> {
    let ptr = slot_index_ptr(name);
    match lent.pointed(ReservedTag::Drive.tag(), &ptr) {
        Ok(Some(rec)) => Ok(Some((ptr, rec))),
        Ok(None) | Err(LentError::TargetGone { .. }) => Ok(None),
        Err(why) => Err(why),
    }
}

fn slot_index<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    name: start_list::ListName,
) -> Result<Option<WarmSlotIndex<'_>>, OwnError> {
    let Some((_, rec)) = slot_index_keys(lent, name).map_err(OwnError::OptStore)? else { return Ok(None) };
    let Some(held) = lent.get(&rec).map_err(OwnError::OptStore)? else { return Ok(None) };
    if ContentId::of(SLOT_INDEX_RECORD_DOMAIN, held.bytes) != rec.0 {
        return Err(OwnError::WarmPlan("warm symbol index digest mismatch"));
    }
    let index = WarmSlotIndex::read(held.bytes).ok_or_else(|| OwnError::WarmPlan("invalid warm symbol index length"))?;
    let rows = pod::cast_slice::<u8, [u8; 68]>(held.bytes)
        .map_err(|_| OwnError::WarmPlan("invalid warm symbol index length"))?;
    if !rows.windows(2).all(|pair| pair[0][..32] < pair[1][..32]) {
        return Err(OwnError::WarmPlan("warm symbol index is not strictly ordered"));
    }
    Ok(Some(index))
}

fn persist_slot_index<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    name: start_list::ListName,
    rows: &mut [[u8; 68]],
) -> Result<(CasKey, CasKey), LentError> {
    rows.sort_unstable();
    let bytes = pod::bytes_of_slice(rows);
    let tag = ReservedTag::Drive.tag();
    let ptr = slot_index_ptr(name);
    let rec = CasKey(ContentId::of(SLOT_INDEX_RECORD_DOMAIN, bytes));
    lent.put(&rec, Namespace::LOCAL, tag, bytes)?;
    lent.point(tag, &ptr, &rec)?;
    Ok((ptr, rec))
}

/// Keep only slots requiring fresh CAS probes. The planner operates on baseline
/// keys here. An optimized override still needs all its dependencies checked.
fn plan_opt_probes<'id>(
    previous: Option<PrevWarmImage<'_>>,
    cert: CertMatch,
    probes: &mut Covariant<'_, CapVec<CurrentSlotSpec>>,
    identity: WarmImageIdentity,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<bool, OwnError> {
    let plan = plan_warm_launch(previous, cert, probes.as_slice(), identity, alloc)
        .map_err(|why| OwnError::WarmPlan(match why {
            WarmReuseError::AllocFailure => "allocation refused",
            WarmReuseError::DuplicatePrevSymbol { .. } => "duplicate previous symbol",
            WarmReuseError::DuplicateCurrentSymbol { .. } => "duplicate current symbol",
        }))?;
    let scan = match &plan.action {
        WarmLaunchAction::DirectMmap { skip_sota_cas_rescan, .. } => !*skip_sota_cas_rescan,
        WarmLaunchAction::ColdBuild => true,
        WarmLaunchAction::PatchImage { recompile, promote, .. } => {
            probes.clear();
            with alloc = probes.get().1 {
                probes.extend_from_iter(recompile.iter().chain(promote.iter()).map(|slot| CurrentSlotSpec {
                    symbol_digest: slot.symbol_digest,
                    code_key: slot.code_key,
                    desired_tier: slot.tier,
                }));
            }
            true
        }
    };
    plan.free(alloc);
    Ok(scan)
}

/// A verified full image key includes the ordered start-list symbol manifest.
/// Matching both roots proves an empty delta without decoding every prior slot.
fn decide_today_warm_launch(
    meta: Option<WarmLaunchMeta>,
    img_key: crate::boot_image::ImageKey,
    record: CasKey,
    identity: blaze_run::warm_reuse::WarmImageIdentity,
) -> CheckpointDelta {
    plan_checkpoint(
        meta.map(|m| WarmCheckpoint { identity: m.identity, manifest: m.manifest, image: m.image }),
        WarmCheckpoint { identity, manifest: img_key.0.0, image: record.0.0 },
    )
}

/// Amortize the full and closed slab rewrites over distinct Tier-1 promotions.
const BOOT_IMAGE_REPUBLISH_MIN_PROMOTIONS: usize = 16;

fn defer_image_republish(image: BootImageOutcome, promoted: usize) -> bool {
    image == BootImageOutcome::Reused && promoted < BOOT_IMAGE_REPUBLISH_MIN_PROMOTIONS
}

fn unchanged_start_list(start: run_parent::StartTally, evicted: u64) -> bool {
    start.held == run_parent::ListHeld::Today && start.resolved == 0
        && start.answered == start.placed && evicted == 0
}

/// Pure post-exit persistence decision for `run_own` (Rule 14, Rule 16, Rule 23).
///
/// On a trivial warm exit where an existing `Held::Today` `BZEX01` slab was reused verbatim and
/// zero new functions were compiled or promoted, skips synchronous `BZEX01` (2x), `BZTV`, and
/// `BPG3`/`BLZPGO01` writes without walking the records held by existing roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PostExitPersistPlan {
    skip_boot_image_and_list: bool,
    skip_verified_cache: bool,
    skip_pgo_write: bool,
}

impl PostExitPersistPlan {
    const fn decide(
        reuse_list: bool,
        made: usize,
        observed_new_hot: bool,
        call_contexts_empty: bool,
        has_external_blzpgo: bool,
        hot_opt_symbols_empty: bool,
    ) -> Self {
        let zero_new_code = reuse_list && made == 0;
        let skip_pgo_write = zero_new_code
            && !observed_new_hot
            && call_contexts_empty
            && !has_external_blzpgo
            && hot_opt_symbols_empty;
        Self {
            skip_boot_image_and_list: reuse_list,
            skip_verified_cache: zero_new_code,
            skip_pgo_write,
        }
    }
}

/// Extend the indexes that already pin this exact image. A cached LIR probe
/// contributes a key even on a read-only run. Search sorted indexes in place
/// and add only uncovered keys, without resolving every placed code pointer.
/// Missing leases, different images and accumulated deltas require a full root.
fn retain_warm_delta<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    name: &str,
    image: CasKey,
    pins: &mut [CasKey],
) -> Result<bool, OwnError> {
    use blaze_cas::plain::{IndexedRootUnion, ROOT_LIFE_NS};

    let Some(base) = lent.root_named(name) else { return Ok(false) };
    let Some(root) = lent.get(&base).map_err(OwnError::OptStore)? else { return Ok(false) };
    if !ReservedTag::IndexedRoot.is(root.tag) {
        return Ok(false);
    }
    let raw = pod::cast_slice::<u8, [u8; 32]>(root.bytes)
        .map_err(|_| OwnError::WarmPlan("malformed warm root index list"))?;
    let mut remaining = pins.len();
    let mut same_image = false;
    for &id in raw {
        let Some(index) = lent.get(&CasKey(ContentId(id))).map_err(OwnError::OptStore)? else {
            return Ok(false);
        };
        let keys = pod::cast_slice::<u8, [u8; 32]>(index.bytes)
            .map_err(|_| OwnError::WarmPlan("malformed warm root index"))?;
        if !ReservedTag::Index.is(index.tag) {
            return Err(OwnError::WarmPlan("malformed warm root index"));
        }
        // Even after covering all pins, check the remaining indexes exist.
        // A missing sibling may own a placed row the guest never requested.
        same_image = same_image || keys.binary_search(&image.0.0).is_ok();
        let mut at = 0;
        while at < remaining {
            if keys.binary_search(&pins[at].0.0).is_ok() {
                remaining -= 1;
                pins.swap(at, remaining);
            } else {
                at += 1;
            }
        }
    }
    if !same_image || lent.renew_root(name, ROOT_LIFE_NS).key() != Some(base) {
        return Ok(false);
    }
    if remaining != 0 {
        // Bound growth just like the toolchain root. Rebuild from current
        // placement periodically to release obsolete epochs and profiles.
        if raw.len() >= crate::store::roots::TOOLCHAIN_INDEXES_FOLD {
            return Ok(false);
        }
        let added = [lent.index(&pins[..remaining]).map_err(OwnError::OptStore)?];
        let alloc = *lent.alloc();
        let mut indexes = GuardedVec::with_capacity_in(raw.len() + 1, alloc);
        for &id in raw {
            indexes.push(CasKey(ContentId(id)));
        }
        indexes.extend_from_slice(&added);
        let union = IndexedRootUnion { indexes: indexes.as_slice(), added: &added, expected_base: Some(base) };
        lent.root_through_union(name, union, ROOT_LIFE_NS).map_err(OwnError::OptStore)?;
    }
    Ok(true)
}

/// A long-lived guest can outlast either lease. Renewal checks the live clock
/// and pending unsets. Fresh dependencies ride any later commit without
/// forcing a write or copying the manifest's root names.
fn renew_run_roots(
    lent: &crate::store::CommandLent,
    list: &start_list::ListName,
    image: ContentId,
) -> bool {
    use blaze_cas::plain::ROOT_LIFE_NS;
    use crate::store::roots::RootName;

    lent.renew_root(RootName::program(list).as_str(), ROOT_LIFE_NS).is_live()
        && lent.renew_root(RootName::warm_boot_image(&image).as_str(), ROOT_LIFE_NS).is_live()
}

/// Fast pre-`body_ids` probe used by `engine_start.rs` to check whether `Held::Today` + a valid
/// cached `BZEX01` + matching [`WarmImageIdentity`] qualifies for
/// [`blaze_run::warm_reuse::WarmLaunchAction::DirectMmap`] with `skip_body_ids: true`.
///
/// Requires `&PgoKeyBundle` (Rule 30, Rule 54) so start-list lookup can never drift from `run_own`.
/// Returns `Some(closed_crates_digest)` when `body_ids(...)` can be skipped eagerly.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and identity inputs for pre-body-ids warm probe")]
pub(crate) fn probe_direct_mmap_for_start<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    today: &start_list::Today,
    builder: &Builder,
    pgo_keys: &crate::pgo_store::PgoKeyBundle,
    native_library: Option<[u8; 32]>,
    pgo_key: Option<&CasKey>,
    pgo_shape: Option<blaze_ids::ContentId>,
    home_blzpgo_digest: Option<[u8; 32]>,
    external_blzpgo_digest: Option<[u8; 32]>,
    alloc: Alloc<'_>,
) -> Result<Option<[u8; 32]>, OwnError> {
    let Some(held_bytes) = start_list::held(lent, pgo_keys.start_list()).map_err(OwnError::StartList)? else {
        return Ok(None);
    };
    let view = match start_list::read(held_bytes, alloc) {
        Ok(view) => view,
        // The ordinary launch path reports the old version and replaces it on exit.
        Err(start_list::ReadError::Old { .. }) => return Ok(None),
        Err(why) => return Err(OwnError::ReadStartList(why)),
    };
    let start_list::Held::Today(rows) = view.under(&today.certificate) else {
        return Ok(None);
    };
    let today_head = rows.head();
    if today_head.line.form == EntryForm::Comptime {
        return Ok(None);
    }
    let geom = match crate::boot_image::Geometry::for_host() {
        Ok(geom) => geom,
        // The ordinary launch path reports GeometryUnavailable and uses wire placement.
        Err(crate::boot_image::BootImageError::InvalidGeometry { .. }) => return Ok(None),
        Err(why) => return Err(OwnError::BootImage(why)),
    };
    let mut active = *builder;
    active.producer = pgo_keys.producer();
    let machine = opt_machine(builder.isa);
    let img_key = checked_opt_image_key(crate::producers::lto_producer_id(&active).map_err(OwnError::WarmPlan)?, machine.features, crate::boot_image::ImageKey::full(
        &today.certificate,
        today_head,
        held_bytes,
        geom,
        builder.isa,
        native_library,
    ));
    let Some((meta, _)) = load_warm_launch_meta(lent, img_key)? else { return Ok(None) };
    // Ensure the actual `BZEX01` image record is still live in CAS.
    let Some(img_rec) = crate::boot_image::probe_cas(lent, img_key).map_err(OwnError::BootImage)? else {
        return Ok(None);
    };
    let bpg1_rec = match pgo_key {
        Some(key) => crate::pgo_store::load_pgo(lent, key).map_err(OwnError::Pgo)?.map(|(record, _)| record),
        None => None,
    };
    let sota_epoch = load_sota_scan_epoch(lent, pgo_shape)?;
    let current_identity = blaze_run::warm_reuse::WarmImageIdentity {
        target_abi_digest: warm_target_abi_digest(builder.isa, machine.features, geom, native_library),
        pgo_digest: warm_pgo_digest(
            bpg1_rec, home_blzpgo_digest, external_blzpgo_digest,
            pgo_shape.and_then(|shape| lent.root_named(sota_scan_root(shape).as_str())),
        ),
        sota_tier_epoch: sota_epoch.0,
    };
    let decision = decide_today_warm_launch(Some(meta), img_key, img_rec, current_identity);
    Ok((decision == CheckpointDelta::Unchanged).then_some(meta.closed_crates_digest))
}

/// Runs the selected program `picked` in a process of its own under the lazy parent: the
/// program's status. See the module's doc. `builder` is what its records are made for
/// (run_parent.rs `builder_for`: the edition, the profile's overflow checks and panic strategy,
/// the code builder's identity). `front` makes the front end on demand (run_parent.rs
/// `CommandFront`: the names records and the body ids, each made on the first need of it).
/// `lent` is the command's one store (main.rs opens it before the request and commits it after
/// the answer): the program's code entries are found in it and put into it
/// ([`blaze_cli_store_ops::code_store::HomeCodeStore`]), so the next `blaze run` finds what this one made.
/// `today` is the request's certificate and the start list's name (main.rs's
/// `Effect::StartProgram` site): the list is read under it before the start and written under
/// it at exit (the module's doc). `native` is the program's native library when its image holds
/// native code (engine_native.rs `NativeSend`): named in the child's start
/// (`BLAZE_LAUNCH_NATIVE`) and told as the first frame, before today's list and the
/// personality (blaze-launch wire/run.rs `Down::Native`); `None` sends neither.
#[expect(clippy::too_many_arguments, reason = "the own-process run's edge: each argument one input, handle or allocator of it")]
pub(crate) fn run_own<'h, F: Front<Maker = crate::run_parent::VerifiedRunMaker<'h>>>(
    cx: &Cx,
    launch: &Launch<'_>,
    picked: &crate::run_package::Program<'_>,
    program_unit: blaze_id::CrateItemKey,
    mut builder: Builder,
    mut front: F,
    procs: crate::job_texts::Procs<'_>,
    native: Option<crate::engine_native::NativeSend<'_>>,
    lent: &crate::store::CommandLent,
    mut today: start_list::Today,
    pgo_keys: &crate::pgo_store::PgoKeyBundle,
    overrides: OwnOverrides<'_>,
    grants_wire: Option<&str>,
    run_verified_id: blaze_ids::ContentId,
    closed_crates_digest: [u8; 32],
    // The run's closing count, for the profile's `run` line on every run (phases.rs): set once
    // the program's loop ends, whether it ended well or not.
    counted: &mut Option<crate::run_parent::RunTally>,
    // Bounded top-N per-function compilation stats for `blaze run --stats`.
    top_compile: &mut Option<crate::compile_stats::CompileTopStats>,
    heap: &'static blaze_own::Heap,
    frame: &Frame,
) -> Result<u8, OwnError> {
    let package = picked.package;
    let env = launch.env.ok_or_else(|| OwnError::Missing(bstd::io::Missing { capability: "env" }))?;
    let fs = launch.fs;
    let host = launch.host;
    let err = launch.err;
    // 1. The records folder, under the home the command was started with (or the built JIT
    // executable's embedded store home when `HOME` was cleared), and the lazy parent: nothing built.
    // The folder is the launcher's `BLAZE_LAUNCH_STORE` either way (the program's native
    // library is a file there, engine_native.rs).
    let home_root = match overrides.store_home {
        Some(root) => root,
        None => crate::store::HomeRoot::resolve(
            own_var(env, blaze_paths::env_vars::BLAZE_HOME)?,
            own_var(env, "HOME")?,
        )
        .ok_or_else(|| OwnError::Parent(ParentError::NoHome))?,
    };
    let folder = home_root.open_subpath(cx, fs, RECORDS, frame).map_err(|why| OwnError::Parent(ParentError::Home(why)))?;
    let extent_dir = home_root.open_subpath(cx, fs, blaze_paths::home::EXTENTS, frame).map_err(|why| OwnError::Parent(ParentError::Home(why)))?;
    // `open_for_command` already pinned this command's store generation via an on-disk session
    // lease (`lent.set_session_pinned(true)`), so lazy per-segment mapping safely reads ONLY the
    // 1-2 segments holding this run's records without O(store_size) `map_all` upfront (Rule 16).
    // Fleet discovery precedes loading the PGO plan. Its signed members still
    // carry their individual, potentially witness-specialized producer keys.
    let fleet_builder = builder;
    let base_producer = builder.producer;
    let base_start_list = today.name;
    let mut active_pgo_keys = *pgo_keys;
    active_pgo_keys.apply_to(&mut builder, &mut today);
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    BrandedAlloc::scope(alloc, move |brand_alloc| {
        let pre_front_t0 = launch.clock.now().since_start();
        let pre_front_span = cx.span("program_run: pre_front");
        let toolchain = builder.toolchain;
        // Trusted builders compile portable opt features so R2-published `Namespace::PUBLIC` code
        // runs on every machine of the target OS/ISA; developer runs target full host-native features
        // while still checking portable records via the same dependency-aware lookup.
        let machine = opt_machine(builder.isa);
        let mut fleet_stats = FleetJumpStartStats::default();
        let mut fleet_warmed = GuardedVec::new_in(alloc);
        let mut fleet_hydrated = false;
        let missing_profile = match overrides.pgo_key {
            Some(program) if crate::pgo_store::load_pgo(lent, &program).map_err(OwnError::Pgo)?.is_none() => Some(program),
            Some(_) | None => None,
        };
        if let Some(program) = missing_profile {
            let pulled = FLEET_ORIGIN.with(|slot| {
                let origin = slot.borrow();
                let Some(origin) = origin.as_ref() else { return Ok(false); };
                let mut pull = |features| {
                    let key = fleet_snapshot_key(
                        program,
                        builder.isa,
                        features,
                        crate::producers::lto_producer_id(&fleet_builder).map_err(crate::store::ReadVerifiedError::Message)?,
                    );
                    origin.read_verified(cx, launch.clock, key, alloc, |tag, bytes| {
                        if tag != ReservedTag::Drive.tag() {
                            return Err("fleet snapshot has the wrong record tag");
                        }
                        hydrate_fleet_pgo(lent, program, builder.isa, bytes, alloc, &mut fleet_stats, &mut fleet_warmed)
                    })
                };
                let portable = portable_opt_machine(builder.isa).features;
                let exact = pull(machine.features)?;
                if !exact && portable != machine.features {
                    return pull(portable);
                }
                Ok(exact)
            });
            match pulled {
                Ok(true) => fleet_hydrated = true,
                Ok(false) => {}
                // The CLI reports the refusal after clearing the remote status row.
                Err(why) if overrides.is_remote => return Err(OwnError::FleetRead(why)),
                Err(why) => {
                    fleet_stats.rejected_untrusted = fleet_stats.rejected_untrusted.max(1);
                    err.line(cx, format_args!("blaze run fleet PGO: {why} ({fleet_stats})")).map_err(OwnError::Out)?;
                    return Err(OwnError::FleetRead(why));
                }
            }
        }
        // Only derive/apply witness specialization keys via `PgoKeyBundle` when fleet jump-start
        // hydrated a fresh PGO record or the pre-derived `PgoKeyBundle` has active specializations.
        // Empty plans keep `(builder.producer, today.name)` 100% unmutated by construction.
        if let Some(key) = overrides.pgo_key.filter(|_| fleet_hydrated || active_pgo_keys.has_specializations()) {
            let (derived, plan) = crate::pgo_store::PgoKeyBundle::derive_for_store(
                lent,
                base_producer,
                base_start_list,
                Some(&key),
                alloc,
            )
            .map_err(OwnError::Pgo)?;
            active_pgo_keys = derived;
            active_pgo_keys.apply_to(&mut builder, &mut today);
            if active_pgo_keys.has_specializations() {
                front.set_witness_specializations(builder, plan.selected());
            }
        }
        let producer_id = crate::producers::lto_producer_id(&builder).map_err(OwnError::WarmPlan)?;
        let image_key = |key| checked_opt_image_key(producer_id, machine.features, key);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let mut front = TierUpFront::new(front, lent, builder.isa, machine, producer_id, alloc);
        front.live = launch.live;
        let mut codes = HomeCodeStore::new(lent);
        // THE SEAM LINE: how the records reach the program (run_bytes.rs `Delivery`; `Inline` sends
        // them over descriptor 3 and files none).
        let mut lazy = Lazy::new(cx, front, Chosen::of(Delivery::Inline, RecordsDir { cx, dir: &folder }, alloc), &mut codes, builder, alloc);
        let store = home_root.format_subpath(RECORDS, frame);
        // 2. Prefer today's exact descriptor. Only consult the previous generation on a miss.
        let held = start_list::held(lent, &today.name).map_err(OwnError::StartList)?;
        let hint_ptr = || overrides.pgo_shape.map(|shape| {
            LaunchHint::pointer(shape, &closed_crates_digest, crate::producers::semantic_producer(&builder))
        });
        let previous = if let Some(ptr) = hint_ptr().filter(|_| held.is_none()) {
            LaunchHint::load(lent, ptr)?
        } else {
            None
        };
        let candidate = match previous {
            Some(hint) => start_list::held(lent, &hint.name).map_err(OwnError::StartList)?,
            None => held,
        };
        let mut inherited = None;
        // What the list was, for the profile's start-list line (an older form is said there too).
        let mut listed = run_parent::ListHeld::None;
        let mut wire_memo = None;
        let list = match candidate.map(|bytes| start_list::read(bytes, alloc)) {
            None => None,
            Some(Ok(view)) if previous.is_some() => match view.under(&today.certificate) {
                other @ start_list::Held::Other(_) => Some(other),
                start_list::Held::Today(_) => None,
            },
            Some(Ok(view)) => {
                wire_memo = Some(view);
                Some(view.under(&today.certificate))
            }
            Some(Err(why)) => {
                listed = run_parent::ListHeld::Unread(why);
                run_parent::Resolve::watch(&lazy).see(blaze_screen::Step::Says);
                err.line(cx, format_args!("blaze run: {why}; the program starts without it, and this run's list replaces it at exit")).map_err(OwnError::Out)?;
                None
            }
        };
        let mut needs = Needs::new(alloc);
        let mut ahead = wire_out(alloc);
        let mut placed = with alloc = alloc { Scratch::new() };
        let boot_geom = match crate::boot_image::Geometry::for_host() {
            Ok(geom) => Some(geom),
            Err(why @ crate::boot_image::BootImageError::InvalidGeometry { .. }) => {
                err.line(cx, format_args!("blaze run: {why}, using wire placement")).map_err(OwnError::Out)?;
                None
            }
            Err(why) => return Err(OwnError::BootImage(why)),
        };
        let mut boot_image_record: Option<CasKey> = None;
        let mut boot_image = BootImageOutcome::Miss;
        let mut boot_miss = Some(if boot_geom.is_none() {
            BootImageMissReason::GeometryUnavailable
        } else if matches!(listed, run_parent::ListHeld::Unread(_)) {
            BootImageMissReason::UnreadableStartList
        } else if candidate.is_some() {
            BootImageMissReason::CertificateChanged
        } else {
            BootImageMissReason::NoStartList
        });
        let mut boot_build = BootImageBuild::default();
        let mut boot_publish = BootImagePublishOutcome::Skipped;
        let mut refreshed_meta = false;
        let mut boot_image_keys = GuardedVec::new_in(alloc);
        let save_image = |key, bytes: &[u8]| -> Result<crate::boot_image::ImageKeys, crate::boot_image::BootImageError> {
            let image = blaze_launch_rt::bzex::ImageRecord::new(bytes);
            let record = CasKey(ContentId(image.extent().id.0));
            crate::boot_image::materialize_record(cx, &extent_dir, record, image.bytes())?;
            crate::boot_image::save_record(lent, key, image)
        };
        let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
            t.drop_with(brand_alloc);
        });
        for binding in fleet_warmed.iter() {
            tier_table.bind_opt(brand_alloc, binding.ptr, binding.rec);
        }
        let mut pre_opt_cas_keys = Covariant::new(CapVec::new(), alloc);
        let shared = heap.shared();
        let startup_avail_cores = host.cores().get().min(bstd::int::idx(cx.workers()));
        let startup_jit_config =
            JitConfig::for_cores(startup_avail_cores, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
        let spec_limit = startup_jit_config.max_speculative_queued;
        // Load persisted cross-run `BPG1` PGO hot-set weights (if present) directly into
        // `tier_table`; refuse corrupt `BPG1` records explicitly (Rule 3).
        let existing_pgo_rec = load_pgo_weights_into_table(
            lent,
            overrides.pgo_key.as_ref(),
            &mut tier_table,
            brand_alloc,
            alloc,
        )?;
        // Merge the home and optional external profile by maximum symbol weight.
        let portable_error = |why| OwnError::Pgo(crate::pgo_store::PgoStoreError::Portable(
            crate::pgo_store::portable_pgo_error_label(why),
        ));
        let existing_home_blzpgo = match overrides.pgo_shape {
            Some(shape) => crate::pgo_store::load_home_blzpgo(cx, fs, home_root, shape, frame).map_err(OwnError::Pgo)?,
            None => None,
        };
        let home_bytes = existing_home_blzpgo.as_ref().map(|bytes| bytes.as_slice());
        let home_blzpgo_digest = if let Some(bytes) = home_bytes {
            let profile = blaze_lir::portable_pgo::decode_blzpgo(bytes).map_err(portable_error)?;
            // Verified rows are sorted by (body digest, CFG, source). Sum
            // adjacent buckets directly without ranking or projecting edges.
            let weights = blaze_lir::portable_pgo::SourceBucketWeights::DEFAULT;
            let mut rows = profile.bodies().peekable();
            while let Some(first) = rows.next() {
                let sym = first.key.item_body_digest;
                let mut weight = first.count.saturating_mul(weights.weight_for(first.source));
                while let Some(row) = rows.next_if(|row| row.key.item_body_digest == sym) {
                    weight = weight.saturating_add(row.count.saturating_mul(weights.weight_for(row.source)));
                }
                if weight >= crate::pgo_store::PGO_WARMUP_MIN_WEIGHT && weight > tier_table.pgo_weight(&sym) {
                    tier_table.set_pgo_weight(brand_alloc, sym, weight);
                }
            }
            Some(profile.digest())
        } else {
            None
        };
        if let Some(bytes) = overrides.external_blzpgo {
            let entries = crate::pgo_store::project_blzpgo_body_weights(
                bytes, blaze_lir::portable_pgo::SourceBucketWeights::DEFAULT, alloc,
            ).map_err(portable_error)?;
            for &(sym, weight) in entries.iter() {
                if weight > tier_table.pgo_weight(&sym) {
                    tier_table.set_pgo_weight(brand_alloc, sym, weight);
                }
            }
        }
        let sota_epoch = load_sota_scan_epoch(lent, overrides.pgo_shape)?;
        let sota_root = overrides.pgo_shape.and_then(|shape| lent.root_named(sota_scan_root(shape).as_str()));
        let active_pgo_digest = warm_pgo_digest(
            existing_pgo_rec,
            home_blzpgo_digest,
            overrides.external_blzpgo_digest,
            sota_root,
        );
        let mut startup_spec_jobs = Covariant::new(CapVec::new(), alloc);
        let mut startup_ready_cached = Covariant::new(CapVec::new(), alloc);
        let native_library = native.map(|send| send.library.0);
        let mut today_warm_key: Option<crate::boot_image::ImageKey> = None;
        let warm_identity = |geom| WarmImageIdentity {
            target_abi_digest: warm_target_abi_digest(builder.isa, machine.features, geom, native_library),
            pgo_digest: active_pgo_digest,
            sota_tier_epoch: sota_epoch.0,
        };
        let head = match list {
            Some(start_list::Held::Today(rows)) => {
                listed = run_parent::ListHeld::Today;
                let today_head = rows.head();
                // Only a verified, attached image suppresses wire placement.
                if let Some((geom, held_bytes)) = boot_geom.zip(held).filter(|_| today_head.line.form != EntryForm::Comptime) {
                    let img_key = image_key(crate::boot_image::ImageKey::full(
                        &today.certificate,
                        today_head,
                        held_bytes,
                        geom,
                        builder.isa,
                        native_library,
                    ));
                    let current_identity = warm_identity(geom);
                    let save_meta = |record: CasKey, first_omission| save_warm_launch_meta(lent, img_key, WarmLaunchMeta {
                        first_omission,
                        overlay: BootOverlay::default(),
                        manifest: img_key.0.0,
                        image: record.0.0,
                        identity: current_identity,
                        closed_crates_digest,
                    });
                    with alloc = alloc {
                        placed.extend_from_iter(rows.groups());
                    }
                    let extent = crate::boot_image::find_and_materialize(cx, &extent_dir, lent, img_key)
                        .map_err(OwnError::BootImage)?;
                    let extent = match extent {
                        Ok(extent) => {
                            boot_miss = None;
                            Some(extent)
                        }
                        Err(reason) => {
                            boot_miss = Some(reason);
                            None
                        }
                    };
                    let loaded = match extent.as_ref() {
                        Some((keys, _)) => load_warm_launch_meta(lent, img_key)?
                            .filter(|(m, _)| m.image == keys.record.0.0 && m.closed_crates_digest == closed_crates_digest),
                        None => None,
                    };
                    let existing = mapped_image(
                        extent.as_ref(), today_head.line.symbol.0, geom, false, loaded.map(|(m, _)| m.image),
                    )?;
                    let (checkpoint, mut meta_keys) = match loaded {
                        Some((meta, keys)) => (Some(meta), Some(keys)),
                        None => (None, None),
                    };
                    // Hydration can restore exactly the previous PGO digest while adding
                    // optimized code. Its epoch is advanced only at exit.
                    boot_build.first_omission = checkpoint.and_then(|meta| meta.first_omission);
                    let checkpoint = checkpoint.filter(|_| fleet_warmed.is_empty());
                    let mut probes = Covariant::new(CapVec::new(), alloc);
                    let mut previous = GuardedVec::new_in(alloc);
                    let mut base_keys = ByHash::new_in(alloc);
                    let direct = checkpoint.filter(|meta| {
                        existing.as_ref().map_or(false, |(keys, _)| {
                            decide_today_warm_launch(Some(*meta), img_key, keys.record, current_identity)
                                == CheckpointDelta::Unchanged
                        })
                    });
                    if direct.is_none() {
                        // Tier policy changed or is unknown. Every baseline slot is a
                        // candidate for a fresh optimized record, including cold slots.
                        for group in placed.iter() {
                            let row = group.code();
                            let symbol_digest = row.symbol.0;
                            let code_key = row.key.0.0;
                            if base_keys.insert(symbol_digest, row).is_none() {
                                with alloc = alloc {
                                    probes.push(CurrentSlotSpec { symbol_digest, code_key, desired_tier: PlacedTier::Sota });
                                }
                                if checkpoint.is_some() {
                                    previous.push(PlacedSlotRecord { symbol_digest, code_key, tier: PlacedTier::Fast, sota_scanned: false });
                                }
                            }
                        }
                    }
                    if direct.is_none() && plan_opt_probes(
                        checkpoint.map(|m| PrevWarmImage { identity: m.identity, slots: previous.as_slice() }),
                        CertMatch::Today,
                        &mut probes,
                        current_identity,
                        brand_alloc,
                    )? {
                        let mut pre_opt: ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
                        let mut val_scratch = Covariant::new(CapVec::new(), alloc);
                        let scan_complete = resolve_image_opt_override(
                            &mut lazy, probes.iter().map(|p| p.symbol_digest),
                            &mut base_keys, None,
                            ImageOptScan {
                                frame, scratch: &mut val_scratch, roots: &mut pre_opt_cas_keys, overrides: &mut pre_opt,
                            },
                        ).map_err(OwnError::Parent)?;
                        let opt_changed = match existing.as_ref() {
                            Some((_, view)) => !image_matches_opt(view, &pre_opt, alloc, |row| {
                                crate::run_bytes::admitted_functions(row, lazy.image_sources(), alloc)
                            })?,
                            None => true,
                        };
                        let unchanged = scan_complete && !opt_changed;
                        if scan_complete && opt_changed && !placed.is_empty() {
                            let (img_front, img_store) = lazy.image_sources();
                            let opt_arg = (!pre_opt.is_empty()).then_some(&pre_opt);
                            // The image key fixes the baseline, machine and producer.
                            // A different slot's promotion must not restart lowering
                            // on every previously completed non-tierable slot.
                            let mut settled = ByHash::new_in(alloc);
                            if let Some((_, view)) = existing.as_ref() {
                                for i in 0..view.slot_count() {
                                    let slot = view.slot(i);
                                    if slot.flags & SLOT_FLAG_NO_TIERUP != 0 {
                                        settled.insert(slot.symbol, ());
                                    }
                                }
                            }
                            let mut img_buf = with alloc = alloc { Scratch::new() };
                            boot_miss.get_or_insert(BootImageMissReason::OptChanged);
                            boot_build = crate::boot_image::build_from_today_groups_with_opt(
                                today_head,
                                placed.as_slice(),
                                img_front,
                                img_store,
                                opt_arg,
                                (!settled.is_empty()).then_some(&settled),
                                geom,
                                false,
                                alloc,
                                &mut img_buf,
                            ).map_err(OwnError::BootImage)?;
                            if boot_build.built {
                                let view = rebuilt_image(
                                    img_buf.as_slice(), today_head.line.symbol.0, geom,
                                    "rebuilt image disagrees with today's entry or geometry",
                                )?;
                                boot_image = attach_image(
                                    &view, &mut boot_build, &mut placed, &mut needs, &mut tier_table, brand_alloc, alloc,
                                )?;
                                let keys = save_image(img_key, img_buf.as_slice()).map_err(OwnError::BootImage)?;
                                lazy.note_boot_image_loaded(placed.as_slice());
                                boot_image_keys.extend_from_slice(&img_key.rooted(keys.all()));
                                let (mp, mr) = save_meta(keys.record, boot_build.first_omission)?;
                                boot_image_keys.extend_from_slice(&img_key.rooted([mp, mr]));
                                boot_publish = BootImagePublishOutcome::Published;
                                today_warm_key = Some(img_key);
                                boot_image_record = Some(keys.record);
                            } else {
                                boot_publish = BootImagePublishOutcome::Declined;
                                boot_miss = boot_build.first_omission;
                            }
                        } else if let Some((keys, _)) = existing.as_ref().filter(|_| unchanged) {
                            // Scanned SOTA CAS and confirmed existing image matches this epoch:
                            // persist `WarmLaunchMeta` so future unchanged reruns take `DirectMmap`
                            // with zero SOTA CAS rescan even when `opt_slot_count == 0`.
                            meta_keys = Some(save_meta(keys.record, boot_build.first_omission)?);
                            refreshed_meta = true;
                        } else if !scan_complete {
                            boot_miss = Some(BootImageMissReason::IncompleteOptScan);
                        } else {
                            boot_miss = Some(BootImageMissReason::EmptyGroups);
                        }
                    }
                    // A failed scan or declined replacement cannot certify the old opt targets.
                    let usable = boot_image == BootImageOutcome::Miss && boot_miss.is_none();
                    if let Some((keys, view)) = existing.filter(|_| usable) {
                        boot_image = attach_image(
                            &view, &mut boot_build, &mut placed, &mut needs, &mut tier_table, brand_alloc, alloc,
                        )?;
                        lazy.note_boot_image_loaded(placed.as_slice());
                        boot_image_keys.extend_from_slice(&img_key.rooted(keys.all()));
                        // Root replacement must retain the exact checkpoint we verified, even
                        // when unchanged reuse skipped publication or a refresh failed.
                        if let Some((ptr, rec)) = meta_keys {
                            boot_image_keys.extend_from_slice(&img_key.rooted([ptr, rec]));
                        }
                        // Only this full Today attachment can replace proactive
                        // discovery. A completed rescan already folded all opts.
                        tier_table.overlay = Some(direct.map_or_else(BootOverlay::default, |m| m.overlay));
                        today_warm_key = Some(img_key);
                        boot_image_record = Some(keys.record);
                    }
                }
                if matches!(boot_image, BootImageOutcome::Reused | BootImageOutcome::Rebuilt) {
                    if let Some(send) = native {
                        needs.tell_native_lazy(send.library, send.words, &mut ahead).map_err(OwnError::Parent)?;
                    }
                    today_head
                } else {
                    placed.clear();
                    // Image attachment already seeds this memo via note_preloaded.
                    // Only wire placement needs a separate walk before resolution.
                    if let Some(view) = wire_memo {
                        for (key, record) in view.content_record_ids() {
                            lazy.seed_key_record(key, record);
                        }
                    }
                    if let Some(send) = native {
                        needs.tell_native(send.library, send.words, &mut ahead).map_err(OwnError::Parent)?;
                    }
                    run_parent::ahead_of(Some(rows), &mut lazy, &mut needs, &mut placed, &mut ahead).map_err(OwnError::Parent)?
                }
            }
        // Only the closed proof permits unconditional placement across certificates.
        // Resolve the entry and indexed hot frontier against today's walk.
        Some(start_list::Held::Other(symbols)) => {
            listed = run_parent::ListHeld::Other;
            lazy.make_by(run_parent::Codes::Pooled);
            let closed = if let Some(hint) = previous {
                let mut cache = crate::test_cache::VerifiedCache::new(heap.alloc());
                cache.load_split(lent, hint.verified, *today.certificate.bytes(), closed_crates_digest)
                    .map_err(|why| OwnError::Parent(ParentError::VerifiedCache(why)))?;
                let closed = cache.closed_contents(alloc);
                inherited = Some(cache);
                closed
            } else {
                lazy.verified_closed_contents(alloc)
            };
            let mut hit_head = None;
            if let Some(geom) = boot_geom {
                let closed_groups = if closed.is_empty() {
                    with alloc = alloc { Scratch::new() }
                } else {
                    crate::boot_image::filter_standing_groups(symbols.closed_groups(&closed), alloc)
                };
                let fresh_head = lazy.head().map_err(OwnError::Parent)?;
                if fresh_head.line.form != EntryForm::Comptime {
                    // The closed image was built under the same dependency digest.
                    // Attach it before considering any workspace overlay or CAS probe.
                    if !closed_groups.is_empty() {
                        let closed_key = image_key(crate::boot_image::ImageKey::closed_prefix(
                            closed_crates_digest,
                            fresh_head,
                            closed_groups.as_slice(),
                            geom,
                            builder.isa,
                            native_library,
                        ));
                        let extent = crate::boot_image::find_and_materialize(cx, &extent_dir, lent, closed_key)
                            .map_err(OwnError::BootImage)?;
                        let extent = match extent {
                            Ok(extent) => Some(extent),
                            Err(reason) => {
                                boot_miss = Some(reason);
                                None
                            }
                        };
                        if let Some((keys, view)) = mapped_image(extent.as_ref(), fresh_head.line.symbol.0, geom, true, None)? {
                            with alloc = alloc {
                                placed.extend_from_slice(closed_groups.as_slice());
                            }
                            boot_image = attach_image(
                                &view, &mut boot_build, &mut placed, &mut needs, &mut tier_table, brand_alloc, alloc,
                            )?;
                            lazy.note_boot_image_loaded(placed.as_slice());
                            boot_image_keys.extend_from_slice(&closed_key.rooted(keys.all()));
                            boot_image_record = Some(keys.record);
                            hit_head = Some(fresh_head);
                        }
                    }
                    if hit_head.is_none() {
                        let index = slot_index(lent, previous.map_or(today.name, |hint| hint.name))?;
                        let mut frontier = GuardedVec::new_in(alloc);
                        frontier.push(WireSymbol(fresh_head.line.symbol.0));
                        if let Some(index) = index {
                            let mut hot = GuardedVec::new_in(alloc);
                            tier_table.for_each(&mut |sym, weight| {
                                if weight >= crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD
                                    && sym != fresh_head.line.symbol.0
                                {
                                    if let Some((slot, _)) = index.lookup(&sym) {
                                        hot.push((core::cmp::Reverse(weight), slot, sym));
                                    }
                                }
                            });
                            hot.sort_unstable();
                            frontier.extend(hot.iter().take(spec_limit).map(|&(_, _, sym)| WireSymbol(sym)));
                        }
                        let mut closed_placed = GuardedVec::with_capacity_in(closed_groups.len(), alloc);
                        let mut closed_statics = GuardedVec::new_in(alloc);
                        for g in closed_groups.iter() {
                            closed_placed.push((g.code().symbol.0, crate::run_ids::Runnable::listed(g), g.code().key));
                            for d in g.view().data() {
                                closed_statics.push(d.symbol.0);
                            }
                        }
                        let mut unchanged_ws = lazy.collect_unchanged_workspace_groups(
                            frontier.as_slice(),
                            closed_placed.as_slice(),
                            closed_statics.as_slice(),
                            alloc,
                        ).map_err(OwnError::Parent)?;

                        'overlay: {
                            if unchanged_ws.is_empty() {
                                break 'overlay;
                            }
                            // Build a combined opt-first `BZEX01` slab containing closed groups +
                            // unchanged workspace overlay groups; edited functions stay stubbed.
                            let mut combined_owned = GuardedVec::with_capacity_in(closed_groups.len() + unchanged_ws.len(), alloc);
                            let mut overlay_hash = Hasher::new("blaze-cli warm boot overlay key 2");
                            for g in closed_groups.iter() {
                                let v = g.view();
                                let mut data = Covariant::new(CapVec::new(), alloc);
                                with alloc = alloc { data.extend_from_iter(v.data()); }
                                let mut named = Covariant::new(CapVec::new(), alloc);
                                with alloc = alloc { named.extend_from_iter(v.named()); }
                                let mut values = Covariant::new(CapVec::new(), alloc);
                                for chunk in v.values() {
                                    with alloc = alloc { values.extend_from_slice(chunk); }
                                }
                                let code = g.code();
                                combined_owned.push(crate::run_parent::OwnedGroup { data, named, values, code });
                            }
                            for group in combined_owned.iter().chain(unchanged_ws.iter().map(|(group, _)| group)) {
                                let code = group.code;
                                overlay_hash.part(&code.symbol.0).part(&code.key.0.0).part(&code.record.0);
                                overlay_hash.part(&u64::try_from(group.data.len()).unwrap_or(u64::MAX).to_le_bytes());
                                for datum in group.data.iter() {
                                    overlay_hash.part(&datum.symbol.0).part(&datum.record.0);
                                }
                                overlay_hash.part(&u64::try_from(group.named.len()).unwrap_or(u64::MAX).to_le_bytes());
                                for name in group.named.iter() {
                                    overlay_hash.part(&name.0);
                                }
                                overlay_hash.part(group.values.as_slice());
                            }
                            let overlay_tag = overlay_hash.finish();
                            let overlay_key = image_key(crate::boot_image::ImageKey::full(
                                &today.certificate,
                                fresh_head,
                                &overlay_tag.0,
                                geom,
                                builder.isa,
                                native_library,
                            ));
                            let mut base_keys =
                                ByHash::with_capacity_in(combined_owned.len() + unchanged_ws.len(), alloc);
                            for code in combined_owned.iter().map(|og| og.code)
                                .chain(unchanged_ws.iter().map(|(og, _)| og.code))
                            {
                                base_keys.insert(code.symbol.0, code);
                            }
                            let mut pre_opt: ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
                            let mut val_scratch = Covariant::new(CapVec::new(), alloc);
                            // Only the verified overlay can supply code. Project the index
                            // onto that frontier to schedule changed and hot overrides.
                            let identity = warm_identity(geom);
                            let mut probes = Covariant::new(CapVec::new(), alloc);
                            let mut previous = GuardedVec::new_in(alloc);
                            for symbol in frontier.iter() {
                                let Some(row) = base_keys.get(&symbol.0) else { continue };
                                let code_key = row.key.0.0;
                                let hot = tier_table.pgo_weight(&symbol.0) >= crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD;
                                with alloc = alloc {
                                    probes.push(CurrentSlotSpec {
                                        symbol_digest: symbol.0,
                                        code_key,
                                        desired_tier: if hot { PlacedTier::Sota } else { PlacedTier::Fast },
                                    });
                                }
                                if let Some(row) = index.and_then(|idx| idx.baseline(symbol.0)) {
                                    previous.push(row);
                                }
                            }
                            plan_opt_probes(
                                index.map(|_| PrevWarmImage { identity, slots: previous.as_slice() }),
                                CertMatch::Other,
                                &mut probes,
                                identity,
                                brand_alloc,
                            )?;
                            // The overlay is never a scan checkpoint and has no opt signature.
                            let complete = resolve_image_opt_override(
                                &mut lazy, probes.iter().map(|p| p.symbol_digest),
                                &mut base_keys, None,
                                ImageOptScan {
                                    frame, scratch: &mut val_scratch, roots: &mut pre_opt_cas_keys, overrides: &mut pre_opt,
                                },
                            ).map_err(OwnError::Parent)?;
                            if !complete {
                                boot_miss = Some(BootImageMissReason::IncompleteOptScan);
                                boot_publish = BootImagePublishOutcome::Declined;
                                break 'overlay;
                            }
                            let opt_arg = (!pre_opt.is_empty()).then_some(&pre_opt);
                            let (img_front, img_store) = lazy.image_sources();
                            let mut img_buf = with alloc = alloc { Scratch::new() };
                            let mut combined_groups = GuardedVec::with_capacity_in(combined_owned.len() + unchanged_ws.len(), alloc);
                            for og in combined_owned.iter() {
                                combined_groups.push(og.as_group());
                            }
                            for (og, _) in unchanged_ws.iter() {
                                combined_groups.push(og.as_group());
                            }
                            boot_build = crate::boot_image::build_from_groups_with_opt(
                                fresh_head,
                                combined_groups.iter().copied(),
                                img_front,
                                img_store,
                                opt_arg,
                                None,
                                geom,
                                true,
                                alloc,
                                &mut img_buf,
                            ).map_err(OwnError::BootImage)?;
                            if boot_build.built {
                                boot_image = BootImageOutcome::Rebuilt;
                                boot_publish = BootImagePublishOutcome::Published;
                                let view = rebuilt_image(
                                    img_buf.as_slice(), fresh_head.line.symbol.0, geom,
                                    "overlay disagrees with today's entry or geometry",
                                )?;
                                record_loaded_slot_flags(&view, &mut tier_table, brand_alloc);
                                let bound = view.bound_symbols(alloc);
                                needs.load_boot_image_groups(
                                    &view,
                                    combined_groups.iter().copied().filter(|g| bound.contains_key(&g.code.symbol.0)),
                                ).map_err(OwnError::Parent)?;
                                let keys = save_image(overlay_key, img_buf.as_slice()).map_err(OwnError::BootImage)?;
                                drop(combined_groups);
                                let mut kept = 0;
                                for read in 0..unchanged_ws.len() {
                                    if bound.contains_key(&unchanged_ws[read].0.code.symbol.0) {
                                        unchanged_ws.swap(kept, read);
                                        kept += 1;
                                    }
                                }
                                unchanged_ws.truncate(kept);
                                with alloc = alloc {
                                    placed.extend_from_iter(closed_groups.iter().copied().filter(|g| bound.contains_key(&g.code().symbol.0)));
                                }
                                lazy.note_boot_image_loaded(placed.as_slice());
                                lazy.note_boot_image_overlay_loaded(unchanged_ws.as_slice());
                                boot_image_keys.extend_from_slice(&overlay_key.rooted(keys.all()));
                                boot_image_record = Some(keys.record);
                                hit_head = Some(fresh_head);
                            }
                        }
                    }
                }
            }
            match hit_head {
                Some(h) => {
                    if let Some(send) = native {
                        needs.tell_native_lazy(send.library, send.words, &mut ahead).map_err(OwnError::Parent)?;
                    }
                    h
                }
                None => {
                    if let Some(send) = native {
                        needs.tell_native(send.library, send.words, &mut ahead).map_err(OwnError::Parent)?;
                    }
                    run_parent::ahead_of_closed(symbols, &closed, &mut lazy, &mut needs, &mut placed, &mut ahead)
                        .map_err(OwnError::Parent)?
                }
            }
        }
        None => {
            if let Some(send) = native {
                needs.tell_native(send.library, send.words, &mut ahead).map_err(OwnError::Parent)?;
            }
            run_parent::ahead_of(None, &mut lazy, &mut needs, &mut placed, &mut ahead).map_err(OwnError::Parent)?
        }
    };
    let mut wave = if head.line.form == EntryForm::Comptime {
        None
    } else {
        ReachableWave::for_run(boot_image == BootImageOutcome::Reused, alloc)
    };
    let demand_hint = overrides.pgo_shape.map(|shape| DemandHint::target(shape, builder.isa));
    if let Some(frontier) = wave.as_mut() {
        if let Some(symbols) = demand_hint.and_then(|hint| hint.load(lent)) {
            needs.replay = Some(run_parent::DemandReplay::new(symbols, alloc));
        }
        lazy.make_by(run_parent::Codes::Pooled);
        lazy.head().map_err(OwnError::Parent)?;
        let start = lazy.start().ok_or_else(|| OwnError::Parent(ParentError::NothingAsked))?;
        let roots = ReachableRoots::new(start);
        lazy.prewarm_pgo_frontier(
            None, placed.as_slice(), Some(&roots), 1, shared,
            &mut startup_spec_jobs, &mut startup_ready_cached,
        );
        if let Some(main) = roots.0 {
            if needs.is_settled(&WireSymbol(main)) && lazy.has_function_row(CodeSymbol(main)) {
                frontier.ready(main, 0);
            }
        }
        for &(sym, _weight) in startup_ready_cached.iter() {
            frontier.ready(sym, 0);
            let _ = needs
                .publish_unsolicited(SpeculatedSym(WireSymbol(sym)), &mut lazy, &mut ahead)
                .map_err(OwnError::Parent)?;
        }
    }
    if head.line.form == EntryForm::Comptime {
        boot_image = BootImageOutcome::Disabled;
        boot_miss = Some(BootImageMissReason::Comptime);
    }
    // Wire substitution and mmap placement must suppress the same proactive jobs.
    let startup_front = lazy.image_sources().0;
    startup_front.has_personality.set(head.personality.is_some());
    for &sym in startup_front.loaded_opt_symbols.borrow().keys() {
        tier_table.mark_loaded_opt(brand_alloc, sym);
    }
    let wire_preloaded = startup_front.loaded_opt_count();
    let opt_preloaded = u32::try_from(tier_table.loaded_opt_len()).unwrap_or(u32::MAX);
    let line = head.line;
    let entry = blaze_own::text::format(frame, core::format_args!("{line}"));
    // 3. Resolve the binary and start it from the same decision. A grant wire only
    // takes effect at process startup, including a remote checkout's empty grant set.
    let route = launch_route(line.form, cx.is_simulated(), grants_wire, overrides.launcher.is_some());
    let exe = if route != LaunchRoute::InProcess && overrides.launcher.is_none() {
        Some(host.exe().map_err(OwnError::Missing)?)
    } else {
        None
    };
    let default_launcher = match exe.as_deref() {
        Some(exe) => Some(launcher_beside(exe, frame)?),
        None => None,
    };
    let launcher_path: &str = match (overrides.launcher, default_launcher.as_ref()) {
        (Some(path), _) => path,
        (None, Some(path)) => path.as_str(),
        (None, None) => "",
    };
    // 4. Its environment: the command's own, then the run mode's, then `__BLAZE_GRANTS`.
    let mut granted = [0u8; MOST_BYTES];
    // The environment guard must drop before the strings its entries borrow.
    let boot_image_path;
    let boot_image_digest;
    let telem_path;
    let mut vars = GuardedVec::new_in(Alloc::of(frame));
    start_env(env.each(), store.as_str(), entry.as_str(), line.form, launch.grants, &mut granted, frame, &mut vars)?;
    apply_blaze_grants(&mut vars, grants_wire);
    // Compiler-enforced capability sandbox (`blaze-cap`): encode canonical `BLZCAP01` `.blzcap`
    // manifest (monotonically attenuated against any inherited `BLAZE_CAP_MANIFEST`), plus Tier-2
    // OS Seatbelt/Landlock confinement when native C FFI is linked (`native.is_some()`).
    let inherited_cap_manifest = own_var(env, crate::cap_sandbox::BLAZE_CAP_MANIFEST_VAR)?;
    let cap_run_kind = if overrides.is_remote {
        crate::cap_sandbox::CapRunKind::RemoteRun
    } else if let Some(ws_root) = overrides.workspace_root {
        crate::cap_sandbox::CapRunKind::LocalWorkspace { workspace_root: ws_root }
    } else {
        crate::cap_sandbox::CapRunKind::RemoteRun
    };
    let cap_paths = crate::cap_sandbox::materialize_cap_launch_paths(
        cx,
        fs,
        &folder,
        store.as_str(),
        inherited_cap_manifest,
        cap_run_kind,
        launch.cap_flags,
        native.is_some(),
        frame,
    )
    .map_err(|err| {
        let mut msg = blaze_own::fixed::FixedString::<256>::new();
        let _ = blaze_text::Writes::show(&mut msg, &err);
        OwnError::CapSandbox(msg)
    })?;
    crate::cap_sandbox::apply_cap_env(&mut vars, cap_paths);
    // `launch_env` left out any `BLAZE_LAUNCH_NATIVE` / `BLAZE_LAUNCH_IMAGE` of the command's own.
    if let Some(send) = native {
        vars.push(("BLAZE_LAUNCH_NATIVE", send.hex));
    }
    boot_image_path = if let Some(record) = boot_image_record {
        let name_buf = crate::boot_image::record_file_name(record);
        let name = core::str::from_utf8(&name_buf).map_err(|_| OwnError::WarmPlan("boot image filename is not UTF-8"))?;
        let rel = blaze_own::text::format(frame, core::format_args!("{}/{name}", blaze_paths::home::EXTENTS));
        Some(home_root.format_subpath(rel.as_str(), frame))
    } else {
        None
    };
    boot_image_digest = boot_image_record.map(|record| {
        blaze_own::text::format(frame, core::format_args!("{}", blaze_hex::Hex(&record.0.0)))
    });
    if let (Some(path), Some(digest)) = (boot_image_path.as_ref(), boot_image_digest.as_ref()) {
        vars.push((blaze_launch::WARM_BOOT_IMAGE_ENV, path.as_str()));
        vars.push((blaze_launch::WARM_BOOT_IMAGE_DIGEST_ENV, digest.as_str()));
    }
    // A telemetry ring needs write access to the user's home. Do not create it
    // or publish a viewer path for a sandboxed child.
    let run_stem = if route != LaunchRoute::WithGrants
        && line.form != EntryForm::Comptime
        && own_var(env, "BLAZE_NO_TELEMETRY")?.is_none()
    {
        let cert = today.certificate.prefix();
        Some(blaze_own::text::format(
            frame,
            core::format_args!(
                "{}-{}",
                package,
                blaze_hex::Hex(&cert[..4]),
            ),
        ))
    } else {
        None
    };
    telem_path = run_stem.as_ref().map(|stem| {
        let rel = blaze_own::text::format(frame, core::format_args!("{}/{}.telem", blaze_paths::home::RUN, stem.as_str()));
        home_root.format_subpath(rel.as_str(), frame)
    });
    // The run viewer's folder, with telemetry on: one it cannot open is counted (TelemetryFiles).
    let mut files = run_stem.as_ref().map(|_| run_parent::TelemetryFiles::NONE);
    let runs_dir = match files.as_mut() {
        None => None,
        Some(files) => match home_root.open_subpath(cx, fs, blaze_paths::home::RUN, frame) {
            Ok(dir) => Some(dir),
            Err(_) => {
                files.folder_unopened = true;
                None
            }
        },
    };
    if let (Some(dir), Some(stem), Some(files)) = (runs_dir.as_ref(), run_stem.as_ref(), files.as_mut()) {
        let reason = match listed {
            run_parent::ListHeld::Today => "Certificate cache hit (start list pre-placed)",
            run_parent::ListHeld::Other => "Certificate changed (source or dependency edit invalidated start list)",
            run_parent::ListHeld::None => "Cold first build (no prior start list for this target)",
            run_parent::ListHeld::Unread(_) => "Prior start list unreadable (rebuilding fresh list)",
        };
        let body = blaze_own::text::format(
            frame,
            core::format_args!(
                "{{\"id\":\"{}\",\"package\":\"{}\",\"command\":\"blaze run\",\"status\":\"running\",\"exit_code\":null,\"errors\":0,\"warnings\":0,\"reached\":{},\"found\":{},\"made\":0,\"placed\":{},\"resolved\":0,\"frontend_built\":\"pending\",\"recompile_reason\":\"{}\",\"phases\":[]}}\n",
                stem.as_str(),
                package,
                placed.len(),
                placed.len(),
                placed.len(),
                reason,
            ),
        );
        let name = blaze_own::text::format(frame, core::format_args!("{}.build.json", stem.as_str()));
        publish_run_file(cx, dir, name.as_str(), body.as_bytes(), files);
    }
    let telemetry = match (line.form, route, telem_path.as_ref()) {
        (_, _, Some(path)) => Telemetry::On(path.as_str()),
        (_, LaunchRoute::WithGrants, None) => Telemetry::Restricted,
        (EntryForm::Comptime, _, None) => Telemetry::Comptime,
        (_, _, None) => Telemetry::DisabledByEnv,
    };
    explore_env(launch.open, telemetry, &mut vars)?;
    let spawner = host.spawner().map_err(OwnError::Missing)?;
    // The program's command line, for every entry form: its name first (`arg0`), then the args.
    let arg0 = overrides.arg0.unwrap_or(package);
    let started = run_loop::Launch { launcher: launcher_path, arg0, args: launch.args, env: &vars, dir: WORKING_DIR };
    // 5. The loop, in the span that names its one exempt wait; today's list placed first.
    // Non-live, non-comptime runs opt into background tier-up (`TierUpDown::Enable` appended after
    // any `Down::Native`, `Down::Personality`, and start-list pre-placements).
    let mut opt_cas_keys = Covariant::new(CapVec::new(), alloc);
    let mut blzlir_cas_keys = Covariant::new(CapVec::new(), alloc);
    let mut pending_typed_batches: GuardedVec<'static, WorkerTypedBatch> = GuardedVec::new_in(shared.local());
    let mut pending_dep_air: GuardedVec<'static, DepBodyIrRecord> = GuardedVec::new_in(shared.local());
    let mut hit_program_air = with alloc = alloc { Scratch::new() };
    drop(pre_front_span);
    let jit_loop_t0 = launch.clock.now().since_start();
    let pre_front_ms = u64::try_from(jit_loop_t0.saturating_sub(pre_front_t0).as_millis()).unwrap_or(u64::MAX);
    let overlay_key = |delta: BootOverlay| (delta.len, delta.fingerprint);
    let initial_overlay = tier_table.overlay.map(overlay_key);
    let ran = {
        let _jit_span = cx.span("program_run: jit_loop");
        let cx = cx.span(PROGRAM_SPAN);
        if line.form == EntryForm::Comptime {
            if let Err(why) = lazy.withdraw_all_in_flight() {
                bstd::error::ignored(why, Ignore::WithdrawInFlight);
            }
            startup_spec_jobs.clear();
            lazy.make_by(run_parent::Codes::Serial);
            run_loop::run_program(&cx, &spawner, &started, &mut needs, &mut lazy, &ahead, alloc)
        } else {
            // Parallel `JitScheduler` Tier-0 + Tier-1 worker pool is the one path (Rules 3 & 24):
            // keep `Codes::Pooled` active always, spawning Tier-0 workers eagerly when the front
            // end is already started (`!lazy.is_cold()`) and lazily on first miss during a 100%
            // warm `Held::Today` boot-image hit so warm runs keep their zero-worker floor.
            lazy.make_by(run_parent::Codes::Pooled);
            // Tier and OSR requests use startup keys. A late response could overwrite
            // an acknowledged patch or reinstall one of its invalidated inliners.
            if !launch.live {
                let max_inflight = u32::try_from(MAX_INFLIGHT_TIERUP).unwrap_or(u32::MAX);
                let enable_msg = TierUpDown::Enable { threshold: TIER_UP_CALL_THRESHOLD, max_inflight };
                enable_msg.encode_into(0, &mut ahead).map_err(|why| OwnError::Parent(ParentError::Wire(why)))?;
            }
            let mut live_session = if launch.live {
                let checkout = std::path::Path::new(overrides.workspace_root.unwrap_or(WORKING_DIR));
                match crate::hot_reload::LiveReloadSession::open(checkout, heap) {
                    Ok(session) => {
                        launch.err.line(
                            &cx,
                            format_args!(
                                "[blaze live] watching {} path(s) — save any .rs file to hot-reload (Ctrl-C to exit)",
                                session.watched_count()
                            ),
                        ).map_err(OwnError::Out)?;
                        let shelf = home_root.format_subpath(blaze_paths::home::names::TOOLCHAIN, frame);
                        Some((session, shelf))
                    }
                    Err(why) => {
                        launch.err.line(&cx, format_args!("{why}")).map_err(OwnError::Out)?;
                        None
                    }
                }
            } else {
                None
            };
            #[cfg(any(
                all(target_os = "macos", target_arch = "aarch64"),
                all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
                all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
            ))]
            let inproc = {
                let hosted_grants_wire = vars
                    .iter()
                    .rev()
                    .find(|&&(k, _)| k == grants::VAR)
                    .map(|&(_, v)| v);
                InProcessLaunch {
                    store_dir: store.as_str(),
                    entry_form: line.form,
                    entry_symbol: line.symbol,
                    native_library: native.map(|s| s.library),
                    boot_image_path: boot_image_path.as_deref(),
                    boot_image_digest: boot_image_digest.as_deref(),
                    arg0,
                    args: launch.args,
                    hosted_grants_wire,
                }
            };
            let run = TieredRun {
                cx: &cx,
                err_stream: launch.err,
                clock: launch.clock,
                needs: &mut needs,
                lazy: &mut lazy,
                ahead: &ahead,
                lent,
                builder: &builder,
                machine,
                tier_arena: &tier_arena,
                procs,
                host_cores: host.cores().get(),
                heap,
                wave,
                startup_spec_jobs: &mut startup_spec_jobs,
                tier_table: &mut tier_table,
                brand_alloc,
                opt_cas_keys: &mut opt_cas_keys,
                blzlir_cas_keys: &mut blzlir_cas_keys,
                pending_typed_batches: &mut pending_typed_batches,
                pending_dep_air: &mut pending_dep_air,
                hit_program_air: &mut hit_program_air,
                live_reload: live_session.as_mut().map(|(session, shelf)| LiveDriver {
                    session,
                    cx: &cx,
                    err: launch.err,
                    picked,
                    program_unit,
                    builder,
                    shelf: shelf.as_str(),
                }),
                alloc,
            };
            let ran = run_program_tiered(
                run, env, launch.out, &spawner, &started, route,
                #[cfg(any(
                    all(target_os = "macos", target_arch = "aarch64"),
                    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
                    all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
                ))]
                &inproc,
            );
            if let Err(why) = lazy.withdraw_all_in_flight() {
                bstd::error::ignored(why, Ignore::WithdrawInFlight);
            }
            ran
        }
    };
    let post_t0 = launch.clock.now().since_start();
    let jit_loop_ms = u64::try_from(post_t0.saturating_sub(jit_loop_t0).as_millis()).unwrap_or(u64::MAX);
    let _post_span = cx.span("program_run: post_boot_image");
    let tally = lazy.tally();
    let start_tally = needs.start_tally(lazy.built(), listed);
    let opt_hits = u32::try_from(
        tier_table.loaded_opt_len().saturating_add(lazy.image_sources().0.loaded_opt_count().saturating_sub(wire_preloaded)),
    )
    .unwrap_or(u32::MAX);
    let opt_promoted = u32::try_from(tier_table.promoted_len()).unwrap_or(u32::MAX);
    *counted = Some(run_parent::RunTally {
        codes: tally,
        start: start_tally,
        lowerings: lazy.lowering_counts(),
        walk: lazy.walk_counts(),
        telemetry: files,
        boot_image_hit: boot_image == BootImageOutcome::Reused,
        boot_image,
        boot_miss,
        boot_omitted: u32::try_from(boot_build.omitted).unwrap_or(u32::MAX),
        boot_first_omission: boot_build.first_omission,
        boot_publish,
        opt_preloaded,
        opt_cas_replayed: tier_table.cas_replayed,
        opt_compiled: opt_promoted.saturating_sub(tier_table.cas_replayed),
        opt_rejected_dependency: lazy.image_sources().0.opt_rejected_dependency.get(),
        opt_rejected_target: lazy.image_sources().0.opt_rejected_target.get(),
        opt_malformed: lazy.image_sources().0.opt_malformed.get(),
        opt_hits,
        opt_promoted,
        pre_front_ms,
        jit_loop_ms,
        post_boot_image_ms: 0,
    });
    *top_compile = lazy.take_top_compile();
    if let (Some(dir), Some(stem), Some(files)) = (runs_dir.as_ref(), run_stem.as_ref(), files.as_mut()) {
        let exit_code = ran.as_ref().ok().map(|r| r.status);
        let status_str = match exit_code {
            Some(0) => "ok",
            Some(_) | None => "failed",
        };
        let exit_json = match exit_code {
            Some(code) => blaze_own::text::format(frame, core::format_args!("{code}")),
            None => blaze_own::text::format(frame, core::format_args!("null")),
        };
        let (fe_built, reason) = match (start_tally.held, start_tally.built) {
            (run_parent::ListHeld::Today, run_parent::Built::No) => (
                "no",
                "100% certificate cache hit — zero front-end work, all functions served from cache",
            ),
            (run_parent::ListHeld::Today, run_parent::Built::Need { .. }) => (
                "lazy_need",
                "Start list hit, but a newly reached code path triggered lazy front-end resolution",
            ),
            (run_parent::ListHeld::Other, _) => (
                "head",
                "Certificate changed (source or dependency edit) — re-resolved changed functions",
            ),
            (run_parent::ListHeld::None, _) => (
                "head",
                "Cold first run — compiled reached functions and recorded start list for next run",
            ),
            (run_parent::ListHeld::Unread(_), _) => (
                "head",
                "Prior start list schema changed — rebuilt fresh start list",
            ),
            (run_parent::ListHeld::Today, run_parent::Built::Head) => (
                "head",
                "Rebuilt start head under today's certificate",
            ),
        };
        let body = blaze_own::text::format(
            frame,
            core::format_args!(
                "{{\"id\":\"{}\",\"package\":\"{}\",\"command\":\"blaze run\",\"status\":\"{}\",\"exit_code\":{},\"errors\":{},\"warnings\":0,\"reached\":{},\"found\":{},\"made\":{},\"placed\":{},\"resolved\":{},\"frontend_built\":\"{}\",\"recompile_reason\":\"{}\",\"phases\":[]}}\n",
                stem.as_str(),
                package,
                status_str,
                exit_json.as_str(),
                if exit_code == Some(0) { 0u32 } else { 1u32 },
                tally.reached,
                tally.found,
                tally.made,
                start_tally.placed,
                start_tally.resolved,
                fe_built,
                reason,
            ),
        );
        let name = blaze_own::text::format(frame, core::format_args!("{}.build.json", stem.as_str()));
        publish_run_file(cx, dir, name.as_str(), body.as_bytes(), files);
        // Reclaim the 256 KiB `.telem` ring and `.meta` immediately on child exit when `--open`
        // was not passed and no live viewer holds `v2/runs/viewer.lock` (1 stat fast path when
        // no viewer has run; leaves files for the viewer's 15s collector when one is active).
        let viewer_active = match launch.open {
            blaze_run::viewer::OpenExplore::Open => true,
            // A `.blaze` folder it cannot open: whether a viewer is there is unknown, so the ring
            // is kept (as under a viewer) for `blaze gc`, and that is counted.
            blaze_run::viewer::OpenExplore::No => match home_root.open_dir(cx, fs) {
                Ok(blaze_dir) => crate::gc::viewer_lock_is_held(cx, &blaze_dir),
                Err(_) => {
                    files.viewer_unknown = true;
                    true
                }
            },
        };
        if decide_run_cleanup(launch.open, viewer_active) == RunCleanup::UnlinkTelemAndMeta {
            for ext in [".telem", ".meta"] {
                let leaf = blaze_own::text::format(frame, core::format_args!("{}{ext}", stem.as_str()));
                match Path::new(leaf.as_str()).map(|rel| dir.remove(cx, &rel, bstd::fs::Durable::No)) {
                    Ok(Ok(_)) => files.removed = files.removed.saturating_add(1),
                    Ok(Err(error)) if error.kind == bstd::fs::FsKind::NotFound => {}
                    Ok(Err(_)) | Err(_) => files.unremoved = files.unremoved.saturating_add(1),
                }
            }
        }
    }
    if let Some(tally) = counted.as_mut() {
        tally.telemetry = files;
    }
    // A crash the program's handler told by place, named while the walk is alive (rule 19,
    // run_fault.rs): the fn by its path, the trap by the instruction in its record.
    let mut struck_in = bstd::mem::Bytes::new_in(frame, "the code record a crash struck in");
    let crash = needs.fault().map(|fault| {
        let record = match fault.at {
            Some(spot) if spot.placed == blaze_launch::wire::fault::Placed::Code => Some(
                lazy.read_record(&spot.record, &mut struck_in)
                    .map(|()| struck_in.as_slice())
                    .map_err(|why| why.into_fault_detail(frame)),
            ),
            Some(_) | None => None,
        };
        crate::run_fault::report(fault, &mut lazy, record)
    });
    // The worker callbacks cannot return errors. Surface the first failure before
    // publishing any new image or scan checkpoint.
    if let Some(why) = lazy.image_sources().0.deferred_error.take() {
        if ran.is_ok() {
            return Err(OwnError::Parent(why));
        }
        if let Err(unsaid) = err.line(cx, format_args!("blaze run: tier-up failed: {why}")) {
            bstd::error::ignored(unsaid, Ignore::Unsaid);
        }
        bstd::error::ignored(why, Ignore::KeptAfterRun);
    }
    // Preserve the child failure if both the run and an optimized record save failed.
    let ran = match (ran, blaze_own::take_option(&mut tier_table.opt_save_error)) {
        (run, None) => run,
        (Ok(_), Some(why)) => return Err(OwnError::OptStore(why)),
        (Err(run), Some(why)) => {
            if let Err(unsaid) = err.line(cx, format_args!("blaze run: optimized code was not kept: {why}")) {
                bstd::error::ignored(unsaid, Ignore::Unsaid);
            }
            bstd::error::ignored(why, Ignore::KeptAfterRun);
            Err(run)
        }
    };
    // Only an unchanged full baseline can carry an overlay across runs.
    // The sixteenth distinct symbol takes the normal publication path.
    let overlay_changed = initial_overlay != tier_table.overlay.map(overlay_key);
    let reused_overlay = tier_table.overlay.filter(|delta| {
        ran.is_ok() && boot_miss.is_none() && boot_image_path.is_some()
            && unchanged_start_list(start_tally, tally.placed_evicted)
            && defer_image_republish(boot_image, delta.len)
    });
    let reuse_list = reused_overlay.is_some();
    if reuse_list {
        boot_publish = BootImagePublishOutcome::SkippedSmallDelta;
    }
    // Close the list over the selected opt dependencies before deriving its
    // image key. The unchanged path allocates no probe or image buffers.
    let mut opt_overrides = ByHash::new_in(alloc);
    let mut scan_complete = true;
    let skip_images = reuse_list || line.form == EntryForm::Comptime;
    if !skip_images && ran.is_ok() && boot_geom.is_some() {
        // Lent reads this run's staged puts first. Require the same BZSI proof
        // for freshly promoted records as for the next process's cache hits.
        let first_binding = opt_cas_keys.len();
        scan_complete = scan_exit_image(
            &mut lazy, &mut needs, frame, &mut opt_cas_keys, &mut opt_overrides,
        ).map_err(OwnError::Parent)?;
        tier_table.bind_opts(brand_alloc, &opt_cas_keys.as_slice()[first_binding..]);
    }
    // Encode this run's start list before dropping `lazy` so we can build & persist both the
    // full `Held::Today` and `Closed` prefix `WarmBootImage`s while `lazy.image_sources()` is live.
    let mut bytes = with alloc = alloc { Scratch::new() };
    let encoded_list = if reuse_list {
        Ok(())
    } else {
        with alloc = alloc { needs.first().encode(&today.certificate, head, &mut bytes) }
    };
    // Verifying a cached record can add a proof without compiling any code.
    // Taking the cache moves its handles. Only Held::Other has inherited proofs.
    let mut verified = lazy.take_verified();
    // Carry closed proofs through a chain of edits even if the corresponding
    // groups were placed from the closed image without invoking the maker.
    if let (Some(cache), Some(previous)) = (verified.as_mut(), inherited) {
        for &pair in previous.closed.iter() {
            cache.dirty |= cache.closed.insert(pair);
        }
    }
    // GC also retains superseded slabs. Only a successfully materialized,
    // current full image may certify the final tier epoch.
    let mut checkpoint_image = if reuse_list {
        today_warm_key.zip(boot_image_record)
    } else {
        None
    };
    // Keep failed runs for post-run cleanup. Only a completed run can publish images.
    let ran = 'images: {
        let completed = match ran {
            Ok(completed) => completed,
            Err(why) => break 'images Err(why),
        };
        if skip_images || encoded_list.is_err() {
            break 'images Ok(completed);
        }
        let Some(geom) = boot_geom else { break 'images Ok(completed) };
        if !scan_complete {
            boot_publish = BootImagePublishOutcome::Declined;
            boot_miss = Some(BootImageMissReason::IncompleteOptScan);
            break 'images Ok(completed);
        }
        let (img_front, img_store) = lazy.image_sources();
        let mut all_no_tierup: ByHash<[u8; 32], (), Alloc<'_>> = ByHash::new_in(alloc);
        tier_table.for_each_no_tierup(|sym| {
            all_no_tierup.insert(sym, ());
        });
        let no_tierup_arg = (!all_no_tierup.is_empty()).then_some(&all_no_tierup);
        enum ImageGroups<'g, 'b> {
            Full,
            Closed {
                groups: &'g [start_list::TodayGroup<'b>],
            },
        }
        let mut persist_image = |key: crate::boot_image::ImageKey,
                                 source: ImageGroups<'_, '_>,
                                 image_opts: &ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>>| -> Result<(), OwnError> {
            let closed = matches!(&source, ImageGroups::Closed { .. });
            let extent = crate::boot_image::find_and_materialize(cx, &extent_dir, lent, key)
                .map_err(OwnError::BootImage)?;
            let extent = match extent {
                Ok(extent) => Some(extent),
                Err(reason) => {
                    if !closed && boot_image == BootImageOutcome::Miss {
                        boot_miss.get_or_insert(reason);
                    }
                    None
                }
            };
            let existing = mapped_image(extent.as_ref(), head.line.symbol.0, geom, closed, None)?;
            let reusable = match existing.as_ref() {
                Some((keys, view)) if (0..view.slot_count()).all(|i| {
                    let slot = view.slot(i);
                    slot.code_off == crate::boot_image::NONE_U32
                        || !all_no_tierup.contains_key(&slot.symbol)
                        || slot.flags & (SLOT_FLAG_NO_TIERUP | SLOT_FLAG_OPT) != 0
                })
                // A demand may have repaired a missing group without changing its
                // canonical row. Rebuild a partial image to include recovered code.
                && (start_tally.resolved == 0 || view.bound_symbols(alloc).len() == match &source {
                    ImageGroups::Full => needs.first().groups().len(),
                    ImageGroups::Closed { groups } => groups.len(),
                })
                && image_matches_opt(view, image_opts, alloc, |row| {
                    crate::run_bytes::admitted_functions(row, (img_front, img_store), alloc)
                })? => Some(*keys),
                Some(_) | None => None,
            };
            let current = if let Some(keys) = reusable {
                if !closed && boot_publish != BootImagePublishOutcome::Published {
                    boot_publish = BootImagePublishOutcome::Unchanged;
                }
                Some(keys)
            } else {
                let opt = (!image_opts.is_empty()).then_some(image_opts);
                let mut buf = with alloc = alloc { Scratch::new() };
                let built = match source {
                    ImageGroups::Full => crate::boot_image::build_from_groups_with_opt(
                        head, needs.first().groups(), img_front, img_store, opt, no_tierup_arg, geom, closed, alloc, &mut buf,
                    ),
                    ImageGroups::Closed { groups } => crate::boot_image::build_from_today_groups_with_opt(
                        head, groups, img_front, img_store, opt, no_tierup_arg, geom, closed, alloc, &mut buf,
                    ),
                }.map_err(OwnError::BootImage)?;
                if !closed {
                    boot_publish = if built.built {
                        BootImagePublishOutcome::Published
                    } else {
                        BootImagePublishOutcome::Declined
                    };
                    boot_build = built;
                }
                if built.built {
                    Some(save_image(key, buf.as_slice()).map_err(OwnError::BootImage)?)
                } else {
                    None
                }
            };
            // Keep a prior image rooted even on a declined build. Only a current full image certifies the epoch.
            if let Some(keys) = current.or_else(|| existing.map(|(keys, _)| keys)) {
                boot_image_keys.extend_from_slice(&key.rooted(keys.all()));
            }
            if let Some(keys) = current.filter(|_| !closed) {
                checkpoint_image = Some((key, keys.record));
            }
            Ok(())
        };

        // 1. Full `Held::Today` warm-boot image (preferring opt records over -O0 when available).
        let full_key = image_key(crate::boot_image::ImageKey::full(
            &today.certificate,
            head,
            bytes.as_slice(),
            geom,
            builder.isa,
            native_library,
        ));
        today_warm_key = Some(full_key);
        persist_image(full_key, ImageGroups::Full, &opt_overrides)?;
        // 2. `Closed` prefix warm-boot image so the next 1-line workspace edit (`Held::Other`)
        //    maps all closed toolchain/dependency functions in ~15 ms and only overlays changed fns.
        if let Some(ref verified_ref) = verified {
            let closed_set = verified_ref.closed_contents(alloc);
            if !closed_set.is_empty() {
                let list_view = start_list::read(bytes.as_slice(), alloc)
                    .map_err(|_| OwnError::WarmPlan("cannot decode the newly written start list"))?;
                let start_list::Held::Today(today_rows) = list_view.under(&today.certificate) else {
                    return Err(OwnError::WarmPlan("new start list has a different certificate"));
                };
                let closed_groups = crate::boot_image::filter_standing_groups(
                    today_rows.groups().filter(|g| closed_set.contains(&g.code().key.0.0)),
                    alloc,
                );
                if !closed_groups.is_empty() {
                    let closed_key = image_key(crate::boot_image::ImageKey::closed_prefix(
                        closed_crates_digest,
                        head,
                        closed_groups.as_slice(),
                        geom,
                        builder.isa,
                        native_library,
                    ));
                    let mut closed_symbols: ByHash<[u8; 32], [u8; 32], Alloc<'_>> =
                        ByHash::with_capacity_in(closed_groups.len(), alloc);
                    for group in closed_groups.iter() {
                        closed_symbols.insert(group.code().symbol.0, group.code().key.0.0);
                    }
                    let mut closed_overrides: ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
                    for group in closed_groups.iter() {
                        let sym = group.code().symbol.0;
                        let Some(ov) = opt_overrides.get(&sym) else { continue };
                        // A workspace callee can disappear entirely from the relocation table
                        // after inlining. Only carry the exact override across certificates if
                        // its BZSI dependencies are also proven by the closed prefix.
                        // Closed groups are a subset of the very same certified
                        // rows. A missing workspace row is a projection, not a
                        // failed CAS lookup or a reason to re-read the selector.
                        if !ov.inlined.iter().all(|(s, key)| closed_symbols.get(s) == Some(key)) {
                            continue;
                        }
                        let view = read_preverified(ov.code())
                            .map_err(|why| OwnError::Parent(ParentError::Decode { symbol: sym, why }))?;
                        if run_parent::opt_functions_known(&view, |target| closed_symbols.contains_key(&target.0)) {
                            closed_overrides.insert(sym, *ov);
                        }
                    }
                    persist_image(
                        closed_key,
                        ImageGroups::Closed { groups: closed_groups.as_slice() },
                        &closed_overrides,
                    )?;
                }
            }
        }
        Ok(completed)
    };
    // Collect any opt and captured BLZLIR03 CAS keys (plus actually-executed opt symbols for
    // weighted PGO — never polluting `BPG1` with unexecuted speculative publishes) before
    // dropping `lazy`.
    lazy.image_sources().0.collect_loaded_opt_keys(&mut opt_cas_keys, &mut tier_table, brand_alloc);
    lazy.image_sources().0.collect_captured_blzlir_keys(&mut blzlir_cas_keys);
    let mut hot_opt_symbols = GuardedVec::new_in(alloc);
    let front = lazy.image_sources().0;
    if front.loaded_opt_count() > wire_preloaded {
        for &sym in front.loaded_opt_symbols.borrow().keys() {
            if !tier_table.is_loaded_opt(&sym) && needs.is_executed(&sym) {
                hot_opt_symbols.push(sym);
            }
        }
    }
    // Placement alone makes is_executed true. A warm promotion of an
    // already-hot body adds no heat beyond the child's actual counters.
    tier_table.for_each_promoted(|sym| {
        if needs.is_executed(&sym)
            && (!reuse_list || tier_table.pgo_weight(&sym) < crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD)
        {
            hot_opt_symbols.push(sym);
        }
    });
    hot_opt_symbols.sort_unstable();
    hot_opt_symbols.dedup();
    let mut call_contexts = GuardedVec::new_in(alloc);
    if overrides.pgo_key.is_some() && !lazy.is_cold() {
        tier_table.for_each_counted_slot(|sym, calls| {
            if let Some(context) = lazy.witness_call_context(sym) {
                call_contexts.push((context, u64::from(calls)));
            }
        });
    }
    // Only Lazy's placement proofs die here. Delay the walk of first answers until
    // we know whether an existing program and image root can simply be renewed.
    let mut placed_cas_keys: std::vec::Vec<CasKey, _> = std::vec::Vec::new_in(*lent.alloc());
    if !reuse_list {
        // An unchanged full image fits the original list cap, so every admitted
        // key is already in first() if auxiliary writes require a new root.
        lazy.collect_placed_code_keys(&mut placed_cas_keys);
    }
    // The walk is over: what the code store served and made is final (the program root's half).
    if let Some(tally) = counted.as_mut() {
        let front = lazy.image_sources().0;
        tally.opt_rejected_dependency = front.opt_rejected_dependency.get();
        tally.opt_rejected_target = front.opt_rejected_target.get();
        tally.opt_malformed = front.opt_malformed.get();
        tally.boot_publish = boot_publish;
        tally.boot_miss = boot_miss;
        tally.boot_omitted = u32::try_from(boot_build.omitted).unwrap_or(u32::MAX);
        tally.boot_first_omission = boot_build.first_omission;
    }
    drop(lazy);
    // A stderr line that fails before the run's own outcome is read is kept, not `?`-returned
    // (which dropped the run's error): the run's error, when it failed, is the one returned.
    let mut unsaid = None;
    if let Err(why) = codes.ensure_persisted() {
        if ran.is_ok() {
            return Err(OwnError::PersistCode(why));
        }
        let told = err.line(cx, format_args!("blaze run: refreshing persisted code entries before rooting failed: {why}"));
        keep_unsaid(&mut unsaid, told);
    }
    let mut walked = codes.reached();
    for &(_, key) in boot_image_keys.iter() {
        walked.push(key);
    }
    // Hydration may add code that was never probed on this run. Root those records
    // without counting them as hits or including them in the publication's used set.
    for &(ptr, rec) in pre_opt_cas_keys.iter().chain(&opt_cas_keys) {
        walked.push(ptr);
        walked.push(rec);
    }
    for binding in fleet_warmed.iter() {
        walked.extend_from_slice(&[binding.ptr, binding.rec]);
    }
    if !overrides.is_remote && fleet_stats.pgo_hits != 0 {
        fleet_stats.count_used(&fleet_warmed, &pre_opt_cas_keys, &opt_cas_keys, alloc);
        keep_unsaid(&mut unsaid, err.line(cx, format_args!("blaze run fleet PGO: {fleet_stats}")));
    }
    for &key in blzlir_cas_keys.iter() {
        walked.push(key);
    }
    for &key in hit_program_air.iter() {
        walked.push(key);
    }
    let mut toolchain_made = codes.toolchain_made();
    let wrote_new_opt = tier_table.wrote_new_opt || !fleet_warmed.is_empty();
    let had_new_aux = wrote_new_opt
        || !pre_opt_cas_keys.is_empty()
        || !opt_cas_keys.is_empty()
        || !blzlir_cas_keys.is_empty()
        || !hit_program_air.is_empty()
        || !pending_typed_batches.is_empty()
        || !pending_dep_air.is_empty()
        || !toolchain_made.is_empty();
    // Flush worker-persisted dependency/toolchain `Typed` and `BZAIR01` records from `RunCratesSource`
    // (`reader_persisting` + `DepBodyIrPool`) into CAS and root them under program/toolchain roots.
    let flushed = (|| -> Result<(), OwnError> {
        for batch in pending_typed_batches.drain(..) {
            walked.extend_from_slice(batch.hit_program.as_slice());
            toolchain_made.extend_from_slice(batch.hit_toolchain.as_slice());
            for put in batch.puts {
                root_worker_put(lent, CasKey(put.key.0), put.class, &put.bytes, &mut walked, &mut toolchain_made)?;
            }
        }
        for put in pending_dep_air.drain(..) {
            root_worker_put(lent, put.key, put.class, put.bytes.as_slice(), &mut walked, &mut toolchain_made)?;
        }
        Ok(())
    })();
    let workers_kept = match flushed {
        Ok(()) => true,
        Err(why) => {
            if ran.is_ok() && unsaid.is_none() {
                return Err(why);
            }
            let told = err.line(cx, format_args!("blaze run: worker records were not kept: {why}"));
            bstd::error::ignored(why, Ignore::KeptAfterRun);
            keep_unsaid(&mut unsaid, told);
            false
        }
    };
    if crate::store::TRUSTED_BUILDER {
        // Root `Namespace::PUBLIC` opt code records under `tool.<toolchain>` so
        // `blaze store publish` bundles them for R2 fetch.
        for &(ptr, rec) in opt_cas_keys.iter() {
            toolchain_made.push(ptr);
            if rec != ptr {
                toolchain_made.push(rec);
            }
        }
    }
    let observed_new_hot =
        tier_table.any_new_hot(TIER_UP_CALL_THRESHOLD, crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD);
    let has_external_blzpgo = overrides.external_blzpgo.is_some();
    let persist_plan = PostExitPersistPlan::decide(
        reuse_list,
        tally.made,
        observed_new_hot,
        call_contexts.is_empty(),
        has_external_blzpgo,
        hot_opt_symbols.is_empty(),
    );
    if let Some(verified) = verified.filter(|cache| workers_kept && (cache.dirty || !persist_plan.skip_verified_cache)) {
        if let Err(why) = verified.save_split(lent, run_verified_id, *today.certificate.bytes(), closed_crates_digest, alloc) {
            if ran.is_ok() {
                return Err(OwnError::Parent(ParentError::VerifiedCache(why)));
            }
            let told = err.line(cx, format_args!("blaze run: verified cache was not kept: {why:?}"));
            bstd::error::ignored(why, Ignore::KeptAfterRun);
            keep_unsaid(&mut unsaid, told);
        }
    }
    let ran = ran.map_err(|error| match error {
        LoopError::Start(error) => OwnError::NotStarted {
            launcher: std::boxed::Box::from(launcher_path),
            exe: std::boxed::Box::from(exe.as_deref().unwrap_or("")),
            there: beside(cx, &fs, launcher_path, frame),
            error,
        },
        other => OwnError::Loop(other),
    });
    let ran = match (ran, unsaid) {
        (Ok(ran), None) => ran,
        (Ok(_), Some(unsaid)) => return Err(OwnError::Out(unsaid)),
        (Err(run), None) => return Err(run),
        (Err(run), Some(unsaid)) => {
            bstd::error::ignored(unsaid, Ignore::Unsaid);
            return Err(run);
        }
    };
    let mut saved_demand = None;
    if ran.status == 0 && ran.torn.is_none() && !ran.terminated && crash.is_none()
        && head.line.form != EntryForm::Comptime && (boot_image != BootImageOutcome::Reused || tally.need_rpcs != 0)
    {
        if let Some(hint) = demand_hint {
            let order = needs.confirmed_demand();
            saved_demand = hint.save(lent, order.as_slice());
            if let Some(keys) = saved_demand {
                walked.extend_from_slice(&keys);
            }
        }
    }
    if let Some(crash) = &crash {
        err.line(cx, format_args!("{crash}")).map_err(OwnError::Out)?;
    }
    // A clean run stays quiet on stderr so its output is the program's alone (`run_output.rs`);
    // surface evicted placed-row recoveries explicitly so cache-miss self-healing is never silent.
    if tally.placed_evicted > 0 {
        err.line(
            cx,
            format_args!(
                "blaze run: recovered {} evicted placed code cache entry(s) by recomputing",
                tally.placed_evicted
            ),
        )
        .map_err(OwnError::Out)?;
    }
    // Keep observed slot counts and attributable witness contexts in BPG3.
    // A fully warm run with no new observations can keep the previous profile.
    let mut final_pgo_rec = existing_pgo_rec;
    let mut final_home_blzpgo_digest = home_blzpgo_digest;
    if let Some(pgo_key) = overrides.pgo_key {
        if persist_plan.skip_pgo_write {
            if let Some(rec_key) = existing_pgo_rec {
                walked.push(pgo_key);
                walked.push(rec_key);
            }
        } else {
            let mut call_counts = with alloc = alloc { Scratch::new() };
            tier_table.for_each_heat(|sym, calls| {
                with alloc = alloc {
                    call_counts.push((sym, calls));
                }
            });
            match crate::pgo_store::record_jit_pgo_observations(
                lent,
                &pgo_key,
                call_counts.as_slice(),
                hot_opt_symbols.as_slice(),
                call_contexts.as_slice(),
                alloc,
            ) {
                Ok(Some((ptr_key, rec_key))) => {
                    walked.push(ptr_key);
                    walked.push(rec_key);
                    final_pgo_rec = Some(rec_key);
                }
                Ok(None) => {
                    if let Some(rec_key) = existing_pgo_rec {
                        walked.push(pgo_key);
                        walked.push(rec_key);
                    }
                }
                Err(why) => {
                    let told = err.line(cx, format_args!("blaze run: the program ended with {}, and its PGO profile was not kept: {why}", ran.status));
                    bstd::error::ignored(why, Ignore::KeptAfterRun);
                    told.map_err(OwnError::Out)?;
                }
            }
            // Lattice-merge local JIT PGO observations with any existing home `.blzpgo` and
            // `--pgo-profile <path.blzpgo>`, exporting deterministic `BLZPGO01` to `~/.blaze/pgo/`.
            if let Some(shape) = overrides.pgo_shape {
                let local = crate::pgo_store::build_local_portable_pgo(
                    call_counts.as_slice(), hot_opt_symbols.as_slice(), shape.0, 0, brand_alloc,
                ).map_err(portable_error)?;
                let local = LinearGuard::new(local, |p: blaze_lir::portable_pgo::PortablePgo<'_>| p.free(brand_alloc));
                let merged = crate::pgo_store::merge_portable_pgo_bytes(
                    home_bytes, overrides.external_blzpgo, &local, brand_alloc,
                ).map_err(portable_error)?;
                let merged: &[u8] = &merged;
                if !merged.is_empty() {
                    let digest = blaze_lir::portable_pgo::decode_blzpgo(merged).map_err(portable_error)?.digest();
                    if home_blzpgo_digest != Some(digest) {
                        crate::pgo_store::export_home_blzpgo(cx, fs, home_root, shape, merged, frame)
                            .map_err(OwnError::Pgo)?;
                        final_home_blzpgo_digest = Some(digest);
                    }
                }
            }
        }
    }
    let renewal_candidate = persist_plan.skip_boot_image_and_list
        && persist_plan.skip_verified_cache
        && final_pgo_rec == existing_pgo_rec
        && final_home_blzpgo_digest == home_blzpgo_digest
        && !overlay_changed
        && !refreshed_meta
        && !had_new_aux
        && toolchain_made.is_empty();
    let trivial_warm_renew_only = renewal_candidate && today_warm_key.map_or(false, |key| {
        renew_run_roots(lent, active_pgo_keys.start_list(), key.root_id())
    });
    let final_sota_epoch = if trivial_warm_renew_only {
        sota_epoch
    } else {
        finish_sota_scan_epoch(lent, overrides.pgo_shape, sota_epoch, wrote_new_opt, &mut walked)?
    };
    let final_sota_root = match overrides.pgo_shape {
        Some(shape) if wrote_new_opt => Some(publish_sota_writes(
            lent, shape, sota_root, final_sota_epoch,
            &tier_table.opt_bindings,
        )?),
        Some(_) | None => sota_root,
    };
    // Record `WarmLaunchMeta` for the persisted full `BZEX01` slab whenever this run built or
    // updated it (so the very next unchanged rerun hits `DirectMmap` with zero `body_ids` /
    // zero SOTA CAS rescan / zero `BZEX01` rewrite).
    let identity_changed = final_pgo_rec != existing_pgo_rec
        || final_home_blzpgo_digest != home_blzpgo_digest || wrote_new_opt || overlay_changed;
    let checkpoint = checkpoint_image.zip(boot_geom)
        .filter(|_| scan_complete && (!reuse_list || identity_changed));
    if let Some(((full_key, rec), geom)) = checkpoint {
        let meta = WarmLaunchMeta {
            overlay: reused_overlay.unwrap_or_default(),
            manifest: full_key.0.0,
            first_omission: boot_build.first_omission,
            image: rec.0.0,
            identity: blaze_run::warm_reuse::WarmImageIdentity {
                target_abi_digest: warm_target_abi_digest(
                    builder.isa,
                    machine.features,
                    geom,
                    native_library,
                ),
                pgo_digest: warm_pgo_digest(
                    final_pgo_rec,
                    final_home_blzpgo_digest,
                    overrides.external_blzpgo_digest,
                    final_sota_root,
                ),
                sota_tier_epoch: final_sota_epoch.0,
            },
            closed_crates_digest,
        };
        let (mp, mr) = save_warm_launch_meta(lent, full_key, meta)?;
        boot_image_keys.extend_from_slice(&full_key.rooted([mp, mr]));
    }
    // This run's first answers, the next start's list, under today's certificate.
    let list = if reuse_list {
        held
    } else {
        let wrote = encoded_list
            .map_err(start_list::ListError::Cap)
            .and_then(|()| start_list::write(lent, &today.name, held, bytes.as_slice()));
        match wrote {
            Ok(outcome) => {
                if let Some(ptr) = hint_ptr().filter(|_| outcome == start_list::Wrote::Written) {
                    LaunchHint { name: today.name, verified: run_verified_id }.save(lent, ptr)
                        .map_err(|why| OwnError::StartList(start_list::ListError::Store(why)))?;
                }
                let mut rows = GuardedVec::new_in(alloc);
                for group in needs.first().groups() {
                    let code = group.code;
                    if let Some((slot, key)) = needs.symbol_slot_key(&code.symbol.0) {
                        rows.push(WarmSlotIndex::row(code.symbol.0, slot.0, key.0.0));
                    }
                }
                persist_slot_index(lent, today.name, rows.as_mut_slice()).map_err(OwnError::OptStore)?;
                Some(bytes.as_slice())
            }
            Err(why) => {
                let told = err.line(cx, format_args!("blaze run: the program ended with {}, and its start list was not kept: {why}", ran.status));
                bstd::error::ignored(why, Ignore::KeptAfterRun);
                told.map_err(OwnError::Out)?;
                None
            }
        }
    };
    // Keep the list and walk together under this descriptor's own program root.
    #[cfg(feature = "publish")]
    let fleet_output = match overrides.pgo_key.zip(existing_pgo_rec) {
        Some(pair) if ran.status == 0 => own_var(env, "BLAZE_REMOTE_CACHE_FLEET_OUTPUT")?.map(|path| (pair, path)),
        Some(_) | None => None,
    };
    #[cfg(feature = "publish")]
    if let Some(((program, profile), path)) = fleet_output {
        let seed = own_var(env, "BLAZE_CACHE_SIGNING_SEED")?
            .ok_or_else(|| OwnError::FleetJumpStart("fleet publication requires BLAZE_CACHE_SIGNING_SEED"))?;
        let signer = blaze_remote::Signer::from_hex("the fleet signing seed", seed)
            .map_err(|_| OwnError::FleetJumpStart("fleet signing seed is invalid"))?;
        let path = Path::new(path).map_err(|_| OwnError::FleetJumpStart("fleet publication path is invalid"))?;
        let output = fs.open_dir(cx, &path).map_err(|_| OwnError::FleetJumpStart("fleet publication folder could not be opened"))?;
        let mut pairs = GuardedVec::new_in(alloc);
        pairs.extend_from_slice(&pre_opt_cas_keys);
        pairs.extend_from_slice(&opt_cas_keys);
        let snapshot = fleet_snapshot_key(program, builder.isa, machine.features, crate::producers::lto_producer_id(&fleet_builder).map_err(OwnError::FleetJumpStart)?);
        let objects = seal_fleet_pgo(&signer, lent, snapshot, profile, builder.isa, &pairs, alloc)
            .map_err(OwnError::FleetJumpStart)?;
        publish_fleet_pgo(cx, &output, &objects).map_err(OwnError::FleetJumpStart)?;
    }
    // A live full-image root already owns its placed code, data, and slot
    // proofs. New PGO, cached LIR or opt pins need only a small index delta.
    // If renewal failed, a root is missing. Rebuild it without a second probe.
    let retained_delta = if !renewal_candidate && reuse_list && tally.made == 0 {
        use crate::store::roots::RootName;
        if let Some((key, record)) = today_warm_key.zip(boot_image_record) {
            let id = key.root_id();
            let mut image_keys = GuardedVec::with_capacity_in(boot_image_keys.len(), alloc);
            for &(_, pin) in boot_image_keys.iter() {
                image_keys.push(pin);
            }
            boot_image_keys.iter().all(|(root, _)| *root == id)
                && retain_warm_delta(lent, RootName::warm_boot_image(&id).as_str(), record, image_keys.as_mut_slice())?
                && retain_warm_delta(lent, RootName::program(&today.name).as_str(), record, &mut walked)?
        } else {
            false
        }
    } else {
        false
    };
    if trivial_warm_renew_only {
        // The full image was renewed above. Keep any secondary images too.
        boot_image_keys.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        for group in crate::adjacent_runs(boot_image_keys.as_slice(), |a, b| a.0 == b.0) {
            let Some(&(root_id, _)) = group.first() else { continue };
            if today_warm_key.map_or(true, |key| key.root_id() != root_id) {
                crate::store::roots::renew_warm_boot_image(lent, &root_id);
            }
        }
    } else if !retained_delta {
        let mut datum_keys = std::vec::Vec::new_in(*lent.alloc());
        let root_read = |why| OwnError::Root(crate::store::roots::RootError::List(start_list::ListError::Store(why)));
        for group in needs.first().groups() {
            placed_cas_keys.push(CasKey(group.code.key.0));
            for datum in group.data {
                retain_datum_entries(lent, &datum.record.0, &mut datum_keys).map_err(root_read)?;
            }
        }
        placed_cas_keys.sort_unstable();
        placed_cas_keys.dedup();
        crate::store::roots::collect_code_keys_with_targets(lent, &placed_cas_keys, &mut walked)
            .map_err(root_read)?;
        walked.extend_from_slice(&datum_keys);
        // Root replacement on a launch with no new traps must retain the
        // last useful frontier too. A missing advisory pointer is harmless.
        let demand_ptr = demand_hint.filter(|_| saved_demand.is_none()).map(|hint| hint.0);
        for ptr in [demand_ptr, hint_ptr()].into_iter().flatten() {
            match lent.pointed(ReservedTag::Drive.tag(), &ptr) {
                Ok(Some(rec)) => walked.extend_from_slice(&[ptr, rec]),
                Ok(None) | Err(LentError::TargetGone { .. }) => {}
                Err(why) => return Err(OwnError::StartList(start_list::ListError::Store(why))),
            }
        }
        // Read the live index even on unchanged launches. If its pointer
        // cannot be read, preserve the old root instead of pruning its keys.
        if let Some((ptr, rec)) = slot_index_keys(lent, today.name).map_err(root_read)? {
            walked.extend_from_slice(&[ptr, rec]);
        }
        let (_rooted, kept) = crate::store::roots::keep_program(lent, &today, list, &walked)
            .map_err(OwnError::Root)?;
        if kept.stale_rows > 0 {
            err.line(cx, format_args!("blaze run: {} start-list rows name code the store no longer holds; the next run builds them again", kept.stale_rows)).map_err(OwnError::Out)?;
        }
        // Root each warm boot image under its own `WarmBootImage` GC root (`boot.<id>`), grouping
        // all keys sharing a `root_id` (both the `BZEX01` slab and its `WarmLaunchMeta`
        // so the meta entry never overwrites the slab root) and pinning all placed-row verified code
        // keys alongside the image so disk-cap GC cannot evict them while `boot.<id>` stays live.
        if !boot_image_keys.is_empty() {
            boot_image_keys.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            let mut img_keys: std::vec::Vec<CasKey, _> = std::vec::Vec::new_in(*lent.alloc());
            for group in crate::adjacent_runs(boot_image_keys.as_slice(), |a, b| a.0 == b.0) {
                let Some(&(root_id, _)) = group.first() else {
                    continue;
                };
                img_keys.clear();
                for &(_, key) in group {
                    img_keys.push(key);
                }
                img_keys.extend_from_slice(&datum_keys);
                crate::store::roots::keep_warm_boot_image_with_placed(
                    lent,
                    &root_id,
                    img_keys.as_slice(),
                    placed_cas_keys.as_slice(),
                ).map_err(OwnError::Root)?;
            }
        }
    }
    // The toolchain's code this run made, and the toolchain's root renewed: std's compiled code
    // outlives this program's root, for every project on this toolchain.
    let _toolchain_root = crate::store::roots::keep_toolchain(lent, toolchain, &toolchain_made, &[])
        .map_err(OwnError::Root)?;
    if let Some(tally) = counted.as_mut() {
        let post_ms = u64::try_from(launch.clock.now().since_start().saturating_sub(post_t0).as_millis())
            .unwrap_or(u64::MAX);
        tally.post_boot_image_ms = post_ms;
    }
    Ok(ran.status)
    })
}

/// The live telemetry ring or the reason this launch cannot use it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Telemetry<'a> {
    On(&'a str),
    Comptime,
    Restricted,
    DisabledByEnv,
}

/// Pushes the launcher's telemetry and Explore variables onto `vars`:
/// - `BLAZE_LAUNCH_TELEMETRY` whenever telemetry is on;
/// - `BLAZE_LAUNCH_EXPLORE=1` ONLY when `--open` was passed (`OpenExplore::Open`).
/// Refuses `--open` when telemetry is unavailable so the flag is never quietly ignored (rule 3).
fn explore_env<'e>(
    open: blaze_run::viewer::OpenExplore,
    telemetry: Telemetry<'e>,
    vars: &mut GuardedVec<'_, (&'e str, &'e str)>,
) -> Result<(), OwnError> {
    match (open, telemetry) {
        (_, Telemetry::On(path)) => {
            vars.push((blaze_launch::telemetry::VAR, path));
            if open == blaze_run::viewer::OpenExplore::Open {
                vars.push(("BLAZE_LAUNCH_EXPLORE", "1"));
            }
            Ok(())
        }
        (blaze_run::viewer::OpenExplore::No, Telemetry::Comptime | Telemetry::Restricted | Telemetry::DisabledByEnv) => Ok(()),
        (blaze_run::viewer::OpenExplore::Open, Telemetry::Restricted) => {
            Err(OwnError::OpenWithoutTelemetry { why: "Sandboxed runs disable telemetry" })
        }
        (blaze_run::viewer::OpenExplore::Open, Telemetry::Comptime) => {
            Err(OwnError::OpenWithoutTelemetry { why: "A compile-time entry emits no telemetry" })
        }
        (blaze_run::viewer::OpenExplore::Open, Telemetry::DisabledByEnv) => {
            Err(OwnError::OpenWithoutTelemetry { why: "`BLAZE_NO_TELEMETRY` turned live telemetry off" })
        }
    }
}

/// Returns `true` when `(name, value)` is a capability shorthand pair (e.g. `fs=ro:.`,
/// `net=example.com:443`, `time=1700000000`) intended for `__BLAZE_GRANTS` rather than a
/// `bstd` hosted `<param>=whole` grant.
fn is_capability_grant_pair(name: &str, value: &str) -> bool {
    const WHOLE: &str = bstd::grant::Kind::Whole("").name();
    value != WHOLE
        || matches!(
            name,
            "all" | "fs" | "fs-read" | "fs-write" | "net" | "env" | "env-write" | "proc" | "time"
        )
}

/// Set the launcher's entry and grants together. Hosted entries receive
/// `BLAZE_LAUNCH_GRANTS` even when empty. Other forms reject grants by count.
#[expect(clippy::too_many_arguments, reason = "the environment's one home: each argument one part of it")]
fn start_env<'e>(
    env: impl Iterator<Item = (&'e str, &'e str)>,
    store: &'e str,
    entry: &'e str,
    form: EntryForm,
    grants: &'e [(&'e str, &'e str)],
    granted: &'e mut [u8; MOST_BYTES],
    frame: &Frame,
    out: &mut GuardedVec<'_, (&'e str, &'e str)>,
) -> Result<(), OwnError> {
    let value = match form {
        EntryForm::Hosted => {
            let mut pairs = GuardedVec::with_capacity_in(grants.len(), Alloc::of(frame));
            for (at, &(name, value)) in grants.iter().enumerate() {
                if is_capability_grant_pair(name, value) {
                    continue;
                }
                pairs.push(host_grant(at + 1, name, value).map_err(OwnError::HostGrant)?);
            }
            Some(&*grants::format(&pairs, granted).map_err(OwnError::Grants)?)
        }
        EntryForm::Unit | EntryForm::CMain | EntryForm::Comptime => {
            let hosted_count = grants.iter().filter(|&&(name, value)| !is_capability_grant_pair(name, value)).count();
            if hosted_count > 0 {
                return Err(OwnError::GrantsNotHosted { count: hosted_count, form });
            }
            None
        }
    };
    run_parent::launch_env(env, store, entry, value, out);
    Ok(())
}

/// Applies `__BLAZE_GRANTS=<wire>` onto the child's environment `vars` when `grants_wire` is
/// `Some`, stripping any inherited `__BLAZE_GRANTS` first so ambient environment values can
/// never override explicit `--grant`/`--grants` flags or remote-checkout fail-closed `"1:"`.
fn apply_blaze_grants<'e>(
    vars: &mut GuardedVec<'_, (&'e str, &'e str)>,
    grants_wire: Option<&'e str>,
) {
    let Some(wire) = grants_wire else {
        return;
    };
    vars.retain(|(k, _)| *k != crate::grant_spec::VAR);
    vars.push((crate::grant_spec::VAR, wire));
}

/// Maximum direct callees probed from CAS per Tier-1 opt dispatch to warm [`BlzlirBodyCache`] (Rule 18).
const MAX_TIER1_CALLEE_PROBES: usize = 32;
/// Secondary CAS pointer domain mapping `(symbol, base_code_key, producer, isa, features)` to a
/// persisted `BLZLIR03` record so warm `BZEX01` runs hit `BLZLIR03` in O(1) with zero front-end work.
const BLZLIR_BASE_PTR_DOMAIN: &str = "blaze-cli blzlir by base key 1";

/// Deterministic CAS pointer key from `(symbol, base_key, producer, isa, features)` to a
/// persisted `BLZLIR03` record (Rule 21: covers schema, producer, target ISA/features, symbol, and
/// full `-O0` base code key).
fn blzlir_base_ptr_key(
    symbol: [u8; 32],
    base_key: [u8; 32],
    producer: LtoProducerId,
    isa: Isa,
    features: u64,
) -> CasKey {
    let os_byte = isa.os.tier().key_byte();
    let mut h = Hasher::new(BLZLIR_BASE_PTR_DOMAIN);
    h.part(&blaze_lir::persist::SCHEMA.0.0);
    h.part(&symbol);
    h.part(&base_key);
    h.part(producer.as_bytes());
    h.part(&[os_byte, u8::from(isa.lse)]);
    h.part(&features.to_le_bytes());
    CasKey(h.finish())
}

/// Looks up a persisted `BLZLIR03` payload in CAS via [`blzlir_base_ptr_key`] without touching
/// the front end or `BodyIds` (works on 100% warm `BZEX01` runs in O(1)).
fn load_blzlir_by_base_key<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_key: [u8; 32],
    producer: LtoProducerId,
    isa: Isa,
    features: u64,
) -> Option<(&'m [u8], CasKey, CasKey)> {
    let ptr = blzlir_base_ptr_key(symbol, base_key, producer, isa, features);
    let tag = ReservedTag::Code.tag();
    let rec = match lent.pointed(tag, &ptr) {
        Ok(Some(rec)) => rec,
        Ok(None) => return None,
        Err(why) => {
            bstd::error::ignored(why, Ignore::OptionalOptCas);
            return None;
        }
    };
    let held = match lent.get(&rec) {
        Ok(Some(held)) => held,
        Ok(None) => return None,
        Err(why) => {
            bstd::error::ignored(why, Ignore::OptionalOptCas);
            return None;
        }
    };
    held.bytes.starts_with(BUILT_LIR_CACHE_MAGIC).then_some((held.bytes, ptr, rec))
}

/// Portable baseline [`ExportLtoMachine`] for `isa` (no M4-only extensions like SME/SME2/CSSC/SHA3)
/// so `TRUSTED_BUILDER` publishes `Namespace::PUBLIC` opt records usable on every machine of the
/// target OS/ISA without SIGILL, while developer machines still hit them via [`load_opt_cas_for_machine`].
pub(crate) fn portable_opt_machine(isa: Isa) -> ExportLtoMachine {
    let mut machine = export_machine(isa);
    if isa.arch == blaze_emit::Arch::X86_64 {
        machine.features = ExportLtoMachine::X64_LEVEL;
        return machine;
    }
    machine.features = (if isa.lse { ExportLtoMachine::LSE } else { 0 })
        | (if isa.os == Os::MacOs { ExportLtoMachine::DOTPROD | ExportLtoMachine::CRC32 } else { 0 });
    machine
}

/// Wraps a [`Front`] to:
/// 1. Serve CAS-cached opt `CodeRecord`s on first `Need` BEFORE falling back to `-O0` baseline
///    entries (`Front::opt_record_for`), keeping crash trap decoding working (`Front::read_opt_record`);
/// 2. Persist side-car `BLZLIR03` captured during `Up::Need` / prefetch compilation into CAS under
///    both `LirKeyCtx::key_for` and `blzlir_base_ptr_key` so background opt tier-up hits in O(1)
///    with zero front-end work.
pub(crate) struct TierUpFront<'a, 'l, F, D: Driver> {
    inner: F,
    /// Only a fixed source snapshot may publish optimized records from startup keys.
    live: bool,
    lent: &'l Lent<D, StoreAlloc>,
    isa: Isa,
    machine: ExportLtoMachine,
    producer: LtoProducerId,
    blzlir_keys: RefCell<ByHash<[u8; 32], [u8; 32], Alloc<'a>>>,
    captured_blzlir_keys: RefCell<Covariant<'a, CapVec<CasKey>>>,
    deferred_error: RefCell<Option<ParentError>>,
    has_personality: Cell<bool>,
    loaded_opt_records: RefCell<ByHash<[u8; 32], &'l [u8], Alloc<'a>>>,
    loaded_opt_keys: RefCell<Covariant<'a, CapVec<(CasKey, CasKey)>>>,
    loaded_opt_symbols: RefCell<ByHash<[u8; 32], (), Alloc<'a>>>,
    opt_rejected_dependency: Cell<u32>,
    opt_rejected_target: Cell<u32>,
    opt_malformed: Cell<u32>,
}

impl<'a, 'l, F, D: Driver> TierUpFront<'a, 'l, F, D> {
    pub(crate) fn new(
        inner: F,
        lent: &'l Lent<D, StoreAlloc>,
        isa: Isa,
        machine: ExportLtoMachine,
        producer: LtoProducerId,
        alloc: Alloc<'a>,
    ) -> TierUpFront<'a, 'l, F, D> {
        TierUpFront {
            inner,
            live: false,
            lent,
            isa,
            machine,
            producer,
            blzlir_keys: RefCell::new(ByHash::new_in(alloc)),
            captured_blzlir_keys: RefCell::new(Covariant::new(CapVec::new(), alloc)),
            deferred_error: RefCell::default(),
            has_personality: Cell::new(false),
            loaded_opt_records: RefCell::new(ByHash::new_in(alloc)),
            loaded_opt_keys: RefCell::new(Covariant::new(CapVec::new(), alloc)),
            loaded_opt_symbols: RefCell::new(ByHash::new_in(alloc)),
            opt_rejected_dependency: Cell::new(0),
            opt_rejected_target: Cell::new(0),
            opt_malformed: Cell::new(0),
        }
    }

    fn cached_opt(
        &self,
        symbol: [u8; 32],
        key: CodeKey,
        baseline: impl Fn(&[u8; 32]) -> Option<[u8; 32]>,
        selected_deps: Option<&mut Covariant<'_, CapVec<([u8; 32], [u8; 32])>>>,
        roots: &mut Covariant<'_, CapVec<(CasKey, CasKey)>>,
    ) -> Result<Option<VerifiedRecordBytes<'l>>, ParentError> {
        let alloc = roots.get().1;
        match load_opt_cas_for_machine_with_deps(
            self.lent, symbol, key.0.0, self.isa, self.machine.features, self.producer(),
            baseline, selected_deps, roots, alloc,
        ).map_err(ParentError::OptStore)? {
            OptLookup::Hit((ptr, rec, bytes)) => {
                with alloc = alloc { roots.push((ptr, rec)); }
                Ok(Some(bytes))
            }
            OptLookup::Miss => Ok(None),
            OptLookup::RejectedDependency => {
                self.opt_rejected_dependency.set(self.opt_rejected_dependency.get().saturating_add(1));
                Ok(None)
            }
            OptLookup::Malformed => {
                self.opt_malformed.set(self.opt_malformed.get().saturating_add(1));
                Ok(None)
            }
        }
    }

    fn blzlir_key(&self, symbol: &[u8; 32]) -> Option<[u8; 32]> {
        self.blzlir_keys.borrow().get(symbol).copied()
    }

    fn producer(&self) -> LtoProducerId {
        self.producer
    }

    pub(crate) fn is_opt_served_on_first_need(&self, symbol: &[u8; 32]) -> bool {
        self.loaded_opt_symbols.borrow().contains_key(symbol)
    }

    pub(crate) fn loaded_opt_count(&self) -> usize {
        self.loaded_opt_symbols.borrow().len()
    }

    fn collect_loaded_opt_keys<'id>(
        &self,
        out: &mut Covariant<'_, CapVec<(CasKey, CasKey)>>,
        tiers: &mut SymbolTierTable<'id, '_>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) {
        for &(ptr, rec) in self.loaded_opt_keys.borrow().iter() {
            // First-need reads may predate a replacement staged by the worker.
            if !tiers.opt_bindings.contains_key(&ptr.0) {
                tiers.bind_opt(alloc, ptr, rec);
            }
            with alloc = out.get().1 { out.push((ptr, rec)); }
        }
    }

    fn collect_captured_blzlir_keys(&self, out: &mut Covariant<'_, CapVec<CasKey>>) {
        for &key in self.captured_blzlir_keys.borrow().iter() {
            with alloc = out.get().1 { out.push(key); }
        }
    }

    fn defer_error(&self, why: ParentError) {
        let slot = &mut *self.deferred_error.borrow_mut();
        match *slot {
            None => *slot = Some(why),
            Some(_) => bstd::error::ignored(why, Ignore::AfterFirstTierFailure),
        }
    }

    fn persist_blzlir_bytes(&self, symbol: CodeSymbol, base_key: [u8; 32], lir_key: [u8; 32], lir_bytes: &[u8]) {
        if !lir_bytes.starts_with(BUILT_LIR_CACHE_MAGIC) {
            return;
        }
        let cas_key = CasKey(ContentId(lir_key));
        let tag = ReservedTag::Code.tag();
        match self.lent.put(&cas_key, Namespace::LOCAL, tag, lir_bytes) {
            Ok(_) => {
                let mut keys = self.captured_blzlir_keys.borrow_mut();
                with alloc = keys.get().1 { keys.push(cas_key); }
                let base_ptr = blzlir_base_ptr_key(symbol.0, base_key, self.producer, self.isa, self.machine.features);
                match self.lent.point(tag, &base_ptr, &cas_key) {
                    Ok(_) => with alloc = keys.get().1 { keys.push(base_ptr); },
                    Err(why) => self.defer_error(ParentError::OptStore(why)),
                }
            }
            Err(why) => self.defer_error(ParentError::OptStore(why)),
        }
    }
}

impl<F: Publication, D: Driver> Publication for TierUpFront<'_, '_, F, D> {
    fn for_verified_publication(
        &mut self, symbol: [u8; 32], record: blaze_tier::record::VerifiedRecordBytes<'_>, no_personality: bool,
        values: &mut Covariant<'_, CapVec<u8>>,
    ) -> Result<bool, ParentError> {
        self.inner.for_verified_publication(symbol, record, no_personality, values)
    }

    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
        self.inner.for_publication(symbol, record, no_personality, values)
    }
}

impl<F: Front, D: Driver> Front for TierUpFront<'_, '_, F, D> {
    type Start = F::Start;
    type Ids = F::Ids;
    type Maker = F::Maker;

    fn start(&mut self) -> Result<Self::Start, ParentError> {
        self.inner.start()
    }

    fn ids(&mut self) -> Result<Self::Ids, ParentError> {
        self.inner.ids()
    }

    fn maker(&mut self, start: &Self::Start, ids: &Self::Ids) -> Result<Self::Maker, ParentError> {
        self.inner.maker(start, ids)
    }

    fn form(&self) -> &dyn Form {
        self.inner.form()
    }

    fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
        self.inner.record_of(entry)
    }

    fn statics_named(&self, entry: &[u8], out: &mut Covariant<'_, CapVec<WireSymbol>>) -> Result<(), EntryError> {
        self.inner.statics_named(entry, out)
    }

    fn each_vtable(&self, symbol: [u8; 32], entry: &[u8], each: &mut dyn FnMut(WireSymbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
        self.inner.each_vtable(symbol, entry, each)
    }

    fn path_of(&mut self, item: ItemKey) -> Option<std::boxed::Box<str>> {
        self.inner.path_of(item)
    }

    fn named(&mut self, maker: Option<&Self::Maker>, tabled: ItemKey, name: &[u8]) -> crate::run_fault::Named {
        self.inner.named(maker, tabled, name)
    }

    fn site_shown(&mut self, maker: Option<&Self::Maker>, item: ItemKey, site: u32) -> Option<crate::run_fault::SiteShown> {
        self.inner.site_shown(maker, item, site)
    }

    fn watch(&self) -> &dyn Watch {
        self.inner.watch()
    }

    fn set_local_enclosers(&self, maker: &mut Self::Maker, enclosers: crate::test_drive::suite_cache::LocalEnclosers) {
        self.inner.set_local_enclosers(maker, enclosers);
    }

    fn record_made(
        &self,
        maker: &mut Self::Maker,
        ids: &Self::Ids,
        symbol: CodeSymbol,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
        under: CodeKey,
        builder: &Builder,
    ) {
        // Cold Tier-0 compiles do NOT eagerly deep-clone/encode/persist `BLZLIR03` into CAS:
        // Tier-1 opt workers lower LIR on demand ONLY for hot functions promoted past
        // `TIER_UP_CALL_THRESHOLD` (or proactive PGO), persisting `BLZLIR03` once there.
        self.inner.record_made(maker, ids, symbol, tabled, name, entry, under, builder);
    }

    fn record_verified(
        &self,
        maker: &mut Self::Maker,
        ids: &Self::Ids,
        key: CodeKey,
        under: CodeKey,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
    ) {
        self.inner.record_verified(maker, ids, key, under, tabled, name, entry);
    }

    fn deferred_verify_parts<'m>(
        &self,
        maker: &'m mut Self::Maker,
    ) -> Option<(&'m mut crate::test_cache::VerifiedCache, &'m blaze_ladder::front2::program::lazy::SharedLazyFront)> {
        self.inner.deferred_verify_parts(maker)
    }

    fn verified_closed_contents<'v>(&self, alloc: Alloc<'v>) -> crate::test_cache::VerifiedClosedContents<'v> {
        self.inner.verified_closed_contents(alloc)
    }

    fn take_verified(&mut self, maker: Option<&mut Self::Maker>) -> Option<crate::test_cache::VerifiedCache> {
        self.inner.take_verified(maker)
    }

    fn opt_record_for<'b>(
        &mut self,
        symbol: WireSymbol,
        base_key: CodeKey,
        baseline: &dyn Fn(&[u8; 32]) -> Option<[u8; 32]>,
        _out: &'b mut Covariant<'_, CapVec<u8>>,
    ) -> Result<Option<VerifiedRecordBytes<'b>>, ParentError>
    where
        Self: 'b,
    {
        if self.live {
            return Ok(None);
        }
        let Some(proof) = self.cached_opt(symbol.0, base_key, baseline, None, &mut self.loaded_opt_keys.borrow_mut())? else {
            return Ok(None);
        };
        let bytes = proof.bytes();
        self.loaded_opt_records.borrow_mut().insert(blaze_blake3::hash(bytes), bytes);
        Ok(Some(proof))
    }

    fn opt_rejected_target(&self) {
        self.opt_rejected_target.set(self.opt_rejected_target.get().saturating_add(1));
    }

    fn opt_selected(&self, symbol: WireSymbol) {
        self.loaded_opt_symbols.borrow_mut().insert(symbol.0, ());
    }

    fn read_opt_record(&self, record: &blaze_launch::wire::RecordId, into: &mut bstd::mem::Bytes<'_>) -> bool {
        let map = self.loaded_opt_records.borrow();
        if let Some(&bytes) = map.get(&record.0) {
            into.clear();
            return into.try_extend(bytes).is_ok();
        }
        false
    }

    fn item_text_bytes(&mut self, item: ItemKey) -> Option<usize> {
        self.inner.item_text_bytes(item)
    }

    fn clock(&self) -> Option<blaze_core::wait::Monotonic> {
        self.inner.clock()
    }

    fn top_compile_alloc(&self) -> Option<blaze_own::SharedAlloc<'static>> {
        self.inner.top_compile_alloc()
    }

    fn maker_stats(&self, maker: &Self::Maker) -> (u64, u64, u64) {
        self.inner.maker_stats(maker)
    }

    fn take_last_make(&self, maker: &mut Self::Maker) -> Option<blaze_ladder::run::make_one::MakeSizes> {
        self.inner.take_last_make(maker)
    }

    fn persist_captured_lir(&self, ids: &Self::Ids, symbol: CodeSymbol, tabled: ItemKey, under: CodeKey, lir: &[u8]) {
        if let Some(body) = ids.body_check(tabled).filter(|body| !body.reads.is_empty()) {
            let key = LirKeyCtx::from_body(self.producer, self.machine, symbol, body).key_for(under);
            self.persist_blzlir_bytes(symbol, under.0.0, key, lir);
            self.blzlir_keys.borrow_mut().insert(symbol.0, key);
        }
    }
}

/// Resolves late-bound `core::panic::Location` source-position values for an opt `CodeRecord`
/// into `out` via `lazy.resolve_opt_positions`. Returns `true` immediately with `out` empty when
/// `view.positions() == 0` (zero `names()` work). Unresolved positions decline publication.
fn resolve_opt_values_in<'r, 'a, 'm, F: Front, StoreD: Driver>(
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    symbol: [u8; 32],
    opt_bytes: VerifiedRecordBytes<'_>,
    out: &mut Covariant<'_, CapVec<u8>>,
) -> Result<bool, ParentError> {
    let view = read_preverified(opt_bytes).map_err(|why| ParentError::Decode { symbol, why })?;
    out.clear();
    let count = view.position_slots();
    if count == 0 {
        return Ok(true);
    }
    let Some(want_bytes) = count.checked_mul(4) else {
        return Ok(false);
    };
    lazy.resolve_opt_positions(symbol, opt_bytes, out)?;
    if out.len() != want_bytes {
        out.clear();
        return Ok(false);
    }
    Ok(true)
}

/// Invalidate images that could have recorded a transient dispatch failure
/// as a permanent no-tierup decision.
fn checked_opt_image_key(
    producer: LtoProducerId,
    features: u64,
    key: crate::boot_image::ImageKey,
) -> crate::boot_image::ImageKey {
    let mut hash = Hasher::new("blaze-cli admitted warm boot image 4");
    hash.id(&key.0).part(producer.as_bytes()).part(&features.to_le_bytes());
    crate::boot_image::ImageKey(hash.finish())
}

/// Per-symbol tiering flags packed into 1 byte per row of [`SymbolTierTable`].
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
struct SymbolTierFlags(u8);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SymbolTierFlags>() == 1);

impl SymbolTierFlags {
    const EMPTY: Self = Self(0);
    /// Loaded at opt tier from the warm-boot slab.
    const LOADED_OPT: Self = Self(1 << 0);
    /// Loaded with `SLOT_FLAG_NO_TIERUP` from the warm-boot slab.
    const LOADED_NO_TIERUP: Self = Self(1 << 1);
    /// Newly found non-tierable or byte-identical to `-O0` during this run.
    const NEWLY_NO_TIERUP: Self = Self(1 << 2);
    /// Has a promoted opt payload in `SymbolTierTable::promoted`.
    const HAS_PROMOTED: Self = Self(1 << 3);
    const ALL: Self = Self(
        Self::LOADED_OPT.bits()
            | Self::LOADED_NO_TIERUP.bits()
            | Self::NEWLY_NO_TIERUP.bits()
            | Self::HAS_PROMOTED.bits(),
    );

    const fn from_bits(bits: u8) -> Option<Self> {
        let flags = Self::from_bits_truncate(bits);
        if flags.bits() == bits { Some(flags) } else { None }
    }

    const fn from_bits_truncate(bits: u8) -> Self {
        Self(bits & Self::ALL.bits())
    }

    const fn bits(self) -> u8 {
        self.0
    }

    const fn is_empty(self) -> bool {
        self.0 == 0
    }

    const fn contains(self, flags: Self) -> bool {
        self.0 & flags.0 == flags.0
    }
}

impl core::ops::BitOr for SymbolTierFlags {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

impl core::ops::BitOrAssign for SymbolTierFlags {
    fn bitor_assign(&mut self, rhs: Self) {
        *self = *self | rhs;
    }
}

impl core::ops::BitAnd for SymbolTierFlags {
    type Output = Self;

    fn bitand(self, rhs: Self) -> Self {
        Self(self.0 & rhs.0)
    }
}

impl core::ops::BitAndAssign for SymbolTierFlags {
    fn bitand_assign(&mut self, rhs: Self) {
        *self = *self & rhs;
    }
}

const PROMOTED_NONE: usize = usize::MAX;

type SymbolTierCols = Soa<([u8; 32], SymbolTierFlags, u64, u32, u32, usize)>;
const TIER_SYMBOL: usize = 0;
const TIER_FLAGS: usize = 1;
const TIER_WEIGHT: usize = 2;
const TIER_HEAT: usize = 3;
const TIER_CALLS: usize = 4;
const TIER_PROMOTED: usize = 5;

/// A single index for tiering and PGO, with sparse storage for promoted code.
#[blaze::linear]
struct SymbolTierTable<'id, 't> {
    index: CapMap<[u8; 32], usize, BuildKeyHasher>,
    _brand: blaze_own::Brand<'id>,
    cols: SymbolTierCols,
    promoted: CapVec<OptPromoted<'t>>,
    promoted_inlined: CapVec<[u8; 32]>,
    // Only the delta from the authenticated base. Keep the full GC root log separately.
    opt_bindings: LtHashMap,
    pgo_count: u32,
    loaded_opt_count: u32,
    cas_replayed: u32,
    // None retains ordinary PGO planning for wire, closed and rebuilt launches.
    overlay: Option<BootOverlay>,
    // Only rows touched by this guest participate in exit work.
    changed_rows: CapVec<usize>,
    heated_rows: CapVec<usize>,
    wrote_new_opt: bool,
    // Let the child finish and drain all workers before reporting the first failed save.
    opt_save_error: Option<LentError>,
}

impl<'id, 't> SymbolTierTable<'id, 't> {
    fn new() -> Self {
        Self {
            index: CapMap::with_hasher(BuildKeyHasher::default()),
            _brand: blaze_own::Brand::PHANTOM,
            cols: SymbolTierCols::new(),
            promoted: CapVec::new(),
            promoted_inlined: CapVec::new(),
            opt_bindings: LtHashMap::new(),
            pgo_count: 0,
            loaded_opt_count: 0,
            cas_replayed: 0,
            overlay: None,
            changed_rows: CapVec::new(),
            heated_rows: CapVec::new(),
            wrote_new_opt: false,
            opt_save_error: None,
        }
    }

    fn bind_opt(&mut self, alloc: &BrandedAlloc<'id, Alloc<'_>>, ptr: CasKey, rec: CasKey) {
        with alloc = *alloc.alloc() { self.opt_bindings.insert(ptr.0, rec.0); }
    }

    fn bind_opts(&mut self, alloc: &BrandedAlloc<'id, Alloc<'_>>, added: &[(CasKey, CasKey)]) {
        for &(ptr, rec) in added {
            self.bind_opt(alloc, ptr, rec);
        }
    }

    /// Both drain paths stop saving after the first failure, but continue processing outcomes.
    fn save_opt(&mut self, symbol: [u8; 32], save: impl FnOnce() -> Result<bool, LentError>) {
        if self.opt_save_error.is_some() {
            return;
        }
        match save() {
            Ok(cache_changed) => {
                self.wrote_new_opt |= cache_changed;
                // A saved result can outlive a failed live dispatch.
                if let Some(overlay) = self.overlay.as_mut().filter(|_| cache_changed) {
                    overlay.insert(symbol);
                }
            }
            Err(why) => match self.opt_save_error {
                None => self.opt_save_error = Some(why),
                Some(_) => bstd::error::ignored(why, Ignore::AfterFirstTierFailure),
            },
        }
    }

    #[inline]
    fn row_of(&self, sym: &[u8; 32]) -> Option<usize> {
        self.index.get(sym).copied()
    }

    #[inline]
    fn ensure_row(&mut self, alloc: &BrandedAlloc<'id, Alloc<'_>>, sym: [u8; 32]) -> usize {
        if let Some(&idx) = self.index.get(&sym) {
            return idx;
        }
        let idx = self.cols.len();
        with alloc = *alloc.alloc() {
            self.cols.push((sym, SymbolTierFlags::EMPTY, 0, 0, 0, PROMOTED_NONE));
            self.index.insert(sym, idx);
        }
        idx
    }

    fn set_pgo_weight(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
        sym: [u8; 32],
        weight: u64,
    ) {
        if weight == 0 {
            return;
        }
        let row = self.ensure_row(alloc, sym);
        let prev = self.cols.column::<TIER_WEIGHT>()[row];
        if prev == 0 {
            self.pgo_count = self.pgo_count.saturating_add(1);
        }
        self.cols.column_mut::<TIER_WEIGHT>()[row] = weight;
    }

    #[inline]
    fn has_pgo_weights(&self) -> bool {
        self.pgo_count > 0
    }

    fn weights(&self) -> Option<&dyn PgoWeights> {
        self.has_pgo_weights().then_some::<&dyn PgoWeights>(self)
    }

    #[inline]
    fn pgo_weight(&self, sym: &[u8; 32]) -> u64 {
        self.row_of(sym).map_or(0, |r| self.cols.column::<TIER_WEIGHT>()[r])
    }

    fn mark_loaded_opt(&mut self, alloc: &BrandedAlloc<'id, Alloc<'_>>, sym: [u8; 32]) {
        let row = self.ensure_row(alloc, sym);
        let flags = &mut self.cols.column_mut::<TIER_FLAGS>()[row];
        if !flags.contains(SymbolTierFlags::LOADED_OPT) {
            *flags |= SymbolTierFlags::LOADED_OPT;
            self.loaded_opt_count = self.loaded_opt_count.saturating_add(1);
        }
    }

    /// Ensure baseline compilation is distinguishable from an absent row without demoting opt code.
    fn record_fast_compiled(&mut self, alloc: &BrandedAlloc<'id, Alloc<'_>>, sym: [u8; 32]) {
        self.ensure_row(alloc, sym);
    }

    #[cfg(test)]
    fn active_tier(&self, sym: &[u8; 32]) -> Option<TierName> {
        let flags = self.cols.column::<TIER_FLAGS>()[self.row_of(sym)?];
        Some(if (flags & (SymbolTierFlags::LOADED_OPT | SymbolTierFlags::HAS_PROMOTED)).is_empty() {
            TierName::Fast
        } else {
            TierName::Optimizer
        })
    }

    #[inline]
    fn is_loaded_opt(&self, sym: &[u8; 32]) -> bool {
        self.row_of(sym).map_or(false, |r| self.cols.column::<TIER_FLAGS>()[r].contains(SymbolTierFlags::LOADED_OPT))
    }

    fn loaded_opt_len(&self) -> usize {
        bstd::int::idx(self.loaded_opt_count)
    }

    fn mark_loaded_no_tierup(&mut self, alloc: &BrandedAlloc<'id, Alloc<'_>>, sym: [u8; 32]) {
        let row = self.ensure_row(alloc, sym);
        self.cols.column_mut::<TIER_FLAGS>()[row] |= SymbolTierFlags::LOADED_NO_TIERUP;
    }

    fn mark_newly_no_tierup(&mut self, alloc: &BrandedAlloc<'id, Alloc<'_>>, sym: [u8; 32]) {
        let row = self.ensure_row(alloc, sym);
        let flags = &mut self.cols.column_mut::<TIER_FLAGS>()[row];
        if (*flags & (SymbolTierFlags::LOADED_NO_TIERUP | SymbolTierFlags::NEWLY_NO_TIERUP)).is_empty() {
            *flags |= SymbolTierFlags::NEWLY_NO_TIERUP;
            if !flags.contains(SymbolTierFlags::HAS_PROMOTED) {
                with alloc = *alloc.alloc() { self.changed_rows.push(row); }
            }
        }
    }

    #[inline]
    fn should_skip_tier_up(&self, sym: &[u8; 32]) -> bool {
        self.row_of(sym)
            .map_or(false, |r| !(self.cols.column::<TIER_FLAGS>()[r] & SymbolTierFlags::ALL).is_empty())
    }

    fn record_promoted(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
        sym: [u8; 32],
        record_id: [u8; 32],
        code_bytes: VerifiedRecordBytes<'t>,
        inlined_callees: &[[u8; 32]],
    ) {
        let prom = OptPromoted {
            record_id,
            code_bytes,
            inlined_start: self.promoted_inlined.len(),
            inlined_len: inlined_callees.len(),
        };
        with alloc = *alloc.alloc() { self.promoted_inlined.extend_from_slice(inlined_callees); }
        let row = self.ensure_row(alloc, sym);
        if let Some(overlay) = self.overlay.as_mut() {
            overlay.insert(sym);
        }
        let pidx = self.cols.column::<TIER_PROMOTED>()[row];
        if pidx == PROMOTED_NONE {
            let new_idx = self.promoted.len();
            with alloc = *alloc.alloc() { self.promoted.push(prom); }
            self.cols.column_mut::<TIER_PROMOTED>()[row] = new_idx;
            let flags = &mut self.cols.column_mut::<TIER_FLAGS>()[row];
            if !flags.contains(SymbolTierFlags::NEWLY_NO_TIERUP) {
                with alloc = *alloc.alloc() { self.changed_rows.push(row); }
            }
            *flags |= SymbolTierFlags::HAS_PROMOTED;
        } else {
            self.promoted.as_mut_slice()[pidx] = prom;
        }
    }

    #[inline]
    fn promoted_of(&self, sym: &[u8; 32]) -> Option<PromotedOpt<'_, 't>> {
        let row = self.row_of(sym)?;
        let pidx = *self.cols.column::<TIER_PROMOTED>().get(row)?;
        if pidx == PROMOTED_NONE {
            return None;
        }
        let prom = self.promoted.as_slice().get(pidx)?;
        let start = prom.inlined_start;
        Some(PromotedOpt {
            record_id: prom.record_id,
            code_bytes: prom.code_bytes,
            inlined_callees: self.promoted_inlined.as_slice().get(start..start.checked_add(prom.inlined_len)?)?,
        })
    }

    #[inline]
    fn promoted_len(&self) -> usize {
        self.promoted.len()
    }

    fn record_heat(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
        sym: [u8; 32],
        calls: u32,
    ) {
        if calls == 0 {
            return;
        }
        let row = self.ensure_row(alloc, sym);
        let slot = &mut self.cols.column_mut::<TIER_HEAT>()[row];
        if *slot == 0 {
            with alloc = *alloc.alloc() { self.heated_rows.push(row); }
        }
        if calls > *slot {
            *slot = calls;
        }
    }

    fn record_call_count(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
        sym: [u8; 32],
        calls: u32,
    ) {
        self.record_heat(alloc, sym, calls);
        if let Some(row) = self.row_of(&sym) {
            let count = &mut self.cols.column_mut::<TIER_CALLS>()[row];
            *count = (*count).max(calls);
        }
    }

    #[cfg(test)]
    #[inline]
    fn observed_heat(&self, sym: &[u8; 32]) -> u32 {
        self.row_of(sym).map_or(0, |r| self.cols.column::<TIER_HEAT>()[r])
    }

    #[cfg(test)]
    #[inline]
    fn is_newly_no_tierup(&self, sym: &[u8; 32]) -> bool {
        self.row_of(sym)
            .map_or(false, |r| self.cols.column::<TIER_FLAGS>()[r].contains(SymbolTierFlags::NEWLY_NO_TIERUP))
    }

    fn any_new_hot(&self, call_threshold: u32, pgo_threshold: u64) -> bool {
        let heats = self.cols.column::<TIER_HEAT>();
        let weights = self.cols.column::<TIER_WEIGHT>();
        for &i in self.heated_rows.as_slice() {
            if heats[i] >= call_threshold && weights[i] < pgo_threshold {
                return true;
            }
        }
        false
    }

    fn for_each_no_tierup(&self, mut f: impl FnMut([u8; 32])) {
        let syms = self.cols.column::<TIER_SYMBOL>();
        let flags = self.cols.column::<TIER_FLAGS>();
        let mask = SymbolTierFlags::LOADED_NO_TIERUP | SymbolTierFlags::NEWLY_NO_TIERUP;
        for i in 0..self.cols.len() {
            if !(flags[i] & mask).is_empty() {
                f(syms[i]);
            }
        }
    }

    fn for_each_promoted(&self, mut f: impl FnMut([u8; 32])) {
        let syms = self.cols.column::<TIER_SYMBOL>();
        let flags = self.cols.column::<TIER_FLAGS>();
        for &i in self.changed_rows.as_slice() {
            if flags[i].contains(SymbolTierFlags::HAS_PROMOTED) {
                f(syms[i]);
            }
        }
    }

    fn for_each_heat(&self, mut f: impl FnMut([u8; 32], u32)) {
        let syms = self.cols.column::<TIER_SYMBOL>();
        let heats = self.cols.column::<TIER_HEAT>();
        for &i in self.heated_rows.as_slice() {
            f(syms[i], heats[i]);
        }
    }

    fn for_each_counted_slot(&self, mut f: impl FnMut([u8; 32], u32)) {
        let syms = self.cols.column::<TIER_SYMBOL>();
        let calls = self.cols.column::<TIER_CALLS>();
        for &i in self.heated_rows.as_slice() {
            if calls[i] > 0 {
                f(syms[i], calls[i]);
            }
        }
    }

    #[blaze::consumes]
    fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.index.drop_with(*alloc.alloc());
        self.cols.drop_with(*alloc.alloc());
        self.promoted.drop_with(*alloc.alloc());
        self.promoted_inlined.drop_with(*alloc.alloc());
        self.opt_bindings.drop_with(*alloc.alloc());
        self.changed_rows.drop_with(*alloc.alloc());
        self.heated_rows.drop_with(*alloc.alloc());
    }
}

impl<'a, 'id, 't, 'b> DropWith<&'a BrandedAlloc<'id, Alloc<'b>>> for SymbolTierTable<'id, 't> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, Alloc<'b>>) {
        self.free(alloc);
    }
}

impl PgoWeights for SymbolTierTable<'_, '_> {
    fn is_empty(&self) -> bool {
        self.pgo_count == 0
    }

    fn weight(&self, sym: &[u8; 32]) -> u64 {
        self.pgo_weight(sym)
    }

    fn for_each(&self, f: &mut dyn FnMut([u8; 32], u64)) {
        let syms = self.cols.column::<TIER_SYMBOL>();
        let weights = self.cols.column::<TIER_WEIGHT>();
        for i in 0..self.cols.len() {
            if weights[i] > 0 {
                f(syms[i], weights[i]);
            }
        }
    }
}

/// Validate the rebuilt bytes before publishing them or installing any slots.
fn rebuilt_image<'b>(
    bytes: &'b [u8],
    entry_symbol: [u8; 32],
    geometry: crate::boot_image::Geometry,
    mismatch: &'static str,
) -> Result<crate::boot_image::ImageView<'b>, OwnError> {
    let view = crate::boot_image::ImageView::read(bytes).map_err(OwnError::BootImage)?;
    if view.header.entry_symbol != entry_symbol || view.header.geometry != geometry {
        return Err(OwnError::WarmPlan(mismatch));
    }
    Ok(view)
}

/// Authenticate the mapped bytes before trusting any slot or persisting its flags.
fn mapped_image(
    extent: Option<&(crate::boot_image::ImageKeys, blaze_core::Mapping)>,
    entry_symbol: [u8; 32],
    geometry: crate::boot_image::Geometry,
    closed: bool,
    checkpoint: Option<[u8; 32]>,
) -> Result<Option<(crate::boot_image::ImageKeys, crate::boot_image::ImageView<'_>)>, OwnError> {
    let Some((keys, mapping)) = extent else { return Ok(None) };
    let view = if checkpoint == Some(keys.record.0.0) {
        crate::boot_image::ImageView::reopen_record(mapping.bytes(), keys.record)
    } else {
        crate::boot_image::ImageView::verify_record(mapping.bytes(), keys.record)
    }.map_err(OwnError::BootImage)?;
    if view.header.entry_symbol != entry_symbol
        || view.header.geometry != geometry
        || (view.header.flags & crate::boot_image::FLAG_CLOSED_PREFIX != 0) != closed
    {
        return Err(OwnError::BootImage(crate::boot_image::BootImageError::BadSection {
            what: "entry, geometry or closed prefix disagrees with the launch descriptor",
        }));
    }
    Ok(Some((*keys, view)))
}

/// Compare the signature of overrides this image can actually bind. A partial
/// image cannot publish an omitted caller or an override targeting an omitted
/// static or callee, even if the complete start list names all of them.
fn image_matches_opt<'a>(
    view: &crate::boot_image::ImageView<'_>,
    overrides: &ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>>,
    alloc: Alloc<'a>,
    mut declarations: impl FnMut(start_list::Row) -> Result<Option<blaze_hash::ByHashSet<[u8; 32], Alloc<'a>>>, ParentError>,
) -> Result<bool, OwnError> {
    // The image seal authenticates the header and slots, but does not prove
    // that the sorted opt digest describes the admitted slot records.
    let mut signature = GuardedVec::with_capacity_in(overrides.len(), alloc);
    let mut slots_match = true;
    if !overrides.is_empty() {
        // Re-evaluate cold edges against the same baseline as the builder.
        // An old stub neither proves a declaration nor limits new targets.
        let bound = view.bound_symbols(alloc);
        let mut available = ByHash::with_capacity_in(view.static_count(), alloc);
        for index in 0..view.static_count() {
            let datum = view.static_entry(index).map_err(OwnError::BootImage)?;
            available.insert(datum.symbol, ());
        }
        for index in 0..view.slot_count() {
            let slot = view.slot(index);
            let symbol = slot.symbol;
            let Some(candidate) = overrides.get(&symbol) else { continue };
            if slot.code_off == crate::boot_image::NONE_U32
                || !candidate.inlined.iter().all(|(s, _)| bound.contains_key(s))
            {
                continue;
            }
            let code = read_preverified(candidate.code())
                .map_err(|why| OwnError::Parent(ParentError::Decode { symbol, why }))?;
            let cold = if run_parent::opt_functions_known(&code, |target| bound.contains_key(&target.0)) {
                None
            } else {
                declarations(candidate.baseline).map_err(OwnError::Parent)?
            };
            if crate::boot_image::admitted_opt(
                symbol, candidate, view.header.personality_slot != crate::boot_image::NONE_U32,
                |target| bound.contains_key(&target.0) || cold.as_ref().map_or(false, |set| set.contains(&target.0)),
                &available,
            ).map_err(OwnError::BootImage)?.is_some() {
                slots_match &= slot.flags & SLOT_FLAG_OPT != 0 && slot.record_id == candidate.record_id();
                signature.push((symbol, candidate.record_id()));
            }
        }
    }
    Ok(slots_match && u32::try_from(signature.len()) == Ok(view.header.opt_slot_count)
        && opt_digest_of(signature.as_mut_slice()) == view.header.opt_digest)
}

/// Slots without code are demand stubs. Keep the original order, keys, names and values
/// only for groups the image actually supplies.
fn attach_image<'id>(
    view: &crate::boot_image::ImageView<'_>,
    build: &mut BootImageBuild,
    groups: &mut Scratch<'_, start_list::TodayGroup<'_>>,
    needs: &mut Needs<'_>,
    tiers: &mut SymbolTierTable<'id, '_>,
    brand: &BrandedAlloc<'id, Alloc<'_>>,
    alloc: Alloc<'_>,
) -> Result<BootImageOutcome, OwnError> {
    let count = groups.len();
    // Needs checks exact membership, uniqueness and record identity. Only
    // partial images need a separate map to filter out omitted groups.
    if record_loaded_slot_flags(view, tiers, brand) != count {
        let bound = view.bound_symbols(alloc);
        let mut kept = 0;
        for read in 0..count {
            let group = groups[read];
            if bound.contains_key(&group.code().symbol.0) {
                groups[kept] = group;
                kept += 1;
            }
        }
        groups.truncate(kept);
    }
    build.omitted = count - groups.len();
    needs.load_boot_image(view, groups.as_slice()).map_err(OwnError::Parent)?;
    Ok(if build.built { BootImageOutcome::Rebuilt } else { BootImageOutcome::Reused })
}

/// Records symbols whose `BZEX01` slot carries [`SLOT_FLAG_OPT`] or [`SLOT_FLAG_NO_TIERUP`]
/// into `tier_table` so redundant tier-up requests and front-end boots are skipped in O(N) without
/// hashing `-O0` records.
fn record_loaded_slot_flags<'id>(
    view: &crate::boot_image::ImageView<'_>,
    tier_table: &mut SymbolTierTable<'id, '_>,
    brand_alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> usize {
    let mut bound = 0;
    for i in 0..view.slot_count() {
        let entry = view.slot(i);
        if entry.code_off != crate::boot_image::NONE_U32 {
            bound += 1;
        }
        if (entry.flags & SLOT_FLAG_OPT) != 0 {
            tier_table.mark_loaded_opt(brand_alloc, entry.symbol);
        } else if (entry.flags & SLOT_FLAG_NO_TIERUP) != 0 {
            tier_table.mark_loaded_no_tierup(brand_alloc, entry.symbol);
        }
    }
    bound
}

enum OptPointer {
    Code,
    InlinedCode,
    Dependencies,
}

impl OptPointer {
    fn hasher(self, symbol: [u8; 32], base_code_key: [u8; 32], isa: Isa, features: u64) -> Hasher {
        let (domain, tag) = match self {
            Self::Code => (OPT_CODE_KEY_DOMAIN, OPT_CODE_TAG),
            Self::InlinedCode => (OPT_CODE_KEY_DOMAIN, OPT_INLINED_CODE_TAG),
            Self::Dependencies => (OPT_DEPS_PTR_DOMAIN, OPT_INLINED_CODE_TAG),
        };
        let mut h = Hasher::new(domain);
        h.part(tag);
        h.part(&symbol);
        h.part(&base_code_key);
        let os_byte = isa.os.tier().key_byte();
        // The manifest wire format omits both the tier and the optional x86_64 part.
        match self {
            Self::Dependencies => {
                h.part(&[os_byte, u8::from(isa.lse)]);
            }
            Self::Code | Self::InlinedCode => {
                let tier_byte: u8 = match TierName::Optimizer {
                    TierName::Reference => 0,
                    TierName::Fast => 1,
                    TierName::Optimizer => 2,
                };
                h.part(&[os_byte, u8::from(isa.lse), tier_byte]);
                if isa.arch == blaze_emit::Arch::X86_64 {
                    h.part(b"x86_64");
                }
            }
        }
        h.part(&features.to_le_bytes());
        h
    }
}

/// Deterministic, input-complete CAS key for an opt-tiered `CodeRecord` (Rule 21),
/// covering `symbol`, the full `-O0` `base_code_key` (body, reads, ground types, edition,
/// settings, toolchain, producer), target OS/LSE, `features`, and `TierName::Optimizer`.
pub(crate) fn opt_ptr_key(symbol: [u8; 32], base_code_key: [u8; 32], isa: Isa, features: u64) -> CasKey {
    CasKey(OptPointer::Code.hasher(symbol, base_code_key, isa, features).finish())
}

/// Rule 21 input-complete CAS key for an opt-tiered `CodeRecord` that spliced cross-function
/// `inlined_callees` (`(callee_symbol, blzlir_digest)` pairs, sorted deterministically).
///
/// When `inlined_callees.is_empty()`, returns the exact [`opt_ptr_key`] (preserving compatibility
/// with non-inlined / R2-published `std` + `bstd` opt records). When non-empty, hashes
/// [`OPT_INLINED_CODE_TAG`] and every `(callee_symbol, blzlir_digest)` pair so any callee edit
/// produces a strictly distinct CAS key.
pub(crate) fn opt_ptr_key_with_inlined(
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    features: u64,
    inlined_callees: &[([u8; 32], [u8; 32])],
) -> CasKey {
    if inlined_callees.is_empty() {
        return opt_ptr_key(symbol, base_code_key, isa, features);
    }
    let mut h = OptPointer::InlinedCode.hasher(symbol, base_code_key, isa, features);
    let count_u32 = u32::try_from(inlined_callees.len()).unwrap_or(u32::MAX);
    h.part(&count_u32.to_le_bytes());
    for &(callee_sym, callee_digest) in inlined_callees {
        h.part(&callee_sym);
        h.part(&callee_digest);
    }
    CasKey(h.finish())
}

/// CAS pointer key to the `BZS1` inline-dependency manifest for `(symbol, base_code_key, isa, features)`.
pub(crate) fn opt_deps_ptr_key(
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    features: u64,
) -> CasKey {
    CasKey(OptPointer::Dependencies.hasher(symbol, base_code_key, isa, features).finish())
}

/// One verified cross-function callee dependency persisted in a `BZS1` opt inline-deps manifest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct OptInlinedDep {
    callee_sym: [u8; 32],
    callee_base_key: [u8; 32],
    callee_lir_digest: [u8; 32],
}

fn encode_opt_inlined_deps_in<'a>(deps: &[OptInlinedDep], alloc: Alloc<'a>) -> Option<AVec<'a, u8>> {
    if deps.is_empty() || deps.len() > MAX_OPT_INLINED_DEPS {
        return None;
    }
    let count = u32::try_from(deps.len()).ok()?;
    let total = 8usize.checked_add(deps.len().checked_mul(96)?)?;
    let mut out: AVec<'a, u8> = Vec::with_capacity_in(total, alloc);
    out.extend_from_slice(&OPT_INLINED_DEPS_MAGIC);
    out.extend_from_slice(&count.to_le_bytes());
    for d in deps {
        out.extend_from_slice(&d.callee_sym);
        out.extend_from_slice(&d.callee_base_key);
        out.extend_from_slice(&d.callee_lir_digest);
    }
    Some(out)
}

fn decode_opt_inlined_deps_in<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<AVec<'a, OptInlinedDep>> {
    if bytes.len() < 8 || bytes[0..4] != OPT_INLINED_DEPS_MAGIC {
        return None;
    }
    let count = usize::try_from(u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]])).ok()?;
    if count == 0 || count > MAX_OPT_INLINED_DEPS {
        return None;
    }
    let expected = 8usize.checked_add(count.checked_mul(96)?)?;
    if bytes.len() != expected {
        return None;
    }
    let mut out: AVec<'a, OptInlinedDep> = Vec::with_capacity_in(count, alloc);
    let mut cur = 8usize;
    for _ in 0..count {
        let mut callee_sym = [0u8; 32];
        let mut callee_base_key = [0u8; 32];
        let mut callee_lir_digest = [0u8; 32];
        callee_sym.copy_from_slice(&bytes[cur..cur + 32]);
        callee_base_key.copy_from_slice(&bytes[cur + 32..cur + 64]);
        callee_lir_digest.copy_from_slice(&bytes[cur + 64..cur + 96]);
        cur += 96;
        out.push(OptInlinedDep { callee_sym, callee_base_key, callee_lir_digest });
    }
    Some(out)
}

/// Persists an opt `CodeRecord` into CAS, incorporating `inlined_callees` into the Rule 21 key
/// and writing a verified `BZS1` dep-manifest whenever cross-function callees were spliced.
/// Roots all pairs and reports whether the code or its dependency manifest changed.
#[expect(clippy::too_many_arguments, reason = "Rule 21 opt CAS save over lent, key inputs, inlined callees, base-key lookup, and root accumulator")]
fn save_opt_cas_with_inlined<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_key: [u8; 32],
    isa: Isa,
    features: u64,
    code_bytes: &[u8],
    inlined_callees: &[([u8; 32], [u8; 32])],
    mut base_key_of: impl FnMut(&[u8; 32]) -> Option<[u8; 32]>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'_>>,
    alloc: Alloc<'_>,
) -> Result<bool, LentError> {
    if inlined_callees.is_empty() {
        let ptr = opt_ptr_key(symbol, base_key, isa, features);
        let (rec, wrote_new) = save_opt_cas(lent, ptr, code_bytes)?;
        opt_cas_keys.push((ptr, rec));
        return Ok(wrote_new);
    }
    if inlined_callees.len() > MAX_OPT_INLINED_DEPS {
        return Ok(false);
    }
    let mut deps: AVec<'_, OptInlinedDep> = Vec::with_capacity_in(inlined_callees.len(), alloc);
    for &(callee_sym, callee_lir_digest) in inlined_callees {
        let Some(callee_base_key) = base_key_of(&callee_sym) else {
            // Rule 21: never persist an inlined opt record without a verifiable base_key for
            // every spliced callee.
            return Ok(false);
        };
        deps.push(OptInlinedDep { callee_sym, callee_base_key, callee_lir_digest });
    }
    let Some(manifest_bytes) = encode_opt_inlined_deps_in(deps.as_slice(), alloc) else {
        return Ok(false);
    };
    let inlined_ptr = opt_ptr_key_with_inlined(symbol, base_key, isa, features, inlined_callees);
    let (code_rec, wrote_new) = save_opt_cas(lent, inlined_ptr, code_bytes)?;
    opt_cas_keys.push((inlined_ptr, code_rec));

    let deps_ptr = opt_deps_ptr_key(symbol, base_key, isa, features);
    let (deps_rec, deps_changed) = save_local_opt_record(lent, deps_ptr, OPT_DEPS_REC_DOMAIN, &manifest_bytes)?;
    opt_cas_keys.push((deps_ptr, deps_rec));
    Ok(wrote_new || deps_changed)
}

/// Loads a cached opt `CodeRecord` for `(symbol, base_code_key, isa, host_features)`, verifying
/// any `BZS1` cross-function inline-dependency manifest against `base_key_of` first (Rule 21:
/// if ANY spliced callee's current `base_key` changed, returns `Ok(None)` so stale inlined machine
/// code is NEVER served!).
fn load_opt_cas_for_machine_with_deps<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    host_features: u64,
    mut base_key_of: impl FnMut(&[u8; 32]) -> Option<[u8; 32]>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'_>>,
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, LentError> {
    let tag = ReservedTag::Code.tag();
    let deps_ptr = opt_deps_ptr_key(symbol, base_code_key, isa, host_features);
    let deps_rec_opt = match lent.pointed(tag, &deps_ptr) {
        Ok(found) => found,
        Err(LentError::TargetGone { .. }) => None,
        Err(why) => return Err(why),
    };
    if let Some(deps_rec) = deps_rec_opt
        && let Some(held) = lent.get(&deps_rec)?
    {
        let Some(deps) = decode_opt_inlined_deps_in(held.bytes, alloc) else {
            return Ok(None);
        };
        let mut pairs = with alloc = alloc { Scratch::with_capacity(deps.len()) };
        for d in deps.iter() {
            if base_key_of(&d.callee_sym) != Some(d.callee_base_key) {
                // Rule 21 invalidation: at least one inlined callee changed since this opt record
                // was compiled -> refuse stale record and force fresh Tier-1 recompilation!
                return Ok(None);
            }
            with alloc = alloc {
                pairs.push((d.callee_sym, d.callee_lir_digest));
            }
        }
        let inlined_ptr =
            opt_ptr_key_with_inlined(symbol, base_code_key, isa, host_features, pairs.as_slice());
        if let Some(hit) = load_opt_cas(lent, inlined_ptr)? {
            opt_cas_keys.push((deps_ptr, deps_rec));
            return Ok(Some(hit));
        }
        return Ok(None);
    }
    load_opt_cas_for_machine(lent, symbol, base_code_key, isa, host_features)
}

/// Looks up a previously cached opt `CodeRecord` in CAS under `ReservedTag::Code` and verifies
/// its `CodeView` header before returning `(ptr_key, rec_key, bytes)`.
///
/// Supports BOTH direct `ReservedTag::Code` records stored at `ptr` (used for `Namespace::PUBLIC`
/// R2-published `std` + `bstd` opt records, since `Lent::point` is `LOCAL`-only) and legacy
/// `Namespace::LOCAL` pointer entries (`LentError::PointerTag`).
pub(crate) fn load_opt_cas<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr: CasKey,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, LentError> {
    let tag = ReservedTag::Code.tag();
    match lent.get(&ptr) {
        Ok(Some(held)) => {
            if held.tag == tag && read_record(held.bytes).is_ok() {
                return Ok(Some((ptr, ptr, held.bytes)));
            }
            return Ok(None);
        }
        Ok(None) => return Ok(None),
        Err(LentError::PointerTag { .. }) => {}
        Err(why) => return Err(why),
    }
    let rec = match lent.pointed(tag, &ptr) {
        Ok(Some(rec)) => rec,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(why),
    };
    let Some(held) = lent.get(&rec)? else {
        return Ok(None);
    };
    if read_record(held.bytes).is_err() {
        return Ok(None);
    }
    Ok(Some((ptr, rec, held.bytes)))
}

/// Looks up an opt `CodeRecord` in CAS for `(symbol, base_code_key, isa)`: tries exact
/// `host_features` first, then falls back to [`portable_opt_machine`]`(isa).features` so
/// developer machines (e.g. Apple M4) hit portable R2-fetched `std` + `bstd` opt records.
pub(crate) fn load_opt_cas_for_machine<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    host_features: u64,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, LentError> {
    let host_ptr = opt_ptr_key(symbol, base_code_key, isa, host_features);
    if let Some(hit) = load_opt_cas(lent, host_ptr)? {
        return Ok(Some(hit));
    }
    let portable = portable_opt_machine(isa).features;
    if portable != host_features {
        let port_ptr = opt_ptr_key(symbol, base_code_key, isa, portable);
        if let Some(hit) = load_opt_cas(lent, port_ptr)? {
            return Ok(Some(hit));
        }
    }
    Ok(None)
}

/// Persists verified opt `CodeRecord` bytes directly at `ptr` in `Namespace::PUBLIC` under
/// `ReservedTag::Code` so `blaze store publish` bundles them for R2 fetch.
pub(crate) fn save_opt_cas_public<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    code_bytes: &[u8],
) -> Result<(CasKey, bool), LentError> {
    use blaze_keyed::store::Put;

    // A tag alone cannot distinguish an equal save from conflicting code under the same key.
    let wrote = match lent.put(&ptr, Namespace::PUBLIC, ReservedTag::Code.tag(), code_bytes)? {
        Put::Written => true,
        Put::Same => false,
        Put::Other => unreachable!("Lent::put returns LentError::TwoValues on conflict"),
    };
    Ok((ptr, wrote))
}

/// Persists verified opt `CodeRecord` bytes into CAS under `ReservedTag::Code`: writes directly
/// into `Namespace::PUBLIC` when `TRUSTED_BUILDER` is set, and into `Namespace::LOCAL` otherwise.
/// Returns the record key for GC and whether this save changed the cache.
pub(crate) fn save_opt_cas<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    code_bytes: &[u8],
) -> Result<(CasKey, bool), LentError> {
    if crate::store::TRUSTED_BUILDER {
        return save_opt_cas_public(lent, ptr, code_bytes);
    }
    save_local_opt_record(lent, ptr, OPT_CODE_REC_DOMAIN, code_bytes)
}

fn save_local_opt_record<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    domain: &'static str,
    bytes: &[u8],
) -> Result<(CasKey, bool), LentError> {
    let rec = CasKey(ContentId::of(domain, bytes));
    let tag = ReservedTag::Code.tag();
    match lent.pointed(tag, &ptr) {
        Ok(Some(cur)) if cur == rec => return Ok((rec, false)),
        Ok(_) | Err(LentError::TargetGone { .. }) => {}
        Err(why) => return Err(why),
    }
    lent.put(&rec, Namespace::LOCAL, tag, bytes)?;
    lent.point(tag, &ptr, &rec)?;
    Ok((rec, true))
}

#[derive(Clone, Copy)]
struct OptPromoted<'t> {
    record_id: [u8; 32],
    code_bytes: VerifiedRecordBytes<'t>,
    inlined_start: usize,
    inlined_len: usize,
}

struct PromotedOpt<'a, 't> {
    record_id: [u8; 32],
    code_bytes: VerifiedRecordBytes<'t>,
    inlined_callees: &'a [[u8; 32]],
}

fn inlined_symbols<'a>(deps: &[([u8; 32], [u8; 32])], alloc: Alloc<'a>) -> Scratch<'a, [u8; 32]> {
    let mut symbols = with alloc = alloc { Scratch::with_capacity(deps.len()) };
    with alloc = alloc { symbols.extend_from_iter(deps.iter().map(|&(sym, _)| sym)); }
    symbols
}

/// Short socket poll tick whenever `JitScheduler::has_inflight()` is true so completed Tier-0
/// compiles and Tier-1 opt promotions drain promptly with minimal latency.
const ACTIVE_POLL_TICK: Duration = Duration::from_millis(2);

/// Maximum wall-clock execution duration a trapped child thread may wait for a single Tier-0
/// compile before `JitScheduler` emits `DemandFailWhy::Overran` (Rule 18). With
/// `hard_total_bound = 1.5 * DEMAND_BOUND = 270s`, total wait stays strictly below the child
/// launcher's `ASK_BOUND = 300s`.
const DEMAND_BOUND: Nanos = Nanos(180_000_000_000);

/// Fixed `RunId` for the single child process driven by `drive_tiered_with_live`.
const TIERED_RUN_ID: RunId = RunId(0);

fn run_err_string(why: fmt::Arguments<'_>, alloc: SharedAlloc<'static>) -> blaze_own::String<SharedAlloc<'static>> {
    use core::fmt::Write as _;
    let mut s = blaze_own::String::new_in(alloc);
    if s.write_fmt(why).is_err() {
        s.push_str(" [JIT diagnostic formatting failed]");
    }
    s
}

struct CompileMade {
    wave_calls: Option<Vec<[u8; 32], SharedAlloc<'static>>>,
    entry: Vec<u8, SharedAlloc<'static>>,
    lir: Option<Vec<u8, SharedAlloc<'static>>>,
    poly_artifact: Option<blaze_ladder::code_records::PolyCanonicalArtifact>,
    quotient_hits: u64,
    make_ns: u64,
    sizes: Option<blaze_ladder::run::make_one::MakeSizes>,
}

enum CompileResult {
    Made(CompileMade),
    VerifiedHit {
        key: blaze_ladder::code_records::CodeKey,
        under: blaze_ladder::code_records::CodeKey,
    },
}

struct CompileDone {
    worker: JitWorkerId,
    symbol: [u8; 32],
    result: Result<CompileResult, run_parent::CodeRefusal>,
}

pub(crate) fn compile_refusal(error: CompileError) -> run_parent::CodeRefusal {
    match error {
        CompileError::Refused(refusal) => refusal,
        CompileError::Fatal(walk) | CompileError::Panicked(walk) => run_parent::CodeRefusal {
            at: None, cause: None, walk, instance: None, site: None, whole: true,
        },
    }
}

enum TierUpDispatch<'t> {
    FromCachedLir {
        slot: Slot,
        symbol: [u8; 32],
        base_key: [u8; 32],
        blzlir_bytes: &'t [u8],
    },
    LowerAndOptimize {
        slot: Slot,
        job: run_parent::BlzlirJob,
    },
}

/// Controls whether Tier-1 opt dispatch may wake a cold front end to run full MIR/LIR lowering
/// (`TierUpDispatch::LowerAndOptimize`), or must restrict itself to O(1) CAS hits (`opt` and
/// `BLZLIR03` `FromCachedLir`) (Rules 60, 73, 86).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TierUpLoweringPolicy {
    /// For proactive PGO or cached-only workers, serve opt CAS hits and
    /// `BLZLIR03` `FromCachedLir` hits only; never call `lazy.begin_blzlir_job(...)` and never
    /// mark CAS-absent symbols `no_tierup` so an actual runtime `TierUpUp::Request` can still
    /// promote them when the current invocation executes them hotly.
    CachedOnly,
    /// Full lowering policy for live requests with a capable worker:
    /// falls through to `lazy.begin_blzlir_job(...)` -> `TierUpDispatch::LowerAndOptimize` when
    /// neither opt nor `BLZLIR03` is in CAS.
    AllowFrontendLower,
}

/// Worker-pool seam driven by [`drive_tiered_with_live`]: implemented by [`LiveTieredPool`] (over
/// `crate::code_pool::CodePool::start_tiered_jit`) for real OS threads and by simulated pools in
/// multi-thread `SimChild` DST tests.
trait TieredPool<'r, 'a, 'm, 't, F: Front, StoreD: Driver> {
    fn runtime_lowering(&self) -> TierUpLoweringPolicy {
        TierUpLoweringPolicy::AllowFrontendLower
    }
    fn shared_front(&self) -> Option<&blaze_ladder::front2::program::lazy::SharedLazyFrontHandle> {
        None
    }

    fn world_image(&self) -> Option<WorldImage<'_>> {
        None
    }
    fn request_stop(&self) {}
    fn serve_procs(&mut self) -> Result<(), LoopError>;
    fn dispatch_compile(
        &mut self,
        worker: JitWorkerId,
        job: run_parent::PooledJob,
        lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    ) -> Result<(), LoopError>;
    fn try_recv_compile(&mut self) -> Result<Option<CompileDone>, LoopError>;
    fn dispatch_tier_up(
        &mut self,
        worker: TierUpWorkerId,
        job: TierUpDispatch<'t>,
        lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    ) -> Result<bool, LoopError>;
    fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>>;
    /// Optional coalesced wake pipe signaled by worker completions / proc-macro asks so
    /// `drive_tiered_with_live` multiplexes it into `poll()` instead of sleeping `ACTIVE_POLL_TICK`.
    fn wake_pipe(&self) -> Option<&WakePipe> {
        None
    }
    /// Optional shared bounded `BLZLIR03` body cache backing Tier-1 opt cross-function
    /// `inline_guided_with_cache`.
    fn blzlir_cache(&self) -> Option<&BlzlirBodyCache> {
        None
    }
}

/// Backing [`RunCratesSource`] and [`SharedLazyFrontHandle`] kept in a coordinator-scoped
/// [`core::cell::OnceCell`] outliving [`TieredJitPool`] so warm runs initialize zero front-end
/// state until the first cache miss or Tier-1 lowering, while cold/incremental runs start
/// `CodePool::start_tiered_jit` eagerly.
struct PoolBacking<'h, 'b> {
    source: RunCratesSource<'b, 'h, 'h, 'b>,
    shared_front: blaze_ladder::front2::program::lazy::SharedLazyFrontHandle,
}

fn build_pool_backing<'h, 'b>(
    pctx: &run_parent::PrefetchContext<'h>,
    builder: &'b Builder,
    dep_air_pool: &'b DepBodyIrPool,
) -> PoolBacking<'h, 'b>
where
    'h: 'b,
{
    // Cold Tier-0 workers run with `lto_lir_mode: None` (no eager `EmitMode::Full` `BLZLIR03`
    // deep-clone on every cold function); Tier-1 opt workers lower LIR on demand ONLY for hot
    // functions promoted past `TIER_UP_CALL_THRESHOLD` or proactive PGO.
    let source = RunCratesSource::new(
        pctx.root,
        pctx.crates,
        pctx.typed,
        Some(dep_air_pool),
        pctx.impl_shelf,
        builder,
        pctx.entry,
        pctx.maker_start,
        None,
        true,
        pctx.heap,
    )
    .with_world_image(pctx.world);
    PoolBacking { source, shared_front: pctx.shared_front.clone() }
}

fn tiered_jit_error(symbol: [u8; 32], err: impl fmt::Display, shared: SharedAlloc<'static>) -> LoopError {
    let walk = run_err_string(format_args!("{err}"), shared);
    LoopError::Parent(ParentError::CodeRefused {
        symbol,
        why: run_parent::CodeRefusal {
            at: None,
            cause: None,
            walk,
            instance: None,
            site: None,
            whole: true,
        },
    })
}

fn jit_sched_error(
    symbol: [u8; 32],
    err: blaze_run::jit_sched::JitSchedError,
    shared: SharedAlloc<'static>,
) -> LoopError {
    tiered_jit_error(symbol, format_args!("tiered JIT scheduler invariant violated: {err}"), shared)
}

/// Computes the immutable `(tier0_compile_workers, tier1_tier_up_workers)` split ONCE upfront from
/// `scope_workers` (reserving 1 slot for this coordinator thread in `Scope::must_overlap`), so
/// BOTH `JitScheduler` and `LiveTieredPool` share the exact same worker-ID domains
/// (`0..tier0_compile_workers` and `0..tier1_tier_up_workers`).
fn partition_tiered_workers(scope_workers: u32, base: JitConfig) -> (u32, u32) {
    let overlap_cap = scope_workers.saturating_sub(1);
    if overlap_cap >= 2 && base.tier_up_workers > 0 {
        let tier1 = base.tier_up_workers.min(overlap_cap.saturating_sub(1));
        let tier0 = base.compile_workers.min(overlap_cap.saturating_sub(tier1)).max(1);
        (tier0, tier1)
    } else {
        (base.compile_workers.min(overlap_cap.max(1)).max(1), 0)
    }
}

struct LiveTieredPool<'l, 's, 'p, 'n, 'h, 'b, 't> {
    cx: &'s Cx,
    scope: &'s bstd::task::Scope<'p>,
    pool_clock: PoolClock<'s>,
    procs: crate::job_texts::Procs<'n>,
    builder: &'b Builder,
    dep_air_pool: &'b DepBodyIrPool,
    blzlir_cache: &'b BlzlirBodyCache,
    backing_slot: &'s core::cell::OnceCell<PoolBacking<'h, 'b>>,
    tier_arena: &'t Arena,
    machine: ExportLtoMachine,
    pool_config: JitConfig,
    heap: &'static blaze_own::Heap,
    wake: Option<blaze_own::Arc<WakePipe, SharedAlloc<'static>>>,
    pool: Option<TieredJitPool<'s, 'n, 't, crate::run_ids::Runnable, WorkerTypedBatch>>,
    cached_lir_pool: Option<CachedLirTierPool<'s, 't>>,
    pending_typed: &'l mut GuardedVec<'static, WorkerTypedBatch>,
    pending_dep_air: &'l mut GuardedVec<'static, DepBodyIrRecord>,
    next_row: usize,
}

impl<'s, 'p, 'n, 'h, 'b, 't> LiveTieredPool<'_, 's, 'p, 'n, 'h, 'b, 't>
where
    'h: 'b,
    'b: 's,
    'n: 's,
    't: 's,
{
    fn ensure_wake(&mut self) -> Result<blaze_own::Arc<WakePipe, SharedAlloc<'static>>, LoopError> {
        if let Some(wake) = self.wake.as_ref() {
            return Ok(blaze_own::Arc::clone(wake));
        }
        let shared = self.heap.shared();
        let wake = blaze_own::Arc::new_in(
            WakePipe::new().map_err(|err| tiered_jit_error([0; 32], TieredJitError::WakePipe(err), shared))?,
            shared,
        );
        self.wake = Some(blaze_own::Arc::clone(&wake));
        Ok(wake)
    }

    fn ensure_cached_lir_pool(&mut self) -> Result<bool, LoopError> {
        if self.cached_lir_pool.is_some() {
            return Ok(true);
        }
        if self.pool_config.tier_up_workers == 0 {
            return Ok(false);
        }
        let wake = self.ensure_wake()?;
        let want = bstd::int::idx(self.pool_config.tier_up_workers);
        let started = CodePool::start_cached_lir_tier(
            self.cx,
            self.scope,
            self.pool_clock,
            want,
            self.tier_arena,
            Some(self.blzlir_cache),
            self.machine,
            wake,
            self.heap,
        )
        .map_err(|err| tiered_jit_error([0; 32], err, self.heap.shared()))?;
        if started.workers() < want {
            started.join_and_drain(WALK_END_WAIT, |_| {})
                .map_err(|why| tiered_jit_error([0; 32], why, self.heap.shared()))?;
            return Ok(false);
        }
        self.cached_lir_pool = Some(started);
        Ok(true)
    }

    fn ensure_pool<'r, 'a, 'm, F: Front<Maker = run_parent::VerifiedRunMaker<'h>>>(
        &mut self,
        lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, bstd::io::LentDriver>, Chosen<'r, 'a>>,
    ) -> Result<bool, LoopError> {
        if self.pool.is_some() {
            return Ok(true);
        }
        let Some(pctx) = lazy.ensure_pooled_context().map_err(LoopError::Parent)? else {
            return Ok(false);
        };
        let backing = self.backing_slot.get_or_init(|| {
            build_pool_backing(&pctx, self.builder, self.dep_air_pool)
        });
        let wake = self.ensure_wake()?;
        let mut cfg = self.pool_config;
        if self.cached_lir_pool.is_some() {
            // `cached_lir_pool` already owns the upfront `tier_up_workers` budget on `scope`:
            // NEVER shrink `cfg.compile_workers` behind `JitScheduler`'s back, and do not spawn
            // duplicate Tier-1 workers alongside `cached_lir_pool`.
            cfg.tier_up_workers = 0;
        }
        let started = CodePool::start_tiered_jit(
            self.cx,
            self.scope,
            self.pool_clock,
            &backing.source,
            &backing.shared_front,
            self.procs,
            cfg,
            self.tier_arena,
            Some(self.blzlir_cache),
            self.machine,
            true,
            Some(wake),
            self.heap,
        )
        .map_err(|err| tiered_jit_error([0; 32], err, self.heap.shared()))?;
        let wanted = bstd::int::idx(cfg.compile_workers);
        if started.compile_workers() < wanted {
            let spawned = started.compile_workers();
            started.join_and_drain(WALK_END_WAIT, |_| {}, |_| {})
                .map_err(|why| tiered_jit_error([0; 32], why, self.heap.shared()))?;
            return Err(tiered_jit_error(
                [0; 32],
                TieredJitError::InsufficientCompileWorkers {
                    wanted,
                    spawned,
                    scope_workers: self.scope.workers(),
                },
                self.heap.shared(),
            ));
        }
        self.pool = Some(started);
        Ok(true)
    }
}

impl<'s, 'p, 'n, 'h, 'b, 'r, 'a, 'm, 't, F: Front<Maker = run_parent::VerifiedRunMaker<'h>>>
    TieredPool<'r, 'a, 'm, 't, F, bstd::io::LentDriver> for LiveTieredPool<'_, 's, 'p, 'n, 'h, 'b, 't>
where
    'h: 'b,
    'b: 's,
    'n: 's,
    't: 's,
{
    fn runtime_lowering(&self) -> TierUpLoweringPolicy {
        // Once cached workers own the Tier-1 budget, ensure_pool can only
        // start Tier-0 workers. A miss would synchronously start the front
        // end and walk placed rows for a job dispatch must then reject.
        if self.cached_lir_pool.is_some() || self.pool_config.tier_up_workers == 0
            || self.pool.as_ref().map_or(false, |pool| pool.tier_up_workers() == 0)
        {
            TierUpLoweringPolicy::CachedOnly
        } else {
            TierUpLoweringPolicy::AllowFrontendLower
        }
    }

    fn shared_front(&self) -> Option<&blaze_ladder::front2::program::lazy::SharedLazyFrontHandle> {
        self.backing_slot.get().map(|backing| &backing.shared_front)
    }

    fn world_image(&self) -> Option<WorldImage<'_>> {
        self.backing_slot.get().and_then(|backing| crate::code_pool::WorkerSource::world_image(&backing.source))
    }

    fn request_stop(&self) {
        if let Some(pool) = &self.pool {
            pool.request_stop();
        }
        if let Some(cached) = &self.cached_lir_pool {
            cached.request_stop();
        }
    }

    fn serve_procs(&mut self) -> Result<(), LoopError> {
        if let Some(pool) = self.pool.as_ref() {
            pool.serve_procs().map_err(|err| tiered_jit_error([0; 32], err, self.heap.shared()))?;
        }
        Ok(())
    }

    fn dispatch_compile(
        &mut self,
        worker: JitWorkerId,
        job: run_parent::PooledJob,
        lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, bstd::io::LentDriver>, Chosen<'r, 'a>>,
    ) -> Result<(), LoopError> {
        if !self.ensure_pool(lazy)? {
            return Err(LoopError::Parent(ParentError::NothingAsked));
        }
        let row = self.next_row;
        self.next_row = self.next_row.wrapping_add(1);
        let symbol = job.symbol;
        let req = compile::baseline_request(row, symbol, job.order, job.proof, job.name, job.enclosers, job.verify);
        let Some(pool) = self.pool.as_ref() else {
            return Err(LoopError::Parent(ParentError::NothingAsked));
        };
        pool.dispatch_compile(worker, req)
            .map_err(|err| tiered_jit_error(symbol, err, self.heap.shared()))
    }

    fn try_recv_compile(&mut self) -> Result<Option<CompileDone>, LoopError> {
        let Some(pool) = self.pool.as_ref() else {
            return Ok(None);
        };
        let Some((worker, outcome)) = pool.try_recv_compile() else {
            return Ok(None);
        };
        if let Some(batch) = outcome.pending {
            self.pending_typed.push(batch);
        }
        if let Some(dep_ir) = outcome.dep_body_ir {
            self.pending_dep_air.push(dep_ir);
        }
        let result = match outcome.result {
            Ok(CompileSuccess::Made(entry)) => Ok(CompileResult::Made(CompileMade {
                entry,
                wave_calls: outcome.wave_calls,
                lir: outcome.lir_bytes,
                poly_artifact: outcome.poly_artifact,
                quotient_hits: outcome.quotient_hits,
                make_ns: outcome.make_ns,
                sizes: outcome.sizes,
            })),
            Ok(CompileSuccess::VerifiedHit { key, under }) => Ok(CompileResult::VerifiedHit { key, under }),
            Err(error) => Err(compile_refusal(error)),
        };
        Ok(Some(CompileDone { worker, symbol: outcome.symbol, result }))
    }

    fn dispatch_tier_up(
        &mut self,
        worker: TierUpWorkerId,
        dispatch: TierUpDispatch<'t>,
        lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, bstd::io::LentDriver>, Chosen<'r, 'a>>,
    ) -> Result<bool, LoopError> {
        // Zero-frontend fast path: when the full Tier-0 + Tier-1 pool has NOT been started yet
        // (warm `Held::Today` run with `lazy.is_cold()`), OR when `cached_lir_pool` already owns
        // the upfront Tier-1 worker budget (so `self.pool` was started with 0 duplicate Tier-1
        // workers), serve `FromCachedLir` on `cached_lir_pool`.
        let use_cached_pool = self.pool.is_none() || self.cached_lir_pool.is_some();
        if let (true, TierUpDispatch::FromCachedLir { slot, symbol, base_key, blzlir_bytes }) = (use_cached_pool, &dispatch)
        {
            let (slot, symbol, base_key, blzlir_bytes) = (*slot, *symbol, *base_key, *blzlir_bytes);
            if !self.ensure_cached_lir_pool()? {
                return Ok(false);
            }
            let Some(cached) = self.cached_lir_pool.as_ref() else {
                return Ok(false);
            };
            return cached
                .dispatch(worker, CachedLirWork { slot, symbol, base_key, blzlir_bytes })
                .map_err(|err| tiered_jit_error(symbol, err, self.heap.shared()));
        }
        if !self.ensure_pool(lazy)? {
            return Ok(false);
        }
        let (symbol, work) = match dispatch {
            TierUpDispatch::FromCachedLir { slot, symbol, base_key, blzlir_bytes } => (
                symbol,
                TierUpWork::FromCachedLir { slot, symbol, base_key, blzlir_bytes },
            ),
            TierUpDispatch::LowerAndOptimize { slot, job } => (
                job.symbol,
                TierUpWork::LowerAndOptimize {
                    slot,
                    symbol: job.symbol,
                    base_key: job.base_key,
                    tabled: job.tabled,
                    name: job.name,
                    proof: job.proof,
                    enclosers: job.enclosers,
                    lir_cas_key: job.lir_cas_key,
                },
            ),
        };
        let Some(pool) = self.pool.as_ref() else {
            return Ok(false);
        };
        // A lazy pool can start fewer optimizer workers than the scheduler
        // reserved. Settle this request without poisoning the symbol.
        if bstd::int::idx(worker.0) >= pool.tier_up_workers() {
            return Ok(false);
        }
        pool.dispatch_tier_up(worker, work)
            .map_err(|err| tiered_jit_error(symbol, err, self.heap.shared()))
    }

    fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> {
        self.pool.as_ref().and_then(TieredJitPool::try_recv_tier_up)
            .or_else(|| self.cached_lir_pool.as_ref().and_then(CachedLirTierPool::try_recv_tier_up))
    }

    fn wake_pipe(&self) -> Option<&WakePipe> {
        self.wake
            .as_deref()
            .or_else(|| self.pool.as_ref().map(TieredJitPool::wake_pipe))
    }

    fn blzlir_cache(&self) -> Option<&BlzlirBodyCache> {
        Some(self.blzlir_cache)
    }
}

/// Every function, static and unwind target must be available to this run.
struct OptForTierUp<'b>(&'b [u8]);

impl<'b> OptForTierUp<'b> {
    fn check<F: Front, D: run_parent::Folder, StoreD: Driver>(
        symbol: [u8; 32],
        bytes: VerifiedRecordBytes<'b>,
        lazy: &Lazy<'_, '_, TierUpFront<'_, '_, F, StoreD>, D>,
        needs: &Needs<'_>,
    ) -> Result<Option<Self>, ParentError> {
        let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
        let mut needs_descriptor = false;
        let Some(view) = run_parent::opt_publication_verified(
            bytes,
            |target| lazy.has_function_row(target) || needs.published_record(&target.0).is_some(),
            |target| needs.has_static(target),
            |target| needs_descriptor |= target.0 == descriptor,
        ).map_err(|why| ParentError::Decode { symbol, why })? else {
            return Ok(None);
        };
        // A tier-up frame cannot declare new thread-local storage.
        if needs_descriptor && !needs.has_static(WireSymbol(descriptor)) {
            return Ok(None);
        }
        if !lazy.image_sources().0.has_personality.get()
            && view.unwind().map_err(|why| ParentError::Unwind { symbol, why })?.lands()
        {
            return Ok(None);
        }
        Ok(Some(Self(bytes.bytes())))
    }
}

/// Only a promotion with every inline dependency bound to this run may reach the wire.
struct VerifiedPromotion<'a, 'b> {
    record_id: [u8; 32],
    code: OptForTierUp<'b>,
    values: &'a [u8],
    inlined: &'a [Slot],
}

impl<'a, 'b> VerifiedPromotion<'a, 'b> {
    fn resolve<'r, 'l, 'm, F: Front, D: Driver>(
        sym: [u8; 32],
        prom: PromotedOpt<'_, 'b>,
        lazy: &mut Lazy<'r, 'l, TierUpFront<'l, 'm, F, D>, Chosen<'r, 'l>>,
        needs: &Needs<'_>,
        values_out: &'a mut Covariant<'_, CapVec<u8>>,
        inlined_out: &'a mut Covariant<'_, CapVec<Slot>>,
    ) -> Result<Option<Self>, ParentError> {
        let PromotedOpt { record_id, code_bytes, inlined_callees } = prom;
        values_out.clear();
        inlined_out.clear();
        let Some(code) = OptForTierUp::check(sym, code_bytes, lazy, needs)? else { return Ok(None) };
        for callee_sym in inlined_callees {
            let Some((slot, _)) = needs.symbol_slot_key(callee_sym) else {
                inlined_out.clear();
                return Ok(None);
            };
            if !inlined_out.as_slice().contains(&slot) {
                with alloc = inlined_out.get().1 { inlined_out.push(slot); }
            }
        }
        match resolve_opt_values_in(lazy, sym, code_bytes, values_out) {
            Ok(true) => {}
            failed @ (Ok(false) | Err(_)) => {
                values_out.clear();
                inlined_out.clear();
                return failed.map(|_| None);
            }
        }
        Ok(Some(Self { record_id, code, values: values_out.as_slice(), inlined: inlined_out.as_slice() }))
    }
}

fn append_tier_up_ready(
    seq: &mut u64,
    slot: Slot,
    symbol: [u8; 32],
    prom: VerifiedPromotion<'_, '_>,
    alloc: Alloc<'_>,
    out: &mut WireOut<Alloc<'_>>,
) -> Result<(), LoopError> {
    let mut buf: Scratch<'_, u8> = with alloc = alloc { Scratch::new() };
    let msg = TierUpDown::Ready(TierUpReady {
        slot,
        symbol: WireSymbol(symbol),
        record: RecordId(prom.record_id),
        code_record: prom.code.0,
        values: prom.values,
        inlined: List::of(prom.inlined),
    });
    msg.encode_into(*seq, &mut (&mut *buf, alloc)).map_err(ParentError::Wire).map_err(LoopError::Parent)?;
    *seq = seq.wrapping_add(1);
    out.extend_from_slice(buf.as_slice());
    Ok(())
}

fn append_tier_up_skip(
    seq: &mut u64,
    slot: Slot,
    symbol: [u8; 32],
    alloc: Alloc<'_>,
    out: &mut WireOut<Alloc<'_>>,
) -> Result<(), LoopError> {
    let mut buf: Scratch<'_, u8> = with alloc = alloc { Scratch::new() };
    let msg = TierUpDown::Skip { slot, symbol: WireSymbol(symbol) };
    msg.encode_into(*seq, &mut (&mut *buf, alloc)).map_err(ParentError::Wire).map_err(LoopError::Parent)?;
    *seq = seq.wrapping_add(1);
    out.extend_from_slice(buf.as_slice());
    Ok(())
}

/// Staged compiled OSR loop-entry variant waiting for `JitEffect::EmitOsrReady` to place it onto
/// the run wire (`TierUpDown::OsrReady`).
struct PendingOsrReady<'a> {
    record_id: [u8; 32],
    code_bytes: blaze_ladder::code_records::EncodedRecord<'a>,
    values: Covariant<'a, CapVec<u8>>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "TierUpDown::OsrReady wire encoder carrying slot, symbol, header, record, code, values, and output buffer"
)]
fn append_osr_ready(
    seq: &mut u64,
    slot: Slot,
    symbol: [u8; 32],
    header: u32,
    record_id: [u8; 32],
    code_bytes: &[u8],
    values: &[u8],
    out: &mut WireOut<Alloc<'_>>,
) -> Result<(), LoopError> {
    let msg = TierUpDown::OsrReady {
        slot,
        symbol: WireSymbol(symbol),
        header,
        record: RecordId(record_id),
        code_record: code_bytes,
        values,
    };
    msg.encode_into(*seq, out).map_err(ParentError::Wire).map_err(LoopError::Parent)?;
    *seq = seq.wrapping_add(1);
    Ok(())
}

/// Compiles a mid-loop OSR variant for `(symbol, header)` from the published fast `CodeRecord`'s
/// `loops`/`live` table and cached `BLZLIR03` via `run_parent::compile_osr_variant_in` (which uses
/// `blaze_lir::loop_entry::entry_variant`), then resolves any late-bound source-position values.
#[expect(
    clippy::too_many_arguments,
    reason = "parent OSR compiler reads published fast record, BLZLIR03 cache/CAS, machine config, and resolves position values"
)]
fn compile_osr_ready_payload<'r, 'a, 'm, F: Front, StoreD: Driver>(
    symbol: [u8; 32],
    header: u32,
    needs: &Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    lent: &'m Lent<StoreD, StoreAlloc>,
    blzlir_cache: Option<&BlzlirBodyCache>,
    isa: Isa,
    machine: ExportLtoMachine,
    blzlir_cas_keys: &mut Covariant<'a, CapVec<CasKey>>,
    alloc: Alloc<'a>,
) -> Option<PendingOsrReady<'a>> {
    let fast_rec_id = needs.published_record(&symbol)?;
    let Ok(fast_frame) = Frame::new(bstd::mem::Tag::Other) else {
        return None;
    };
    let mut fast_buf = bstd::mem::Bytes::new_in(&fast_frame, "fast code record for mid-loop OSR");
    if let Err(why) = lazy.read_record(&fast_rec_id, &mut fast_buf) {
        bstd::error::ignored(why, Ignore::OsrSourceUnavailable);
        return None;
    }

    let cached_arc = blzlir_cache.and_then(|c| c.get(CodeSymbol(symbol)));
    let blzlir_bytes: &[u8] = if let Some(ref entry) = cached_arc {
        entry.bytes.as_slice()
    } else {
        CachedLir::probe(lazy, lent, needs, symbol, LirProbe::Osr, isa, machine)?
            .retain(blzlir_cas_keys)
    };

    let (record_id, code_bytes) =
        run_parent::compile_osr_variant_in(fast_buf.as_slice(), blzlir_bytes, header, machine, alloc)?;
    Some(PendingOsrReady { record_id, code_bytes, values: Covariant::new(CapVec::new(), alloc) })
}

fn nanos_of(d: Duration) -> Nanos {
    Nanos(u64::try_from(d.as_nanos()).unwrap_or(u64::MAX))
}

fn waiter_need(symbol: RunSymbol, waiter: Waiter) -> Needed {
    match waiter.slot {
        Some(slot) => Needed::Slot(Slot(slot.0)),
        None => Needed::Symbol(WireSymbol(symbol.0)),
    }
}

/// Bounded stack buffer formatting a symbol label for the bottom JIT dock without heap allocation.
struct DockLabelBuf {
    buf: [u8; 256],
    len: usize,
}

impl DockLabelBuf {
    const fn new() -> Self {
        Self { buf: [0u8; 256], len: 0 }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(&self.buf[..self.len]).unwrap_or("")
    }
}

impl fmt::Write for DockLabelBuf {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let room = self.buf.len().saturating_sub(self.len);
        if room == 0 {
            return Ok(());
        }
        let prefix = bstd::safety::truncate_utf8(s, room);
        let end = self.len + prefix.len();
        self.buf.get_mut(self.len..end).ok_or(fmt::Error)?.copy_from_slice(prefix.as_bytes());
        self.len = end;
        Ok(())
    }
}

fn format_dock_symbol<'r, 'a, F: Front, R: run_parent::Folder>(
    lazy: &mut Lazy<'r, 'a, F, R>,
    symbol: [u8; 32],
    out: &mut DockLabelBuf,
) -> fmt::Result {
    use core::fmt::Write as _;
    match lazy.name_of(symbol) {
        crate::run_fault::Named::Shown { item, .. } => write!(out, "{item}"),
        crate::run_fault::Named::Path(path) => out.write_str(&path),
        crate::run_fault::Named::Item(key) => write!(out, "item:{:012x}", key.0 & 0xffff_ffff_ffff),
        crate::run_fault::Named::NoRow => write!(
            out,
            "sym:{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
            symbol[0], symbol[1], symbol[2], symbol[3], symbol[4], symbol[5]
        ),
    }
}

/// Darwin process-wide exit callbacks can point into guest code. Joining the
/// entry pthread only runs thread destructors. Use the launcher there so C exit
/// runs with live JIT control, and wait for the process before retiring the run.
const IN_PROCESS_JIT_SUPPORTED: bool = cfg!(any(
    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
    all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
));

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LaunchRoute {
    InProcess,
    External,
    /// The child's std provider reads its own immutable grants at startup. Give
    /// the application its original streams, with no intervening PTY or JIT UI.
    WithGrants,
}

fn launch_route(form: EntryForm, simulated: bool, grants_wire: Option<&str>, explicit_launcher: bool) -> LaunchRoute {
    if grants_wire.is_some() {
        LaunchRoute::WithGrants
    } else if explicit_launcher || form == EntryForm::Comptime || simulated || !IN_PROCESS_JIT_SUPPORTED {
        LaunchRoute::External
    } else {
        LaunchRoute::InProcess
    }
}

/// Typed 1-process launch parameters handed directly to [`blaze_launch_rt::run_mode::run_in_process`]
/// without env-var serialization or Unix-socket IPC.
#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
    all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
))]
struct InProcessLaunch<'a> {
    store_dir: &'a str,
    entry_form: EntryForm,
    entry_symbol: CodeSymbol,
    native_library: Option<RecordId>,
    boot_image_path: Option<&'a str>,
    boot_image_digest: Option<&'a str>,
    arg0: &'a str,
    args: &'a [&'a str],
    hosted_grants_wire: Option<&'a str>,
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
    all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
))]
mod in_process_jit {
    use core::alloc::Allocator;
    use core::time::Duration;
    use std::io::Write as _;
    use std::sync::{Arc, Condvar, Mutex};
    use std::thread::JoinHandle;

    use blaze_ladder::run::special::EntryForm;
    use blaze_launch_rt::run_mode::{
        Dlsym, Folder, InProcessBridge, InProcessExit, InProcessHanded, InProcessRecv,
        LauncherOwn, NativeStart, RunModeError, STOPPED, run_in_process,
    };
    use bstd::Deadline;
    use bstd::clock::Clock;
    use bstd::procs::{
        ChannelError, ChannelReady, Exit, Message, PREFIX, ParentSignals, Reaped, RunChild,
        RunError, RunFault, RunStep, RunWaited, Waited, WakePipe, whole_messages,
    };

    use super::InProcessLaunch;

    /// In-process signal adapter: leaves `SIGINT`/`SIGTERM` at the single process's natural
    /// dispositions so Ctrl-C ends the guest directly (no child process group to shield).
    pub(super) struct InProcessSignals;

    impl ParentSignals for InProcessSignals {
        fn take_terminate(&mut self, _now: Duration) -> bool {
            false
        }
    }

    /// Zero-socket 1-process [`RunChild`] driving [`run_in_process`] over [`InProcessBridge`] and
    /// its lock-free [`blaze_launch_rt::ShmPromoteRing`].
    pub(super) struct InProcessJitChild<'c> {
        bridge: Arc<InProcessBridge>,
        clock: &'c Clock,
        finished: Arc<(Mutex<Option<InProcessExit>>, Condvar)>,
        runner: Option<JoinHandle<()>>,
    }

    impl<'c> InProcessJitChild<'c> {
        pub(super) fn start(
            inproc: &InProcessLaunch<'_>,
            clock: &'c Clock,
            heap: &'static blaze_own::Heap,
        ) -> Result<Self, RunError> {
            let bridge = InProcessBridge::new().map_err(|_| RunError {
                step: RunStep::Start,
                proc: None,
                fault: RunFault::Host {
                    what: "could not allocate in-process ShmPromoteRing",
                    os: 0,
                },
            })?;
            let finished = Arc::new((Mutex::new(None), Condvar::new()));

            let store_bytes = inproc.store_dir.as_bytes().to_vec();
            let entry_form = inproc.entry_form;
            let entry_symbol = inproc.entry_symbol;
            let native_start = inproc.native_library.map(NativeStart::Eager);
            let boot_image_path = inproc.boot_image_path.map(|p| p.as_bytes().to_vec());
            let boot_image_digest = inproc.boot_image_digest.map(|d| d.as_bytes().to_vec());
            let mut guest_args: std::vec::Vec<std::string::String> =
                std::vec::Vec::with_capacity(inproc.args.len().saturating_add(1));
            guest_args.push(std::string::String::from(inproc.arg0));
            for &arg in inproc.args {
                guest_args.push(std::string::String::from(arg));
            }
            let hosted_grants: std::vec::Vec<(std::string::String, std::string::String)> =
                match inproc.hosted_grants_wire {
                    Some(wire) => blaze_launch::grants::parse(wire.as_bytes())
                        .map_err(|_| RunError {
                            step: RunStep::Start,
                            proc: None,
                            fault: RunFault::Host {
                                what: "malformed BLAZE_LAUNCH_GRANTS wire for in-process hosted run",
                                os: 0,
                            },
                        })?
                        .iter()
                        .map(|(k, v)| (std::string::String::from(k), std::string::String::from(v)))
                        .collect(),
                    None => std::vec::Vec::new(),
                };

            let runner_bridge = Arc::clone(&bridge);
            let runner_finished = Arc::clone(&finished);
            let shared = heap.shared();

            let runner = std::thread::Builder::new()
                .name("blaze-jit-inproc".to_owned())
                .spawn(move || {
                    let folder = Folder::new(&store_bytes);
                    let boot_image: Option<(&[u8], Option<&[u8]>)> = boot_image_path
                        .as_deref()
                        .map(|path| (path, boot_image_digest.as_deref()));
                    let arg_refs: std::vec::Vec<&str> =
                        guest_args.iter().map(std::string::String::as_str).collect();
                    let outcome = match entry_form {
                        EntryForm::Unit | EntryForm::CMain => {
                            type NoHost = fn() -> Result<((), ()), &'static str>;
                            let handed = if entry_form == EntryForm::Unit {
                                InProcessHanded::Unit
                            } else {
                                InProcessHanded::CMain
                            };
                            run_in_process::<_, _, NoHost, (), ()>(
                                &runner_bridge,
                                &folder,
                                entry_symbol,
                                native_start,
                                boot_image,
                                &arg_refs,
                                handed,
                                LauncherOwn::new(Dlsym),
                                shared,
                            )
                        }
                        EntryForm::Hosted => {
                            let hosted_args = guest_args.clone();
                            let make_hosted = move || -> Result<
                                (std::boxed::Box<bstd::hosting::Hosting>, bstd::wire::HostTable),
                                &'static str,
                            > {
                                let os = blaze_core::Os::process();
                                let world = bstd::io::NativeWorld {
                                    root: std::path::Path::new("."),
                                    threads: 1,
                                    env: bstd::env::Vars::given(std::vec::Vec::new()),
                                    args: bstd::args::ArgList::given(std::vec::Vec::new()),
                                    host_name: Arc::from(""),
                                    seed: None,
                                    above: 0,
                                    limits: bstd::io::Limits::USUAL,
                                };
                                let io = bstd::io::Io::native_in(os, world).map_err(|_| {
                                    "in-process hosted program world could not be made"
                                })?;
                                let host = bstd::hosting::Hosting::new(
                                    io,
                                    hosted_args,
                                    hosted_grants,
                                    4096,
                                    shared,
                                );
                                let table = host.table();
                                Ok((host, table))
                            };
                            run_in_process(
                                &runner_bridge,
                                &folder,
                                entry_symbol,
                                native_start,
                                boot_image,
                                &arg_refs,
                                InProcessHanded::Hosted(make_hosted),
                                LauncherOwn::new(Dlsym),
                                shared,
                            )
                        }
                        EntryForm::Comptime => Err(RunModeError::NotBuilt {
                            what: "comptime entry routed to in-process JIT runner",
                        }),
                    };
                    let exit = match outcome {
                        Ok(status) => InProcessExit::Returned(status),
                        Err(RunModeError::Unwound) => InProcessExit::Unwound,
                        Err(why) => {
                            let detail = runner_bridge
                                .take_runtime_error()
                                .unwrap_or_else(|| format!("{why}"));
                            InProcessExit::Failed(detail)
                        }
                    };
                    let (lock, cv) = &*runner_finished;
                    let mut slot = lock.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                    *slot = Some(exit);
                    cv.notify_all();
                })
                .map_err(|_| RunError {
                    step: RunStep::Start,
                    proc: None,
                    fault: RunFault::Host {
                        what: "could not spawn in-process JIT runner thread",
                        os: 0,
                    },
                })?;

            Ok(Self { bridge, clock, finished, runner: Some(runner) })
        }

        fn join_runner(&mut self) -> Result<(), RunError> {
            if let Some(handle) = self.runner.take() {
                if let Err(payload) = handle.join() {
                    // RunFault::Host carries only static text. Report the payload
                    // here, preserving the run failure even with closed stderr.
                    let detail = crate::code_pool::failure::panic_payload_message(payload.as_ref());
                    if let Err(why) = writeln!(std::io::stderr(), "blaze: in-process JIT runner panicked: {detail}") {
                        bstd::error::ignored(why, super::Ignore::Unsaid);
                    }
                    return Err(Self::runner_error("in-process JIT runner panicked"));
                }
            }
            Ok(())
        }

        fn runner_error(what: &'static str) -> RunError {
            RunError { step: RunStep::Wait, proc: None, fault: RunFault::Host { what, os: 0 } }
        }

        fn exit_to_bstd(exit: InProcessExit) -> Exit {
            match exit {
                InProcessExit::Returned(code) => Exit::Exited(code),
                InProcessExit::Unwound => Exit::Signaled(6),
                InProcessExit::Failed(msg) => {
                    if !msg.is_empty() {
                        if let Err(why) = writeln!(std::io::stderr(), "blaze: {msg}") {
                            bstd::error::ignored(why, super::Ignore::Unsaid);
                        }
                    }
                    Exit::Exited(STOPPED)
                }
            }
        }
    }

    impl Drop for InProcessJitChild<'_> {
        fn drop(&mut self) {
            // An IPC error can bypass both wait and kill. Never detach the
            // runner while dropping its bridge and shared promotion ring.
            if self.runner.is_some() {
                self.bridge.request_stop();
                if let Err(why) = self.join_runner() {
                    // Drop may already be unwinding after a run error.
                    if let Err(error) = writeln!(std::io::stderr(), "blaze: failed to join guest during teardown: {why}") {
                        bstd::error::ignored(error, super::Ignore::Unsaid);
                    }
                }
            }
        }
    }

    #[test]
    fn dropping_child_joins_guest_and_worker_before_releasing_ring() {
        use core::sync::atomic::{AtomicBool, Ordering};
        use bstd::io::{Io, Limits, SimWorld};
        use super::TestValue;

        let io = Io::simulated(SimWorld::new(38, Limits::USUAL));
        let clock = io.need_clock().must("clock");
        let bridge = InProcessBridge::new().must("promotion ring");
        let ring = Arc::downgrade(&bridge);
        let worker_ring = ring.clone();
        let finished = Arc::new(AtomicBool::new(false));
        let joined = Arc::clone(&finished);
        let runner = std::thread::spawn(move || {
            let worker = std::thread::spawn(move || {
                assert!(worker_ring.upgrade().is_some(), "ring released during guest teardown");
            });
            worker.join().must("guest worker");
            joined.store(true, Ordering::Release);
        });
        drop(InProcessJitChild {
            bridge, clock: &clock, runner: Some(runner),
            finished: Arc::new((Mutex::new(None), Condvar::new())),
        });
        assert!(finished.load(Ordering::Acquire));
        assert!(ring.upgrade().is_none());
    }

    impl RunChild for InProcessJitChild<'_> {
        type Left = ();

        fn now(&self) -> Duration {
            self.clock.now().since_start()
        }

        fn recv_message<A: Allocator>(
            &mut self,
            into: &mut blaze_own::Vec<u8, A>,
            most: u32,
            deadline: Deadline,
        ) -> Result<Message, RunError> {
            loop {
                let whole = whole_messages(into.as_slice());
                if whole > 0 {
                    return Ok(Message::Whole { len: whole });
                }
                let body_len = if let [a, b, c, d, ..] = into.as_slice() {
                    Some(u32::from_be_bytes([*a, *b, *c, *d]))
                } else {
                    None
                };
                if let Some(body_len) = body_len {
                    if body_len > most {
                        return Err(RunError {
                            step: RunStep::Recv,
                            proc: None,
                            fault: RunFault::Channel(ChannelError::TooLong { len: body_len, most }),
                        });
                    }
                }
                let now = self.now();
                let wait = if deadline.passed(now) {
                    Duration::ZERO
                } else {
                    deadline.left(now).min(Duration::from_millis(50))
                };
                match self.bridge.recv_into(into, wait) {
                    InProcessRecv::Bytes(_) => {}
                    InProcessRecv::Closed => {
                        if into.is_empty() {
                            return Ok(Message::Closed);
                        }
                        let want = body_len.map_or(PREFIX, |len| {
                            PREFIX.saturating_add(usize::try_from(len).unwrap_or(usize::MAX))
                        });
                        return Err(RunError {
                            step: RunStep::Recv,
                            proc: None,
                            fault: RunFault::Channel(ChannelError::Torn {
                                have: into.len(),
                                want,
                            }),
                        });
                    }
                    InProcessRecv::TimedOut => {
                        if deadline.passed(self.now()) {
                            return Ok(Message::Deadline);
                        }
                    }
                }
            }
        }

        fn send(&mut self, bytes: &[u8], _deadline: Deadline) -> Result<(), RunError> {
            if self.bridge.send_to_guest(bytes) {
                Ok(())
            } else {
                Err(RunError {
                    step: RunStep::Send,
                    proc: None,
                    fault: RunFault::Channel(ChannelError::Hangup),
                })
            }
        }

        fn wait_ready(
            &mut self,
            want_read: bool,
            want_write: bool,
            deadline: Deadline,
        ) -> Result<ChannelReady, RunError> {
            let readable = want_read && self.bridge.has_parent_readable();
            if readable || want_write || !want_read {
                return Ok(ChannelReady { readable, writable: want_write });
            }
            let now = self.now();
            let wait = if deadline.passed(now) { Duration::ZERO } else { deadline.left(now) };
            let readable = self.bridge.wait_parent_readable(wait);
            Ok(ChannelReady { readable, writable: false })
        }

        fn wait_ready_or_wake(
            &mut self,
            want_read: bool,
            want_write: bool,
            wake: Option<&WakePipe>,
            deadline: Deadline,
        ) -> Result<(ChannelReady, bool), RunError> {
            let woken = wake.map_or(false, WakePipe::clear_if_armed);
            let readable = want_read && self.bridge.has_parent_readable();
            if readable || want_write || woken {
                return Ok((ChannelReady { readable, writable: want_write }, woken));
            }
            loop {
                let now = self.now();
                if deadline.passed(now) {
                    let readable = want_read && self.bridge.has_parent_readable();
                    let woken = wake.map_or(false, WakePipe::clear_if_armed);
                    return Ok((ChannelReady { readable, writable: false }, woken));
                }
                let left = deadline.left(now);
                let slice = if wake.is_some() { left.min(Duration::from_micros(250)) } else { left };
                let readable = want_read && self.bridge.wait_parent_readable(slice);
                let woken = wake.map_or(false, WakePipe::clear_if_armed);
                if readable || woken {
                    return Ok((ChannelReady { readable, writable: false }, woken));
                }
            }
        }

        fn wait(mut self, deadline: Deadline) -> Result<RunWaited<Self>, RunError> {
            let (lock, cv) = &*self.finished;
            let Ok(mut guard) = lock.lock() else {
                return Err(Self::runner_error("guest exit lock poisoned"));
            };
            while guard.is_none() {
                if self.runner.as_ref().map_or(false, JoinHandle::is_finished) {
                    drop(guard);
                    self.join_runner()?;
                    return Err(Self::runner_error("guest runner ended without a status"));
                }
                let now = self.now();
                if deadline.passed(now) {
                    drop(guard);
                    return Ok(Waited::Running(self));
                }
                let slice = deadline.left(now).min(Duration::from_millis(50));
                let Ok((next, _)) = cv.wait_timeout(guard, slice) else {
                    return Err(Self::runner_error("guest exit lock poisoned during wait"));
                };
                guard = next;
            }
            let exit = guard.take().ok_or_else(|| Self::runner_error("guest exit missing after wait"))?;
            drop(guard);
            self.join_runner()?;
            Ok(Waited::Ended(Reaped { exit: Self::exit_to_bstd(exit), left: () }))
        }

        fn kill(mut self) -> Result<Reaped<Self::Left>, RunError> {
            self.bridge.request_stop();
            self.join_runner()?;
            let Ok(mut guard) = self.finished.0.lock() else {
                return Err(Self::runner_error("guest exit lock poisoned during kill"));
            };
            let exit = guard.take().ok_or_else(|| Self::runner_error("guest runner ended without a status"))?;
            drop(guard);
            Ok(Reaped { exit: Self::exit_to_bstd(exit), left: () })
        }

        fn terminate(&mut self) -> Result<(), RunError> {
            self.bridge.request_stop();
            Ok(())
        }
    }
}

/// Recompile edits for the same selected target and settings as the running child.
struct LiveDriver<'s> {
    session: &'s mut crate::hot_reload::LiveReloadSession,
    cx: &'s Cx,
    err: &'s bstd::out::Out,
    picked: &'s crate::run_package::Program<'s>,
    program_unit: blaze_id::CrateItemKey,
    builder: Builder,
    shelf: &'s str,
}

impl Drop for LiveDriver<'_> {
    fn drop(&mut self) {
        // A child exit or transport error can end the loop before the reply arrives.
        self.session.defer_pending();
    }
}

/// Both launch routes hand the same run state to the child driver.
struct TieredRun<'s, 'r, 'a, 'm, 't, 'b, 'n, 'id, F: Front> {
    cx: &'s Cx,
    err_stream: &'s bstd::out::Out,
    clock: &'s Clock,
    needs: &'s mut Needs<'a>,
    lazy: &'s mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, bstd::io::LentDriver>, Chosen<'r, 'a>>,
    ahead: &'s [u8],
    lent: &'m crate::store::CommandLent,
    builder: &'b Builder,
    machine: ExportLtoMachine,
    tier_arena: &'t Arena,
    procs: crate::job_texts::Procs<'n>,
    host_cores: usize,
    heap: &'static blaze_own::Heap,
    wave: Option<ReachableWave<'a>>,
    startup_spec_jobs: &'s mut Covariant<'a, CapVec<(run_parent::PooledJob, u64)>>,
    tier_table: &'s mut SymbolTierTable<'id, 't>,
    brand_alloc: &'s BrandedAlloc<'id, Alloc<'a>>,
    opt_cas_keys: &'s mut Covariant<'a, CapVec<(CasKey, CasKey)>>,
    blzlir_cas_keys: &'s mut Covariant<'a, CapVec<CasKey>>,
    pending_typed_batches: &'s mut GuardedVec<'static, WorkerTypedBatch>,
    pending_dep_air: &'s mut GuardedVec<'static, DepBodyIrRecord>,
    hit_program_air: &'s mut Scratch<'a, CasKey>,
    live_reload: Option<LiveDriver<'s>>,
    alloc: Alloc<'a>,
}

fn run_program_tiered<'h, 'm, 't, 'b, F: Front<Maker = run_parent::VerifiedRunMaker<'h>>>(
    run: TieredRun<'_, '_, '_, 'm, 't, 'b, '_, '_, F>,
    env: &bstd::env::Env,
    out_stream: &bstd::out::Out,
    spawner: &Spawner,
    launch: &run_loop::Launch<'_>,
    route: LaunchRoute,
    #[cfg(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
        all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
    ))]
    inproc: &InProcessLaunch<'_>,
) -> Result<Ran, LoopError>
where
    'm: 't,
    'h: 'b,
{
    #[cfg(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
        all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
    ))]
    if route == LaunchRoute::InProcess {
        run.lazy.watch().see(Step::Started);
        let child = in_process_jit::InProcessJitChild::start(inproc, run.clock, run.heap)
            .map_err(LoopError::Start)?;
        let mut dock = crate::split_pane_driver::NoopJitDock;
        let mut signals = in_process_jit::InProcessSignals;
        return run_program_tiered_with_child(run, child, &mut dock, &mut signals);
    }

    // Preserve the original direct streams when isolating Darwin guests.
    let (mut split_driver, pty_slave) = if route == LaunchRoute::WithGrants || cfg!(target_os = "macos") {
        (SplitPaneDriver::passthrough(), None)
    } else {
        SplitPaneDriver::prepare(env, out_stream, run.err_stream).map_err(LoopError::SplitPane)?
    };
    #[cfg(unix)]
    let streams = match &pty_slave {
        Some(slave) => Streams::pty_outputs(slave.fd()),
        None => Streams::INHERIT,
    };
    #[cfg(not(unix))]
    let streams = Streams::INHERIT;
    let spec = RunSpec {
        program: launch.launcher,
        arg0: Some(launch.arg0),
        args: launch.args,
        env: launch.env,
        dir: launch.dir,
        streams,
        own_group: false,
        parent_death: ParentDeath::STRONGEST,
    };
    run.lazy.watch().see(Step::Started);
    let Started { child, pipes: _ } = spawner.start_served(run.cx, &spec).map_err(LoopError::Start)?;
    split_driver.set_child_pid(child.id().0);
    // Close parent's copy of the PTY slave immediately after spawn so child exit triggers EOF/EIO
    // on the PTY master without hanging.
    drop(pty_slave);
    let mut held = ForegroundGuard::enter().map_err(LoopError::Signals)?;
    let ran = run_program_tiered_with_child(run, child, &mut split_driver, &mut held);
    drop(held);
    ran
}

fn run_program_tiered_with_child<'h, 'm, 't, 'b, F: Front<Maker = run_parent::VerifiedRunMaker<'h>>>(
    run: TieredRun<'_, '_, '_, 'm, 't, 'b, '_, '_, F>,
    child: impl RunChild,
    dock: &mut impl JitDock,
    signals: &mut impl ParentSignals,
) -> Result<Ran, LoopError>
where
    'm: 't,
    'h: 'b,
{
    let TieredRun {
        cx, err_stream, clock, needs, lazy, ahead, lent, builder, machine, tier_arena, procs,
        host_cores, heap, wave, startup_spec_jobs, tier_table, brand_alloc, opt_cas_keys, blzlir_cas_keys,
        pending_typed_batches, pending_dep_air, hit_program_air, live_reload, alloc,
    } = run;
    let shared = heap.shared();
    let isa = builder.isa;
    let dep_air_pool = DepBodyIrPool::new_in(shared);
    let blzlir_cache = BlzlirBodyCache::new_in(shared);
    let backing_slot: core::cell::OnceCell<PoolBacking<'h, '_>> = core::cell::OnceCell::new();

    let mut inbox = Vec::new_in(alloc);
    let mut out = wire_out(alloc);
    let bounds = Bounds::run();
    let pool_clock = PoolClock::Bstd(clock);
    // Warm `Held::Today` boot-image hit stays 100% cold (`lazy.is_cold() == true`) with 0 workers
    // spawned upfront; cold/incremental runs spawn `CodePool::start_tiered_jit` eagerly so startup
    // speculative jobs compile while the child boots.
    let initial_pctx = if !lazy.is_cold() { lazy.prefetch_context() } else { None };

    // Drain every pool even after a failure. Preserve the child error and
    // report secondary failures instead of silently discarding them.
    let shutdown_error = |result: Result<Ran, LoopError>, why: LoopError| {
        match result {
            Ok(_) => Err(why),
            Err(first) => {
                if let Err(unsaid) = err_stream.line(cx, format_args!("blaze run: worker shutdown: {why}")) {
                    bstd::error::ignored(unsaid, Ignore::Unsaid);
                }
                bstd::error::ignored(why, Ignore::ShutdownReported);
                Err(first)
            }
        }
    };

    let ran = {
        let scope = cx.scope();
        let avail_cores = host_cores.min(bstd::int::idx(cx.workers()));
        let base_jit_config =
            JitConfig::for_cores(avail_cores, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
        let tier_up_inflight = base_jit_config.max_tier_up_inflight.max(MAX_INFLIGHT_TIERUP);
        // `Scope::must_overlap` reserves 1 worker for this coordinator thread, so at most
        // `scope.workers().saturating_sub(1)` Tier-0 + Tier-1 workers can overlap concurrently.
        // Partition that budget ONCE upfront so Tier-1 cached/opt workers and Tier-0 compile
        // workers never collide, and `JitScheduler` + `LiveTieredPool` share exact worker-ID bounds.
        let (compile_want, tier_up_want) = partition_tiered_workers(scope.workers(), base_jit_config);
        scope.narrow_workers(
            NonZeroU32::MIN.saturating_add(compile_want.saturating_add(tier_up_want)),
            bstd::task::Class::Foreground,
        );
        let config_for = |compile_workers: u32, tier_up_workers| JitConfig {
            compile_workers,
            tier_up_workers,
            reserve_demand_workers: if compile_workers >= 2 {
                base_jit_config.reserve_demand_workers.min(compile_workers - 1).max(1)
            } else {
                0
            },
            max_tier_up_inflight: tier_up_inflight,
            ..base_jit_config
        };
        let pool_config = config_for(compile_want, tier_up_want);

        let mut result = {
            let eager_result = match initial_pctx {
                Some(ref pctx) => {
                    let backing = backing_slot.get_or_init(|| {
                        build_pool_backing(pctx, builder, &dep_air_pool)
                    });
                    CodePool::start_tiered_jit(
                        cx,
                        &scope,
                        pool_clock,
                        &backing.source,
                        &backing.shared_front,
                        procs,
                        pool_config,
                        tier_arena,
                        Some(&blzlir_cache),
                        machine,
                        true,
                        None,
                        heap,
                    )
                    .map(Some)
                    .map_err(|err| tiered_jit_error([0; 32], err, shared))
                }
                None => Ok(None),
            };

            match eager_result {
            Err(err) => Err(err),
            Ok(eager_pool) => {
                let jit_config = match eager_pool.as_ref() {
                    Some(started) => config_for(
                        u32::try_from(started.compile_workers()).unwrap_or(1).max(1),
                        u32::try_from(started.tier_up_workers()).unwrap_or(0),
                    ),
                    None => pool_config,
                };

                let mut live_pool = LiveTieredPool {
                    cx,
                    scope: &scope,
                    pool_clock,
                    procs,
                    builder,
                    dep_air_pool: &dep_air_pool,
                    blzlir_cache: &blzlir_cache,
                    backing_slot: &backing_slot,
                    tier_arena,
                    machine,
                    pool_config,
                    heap,
                    wake: None,
                    pool: eager_pool,
                    cached_lir_pool: None,
                    pending_typed: pending_typed_batches,
                    pending_dep_air,
                    next_row: 0,
                };

                let mut result = drive_tiered_with_live(
                    child,
                    needs,
                    lazy,
                    ahead,
                    &bounds,
                    signals,
                    &mut inbox,
                    &mut out,
                    lent,
                    isa,
                    machine,
                    jit_config,
                    &mut live_pool,
                    dock,
                    shared,
                    startup_spec_jobs,
                    wave,
                    tier_table,
                    brand_alloc,
                    opt_cas_keys,
                    blzlir_cas_keys,
                    live_reload,
                    alloc,
                );
                // The driver has reaped the guest (or failed). Stop both producers
                // before finishing the UI or joining either pool. Keep result channels
                // open through join so completed code and partial LIR remain durable.
                if let Some(cached) = &live_pool.cached_lir_pool {
                    cached.request_stop();
                }
                if let Some(pool) = &live_pool.pool {
                    pool.request_stop();
                }
                dock.finish();
                let mut persist_done = |done: TierUpOutcome<'t>| {
                    persist_tier_up(
                        done, needs, lazy, Some(&blzlir_cache), tier_table, brand_alloc, opt_cas_keys,
                    );
                };
                if let Some(pool) = live_pool.pool.take() {
                    if let Err(why) = pool.join_and_drain(WALK_END_WAIT, &mut persist_done, |(_, outcome)| {
                        if let Some(batch) = outcome.pending {
                            live_pool.pending_typed.push(batch);
                        }
                        if let Some(dep_ir) = outcome.dep_body_ir {
                            live_pool.pending_dep_air.push(dep_ir);
                        }
                    }) {
                        result = shutdown_error(result, tiered_jit_error([0; 32], why, shared));
                    }
                }
                if let Some(cached) = live_pool.cached_lir_pool.take() {
                    if let Err(why) = cached.join_and_drain(WALK_END_WAIT, persist_done) {
                        result = shutdown_error(result, tiered_jit_error([0; 32], why, shared));
                    }
                }
                drop(live_pool);
                result
            }
        }
        };

        let ending = cx.until(pool_clock.deadline_after(WALK_END_WAIT));
        if let Err(why) = scope.join(&ending) {
            result = shutdown_error(result, tiered_jit_error([0; 32], why, shared));
        }
        result
    };
    if let Some(backing) = backing_slot.get() {
        with alloc = alloc { backing.source.drain_hit_program_air(hit_program_air); }
    }

    ran
}

/// Live completions and post-exit drains retain the same LIR, opt roots and promotion state.
/// Cancellation may still yield reusable LIR without proving that a symbol is non-tierable.
fn persist_tier_up<'r, 'a, 'm, 't, 'id, F: Front, D: Driver>(
    done: TierUpOutcome<'t>,
    needs: &Needs<'a>,
    lazy: &Lazy<'r, 'a, TierUpFront<'a, 'm, F, D>, Chosen<'r, 'a>>,
    blzlir_cache: Option<&BlzlirBodyCache>,
    table: &mut SymbolTierTable<'id, 't>,
    brand_alloc: &BrandedAlloc<'id, Alloc<'_>>,
    opt_cas_keys: &mut Covariant<'a, CapVec<(CasKey, CasKey)>>,
) -> bool {
    let front = lazy.image_sources().0;
    let sym = done.symbol;
    if let Some((key, bytes)) = done.built_lir {
        if let Some(cache) = blzlir_cache {
            cache.insert(CodeSymbol(sym), bytes);
        }
        front.persist_blzlir_bytes(CodeSymbol(sym), done.base_key, key, bytes);
    }
    let Some((record_id, code_bytes)) = done.compiled else {
        if !done.cancelled {
            table.mark_newly_no_tierup(brand_alloc, sym);
        }
        return false;
    };
    let code_bytes = match read_record(code_bytes) {
        Ok(view) => view.verified_bytes(),
        Err(why) => {
            front.defer_error(ParentError::Decode { symbol: sym, why });
            return false;
        }
    };
    let alloc = opt_cas_keys.get().1;
    let first_binding = opt_cas_keys.len();
    table.save_opt(sym, || {
        save_opt_cas_with_inlined(
            front.lent, sym, done.base_key, front.isa, front.machine.features, front.producer(), code_bytes.bytes(), done.inlined_callees,
            |s| needs.symbol_slot_key(s).map(|(_, k)| k.0.0), opt_cas_keys, alloc,
        )
    });
    // The save appends the code pointer and optionally its inline manifest.
    // Both survive even if the guest cannot accept the live dispatch.
    table.bind_opts(brand_alloc, &opt_cas_keys.as_slice()[first_binding..]);
    if needs.published_record(&sym) == Some(RecordId(record_id)) {
        table.mark_newly_no_tierup(brand_alloc, sym);
        return false;
    }
    match OptForTierUp::check(sym, code_bytes, lazy, needs) {
        Ok(Some(_)) => {}
        Ok(None) => {
            front.opt_rejected_target();
            return false;
        }
        Err(why) => {
            front.defer_error(why);
            return false;
        }
    }
    if done.inlined_callees.iter().any(|(callee, _)| needs.symbol_slot_key(callee).is_none()) {
        return false;
    }
    let callees = inlined_symbols(done.inlined_callees, alloc);
    table.record_promoted(brand_alloc, sym, record_id, code_bytes, callees.as_slice());
    true
}

/// Resolves a Tier-1 opt tier-up dispatch payload for `(slot, sym, base_key)` without blocking
/// the parent thread on LIR lowering:
/// - O(1) `BLZLIR03` CAS hit -> warms [`BlzlirBodyCache`] (root + bounded CAS-cached direct callees)
///   and returns `TierUpDispatch::FromCachedLir`
/// - Only a live request may start a background lowering job on a cache miss.
#[expect(clippy::too_many_arguments, reason = "non-blocking Tier-1 opt job preparation over CAS, Lazy, Needs, and BlzlirBodyCache")]
fn prepare_tier_up_dispatch<'r, 'a, 'm, 't, F: Front, StoreD: Driver>(
    slot: Slot,
    sym: [u8; 32],
    base_key: [u8; 32],
    policy: TierUpLoweringPolicy,
    needs: &Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    lent: &'m Lent<StoreD, StoreAlloc>,
    blzlir_cache: Option<&BlzlirBodyCache>,
    isa: Isa,
    machine: ExportLtoMachine,
    shared: SharedAlloc<'static>,
    blzlir_cas_keys: &mut Covariant<'a, CapVec<CasKey>>,
    alloc: Alloc<'a>,
) -> Result<run_parent::TierUpPlan<TierUpDispatch<'t>>, ParentError>
where
    'm: 't,
{
    use run_parent::TierUpPlan;

    if let Some(hit) = CachedLir::probe(lazy, lent, needs, sym, LirProbe::Root(base_key), isa, machine) {
        let blzlir_bytes = hit.retain(blzlir_cas_keys);
        if let Some(cache) = blzlir_cache {
            cache.insert(CodeSymbol(sym), blzlir_bytes);
            let mut direct_callees = with alloc = alloc { Scratch::new() };
            with alloc = alloc {
                scan_blzlir_direct_callees(blzlir_bytes, MAX_TIER1_CALLEE_PROBES, &mut direct_callees);
            }
            for &callee_sym in direct_callees.iter() {
                if callee_sym.0 == sym || cache.contains(callee_sym) {
                    continue;
                }
                if let Some(hit) =
                    CachedLir::probe(lazy, lent, needs, callee_sym.0, LirProbe::Callee, isa, machine)
                {
                    cache.insert(callee_sym, hit.retain(blzlir_cas_keys));
                }
            }
        }
        return Ok(TierUpPlan::Ready(TierUpDispatch::FromCachedLir { slot, symbol: sym, base_key, blzlir_bytes }));
    }
    Ok(match policy {
        TierUpLoweringPolicy::CachedOnly => TierUpPlan::Unavailable,
        TierUpLoweringPolicy::AllowFrontendLower => {
            let producer = lazy.image_sources().0.producer();
            match lazy.begin_blzlir_job(sym, base_key, producer, machine, shared)? {
                TierUpPlan::Ready(job) => TierUpPlan::Ready(TierUpDispatch::LowerAndOptimize { slot, job }),
                TierUpPlan::NonInstance => TierUpPlan::NonInstance,
                TierUpPlan::Unavailable => TierUpPlan::Unavailable,
            }
        }
    })
}

/// Only a request from the child can authorize frontend lowering and requires a wire reply.
enum TierUpTrigger<'a> {
    Overlay(&'a mut BootOverlay),
    Proactive(u64),
    Runtime(Slot, TierUpLoweringPolicy),
}

#[expect(clippy::too_many_arguments, reason = "Tier-1 opt trigger over CAS, Lazy, JitScheduler, and wire output")]
fn request_tier_up<'r, 'a, 'm, 't, 'id, F: Front, StoreD: Driver>(
    sym: [u8; 32],
    trigger: TierUpTrigger<'_>,
    now: Nanos,
    needs: &Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    blzlir_cache: Option<&BlzlirBodyCache>,
    shared: SharedAlloc<'static>,
    tier_table: &mut SymbolTierTable<'id, 't>,
    brand_alloc: &BrandedAlloc<'id, Alloc<'_>>,
    opt_cas_keys: &mut Covariant<'a, CapVec<(CasKey, CasKey)>>,
    blzlir_cas_keys: &mut Covariant<'a, CapVec<CasKey>>,
    pending_tier_up_jobs: &mut ByHash<[u8; 32], TierUpDispatch<'t>, Alloc<'a>>,
    sched: &mut JitScheduler<'a>,
    out_flush: &mut OutFlush,
    out: &mut WireOut<Alloc<'a>>,
    tier_up_seq: &mut u64,
    out_effects: &mut GuardedVec<'a, JitEffect>,
    alloc: Alloc<'a>,
) -> Result<(), LoopError>
where
    'm: 't,
{
    let (requested, priority, policy, replay) = match trigger {
        TierUpTrigger::Overlay(accepted) => (None, 0, TierUpLoweringPolicy::CachedOnly, Some(accepted)),
        TierUpTrigger::Proactive(weight) => {
            if weight < crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD {
                return Ok(());
            }
            (None, weight, TierUpLoweringPolicy::CachedOnly, None)
        }
        TierUpTrigger::Runtime(slot, policy) => {
            let weight = tier_table.pgo_weight(&sym);
            let priority = if weight > 0 { weight } else { u64::from(TIER_UP_CALL_THRESHOLD) };
            (Some(slot), priority, policy, None)
        }
    };
    if lazy.image_sources().0.live {
        if let Some(slot) = requested {
            append_tier_up_skip(tier_up_seq, slot, sym, alloc, out)?;
        }
        return Ok(());
    }
    let known = sched.is_tier_up_known(TIERED_RUN_ID, RunSymbol(sym));
    let mut enqueue = |slot: Slot| {
        sched
            .step(
                JitEvent::RequestTierUp {
                    run: TIERED_RUN_ID,
                    slot: SlotId(slot.0),
                    symbol: RunSymbol(sym),
                    priority,
                    proactive: requested.is_none(),
                    now,
                },
                out_effects,
            )
            .map_err(|err| jit_sched_error(sym, err, shared))
    };
    // A live request can join a proactive job. Never dispatch the same symbol twice.
    if known {
        if let Some(slot) = requested {
            enqueue(slot)?;
        }
        return Ok(());
    }
    let mut values = Covariant::new(CapVec::new(), alloc);
    let mut inlined = Covariant::new(CapVec::new(), alloc);
    if let Some((slot, prom)) = requested.zip(tier_table.promoted_of(&sym)) {
        let resolved = VerifiedPromotion::resolve(sym, prom, lazy, needs, &mut values, &mut inlined)
            .map_err(LoopError::Parent)?;
        if let Some(ready) = resolved {
            append_tier_up_ready(tier_up_seq, slot, sym, ready, alloc, out)?;
        } else {
            append_tier_up_skip(tier_up_seq, slot, sym, alloc, out)?;
        }
        return Ok(());
    }
    let front = lazy.image_sources().0;
    let eligible = !tier_table.should_skip_tier_up(&sym) && !front.is_opt_served_on_first_need(&sym);
    let Some((published_slot, base_key)) = eligible.then(|| needs.symbol_slot_key(&sym)).flatten() else {
        if let Some(slot) = requested {
            append_tier_up_skip(tier_up_seq, slot, sym, alloc, out)?;
        }
        return Ok(());
    };
    let slot = requested.unwrap_or(published_slot);
    let (lent, isa, machine) = (front.lent, front.isa, front.machine);
    let first_binding = opt_cas_keys.len();
    let mut inlined_deps = Covariant::new(CapVec::new(), alloc);
    let cached = front.cached_opt(
        sym, base_key, |s| needs.symbol_slot_key(s).map(|(_, k)| k.0.0), Some(&mut inlined_deps), opt_cas_keys,
    ).map_err(LoopError::Parent)?;
    tier_table.bind_opts(brand_alloc, &opt_cas_keys.as_slice()[first_binding..]);
    if let Some(code_bytes) = cached {
        let record_id = blaze_blake3::hash(code_bytes.bytes());
        let callees = inlined_symbols(inlined_deps.as_slice(), alloc);
        let prom = PromotedOpt { record_id, code_bytes, inlined_callees: callees.as_slice() };
        let Some(ready) = VerifiedPromotion::resolve(sym, prom, lazy, needs, &mut values, &mut inlined)
            .map_err(LoopError::Parent)? else {
            lazy.image_sources().0.opt_rejected_target();
            if requested.is_some() {
                append_tier_up_skip(tier_up_seq, slot, sym, alloc, out)?;
            }
            return Ok(());
        };
        if needs.published_record(&sym) == Some(RecordId(record_id)) {
            tier_table.mark_newly_no_tierup(brand_alloc, sym);
        } else {
            // The crash reporter needs the same CAS record as the child on
            // both overlay hits and ordinary proactive/runtime replays.
            lazy.image_sources().0.loaded_opt_records.borrow_mut().insert(record_id, code_bytes.bytes());
            if let Some(accepted) = replay {
                tier_table.mark_loaded_opt(brand_alloc, sym);
                accepted.insert(sym);
            } else {
                tier_table.record_promoted(brand_alloc, sym, record_id, code_bytes, callees.as_slice());
                tier_table.cas_replayed = tier_table.cas_replayed.saturating_add(1);
            }
            if requested.is_none() {
                out_flush.compact(out);
            }
            append_tier_up_ready(tier_up_seq, slot, sym, ready, alloc, out)?;
            return Ok(());
        }
    } else if replay.is_none() {
        match prepare_tier_up_dispatch(
            slot, sym, base_key.0.0, policy, needs, lazy, lent, blzlir_cache, isa, machine,
            shared, blzlir_cas_keys, alloc,
        ) {
            Ok(run_parent::TierUpPlan::Ready(dispatch)) => {
                enqueue(slot)?;
                // The scheduler may decline proactive requests at capacity.
                if sched.is_tier_up_known(TIERED_RUN_ID, RunSymbol(sym)) {
                    pending_tier_up_jobs.insert(sym, dispatch);
                }
                return Ok(());
            }
            Ok(run_parent::TierUpPlan::NonInstance) => tier_table.mark_newly_no_tierup(brand_alloc, sym),
            Ok(run_parent::TierUpPlan::Unavailable) => {}
            Err(why) => {
                // Release the child with Skip, then report the failure after draining workers.
                lazy.image_sources().0.defer_error(why);
            }
        }
    }
    if requested.is_some() {
        append_tier_up_skip(tier_up_seq, slot, sym, alloc, out)?;
    }
    Ok(())
}

type PendingCompiles<'a> = ByHash<[u8; 32], run_parent::PooledJob, Alloc<'a>>;

fn compile_affinity(job: &run_parent::PooledJob) -> u64 {
    bstd::int::Cast::<u128, u64>::truncate(job.order.tabled.0)
}

// Walk retains the immutable content key, even if the instance pointer moves.
fn enqueue_speculative(
    jobs: &mut Covariant<'_, CapVec<(run_parent::PooledJob, u64)>>,
    pending: &mut PendingCompiles<'_>,
    sched: &mut JitScheduler<'_>,
    now: Nanos,
    effects: &mut GuardedVec<'_, JitEffect>,
    shared: SharedAlloc<'static>,
) -> Result<(), LoopError> {
    let run = TIERED_RUN_ID;
    // Pop in dispatch order while retaining the buffer for the next batch.
    jobs.reverse();
    while let Some((job, weight)) = jobs.pop() {
        let symbol = RunSymbol(job.symbol);
        // A demand may already have promoted this job. Keep its in-flight state.
        if sched.is_compile_active(run, symbol) {
            continue;
        }
        let affinity = Some(compile_affinity(&job));
        pending.insert(symbol.0, job);
        sched.step_with_affinity(JitEvent::EnqueueSpeculative { run, symbol, weight, now }, affinity, effects)
            .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
    }
    Ok(())
}

/// A staged or in-flight compile that a demand must join.
struct DemandTarget {
    dep: [u8; 32],
    affinity: Option<u64>,
}

impl DemandTarget {
    fn stage(
        requested: [u8; 32],
        lookup: PooledLookup,
        pending: &mut PendingCompiles<'_>,
        wave: Option<&mut ReachableWave<'_>>,
    ) -> Option<Self> {
        let target = match lookup {
            PooledLookup::Ready | PooledLookup::Unknown => return None,
            PooledLookup::Begun(job) => {
                let target = Self { dep: job.symbol, affinity: Some(compile_affinity(&job)) };
                pending.insert(target.dep, job);
                target
            }
            PooledLookup::AlreadyInFlight { waiting_on } => Self {
                dep: waiting_on,
                affinity: pending.get(&waiting_on).map(compile_affinity),
            },
        };
        if let Some(frontier) = wave {
            if target.dep == requested {
                frontier.promote(requested);
            } else {
                frontier.claim(target.dep);
            }
        }
        Some(target)
    }

    /// Resumed demands already have their waiters in the scheduler.
    fn schedule(
        self,
        sched: &mut JitScheduler<'_>,
        symbol: RunSymbol,
        waiter: Option<Waiter>,
        now: Nanos,
        effects: &mut GuardedVec<'_, JitEffect>,
        shared: SharedAlloc<'static>,
    ) -> Result<(), LoopError> {
        let run = TIERED_RUN_ID;
        let event = if self.dep != symbol.0 {
            JitEvent::BlockDemandOn { run, symbol, dep: RunSymbol(self.dep), waiter, now }
        } else if let Some(waiter) = waiter {
            JitEvent::DemandTrap { run, symbol, waiter }
        } else {
            sched.promote_resumed_to_compile_with_affinity(run, symbol, self.affinity, effects);
            return Ok(());
        };
        sched.step_with_affinity(event, self.affinity, effects)
            .map_err(|err| jit_sched_error(symbol.0, err, shared))
    }
}

fn begin_dock_worker<F: Front, R: run_parent::Folder>(
    dock: &mut impl JitDock,
    lazy: &mut Lazy<'_, '_, F, R>,
    worker: u32,
    tier: JitTier,
    symbol: RunSymbol,
    at_ms: u64,
) {
    let mut label;
    let name = if dock.wants_labels() {
        label = DockLabelBuf::new();
        match format_dock_symbol(lazy, symbol.0, &mut label) {
            Ok(()) => label.as_str(),
            Err(fmt::Error) => "JIT symbol formatting failed",
        }
    } else {
        ""
    };
    dock.begin_worker(u16::try_from(worker).unwrap_or(0), tier, name, at_ms);
}

struct TieredState<'a, 't> {
    sched: JitScheduler<'a>,
    open: bool,
    served: u64,
    out_flush: OutFlush,
    tier_up_seq: u64,
    wave: Option<ReachableWave<'a>>,
    replay: Option<run_parent::DemandReplay<'a>>,
    pending_compile_jobs: PendingCompiles<'a>,
    pending_tier_up_jobs: ByHash<[u8; 32], TierUpDispatch<'t>, Alloc<'a>>,
    pending_osr_ready: ByHash<([u8; 32], u32), PendingOsrReady<'a>, Alloc<'a>>,
    settle_blocked: ByHash<[u8; 32], [u8; 32], Alloc<'a>>,
    effects: GuardedVec<'a, JitEffect>,
    follow_effects: GuardedVec<'a, JitEffect>,
    new_spec_jobs: Covariant<'a, CapVec<(run_parent::PooledJob, u64)>>,
    new_cached_ready: Covariant<'a, CapVec<[u8; 32]>>,
}

enum Turn {
    Drain(Nanos),
    Refill,
}

/// Processes all queued `JitScheduler` effects (including cascading follow-on effects from
/// `ResumeBlockedDemand`, newly discovered static dependencies, cached pass-through publishes,
/// and newly discovered callees).
#[expect(clippy::too_many_arguments, reason = "shared effect-drain helper for drive_tiered_with_live")]
fn drain_tiered_effects<'r, 'a, 'm, 't, 'id, C, F, StoreD, P, D>(
    turn: Turn,
    state: &mut TieredState<'a, 't>,
    run_start: Duration,
    child: &mut C,
    bounds: &Bounds,
    needs: &mut Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    out: &mut WireOut<Alloc<'a>>,
    lent: &'m Lent<StoreD, StoreAlloc>,
    isa: Isa,
    machine: ExportLtoMachine,
    jit_config: JitConfig,
    pool: &mut P,
    dock: &mut D,
    shared: SharedAlloc<'static>,
    tier_table: &mut SymbolTierTable<'id, 't>,
    brand_alloc: &BrandedAlloc<'id, Alloc<'_>>,
    opt_cas_keys: &mut Covariant<'a, CapVec<(CasKey, CasKey)>>,
    blzlir_cas_keys: &mut Covariant<'a, CapVec<CasKey>>,
    alloc: Alloc<'a>,
) -> Result<(), LoopError>
where
    'm: 't,
    C: RunChild,
    F: Front,
    StoreD: Driver,
    P: TieredPool<'r, 'a, 'm, 't, F, StoreD>,
    D: JitDock,
{
    let now_ns = match turn {
        Turn::Drain(now) => now,
        Turn::Refill => {
            if !state.open {
                return Ok(());
            }
            let Some(frontier) = state.wave.as_mut() else { return Ok(()) };
            let limit = frontier.limit(jit_config);
            for _ in 0..jit_config.compile_workers {
                // Each parent may spend the last permit. Keep the rest
                // queued until demand or confirmed execution earns more.
                if !lazy.can_prefetch_wave(limit) {
                    break;
                }
                let cached_start = state.new_cached_ready.len();
                let front = pool.shared_front();
                let depth = if let Some(job) = state.replay.as_mut().and_then(|prior| {
                    prior.next(lazy, needs, limit, shared, &mut state.new_cached_ready)
                }) {
                    with alloc = alloc { state.new_spec_jobs.push((job, 0)) };
                    1
                } else if state.new_cached_ready.len() != cached_start {
                    1
                } else {
                    let Some((parent, depth)) = frontier.next_parent(limit) else { break };
                    lazy.prefetch_wave(
                        parent, depth, &*tier_table, limit, shared, front, frontier,
                        &mut state.new_spec_jobs, &mut state.new_cached_ready,
                    );
                    depth
                };
                for &sym in &state.new_cached_ready.as_slice()[cached_start..] {
                    frontier.ready(sym, depth);
                }
                let world = pool.world_image();
                while let Some((job, _)) = state.new_spec_jobs.pop() {
                    // Only a blocked probe's resume may release its waiters.
                    if state.sched.is_compile_active(TIERED_RUN_ID, RunSymbol(job.symbol)) {
                        lazy.abandon_pooled_symbol(job.symbol).map_err(LoopError::Parent)?;
                    } else if frontier.enqueue(job.symbol, depth, Locality::of(&job, world.as_ref(), front)) {
                        state.pending_compile_jobs.insert(job.symbol, job);
                    } else if !state.pending_compile_jobs.contains_key(&job.symbol) {
                        lazy.abandon_pooled_symbol(job.symbol).map_err(LoopError::Parent)?;
                    }
                }
            }
            let refill_now = nanos_of(child.now());
            frontier.dispatch(jit_config, &mut state.sched, TIERED_RUN_ID, refill_now, &mut state.effects)
                .map_err(|(sym, why)| jit_sched_error(sym, why, shared))?;
            refill_now
        }
    };
    let TieredState {
        sched, open, served, out_flush, tier_up_seq, wave, pending_compile_jobs,
        pending_tier_up_jobs, pending_osr_ready, settle_blocked, effects, follow_effects,
        new_spec_jobs, new_cached_ready, ..
    } = state;
    let elapsed_ms_of = |at: Duration| u64::try_from(at.saturating_sub(run_start).as_millis()).unwrap_or(u64::MAX);
    loop {
        while !effects.is_empty() {
            follow_effects.clear();
            for effect in effects.iter().copied() {
                match effect {
                    JitEffect::DispatchCompile { worker, symbol, class, .. } => {
                        // A resumed demand can arrive without a staged job. Clear a stale
                        // self-flight once, then dispatch or explicitly release the worker.
                        let probe = if let Some(job) = pending_compile_jobs.remove(&symbol.0) {
                            PooledLookup::Begun(job)
                        } else {
                            match lazy.begin_pooled_demand(&WireSymbol(symbol.0), shared).map_err(LoopError::Parent)? {
                                PooledLookup::AlreadyInFlight { waiting_on } if waiting_on == symbol.0 => {
                                    let _ = lazy.abandon_pooled_symbol(symbol.0).map_err(LoopError::Parent)?;
                                    lazy.begin_pooled_demand(&WireSymbol(symbol.0), shared).map_err(LoopError::Parent)?
                                }
                                other => other,
                            }
                        };
                        let ready = match probe {
                            PooledLookup::Begun(job) if job.symbol == symbol.0 => {
                                pool.dispatch_compile(worker, job, lazy)?;
                                if class == blaze_run::jit_sched::JobClass::Demand {
                                    if let Some(frontier) = wave.as_mut() {
                                        frontier.started(worker);
                                    }
                                }
                                begin_dock_worker(dock, lazy, worker.0, JitTier::Jit, symbol, elapsed_ms_of(child.now()));
                                continue;
                            }
                            PooledLookup::Begun(job) => {
                                settle_blocked.insert(symbol.0, job.symbol);
                                pending_compile_jobs.insert(job.symbol, job);
                                false
                            }
                            PooledLookup::AlreadyInFlight { waiting_on } if waiting_on == symbol.0 => {
                                return Err(LoopError::Parent(ParentError::NotReady { symbol: symbol.0 }));
                            }
                            PooledLookup::AlreadyInFlight { waiting_on } => {
                                settle_blocked.insert(symbol.0, waiting_on);
                                false
                            }
                            PooledLookup::Ready => true,
                            PooledLookup::Unknown => false,
                        };
                        if let Some(frontier) = wave.as_mut() {
                            frontier.finished(worker, symbol.0, ready);
                        }
                        // Release the slot and let SettleDemand resolve dependencies
                        // or send an unknown-symbol reply to each waiter.
                        sched.step(
                            JitEvent::CompileFinished { worker, run: TIERED_RUN_ID, symbol, ok: true, now: now_ns },
                            follow_effects,
                        ).map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                    }
                    JitEffect::SettleDemand { symbol, .. } => {
                        match lazy.begin_pooled_demand(&WireSymbol(symbol.0), shared).map_err(LoopError::Parent)? {
                            PooledLookup::Ready | PooledLookup::Unknown => {
                                settle_blocked.remove(&symbol.0);
                            }
                            PooledLookup::Begun(dep_job) => {
                                let dep = dep_job.symbol;
                                pending_compile_jobs.insert(dep, dep_job);
                                settle_blocked.insert(symbol.0, dep);
                            }
                            PooledLookup::AlreadyInFlight { waiting_on } => {
                                settle_blocked.insert(symbol.0, waiting_on);
                            }
                        }
                    }
                    JitEffect::WakeWaiter { symbol, waiter, .. } => {
                        if let Some(&dep) = settle_blocked.get(&symbol.0) {
                            if let Some(frontier) = wave.as_mut() {
                                frontier.claim(dep);
                            }
                            let aff = pending_compile_jobs.get(&dep).map(compile_affinity);
                            sched
                                .step_with_affinity(
                                    JitEvent::BlockDemandOn {
                                        run: TIERED_RUN_ID,
                                        symbol,
                                        dep: RunSymbol(dep),
                                        waiter: Some(waiter),
                                        now: now_ns,
                                    },
                                    aff,
                                    follow_effects,
                                )
                                .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                        } else if *open {
                            out_flush.compact(out);
                            let need = waiter_need(symbol, waiter);
                            let answered = needs.answer(need, lazy, out).map_err(LoopError::Parent)?;
                            if answered {
                                lazy.note_need_rpc();
                                lazy.note_need_serve_ns(now_ns.0.saturating_sub(waiter.asked_at.0));
                                // Flush the Demand answer non-blockingly BEFORE callee
                                // prefetch so the blocked child thread wakes immediately
                                // in parallel with coordinator walk/dispatch.
                                out_flush.flush(child, out, bounds, open, false)?;
                                if let Some(frontier) = wave.as_mut() {
                                    if needs.is_executed(&symbol.0) {
                                        frontier.ready(symbol.0, 0);
                                    }
                                } else {
                                    lazy.prefetch_last_served(
                                        tier_table.weights(), jit_config.max_speculative_queued,
                                        shared, new_spec_jobs, new_cached_ready,
                                    );
                                }
                                *served = served.saturating_add(1);
                                if !lazy.image_sources().0.is_opt_served_on_first_need(&symbol.0) {
                                    tier_table.record_fast_compiled(brand_alloc, symbol.0);
                                }
                                dock.record_symbol(JitTier::Jit, elapsed_ms_of(child.now()));
                                if !dock.handles_jit_ui() {
                                    lazy.watch().see(Step::Answers);
                                }
                            } else {
                                // Never silently drop a waiter if `needs.answer` returned
                                // `Ok(false)` (`Resolved::Waiting`, Rule 3/18): re-probe
                                // `lazy` to re-queue/block the waiter, or fail explicitly.
                                let lookup = lazy.begin_pooled_demand(&WireSymbol(symbol.0), shared)
                                    .map_err(LoopError::Parent)?;
                                let Some(target) = DemandTarget::stage(symbol.0, lookup, pending_compile_jobs, wave.as_mut()) else {
                                    return Err(LoopError::Parent(ParentError::NotReady { symbol: symbol.0 }));
                                };
                                if target.dep != symbol.0 {
                                    settle_blocked.insert(symbol.0, target.dep);
                                }
                                target.schedule(sched, symbol, Some(waiter), now_ns, follow_effects, shared)?;
                            }
                        }
                    }
                    JitEffect::FailDemand { symbol, waiter, why, .. } => {
                        match why {
                            DemandFailWhy::Overran { bound } => {
                                if *open {
                                    out_flush.compact(out);
                                    needs
                                        .fail_overran(waiter_need(symbol, waiter), bound, out)
                                        .map_err(LoopError::Parent)?;
                                    *served = served.saturating_add(1);
                                }
                            }
                            DemandFailWhy::CompileFailed => {
                                // Direct refusals are fatal before this drain. A probe can
                                // also be waiting on an unrelated speculative refusal.
                                // The scheduler removed its waiter, so reattach or answer it.
                                settle_blocked.remove(&symbol.0);
                                let lookup = lazy.begin_pooled_demand(&WireSymbol(symbol.0), shared)
                                    .map_err(LoopError::Parent)?;
                                if let Some(target) = DemandTarget::stage(symbol.0, lookup, pending_compile_jobs, wave.as_mut()) {
                                    target.schedule(sched, symbol, Some(waiter), now_ns, follow_effects, shared)?;
                                } else {
                                    follow_effects.push(JitEffect::WakeWaiter { run: TIERED_RUN_ID, symbol, waiter });
                                }
                            }
                        }
                    }
                    JitEffect::FinishSpeculative { symbol, .. } => {
                        if *open {
                            out_flush.compact(out);
                            let published = needs
                                .publish_unsolicited(SpeculatedSym(WireSymbol(symbol.0)), lazy, out)
                                .map_err(LoopError::Parent)?;
                            if published {
                                *served = served.saturating_add(1);
                                if !lazy.image_sources().0.is_opt_served_on_first_need(&symbol.0) {
                                    tier_table.record_fast_compiled(brand_alloc, symbol.0);
                                }
                                dock.record_symbol(JitTier::Jit, elapsed_ms_of(child.now()));
                                if !dock.handles_jit_ui() {
                                    lazy.watch().see(Step::Answers);
                                }
                                let weight = tier_table.pgo_weight(&symbol.0);
                                if weight > 0 {
                                    request_tier_up(
                                        symbol.0, TierUpTrigger::Proactive(weight), now_ns,
                                        needs, lazy, pool.blzlir_cache(), shared,
                                        tier_table, brand_alloc, opt_cas_keys, blzlir_cas_keys,
                                        pending_tier_up_jobs, sched, out_flush, out,
                                        tier_up_seq, follow_effects, alloc,
                                    )?;
                                }
                            }
                        }
                    }
                    JitEffect::AbandonSpeculative { symbol, .. }
                    | JitEffect::EvictSpeculative { symbol, .. }
                    | JitEffect::AbandonQueued { symbol, .. } => {
                        if matches!(effect, JitEffect::AbandonQueued { .. } | JitEffect::EvictSpeculative { .. }) {
                            if let Some(frontier) = wave.as_mut() {
                                frontier.abandon_queued(symbol.0);
                            }
                        }
                        pending_compile_jobs.remove(&symbol.0);
                        let _ = lazy.abandon_pooled_symbol(symbol.0).map_err(LoopError::Parent)?;
                    }
                    JitEffect::ResumeBlockedDemand { symbol, .. } => {
                        let lookup = lazy.begin_pooled_demand(&WireSymbol(symbol.0), shared)
                            .map_err(LoopError::Parent)?;
                        if let Some(target) = DemandTarget::stage(symbol.0, lookup, pending_compile_jobs, wave.as_mut()) {
                            target.schedule(sched, symbol, None, now_ns, follow_effects, shared)?;
                        } else {
                            settle_blocked.remove(&symbol.0);
                            sched.settle_resumed_demand(TIERED_RUN_ID, symbol, follow_effects);
                        }
                    }
                    JitEffect::DispatchTierUp { worker, symbol, .. } => {
                        let dispatched = match pending_tier_up_jobs.remove(&symbol.0) {
                            Some(dispatch) => pool.dispatch_tier_up(worker, dispatch, lazy)?,
                            None => false,
                        };
                        if dispatched {
                            begin_dock_worker(dock, lazy, worker.0, JitTier::Opt, symbol, elapsed_ms_of(child.now()));
                        } else {
                            sched.step(
                                JitEvent::TierUpFinished { worker, run: TIERED_RUN_ID, symbol, ok: false, now: now_ns },
                                follow_effects,
                            ).map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                        }
                    }
                    JitEffect::EmitTierUpReady { slot, symbol, .. } => {
                        if let Some(prom) = tier_table.promoted_of(&symbol.0).filter(|_| *open) {
                            let mut val_scratch = Covariant::new(CapVec::new(), alloc);
                            let mut inlined = Covariant::new(CapVec::new(), alloc);
                            out_flush.compact(out);
                            let resolved = VerifiedPromotion::resolve(
                                symbol.0, prom, lazy, needs, &mut val_scratch, &mut inlined,
                            ).map_err(LoopError::Parent)?;
                            if let Some(ready) = resolved {
                                append_tier_up_ready(tier_up_seq, Slot(slot.0), symbol.0, ready, alloc, out)?;
                            } else {
                                append_tier_up_skip(tier_up_seq, Slot(slot.0), symbol.0, alloc, out)?;
                            }
                        }
                    }
                    JitEffect::EmitTierUpSkip { slot, symbol, .. } => {
                        pending_tier_up_jobs.remove(&symbol.0);
                        if *open {
                            out_flush.compact(out);
                            append_tier_up_skip(tier_up_seq, Slot(slot.0), symbol.0, alloc, out)?;
                        }
                    }
                    JitEffect::DispatchOsr { run, symbol, header, .. } => {
                        let ok = if let Some(mut ready) = compile_osr_ready_payload(
                            symbol.0,
                            header,
                            needs,
                            lazy,
                            lent,
                            pool.blzlir_cache(),
                            isa,
                            machine,
                            blzlir_cas_keys,
                            alloc,
                        ) {
                            let proof = read_record(&ready.code_bytes)
                                .map_err(|why| LoopError::Parent(ParentError::Decode { symbol: symbol.0, why }))?
                                .verified_bytes();
                            let resolved = resolve_opt_values_in(lazy, symbol.0, proof, &mut ready.values)
                                .map_err(LoopError::Parent)?;
                            if resolved {
                                pending_osr_ready.insert((symbol.0, header), ready);
                            }
                            resolved
                        } else {
                            false
                        };
                        sched
                            .step(
                                JitEvent::OsrFinished { run, symbol, header, ok, now: now_ns },
                                follow_effects,
                            )
                            .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                    }
                    JitEffect::EmitOsrReady { slot, symbol, header, .. } => {
                        if let Some(ready) = pending_osr_ready.remove(&(symbol.0, header)).filter(|_| *open) {
                            out_flush.compact(out);
                            append_osr_ready(
                                tier_up_seq,
                                Slot(slot.0),
                                symbol.0,
                                header,
                                ready.record_id,
                                ready.code_bytes.as_slice(),
                                ready.values.as_slice(),
                                out,
                            )?;
                        }
                    }
                }
            }
            effects.clear();
            core::mem::swap(effects, follow_effects);
        }
        if !new_cached_ready.is_empty() {
            for sym in new_cached_ready.iter().copied() {
                if !*open {
                    continue;
                }
                out_flush.compact(out);
                let published = needs
                    .publish_unsolicited(SpeculatedSym(WireSymbol(sym)), lazy, out)
                    .map_err(LoopError::Parent)?;
                if published {
                    *served = served.saturating_add(1);
                    if !lazy.image_sources().0.is_opt_served_on_first_need(&sym) {
                        tier_table.record_fast_compiled(brand_alloc, sym);
                    }
                    dock.record_symbol(JitTier::Jit, elapsed_ms_of(child.now()));
                    if !dock.handles_jit_ui() {
                        lazy.watch().see(Step::Answers);
                    }
                    let weight = tier_table.pgo_weight(&sym);
                    if weight > 0 {
                        request_tier_up(
                            sym, TierUpTrigger::Proactive(weight), now_ns,
                            needs, lazy, pool.blzlir_cache(), shared,
                            tier_table, brand_alloc, opt_cas_keys, blzlir_cas_keys,
                            pending_tier_up_jobs, sched, out_flush, out,
                            tier_up_seq, effects, alloc,
                        )?;
                    }
                }
            }
            new_cached_ready.clear();
        }
        if new_spec_jobs.is_empty() && effects.is_empty() {
            break;
        }
        enqueue_speculative(new_spec_jobs, pending_compile_jobs, sched, now_ns, effects, shared)?;
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "tiered loop driver over sans-IO JitScheduler, shared OutFlush, TieredPool, JitDock, and optional live hot-reload session")]
fn drive_tiered_with_live<'r, 'a, 'm, 't, 'id, C, S, F, StoreD, P, D>(
    mut child: C,
    needs: &mut Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    ahead: &[u8],
    bounds: &Bounds,
    signals: &mut S,
    inbox: &mut Vec<u8, Alloc<'a>>,
    out: &mut WireOut<Alloc<'a>>,
    lent: &'m Lent<StoreD, StoreAlloc>,
    isa: Isa,
    machine: ExportLtoMachine,
    jit_config: JitConfig,
    pool: &mut P,
    dock: &mut D,
    shared: SharedAlloc<'static>,
    startup_spec_jobs: &mut Covariant<'a, CapVec<(run_parent::PooledJob, u64)>>,
    wave: Option<ReachableWave<'a>>,
    tier_table: &mut SymbolTierTable<'id, 't>,
    brand_alloc: &BrandedAlloc<'id, Alloc<'_>>,
    opt_cas_keys: &mut Covariant<'a, CapVec<(CasKey, CasKey)>>,
    blzlir_cas_keys: &mut Covariant<'a, CapVec<CasKey>>,
    mut live_reload: Option<LiveDriver<'_>>,
    alloc: Alloc<'a>,
) -> Result<Ran, LoopError>
where
    'm: 't,
    C: RunChild,
    S: ParentSignals,
    F: Front,
    StoreD: Driver,
    P: TieredPool<'r, 'a, 'm, 't, F, StoreD>,
    D: JitDock,
{
    let sched = JitScheduler::new(jit_config, alloc).map_err(|_| LoopError::Parent(ParentError::NothingAsked))?;
    let run_start = child.now();
    let elapsed_ms_of = |at: Duration| u64::try_from(at.saturating_sub(run_start).as_millis()).unwrap_or(u64::MAX);
    let total_workers = u16::try_from(jit_config.compile_workers.saturating_add(jit_config.tier_up_workers))
        .unwrap_or(u16::MAX);
    dock.set_total_workers(total_workers);
    let mut torn = None;
    let mut relay = Relay::new(bounds.grace);

    let mut state = TieredState {
        sched,
        open: true,
        served: 0,
        out_flush: OutFlush::new(),
        tier_up_seq: 1,
        wave,
        replay: needs.replay.take(),
        pending_compile_jobs: ByHash::new_in(alloc),
        pending_tier_up_jobs: ByHash::new_in(alloc),
        pending_osr_ready: ByHash::new_in(alloc),
        settle_blocked: ByHash::new_in(alloc),
        effects: GuardedVec::new_in(alloc),
        follow_effects: GuardedVec::new_in(alloc),
        new_spec_jobs: Covariant::new(CapVec::new(), alloc),
        new_cached_ready: Covariant::new(CapVec::new(), alloc),
    };

    state.out_flush.queue_ahead(ahead, out)?;

    // Refill before the first guest poll for an already placed entry, then
    // after each batch of traps so demand always gets first pick.
    let advance = |turn: Turn, state: &mut TieredState<'a, 't>, child: &mut C,
                   needs: &mut Needs<'a>,
                   lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
                   out: &mut WireOut<Alloc<'a>>, pool: &mut P, dock: &mut D,
                   tier_table: &mut SymbolTierTable<'id, 't>,
                   opt_cas_keys: &mut Covariant<'a, CapVec<(CasKey, CasKey)>>,
                   blzlir_cas_keys: &mut Covariant<'a, CapVec<CasKey>>| -> Result<(), LoopError> {
        drain_tiered_effects(
            turn, state, run_start, child, bounds, needs, lazy, out, lent, isa, machine,
            jit_config, pool, dock, shared, tier_table, brand_alloc, opt_cas_keys,
            blzlir_cas_keys, alloc,
        )
    };

    let mut recheck_guest = false;
    // Keep each owned job in the same pending table as demand. A trap on
    // a queued row upgrades Lazy's flight and consumes this exact job.
    let boot_now = nanos_of(child.now());
    if let Some(frontier) = state.wave.as_mut() {
        // Main is the sole bootstrap job, dispatched before any speculation.
        while let Some((job, _)) = startup_spec_jobs.pop() {
            let locality = Locality::of(&job, pool.world_image().as_ref(), pool.shared_front());
            if frontier.enqueue(job.symbol, 0, locality) {
                state.pending_compile_jobs.insert(job.symbol, job);
            }
        }
        frontier.dispatch(jit_config, &mut state.sched, TIERED_RUN_ID, boot_now, &mut state.effects)
            .map_err(|(sym, why)| jit_sched_error(sym, why, shared))?;
        advance(
            Turn::Drain(boot_now), &mut state, &mut child, needs, lazy, out, pool,
            dock, tier_table, opt_cas_keys, blzlir_cas_keys,
        )?;
        advance(
            Turn::Refill, &mut state, &mut child, needs, lazy, out, pool,
            dock, tier_table, opt_cas_keys, blzlir_cas_keys,
        )?;
    } else {
        enqueue_speculative(startup_spec_jobs, &mut state.pending_compile_jobs, &mut state.sched, boot_now, &mut state.effects, shared)?;
    }

    // A verified Today image already accounts for all other slots. Recheck
    // only the bounded delta. Evicted hints cannot trigger speculative LIR.
    let promote = !lazy.image_sources().0.live;
    if let Some(overlay) = tier_table.overlay.filter(|_| promote) {
        let mut accepted = BootOverlay::default();
        for &sym in overlay.entries() {
            request_tier_up(
                sym, TierUpTrigger::Overlay(&mut accepted), boot_now, needs, lazy, pool.blzlir_cache(), shared,
                tier_table, brand_alloc, opt_cas_keys, blzlir_cas_keys,
                &mut state.pending_tier_up_jobs, &mut state.sched, &mut state.out_flush, out,
                &mut state.tier_up_seq, &mut state.effects, alloc,
            )?;
        }
        tier_table.overlay = Some(accepted);
    } else if promote && tier_table.has_pgo_weights() {
        let mut raw = Covariant::new(CapVec::new(), alloc);
        tier_table.for_each(&mut |sym, weight| {
            with alloc = alloc { raw.push((sym, weight)); }
        });
        let budget = blaze_run::pgo_warmup::WarmupBudget {
            max_jobs: raw.len().min(run_parent::MAX_WARMUP_FRONTIER_STEPS),
            max_frontier_steps: run_parent::MAX_WARMUP_FRONTIER_STEPS,
            min_weight: crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD,
            opt_threshold: crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD,
        };
        let planned = blaze_run::pgo_warmup::plan_pgo_warmup(
            raw.as_slice(),
            &|sym| needs.symbol_slot_key(sym).is_none() || tier_table.should_skip_tier_up(sym),
            budget,
            alloc,
        );
        for cand in planned {
            request_tier_up(
                cand.symbol, TierUpTrigger::Proactive(cand.weight), boot_now,
                needs, lazy, pool.blzlir_cache(), shared,
                tier_table, brand_alloc, opt_cas_keys, blzlir_cas_keys,
                &mut state.pending_tier_up_jobs, &mut state.sched, &mut state.out_flush, out,
                &mut state.tier_up_seq, &mut state.effects, alloc,
            )?;
        }
    }
    advance(
        Turn::Drain(boot_now), &mut state, &mut child, needs, lazy, out, pool,
        dock, tier_table, opt_cas_keys, blzlir_cas_keys,
    )?;

    loop {
        // 1. Relay any pending proc-macro runner requests from Tier-0 / Tier-1 worker threads.
        pool.serve_procs()?;

        let now = child.now();
        let now_ns = nanos_of(now);

        // Bound a cold turn even if producers continuously refill the channel.
        // Completion installs all declared edges before we walk them below.
        let prefetch_limit = if state.wave.is_some() { 0 } else { jit_config.max_speculative_queued };
        let mut remaining = if state.wave.is_some() { jit_config.compile_workers } else { u32::MAX };
        while remaining > 0 {
            let Some(done) = pool.try_recv_compile()? else { break };
            remaining -= 1;
            let mut fatal_demand: Option<ParentError> = None;
            let ok = match done.result {
                Ok(CompileResult::Made(made)) => {
                    lazy.note_worker_make(made.make_ns, made.quotient_hits, made.sizes.as_ref());
                    let finished = lazy
                        .finish_pooled_symbol(
                            done.symbol,
                            made.entry.as_slice(),
                            made.lir.as_deref(),
                            made.poly_artifact.as_ref(),
                            tier_table.weights(),
                            prefetch_limit,
                            shared,
                            &mut state.new_spec_jobs,
                            &mut state.new_cached_ready,
                        )
                        .map_err(LoopError::Parent)?;
                    if finished {
                        if let (Some(frontier), Some(calls)) = (state.wave.as_mut(), made.wave_calls) {
                            frontier.record_calls(done.symbol, calls);
                        }
                        tier_table.record_fast_compiled(brand_alloc, done.symbol);
                    }
                    finished
                }
                Ok(CompileResult::VerifiedHit { key, under }) => {
                    lazy
                        .finish_pooled_verified_hit(
                            done.symbol,
                            key,
                            under,
                            tier_table.weights(),
                            prefetch_limit,
                            shared,
                            &mut state.new_spec_jobs,
                            &mut state.new_cached_ready,
                        )
                        .map_err(LoopError::Parent)?
                }
                Err(refusal) => {
                    if let Some(err) = lazy.fail_pooled_demand(done.symbol, refusal).map_err(LoopError::Parent)? {
                        fatal_demand = Some(err);
                    }
                    false
                }
            };
            if let Some(frontier) = state.wave.as_mut() {
                frontier.finished(done.worker, done.symbol, ok);
            }
            dock.end_worker(u16::try_from(done.worker.0).unwrap_or(0), JitTier::Jit, ok, elapsed_ms_of(now));
            let sched_err = state.sched
                .step(
                    JitEvent::CompileFinished {
                        worker: done.worker,
                        run: TIERED_RUN_ID,
                        symbol: RunSymbol(done.symbol),
                        ok,
                        now: now_ns,
                    },
                    &mut state.effects,
                )
                .err();
            if let Some(err) = fatal_demand {
                return Err(LoopError::Parent(err));
            }
            if let Some(err) = sched_err {
                return Err(jit_sched_error(done.symbol, err, shared));
            }
            advance(
                Turn::Drain(now_ns), &mut state, &mut child, needs, lazy, out, pool,
                dock, tier_table, opt_cas_keys, blzlir_cas_keys,
            )?;
        }

        // 3. Drain ALL completed Tier-1 opt optimizations non-blockingly and persist to CAS.
        while let Some(done) = pool.try_recv_tier_up() {
            let ok = persist_tier_up(
                done, needs, lazy, pool.blzlir_cache(), tier_table, brand_alloc, opt_cas_keys,
            );
            dock.end_worker(u16::try_from(done.worker.0).unwrap_or(0), JitTier::Opt, ok, elapsed_ms_of(now));
            state.sched
                .step(
                    JitEvent::TierUpFinished {
                        worker: done.worker,
                        run: TIERED_RUN_ID,
                        symbol: RunSymbol(done.symbol),
                        ok,
                        now: now_ns,
                    },
                    &mut state.effects,
                )
                .map_err(|err| jit_sched_error(done.symbol, err, shared))?;
            advance(
                Turn::Drain(now_ns), &mut state, &mut child, needs, lazy, out, pool,
                dock, tier_table, opt_cas_keys, blzlir_cas_keys,
            )?;
        }

        // 4. Advance `JitScheduler` deadline clock (Rule 18 bounded demand wait) and poll live
        //    hot-reload file watcher (`blaze run --live` / `--hot`).
        state.sched
            .step(JitEvent::Tick { now: now_ns }, &mut state.effects)
            .map_err(|err| jit_sched_error([0; 32], err, shared))?;
        advance(
            Turn::Drain(now_ns), &mut state, &mut child, needs, lazy, out, pool,
            dock, tier_table, opt_cas_keys, blzlir_cas_keys,
        )?;
        if let Some(driver) = live_reload.as_mut() {
            let live = &mut *driver.session;
            let live_cx = driver.cx;
            let live_err = driver.err;
            if state.open {
                state.out_flush.compact(out);
                live.sync_published_slots(needs, out, &mut state.tier_up_seq)
                    .map_err(|why| tiered_jit_error([0; 32], why, shared))?;
            } else {
                live.defer_pending();
            }
            match live.poll_ready_batch(now_ns.0) {
                Ok(Some(batch)) if !batch.paths.is_empty() => {
                    match live.inspect_batch_changes(&batch) {
                        Ok(edit) if edit.changed_fns.is_empty() => live.commit_unchanged(edit),
                        Ok(edit) if !state.open => live.defer_edit(edit),
                        Ok(edit) => {
                            use crate::hot_reload::DiffOutcome;
                            let candidates = if let Some((path, name, _)) = edit.changed_fns.iter().find(|f| f.2) {
                                Err(std::format!("signature changed for {} in {}", name.as_str(), path.display()))
                            } else {
                                live.compile_candidates(
                                    &edit, needs, driver.picked, driver.builder,
                                    driver.shelf, driver.program_unit, shared.local(),
                                )
                            };
                            let prepared = match candidates {
                                Err(why) => Err(why),
                                Ok(candidates) => lazy.folder_mut().begin_patch()
                                    .map(|delivery| (candidates, delivery))
                                    .map_err(std::string::String::from),
                            };
                            match prepared {
                                Err(why) => {
                                    live.defer_edit(edit);
                                    live_err.line(live_cx, format_args!("[blaze live] hot-reload refused: {why}"))
                                        .map_err(|error| tiered_jit_error([0; 32], error, shared))?;
                                }
                                Ok((candidates, delivery)) => {
                                    for candidate in &candidates {
                                        if delivery.was_sent(candidate.record_id) {
                                            live.note_sent_record(candidate.record_id);
                                        }
                                    }
                                    match live.diff_and_emit_patch(
                                        edit, &candidates, out, &mut state.tier_up_seq, now_ns.0, alloc,
                                    ).map_err(|why| tiered_jit_error([0; 32], why, shared))? {
                                        DiffOutcome::Unchanged => {}
                                        DiffOutcome::Deferred => {
                                            live_err.line(live_cx, format_args!(
                                                "[blaze live] edit deferred until all changed functions have new live records [gen #{}]",
                                                live.generation()
                                            )).map_err(|why| tiered_jit_error([0; 32], why, shared))?;
                                        }
                                        DiffOutcome::Dispatched { .. } => {
                                            for candidate in &candidates {
                                                if live.has_inline_record(candidate.record_id) {
                                                    delivery.note_patch_record(candidate.record_id);
                                                }
                                            }
                                            if let FlushAct::Deadline(at) = state.out_flush.flush(&mut child, out, bounds, &mut state.open, false)? {
                                                let killed = child.kill().map_err(LoopError::Child)?;
                                                return Err(LoopError::Deadline { at, killed: killed.exit });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Err(syntax_err) => {
                            // Rule 3: report exact compile error without killing live child.
                            live_err.line(
                                live_cx,
                                format_args!("[blaze live] compile error: {syntax_err}"),
                            ).map_err(|why| tiered_jit_error([0; 32], why, shared))?;
                        }
                    }
                }
                Ok(Some(_)) | Ok(None) => {}
                Err(why) => {
                    live_err.line(live_cx, format_args!("{why}"))
                        .map_err(|error| tiered_jit_error([0; 32], error, shared))?;
                }
            }
        }

        // 5. Run deadline, signal relay, CommandInterrupt Ctrl-C check, and live split-pane pump.
        let now = child.now();
        dock.pump(elapsed_ms_of(now), signals.take_winch());
        if let Some(by) = live_reload.as_ref().and_then(|_| bstd::procs::CancelToken::active().reason()) {
            let _reaped = child.kill().map_err(LoopError::Child)?;
            return Ok(Ran {
                status: 128u8.saturating_add(by.number()),
                served: state.served,
                torn,
                terminated: true,
            });
        }
        if bounds.until.passed(now) {
            let killed = child.kill().map_err(LoopError::Child)?;
            return Err(LoopError::Deadline { at: now, killed: killed.exit });
        }
        let terminate = signals.take_terminate(now);
        match relay.turn(now, terminate) {
            RelayAct::Nothing => {}
            RelayAct::Kill => {
                let killed = child.kill().map_err(LoopError::Child)?;
                return Ok(Ran { status: status_of(killed.exit), served: state.served, torn, terminated: true });
            }
            RelayAct::Forward => child.terminate().map_err(LoopError::Child)?,
        }
        let grace_end = relay.bound();

        // 6. Flush pending wire bytes through shared `run_loop::OutFlush` (Rule 30).
        if let FlushAct::Deadline(at) = state.out_flush.flush(&mut child, out, bounds, &mut state.open, true)? {
            let killed = child.kill().map_err(LoopError::Child)?;
            return Err(LoopError::Deadline { at, killed: killed.exit });
        }

        // Disarm before poll. A consumed wake or a partial drain obliges
        // another turn, but always give a readable guest and exit a turn too.
        let woken = pool.wake_pipe().map_or(false, WakePipe::clear_if_armed);
        if woken && state.wave.is_none() {
            continue;
        }
        let immediate = woken || recheck_guest || remaining == 0
            || state.wave.as_ref().map_or(false, |frontier| {
                let available = lazy.can_prefetch_wave(frontier.limit(jit_config));
                frontier.can_refill(jit_config, &state.sched, available)
                    || (state.open && available && state.replay.as_ref().map_or(false, |prior| prior.pending(lazy)))
            });
        recheck_guest = false;

        let write_bound = state.out_flush.write_bound(bounds.write);
        let has_wake_pipe = pool.wake_pipe().is_some();
        let poll_tick = if live_reload.is_some() {
            bounds.tick.min(Duration::from_millis(25))
        } else if state.sched.has_inflight() && !has_wake_pipe {
            bounds.tick.min(ACTIVE_POLL_TICK)
        } else {
            bounds.tick
        };
        let live_dl = live_reload
            .as_ref()
            .and_then(|driver| driver.session.next_deadline_ns())
            .map_or(Deadline::NEVER, |dl_ns| {
                let cur_ns = nanos_of(now);
                Deadline::after(now, Duration::from_nanos(dl_ns.saturating_sub(cur_ns.0)))
            });
        let demand_dl = state.sched.next_deadline().map_or(Deadline::NEVER, |dl| {
            let cur_ns = nanos_of(now);
            Deadline::after(now, Duration::from_nanos(dl.0.saturating_sub(cur_ns.0)))
        });
        let dock_dl = dock.next_deadline(run_start);
        let tick = Deadline::after(now, poll_tick)
            .min(bounds.until)
            .min(grace_end)
            .min(write_bound)
            .min(demand_dl)
            .min(dock_dl)
            .min(live_dl);

        if state.open {
            let mut try_recv = true;
            // Unix readiness skips poll entirely on an expired deadline.
            // recv_message tries a nonblocking read before checking it.
            let mut recv_deadline = if immediate { Deadline::PASSED } else { tick };
            let wake = pool.wake_pipe();
            let pty_fd = dock.pty_master_fd();
            if !immediate && (wake.is_some() || pty_fd.is_some() || state.out_flush.has_pending(out)) {
                let polled = child
                    .wait_ready_or_wake_fd(true, state.out_flush.has_pending(out), wake, pty_fd, tick)
                    .map_err(LoopError::Child)?;
                // A producer can write its byte after clear_if_armed drained
                // the pipe and reset the flag. Re-arm a readable pipe so the
                // next turn drains even that late byte before polling again.
                if polled.woken {
                    if let Some(pipe) = wake {
                        pipe.notify();
                    }
                }
                if polled.extra_readable {
                    dock.pump(elapsed_ms_of(child.now()), signals.take_winch());
                }
                if (polled.woken || polled.extra_readable || polled.channel.writable) && !polled.channel.readable {
                    continue;
                }
                try_recv = polled.channel.readable;
                recv_deadline = Deadline::PASSED;
            }
            if try_recv {
                match child.recv_message(inbox, LONGEST_FRAME, recv_deadline) {
                    Ok(Message::Whole { .. }) => {
                        state.out_flush.compact(out);
                        let msg_now_ns = nanos_of(child.now());
                        // Non-blocking FULL-inbox drain per turn: decode every whole frame in
                        // `inbox` with zero head-of-line blocking across child threads and zero
                        // serial compilation on the parent thread.
                        let mut taken = 0usize;
                        while let Some(rest) = inbox.get(taken..) {
                            let Some((item, len)) = split(rest).map_err(|why| LoopError::Parent(ParentError::Wire(why)))?
                                else { break };
                            if is_tier_up_frame(item) {
                                let (_, up) = TierUpUp::decode(item)
                                    .map_err(|why| LoopError::Parent(ParentError::Wire(why)))?;
                                let mut mark_executed = |symbol: WireSymbol,
                                                         needs: &mut Needs<'a>,
                                                         table: &SymbolTierTable<'id, 't>| {
                                    let promoted = needs.mark_executed(ExecutedSym(symbol)).map_err(LoopError::Parent)?;
                                    if promoted {
                                        lazy.note_executed_speculative();
                                    }
                                    if let Some(frontier) = state.wave.as_mut() {
                                        if needs.is_executed(&symbol.0) {
                                            frontier.ready(symbol.0, 0);
                                        }
                                    } else if promoted {
                                        lazy.prefetch_executed_symbol(
                                            symbol.0, table.weights(), jit_config.max_speculative_queued,
                                            shared, &mut state.new_spec_jobs, &mut state.new_cached_ready,
                                        );
                                    }
                                    Ok::<(), LoopError>(())
                                };
                                match up {
                                    TierUpUp::Heat { entries } => {
                                        for (slot, calls) in iter_heat_entries(entries) {
                                            if calls == 0 {
                                                continue;
                                            }
                                            if let Some(sym) = needs.slot_symbol(slot) {
                                                mark_executed(sym, needs, tier_table)?;
                                                tier_table.record_call_count(brand_alloc, sym.0, calls);
                                            }
                                        }
                                    }
                                    TierUpUp::Request(req) => {
                                        let sym = req.symbol.0;
                                        mark_executed(req.symbol, needs, tier_table)?;
                                        tier_table.record_heat(brand_alloc, sym, TIER_UP_CALL_THRESHOLD);
                                        request_tier_up(
                                            sym, TierUpTrigger::Runtime(req.slot, pool.runtime_lowering()), msg_now_ns,
                                            needs, lazy, pool.blzlir_cache(), shared,
                                            tier_table, brand_alloc, opt_cas_keys, blzlir_cas_keys,
                                            &mut state.pending_tier_up_jobs, &mut state.sched, &mut state.out_flush, out,
                                            &mut state.tier_up_seq, &mut state.effects, alloc,
                                        )?;
                                    }
                                    TierUpUp::OsrRequest { slot, symbol, header, loop_depth, urgency: _ } => {
                                        let sym = symbol.0;
                                        mark_executed(symbol, needs, tier_table)?;
                                        tier_table.record_heat(brand_alloc, sym, TIER_UP_CALL_THRESHOLD);
                                        state.sched
                                            .step(
                                                JitEvent::RequestOsr {
                                                    run: TIERED_RUN_ID,
                                                    slot: SlotId(slot.0),
                                                    symbol: RunSymbol(sym),
                                                    header,
                                                    loop_depth,
                                                    now: msg_now_ns,
                                                },
                                                &mut state.effects,
                                            )
                                            .map_err(|err| jit_sched_error(sym, err, shared))?;
                                    }
                                }
                                state.served = state.served.saturating_add(1);
                            } else if blaze_launch::wire::run::is_hot_patch_frame(item) {
                                let (_, reply) = blaze_launch::wire::run::HotPatchUp::decode(item)
                                    .map_err(|why| LoopError::Parent(ParentError::Wire(why)))?;
                                if let Some(driver) = live_reload.as_mut() {
                                    let status_line = driver.session.on_child_reply(reply, msg_now_ns.0);
                                    driver.err.line(driver.cx, format_args!("[blaze live] {status_line}"))
                                        .map_err(|why| tiered_jit_error([0; 32], why, shared))?;
                                }
                                state.served = state.served.saturating_add(1);
                            } else {
                                let (_, up) = Up::decode(item)
                                    .map_err(|why| LoopError::Parent(ParentError::Wire(why)))?;
                                match up {
                                    Up::Fault { fault } => {
                                        needs.record_fault(fault);
                                    }
                                    Up::Need { need, thread } => {
                                        if !dock.handles_jit_ui() {
                                            lazy.watch().see(Step::Waits);
                                        }
                                        let sym = needs.decode_symbol(need).map_err(LoopError::Parent)?;
                                        needs.observe_demand(sym);
                                        if needs.try_answer_settled(need, out).map_err(LoopError::Parent)? {
                                            lazy.note_need_rpc();
                                            state.out_flush.flush(&mut child, out, bounds, &mut state.open, false)?;
                                            if let Some(frontier) = state.wave.as_mut() {
                                                if needs.is_executed(&sym.0) {
                                                    frontier.ready(sym.0, 0);
                                                }
                                            } else {
                                                lazy.prefetch_executed_symbol(
                                                    sym.0, tier_table.weights(), jit_config.max_speculative_queued,
                                                    shared, &mut state.new_spec_jobs, &mut state.new_cached_ready,
                                                );
                                            }
                                            state.served = state.served.saturating_add(1);
                                            dock.record_symbol(JitTier::Jit, elapsed_ms_of(child.now()));
                                            if !dock.handles_jit_ui() {
                                                lazy.watch().see(Step::Answers);
                                            }
                                        } else {
                                            let slot = match need {
                                                Needed::Slot(s) => Some(SlotId(s.0)),
                                                Needed::Symbol(_) => None,
                                            };
                                            let waiter = Waiter {
                                                run: TIERED_RUN_ID,
                                                thread: ThreadId(thread.0),
                                                slot,
                                                asked_at: msg_now_ns,
                                            };
                                            if state.sched.is_compile_active(TIERED_RUN_ID, RunSymbol(sym.0)) {
                                                lazy.upgrade_in_flight_to_demand(sym.0);
                                                if let Some(frontier) = state.wave.as_mut() {
                                                    // A second waiter can join a blocked probe
                                                    // before its symbol has a compile of its own.
                                                    if lazy.has_in_flight(sym.0) {
                                                        frontier.promote(sym.0);
                                                    }
                                                }
                                                state.sched
                                                    .step(
                                                        JitEvent::DemandTrap {
                                                            run: TIERED_RUN_ID,
                                                            symbol: RunSymbol(sym.0),
                                                            waiter,
                                                        },
                                                        &mut state.effects,
                                                    )
                                                    .map_err(|err| jit_sched_error(sym.0, err, shared))?;
                                            } else {
                                                let lookup = lazy.begin_pooled_demand(&sym, shared)
                                                    .map_err(LoopError::Parent)?;
                                                if let Some(target) = DemandTarget::stage(
                                                    sym.0, lookup, &mut state.pending_compile_jobs, state.wave.as_mut(),
                                                ) {
                                                    target.schedule(
                                                        &mut state.sched, RunSymbol(sym.0), Some(waiter), msg_now_ns, &mut state.effects, shared,
                                                    )?;
                                                } else {
                                                    let clock = lazy.clock();
                                                    let began = clock.map(|c| blaze_core::wait::Clock::now(&c));
                                                    let answered = needs
                                                        .answer(need, lazy, out)
                                                        .map_err(LoopError::Parent)?;
                                                    if let (Some(t0), Some(c)) = (began, clock) {
                                                        let ns = u64::try_from(
                                                            blaze_core::wait::Clock::now(&c)
                                                                .saturating_sub(t0)
                                                                .as_nanos(),
                                                        )
                                                        .unwrap_or(u64::MAX);
                                                        lazy.note_need_serve_ns(ns);
                                                    }
                                                    if answered {
                                                        lazy.note_need_rpc();
                                                        state.out_flush.flush(&mut child, out, bounds, &mut state.open, false)?;
                                                        if let Some(frontier) = state.wave.as_mut() {
                                                            if needs.is_executed(&sym.0) {
                                                                frontier.ready(sym.0, 0);
                                                            }
                                                        } else {
                                                            lazy.prefetch_last_served(
                                                                tier_table.weights(), jit_config.max_speculative_queued,
                                                                shared, &mut state.new_spec_jobs, &mut state.new_cached_ready,
                                                            );
                                                        }
                                                        state.served = state.served.saturating_add(1);
                                                        if !lazy.image_sources().0.is_opt_served_on_first_need(&sym.0) {
                                                            tier_table.record_fast_compiled(brand_alloc, sym.0);
                                                        }
                                                        dock.record_symbol(JitTier::Jit, elapsed_ms_of(child.now()));
                                                        if !dock.handles_jit_ui() {
                                                            lazy.watch().see(Step::Answers);
                                                        }
                                                    } else {
                                                        return Err(LoopError::Parent(ParentError::NotReady {
                                                            symbol: sym.0,
                                                        }));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            taken = taken.saturating_add(len);
                            advance(
                                Turn::Drain(msg_now_ns), &mut state, &mut child, needs, lazy, out, pool,
                                dock, tier_table, opt_cas_keys, blzlir_cas_keys,
                            )?;
                        }
                        if taken > 0 {
                            let left = inbox.len().saturating_sub(taken);
                            inbox.copy_within(taken.., 0);
                            inbox.truncate(left);
                        }
                        if let FlushAct::Deadline(at) = state.out_flush.flush(&mut child, out, bounds, &mut state.open, false)? {
                            let killed = child.kill().map_err(LoopError::Child)?;
                            return Err(LoopError::Deadline { at, killed: killed.exit });
                        }
                        if state.wave.is_none() {
                            continue;
                        }
                        // A transport may return just one complete frame per
                        // read. Probe again before handing off speculation.
                        recheck_guest = true;
                    }
                    Ok(Message::Deadline) => {}
                    Ok(Message::Closed) => state.open = false,
                    Err(RunError { fault: RunFault::Channel(ChannelError::Torn { have, want }), .. }) => {
                        torn = Some((have, want));
                        inbox.clear();
                        state.open = false;
                    }
                    Err(error) => return Err(LoopError::Child(error)),
                }
            }
            if state.out_flush.has_pending(out) && state.wave.is_none() {
                continue;
            }
        }
        let look = match state.open {
            true => Deadline::PASSED,
            false => {
                let wait_step = if dock.pty_master_fd().is_some() {
                    bounds.tick.min(Duration::from_millis(10))
                } else {
                    bounds.tick
                };
                Deadline::after(child.now(), wait_step)
                    .min(bounds.until)
                    .min(grace_end)
                    .min(dock.next_deadline(run_start))
            }
        };
        child = match child.wait(look).map_err(LoopError::Child)? {
            Waited::Ended(ended) => {
                // Wake parked workers before dropping any queued job payloads.
                if let Some(frontier) = state.wave.as_mut() {
                    pool.request_stop();
                    frontier.cancel();
                }
                return Ok(Ran { status: status_of(ended.exit), served: state.served, torn, terminated: relay.forwarded() });
            }
            Waited::Running(running) => running,
        };

        if recheck_guest {
            continue;
        }
        // All readable demands have claimed their slots and the guest is
        // still running. Only now may another speculative batch be handed off.
        advance(
            Turn::Refill, &mut state, &mut child, needs, lazy, out, pool,
            dock, tier_table, opt_cas_keys, blzlir_cas_keys,
        )?;
    }
}

#[cfg(test)]
mod test_support;

#[cfg(test)]
pub(crate) trait TestValue<#[blaze::linear] T> {
    #[track_caller]
    fn must(#[blaze::consumes] self, message: &str) -> T;
}

#[cfg(test)]
impl<#[blaze::linear] T, #[blaze::linear] E: core::fmt::Debug> TestValue<T> for Result<T, E> {
    fn must(#[blaze::consumes] self, message: &str) -> T {
        match self {
            Ok(value) => value,
            Err(error) => panic!("{message}: {error:?}"),
        }
    }
}

#[cfg(test)]
impl<#[blaze::linear] T> TestValue<T> for Option<T> {
    fn must(#[blaze::consumes] self, message: &str) -> T {
        match self {
            Some(value) => value,
            None => panic!("{message}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use core::num::NonZeroUsize;

    use blaze_cas::plain::{Liveness, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_ids::producer::{CodeBuilder, Producers};
    use blaze_ladder::body_ids::DeclaredList;
    use blaze_ladder::code_records::MemoryStore;
    use blaze_ladder::run::make_one::BuiltLir;
    use blaze_ladder::run::special::{EntryLine, StartHead};
    use blaze_ladder::run::{OverflowChecks, Panic};
    use blaze_launch::Thread;
    use blaze_launch::wire::tier_up::TierUpRequest;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::procs::{Act, ProcId, SimChild};
    use bstd::sync::chan::owned as owned_chan;

    use crate::code_pool::{compile_blzlir_to_opt_in, decode_built_lir_in};
    use crate::run_parent::builder_for;
    use crate::store::plain_place::{Facts, config, open};

    use super::{
        Alloc, Arena, Beside, BootImageBuild, BootImageOutcome, BootOverlay, BrandedAlloc, Builder, ByHash,
        CachedLirWork, CapVec, CasKey, CertMatch, CheckpointDelta, Chosen, CodeKey, CodePool, CodeStore,
        CodeSymbol, CompileDone, CompileMade, CompileResult, ContentId, Covariant, DEMAND_BOUND, Delivery,
        DemandHint, DemandTarget, Driver, DropWith, Duration, EntryError, EntryForm, ExportLtoMachine,
        FleetBinding, FleetJumpStartStats, Form, Frame, Front, GuardedVec, IN_PROCESS_JIT_SUPPORTED, Isa, ItemKey,
        JitConfig, JitEffect, JitScheduler, JitWorkerId, LAUNCHER, LaunchHint, LaunchRoute, Lazy, Lent, LentError,
        LinearGuard, Locality, LoopError, LtHashMap, LtoProducerId, MOST_BYTES, Namespace, Nanos, Needed, Needs,
        OPT_CODE_REC_DOMAIN, OptLookup, OptOverride, Os, OwnError, ParentError, Path, PoolClock, PrevWarmImage,
        PromotedOpt, Ran, ReachableRoots, ReachableWave, RecordId, RecordsDir, ReservedTag, RunSymbol,
        SLOT_FLAG_OPT, SLOT_INDEX_RECORD_DOMAIN, SOTA_EPOCH_REC_DOMAIN, Scratch, SharedAlloc, Slot, SotaScanEpoch,
        StoreAlloc, SymbolTierTable, TIERED_RUN_ID, Telemetry, TestValue, ThreadId, TierName, TierUpDispatch, TierUpFront,
        TierUpLoweringPolicy, TierUpOutcome, TierUpUp, TierUpWork, TierUpWorkerId, TieredPool, Up, VarName, Vec,
        VerifiedPromotion, WALK_END_WAIT, WARM_META_LEN, Waiter, WakePipe, WarmCheckpoint, WarmImageIdentity,
        WarmLaunchMeta, WireSymbol, apply_blaze_grants, attach_image, beside, cache, checked_opt_image_key,
        decide_today_warm_launch, decode_opt_inlined_deps_in, defer_image_republish, drive_tiered_with_live,
        explore_env, export_machine, finish_sota_scan_epoch, fleet_snapshot_key, grants, hydrate_fleet_pgo,
        image_matches_opt, launch_route, launcher_beside, load_opt_cas, load_opt_cas_for_machine_with_deps,
        load_pgo_weights_in, load_sota_scan_epoch, load_warm_launch_meta, mapped_image, opt_deps_ptr_key,
        opt_digest_of, opt_ptr_key, opt_ptr_key_with_inlined, own_var, plan_checkpoint, plan_opt_probes,
        portable_opt_machine, publish_sota_writes, read_preverified, read_record, renew_run_roots,
        retain_datum_entries, retain_warm_delta, root_worker_put, run_err_string, run_parent, save_opt_cas,
        save_opt_cas_public, save_opt_cas_with_inlined, save_sota_scan_epoch, save_warm_launch_meta,
        seal_fleet_pgo, slot_index, sota_epoch_ptr_key, sota_scan_root, start_env, start_list,
        unchanged_start_list, warm_pgo_digest, warm_target_abi_digest, wire_out,
    };
    use super::cache::{
        OptInlinedDep, encode_opt_inlined_deps_in, load_blzlir_by_base_key,
    };
    use super::test_support::{EmptyForm, SimFront, SimIo, SimPool, SimWork, finish_tier_up, make_entry, name_of, sym_of};

    #[test]
    fn patch_and_demand_share_only_records_taken_by_the_wire_writer() {
        use crate::run_parent::Folder;

        let alloc = blaze_own::testing::heap().alloc();
        let mut folder = Chosen::Inline(crate::run_bytes::RunBytes::new(alloc));
        let baseline = folder.file(b"baseline").must("queue the demand answer");
        assert_eq!(folder.take().each().count(), 1);
        let edited = folder.file(b"edited").must("queue an unfinished answer");

        let delivery = folder.begin_patch().must("inline delivery");
        assert!(delivery.was_sent(baseline));
        assert!(!delivery.was_sent(edited));
        delivery.note_patch_record(edited);

        // The patch may be refused, but its bytes are still in the child's cache.
        folder.begin();
        assert_eq!(folder.file(b"edited").must("demand the same record"), edited);
        assert_eq!(folder.take().each().count(), 0);
    }

    fn sim_store(seed: u64, nonce: u64, settings: &StoreSettings, alloc: StoreAlloc)
        -> Result<Lent<Sim, StoreAlloc>, crate::store::PlaceError>
    {
        let sim = Sim::new(seed, Faults::default());
        let mut cfg = config(FileName::new("store").must("dir"), settings, Facts { boot: Some(1), nonce }, alloc);
        cfg.liveness = Liveness::Reached;
        open(sim, cfg, alloc)
    }

    struct SimTarget {
        isa: Isa,
        machine: ExportLtoMachine,
        producer_bytes: LtoProducerId,
        builder: Builder,
    }

    impl SimTarget {
        fn new(seed: &[u8]) -> Self {
            let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
            let machine = export_machine(isa);
            let producer = Producers::for_tests(seed).get::<CodeBuilder>();
            let producer_bytes = LtoProducerId::from_parts(producer.id().0, b"test-driver", b"0.0.0-test");
            let builder = builder_for("2024", OverflowChecks::Off, Panic::Abort, producer, isa)
                .unwrap_or_else(|e| panic!("builder: {e:?}"));
            Self { isa, machine, producer_bytes, builder }
        }

        fn pooled<'r, 'a, 'm>(
            &self,
            inner: SimFront,
            lent: &'m Lent<Sim, StoreAlloc>,
            files: RecordsDir<'r>,
            store: &'r mut dyn CodeStore,
            alloc: Alloc<'a>,
        ) -> Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, Sim>, Chosen<'r, 'a>> {
            let front = TierUpFront::new(inner, lent, self.isa, self.machine, self.producer_bytes, alloc);
            let cx = files.cx;
            let folder = Chosen::of(Delivery::Files, files, alloc);
            let mut lazy = Lazy::new(cx, front, folder, store, self.builder, alloc);
            lazy.make_by(run_parent::Codes::Pooled);
            lazy
        }
    }

    impl<'a> SimIo<'a> {
        // Keep the wire buffers across phases, but give each child a fresh tier table.
        fn drive<'r, 'm: 't, 't, P, R>(
            &mut self,
            child: &mut SimChild<'_>,
            needs: &mut Needs<'a>,
            lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, Sim>, Chosen<'r, 'a>>,
            config: JitConfig,
            pool: &mut P,
            shared: SharedAlloc<'static>,
            alloc: Alloc<'a>,
            weights: &[([u8; 32], u64)],
            inspect: impl for<'id> FnOnce(Result<Ran, LoopError>, &SymbolTierTable<'id, 't>) -> R,
        ) -> R
        where
            P: TieredPool<'r, 'a, 'm, 't, SimFront, Sim>,
        {
            let front = lazy.image_sources().0;
            let (lent, isa, machine) = (front.lent, front.isa, front.machine);
            BrandedAlloc::scope(alloc, |brand_alloc| {
                let mut table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                    t.drop_with(brand_alloc);
                });
                for &(sym, weight) in weights {
                    table.set_pgo_weight(brand_alloc, sym, weight);
                }
                // Only the cold fixture stages root jobs before entering the driver.
                let wave = if self.startup.is_empty() {
                    None
                } else {
                    ReachableWave::for_run(false, alloc)
                };
                let result = drive_tiered_with_live(
                    child, needs, lazy, &[], &self.bounds, &mut self.signals, &mut self.inbox, &mut self.out,
                    lent, isa, machine, config, pool, &mut crate::split_pane_driver::NoopJitDock, shared,
                    &mut self.startup, wave, &mut table, brand_alloc, &mut self.opt, &mut self.lir, None, alloc,
                );
                inspect(result, &table)
            })
        }
    }

    fn sim_item(entry: &[u8]) -> Result<u128, EntryError> {
        let raw = entry.get(..16)
            .and_then(|s| s.try_into().ok())
            .ok_or(EntryError::Truncated { what: "item" })?;
        Ok(u128::from_le_bytes(raw))
    }

    fn encode_need(sym: [u8; 32], tid: u64, id: u64) -> std::vec::Vec<u8> {
        let mut buf = std::vec::Vec::new();
        Up::Need { need: Needed::Symbol(WireSymbol(sym)), thread: Thread(tid) }
            .encode(id, &mut buf)
            .must("encode Up::Need");
        buf
    }

    fn encode_tier_up<'a>(slot: Slot, sym: [u8; 32], id: u64, alloc: Alloc<'a>) -> Scratch<'a, u8> {
        let mut buf: Scratch<'_, u8> = with alloc = alloc { Scratch::new() };
        TierUpUp::Request(TierUpRequest { slot, symbol: WireSymbol(sym) })
            .encode_into(id, &mut (&mut *buf, alloc))
            .must("encode TierUpUp::Request");
        buf
    }

    fn placed_needs<'a>(cert: [u8; 32], rows: &[start_list::Row], alloc: Alloc<'a>) -> Needs<'a> {
        let mut needs = Needs::new(alloc);
        let mut boot_out = wire_out(alloc);
        let cert = start_list::Certificate::for_tests(cert);
        let head = StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(rows[0].symbol.0) },
            personality: None,
        };
        let mut bytes = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            start_list::encode_lines(&cert, head, rows, &mut bytes).must("encode start list");
        }
        let start_list::Held::Today(today) = start_list::read(bytes.as_slice(), alloc).must("read").under(&cert)
        else {
            panic!("expected Today");
        };
        let mut groups = GuardedVec::new_in(alloc);
        groups.extend(today.groups());
        if let Err(err) = needs.place_ahead(groups.as_slice(), &mut boot_out) {
            panic!("place_ahead: {err:?}");
        }
        needs
    }

    /// A variable the run reads that the command's env may not read is refused by name, not
    /// taken as unset: `HOME` is not "no home", `BLAZE_NO_TELEMETRY` is not "telemetry on".
    #[test]
    fn a_run_variable_the_env_may_not_read_is_an_error_not_unset() {
        let vars = bstd::env::Vars::from_pairs_in(&[("HOME", "/h"), ("BLAZE_NO_TELEMETRY", "1")], blaze_own::testing::heap().shared());
        let whole = bstd::env::Env::from_vars(vars);
        let path = VarName::new("PATH").must("a name");
        let narrowed = whole.only(core::slice::from_ref(&path));
        for name in ["HOME", "BLAZE_NO_TELEMETRY"] {
            match own_var(&narrowed, name) {
                Err(OwnError::EnvNotAllowed(_)) => {}
                Err(other) => panic!("{name} through a narrowed env: {other:?}"),
                Ok(_) => panic!("{name} read as unset through a narrowed env"),
            }
            assert!(bstd::test::expect_ok(own_var(&whole, name)).is_some(), "{name} not read where it may be");
        }
        assert!(bstd::test::expect_ok(own_var(&narrowed, "PATH")).is_none(), "an allowed, unset variable");
    }

    #[test]
    fn process_grants_always_reach_a_fresh_runtime_with_inherited_streams() {
        for form in [EntryForm::Unit, EntryForm::CMain, EntryForm::Hosted] {
            for wire in ["1:", "1:fs-read=.", "1:all"] {
                assert_eq!(launch_route(form, false, Some(wire), true), LaunchRoute::WithGrants);
                assert_eq!(launch_route(form, false, Some(wire), false), LaunchRoute::WithGrants);
            }
            assert_eq!(launch_route(form, false, None, true), LaunchRoute::External);
            assert_eq!(launch_route(form, true, None, false), LaunchRoute::External);
            assert_eq!(launch_route(form, false, None, false) == LaunchRoute::InProcess, IN_PROCESS_JIT_SUPPORTED);
        }
        assert_eq!(launch_route(EntryForm::Comptime, false, None, false), LaunchRoute::External);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn darwin_guest_exit_callbacks_run_in_the_launcher() {
        for form in [EntryForm::Unit, EntryForm::CMain, EntryForm::Hosted] {
            assert_eq!(launch_route(form, false, None, false), LaunchRoute::External);
        }
    }

    /// Asserts: the launcher is found beside the binary; a hosted program gets
    /// `BLAZE_LAUNCH_GRANTS` (empty with no grant, the pair with one); a `c-main` program gets
    /// no grants variable, and a `--grant` for it is refused by count; the entry line is set
    /// once, over a command variable of the same name.
    /// Prints "own process: the launcher beside the binary; grants for a hosted entry alone".
    #[test]
    fn the_launcher_is_beside_and_grants_go_to_a_hosted_entry_alone() {
        let frame = Frame::new(bstd::mem::Tag::Other).must("a frame");
        let expected = blaze_own::text::format(&frame, core::format_args!("/opt/blaze/bin/{LAUNCHER}"));
        assert_eq!(launcher_beside("/opt/blaze/bin/blaze", &frame).must("a folder").as_str(), expected.as_str());
        let windows = blaze_own::text::format(&frame, core::format_args!(r"C:\bin\{LAUNCHER}"));
        assert_eq!(launcher_beside(r"C:\bin\blaze.exe", &frame).must("a folder").as_str(), windows.as_str());
        match launcher_beside("blaze", &frame) {
            Err(OwnError::NoLauncherFolder { .. }) => {}
            Err(other) => panic!("a bare binary name: {other:?}"),
            Ok(_) => panic!("a bare binary name found a launcher folder"),
        }
        let command = [
            ("PATH", "/bin"),
            ("BLAZE_LAUNCH_ENTRY", "theirs"),
            ("BLAZE_LAUNCH_WORKSPACE", "/foreign"),
            (blaze_launch::telemetry::VAR, "/foreign/ring"),
            ("BLAZE_LAUNCH_EXPLORE", "1"),
        ];
        let var = |vars: &[(&str, &str)], name: &str| vars.iter().filter(|(n, _)| *n == name).map(|(_, v)| std::string::String::from(*v)).collect::<std::vec::Vec<_>>();

        let mut granted = [0u8; MOST_BYTES];
        let mut vars = GuardedVec::new_in(Alloc::of(&frame));
        start_env(command.iter().copied(), "/h/records", "hosted:00", EntryForm::Hosted, &[], &mut granted, &frame, &mut vars).must("a hosted start");
        for name in ["BLAZE_LAUNCH_WORKSPACE", blaze_launch::telemetry::VAR, "BLAZE_LAUNCH_EXPLORE"] {
            assert!(var(&vars, name).is_empty(), "inherited {name}");
        }
        assert_eq!(var(&vars, grants::VAR), [""], "a hosted program with no grant is not told so");
        assert_eq!(var(&vars, "BLAZE_LAUNCH_ENTRY"), ["hosted:00"], "the command's own entry variable was kept");

        let mut granted = [0u8; MOST_BYTES];
        let given = [("out", "whole")];
        let mut vars = GuardedVec::new_in(Alloc::of(&frame));
        start_env(command.iter().copied(), "/h/records", "hosted:00", EntryForm::Hosted, &given, &mut granted, &frame, &mut vars).must("a hosted start");
        assert_eq!(var(&vars, grants::VAR).len(), 1);
        assert!(var(&vars, grants::VAR)[0].contains("out"), "the grant's name is not in the value: {:?}", var(&vars, grants::VAR));

        let mut granted = [0u8; MOST_BYTES];
        let mut vars = GuardedVec::new_in(Alloc::of(&frame));
        start_env(command.iter().copied(), "/h/records", "c-main:00", EntryForm::CMain, &[], &mut granted, &frame, &mut vars).must("a c-main start");
        assert!(var(&vars, grants::VAR).is_empty(), "a c-main program was given a grants variable");
        let mut granted = [0u8; MOST_BYTES];
        let mut vars = GuardedVec::new_in(Alloc::of(&frame));
        match start_env(command.iter().copied(), "/h/records", "c-main:00", EntryForm::CMain, &given, &mut granted, &frame, &mut vars) {
            Err(OwnError::GrantsNotHosted { count: 1, form: EntryForm::CMain }) => {}
            Err(other) => panic!("a grant for a c-main program was refused otherwise: {other:?}"),
            Ok(_) => panic!("a grant for a c-main program was not refused"),
        }
        println!("own process: the launcher beside the binary; grants for a hosted entry alone");
    }

    /// Asserts: once a start fails, the launcher's path is looked at: with no file there the
    /// error says "no `blaze-launcher` beside `<exe>`" and names the path tried; with the file
    /// there it is `Present` (the control: a probe that always said absent fails it).
    /// Prints "own process: a launcher not beside blaze is named as missing".
    #[test]
    fn a_launcher_not_beside_blaze_is_named_as_missing() {
        use bstd::fs::{Content, Durable};
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("a root context");
        let fs = io.need_fs().must("files");
        let frame = Frame::new(bstd::mem::Tag::Other).must("a frame");
        let exe = "/opt/blaze/bin/blaze";
        let launcher = launcher_beside(exe, &frame).must("a folder");
        let there = beside(&cx, &fs, launcher.as_str(), &frame);
        assert!(matches!(there, Beside::Absent), "no launcher was written, and the probe said {there:?}");
        let error = OwnError::NotStarted {
            launcher: std::boxed::Box::from(launcher.as_str()),
            exe: std::boxed::Box::from(exe),
            there,
            error: bstd::procs::RunError { step: bstd::procs::RunStep::Start, proc: None, fault: bstd::procs::RunFault::Host { what: "starting it", os: 0 } },
        };
        let said = std::format!("{error}");
        let missing = blaze_own::text::format(&frame, core::format_args!("no `{LAUNCHER}` beside `{exe}`"));
        assert!(said.contains(missing.as_str()) && said.contains(launcher.as_str()), "{said}");
        let relative = launcher.as_str().strip_prefix('/').must("absolute launcher");
        fs.root().publish(&cx, &Path::new(relative).must("a path"), Content::bytes(b"launcher"), Durable::No).must("write");
        let there = beside(&cx, &fs, launcher.as_str(), &frame);
        assert!(matches!(there, Beside::Present), "the launcher was written, and the probe said {there:?}");
        println!("own process: a launcher not beside blaze is named as missing");
    }

    /// Asserts: by default (`OpenExplore::No`), `BLAZE_LAUNCH_EXPLORE` is not set even when
    /// telemetry is on; `--open` (`OpenExplore::Open`) sets `BLAZE_LAUNCH_EXPLORE=1`; `--open`
    /// with telemetry disabled or on a comptime entry is refused by name instead of ignored.
    #[test]
    fn explore_opens_only_when_requested_and_refuses_without_telemetry() {
        use blaze_run::viewer::OpenExplore;
        let frame = Frame::new(bstd::mem::Tag::Other).must("a frame");
        fn var<'a, 'f>(vars: &[(&str, &'a str)], name: &str, frame: &'f Frame) -> GuardedVec<'f, &'a str> {
            let mut out = GuardedVec::new_in(Alloc::of(frame));
            for &(n, v) in vars {
                if n == name {
                    out.push(v);
                }
            }
            out
        }

        let sample = blaze_own::text::format(&frame, core::format_args!("/h/{}/app.telem", blaze_paths::home::RUN));
        let mut vars = GuardedVec::new_in(Alloc::of(&frame));
        explore_env(OpenExplore::No, Telemetry::On(sample.as_str()), &mut vars).must("default run");
        assert_eq!(var(&vars, blaze_launch::telemetry::VAR, &frame).as_slice(), [sample.as_str()]);
        assert!(var(&vars, "BLAZE_LAUNCH_EXPLORE", &frame).is_empty(), "default `blaze run` must not set BLAZE_LAUNCH_EXPLORE");

        let mut vars = GuardedVec::new_in(Alloc::of(&frame));
        explore_env(OpenExplore::Open, Telemetry::On(sample.as_str()), &mut vars).must("--open run");
        assert_eq!(var(&vars, blaze_launch::telemetry::VAR, &frame).as_slice(), [sample.as_str()]);
        assert_eq!(var(&vars, "BLAZE_LAUNCH_EXPLORE", &frame).as_slice(), ["1"]);

        let mut vars = GuardedVec::new_in(Alloc::of(&frame));
        explore_env(OpenExplore::No, Telemetry::Restricted, &mut vars).must("sandboxed run");
        assert!(vars.is_empty());
        let refusal = bstd::test::expect_err(explore_env(OpenExplore::Open, Telemetry::Restricted, &mut vars));
        let message = blaze_own::text::format(&frame, core::format_args!("{refusal}"));
        match refusal {
            OwnError::OpenWithoutTelemetry { .. } => assert!(message.as_str().contains("Run again without `--open`")),
            other => panic!("unexpected sandboxed --open refusal: {other:?}"),
        }
        assert!(vars.is_empty());
        match explore_env(OpenExplore::Open, Telemetry::DisabledByEnv, &mut vars) {
            Err(OwnError::OpenWithoutTelemetry { .. }) => {}
            Err(other) => panic!("--open with telemetry disabled by the env: {other:?}"),
            Ok(_) => panic!("--open with telemetry disabled by the env was taken"),
        }
        match explore_env(OpenExplore::Open, Telemetry::Comptime, &mut vars) {
            Err(OwnError::OpenWithoutTelemetry { .. }) => {}
            Err(other) => panic!("--open with telemetry off at comptime: {other:?}"),
            Ok(_) => panic!("--open with telemetry off at comptime was taken"),
        }
    }

    #[test]
    fn opt_ptr_key_is_deterministic_and_sensitive_to_every_input() {
        let sym = [0x11u8; 32];
        let base = [0x22u8; 32];
        let mac_lse = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let producer = LtoProducerId::for_tests(b"opt-key");
        let k1 = opt_ptr_key(sym, base, mac_lse, 0x03, producer);
        let k2 = opt_ptr_key(sym, base, mac_lse, 0x03, producer);
        assert_eq!(k1, k2, "opt_ptr_key must be deterministic");
        assert_ne!(k1, opt_ptr_key([0x12u8; 32], base, mac_lse, 0x03), "symbol must affect key");
        assert_ne!(k1, opt_ptr_key(sym, [0x23u8; 32], mac_lse, 0x03), "base_code_key must affect key");
        assert_ne!(k1, opt_ptr_key(sym, base, Isa { arch: blaze_emit::Arch::Arm64, os: Os::Linux, lse: true }, 0x03), "os must affect key");
        let windows = Isa { os: Os::Windows, ..mac_lse };
        assert_ne!(k1, opt_ptr_key(sym, base, windows, 0x03));
        assert_ne!(
            opt_ptr_key(sym, base, windows, 0x03),
            opt_ptr_key(sym, base, Isa { os: Os::Linux, ..windows }, 0x03),
        );
        assert_ne!(k1, opt_ptr_key(sym, base, Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: false }, 0x03), "lse must affect key");
        assert_ne!(k1, opt_ptr_key(sym, base, Isa { arch: blaze_emit::Arch::X86_64, os: Os::Linux, lse: false }, 0x03), "arch must affect key");
        assert_ne!(k1, opt_ptr_key(sym, base, mac_lse, 0x07), "host features must affect key");
    }

    #[test]
    fn boot_roots_include_static_and_vtable_entries_and_refuse_bad_targets() {
        use crate::run_bytes::{RECORD_OF, VTABLE_OF, pointer};
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(lent) = sim_store(91, 1, &StoreSettings::default(), alloc) else { panic!("open store") };
        let mut keys = std::vec::Vec::new_in(alloc);
        retain_datum_entries(&lent, &[0; 32], &mut keys).must("unkeyed datum");
        assert!(keys.is_empty());
        for (domain, record) in [(RECORD_OF, [1; 32]), (VTABLE_OF, [2; 32])] {
            let ptr = CasKey(pointer(domain, &record).0);
            let entry = CasKey(ContentId::of("test datum container", &record));
            let tag = ReservedTag::Code.tag();
            lent.put(&entry, Namespace::LOCAL, tag, &record).must("put containing entry");
            lent.point(tag, &ptr, &entry).must("bind datum");
            lent.commit().must("commit binding");
            retain_datum_entries(&lent, &record, &mut keys).must("read binding");
            assert_eq!(keys.as_slice(), &[ptr, entry]);
            keys.clear();
        }
        let wrong = CasKey(ContentId([4; 32]));
        let ptr = CasKey(pointer(VTABLE_OF, &[3; 32]).0);
        let tag = ReservedTag::Drive.tag();
        lent.put(&wrong, Namespace::LOCAL, tag, b"not code").must("wrong entry");
        lent.point(tag, &ptr, &wrong).must("wrong binding");
        match bstd::test::expect_err(retain_datum_entries(&lent, &[3; 32], &mut keys)) {
            LentError::TargetTag { .. } => {}
            other => panic!("unexpected failure: {other:?}"),
        }
        assert!(keys.is_empty());
    }

    #[test]
    fn conflicting_worker_put_is_refused_before_rooting() {
        use blaze_ladder::code_records::CodeClass;
        let alloc = blaze_own::testing::heap().alloc();
        let key = CasKey(ContentId([0x61; 32]));
        for class in [CodeClass::Program, CodeClass::Toolchain] {
            let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
            let lent = sim_store(18, 1, &settings, alloc).must("open store");
            let mut program = std::vec::Vec::new_in(alloc);
            let mut toolchain = std::vec::Vec::new_in(alloc);
            root_worker_put(&lent, key, class, b"first", &mut program, &mut toolchain).must("first write");
            match bstd::test::expect_err(root_worker_put(&lent, key, class, b"conflict", &mut program, &mut toolchain)) {
                OwnError::WorkerStore(LentError::TwoValues { .. }) => {}
                other => panic!("unexpected failure: {other:?}"),
            }
            match class {
                CodeClass::Program => assert!(program.as_slice() == [key] && toolchain.is_empty()),
                CodeClass::Toolchain => assert!(toolchain.as_slice() == [key] && program.is_empty()),
            }
        }
    }

    #[test]
    fn sota_epoch_tracks_opt_writes_not_cached_roots() {
        let alloc = blaze_own::testing::heap().alloc();
        let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
        let Ok(lent) = sim_store(17, 1, &settings, alloc) else { panic!("open store") };
        let shape = ContentId([1; 32]);
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let code = fleet_test_code_record(alloc);
        // Write new code, repeat the identical save, then change only the callee's base key.
        for (callee_base, expected) in [(2, 2), (2, 2), (3, 3)] {
            let epoch = load_sota_scan_epoch(&lent, Some(shape)).must("load epoch");
            let mut opt_cas_keys = Covariant::new(CapVec::new(), alloc);
            let wrote = save_opt_cas_with_inlined(
                &lent, [4; 32], [5; 32], isa, 1, LtoProducerId::for_tests(b"epoch"), &code, &[([6; 32], [7; 32])],
                |_| Some([callee_base; 32]), &mut opt_cas_keys, alloc,
            ).must("save optimized code and dependencies");
            assert_eq!(opt_cas_keys.len(), 2);
            assert_eq!(wrote, expected != epoch.0);
            let mut walked = std::vec::Vec::new_in(*lent.alloc());
            let after = finish_sota_scan_epoch(&lent, Some(shape), epoch, wrote, &mut walked).must("finish epoch");
            assert_eq!(after.0, expected);
            assert_eq!(load_sota_scan_epoch(&lent, Some(shape)).must("reload epoch").0, expected);
            let ptr = sota_epoch_ptr_key(shape);
            let rec = lent.pointed(ReservedTag::Drive.tag(), &ptr).must("read epoch").must("epoch");
            assert_eq!(walked.as_slice(), &[ptr, rec]);
        }
        let ptr = sota_epoch_ptr_key(shape);
        let tag = ReservedTag::Drive.tag();
        for bytes in [&[0u8; 4][..], &[1; 5][..], &[1; 3][..], &[1; 4][..]] {
            let rec = if bytes == [1; 4] {
                CasKey(ContentId([0xab; 32]))
            } else {
                CasKey(ContentId::of(SOTA_EPOCH_REC_DOMAIN, bytes))
            };
            lent.put(&rec, Namespace::LOCAL, tag, bytes).must("plant invalid epoch");
            lent.point(tag, &ptr, &rec).must("point at invalid epoch");
            match load_sota_scan_epoch(&lent, Some(shape)) {
                Err(OwnError::WarmPlan(_)) => {}
                Err(other) => panic!("unexpected corrupt epoch error: {other:?}"),
                Ok(_) => panic!("accepted corrupt epoch"),
            }
        }
        match SotaScanEpoch(u32::MAX).next() {
            Err(OwnError::WarmPlan("SOTA scan epoch exhausted")) => {}
            Err(other) => panic!("unexpected overflow error: {other:?}"),
            Ok(_) => panic!("scan epoch wrapped"),
        }
        let bad_shape = ContentId([0xcd; 32]);
        lent.put(&sota_epoch_ptr_key(bad_shape), Namespace::LOCAL, tag, b"not a pointer").must("plant collision");
        let mut walked = std::vec::Vec::new_in(*lent.alloc());
        match finish_sota_scan_epoch(&lent, Some(bad_shape), SotaScanEpoch::INITIAL, true, &mut walked) {
            Err(OwnError::OptStore(LentError::PointerTag { .. })) => {}
            Err(other) => panic!("unexpected epoch pointer error: {other:?}"),
            Ok(_) => panic!("accepted epoch pointer collision"),
        }
        assert!(walked.is_empty());
    }

    #[test]
    fn large_local_opt_code_is_bound_to_its_extent_and_pointer() {
        use blaze_tier::record::{Emitted, encoded, seal};

        if crate::store::TRUSTED_BUILDER {
            // Public records use the portable wire format.
            return;
        }
        let alloc = blaze_own::testing::heap().alloc();
        let lent = sim_store(7, 1, &StoreSettings::default(), alloc).must("open store");
        let producer = LtoProducerId::for_tests(b"extent");
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let ptr = opt_ptr_key([1; 32], [2; 32], isa, 1, producer);
        let other = opt_ptr_key([3; 32], [2; 32], isa, 1, producer);
        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            for _ in 0..blaze_ids::extent::STORE_EXTENT_ALIGNMENT / 4 {
                rec.code.extend_from_slice(&0xd503_201fu32.to_le_bytes());
            }
            rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        }
        let bytes = encoded(&seal(rec).must("seal"), alloc);
        let (target, wrote) = save_opt_cas(&lent, ptr, bytes.as_slice()).must("admit extent");
        assert!(wrote);
        lent.commit().must("publish pointer");
        let extent = lent.get_extent(target).must("map").must("code extent");
        let OptLookup::Hit((_, found, proof)) = load_opt_cas(&lent, ptr, isa).must("open") else {
            panic!("missing admitted code");
        };
        assert_eq!(found, target);
        assert_eq!(proof.bytes(), bytes.as_slice());
        assert!(core::ptr::eq(proof.bytes(), extent.verified_bytes().bytes()));
        assert_eq!(save_opt_cas(&lent, ptr, bytes.as_slice()).must("identical save"), (target, false));
        match bstd::test::expect_err(save_opt_cas(&lent, ptr, b"conflict")) {
            LentError::TwoValues { .. } => {}
            other => panic!("unexpected failure: {other:?}"),
        }
        let tag = lent.tag_of(&target).must("probe tag").must("target");
        lent.point(tag, &other, &target).must("plant mismatched logical key");
        assert!(matches!(load_opt_cas(&lent, other, isa).must("reject alias"), OptLookup::Malformed));
    }

    #[test]
    fn opt_cas_round_trip_persists_and_verifies_code_record() {
        use blaze_tier::record::{Emitted, encode, seal};

        let alloc = blaze_own::testing::heap().alloc();
        let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
        let lent = sim_store(7, 1, &settings, alloc).must("open store");

        let producer = LtoProducerId::for_tests(b"roundtrip");
        let mac_isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let ptr = opt_ptr_key([0x33u8; 32], [0x44u8; 32], mac_isa, 0x01, producer);
        assert!(matches!(load_opt_cas(&lent, ptr, mac_isa).must("miss"), OptLookup::Miss));

        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            rec.code.extend_from_slice(&0xd280_0540u32.to_le_bytes()); // mov x0, #42
            rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        }
        let mut code_bytes = Vec::new_in(alloc);
        encode(&seal(rec).must("seal"), &mut code_bytes);

        let (saved_rec, wrote) = save_opt_cas(&lent, ptr, code_bytes.as_slice()).must("save");
        assert!(wrote);
        let OptLookup::Hit((loaded_ptr, loaded_rec, loaded_bytes)) = load_opt_cas(&lent, ptr, mac_isa).must("load") else {
            panic!("expected hit");
        };
        assert_eq!(loaded_ptr, ptr);
        assert_eq!(loaded_rec, saved_rec);
        assert_eq!(loaded_bytes.bytes(), code_bytes.as_slice());
        match bstd::test::expect_err(save_opt_cas(&lent, ptr, b"conflicting code")) {
            LentError::TwoValues { .. } => {}
            other => panic!("unexpected failure: {other:?}"),
        }
        assert!(matches!(load_opt_cas(&lent, ptr, mac_isa).must("retained"),
            OptLookup::Hit((p, r, proof)) if (p, r, proof.bytes()) == (ptr, saved_rec, loaded_bytes.bytes())));
        let wrong_isa = Isa { arch: blaze_emit::Arch::X86_64, ..mac_isa };
        assert!(matches!(load_opt_cas(&lent, ptr, wrong_isa).must("check target"), OptLookup::Malformed));

        // Direct `Namespace::PUBLIC` opt persistence (used by TRUSTED_BUILDER / R2 publish)
        // must hit via `load_opt_cas` AND `load_opt_cas_for_machine_with_deps` portable fallback!
        let portable_features = portable_opt_machine(mac_isa).features;
        let pub_ptr = opt_ptr_key([0x66u8; 32], [0x77u8; 32], mac_isa, portable_features, producer);
        let (pr, wrote) = save_opt_cas_public(&lent, pub_ptr, code_bytes.as_slice()).must("save public");
        assert!(wrote);
        assert!(!save_opt_cas_public(&lent, pub_ptr, code_bytes.as_slice()).must("save again").1);
        match save_opt_cas_public(&lent, pub_ptr, b"conflicting code") {
            Err(LentError::TwoValues { .. }) => {}
            Err(other) => panic!("unexpected public record conflict: {other:?}"),
            Ok(_) => panic!("accepted conflicting public record"),
        }
        assert_eq!(pr, pub_ptr);
        assert_eq!(lent.get(&pub_ptr).must("get public").must("present").namespace, Namespace::PUBLIC);
        // Simulate an M4 host with extra feature bits hitting the portable PUBLIC record:
        let m4_features = portable_features | ExportLtoMachine::SME | ExportLtoMachine::SME2;
        let OptLookup::Hit((hp, hr, hbytes)) = load_opt_cas_for_machine_with_deps(
            &lent, [0x66u8; 32], [0x77u8; 32], mac_isa, m4_features, producer,
            |_| None, None, &mut Covariant::new(CapVec::new(), alloc), alloc,
        ).must("load portable") else {
            panic!("expected portable hit");
        };
        assert_eq!(hp, pub_ptr);
        assert_eq!(hr, pub_ptr);
        assert_eq!(hbytes.bytes(), code_bytes.as_slice());

        // Corrupt bytes stored under a separate pointer must be rejected by `CodeView::read`.
        let bad_ptr = opt_ptr_key([0x55u8; 32], [0x44u8; 32], mac_isa, 0x01, producer);
        assert!(save_opt_cas(&lent, bad_ptr, b"not a valid code record").must("save bad").1);
        assert!(matches!(load_opt_cas(&lent, bad_ptr, mac_isa).must("load bad"), OptLookup::Malformed));

        // Even well-formed code is malformed at the wrong local content address.
        let wrong_rec = CasKey(ContentId([0xde; 32]));
        let local_ptr = CasKey(ContentId([0xdf; 32]));
        let tag = ReservedTag::Code.tag();
        lent.put(&wrong_rec, Namespace::LOCAL, tag, &code_bytes).must("plant miskeyed code");
        lent.point(tag, &local_ptr, &wrong_rec).must("point at miskeyed code");
        assert!(matches!(load_opt_cas(&lent, local_ptr, mac_isa).must("check code digest"), OptLookup::Malformed));
    }

    #[test]
    fn apply_blaze_grants_overrides_inherited_var_and_capability_grants_coexist_with_unit_entry() {
        let frame = Frame::new(bstd::mem::Tag::Other).must("a frame");
        let command = [("PATH", "/bin"), (crate::grant_spec::VAR, "1:all")];
        let cap_grants = [("fs", "ro:."), ("net", "example.com:443")];
        let mut granted = [0u8; MOST_BYTES];
        let mut vars = GuardedVec::new_in(Alloc::of(&frame));
        // Capability grants must NOT be rejected by `start_env` on `EntryForm::Unit`.
        start_env(
            command.iter().copied(),
            "/h/records",
            "unit:00",
            EntryForm::Unit,
            &cap_grants,
            &mut granted,
            &frame,
            &mut vars,
        )
        .must("unit entry with capability grants");
        // Fail-closed remote checkout wire `"1:"` must replace any inherited `__BLAZE_GRANTS=1:all`.
        apply_blaze_grants(&mut vars, Some("1:"));
        let found: std::vec::Vec<&str> = vars
            .iter()
            .filter(|(k, _)| *k == crate::grant_spec::VAR)
            .map(|(_, v)| *v)
            .collect();
        assert_eq!(found, ["1:"]);
    }

    fn test_leaf_blzlir(alloc: Alloc<'static>) -> Vec<u8, Alloc<'static>> {
        use blaze_lir::{
            BlockKind, Builder as LirBuilder, Flags, Full, Op, Ty,
            builder::{Param, Variadic},
            func::Conv,
        };

        let mut b: LirBuilder<Alloc<'static>, Full> = LirBuilder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let k = b.iconst(Ty::I64, 42);
        let sum = b.binary(Op::Add, Flags::NONE, x, k);
        b.ret(&[sum]);
        let func = b.finish_checked().must("valid leaf LIR");

        let built = BuiltLir {
            func,
            funcs: Vec::new_in(alloc),
            statics: Vec::new_in(alloc),
            c_statics: Vec::new_in(alloc),
            vtables: Vec::new_in(alloc),
            vtable_data: Vec::new_in(alloc),
            tls: Vec::new_in(alloc),
            traps: Vec::new_in(alloc),
            c_text: Vec::new_in(alloc),
        };
        let declared = DeclaredList::new_in(alloc);
        let mut encoded = Vec::new_in(alloc);
        crate::code_pool::encode_built_lir_in(&built, &declared, alloc, &mut encoded)
            .must("encode_built_lir_in must succeed");
        encoded
    }

    #[test]
    fn tier_up_job_from_arena_blzlir_compiles_to_opt_and_persists_cas() {
        let alloc = blaze_own::testing::heap().alloc();
        let encoded = test_leaf_blzlir(alloc);
        assert!(decode_built_lir_in(encoded.as_slice(), alloc).is_some(), "BLZLIR03 round-trip must decode");

        // Stage non-CAS `BLZLIR03` bytes in `tier_arena` (lifetime `'t`), send via `TierUpWork<'t>`,
        // compile to a verified opt `CodeRecord`, save to CAS, and reload cleanly.
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let producer_local = tier_arena.local();
        let arena_blzlir: &[u8] = producer_local.alloc_slice_copy(encoded.as_slice());

        let cap = NonZeroUsize::new(4).must("nonzero");
        let job_ch = owned_chan::<TierUpWork<'_, crate::run_ids::Runnable>, _>(
            "test tier-up jobs",
            cap,
            tier_arena.local(),
        );
        let sym = [0x71u8; 32];
        let base_key = [0x82u8; 32];
        assert!(
            job_ch
                .try_send(TierUpWork::FromCachedLir {
                    slot: Slot(3),
                    symbol: sym,
                    base_key,
                    blzlir_bytes: arena_blzlir,
                })
                .is_ok(),
            "enqueue TierUpWork"
        );
        let TierUpWork::FromCachedLir { slot, symbol, base_key: got_base, blzlir_bytes } =
            job_ch.try_recv().must("dequeue TierUpWork")
        else {
            panic!("expected FromCachedLir variant");
        };
        assert_eq!(slot, Slot(3));
        assert_eq!(symbol, sym);
        assert_eq!(got_base, base_key);

        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let mut worker_frame = Frame::new(bstd::mem::Tag::Other).must("worker frame");
        let worker_out = tier_arena.local();
        let (record_id, code_bytes) =
            compile_blzlir_to_opt_in(blzlir_bytes, machine, &mut worker_frame, &worker_out)
                .must("opt compilation of arena BLZLIR03 must succeed");
        assert_eq!(blaze_blake3::hash(code_bytes), record_id);
        let view = read_record(code_bytes).must("sealed opt bzcode10 record");
        assert_eq!(view.position_slots(), 0);
        assert!(!view.code().is_empty());

        let settings = StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() };
        let lent = sim_store(11, 2, &settings, alloc).must("open store");
        let ptr = opt_ptr_key(symbol, got_base, isa, machine.features, LtoProducerId::for_tests(b"arena"));
        let (saved_rec, wrote) = save_opt_cas(&lent, ptr, code_bytes).must("save opt CAS");
        assert!(wrote);
        let OptLookup::Hit((loaded_ptr, loaded_rec, loaded_bytes)) = load_opt_cas(&lent, ptr, isa).must("load opt CAS") else {
            panic!("expected opt CAS hit");
        };
        assert_eq!(loaded_ptr, ptr);
        assert_eq!(loaded_rec, saved_rec);
        assert_eq!(loaded_bytes.bytes(), code_bytes);
    }

    #[test]
    fn blzlir_job_persists_for_warm_lookup_without_relowering() {
        const ROOT_ITEM: u128 = 0x1001;
        const FACT: [u8; 32] = [0xfa; 32];
        const DIGEST: [u8; 32] = [0xd1; 32];

        fn sim_front() -> SimFront {
            SimFront::new(&[ROOT_ITEM], &blaze_ladder::body_ids::EntryForm, FACT, DIGEST)
                .with_key(|item| (item.0 == ROOT_ITEM).then_some(ContentId([0xab; 32])))
        }

        let alloc = blaze_own::testing::heap().alloc();
        let shared = blaze_own::testing::heap().shared();
        let mut root_name = [0u8; 20];
        root_name[..16].copy_from_slice(&ROOT_ITEM.to_le_bytes());
        let root_sym = blaze_ladder::symbols::fn_symbol_of_name(&root_name).0;

        let SimTarget { isa, machine, producer_bytes, builder } = SimTarget::new(b"tier-up-blzlir-test");

        let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
        let fs = io.need_fs().must("fs");
        let root_dir = fs.root();

        let settings = StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() };
        let lent = sim_store(13, 3, &settings, alloc).must("open store");

        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let base_key = [0x99u8; 32];

        let mut cold_store = MemoryStore::new_in(alloc);
        let cold_front = TierUpFront::new(
            sim_front(),
            &lent,
            isa,
            machine,
            producer_bytes,
            alloc,
        );
        let mut cold_lazy = Lazy::new(&cx, cold_front, RecordsDir { cx: &cx, dir: &root_dir }, &mut cold_store, builder, alloc);
        let _ = cold_lazy.head().must("cold head");

        let run_parent::TierUpPlan::Ready(job) = cold_lazy
            .begin_blzlir_job(root_sym, base_key, producer_bytes, machine, shared)
            .must("prepare cold root") else { panic!("expected runnable cold root") };
        assert_eq!(job.tabled.0, ROOT_ITEM);
        assert_eq!(job.name.as_slice(), root_name.as_slice());
        let cold_key = cold_lazy.cached_blzlir_key(root_sym, base_key, producer_bytes, machine).must("keyed body");
        assert!(cache::cached_lir_bytes(&lent, cold_key).must("read cold LIR").is_none());

        // Publish a worker result using the descriptor's exact key and base pointer.
        let lir_key = job.lir_cas_key.must("keyed body");
        let encoded = test_leaf_blzlir(alloc);
        cold_lazy.image_sources().0.persist_blzlir_bytes(
            CodeSymbol(job.symbol), job.base_key, lir_key, encoded.as_slice(),
        );
        let (cold_bytes, _, cas_key) = load_blzlir_by_base_key(
            &lent, root_sym, base_key, producer_bytes, isa, machine.features,
        ).must("read BLZLIR").must("base pointer resolves to persisted worker result");
        assert_eq!(cas_key, CasKey(ContentId(lir_key)));
        assert_eq!(cold_bytes, encoded.as_slice());

        let mut worker_frame = Frame::new(bstd::mem::Tag::Other).must("worker frame");
        let worker_out = tier_arena.local();
        let (record_id, opt_bytes) =
            compile_blzlir_to_opt_in(cold_bytes, machine, &mut worker_frame, &worker_out)
                .must("opt compilation from cold on-demand BLZLIR03 must succeed");
        assert_eq!(blaze_blake3::hash(opt_bytes), record_id);
        let ptr = opt_ptr_key(root_sym, base_key, isa, machine.features, producer_bytes);
        let (record, _) = save_opt_cas(&lent, ptr, opt_bytes).must("save opt CAS");
        assert!(matches!(load_opt_cas(&lent, ptr, isa).must("load opt"),
            OptLookup::Hit((p, r, proof)) if (p, r, proof.bytes()) == (ptr, record, opt_bytes)));

        // Missing from this walk is not proof of permanent ineligibility.
        assert!(matches!(
            cold_lazy
                .begin_blzlir_job([0xee; 32], base_key, producer_bytes, machine, shared)
                .must("probe unknown symbol"),
            run_parent::TierUpPlan::Unavailable
        ));

        // Initialize body IDs for a fresh walk, without dispatching another worker.
        let mut warm_store = MemoryStore::new_in(alloc);
        let warm_front = TierUpFront::new(
            sim_front(),
            &lent,
            isa,
            machine,
            producer_bytes,
            alloc,
        );
        let mut warm_lazy = Lazy::new(&cx, warm_front, RecordsDir { cx: &cx, dir: &root_dir }, &mut warm_store, builder, alloc);
        let run_parent::TierUpPlan::Ready(warm_job) = warm_lazy
            .begin_blzlir_job(root_sym, base_key, producer_bytes, machine, shared)
            .must("prepare warm root") else { panic!("expected runnable warm root") };
        assert_eq!(warm_job.lir_cas_key, Some(lir_key));
        let warm_cas_key = warm_lazy.cached_blzlir_key(root_sym, base_key, producer_bytes, machine)
            .must("warm keyed body");
        let warm_bytes = cache::cached_lir_bytes(&lent, warm_cas_key).must("read warm LIR")
            .must("warm keyed lookup must hit CAS");
        assert_eq!(warm_cas_key, cas_key);
        assert_eq!(warm_bytes, encoded.as_slice());
    }

    /// Multi-thread `SimChild` DST driving `drive_tiered_with_live` across 16 deterministic seeds:
    /// - Verifies ZERO serial compiles on the main thread (main-thread `Make` panics if invoked).
    /// - Concurrent traps from 3 threads (`A` on T1 & T2 singleflight + `B` on T3 in parallel)
    ///   sharing an uncached static `S` (`BlockDemandOn`): compiles each of `MAIN`, `A`, `B`, `S`
    ///   EXACTLY ONCE with `max_concurrent_compiles >= 2` and zero head-of-line blocking under
    ///   out-of-order worker completions.
    /// - Exercises both `TierUpUp::Request` success (`TierUpDown::Ready` persisted to CAS) and
    ///   tier-up failure (`TierUpDown::Skip` emitted cleanly so child frees `MAX_INFLIGHT_TIERUP`).
    /// - Exercises proactive PGO Tier-1 opt promotion (`weight >= PGO_OPT_PROMOTE_THRESHOLD`)
    ///   delivering `TierUpDown::Ready` without any child `TierUpUp::Request`.
    #[test]
    fn drive_tiered_multi_thread_sim_dst_parallel_demands_shared_static_and_tier_up() {
        const M_MAIN: u128 = 0x5001;
        const M_A: u128 = 0x5002;
        const M_B: u128 = 0x5003;
        const M_S: u128 = 0x5004;
        const FACT: [u8; 32] = [0xaa; 32];
        const DIGEST: [u8; 32] = [0xbb; 32];

        fn sym_of(item: u128) -> [u8; 32] {
            if item == M_S {
                blaze_ladder::symbols::static_symbol(ItemKey(item)).0
            } else {
                blaze_ladder::symbols::fn_symbol_of_name(&name_of(item)).0
            }
        }

        // Minimal `Form` whose entry bytes are the 16-byte item id:
        // - M_MAIN declares [M_A, M_B]
        // - M_A declares static M_S
        // - M_B declares static M_S
        // - M_S declares nothing
        struct DstForm;
        impl Form for DstForm {
            fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
                match sim_item(entry)? {
                    M_MAIN => {
                        out.push(ItemKey(M_A), &name_of(M_A));
                        out.push(ItemKey(M_B), &name_of(M_B));
                    }
                    M_A | M_B => {
                        out.push_static(ItemKey(M_S));
                    }
                    _ => {}
                }
                Ok(())
            }
        }
        static DST_FORM: DstForm = DstForm;

        fn sim_front() -> SimFront {
            let mut front = SimFront::new(&[M_MAIN], &DST_FORM, FACT, DIGEST);
            front.statics = |entry, out| {
                if matches!(sim_item(entry)?, M_A | M_B) {
                    with alloc = out.get().1 { out.push(WireSymbol(sym_of(M_S))); }
                }
                Ok(())
            };
            front
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let target = SimTarget::new(b"drive-tiered-dst");

        let leaf_encoded = test_leaf_blzlir(alloc);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let leaf_blzlir: &[u8] = tier_arena.local().alloc_slice_copy(leaf_encoded.as_slice());

        let m_main = encode_need(sym_of(M_MAIN), 1, 1);
        let m_a_t1 = encode_need(sym_of(M_A), 1, 2);
        let m_a_t2 = encode_need(sym_of(M_A), 2, 3);
        let m_b_t3 = encode_need(sym_of(M_B), 3, 4);
        let tu_a = encode_tier_up(Slot(1), sym_of(M_A), 5, alloc);
        let tu_b = encode_tier_up(Slot(2), sym_of(M_B), 6, alloc);
        let ms = Duration::from_millis;

        let acts = [
            Act::Send { after: ms(1), message: &m_main },
            Act::Await { answers: 2 }, // Declare [MAIN, A, B] + Publish MAIN
            // Burst 3 concurrent child traps (2 threads on A + 1 thread on B sharing static S):
            Act::Send { after: ms(1), message: &m_a_t1 },
            Act::Send { after: ms(0), message: &m_a_t2 },
            Act::Send { after: ms(0), message: &m_b_t3 },
            Act::Await { answers: 6 }, // cumulative 2 + 4: Data [S] + Publish(first) + Publish(A duplicate) + Publish(second)
            // Tier-up requests: A succeeds (Ready), B fails (Skip):
            Act::Send { after: ms(1), message: &tu_a },
            Act::Send { after: ms(0), message: &tu_b },
            Act::Await { answers: 8 }, // cumulative 6 + 2: TierUpDown::Ready(A) + TierUpDown::Skip(B)
            Act::Exit { after: ms(1), status: 0 },
        ];

        let mut saw_parallel = false;
        for seed in 0..16u64 {
            let io = Io::simulated(SimWorld::new(seed + 100, Limits::USUAL));
            let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
            let fs = io.need_fs().must("fs");
            let root_dir = fs.root();

            let settings = StoreSettings { trusted_writer: false, ..StoreSettings::default() };
            let lent = sim_store(seed + 200, seed + 1, &settings, alloc).must("open store");

            let mut code_store = MemoryStore::new_in(alloc);
            let mut lazy = target.pooled(
                sim_front(), &lent,
                RecordsDir { cx: &cx, dir: &root_dir }, &mut code_store, alloc,
            );

            let mut needs = Needs::new(alloc);
            let mut sim_io = SimIo::new(alloc);

            let mut pool = SimPool::new(alloc, seed, target.machine, tier_arena.local(), leaf_blzlir, SimWork::Demand(M_A));
            let jit_config = JitConfig::new(4, 2, DEMAND_BOUND);
            let mut child = SimChild::new(&acts, seed, ProcId(99));
            let (ran, promoted_a, promoted_b, tier_main, tier_a, tier_b) = sim_io.drive(
                &mut child, &mut needs, &mut lazy, jit_config, &mut pool, shared, alloc,
                &[],
                |result, tier_table| {
                    let ran = result.unwrap_or_else(|e| panic!("seed {seed} failed: {e:?}"));
                    let promoted_a = tier_table.promoted_of(&sym_of(M_A)).is_some();
                    let promoted_b = tier_table.promoted_of(&sym_of(M_B)).is_some();
                    let tier_main = tier_table.active_tier(&sym_of(M_MAIN));
                    let tier_a = tier_table.active_tier(&sym_of(M_A));
                    let tier_b = tier_table.active_tier(&sym_of(M_B));
                    (ran, promoted_a, promoted_b, tier_main, tier_a, tier_b)
                },
            );

            assert_eq!(ran.status, 0, "seed {seed}: clean exit");
            assert_eq!(child.answers(), 8, "seed {seed}: 2 (MAIN) + 4 (A,A,B,S) + 2 (Ready+Skip)");
            // Every symbol (MAIN, A, B, S) must be compiled EXACTLY ONCE (singleflight dedup).
            for sym in [sym_of(M_MAIN), sym_of(M_A), sym_of(M_B), sym_of(M_S)] {
                assert_eq!(
                    pool.compile_counts.get(&sym).copied().unwrap_or(0),
                    1,
                    "seed {seed}: symbol {:02x?} must compile exactly once",
                    &sym[..4]
                );
            }
            if pool.max_concurrent_compiles >= 2 {
                saw_parallel = true;
            }
            // Cold symbols record TierName::Fast; A succeeded Tier-1 opt promotion to
            // TierName::Optimizer; B failed tier-up and emitted Skip cleanly, staying at Fast.
            assert_eq!(tier_main, Some(TierName::Fast), "seed {seed}: MAIN must record TierName::Fast");
            assert_eq!(tier_a, Some(TierName::Optimizer), "seed {seed}: promoted A must record TierName::Optimizer");
            assert_eq!(tier_b, Some(TierName::Fast), "seed {seed}: unpromoted B must stay TierName::Fast");
            assert!(promoted_a, "seed {seed}: A must be promoted to opt");
            assert!(!promoted_b, "seed {seed}: B failed and must not be in promoted_opt");
            assert_eq!(pool.tier_up_dispatches, 2, "seed {seed}: both A and B dispatched to Tier-1 pool");
        }
        assert!(saw_parallel, "DST must exercise parallel Tier-0 compilation (>= 2 concurrent workers)");

        // Phase 2: Proactive PGO opt promotion at startup (`weight >= PGO_OPT_PROMOTE_THRESHOLD`)
        // promotes an already-published hot symbol with ZERO child `TierUpUp::Request` frames!
        let io = Io::simulated(SimWorld::new(777, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
        let fs = io.need_fs().must("fs");
        let root_dir = fs.root();
        let settings = StoreSettings { trusted_writer: false, ..StoreSettings::default() };
        let lent = sim_store(778, 99, &settings, alloc).must("open store");

        let mut code_store = MemoryStore::new_in(alloc);
        let mut lazy = target.pooled(
            sim_front(), &lent,
            RecordsDir { cx: &cx, dir: &root_dir }, &mut code_store, alloc,
        );

        // Pre-populate `needs` with `M_A` already published with a known `CodeKey`, and seed its
        // `BLZLIR03` in CAS so proactive PGO promotion dispatches `FromCachedLir` at startup!
        let a_sym = sym_of(M_A);
        let a_base_key = [0x42u8; 32];
        let a_rec = RecordId(blaze_blake3::hash(&M_A.to_le_bytes()));
        let row_a = start_list::Row {
            symbol: WireSymbol(a_sym),
            key: CodeKey(ContentId(a_base_key)),
            record: a_rec,
        };
        let mut needs = placed_needs([0x33; 32], &[row_a], alloc);
        assert_eq!(needs.symbol_slot_key(&a_sym), Some((Slot(0), CodeKey(ContentId(a_base_key)))));

        // Persist `BLZLIR03` under `blzlir_base_ptr_key` so proactive PGO finds it in O(1).
        let lir_key = blaze_blake3::hash(leaf_blzlir);
        lazy.image_sources().0.persist_blzlir_bytes(CodeSymbol(a_sym), a_base_key, lir_key, leaf_blzlir);

        let pgo_acts = [
            Act::Await { answers: 1 }, // Proactive TierUpDown::Ready for M_A with ZERO requests!
            Act::Exit { after: ms(1), status: 0 },
        ];
        let mut pgo_child = SimChild::new(&pgo_acts, 1, ProcId(100));
        let mut sim_io = SimIo::new(alloc);
        let mut pool = SimPool::new(alloc, 1, target.machine, tier_arena.local(), leaf_blzlir, SimWork::Demand(M_A));
        let (ran, promoted_a) = sim_io.drive(
            &mut pgo_child, &mut needs, &mut lazy, JitConfig::new(2, 2, DEMAND_BOUND), &mut pool, shared, alloc,
            &[(a_sym, crate::pgo_store::JIT_HOT_BODY_WEIGHT)],
            |result, tier_table| {
                let ran = result.must("proactive PGO run");
                let promoted_a = tier_table.promoted_of(&a_sym).is_some();
                (ran, promoted_a)
            },
        );
        assert_eq!(ran.status, 0);
        assert_eq!(pgo_child.answers(), 1, "proactive PGO must deliver TierUpDown::Ready without child request");
        assert!(promoted_a, "hot PGO symbol must be proactively promoted to opt");
        assert_eq!(pool.tier_up_dispatches, 1);

        // Phase 3: Failure-injected compile-channel error during `dispatch_compile` must surface
        // immediately as a typed `LoopError::Parent(ParentError::CodeRefused)` naming `M_A`
        // instead of silently dropping the job and stalling until `DEMAND_BOUND` (rule 3/43).
        let io = Io::simulated(SimWorld::new(888, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
        let fs = io.need_fs().must("fs");
        let root_dir = fs.root();
        let settings = StoreSettings { trusted_writer: false, ..StoreSettings::default() };
        let lent = sim_store(889, 100, &settings, alloc).must("open store");
        let mut code_store = MemoryStore::new_in(alloc);
        let mut lazy = target.pooled(
            sim_front(), &lent,
            RecordsDir { cx: &cx, dir: &root_dir }, &mut code_store, alloc,
        );

        let mut needs = Needs::new(alloc);
        let mut sim_io = SimIo::new(alloc);
        let mut fail_pool = SimPool::new(alloc, 9, target.machine, tier_arena.local(), leaf_blzlir, SimWork::Demand(M_A));
        fail_pool.fail_dispatch_symbol = Some(sym_of(M_A));
        let fail_acts = [
            Act::Send { after: ms(1), message: &m_main },
            Act::Await { answers: 2 },
            Act::Send { after: ms(1), message: &m_a_t1 },
            Act::Await { answers: 3 },
            Act::Exit { after: ms(1), status: 0 },
        ];
        let mut fail_child = SimChild::new(&fail_acts, 9, ProcId(101));
        let err = sim_io.drive(
            &mut fail_child, &mut needs, &mut lazy, JitConfig::new(2, 2, DEMAND_BOUND), &mut fail_pool, shared, alloc,
            &[],
            |result, _| bstd::test::expect_err(result),
        );
        match err {
            LoopError::Parent(ParentError::CodeRefused { symbol, .. }) => {
                assert_eq!(symbol, sym_of(M_A), "typed refusal must name the failed symbol");
            }
            other => panic!("expected CodeRefused naming M_A, got {other:?}"),
        }
    }

    /// Stress-tests bounded `OwnedChan::send` with `HAND_WAIT` across 4 concurrent OS worker
    /// threads pulling from one shared MPMC inbox: 1,000 rapid back-to-back jobs must deliver
    /// with 0 dropped jobs even under tight `recv`/`send` queue-lock contention (regression guard
    /// for the old `let _ = ...try_send(...)` silent-drop hang).
    #[test]
    fn bounded_owned_chan_delivers_1000_jobs_under_recv_send_contention() {
        use bstd::io::NativeWorld;

        const WORKERS: usize = 4;
        const JOBS: u64 = 1_000;

        let shared = blaze_own::testing::heap().shared();
        let inbox_cap = NonZeroUsize::new(WORKERS * 4).must("nonzero");
        let done_cap = NonZeroUsize::new(WORKERS * 4).must("nonzero");
        let inbox = owned_chan::<u64, _>("test: Tier-0 MPMC compile inbox", inbox_cap, shared);
        let done = owned_chan::<u64, _>("test: Tier-0 compile done", done_cap, shared);
        let io = Io::native(NativeWorld {
            root: std::path::Path::new("."),
            threads: WORKERS,
            env: bstd::env::Vars::given(std::vec::Vec::new()),
            args: bstd::args::ArgList::given(std::vec::Vec::new()),
            host_name: std::sync::Arc::from(""),
            seed: Some(42),
            above: 0,
            limits: Limits::USUAL,
        })
        .must("native io");
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("parent cx");
        let clock = io.need_clock().must("clock");
        let pool_clock = PoolClock::Bstd(&clock);
        std::thread::scope(|s| {
            for _ in 0..WORKERS {
                let worker_io = io.clone();
                let inbox_ref = &inbox;
                let done_ref = &done;
                s.spawn(move || {
                    let wcx = worker_io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("worker cx");
                    while let Ok(job_id) = inbox_ref.recv(&wcx) {
                        done_ref.send(&wcx, job_id).must("worker done send");
                    }
                });
            }

            let mut sent = 0u64;
            let mut received = 0u64;
            let mut sum = 0u64;
            while received < JOBS {
                while sent < JOBS && sent.saturating_sub(received) < u64::try_from(WORKERS).must("worker count fits u64") * 2 {
                    let by = cx.until(pool_clock.deadline_after(crate::code_pool::INTERACTIVE_HAND_WAIT));
                    let handing = by.span("test: hand rapid compile job");
                    inbox.send(&handing, sent).must("bounded OwnedChan::send must never drop a job");
                    sent += 1;
                }
                let job_id = done.recv(&cx).must("receive completed job");
                sum += job_id;
                received += 1;
            }
            inbox.close();
            done.close();
            assert_eq!(sent, JOBS);
            assert_eq!(received, JOBS);
            assert_eq!(sum, (0..JOBS).sum::<u64>(), "every job 0..1000 must complete exactly once");
        });
    }

    fn fleet_test_code_record(alloc: Alloc<'_>) -> Vec<u8, Alloc<'_>> {
        use blaze_tier::record::{Emitted, Reloc, RelocKind, encode, seal};

        let mut emitted = Emitted::new_in(alloc);
        with alloc = alloc {
            emitted.code.extend_from_slice(&0x1400_0000u32.to_le_bytes()); // b
            emitted.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
            emitted.relocs.push(Reloc {
                at: 0,
                in_relro: false,
                kind: RelocKind::Branch26,
                target: blaze_code::record::OWN_CODE,
                addend: 4,
            });
        }
        let mut code = Vec::new_in(alloc);
        encode(&seal(emitted).must("seal relocatable code"), &mut code);
        code
    }

    #[test]
    fn fleet_pgo_signed_round_trip_is_visible_to_the_first_optimized_lookup() {
        use blaze_remote::read::{Ed25519Keys, Limits, Object, Origin, OriginError, Reader, Sealed, fetch};
        use crate::pgo_store::{CallContextKey, WitnessSpecializationPlanner};

        struct Publication<'a>(&'a [Sealed<'a>]);

        impl Origin for Publication<'_> {
            fn read(&mut self, object: &Object, at: u64, into: &mut [u8], _: u64) -> Result<usize, OriginError> {
                let entry = self.0.iter().find(|entry| &entry.object == object).ok_or(OriginError::Missing)?;
                let start = usize::try_from(at).unwrap_or(usize::MAX).min(entry.bytes.len());
                let end = start + into.len().min(entry.bytes.len() - start);
                into[..end - start].copy_from_slice(&entry.bytes[start..end]);
                Ok(end - start)
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let store = |seed| {
            let settings = StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() };
            sim_store(seed, seed, &settings, alloc).must("open fleet store")
        };
        let source = store(317);
        let target = store(319);
        let program = CasKey(ContentId([1; 32]));
        let context = CallContextKey {
            caller_body_digest: ContentId([6; 32]),
            callee_body_digest: ContentId([2; 32]),
            type_arg_shape_digest: ContentId([7; 32]),
        };
        let (_, profile) = crate::pgo_store::record_jit_pgo_observations(
            &source, &program, &[([2; 32], 12)], &[], &[(context, 800)], alloc,
        ).must("write profile").must("profile produced");
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let producer = LtoProducerId::for_tests(b"fleet");
        let inlined = [([4; 32], [5; 32])];
        let ptr = opt_ptr_key_with_inlined([2; 32], [3; 32], isa, 1, producer, &inlined);
        let code = fleet_test_code_record(alloc);
        let mut pairs = Covariant::new(CapVec::new(), alloc);
        assert!(save_opt_cas_with_inlined(
            &source, [2; 32], [3; 32], isa, 1, producer, &code, &inlined,
            |_| Some([6; 32]), &mut pairs, alloc,
        ).must("save optimized code"));
        let snapshot = fleet_snapshot_key(program, isa, 1, producer);
        let signer = blaze_remote::Signer::from_seed(&[4; 32]);
        let objects = seal_fleet_pgo(&signer, &source, snapshot, profile, isa, &pairs, alloc)
            .must("seal fleet publication");
        let wrong_ledger = blaze_remote::trust::Ledger::new(alloc);
        let wrong_keys = [blaze_remote::Signer::from_seed(&[5; 32]).public()];
        let wrong_check = Ed25519Keys { namespace: Namespace::PUBLIC, keys: &wrong_keys, ledger: &wrong_ledger };
        let mut refused = Reader::new_in(Namespace::PUBLIC, &wrong_check, Limits::PUBLISHED, alloc);
        fetch(&mut refused, &mut Publication(&objects), &mut || 0, &[snapshot], alloc)
            .must("read publication with a mismatched trust key");
        assert!(refused.found(0).is_none());
        assert!(matches!(
            refused.answer(0),
            blaze_remote::read::Answer::Unfetched(blaze_remote::read::Unfetched::Refused(
                blaze_remote::read::Refused::Signature { .. },
            )),
        ));

        let ledger = blaze_remote::trust::Ledger::new(alloc);
        let keys = [signer.public()];
        let check = Ed25519Keys { namespace: Namespace::PUBLIC, keys: &keys, ledger: &ledger };
        let mut reader = Reader::new_in(Namespace::PUBLIC, &check, Limits::PUBLISHED, alloc);
        fetch(&mut reader, &mut Publication(&objects), &mut || 0, &[snapshot], alloc)
            .must("fetch signed fleet publication");
        assert!(matches!(load_opt_cas(&target, ptr, isa).must("cold lookup"), OptLookup::Miss));
        assert!(crate::pgo_store::load_pgo(&target, &program).must("cold PGO").is_none());

        let mut stats = FleetJumpStartStats::default();
        let mut warmed = blaze_run::guarded::GuardedVec::new_in(alloc);
        hydrate_fleet_pgo(
            &target, program, isa, reader.found(0).must("verified publication"), alloc, &mut stats, &mut warmed,
        ).must("hydrate fleet publication");
        let mut used_keys = Covariant::new(CapVec::new(), alloc);
        assert!(matches!(load_opt_cas_for_machine_with_deps(
            &target, [2; 32], [3; 32], isa, 1, producer, |_| Some([7; 32]), None, &mut used_keys, alloc,
        ).must("changed inline callee"), OptLookup::RejectedDependency));
        let OptLookup::Hit((used_ptr, used_rec, used)) = load_opt_cas_for_machine_with_deps(
            &target, [2; 32], [3; 32], isa, 1, producer, |_| Some([6; 32]), None, &mut used_keys, alloc,
        ).must("first lookup") else {
            panic!("expected Tier-1 hit");
        };
        assert_eq!(used.bytes(), code.as_slice());
        assert_eq!(read_preverified(used).must("relocatable Tier-1 record").relocs(), 1);
        stats.count_used(&warmed, &[(used_ptr, CasKey(ContentId([0xff; 32])))], &used_keys, alloc);
        assert_eq!(stats.jump_start_hits, 0, "the pointer alone does not identify hydrated code");
        stats.count_used(&warmed, &[(used_ptr, used_rec)], &[(used_ptr, used_rec)], alloc);
        assert_eq!(stats.jump_start_hits, 1);
        assert_eq!(stats.pgo_hits, 1);
        assert_eq!(warmed.len(), 2);
        assert!(warmed.contains(&FleetBinding { ptr, rec: used_rec, manifest: false }));
        warmed.clear();
        hydrate_fleet_pgo(
            &target, program, isa, reader.found(0).must("verified publication"), alloc, &mut stats, &mut warmed,
        ).must("repeat fleet hydration");
        assert!(warmed.is_empty(), "a fleet hit must not advance the opt scan epoch");
        assert_eq!(stats.code_record_hits, 1);
        let (imported_key, imported) = crate::pgo_store::load_pgo_record(&target, &program)
            .must("warm PGO").must("profile");
        assert_eq!(imported_key, profile);
        assert_eq!(WitnessSpecializationPlanner::new(Some(&imported), 800, 1, alloc).selected(), &[context]);
    }

    #[test]
    fn fleet_pgo_rejects_tampered_payloads_before_persisting_any_record() {
        let alloc = blaze_own::testing::heap().alloc();
        let store = |seed| {
            sim_store(seed, seed, &StoreSettings::default(), alloc).must("open fleet store")
        };
        let source = store(315);
        let target = store(316);
        let program = CasKey(ContentId([1; 32]));
        let (_, profile) = crate::pgo_store::record_jit_pgo_call_counts(
            &source, &program, &[([3; 32], 12)], &[], alloc,
        ).must("write profile").must("profile produced");
        let pgo = source.get(&profile).must("read profile").must("profile exists").bytes;
        let ptr = CasKey(ContentId([4; 32]));
        let code = fleet_test_code_record(alloc);
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let code_address = CasKey(ContentId::of(OPT_CODE_REC_DOMAIN, code.as_slice()));
        let mut snapshot = GuardedVec::new_in(alloc);
        snapshot.extend_from_slice(b"BZFLPG02");
        snapshot.extend_from_slice(&u32::try_from(pgo.len()).must("PGO length fits u32").to_le_bytes());
        snapshot.extend_from_slice(&1u32.to_le_bytes());
        snapshot.extend_from_slice(&profile.0.0);
        snapshot.extend_from_slice(pgo);
        snapshot.extend_from_slice(&ptr.0.0);
        snapshot.extend_from_slice(&code_address.0.0);
        snapshot.extend_from_slice(&u32::try_from(code.len()).must("code length fits u32").to_le_bytes());
        snapshot.extend_from_slice(code.as_slice());

        let mut stats = FleetJumpStartStats::default();
        let mut warmed = blaze_run::guarded::GuardedVec::new_in(alloc);
        for (byte, error) in [
            (48 + pgo.len() + 68, "fleet Tier-1 record failed verification"),
            (48, "fleet BPG3 record failed verification"),
        ] {
            snapshot[byte] ^= 1;
            assert_eq!(
                hydrate_fleet_pgo(&target, program, isa, &snapshot, alloc, &mut stats, &mut warmed),
                Err(error),
            );
            assert!(target.tag_of(&program).must("read profile pointer").is_none());
            assert!(target.tag_of(&ptr).must("read code pointer").is_none());
            assert!(target.get(&profile).must("read profile payload").is_none());
            assert!(target.get(&code_address).must("read code payload").is_none());
            snapshot[byte] ^= 1;
        }
        assert!(warmed.is_empty());
        assert_eq!(stats.rejected_untrusted, 2);
    }

    /// Verifies `load_pgo_weights_in` treats absent profiles cleanly as `Ok(None)`, decodes
    /// valid `BPG1` records, and surfaces corrupt `BPG1` records as `Err(OwnError::Pgo(Decode(_)))`
    /// instead of silently swallowing them (Rule 3).
    #[test]
    fn load_pgo_weights_refuses_corrupt_bpg1_and_accepts_absent_or_valid() {
        let alloc = blaze_own::testing::heap().alloc();
        let lent = sim_store(313, 3, &StoreSettings::default(), alloc).must("open store");

        let shape = ContentId::of("own_process pgo load test", b"shape");
        let ptr = crate::pgo_store::pgo_ptr_key(shape);

        // Absent key and absent CAS profile both yield Ok(None).
        assert!(load_pgo_weights_in(&lent, None, alloc).must("no key").is_none());
        assert!(load_pgo_weights_in(&lent, Some(&ptr), alloc).must("absent profile").is_none());

        // Valid BPG1 profile loads cleanly.
        let hot = [0x44; 32];
        let cold = [0x55; 32];
        let _ = crate::pgo_store::record_jit_pgo_call_counts(&lent, &ptr, &[(cold, 12)], &[hot], alloc)
            .must("record valid BPG1");
        let loaded = load_pgo_weights_in(&lent, Some(&ptr), alloc)
            .must("valid BPG1")
            .must("weights present");
        assert_eq!(loaded.get(&hot).copied(), Some(crate::pgo_store::JIT_HOT_BODY_WEIGHT));
        assert!(loaded.get(&cold).copied().unwrap_or(0) >= crate::pgo_store::PGO_WARMUP_MIN_WEIGHT);

        // Corrupt BPG1 payload in CAS must surface `Err(OwnError::Pgo(PgoStoreError::Decode(_)))`.
        let corrupt_bytes = b"CORRUPT_BPG1_PAYLOAD";
        let corrupt_rec = CasKey(ContentId::of("test corrupt bpg1", corrupt_bytes));
        let tag = ReservedTag::Drive.tag();
        lent.put(&corrupt_rec, Namespace::LOCAL, tag, corrupt_bytes).must("put corrupt");
        lent.point(tag, &ptr, &corrupt_rec).must("point corrupt");
        match load_pgo_weights_in(&lent, Some(&ptr), alloc) {
            Err(OwnError::Pgo(crate::pgo_store::PgoStoreError::Decode(_))) => {}
            Ok(_) => panic!("corrupt BPG1 must return Err(OwnError::Pgo(Decode)), got Ok"),
            Err(other) => panic!("corrupt BPG1 must return OwnError::Pgo(Decode), got {other:?}"),
        }
    }

    /// DST over `drive_tiered_with_live` with 18-core `JitConfig::for_cores`:
    /// - Child sends ONLY `Up::Need(M_MAIN)` (ZERO `Up::Need` traps for `M_HOT` / `M_WARM`, ZERO
    ///   `TierUpUp::Request` frames).
    /// - Speculatively compiled `M_HOT` and `M_WARM` push unsolicited `Down::Publish` frames via
    ///   `JitEffect::FinishSpeculative` -> `Needs::publish_unsolicited`.
    /// - `M_HOT` (`weight >= PGO_OPT_PROMOTE_THRESHOLD`) immediately chains proactive Tier-1
    ///   opt promotion (`RequestTierUp { proactive: true }`) and delivers `TierUpDown::Ready`,
    ///   while `M_WARM` (`weight < threshold`) stays at Tier-0.
    #[test]
    fn drive_tiered_finish_speculative_pushes_unsolicited_slots_and_chains_proactive_opt() {
        const M_MAIN: u128 = 0x6001;
        const M_HOT: u128 = 0x6002;
        const M_WARM: u128 = 0x6003;
        const FACT: [u8; 32] = [0xcc; 32];
        const DIGEST: [u8; 32] = [0xdd; 32];

        struct PushForm;
        impl Form for PushForm {
            fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
                if sim_item(entry)? == M_MAIN {
                    out.push(ItemKey(M_HOT), &name_of(M_HOT));
                    out.push(ItemKey(M_WARM), &name_of(M_WARM));
                }
                Ok(())
            }
        }
        static PUSH_FORM: PushForm = PushForm;

        let jit_config = JitConfig::for_cores(18, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
        assert_eq!(jit_config.compile_workers, 17);
        assert_eq!(jit_config.tier_up_workers, 3);
        assert!(jit_config.max_speculative_queued > 16, "18-core config must scale speculative queue past 16");

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let target = SimTarget::new(b"finish-spec-push-dst");

        let leaf_encoded = test_leaf_blzlir(alloc);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let leaf_blzlir: &[u8] = tier_arena.local().alloc_slice_copy(leaf_encoded.as_slice());

        let m_main = encode_need(sym_of(M_MAIN), 1, 1);
        let ms = Duration::from_millis;

        // Child asks ONLY for M_MAIN; receives 5 frames total:
        // 1. Declare [MAIN, HOT, WARM]
        // 2. Publish MAIN
        // 3-4. Unsolicited Publish HOT + unsolicited Publish WARM (0 Up::Need traps!)
        // 5. Chained proactive TierUpDown::Ready for M_HOT (0 TierUpUp::Request frames!)
        let acts = [
            Act::Send { after: ms(1), message: &m_main },
            Act::Await { answers: 5 },
            Act::Exit { after: ms(1), status: 0 },
        ];

        for seed in 0..8u64 {
            let io = Io::simulated(SimWorld::new(seed + 400, Limits::USUAL));
            let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
            let fs = io.need_fs().must("fs");
            let root_dir = fs.root();
            let lent = sim_store(seed + 500, seed + 10, &StoreSettings::default(), alloc).must("open store");

            let mut code_store = MemoryStore::new_in(alloc);
            let sim_front = SimFront::new(&[M_MAIN], &PUSH_FORM, FACT, DIGEST);
            let mut lazy = target.pooled(
                sim_front, &lent,
                RecordsDir { cx: &cx, dir: &root_dir }, &mut code_store, alloc,
            );

            let mut needs = Needs::new(alloc);
            let mut sim_io = SimIo::new(alloc);

            let mut pool = SimPool::new(alloc, seed, target.machine, tier_arena.local(), leaf_blzlir, SimWork::Speculative(M_HOT));
            let mut child = SimChild::new(&acts, seed, ProcId(200));
            let (ran, promoted_hot, promoted_warm) = sim_io.drive(
                &mut child, &mut needs, &mut lazy, jit_config, &mut pool, shared, alloc,
                &[(sym_of(M_MAIN), 100), (sym_of(M_HOT), crate::pgo_store::JIT_HOT_BODY_WEIGHT), (sym_of(M_WARM), 100)],
                |result, tier_table| {
                    let ran = result.unwrap_or_else(|e| panic!("seed {seed} failed: {e:?}"));
                    let promoted_hot = tier_table.promoted_of(&sym_of(M_HOT)).is_some();
                    let promoted_warm = tier_table.promoted_of(&sym_of(M_WARM)).is_some();
                    (ran, promoted_hot, promoted_warm)
                },
            );

            assert_eq!(ran.status, 0, "seed {seed}: clean exit");
            assert_eq!(child.answers(), 5, "seed {seed}: Declare + Publish(MAIN) + 2 unsolicited Publish + proactive TierUpDown::Ready");
            for sym in [sym_of(M_MAIN), sym_of(M_HOT), sym_of(M_WARM)] {
                assert_eq!(pool.compile_counts.get(&sym).copied().unwrap_or(0), 1, "seed {seed}: singleflight compile");
                assert!(needs.symbol_slot_key(&sym).is_some(), "seed {seed}: slot/key bound for {:02x?}", &sym[..4]);
            }
            assert!(needs.is_executed(&sym_of(M_MAIN)), "seed {seed}: demanded M_MAIN must be recorded as executed");
            assert!(!needs.is_executed(&sym_of(M_HOT)), "seed {seed}: unsolicited M_HOT must NOT pollute executed/start_list");
            assert!(!needs.is_executed(&sym_of(M_WARM)), "seed {seed}: unsolicited M_WARM must NOT pollute executed/start_list");
            assert_eq!(needs.first().len(), 1, "seed {seed}: start_list must contain only demanded M_MAIN, not speculative publishes");
            assert!(promoted_hot, "seed {seed}: M_HOT must chain proactive opt promotion");
            assert!(!promoted_warm, "seed {seed}: M_WARM below threshold must stay Tier-0");
            assert_eq!(pool.tier_up_dispatches, 1, "seed {seed}: exactly M_HOT dispatched to Tier-1");
        }
    }

    #[test]
    fn drive_tiered_seeds_four_hops_from_main_including_cache_hits() {
        use crate::run_parent::{COLD_DEPTH2_MAX_TEXT_BYTES, COLD_SPEC_MAX_TEXT_BYTES};

        const C_MAIN: u128 = 0x7100;
        const C_D1_BASE: u128 = 0x7200; // Keep the wide sibling range disjoint from descendants.
        const C_D1_COUNT: u32 = 61;
        const C_GIANT: u128 = 0x7120; // larger than the old size gate
        const C_CACHED: u128 = 0x7130; // pre-cached in HomeCodeStore
        const C_BEHIND_0: u128 = 0x7131; // uncached callee behind C_CACHED
        const C_BEHIND_1: u128 = 0x7132; // uncached callee behind C_CACHED
        const C_D2_0: u128 = 0x7140; // small depth-2 callee of C_D1_BASE
        const C_D2_1: u128 = 0x7141; // small depth-2 callee of C_D1_BASE
        const C_D2_BIG: u128 = 0x7142; // oversized depth-2 callee
        const C_COLD: u128 = 0x7160;
        const C_ERROR: u128 = 0x7170;
        const C_D4: u128 = 0x7151;
        const C_D5: u128 = 0x7152;
        const C_D3: u128 = 0x7150; // reached without a trap on C_D2_0
        const FACT: [u8; 32] = [0xaa; 32];
        const DIGEST: [u8; 32] = [0xbb; 32];

        struct ColdForm;
        impl Form for ColdForm {
            fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
                let parent = sim_item(entry)?;
                if matches!(parent, C_MAIN | C_D1_BASE | C_D2_0 | C_D3 | C_CACHED) {
                    for id in C_COLD..C_COLD + 3 {
                        out.push(ItemKey(id), &name_of(id));
                    }
                }
                match parent {
                    C_MAIN => {
                        for i in 0..C_D1_COUNT {
                            let id = C_D1_BASE + u128::from(i);
                            out.push(ItemKey(id), &name_of(id));
                        }
                        out.push(ItemKey(C_GIANT), &name_of(C_GIANT));
                        out.push(ItemKey(C_CACHED), &name_of(C_CACHED));
                    }
                    C_CACHED => {
                        out.push(ItemKey(C_BEHIND_0), &name_of(C_BEHIND_0));
                        out.push(ItemKey(C_BEHIND_1), &name_of(C_BEHIND_1));
                    }
                    C_D1_BASE => {
                        out.push(ItemKey(C_D2_BIG), &name_of(C_D2_BIG));
                        out.push(ItemKey(C_D2_0), &name_of(C_D2_0));
                        out.push(ItemKey(C_D2_1), &name_of(C_D2_1));
                    }
                    C_D3 => {
                        out.push(ItemKey(C_ERROR), &name_of(C_ERROR));
                        out.push(ItemKey(C_D4), &name_of(C_D4));
                    }
                    C_D4 => out.push(ItemKey(C_D5), &name_of(C_D5)),
                    C_D2_0 => {
                        out.push(ItemKey(C_D3), &name_of(C_D3));
                    }
                    _ => {}
                }
                Ok(())
            }
        }
        static COLD_FORM: ColdForm = ColdForm;

        fn sim_front() -> SimFront {
            let mut front = SimFront::new(&[C_MAIN], &COLD_FORM, FACT, DIGEST)
                .with_key(|item| Some(ContentId::of("cold wavefront dst", &item.0.to_le_bytes())));
            front.text_bytes = |item| match item.0 {
                C_D1_BASE => Some(12_000), // > 4 KiB old cap, <= 32 KiB depth-1 cap
                C_GIANT => Some(COLD_SPEC_MAX_TEXT_BYTES + 1024),
                C_D2_BIG => Some(COLD_DEPTH2_MAX_TEXT_BYTES + 1024),
                _ => Some(256),
            };
            front
        }

        struct ColdPool<'a> {
            front: blaze_ladder::front2::program::lazy::SharedLazyFrontHandle,
            seed: u64,
            refuse_main: bool,
            shared: SharedAlloc<'static>,
            in_flight: Covariant<'a, CapVec<(JitWorkerId, run_parent::PooledJob, u8)>>,
            compile_counts: ByHash<[u8; 32], usize, Alloc<'a>>,
            peak_in_flight: usize,
        }

        impl<'r, 'a, 'm, 't, StoreD: Driver> TieredPool<'r, 'a, 'm, 't, SimFront, StoreD> for ColdPool<'a> {
            fn shared_front(&self) -> Option<&blaze_ladder::front2::program::lazy::SharedLazyFrontHandle> {
                Some(&self.front)
            }
            fn serve_procs(&mut self) -> Result<(), LoopError> { Ok(()) }
            fn dispatch_compile(
                &mut self,
                worker: JitWorkerId,
                job: run_parent::PooledJob,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<(), LoopError> {
                *self.compile_counts.entry(job.symbol).or_insert(0) += 1;
                let delay = u8::try_from(((self.seed.wrapping_mul(13) ^ u64::from(job.symbol[0]) ^ u64::from(worker.0)) % 3) + 2).must("delay is 2..=4");
                with alloc = self.in_flight.get().1 { self.in_flight.push((worker, job, delay)); }
                if self.in_flight.len() > self.peak_in_flight {
                    self.peak_in_flight = self.in_flight.len();
                }
                Ok(())
            }
            fn try_recv_compile(&mut self) -> Result<Option<CompileDone>, LoopError> {
                for i in 0..self.in_flight.len() {
                    if self.in_flight[i].2 > 0 {
                        self.in_flight[i].2 -= 1;
                    }
                    if self.in_flight[i].2 == 0 {
                        let (worker, job, _) = self.in_flight.remove_swap(i);
                        if self.refuse_main && job.order.tabled == ItemKey(C_MAIN) {
                            return Ok(Some(CompileDone {
                                worker,
                                symbol: job.symbol,
                                result: Err(run_parent::CodeRefusal {
                                    at: None, cause: None, instance: None, site: None, whole: true,
                                    walk: run_err_string(format_args!("speculative refusal"), self.shared),
                                }),
                            }));
                        }
                        let entry = make_entry(job.order.tabled.0, self.shared);
                        let wave_calls = (job.order.tabled == ItemKey(C_D3)).then(|| {
                            // C_ERROR is declared for demand but called only in a cold block.
                            Vec::from_slice_in(&[sym_of(C_D4)], self.shared)
                        });
                        return Ok(Some(CompileDone {
                            worker,
                            symbol: job.symbol,
                            result: Ok(CompileResult::Made(CompileMade { entry, wave_calls, lir: None, poly_artifact: None, quotient_hits: 0, make_ns: 50, sizes: None })),
                        }));
                    }
                }
                Ok(None)
            }
            fn dispatch_tier_up(
                &mut self,
                _: TierUpWorkerId,
                _: TierUpDispatch<'t>,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<bool, LoopError> {
                Ok(false)
            }
            fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> { None }
        }

        let jit_config = JitConfig::for_cores(18, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let target = SimTarget::new(b"cold-wavefront-dst");

        let m_main = encode_need(sym_of(C_MAIN), 1, 1);
        let ms = Duration::from_millis;

        // Pre-compute the exact CodeKey of C_CACHED via `body_ids::instance_key` (Rule 30) so we
        // can pre-populate `code_store` (simulating a cached std/core combinator wrapper).
        let seed_ids = sim_front().ids().must("cold body ids");
        let cached_key = blaze_ladder::body_ids::instance_key(
            CodeSymbol(sym_of(C_CACHED)),
            ItemKey(C_CACHED),
            &name_of(C_CACHED),
            &seed_ids,
            &target.builder,
            &target.builder.producer,
            alloc,
        )
        .must("cached_key");
        let cached_entry = make_entry(C_CACHED, shared);

        for seed in 0..=8u64 {
            let io = Io::simulated(SimWorld::new(seed + 700, Limits::USUAL));
            let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
            let fs = io.need_fs().must("fs");
            let root_dir = fs.root();
            let lent = sim_store(seed + 800, seed + 20, &StoreSettings::default(), alloc).must("open store");

            let mut code_store = MemoryStore::new_in(alloc);
            code_store
                .put(blaze_ladder::code_records::CodeClass::Toolchain, cached_key, cached_entry.as_slice())
                .must("seed C_CACHED");

            let mut lazy = target.pooled(
                sim_front(), &lent,
                RecordsDir { cx: &cx, dir: &root_dir }, &mut code_store, alloc,
            );

            let mut needs = Needs::new(alloc);
            let mut sim_io = SimIo::new(alloc);

            use blaze_ladder::front2::program::lazy::SharedLazyFront;
            use blaze_ladder::front_words::{At, FnKind};
            use blaze_lir::func::FnAttrs;
            let front = std::sync::Arc::new_in(SharedLazyFront::new_in(shared), shared);
            for (id, path, attrs) in [
                (C_COLD, "rare", FnAttrs::COLD),
                (C_COLD + 1, "core::panicking::panic_fmt", 0),
                (C_COLD + 2, "core::ptr::drop_in_place", 0),
            ] {
                assert!(front.put_fn_row_facts(
                    ItemKey(id), false, FnKind::Free, blaze_build::Abi::Rust, false, false,
                    FnAttrs(attrs), At { file: 1, place: 1 }, path, "", None, None,
                ));
            }
            let mut pool = ColdPool {
                front,
                seed,
                refuse_main: seed == 8,
                shared,
                in_flight: Covariant::new(CapVec::new(), alloc),
                compile_counts: ByHash::new_in(alloc),
                peak_in_flight: 0,
            };

            lazy.head().must("seed cold walk");
            let roots = ReachableRoots::new(lazy.start().must("start"));
            let mut cached = Covariant::new(CapVec::new(), alloc);
            assert_eq!(lazy.prewarm_pgo_frontier(
                None, &[], Some(&roots), 1,
                shared, &mut sim_io.startup, &mut cached,
            ), 1);
            if pool.refuse_main {
                // Both waiters probe an unknown symbol while the only flight
                // is an unrelated speculation. Its refusal must release both.
                let unknown = sym_of(C_D3);
                sim_io.inbox.extend_from_slice(&encode_need(unknown, 1, 1));
                sim_io.inbox.extend_from_slice(&encode_need(unknown, 2, 2));
                let acts = [Act::Await { answers: 2 }, Act::Exit { after: ms(5), status: 0 }];
                let mut child = SimChild::new(&acts, seed, ProcId(301));
                let ran = sim_io.drive(
                    &mut child, &mut needs, &mut lazy, jit_config, &mut pool, shared, alloc, &[],
                    |result, _| result.must("failed speculation releases blocked probes"),
                );
                assert_eq!(ran.served, 2);
                assert!(needs.is_settled(&WireSymbol(unknown)));
                assert!(!needs.is_executed(&unknown));
                assert_eq!(lazy.in_flight_len(), 0);
                continue;
            }
            // Even seeds send no Need at all. Ten publishes beyond the
            // siblings, plus six slot declarations through the depth-4 row.
            let advance_wave = seed % 2 == 1;
            if advance_wave {
                sim_io.inbox.extend_from_slice(&m_main);
            }
            // This row only appears after main completes. Ordinary wave
            // expansion excludes it by its cold attribute on every seed.
            let replay_cold = seed == 2;
            if replay_cold {
                needs.replay = Some(run_parent::DemandReplay::new(&[sym_of(C_COLD)], alloc));
            }
            let first_wave = C_D1_COUNT + 16 + u32::from(replay_cold);
            let stop = [Act::Await { answers: first_wave }, Act::Exit { after: ms(5), status: 0 }];
            let next = encode_need(sym_of(C_D2_0), 1, 2);
            let wrapper = encode_need(sym_of(C_CACHED), 1, 3);
            let advance = [
                Act::Await { answers: first_wave },
                Act::Send { after: ms(1), message: &next },
                Act::Send { after: ms(1), message: &wrapper },
                Act::Await { answers: first_wave + 3 },
                Act::Exit { after: ms(5), status: 0 },
            ];
            let acts = if advance_wave { advance.as_slice() } else { stop.as_slice() };
            let mut child = SimChild::new(acts, seed, ProcId(300));
            let ran = sim_io.drive(
                &mut child, &mut needs, &mut lazy, jit_config, &mut pool, shared, alloc,
                &[],
                |result, _| result.unwrap_or_else(|e| panic!("seed {seed} failed: {e:?}")),
            );

            assert_eq!(ran.status, 0, "seed {seed}: clean exit");
            assert!(
                pool.peak_in_flight >= 8,
                "seed {seed}: eight independent clusters must reach eight workers (peak_in_flight={})",
                pool.peak_in_flight
            );
            // The cached wrapper publishes without a worker and seeds its own children.
            assert!(needs.symbol_slot_key(&sym_of(C_CACHED)).is_some(), "seed {seed}: C_CACHED published unsolicited");
            assert_eq!(pool.compile_counts.get(&sym_of(C_CACHED)).copied().unwrap_or(0), 0, "seed {seed}: C_CACHED must hit HomeCodeStore");
            for id in [C_MAIN, C_D1_BASE, C_D1_BASE + 1, C_D1_BASE + 5, C_GIANT] {
                assert_eq!(
                    pool.compile_counts.get(&sym_of(id)).copied().unwrap_or(0),
                    1,
                    "seed {seed}: expected singleflight compile for {id:#x}"
                );
            }
            for id in [C_BEHIND_0, C_BEHIND_1, C_D2_0, C_D2_1, C_D2_BIG, C_D3, C_D4] {
                assert_eq!(pool.compile_counts.get(&sym_of(id)).copied(), Some(1), "seed {seed}: {id:#x}");
            }
            assert_eq!(pool.compile_counts.get(&sym_of(C_COLD)).copied(), replay_cold.then_some(1));
            assert!(!needs.is_executed(&sym_of(C_COLD)));
            for id in [C_COLD + 1, C_COLD + 2, C_ERROR] {
                assert_eq!(pool.compile_counts.get(&sym_of(id)), None, "seed {seed}: cold {id:#x}");
            }
            assert_eq!(pool.compile_counts.get(&sym_of(C_D5)).copied(), advance_wave.then_some(1));
            assert_eq!(needs.first().len(), if advance_wave { 3 } else { 0 });
            assert_eq!(needs.is_executed(&sym_of(C_MAIN)), advance_wave);
            assert!(!needs.is_executed(&sym_of(C_D1_BASE)));
            assert_eq!(needs.is_executed(&sym_of(C_CACHED)), advance_wave);
            assert_eq!(needs.is_executed(&sym_of(C_D2_0)), advance_wave);
        }
    }

    /// Regression test: when an opt `CodeRecord` in CAS is byte-identical to the `-O0` `CodeRecord`
    /// already published in `needs` (same `RecordId`), neither startup proactive PGO promotion nor
    /// a runtime `TierUpUp::Request` may re-trigger `promoted_opt` or send `TierUpDown::Ready`
    /// (preventing repeated post-exit `BZEX01` rebuilds on warm runs).
    #[test]
    fn byte_identical_opt_record_skips_repromotion_and_emits_skip() {
        struct NoopPool {
            tier_up_dispatches: usize,
        }
        impl<'r, 'a, 'm, 't, StoreD: Driver> TieredPool<'r, 'a, 'm, 't, SimFront, StoreD> for NoopPool
        where
            'm: 't,
        {
            fn serve_procs(&mut self) -> Result<(), LoopError> {
                Ok(())
            }
            fn dispatch_compile(
                &mut self,
                _: JitWorkerId,
                _: run_parent::PooledJob,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<(), LoopError> {
                panic!("no Tier-0 compiles expected on warm byte-identical opt hit");
            }
            fn try_recv_compile(&mut self) -> Result<Option<CompileDone>, LoopError> {
                Ok(None)
            }
            fn dispatch_tier_up(
                &mut self,
                _: TierUpWorkerId,
                _: TierUpDispatch<'t>,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<bool, LoopError> {
                self.tier_up_dispatches += 1;
                Ok(true)
            }
            fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> {
                None
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let target = SimTarget::new(b"opt-identical-test");

        let io = Io::simulated(SimWorld::new(901, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
        let fs = io.need_fs().must("fs");
        let root_dir = fs.root();
        let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
        let lent = sim_store(902, 1, &settings, alloc).must("open store");

        // Compile a real 0-position opt `CodeRecord` and use the exact same bytes for both the
        // published `-O0` slot record and the cached opt CAS record.
        let leaf_encoded = test_leaf_blzlir(alloc);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let mut wf = Frame::new(bstd::mem::Tag::Other).must("worker frame");
        let (rec_hash, rec_bytes) = compile_blzlir_to_opt_in(
            leaf_encoded.as_slice(),
            target.machine,
            &mut wf,
            &tier_arena.local(),
        )
        .must("compile test leaf CodeRecord");
        let rec_id = RecordId(rec_hash);

        let sym = blaze_blake3::hash(b"byte-identical-opt-fn");
        let base_key = [0x77u8; 32];

        // Seed opt CAS with the EXACT same bytes as the published `-O0` record.
        let opt_ptr = opt_ptr_key(sym, base_key, target.isa, target.machine.features, target.producer_bytes);
        let (_, wrote) = save_opt_cas(&lent, opt_ptr, rec_bytes).must("save opt cas");
        let shape = Some(ContentId([0x28; 32]));
        let mut walked = std::vec::Vec::new_in(*lent.alloc());
        let seeded = finish_sota_scan_epoch(&lent, shape, SotaScanEpoch::INITIAL, wrote, &mut walked).must("seed epoch");
        assert_eq!(seeded.0, 2);
        walked.clear();

        // Pre-populate `needs` with `sym` already published at `rec_id` (simulating BZEX01 load
        // where `record_loaded_opt_symbols` skipped `sym` because `entry.record_id == o0_rec`).
        let row = start_list::Row {
            symbol: WireSymbol(sym),
            key: CodeKey(ContentId(base_key)),
            record: rec_id,
        };
        let mut needs = placed_needs([0x55; 32], &[row], alloc);
        assert_eq!(needs.published_record(&sym), Some(rec_id));

        let mut code_store = MemoryStore::new_in(alloc);
        let mut lazy = target.pooled(
            SimFront::empty(sym, &EmptyForm), &lent,
            RecordsDir { cx: &cx, dir: &root_dir }, &mut code_store, alloc,
        );

        // Child also sends a runtime `TierUpUp::Request` for `sym` and expects exactly 1 reply
        // (`TierUpDown::Skip`, with ZERO unsolicited proactive `TierUpDown::Ready` frames!).
        let tu_req = encode_tier_up(Slot(0), sym, 1, alloc);
        let ms = Duration::from_millis;
        let acts = [
            Act::Send { after: ms(1), message: tu_req.as_slice() },
            Act::Await { answers: 1 },
            Act::Exit { after: ms(1), status: 0 },
        ];
        let mut child = SimChild::new(&acts, 1, ProcId(300));
        let mut sim_io = SimIo::new(alloc);
        let mut pool = NoopPool { tier_up_dispatches: 0 };

        let (ran, promoted_empty) = sim_io.drive(
            &mut child, &mut needs, &mut lazy, JitConfig::new(2, 2, DEMAND_BOUND), &mut pool, shared, alloc,
            &[(sym, crate::pgo_store::JIT_HOT_BODY_WEIGHT)],
            |result, tier_table| {
                let ran = result.must("drive_tiered_with_live byte-identical opt run");
                let warm = finish_sota_scan_epoch(&lent, shape, seeded, tier_table.wrote_new_opt, &mut walked).must("warm epoch");
                assert_eq!(warm.0, seeded.0, "cached opt hits advanced the scan epoch");
                assert_eq!(load_sota_scan_epoch(&lent, shape).must("reload epoch").0, seeded.0);
                assert_eq!(walked.len(), 2, "a warm root must retain the epoch pair");
                let promoted_empty = tier_table.promoted_len() == 0;
                (ran, promoted_empty)
            },
        );

        assert_eq!(ran.status, 0);
        assert!(
            promoted_empty,
            "byte-identical opt == -O0 CodeRecord must NOT re-trigger promoted_opt"
        );
        assert_eq!(
            child.answers(),
            1,
            "proactive startup must emit 0 Ready frames and runtime Request must emit 1 Skip frame"
        );
        assert_eq!(pool.tier_up_dispatches, 0, "must not recompile byte-identical cached opt symbol");
        let opt_cas_keys = &sim_io.opt;
        assert!(!opt_cas_keys.is_empty(), "opt CAS record must still be collected for GC rooting");
    }

    #[test]
    fn verified_promotion_requires_every_inlined_callee_slot() {
        let alloc = blaze_own::testing::heap().alloc();
        let io = Io::simulated(SimWorld::new(157, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
        let fs = io.need_fs().must("fs");
        let root_dir = fs.root();
        let lent = sim_store(158, 42, &StoreSettings::default(), alloc).must("store");
        let mut store = MemoryStore::new_in(alloc);
        let caller = sym_of(1);
        let callee = sym_of(2);
        let mut lazy = SimTarget::new(b"inline slots").pooled(
            SimFront::empty(caller, &EmptyForm), &lent,
            RecordsDir { cx: &cx, dir: &root_dir }, &mut store, alloc,
        );
        let rows = [caller, callee].map(|sym| start_list::Row {
            symbol: WireSymbol(sym), key: CodeKey(ContentId(sym)), record: RecordId(sym),
        });
        let needs = placed_needs([3; 32], &rows, alloc);
        let bytes = fleet_test_code_record(alloc);
        let record_id = blaze_blake3::hash(&bytes);
        let code_bytes = read_record(&bytes).must("code").verified_bytes();
        let mut values = Covariant::new(CapVec::new(), alloc);
        let mut inlined = Covariant::new(CapVec::new(), alloc);
        let prom = PromotedOpt { record_id, code_bytes, inlined_callees: &[callee, callee] };
        let ready = VerifiedPromotion::resolve(caller, prom, &mut lazy, &needs, &mut values, &mut inlined)
            .must("resolve").must("declared callee");
        assert_eq!(ready.inlined, &[Slot(1)]);
        with alloc = alloc { values.push(42); }
        let missing = PromotedOpt { record_id, code_bytes, inlined_callees: &[callee, sym_of(3)] };
        assert!(VerifiedPromotion::resolve(caller, missing, &mut lazy, &needs, &mut values, &mut inlined)
            .must("resolve").is_none());
        assert!(values.is_empty());
        assert!(inlined.is_empty());
    }

    #[test]
    fn symbol_tier_flags_reject_unknown_bits() {
        use super::SymbolTierFlags as Flags;

        assert_eq!(Flags::ALL.bits(), 0b1111);
        for bits in 0..=u8::MAX {
            let mut flags = Flags::from_bits_truncate(bits);
            assert_eq!(flags.bits(), bits & 0b1111);
            assert_eq!(Flags::from_bits(bits), (bits <= 0b1111).then_some(flags));
            flags &= Flags::LOADED_OPT | Flags::HAS_PROMOTED;
            assert_eq!(flags.bits(), bits & 0b1001);
        }
    }

    /// Zero-leak proof (`Counting::assert_empty`) for the zero-stored-allocator `SymbolTierTable`
    /// (branded map, packed columns and sparse promotions), exercising all
    /// six collapsed roles (`pgo_weight`, `loaded_opt`, `loaded_no_tierup`, `newly_no_tierup`,
    /// `promoted_opt`, `observed_heat`) across growth/rehash cycles.
    #[test]
    fn symbol_tier_table_zero_leak_on_counting() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let a = fleet_test_code_record(blaze_own::testing::heap().alloc());
        let b = fleet_test_code_record(blaze_own::testing::heap().alloc());
        let code_a = read_record(&a).must("code A").verified_bytes();
        let code_b = read_record(&b).must("code B").verified_bytes();
        let erased = blaze_own::Erased::new(&counting);
        BrandedAlloc::scope(erased.handle(), |alloc| {
            let mut table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                t.drop_with(alloc);
            });
            assert!(!table.has_pgo_weights());
            assert_eq!(table.promoted_len(), 0);

            for i in 0..128u32 {
                let sym = blaze_blake3::hash(&i.to_le_bytes());
                table.set_pgo_weight(alloc, sym, u64::from(i) * 10);
                table.bind_opt(alloc, CasKey(ContentId(sym)), CasKey(ContentId([1; 32])));
                if i % 3 == 0 {
                    table.mark_loaded_opt(alloc, sym);
                }
                if i % 5 == 0 {
                    table.mark_loaded_no_tierup(alloc, sym);
                }
                if i % 7 == 0 || i % 11 == 0 {
                    table.mark_newly_no_tierup(alloc, sym);
                }
                if i % 4 == 0 {
                    table.record_heat(alloc, sym, i + 1);
                    table.record_heat(alloc, sym, i + 3);
                }
                if i % 6 == 0 {
                    table.record_promoted(
                        alloc,
                        sym,
                        [u8::try_from(i).must("symbol index below 128"); 32],
                        if i % 12 == 0 { code_a } else { code_b },
                        &[[u8::try_from(i).must("symbol index below 128"); 32], sym],
                    );
                }
            }

            assert!(table.has_pgo_weights());
            assert_eq!(table.opt_bindings.len(), 128);
            let sym0 = blaze_blake3::hash(&0u32.to_le_bytes());
            let sym12 = blaze_blake3::hash(&12u32.to_le_bytes());
            let sym1 = blaze_blake3::hash(&1u32.to_le_bytes());
            table.record_fast_compiled(alloc, sym1);
            table.record_fast_compiled(alloc, sym12);
            assert_eq!(table.active_tier(&sym1), Some(TierName::Fast));
            assert_eq!(table.active_tier(&sym12), Some(TierName::Optimizer));
            assert_eq!(table.active_tier(&sym0), Some(TierName::Optimizer));
            assert_eq!(table.pgo_weight(&sym12), 120);
            assert!(table.should_skip_tier_up(&sym0));
            assert!(!table.should_skip_tier_up(&sym1));
            let stored = table.promoted_of(&sym12).must("stored promotion");
            assert!(core::ptr::eq(stored.code_bytes.bytes(), code_a.bytes()));
            assert_eq!(stored.inlined_callees, &[[12; 32], sym12]);
            assert_eq!(table.observed_heat(&sym12), 15);
            assert!(!table.changed_rows.is_empty());
            assert!(table.is_newly_no_tierup(&blaze_blake3::hash(&7u32.to_le_bytes())));
            assert!(table.promoted_len() > 0);
        });
        counting.assert_empty();
    }

    #[test]
    fn opt_inlined_cas_key_and_bzsi_manifest_invalidate_when_callee_changes() {
        use blaze_tier::record::{Emitted, encode, seal};

        let alloc = blaze_own::testing::heap().alloc();
        let settings = StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() };
        let lent = sim_store(91, 9, &settings, alloc).must("open store");

        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let features = portable_opt_machine(isa).features;
        let sym_caller = [0x11u8; 32];
        let base_caller = [0x22u8; 32];
        let sym_callee = [0x33u8; 32];
        let base_callee_v1 = [0x44u8; 32];
        let base_callee_v2 = [0x45u8; 32];
        let digest_v1 = [0x55u8; 32];
        let digest_v2 = [0x56u8; 32];

        // Rule 21: keys with different inlined callee digests are strictly disjoint from each
        // other AND from the non-inlined `opt_ptr_key`.
        let producer = LtoProducerId::for_tests(b"inlined");
        let k_plain = opt_ptr_key(sym_caller, base_caller, isa, features, producer);
        let k_v1 = opt_ptr_key_with_inlined(sym_caller, base_caller, isa, features, producer, &[(sym_callee, digest_v1)]);
        let k_v2 = opt_ptr_key_with_inlined(sym_caller, base_caller, isa, features, producer, &[(sym_callee, digest_v2)]);
        assert_ne!(k_plain, k_v1);
        assert_ne!(k_v1, k_v2);
        assert_eq!(opt_ptr_key_with_inlined(sym_caller, base_caller, isa, features, producer, &[]), k_plain);

        // Build two distinct valid minimal `CodeRecord` payloads representing v1 and v2.
        let make_rec = |ret_word: u32| -> blaze_ladder::code_records::EncodedRecord<'_> {
            let mut rec = Emitted::new_in(alloc);
            with alloc = alloc { rec.code.extend_from_slice(&ret_word.to_le_bytes()); }
            let mut out = Vec::new_in(alloc);
            encode(&seal(rec).must("seal"), &mut out);
            out
        };
        let code_v1 = make_rec(0xd65f_03c0);
        let code_v2 = make_rec(0xd503_201f);

        let mut rooted = Covariant::new(CapVec::new(), alloc);
        match save_opt_cas_with_inlined(
            &lent,
            sym_caller,
            base_caller,
            isa,
            features,
            producer,
            code_v1.as_slice(),
            &[(sym_callee, digest_v1)],
            |s| (*s == sym_callee).then_some(base_callee_v1),
            &mut rooted,
            alloc,
        ) {
            Ok(wrote) => assert!(wrote),
            Err(err) => panic!("save v1 inlined opt: {err:?}"),
        }
        assert_eq!(rooted.len(), 2, "must root both inlined code record and BZSI manifest");

        // Hit when callee `base_key` still equals `base_callee_v1`.
        let mut load_roots = Covariant::new(CapVec::new(), alloc);
        let hit = match load_opt_cas_for_machine_with_deps(
            &lent,
            sym_caller,
            base_caller,
            isa,
            features,
            producer,
            |s| (*s == sym_callee).then_some(base_callee_v1),
            None,
            &mut load_roots,
            alloc,
        ) {
            Ok(OptLookup::Hit(v)) => v,
            Ok(OptLookup::Miss | OptLookup::Malformed | OptLookup::RejectedDependency) => panic!("must hit when callee unchanged"),
            Err(err) => panic!("load v1: {err:?}"),
        };
        assert_eq!(hit.2.bytes(), code_v1.as_slice());
        // A richer host must check the portable manifest too. In particular it
        // cannot treat portable inlined code as a dependency-free record.
        load_roots.clear();
        let richer = features | ExportLtoMachine::SME;
        let portable = load_opt_cas_for_machine_with_deps(
            &lent, sym_caller, base_caller, isa, richer, producer,
            |s| (*s == sym_callee).then_some(base_callee_v1), None, &mut load_roots, alloc,
        ).must("probe portable inline");
        assert!(matches!(portable,
            OptLookup::Hit((p, r, proof)) if (p, r, proof.bytes()) == (hit.0, hit.1, hit.2.bytes())));
        assert_eq!(load_roots.as_slice(), &rooted[1..]);
        load_roots.clear();
        let stale = load_opt_cas_for_machine_with_deps(
            &lent, sym_caller, base_caller, isa, richer, producer,
            |s| (*s == sym_callee).then_some(base_callee_v2), None, &mut load_roots, alloc,
        ).must("validate portable dependency");
        assert!(matches!(stale, OptLookup::RejectedDependency));
        assert!(load_roots.is_empty());
        let changed = load_opt_cas_for_machine_with_deps(
            &lent, sym_caller, base_caller, isa, features, LtoProducerId::for_tests(b"optimizer v2"),
            |s| (*s == sym_callee).then_some(base_callee_v1), None, &mut load_roots, alloc,
        ).must("probe changed producer");
        assert!(matches!(changed, OptLookup::Miss));
        assert!(load_roots.is_empty());

        // MISS (invalidated!) when callee was edited (`base_callee_v2 != base_callee_v1`).
        let miss = match load_opt_cas_for_machine_with_deps(
            &lent,
            sym_caller,
            base_caller,
            isa,
            features,
            producer,
            |s| (*s == sym_callee).then_some(base_callee_v2),
            None,
            &mut load_roots,
            alloc,
        ) {
            Ok(v) => v,
            Err(err) => panic!("load after edit: {err:?}"),
        };
        assert!(matches!(miss, OptLookup::RejectedDependency), "Rule 21: edited callee MUST invalidate cached inlined opt record");

        // Saving v2 refreshes the manifest and serves `code_v2` for `base_callee_v2`.
        match save_opt_cas_with_inlined(
            &lent,
            sym_caller,
            base_caller,
            isa,
            features,
            producer,
            code_v2.as_slice(),
            &[(sym_callee, digest_v2)],
            |s| (*s == sym_callee).then_some(base_callee_v2),
            &mut rooted,
            alloc,
        ) {
            Ok(wrote) => assert!(wrote),
            Err(err) => panic!("save v2 inlined opt: {err:?}"),
        }
        let hit_v2 = match load_opt_cas_for_machine_with_deps(
            &lent,
            sym_caller,
            base_caller,
            isa,
            features,
            producer,
            |s| (*s == sym_callee).then_some(base_callee_v2),
            None,
            &mut load_roots,
            alloc,
        ) {
            Ok(OptLookup::Hit(v)) => v,
            Ok(OptLookup::Miss | OptLookup::Malformed | OptLookup::RejectedDependency) => panic!("must hit refreshed v2"),
            Err(err) => panic!("load v2: {err:?}"),
        };
        assert_eq!(hit_v2.2.bytes(), code_v2.as_slice());

        // A decodable manifest at the wrong address cannot authorize or root an opt hit.
        let &(deps_ptr, deps_rec) = load_roots.last().must("manifest rooted on hit");
        let manifest = lent.get(&deps_rec).must("read manifest").must("manifest present");
        let wrong_rec = CasKey(ContentId([0xde; 32]));
        let tag = ReservedTag::Code.tag();
        lent.put(&wrong_rec, Namespace::LOCAL, tag, manifest.bytes).must("plant miskeyed manifest");
        lent.point(tag, &deps_ptr, &wrong_rec).must("point at miskeyed manifest");
        load_roots.clear();
        let hit = load_opt_cas_for_machine_with_deps(
            &lent, sym_caller, base_caller, isa, features, producer,
            |s| (*s == sym_callee).then_some(base_callee_v2), None, &mut load_roots, alloc,
        ).must("check manifest digest");
        assert!(matches!(hit, OptLookup::Malformed));
        assert!(load_roots.is_empty());
    }

    #[test]
    fn opt_inlined_deps_previous_magic_is_rejected() {
        let alloc = blaze_own::testing::heap().alloc();
        let dep = OptInlinedDep {
            callee_sym: [0x11u8; 32],
            callee_base_key: [0x22u8; 32],
            callee_lir_digest: [0x33u8; 32],
        };
        let mut cur = encode_opt_inlined_deps_in(&[dep], alloc).must("encode current BZSI");
        assert!(decode_opt_inlined_deps_in(cur.as_slice(), alloc).is_some());

        // Old magic `BZS1` (which collided with wire_segment) MUST be rejected.
        cur[0..4].copy_from_slice(b"BZS1");
        assert!(decode_opt_inlined_deps_in(cur.as_slice(), alloc).is_none());
    }

    /// Regression DST for the 1.3–10 s warm JIT startup/teardown bug (`bfind --version`):
    /// - When a warm `Held::Today` run (`lazy.is_cold() == true`) has PGO-hot symbols in `BPG1`
    ///   that lack both opt CAS and `BLZLIR03` CAS, startup proactive PGO MUST NOT wake the cold
    ///   front end (`lazy.is_cold()` stays `true`), MUST dispatch 0 `LowerAndOptimize` jobs, and
    ///   MUST NOT falsely mark those symbols `no_tierup`.
    /// - A sibling PGO-hot symbol WITH `BLZLIR03` in CAS still promotes proactively via
    ///   `FromCachedLir` while keeping `lazy.is_cold() == true`.
    /// - When the child actually executes the uncached symbol hotly and sends `TierUpUp::Request`,
    ///   `TierUpLoweringPolicy::AllowFrontendLower` engages and promotes it on demand.
    #[test]
    fn drive_tiered_warm_proactive_pgo_keeps_cold_front_and_promotes_on_runtime_request() {
        const M_CACHED: u128 = 0x8101;
        const M_UNCACHED: u128 = 0x8102;
        const FACT: [u8; 32] = [0xee; 32];
        const DIGEST: [u8; 32] = [0xff; 32];

        struct WarmPool<'a, 't> {
            lowering: TierUpLoweringPolicy,
            machine: ExportLtoMachine,
            tier_local: blaze_mem::ArenaLocal<'t>,
            leaf_blzlir: &'t [u8],
            in_flight_tier_ups: Covariant<'a, CapVec<(TierUpWorkerId, TierUpDispatch<'t>)>>,
            cached_dispatches: usize,
            lower_dispatches: usize,
        }
        impl<'r, 'a, 'm, 't, StoreD: Driver> TieredPool<'r, 'a, 'm, 't, SimFront, StoreD>
            for WarmPool<'a, 't>
        {
            fn runtime_lowering(&self) -> TierUpLoweringPolicy {
                self.lowering
            }
            fn serve_procs(&mut self) -> Result<(), LoopError> {
                Ok(())
            }
            fn dispatch_compile(
                &mut self,
                _: JitWorkerId,
                _: run_parent::PooledJob,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<(), LoopError> {
                panic!("warm run must dispatch 0 Tier-0 compiles");
            }
            fn try_recv_compile(&mut self) -> Result<Option<CompileDone>, LoopError> {
                Ok(None)
            }
            fn dispatch_tier_up(
                &mut self,
                worker: TierUpWorkerId,
                job: TierUpDispatch<'t>,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<bool, LoopError> {
                match &job {
                    TierUpDispatch::FromCachedLir { .. } => self.cached_dispatches += 1,
                    TierUpDispatch::LowerAndOptimize { .. } => self.lower_dispatches += 1,
                }
                with alloc = self.in_flight_tier_ups.get().1 { self.in_flight_tier_ups.push((worker, job)); }
                Ok(true)
            }
            fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> {
                let leaf = self.leaf_blzlir;
                finish_tier_up(&mut self.in_flight_tier_ups, self.machine, &self.tier_local, |_| Some(leaf))
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let target = SimTarget::new(b"warm-proactive-cold-front");
        let leaf_encoded = test_leaf_blzlir(alloc);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let leaf_blzlir: &[u8] = tier_arena.local().alloc_slice_copy(leaf_encoded.as_slice());

        let io = Io::simulated(SimWorld::new(920, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
        let fs = io.need_fs().must("fs");
        let root_dir = fs.root();
        let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
        let lent = sim_store(921, 42, &settings, alloc).must("open store");
        let mut code_store = MemoryStore::new_in(alloc);
        let mut lazy = target.pooled(
            SimFront::new(&[M_CACHED, M_UNCACHED], &EmptyForm, FACT, DIGEST), &lent,
            RecordsDir { cx: &cx, dir: &root_dir }, &mut code_store, alloc,
        );

        // Pre-place BOTH hot PGO symbols, but seed `BLZLIR03` ONLY for `M_CACHED`.
        let cached_sym = sym_of(M_CACHED);
        let uncached_sym = sym_of(M_UNCACHED);
        let cached_base = [0x51u8; 32];
        let uncached_base = [0x52u8; 32];
        let mut needs = placed_needs(
            [0x77; 32],
            &[
                start_list::Row {
                    symbol: WireSymbol(cached_sym),
                    key: CodeKey(ContentId(cached_base)),
                    record: RecordId(blaze_blake3::hash(&M_CACHED.to_le_bytes())),
                },
                start_list::Row {
                    symbol: WireSymbol(uncached_sym),
                    key: CodeKey(ContentId(uncached_base)),
                    record: RecordId(blaze_blake3::hash(&M_UNCACHED.to_le_bytes())),
                },
            ],
            alloc,
        );
        let lir_key = blaze_blake3::hash(leaf_blzlir);
        lazy.image_sources().0.persist_blzlir_bytes(
            CodeSymbol(cached_sym),
            cached_base,
            lir_key,
            leaf_blzlir,
        );

        let ms = Duration::from_millis;
        let mut sim_io = SimIo::new(alloc);
        let mut pool = WarmPool {
            lowering: TierUpLoweringPolicy::CachedOnly,
            machine: target.machine,
            tier_local: tier_arena.local(),
            leaf_blzlir,
            in_flight_tier_ups: Covariant::new(CapVec::new(), alloc),
            cached_dispatches: 0,
            lower_dispatches: 0,
        };

        // Phase 1: short `--version`-like run exits after `M_CACHED`'s proactive `FromCachedLir`
        // without calling `M_UNCACHED` — front end MUST stay 100% cold!
        let short_acts = [Act::Await { answers: 1 }, Act::Exit { after: ms(1), status: 0 }];
        let mut short_child = SimChild::new(&short_acts, 1, ProcId(301));
        let (promoted_cached, promoted_uncached, uncached_no_tierup) = sim_io.drive(
            &mut short_child, &mut needs, &mut lazy, JitConfig::new(2, 2, DEMAND_BOUND), &mut pool, shared, alloc,
            &[(cached_sym, crate::pgo_store::JIT_HOT_BODY_WEIGHT), (uncached_sym, crate::pgo_store::JIT_HOT_BODY_WEIGHT)],
            |result, tier_table| {
                let ran = match result {
                    Ok(ran) => ran,
                    Err(err) => panic!("warm proactive run: {err:?}"),
                };
                assert_eq!(ran.status, 0);
                (
                    tier_table.promoted_of(&cached_sym).is_some(),
                    tier_table.promoted_of(&uncached_sym).is_some(),
                    tier_table.is_newly_no_tierup(&uncached_sym),
                )
            },
        );
        let still_cold = lazy.is_cold();
        assert!(still_cold, "startup proactive PGO MUST keep warm run front end 100% cold");
        assert!(promoted_cached, "BLZLIR03-cached hot symbol must still proactively promote");
        assert!(!promoted_uncached, "uncached hot symbol must not trigger startup LowerAndOptimize");
        assert!(!uncached_no_tierup, "skipped startup proactive symbol must NOT be poisoned as no_tierup");
        assert_eq!(pool.cached_dispatches, 1);
        assert_eq!(pool.lower_dispatches, 0);

        // Reuse the same PGO-hot slots. The empty overlay must not even
        // probe the seeded opt or LIR. A single hint may replay only that
        // opt, and changing its baseline must never serve the old code.
        for (hint, base, answers) in [(false, cached_base, 0), (true, cached_base, 1), (true, [0x53; 32], 0)] {
            let mut placed = placed_needs([0x77; 32], &[start_list::Row {
                symbol: WireSymbol(cached_sym),
                key: CodeKey(ContentId(base)),
                record: RecordId(blaze_blake3::hash(&M_CACHED.to_le_bytes())),
            }], alloc);
            let mut replay = SimIo::new(alloc);
            let acts = [
                Act::Await { answers: u32::try_from(answers).must("bounded count") },
                Act::Exit { after: ms(2), status: 0 },
            ];
            let mut child = SimChild::new(&acts, 4, ProcId(304));
            BrandedAlloc::scope(alloc, |branded| {
                let mut tiers = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| t.drop_with(branded));
                tiers.set_pgo_weight(branded, cached_sym, crate::pgo_store::JIT_HOT_BODY_WEIGHT);
                let mut overlay = BootOverlay::default();
                if hint {
                    overlay.insert(cached_sym);
                }
                tiers.overlay = Some(overlay);
                let ran = drive_tiered_with_live(
                    &mut child, &mut placed, &mut lazy, &[], &replay.bounds, &mut replay.signals,
                    &mut replay.inbox, &mut replay.out, &lent, target.isa, target.machine,
                    JitConfig::new(2, 2, DEMAND_BOUND), &mut pool, &mut crate::split_pane_driver::NoopJitDock,
                    shared, &mut replay.startup, None, &mut tiers, branded, &mut replay.opt, &mut replay.lir, None, alloc,
                ).must("warm overlay");
                assert_eq!(ran.status, 0);
                assert_eq!(tiers.loaded_opt_len(), answers);
                assert_eq!(tiers.promoted_len(), 0);
                assert_eq!(tiers.overlay.must("image").len, answers);
                assert_eq!(tiers.opt_bindings.len(), answers);
            });
            assert_eq!(replay.opt.len(), answers);
            assert!(replay.lir.is_empty());
            assert_eq!(child.answers(), u32::try_from(answers).must("bounded count"));
            assert_eq!(pool.cached_dispatches, 1);
            assert_eq!(pool.lower_dispatches, 0);
        }

        // Phase 2: a runtime miss can only start lowering with a capable worker.
        let (uncached_slot, _) = needs.symbol_slot_key(&uncached_sym).must("slot");
        let req_frame = encode_tier_up(uncached_slot, uncached_sym, 1, alloc);
        let hot_acts = [
            Act::Send { after: ms(1), message: req_frame.as_slice() },
            Act::Await { answers: 1 },
            Act::Exit { after: ms(1), status: 0 },
        ];
        // With only cached workers the same request gets a Skip. It must
        // not construct the front end for an undispatchable lowering.
        let mut cached_child = SimChild::new(&hot_acts, 3, ProcId(303));
        sim_io.drive(
            &mut cached_child, &mut needs, &mut lazy, JitConfig::new(2, 2, DEMAND_BOUND), &mut pool, shared, alloc,
            &[], |result, tiers| {
                assert_eq!(result.must("cached-only request").status, 0);
                assert!(!tiers.is_newly_no_tierup(&uncached_sym));
            },
        );
        assert!(lazy.is_cold());
        assert_eq!(pool.lower_dispatches, 0);

        pool.lowering = TierUpLoweringPolicy::AllowFrontendLower;
        let mut hot_child = SimChild::new(&hot_acts, 2, ProcId(302));
        let promoted_after_req = sim_io.drive(
            &mut hot_child, &mut needs, &mut lazy, JitConfig::new(2, 2, DEMAND_BOUND), &mut pool, shared, alloc,
            &[],
            |result, tier_table| {
                let ran = match result {
                    Ok(ran) => ran,
                    Err(err) => panic!("runtime TierUpUp::Request run: {err:?}"),
                };
                assert_eq!(ran.status, 0);
                tier_table.promoted_of(&uncached_sym).is_some()
            },
        );
        assert!(promoted_after_req, "actual runtime TierUpUp::Request must promote via LowerAndOptimize");
        assert_eq!(pool.lower_dispatches, 1);
    }

    #[test]
    fn cached_lir_tier_pool_compiles_and_drains_outcomes_on_stop() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let leaf_encoded = test_leaf_blzlir(alloc);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let leaf_blzlir: &[u8] = tier_arena.local().alloc_slice_copy(leaf_encoded.as_slice());

        let exit = bstd::entry::run_with(bstd::entry::Os::process(), |cx, io| {
            let clock = match io.need_clock() {
                Ok(c) => c,
                Err(err) => panic!("clock: {err:?}"),
            };
            let pool_clock = PoolClock::Bstd(&clock);
            let wake = match WakePipe::new() {
                Ok(w) => blaze_own::Arc::new_in(w, shared),
                Err(err) => panic!("wake: {err:?}"),
            };
            let scope = cx.scope();

            let pool = match CodePool::start_cached_lir_tier(
                cx,
                &scope,
                pool_clock,
                1,
                &tier_arena,
                None,
                machine,
                wake,
                heap,
            ) {
                Ok(p) => p,
                Err(err) => panic!("start cached-LIR pool: {err:?}"),
            };
            assert_eq!(pool.workers(), 1);

            let sym = [0xABu8; 32];
            let base_key = [0xCDu8; 32];
            let dispatched = match pool.dispatch(
                TierUpWorkerId(0),
                CachedLirWork { slot: Slot(7), symbol: sym, base_key, blzlir_bytes: leaf_blzlir },
            ) {
                Ok(d) => d,
                Err(err) => panic!("dispatch: {err:?}"),
            };
            assert!(dispatched);

            let mut drained = 0usize;
            let mut got_compiled = false;
            let first = match pool.recv_tier_up_slice(Duration::from_secs(5)) {
                Ok(f) => f,
                Err(()) => panic!("recv slice closed"),
            };
            if let Some(done) = first {
                assert_eq!(done.symbol, sym);
                assert!(!done.cancelled);
                got_compiled |= done.compiled.is_some();
                drained += 1;
            }
            if let Err(err) = pool.join_and_drain(WALK_END_WAIT, |done| {
                assert_eq!(done.symbol, sym);
                assert!(!done.cancelled);
                got_compiled |= done.compiled.is_some();
                drained += 1;
            }) {
                panic!("join_and_drain: {err:?}");
            }
            if let Err(err) = scope.join(cx) {
                panic!("scope.join: {err:?}");
            }
            assert_eq!(drained, 1, "completed cached-LIR Tier-1 outcome must be delivered exactly once");
            assert!(got_compiled, "leaf BLZLIR03 must compile cleanly to opt without any front end");
        });
        assert_eq!(exit.0.0, 0);
    }

    #[test]
    fn promoted_image_reuses_final_checkpoint_without_wire_or_promotion() {
        use crate::boot_image::{Geometry, GroupInput, ImageKey, build_image, load_cas, save_cas};
        let alloc = blaze_own::testing::heap().alloc();
        let lent = sim_store(2045, 1, &StoreSettings::default(), alloc).must("store");
        let target = SimTarget::new(b"promoted checkpoint");
        let shape = ContentId([7; 32]);
        let name = start_list::ListName::of(&shape);
        let cert = start_list::Certificate::for_tests([4; 32]);
        let geom = Geometry::for_page_size(16_384).must("geometry");
        let sym = [1; 32];
        let head = StartHead { line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(sym) }, personality: None };
        let row = start_list::Row {
            symbol: WireSymbol(sym), key: CodeKey(ContentId([2; 32])), record: RecordId([3; 32]),
        };
        let mut list = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            start_list::encode(&cert, head, &[start_list::Group::code(row)], &mut list).must("baseline");
        }
        start_list::write(&lent, &name, None, &list).must("keep baseline");
        let code = fleet_test_code_record(alloc);
        let record_id = blaze_blake3::hash(&code);
        let mut bytes = with alloc = alloc { Scratch::new() };
        build_image(head, &[GroupInput {
            symbol: sym, record_id, code_bytes: &code, proof: None, values: &[], datums: &[],
            names_tls_desc: false, slot_flags: SLOT_FLAG_OPT,
        }], geom, false, alloc, &mut bytes).must("promoted image");
        let key_for = |producer, features, held: &[u8]| checked_opt_image_key(
            producer, features, ImageKey::full(&cert, head, held, geom, target.isa, None),
        );
        let key = key_for(target.producer_bytes, target.machine.features, &list);
        let keys = save_cas(&lent, key, &bytes).must("publish image");
        let mut edited = with alloc = alloc { Scratch::new() };
        let changed = start_list::Row { key: CodeKey(ContentId([8; 32])), ..row };
        with alloc = alloc {
            start_list::encode(&cert, head, &[start_list::Group::code(changed)], &mut edited).must("changed code key");
        }
        let edited_key = key_for(target.producer_bytes, target.machine.features, &edited);
        assert!(load_cas(&lent, edited_key).must("changed baseline").is_none());
        let epoch = load_sota_scan_epoch(&lent, Some(shape)).must("epoch").next().must("advance");
        save_sota_scan_epoch(&lent, shape, epoch).must("publish optimizer writes");
        let identity = WarmImageIdentity {
            target_abi_digest: warm_target_abi_digest(target.isa, target.machine.features, geom, None),
            pgo_digest: warm_pgo_digest(Some(CasKey(ContentId([9; 32]))), None, None, None),
            sota_tier_epoch: epoch.0,
        };
        let checkpoint = WarmLaunchMeta {
            overlay: BootOverlay::default(),
            manifest: key.0.0, image: keys.record.0.0, identity, closed_crates_digest: [6; 32], first_omission: None,
        };
        for first_omission in super::GROUP_OMISSIONS {
            let meta = WarmLaunchMeta { first_omission, ..checkpoint };
            let encoded = meta.encode().must("encode omission");
            assert!(WarmLaunchMeta::decode(&encoded) == Some(meta));
            for at in [164, 165, WARM_META_LEN - 1] {
                let mut invalid = encoded;
                invalid[at] = u8::MAX;
                assert!(WarmLaunchMeta::decode(&invalid).is_none());
            }
        }
        save_warm_launch_meta(&lent, key, checkpoint).must("final checkpoint");
        for other in [
            key_for(SimTarget::new(b"another producer").producer_bytes, target.machine.features, &list),
            key_for(target.producer_bytes, target.machine.features ^ 1, &list),
        ] {
            assert!(load_cas(&lent, other).must("probe").is_none());
        }
        for _ in 2..=3 {
            let held = start_list::held(&lent, &name).must("held").must("start list");
            let start_list::Held::Today(rows) = start_list::read(held, alloc).must("decode").under(&cert) else {
                panic!("same certificate");
            };
            let key = key_for(target.producer_bytes, target.machine.features, held);
            let (keys, image) = load_cas(&lent, key).must("image").must("reused");
            let (meta, _) = load_warm_launch_meta(&lent, key).must("read").must("checkpoint");
            let current = WarmImageIdentity {
                sota_tier_epoch: load_sota_scan_epoch(&lent, Some(shape)).must("epoch").0,
                ..identity
            };
            assert!(decide_today_warm_launch(Some(meta), key, keys.record, current) == CheckpointDelta::Unchanged);
            let extent = (keys, blaze_core::Mapping::copy(image));
            let (_, view) = mapped_image(Some(&extent), sym, geom, false, Some(meta.image)).must("map").must("hit");
            assert_eq!(view.header.opt_digest, opt_digest_of(&mut [(sym, record_id)]));
            let mut candidates = ByHash::new_in(alloc);
            assert!(!image_matches_opt(&view, &candidates, alloc, |_| unreachable!()).must("missing promotion"));
            for symbol in [sym, [0xee; 32]] {
                candidates.insert(symbol, OptOverride::new(
                    row, &[], read_record(&code).must("candidate").verified_bytes(), &[],
                ));
            }
            assert!(image_matches_opt(&view, &candidates, alloc, |_| unreachable!()).must("ignore absent caller"));
            // A producer can seal a stale summary over otherwise valid slots.
            let mut stale = GuardedVec::new_in(alloc);
            stale.extend_from_slice(view.raw());
            let digest = view.header.opt_digest;
            let at = stale[..crate::boot_image::TABLE_START].windows(digest.len())
                .position(|field| field == digest.as_slice()).must("opt digest in header");
            stale[at] ^= 1;
            blaze_launch_rt::bzex::seal_image(stale.as_mut_slice()).must("reseal stale summary");
            let stale_view = crate::boot_image::ImageView::verify(stale.as_slice()).must("valid image seal");
            assert_ne!(stale_view.header.opt_digest, digest);
            assert!(!image_matches_opt(&stale_view, &candidates, alloc, |_| unreachable!()).must("stale digest"));
            BrandedAlloc::scope(alloc, |branded| {
                let mut tiers = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| t.drop_with(branded));
                let mut probes = Covariant::new(CapVec::new(), alloc);
                assert!(!plan_opt_probes(
                    Some(PrevWarmImage { identity: meta.identity, slots: &[] }),
                    CertMatch::Today, &mut probes, current, branded,
                ).must("no rescan or rebuild"));
                let mut needs = Needs::new(alloc);
                let mut placed = with alloc = alloc { Scratch::new() };
                with alloc = alloc { placed.extend_from_iter(rows.groups()); }
                let mut build = BootImageBuild::default();
                let outcome = attach_image(&view, &mut build, &mut placed, &mut needs, &mut tiers, branded, alloc)
                    .must("attach without wire placement");
                assert_eq!(outcome, BootImageOutcome::Reused);
                assert_eq!(build, BootImageBuild::default());
                assert_eq!(tiers.loaded_opt_len(), 1);
                assert!(tiers.should_skip_tier_up(&sym));
                let start = needs.start_tally(run_parent::Built::No, run_parent::ListHeld::Today);
                assert!(unchanged_start_list(start, 0));
                assert!(!unchanged_start_list(run_parent::StartTally { resolved: 1, ..start }, 0));
                assert!(!unchanged_start_list(start, 1));
                assert!(tiers.overlay.is_none());
                assert_eq!(tiers.cas_replayed, 0);
                tiers.for_each_promoted(|_| panic!("a preload cannot manufacture PGO heat"));
                assert_eq!(tiers.promoted_len(), 0);
                assert_eq!(needs.published_record(&sym), Some(RecordId(record_id)));
                assert_eq!(needs.first().groups().next().must("baseline").code, row);
                assert_eq!(needs.start_tally(run_parent::Built::No, run_parent::ListHeld::Today).resolved, 0);
                let mut body = blaze_tier::record::Emitted::new_in(alloc);
                with alloc = alloc { body.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); }
                let mut replacement = Vec::new_in(alloc);
                blaze_tier::record::encode(&blaze_tier::record::seal(body).must("replacement"), &mut replacement);
                let proof = read_record(&replacement).must("replacement").verified_bytes();
                let mut changed = ByHash::new_in(alloc);
                changed.insert(sym, OptOverride::new(row, &[], proof, &[]));
                assert!(!image_matches_opt(&view, &changed, alloc, |_| unreachable!()).must("same count, new record"));
                let mut fresh = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| t.drop_with(branded));
                fresh.record_promoted(branded, sym, record_id, read_record(&code).must("promotion").verified_bytes(), &[sym]);
                assert_eq!(fresh.promoted_of(&sym).must("promotion").record_id, record_id);
                fresh.record_promoted(branded, sym, blaze_blake3::hash(&replacement), proof, &[]);
                assert!(fresh.promoted_of(&sym).must("replacement").inlined_callees.is_empty());
                assert_eq!(fresh.promoted_of(&sym).must("replacement").record_id, blaze_blake3::hash(&replacement));
            });
        }
    }

    #[test]
    fn mapped_image_checks_entry_geometry_and_prefix_before_reuse() {
        use blaze_cas::plain::Settings;
        use crate::boot_image::{Geometry, GroupInput, ImageKey, build_image, save_cas};

        let alloc = blaze_own::testing::heap().alloc();
        let cfg = config(FileName::new("store").must("dir"), &Settings::default(), Facts { boot: Some(1), nonce: 9 }, alloc);
        let Ok(lent) = open(Sim::new(2042, Faults::default()), cfg, alloc) else { panic!("open store") };
        let symbol = [1; 32];
        let head = StartHead { line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(symbol) }, personality: None };
        let geom = Geometry::for_page_size(4096).must("geometry");
        let code = fleet_test_code_record(alloc);
        let group = GroupInput {
            symbol,
            record_id: blaze_blake3::hash(&code),
            code_bytes: &code,
            proof: None,
            values: &[],
            datums: &[],
            names_tls_desc: false,
            slot_flags: 0,
        };
        let mut bytes = with alloc = alloc { Scratch::new() };
        build_image(head, &[group], geom, false, alloc, &mut bytes).must("build image");
        let keys = save_cas(&lent, ImageKey(ContentId([2; 32])), &bytes).must("save image");
        let extent = (keys, blaze_core::Mapping::copy(&bytes));
        let (_, view) = mapped_image(Some(&extent), symbol, geom, false, None).must("valid image").must("hit");
        assert_eq!(view.raw().as_ptr(), extent.1.bytes().as_ptr());
        // A payload edit leaves the structural header intact.
        bytes[blaze_launch_rt::bzex::HEADER_LEN] ^= 1;
        let corrupt = (keys, blaze_core::Mapping::copy(&bytes));
        for checkpoint in [None, Some(keys.record.0.0)] {
            match bstd::test::expect_err(mapped_image(Some(&corrupt), symbol, geom, false, checkpoint)) {
                OwnError::BootImage(crate::boot_image::BootImageError::DigestMismatch) => {}
                other => panic!("unexpected failure: {other:?}"),
            }
        }
        let other = Geometry::for_page_size(16_384).must("geometry");
        for (entry, geometry, prefix) in [([3; 32], geom, false), (symbol, other, false), (symbol, geom, true)] {
            match mapped_image(Some(&extent), entry, geometry, prefix, None) {
                Err(OwnError::BootImage(crate::boot_image::BootImageError::BadSection { .. })) => {}
                Err(other) => panic!("unexpected image mismatch: {other:?}"),
                Ok(_) => panic!("accepted incompatible launch descriptor"),
            }
        }
    }

    #[test]
    fn demand_frontier_round_trip_is_bounded_scoped_and_advisory() {
        let alloc = blaze_own::testing::heap().alloc();
        let lent = sim_store(2042, 90, &StoreSettings::default(), alloc).must("store");
        let isa = SimTarget::new(b"hint").isa;
        let shape = ContentId([3; 32]);
        let hint = DemandHint::target(shape, isa);
        assert!(hint.load(&lent).is_none());
        let mut needs = placed_needs([1; 32], &[start_list::Row {
            symbol: WireSymbol(sym_of(1)), key: CodeKey(ContentId([6; 32])), record: RecordId([7; 32]),
        }], alloc);
        needs.observe_demand(WireSymbol(sym_of(9)));
        needs.observe_demand(WireSymbol(sym_of(1)));
        needs.observe_demand(WireSymbol(sym_of(1)));
        assert_eq!(needs.confirmed_demand().as_slice(), &[sym_of(1)]);
        let mut full = GuardedVec::with_capacity_in(run_parent::DEMAND_LIMIT, alloc);
        full.extend((0..run_parent::DEMAND_LIMIT).map(|i| sym_of(u128::try_from(i).must("demand index fits u128"))));
        hint.save(&lent, full.as_slice()).must("save");
        let rows = hint.load(&lent).must("load");
        assert_eq!(rows.len(), run_parent::DEMAND_LIMIT);
        assert!(rows.iter().enumerate().all(|(i, s)| *s == sym_of(u128::try_from(i).must("demand index fits u128"))));
        assert!(DemandHint::target(ContentId([4; 32]), isa).load(&lent).is_none());
        assert!(DemandHint::target(shape, Isa { os: Os::Linux, ..isa }).load(&lent).is_none());
        assert!(DemandHint::target(shape, Isa { arch: blaze_emit::Arch::X86_64, ..isa }).load(&lent).is_none());
        let tag = ReservedTag::Drive.tag();
        for (domain, bytes) in [
            (DemandHint::RECORD, &[1u8; 31][..]),
            ("blaze run demand symbols 0", &[2u8; 32][..]),
        ] {
            let rec = CasKey(ContentId::of(domain, bytes));
            lent.put(&rec, Namespace::LOCAL, tag, bytes).must("damaged record");
            lent.point(tag, &hint.0, &rec).must("replace pointer");
            assert!(hint.load(&lent).is_none());
        }
    }

    #[test]
    fn demand_frontier_rekeys_after_edit_and_demand_overtakes_replay() {
        use blaze_run::jit_sched::JobClass;

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let io = Io::simulated(SimWorld::new(234, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("cx");
        let fs = io.need_fs().must("fs");
        let dir = fs.root();
        let lent = sim_store(2043, 91, &StoreSettings::default(), alloc).must("store");
        let old = SimTarget::new(b"before");
        let current = SimTarget::new(b"after");
        let shape = ContentId([5; 32]);
        let prior = [9, 6, 2, 7, 4, 3, 1, 5].map(sym_of);
        DemandHint::target(shape, old.isa).save(&lent, &prior).must("save");
        let symbols = DemandHint::target(shape, current.isa).load(&lent).must("same target");
        let mut replay = run_parent::DemandReplay::new(symbols, alloc);
        let mut store = MemoryStore::new_in(alloc);
        let ids = SimFront::new(&[6], &EmptyForm, [1; 32], [2; 32]).ids().must("ids");
        let stale = blaze_ladder::body_ids::instance_key(
            CodeSymbol(sym_of(6)), ItemKey(6), &name_of(6), &ids, &old.builder, &old.builder.producer, alloc,
        ).must("old key");
        store.put(blaze_ladder::code_records::CodeClass::Toolchain, stale, make_entry(6, shared).as_slice())
            .must("old entry");
        let mut lazy = current.pooled(
            SimFront::new(&[1, 2, 3, 4, 5, 6], &EmptyForm, [1; 32], [3; 32]),
            &lent, RecordsDir { cx: &cx, dir: &dir }, &mut store, alloc,
        );
        lazy.head().must("current roots");
        let needs = placed_needs([8; 32], &[start_list::Row {
            symbol: WireSymbol(sym_of(2)), key: CodeKey(ContentId([4; 32])), record: RecordId([5; 32]),
        }], alloc);
        let mut cached = Covariant::new(CapVec::new(), alloc);
        let mut wave = ReachableWave::for_run(false, alloc).must("miss");
        // The wave owns the backlog. Even a single scheduler queue slot
        // suffices because dispatch only hands tickets to idle workers.
        let config = JitConfig { max_speculative_queued: 1, ..JitConfig::new(4, 0, DEMAND_BOUND) };
        let mut sched = JitScheduler::new(config, alloc).must("scheduler");
        let mut effects = GuardedVec::new_in(alloc);
        let mut pending = ByHash::new_in(alloc);
        for id in [6, 4, 3, 1, 5] {
            if id == 4 {
                assert!(replay.next(&mut lazy, &needs, 1, shared, &mut cached).is_none());
                assert!(replay.pending(&lazy), "no credit must preserve ranked rows");
            }
            let job = replay.next(&mut lazy, &needs, wave.limit(config), shared, &mut cached).must("fresh job");
            assert_eq!(job.symbol, sym_of(id));
            assert!(wave.enqueue(job.symbol, 1, Locality::of(&job, None, None)));
            pending.insert(job.symbol, job);
        }
        assert!(cached.is_empty());
        assert!(!replay.pending(&lazy));
        wave.dispatch(config, &mut sched, TIERED_RUN_ID, Nanos(1), &mut effects).must("fan out");
        assert_eq!(sched.speculative_busy(), 3);
        let symbol = [6, 4, 3, 1, 5].map(sym_of).into_iter()
            .find(|s| !sched.is_compile_active(TIERED_RUN_ID, RunSymbol(*s))).must("queued");
        let lookup = lazy.begin_pooled_demand(&WireSymbol(symbol), shared).must("join");
        let target = DemandTarget::stage(symbol, lookup, &mut pending, Some(&mut wave)).must("promote");
        let waiter = Waiter { run: TIERED_RUN_ID, thread: ThreadId(1), slot: None, asked_at: Nanos(2) };
        effects.clear();
        target.schedule(&mut sched, RunSymbol(symbol), Some(waiter), Nanos(2), &mut effects, shared).must("trap");
        assert!(matches!(effects.as_slice(), [JitEffect::DispatchCompile {
            symbol: RunSymbol(s), class: JobClass::Demand, ..
        }] if *s == symbol));
        lazy.withdraw_all_in_flight().must("cancel");
    }

    #[test]
    fn previous_descriptor_hint_is_scoped_and_never_repoints_a_list() {
        use blaze_cas::plain::Settings;

        let alloc = blaze_own::testing::heap().alloc();
        let cfg = config(FileName::new("store").must("dir"), &Settings::default(), Facts { boot: Some(1), nonce: 9 }, alloc);
        let Ok(lent) = open(Sim::new(2041, Faults::default()), cfg, alloc) else { panic!("open store") };
        let shape = ContentId([1; 32]);
        let producer = ContentId([2; 32]);
        let ptr = LaunchHint::pointer(shape, &[3; 32], producer);
        let a = LaunchHint { name: start_list::ListName::of(&ContentId([4; 32])), verified: ContentId([5; 32]) };
        let b = LaunchHint { name: start_list::ListName::of(&ContentId([6; 32])), verified: ContentId([7; 32]) };
        for hint in [a, b] {
            start_list::write(&lent, &hint.name, None, &hint.name.id().0).must("write descriptor");
            hint.save(&lent, ptr).must("write hint");
            assert_eq!(LaunchHint::load(&lent, ptr).must("read hint"), Some(hint));
        }
        for hint in [a, b] {
            assert_eq!(start_list::held(&lent, &hint.name).must("read descriptor"), Some(hint.name.id().0.as_slice()));
        }
        for other in [
            LaunchHint::pointer(ContentId([8; 32]), &[3; 32], producer),
            LaunchHint::pointer(shape, &[8; 32], producer),
            LaunchHint::pointer(shape, &[3; 32], ContentId([8; 32])),
        ] {
            assert_eq!(LaunchHint::load(&lent, other).must("read unrelated hint"), None);
        }
    }

    #[test]
    fn warm_launch_plan_skips_sota_rescan_when_sota_slot_count_is_zero_and_rescans_on_epoch_bump() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(lent) = sim_store(2040, 9, &StoreSettings::default(), alloc) else { panic!("open store") };

        let shape = blaze_ids::ContentId::of("warm zero sota test shape", b"hello-world");
        let name = crate::start_list::ListName::of(&shape);
        let mut rows = [
            super::WarmSlotIndex::row([2; 32], 9, [3; 32]),
            super::WarmSlotIndex::row([1; 32], 4, [8; 32]),
        ];
        let Ok(keys) = super::persist_slot_index(&lent, name, &mut rows) else {
            panic!("persist slot index");
        };
        assert_eq!(super::slot_index_keys(&lent, name).must("read slot index keys"), Some(keys));
        let Ok(Some(index)) = super::slot_index(&lent, name) else {
            panic!("persisted slot index missing");
        };
        assert_eq!(index.lookup(&[1; 32]), Some((4, [8; 32])));
        assert_eq!(index.lookup(&[2; 32]), Some((9, [3; 32])));
        assert!(index.lookup(&[0; 32]).is_none());
        let tag = ReservedTag::Drive.tag();
        let wrong = CasKey(ContentId([0xde; 32]));
        lent.put(&wrong, Namespace::LOCAL, tag, blaze_own::pod::bytes_of_slice(&rows)).must("miskeyed index");
        lent.point(tag, &keys.0, &wrong).must("bind miskeyed index");
        match bstd::test::expect_err(slot_index(&lent, name)) {
            OwnError::WarmPlan("warm symbol index digest mismatch") => {}
            other => panic!("unexpected failure: {other:?}"),
        }
        let malformed = CasKey(ContentId::of(SLOT_INDEX_RECORD_DOMAIN, &[0]));
        lent.put(&malformed, Namespace::LOCAL, tag, &[0]).must("malformed index");
        lent.point(tag, &keys.0, &malformed).must("bind malformed index");
        match bstd::test::expect_err(slot_index(&lent, name)) {
            OwnError::WarmPlan("invalid warm symbol index length") => {}
            other => panic!("unexpected failure: {other:?}"),
        }
        let img_key = crate::boot_image::ImageKey(blaze_ids::ContentId::of("warm zero sota img", b"img"));
        let abi = [0x11u8; 32];
        let pgo = [0x22u8; 32];
        let closed_digest = [0x33u8; 32];

        // Initial epoch is 1. Before `WarmLaunchMeta` is stored, rescan is required once.
        let epoch1 = super::load_sota_scan_epoch(&lent, Some(shape)).must("initial epoch");
        assert_eq!(epoch1.0, 1);
        let id1 = blaze_run::warm_reuse::WarmImageIdentity {
            target_abi_digest: abi,
            pgo_digest: pgo,
            sota_tier_epoch: epoch1.0,
        };

        super::BrandedAlloc::scope(alloc, |branded| {
            let rows = [index.baseline([1; 32]).must("first"), index.baseline([2; 32]).must("second")];
            let prev = Some(super::PrevWarmImage { identity: id1, slots: &rows });
            let mut probes = super::Covariant::new(super::CapVec::new(), alloc);
            assert!(!super::plan_opt_probes(prev, super::CertMatch::Today, &mut probes, id1, branded).must("direct"));
            for row in rows {
                with alloc = alloc {
                    probes.push(super::CurrentSlotSpec {
                        symbol_digest: row.symbol_digest,
                        code_key: row.code_key,
                        desired_tier: super::PlacedTier::Fast,
                    });
                }
            }
            probes[1].code_key = [4; 32];
            with alloc = alloc {
                probes.push(super::CurrentSlotSpec {
                    symbol_digest: [3; 32], code_key: [5; 32], desired_tier: super::PlacedTier::Sota,
                });
            }
            assert!(super::plan_opt_probes(prev, super::CertMatch::Other, &mut probes, id1, branded).must("patch"));
            assert_eq!(probes.len(), 2);
            assert_eq!(probes[0].symbol_digest, [2; 32]);
            assert_eq!(probes[1].symbol_digest, [3; 32]);
        });

        let record = super::CasKey(blaze_ids::ContentId([0x77; 32]));
        let decide = |id| super::decide_today_warm_launch(
            super::load_warm_launch_meta(&lent, img_key).must("load warm metadata").map(|(meta, _)| meta), img_key, record, id,
        );
        {
            let before_meta = decide(id1);
            assert!(before_meta == super::CheckpointDelta::Cold);

            // Persist `WarmLaunchMeta` for a `BZEX01` slab with 0 SOTA slots (`sota_slot_count == 0`).
            let saved = super::save_warm_launch_meta(
                &lent,
                img_key,
                super::WarmLaunchMeta {
                    manifest: img_key.0.0, image: record.0.0, identity: id1,
                    closed_crates_digest: closed_digest, first_omission: None, overlay: BootOverlay::default(),
                },
            );
            let saved = saved.must("save warm metadata");
            assert_eq!(super::load_warm_launch_meta(&lent, img_key).must("load warm metadata").map(|(_, keys)| keys), Some(saved));

            // Unchanged rerun with `sota_slot_count == 0` MUST hit `DirectMmap` with zero rescan!
            let warm_hit = decide(id1);
            assert!(warm_hit == super::CheckpointDelta::Unchanged);

            // An epoch change without a matching checkpoint still requires a scan.
            let epoch2 = epoch1.next().must("advance epoch");
            super::save_sota_scan_epoch(&lent, shape, epoch2).must("save epoch");
            assert_eq!(super::load_sota_scan_epoch(&lent, Some(shape)).must("reload epoch").0, 2);
            let id2 = blaze_run::warm_reuse::WarmImageIdentity {
                target_abi_digest: abi,
                pgo_digest: pgo,
                sota_tier_epoch: epoch2.0,
            };
            let after_bump = decide(id2);
            assert!(after_bump == super::CheckpointDelta::TierPolicy);

            // Once `WarmLaunchMeta` is refreshed at epoch 2, unchanged reruns hit `DirectMmap` again.
            super::save_warm_launch_meta(
                &lent,
                img_key,
                super::WarmLaunchMeta {
                    manifest: img_key.0.0, image: record.0.0, identity: id2,
                    closed_crates_digest: closed_digest, first_omission: None, overlay: BootOverlay::default(),
                },
            ).must("refresh warm metadata after tier policy change");
            let refreshed = decide(id2);
            assert!(refreshed == super::CheckpointDelta::Unchanged);
            assert!(super::decide_today_warm_launch(
                super::load_warm_launch_meta(&lent, img_key).must("load warm metadata").map(|(meta, _)| meta), img_key,
                super::CasKey(blaze_ids::ContentId([0x78; 32])), id2,
            ) == super::CheckpointDelta::Slots);
        }
    }

    #[test]
    fn partition_tiered_workers_reserves_upfront_budget_without_shrinking_compile_workers() {
        for cores in [1usize, 2, 3, 4, 8, 12, 16, 18, 32] {
            let base = JitConfig::for_cores(cores, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
            let scope_workers = u32::try_from(cores).must("small");
            let (tier0, tier1) = super::partition_tiered_workers(scope_workers, base);
            assert!(tier0 >= 1, "cores={cores}: must keep >= 1 Tier-0 worker");
            if scope_workers >= 2 {
                assert!(
                    1 + tier0 + tier1 <= scope_workers,
                    "cores={cores}: 1 + {tier0} + {tier1} must fit inside scope_workers={scope_workers}"
                );
            }
        }
        // Regression for 18-core host: upfront split reserves 3 Tier-1 + 14 Tier-0 (+ 1 coordinator = 18).
        let base18 = JitConfig::for_cores(18, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
        assert_eq!(super::partition_tiered_workers(18, base18), (14, 3));
    }

    #[test]
    fn fresh_run_roots_leave_no_commit_but_due_leases_and_empty_puts_do() {
        use blaze_cas::plain::ROOT_LIFE_NS;
        use blaze_toolchain::ToolchainId;
        use crate::store::{AnswerDisposition, Home, HomeRoot, commit_answer};
        use crate::store::roots::RootName;

        let io = Io::simulated(SimWorld::new(85, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).must("root cx");
        let fs = io.need_fs().must("fs");
        let home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/h"))).must("home");
        let alloc = blaze_own::testing::heap().alloc();
        let reopen = |nonce| home.open_store(&StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc).must("store");
        let list = start_list::ListName::of(&ContentId([1; 32]));
        let image = ContentId([2; 32]);
        let tool = ToolchainId([3; 32]);
        let short = ToolchainId([4; 32]);
        let seed = reopen(85);
        let payload = CasKey(ContentId::of("run root test", b"record"));
        let tag = ReservedTag::Drive.tag();
        seed.put(&payload, Namespace::LOCAL, tag, b"record").must("seed");
        seed.root_for(RootName::program(&list).as_str(), &[payload], ROOT_LIFE_NS).must("program");
        seed.root_for(RootName::warm_boot_image(&image).as_str(), &[payload], ROOT_LIFE_NS).must("image");
        let expiring = ContentId([6; 32]);
        seed.root_for(RootName::warm_boot_image(&expiring).as_str(), &[payload], 1_000_000).must("short image lease");
        seed.root_for(RootName::toolchain(short).as_str(), &[payload], ROOT_LIFE_NS).must("short tool lease");
        commit_answer(&cx, &seed, None, AnswerDisposition::Close { inline_gc: false }).must("publish");
        let initial = seed.generation();
        drop(seed);

        let warm = reopen(86);
        io.with_sim(|sim| sim.advance(Duration::from_millis(2))).must("child outlives image lease");
        assert!(!renew_run_roots(&warm, &list, expiring));
        assert!(!renew_run_roots(&warm, &list, ContentId([5; 32])));
        assert!(renew_run_roots(&warm, &list, image));
        assert!(crate::store::roots::keep_toolchain(&warm, tool, &[], &[]).must("missing tool").is_none());
        assert!(!warm.needs_commit());
        let answer = commit_answer(&cx, &warm, None, AnswerDisposition::Close { inline_gc: false }).must("warm");
        assert_eq!(answer.cleanup.put.after_answer.commits, 0);
        assert_eq!(warm.generation(), initial);
        drop(warm);

        let due = reopen(87);
        assert!(renew_run_roots(&due, &list, image));
        assert!(!due.needs_commit());
        assert!(crate::store::roots::keep_toolchain(&due, short, &[], &[]).must("extend").is_some());
        assert!(due.needs_commit());
        let after = commit_answer(&cx, &due, None, AnswerDisposition::Close { inline_gc: false }).must("publish lease");
        assert_eq!(after.cleanup.put.after_answer.commits, 1);
        drop(due);

        let dirty = reopen(88);
        assert!(crate::store::roots::keep_toolchain(&dirty, short, &[], &[]).must("fresh tool").is_some());
        assert!(!dirty.needs_commit());
        let empty = CasKey(ContentId::of("run root test", b""));
        dirty.put(&empty, Namespace::LOCAL, tag, b"").must("empty put");
        assert!(renew_run_roots(&dirty, &list, image));
        assert!(dirty.needs_commit());
        let after = commit_answer(&cx, &dirty, None, AnswerDisposition::Close { inline_gc: false }).must("publish empty");
        assert_eq!(after.cleanup.put.after_answer.commits, 1);
    }

    #[test]
    fn skipped_small_delta_reuses_indexed_lir_without_scanning_loaded_slots() {
        let alloc = blaze_own::testing::heap().alloc();
        let lent = sim_store(38, 42, &StoreSettings::default(), alloc).must("store");
        let image = CasKey(ContentId([1; 32]));
        let lir = CasKey(ContentId([2; 32]));
        let extra = CasKey(ContentId([3; 32]));
        let name = "code.warm";
        assert!(!retain_warm_delta(&lent, name, image, &mut [lir]).must("missing root"));
        for key in [image, lir, extra] {
            lent.put(&key, Namespace::LOCAL, ReservedTag::Drive.tag(), &key.0.0).must("put");
        }
        let idx = lent.index(&[image, lir]).must("placed index");
        let base = lent.root_through(name, &[idx], blaze_cas::plain::ROOT_LIFE_NS).must("root");
        lent.commit().must("commit root");
        BrandedAlloc::scope(alloc, |branded| {
            let mut tiers = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| t.drop_with(branded));
            for i in 0..16_384u32 {
                tiers.mark_loaded_opt(branded, blaze_blake3::hash(&i.to_le_bytes()));
            }
            let needs = Needs::new(alloc);
            let start = needs.start_tally(run_parent::Built::No, run_parent::ListHeld::Today);
            let indexed = lent.named().indexed;
            assert!(defer_image_republish(BootImageOutcome::Reused, tiers.promoted_len()));
            assert!(unchanged_start_list(start, 0));
            tiers.for_each_promoted(|_| panic!("preloaded slot promoted"));
            tiers.for_each_counted_slot(|_, _| panic!("preloaded slot counted"));
            assert!(!tiers.any_new_hot(1, 1));
            assert!(retain_warm_delta(&lent, name, image, &mut [lir]).must("cached LIR"));
            assert_eq!(lent.named().indexed, indexed, "cached LIR needs no new index");
        });
        assert_eq!(lent.root_named(name), Some(base));
        assert!(!retain_warm_delta(&lent, name, extra, &mut [lir]).must("wrong image"));
        assert!(retain_warm_delta(&lent, name, image, &mut [extra]).must("new pin"));
        lent.commit().must("commit delta");
        let updated = lent.root_named(name).must("live delta root");
        assert_ne!(updated, base);
        let indexed = lent.named().indexed;
        assert!(retain_warm_delta(&lent, name, image, &mut [lir, extra]).must("both pins"));
        assert_eq!(lent.named().indexed, indexed, "old and new pins must already be covered");
        lent.unroot(name);
        assert!(!retain_warm_delta(&lent, name, image, &mut [lir, extra]).must("pending removal"));
    }

    #[test]
    fn overlay_fingerprint_ignores_replay_order_and_duplicates() {
        let mut forward = BootOverlay::default();
        let mut reverse = BootOverlay::default();
        for n in 1u8..=15 {
            forward.insert([n; 32]);
            reverse.insert([16 - n; 32]);
            reverse.insert([16 - n; 32]);
        }
        assert_ne!(forward.entries(), reverse.entries());
        assert_eq!(forward.len, reverse.len);
        assert_eq!(forward.fingerprint, reverse.fingerprint);
        reverse.insert([16; 32]);
        assert_ne!(forward.fingerprint, reverse.fingerprint);
    }

    #[test]
    fn replacing_one_opt_binding_matches_reverse_order_rebuild() {
        let alloc = blaze_own::testing::heap().alloc();
        BrandedAlloc::scope(alloc, |branded| {
            let mut tiers = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| t.drop_with(branded));
            let key = |n: u8| CasKey(ContentId([n; 32]));
            for n in 1u8..=64 {
                tiers.bind_opt(branded, key(n), key(n + 64));
            }
            let before = *tiers.opt_bindings.state();
            tiers.bind_opts(branded, &[(key(17), key(201))]);
            assert_ne!(*tiers.opt_bindings.state(), before);
            tiers.bind_opt(branded, key(17), key(201));
            let mut fresh = LtHashMap::new();
            with alloc = alloc {
                for n in (1u8..=64).rev() {
                    let value = if n == 17 { 201 } else { n + 64 };
                    fresh.insert(key(n).0, key(value).0);
                }
            }
            assert_eq!(tiers.opt_bindings.len(), 64);
            assert_eq!(tiers.opt_bindings.state(), fresh.state());
            fresh.drop_with(alloc);
        });
    }

    #[test]
    fn concurrent_promotions_at_the_same_epoch_invalidate_the_single_writer_checkpoint() {
        let alloc = blaze_own::testing::heap().alloc();
        let lent = sim_store(84, 42, &StoreSettings::default(), alloc).must("store");
        let shape = ContentId([3; 32]);
        let epoch = SotaScanEpoch(2);
        // Stage two independent additions against the same absent base.
        // The store unions these just as it does for a stale writer at flip.
        let publish = |n: u8| {
            let binding = (CasKey(ContentId([n; 32])), CasKey(ContentId([7; 32])));
            let mut bindings = LtHashMap::new();
            with alloc = alloc { bindings.insert(binding.0.0, binding.1.0); }
            let root = publish_sota_writes(&lent, shape, None, epoch, &bindings).must("marker");
            bindings.drop_with(alloc);
            root
        };
        let first = publish(1);
        let both = publish(2);
        lent.commit().must("publish union");
        assert_eq!(lent.root_named(sota_scan_root(shape).as_str()), Some(both));
        let checkpoint = |root| WarmCheckpoint {
            manifest: [4; 32],
            image: [5; 32],
            identity: WarmImageIdentity {
                target_abi_digest: [6; 32],
                pgo_digest: warm_pgo_digest(None, None, None, Some(root)),
                sota_tier_epoch: epoch.0,
            },
        };
        assert!(plan_checkpoint(Some(checkpoint(first)), checkpoint(both)) == CheckpointDelta::TierPolicy);
    }

    #[test]
    fn small_deltas_checkpoint_the_final_epoch_until_the_sixteenth_symbol() {
        let alloc = blaze_own::testing::heap().alloc();
        let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
        let lent = sim_store(83, 41, &settings, alloc).must("store");
        let key = crate::boot_image::ImageKey(ContentId([1; 32]));
        let image = CasKey(ContentId([2; 32]));
        let shape = ContentId([3; 32]);
        let mut previous = BootOverlay::default();
        let mut walked = std::vec::Vec::new_in(*lent.alloc());
        let target = SimTarget::new(b"small deltas");
        let code = fleet_test_code_record(alloc);
        BrandedAlloc::scope(alloc, |branded| {
            for n in 1u8..=16 {
                let mut tiers = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| t.drop_with(branded));
                tiers.overlay = Some(previous);
                let sym = [n; 32];
                let ptr = opt_ptr_key(sym, [9; 32], target.isa, target.machine.features, target.producer_bytes);
                tiers.save_opt(sym, || save_opt_cas(&lent, ptr, &code).map(|(_, wrote)| wrote));
                assert!(tiers.wrote_new_opt);
                tiers.record_promoted(
                    branded, sym, blaze_blake3::hash(&code), read_record(&code).must("verified opt").verified_bytes(), &[],
                );
                let overlay = tiers.overlay.must("attached");
                assert_eq!(overlay.len, usize::from(n));
                let mut repeated = overlay;
                repeated.insert([1; 32]);
                assert!(repeated == overlay);
                let epoch = load_sota_scan_epoch(&lent, Some(shape)).must("previous epoch");
                let next = finish_sota_scan_epoch(&lent, Some(shape), epoch, tiers.wrote_new_opt, &mut walked)
                    .must("publish new epoch");
                let identity = WarmImageIdentity {
                    target_abi_digest: [4; 32], pgo_digest: [n; 32], sota_tier_epoch: next.0,
                };
                let meta = WarmLaunchMeta {
                    manifest: key.0.0, image: image.0.0, identity, closed_crates_digest: [5; 32],
                    first_omission: None, overlay,
                };
                if n == 16 {
                    assert!(!defer_image_republish(BootImageOutcome::Reused, overlay.len));
                    match meta.encode() {
                        Err(OwnError::WarmPlan("full boot overlay requires publication")) => {}
                        Err(other) => panic!("unexpected overlay error: {other:?}"),
                        Ok(_) => panic!("full boot overlay must require publication"),
                    }
                    break;
                }
                assert!(defer_image_republish(BootImageOutcome::Reused, overlay.len));
                save_warm_launch_meta(&lent, key, meta).must("keep delta");
                let (loaded, _) = load_warm_launch_meta(&lent, key).must("load").must("checkpoint");
                let current = WarmImageIdentity {
                    sota_tier_epoch: load_sota_scan_epoch(&lent, Some(shape)).must("reload epoch").0,
                    ..identity
                };
                assert!(decide_today_warm_launch(Some(loaded), key, image, current) == CheckpointDelta::Unchanged);
                let external = WarmImageIdentity { sota_tier_epoch: next.next().must("external promotion").0, ..current };
                assert!(decide_today_warm_launch(Some(loaded), key, image, external) == CheckpointDelta::TierPolicy);
                assert!(decide_today_warm_launch(Some(loaded), key, CasKey(shape), current) == CheckpointDelta::Slots);
                assert_eq!(loaded.overlay.entries(), overlay.entries());
                assert_eq!(loaded.overlay.fingerprint, overlay.fingerprint);
                previous = loaded.overlay;
            }
        });
    }

    #[test]
    fn small_promotion_delta_defers_only_reused_images() {
        use super::{BootImageOutcome, BootImagePublishOutcome, defer_image_republish};

        for promoted in [0, 8, 15] {
            assert!(defer_image_republish(BootImageOutcome::Reused, promoted));
            assert!(!defer_image_republish(BootImageOutcome::Miss, promoted));
            assert!(!defer_image_republish(BootImageOutcome::Rebuilt, promoted));
        }
        assert!(!defer_image_republish(BootImageOutcome::Reused, 16));
        assert_eq!(BootImagePublishOutcome::SkippedSmallDelta.as_str(), "skipped_small_delta");
    }

    #[test]
    fn post_exit_persist_plan_skips_heavy_writes_on_trivial_warm_exit() {
        // Causal fast path: warm BZEX01 reused verbatim, 0 newly compiled symbols, 0 hot PGO
        // observations -> skips BZEX01 (2x), BZTV verified cache, and BPG3/BLZPGO01 writes.
        let trivial = super::PostExitPersistPlan::decide(true, 0, false, true, false, true);
        assert!(trivial.skip_boot_image_and_list);
        assert!(trivial.skip_verified_cache);
        assert!(trivial.skip_pgo_write);

        // Causal negative controls: compiling even 1 new symbol or observing new hot PGO weights
        // MUST trigger the respective post-exit persistence.
        let compiled_one = super::PostExitPersistPlan::decide(true, 1, false, true, false, true);
        assert!(!compiled_one.skip_verified_cache);
        assert!(!compiled_one.skip_pgo_write);

        let hot_observed = super::PostExitPersistPlan::decide(true, 0, true, true, false, true);
        assert!(hot_observed.skip_boot_image_and_list);
        assert!(hot_observed.skip_verified_cache);
        assert!(!hot_observed.skip_pgo_write);

        let cold = super::PostExitPersistPlan::decide(false, 0, false, true, false, true);
        assert!(!cold.skip_boot_image_and_list);
        assert!(!cold.skip_verified_cache);
        assert!(!cold.skip_pgo_write);
    }
}
