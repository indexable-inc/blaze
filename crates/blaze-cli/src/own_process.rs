//! `blaze run` for every program (run.md piece 6 and "The cut to the lazy parent (D124)";
//! bottom.md section 11; decision D103): it runs in its own process, never inside blaze's: its
//! `process::exit` would end blaze, and its `argv` would be blaze's own.
//!
//! The steps, each a failure before the program's first instruction that ends `blaze run` with
//! `program::NOT_RUN` (125, main.rs) and names the step ([`OwnError`]):
//!
//! 1. the records folder under the home (`<HOME>/` [`crate::run_parent::RECORDS`]) and the
//!    lazy parent over the home's one store ([`crate::run_parent::Lazy`] over
//!    [`crate::code_store::HomeCodeStore`]): NOTHING is built yet;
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

use core::alloc::Allocator;
use core::cell::RefCell;
use core::fmt;
use core::num::NonZeroU32;
use core::time::Duration;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace};
use blaze_code::record::Symbol as CodeSymbol;
use blaze_tier::record::read as read_record;
use blaze_core::Driver;
use blaze_emit::{Isa, Os};
use blaze_hash::{BuildKeyHasher, ByHash};
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::ReservedTag;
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
use blaze_launch::wire::{LONGEST_FRAME, RecordId, split};
use blaze_mem::Arena;
use blaze_own::{
    AVec, Alloc, BrandedAlloc, DropWith, LinearGuard, SharedAlloc, UnmanagedVec, Vec, with_brand,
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
use bstd::map::UnmanagedMap;
use bstd::mem::Frame;
use bstd::path::Path;
use bstd::procs::{
    ChannelError, ForegroundGuard, Message, ParentDeath, ParentSignals, Relay, RelayAct, RunChild, RunError,
    RunFault, RunSpec, Spawner, Started, Streams, WakePipe, Waited,
};

use crate::boot_image::{SLOT_FLAG_NO_TIERUP, SLOT_FLAG_OPT, OptOverride, opt_digest_of};
use crate::guarded::Scratch;
use crate::code_pool::{
    BUILT_LIR_CACHE_MAGIC, BlzlirBodyCache, CachedLirTierPool, CachedLirWork, CodePool, CompileError,
    CompileRequest, CompileSuccess, DepBodyIrPool, DepBodyIrRecord, LirKeyCtx, PoolClock, RunCratesSource,
    TierUpOutcome, TierUpWork, TieredJitError, TieredJitPool, WALK_END_WAIT,
    scan_blzlir_direct_callees,
};
use crate::code_store::HomeCodeStore;
use crate::engine_body_record::WorkerTypedBatch;
use crate::host_grants::{HostGrantError, host_grant};
use crate::program::Launch;
use crate::run_bytes::{Chosen, Delivery};
use crate::run_loop::{self, Bounds, FlushAct, LoopError, OutFlush, Ran};
use crate::run_parent::{
    self, ExecutedSym, Front, Lazy, Needs, ParentError, PgoWeights, Publication, RECORDS,
    RecordsDir, Resolve, SpeculatedSym, WireOut, status_of, wire_out,
};
use crate::split_pane_driver::{JitDock, SplitPaneDriver};
use crate::start_list;
use crate::store::plain_place::StoreAlloc;

/// Why own_process.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    FleetStoreErrorTranslated,
    /// A record for the next run (the verified cache, the PGO profile, the start list, the
    /// program's or the toolchain's root) not kept after the program ended, said on stderr.
    KeptAfterRun,
    /// A stderr line that failed before the run's own error was returned in its place, or after
    /// an earlier failed line was kept ([`keep_unsaid`]).
    Unsaid,
    /// An optional `BZEX01` warm-boot image build/load/materialize failed; execution proceeds via
    /// the standard lazy start-list path.
    WarmBootImageOptional,
    /// An optional opt or `BLZLIR03` CAS lookup/put failed; execution continues at `-O0`.
    OptionalOptCas,
    /// An OSR request needs the baseline code record as input.
    OsrSourceUnavailable,
    /// Withdrawing speculative in-flight walk jobs when switching modes or after the child exited.
    WithdrawInFlight,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::FleetStoreErrorTranslated => "fleet-store-error-translated: the fleet cache operation returns its own error",
            Ignore::KeptAfterRun => "kept-after-run: the program has ended and its status is the answer; the failure is said on stderr by name, and the next run builds or verifies what was not kept (the module doc: the list is a hint)",
            Ignore::Unsaid => "unsaid: a line to stderr failed while the run's own outcome was still to be returned; the run's error, or the first failed line when the run did not fail, is returned instead",
            Ignore::WarmBootImageOptional => "warm-boot-image-optional: building, loading, or materializing the optional BZEX01 warm-boot slab failed; the run proceeds via the standard lazy start-list path",
            Ignore::OptionalOptCas => "optional-opt-cas: reading or writing an optional opt or BLZLIR03 cache record failed; the function runs at -O0 without it",
            Ignore::OsrSourceUnavailable => "osr-source-unavailable: the baseline code record could not be read, so this OSR request ends and the active loop continues",
            Ignore::WithdrawInFlight => "withdraw-in-flight: abandoning speculative in-flight walk jobs when switching to serial mode or after child exit failed; the run's own outcome is preserved",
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
    if flags.offline {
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
    struct RestoreOrigin(Option<crate::store::NamedOrigin>);
    impl Drop for RestoreOrigin {
        fn drop(&mut self) {
            FLEET_ORIGIN.with(|slot| drop(slot.replace(self.0.take())));
        }
    }
    let _restore = RestoreOrigin(previous);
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

impl FleetJumpStartStats {
    fn count_used(&mut self, warmed: &[CasKey], first: &[(CasKey, CasKey)], later: &[(CasKey, CasKey)]) {
        self.jump_start_hits = u32::try_from(warmed.iter().filter(|&&key| {
            first.iter().chain(later).any(|&(ptr, _)| ptr == key)
        }).count()).unwrap_or(u32::MAX);
    }
}

fn fleet_snapshot_key(program: CasKey, isa: Isa, features: u64) -> ContentId {
    let mut hash = Hasher::new("blaze-cli fleet tier1 snapshot 1");
    hash.id(&program.0).part(&opt_ptr_key([0; 32], [0; 32], isa, features).0.0);
    hash.finish()
}

/// The signed index authenticates the program and machine lookup key. The snapshot then binds
/// each CodeRecord to its semantic compiler key and its independent content address.
fn hydrate_fleet_pgo<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    program: CasKey,
    isa: Isa,
    bytes: &[u8],
    alloc: Alloc<'_>,
    stats: &mut FleetJumpStartStats,
    warmed: &mut Vec<CasKey, Alloc<'_>>,
) -> Result<(), &'static str> {
    let mut records = with alloc = alloc { Scratch::new() };
    let verified = (|| {
        // Header followed by one BPG3 payload and up to 4096 pointer/address/CodeRecord rows.
        let header = bytes.first_chunk::<48>().ok_or("fleet snapshot header is truncated")?;
        if &header[..8] != b"BZFLPG01" || bytes.len() > (16 << 20) {
            return Err("fleet snapshot magic or length is invalid");
        }
        let pgo_len = u32::from_le_bytes(header[8..12].try_into().unwrap()) as usize;
        let count = u32::from_le_bytes(header[12..16].try_into().unwrap());
        if count == 0 || count > 4096 {
            return Err("fleet snapshot code record count is invalid");
        }
        let pgo_rec = CasKey(ContentId(header[16..48].try_into().unwrap()));
        let (pgo, mut rest) = bytes[48..].split_at_checked(pgo_len).ok_or("fleet PGO is truncated")?;
        crate::pgo_store::verify_pgo_record(pgo_rec, pgo, alloc).map_err(|_| "fleet BPG3 record failed verification")?;
        let mut previous = None;
        for _ in 0..count {
            let row = rest.first_chunk::<68>().ok_or("fleet code record header is truncated")?;
            let ptr = CasKey(ContentId(row[..32].try_into().unwrap()));
            let rec = CasKey(ContentId(row[32..64].try_into().unwrap()));
            let len = u32::from_le_bytes(row[64..68].try_into().unwrap()) as usize;
            let (code, tail) = rest[68..].split_at_checked(len).ok_or("fleet code record is truncated")?;
            let Ok(view) = read_record(code) else {
                return Err("fleet Tier-1 record failed verification");
            };
            if previous.is_some_and(|prior| prior >= ptr.0)
                || rec != CasKey(ContentId::of(OPT_CODE_REC_DOMAIN, code))
                || view.is_x86_64() != (isa.arch == blaze_emit::Arch::X86_64)
            {
                return Err("fleet Tier-1 record failed verification");
            }
            previous = Some(ptr.0);
            with alloc = alloc { records.push((ptr, rec, code)); }
            rest = tail;
        }
        if !rest.is_empty() {
            return Err("fleet snapshot contains trailing bytes");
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
    let store_error = |err: LentError| {
        bstd::error::ignored(err, Ignore::FleetStoreErrorTranslated);
        "fleet cache could not persist a verified record"
    };
    for &(ptr, rec, code) in records.iter() {
        let tag = ReservedTag::Code.tag();
        let absent = match lent.tag_of(&ptr) {
            Ok(None) => true,
            Ok(Some(_)) => false,
            Err(LentError::PointerTag { .. }) => match lent.pointed(tag, &ptr) {
                Ok(Some(_)) => false,
                Ok(None) | Err(LentError::TargetGone { .. }) => true,
                Err(err) => return Err(store_error(err)),
            },
            Err(err) => {
                bstd::error::ignored(err, Ignore::FleetStoreErrorTranslated);
                return Err("fleet cache could not inspect an optimized record key");
            }
        };
        if absent {
            lent.put(&rec, Namespace::LOCAL, tag, code).map_err(store_error)?;
            lent.point(tag, &ptr, &rec).map_err(store_error)?;
            warmed.push(ptr);
            stats.code_record_hits += 1;
        }
    }
    let tag = ReservedTag::Drive.tag();
    lent.put(&pgo_rec, Namespace::LOCAL, tag, pgo).map_err(store_error)?;
    lent.point(tag, &program, &pgo_rec).map_err(store_error)?;
    stats.pgo_hits += 1;
    Ok(())
}

#[cfg(any(test, feature = "publish"))]
fn seal_fleet_pgo<'a, D: Driver>(
    signer: &blaze_remote::Signer,
    lent: &Lent<D, StoreAlloc>,
    snapshot: ContentId,
    pgo_rec: CasKey,
    pairs: &[(CasKey, CasKey)],
    alloc: Alloc<'a>,
) -> Result<Vec<blaze_remote::read::Sealed<'a>, Alloc<'a>>, &'static str> {
    let lookup_error = |err: LentError| {
        bstd::error::ignored(err, Ignore::FleetStoreErrorTranslated);
        "fleet publication record lookup failed"
    };
    let pgo = lent.get(&pgo_rec).map_err(lookup_error)?
        .ok_or("fleet PGO record disappeared")?.bytes;
    crate::pgo_store::verify_pgo_record(pgo_rec, pgo, alloc).map_err(|_| "fleet PGO failed verification")?;
    let mut keys = Vec::new_in(alloc);
    keys.extend_from_slice(pairs);
    keys.sort_unstable_by_key(|&(ptr, _)| ptr.0);
    keys.dedup_by_key(|(ptr, _)| ptr.0);
    let mut body = Vec::new_in(alloc);
    body.extend_from_slice(b"BZFLPG01");
    body.extend_from_slice(&u32::try_from(pgo.len()).map_err(|_| "fleet PGO is too large")?.to_le_bytes());
    body.extend_from_slice(&0u32.to_le_bytes());
    body.extend_from_slice(&pgo_rec.0.0);
    body.extend_from_slice(pgo);
    let mut count = 0u32;
    for (ptr, key) in keys {
        let Some(record) = lent.get(&key).map_err(lookup_error)? else { continue; };
        if record.tag != ReservedTag::Code.tag() || read_record(record.bytes).is_err() {
            continue;
        }
        let len = record.bytes.len();
        if count == 4096 || body.len() + 68 + len > (16 << 20) {
            break;
        }
        body.extend_from_slice(&ptr.0.0);
        body.extend_from_slice(&ContentId::of(OPT_CODE_REC_DOMAIN, record.bytes).0);
        body.extend_from_slice(&(len as u32).to_le_bytes());
        body.extend_from_slice(record.bytes);
        count += 1;
    }
    if count == 0 {
        return Ok(Vec::new_in(alloc));
    }
    body[12..16].copy_from_slice(&count.to_le_bytes());
    let reference = blaze_keyed::exec::RecordRef { key: snapshot, tag: ReservedTag::Drive.tag() };
    let segment = blaze_remote::segment::make(Namespace::PUBLIC, &[(reference, body.as_slice())], alloc)
        .map_err(|_| "fleet publication segment could not be sealed")?;
    blaze_remote::read::publish(Namespace::PUBLIC, lent.wall_ns(), signer, &[segment.as_slice()], 64, alloc)
        .map_err(|_| "fleet publication could not be signed")
}

#[cfg(feature = "publish")]
fn publish_fleet_pgo<D: Driver>(
    cx: &Cx,
    output: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    signer: &blaze_remote::Signer,
    lent: &Lent<D, StoreAlloc>,
    snapshot: ContentId,
    pgo_rec: CasKey,
    pairs: &[(CasKey, CasKey)],
    alloc: Alloc<'_>,
) -> Result<(), &'static str> {
    use blaze_remote::read::Object;

    let objects = seal_fleet_pgo(signer, lent, snapshot, pgo_rec, pairs, alloc)?;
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
    /// The persisted `BPG1` PGO profile could not be read or failed integrity verification (Rule 3).
    Pgo(crate::pgo_store::PgoStoreError),
    FleetJumpStart(&'static str),
    WarmPlan(&'static str),
    OptStore(LentError),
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
            OwnError::WarmPlan(error) => write!(f, "{rule}: could not prepare the cached program: {error}"),
            OwnError::OptStore(error) => write!(f, "{rule}: optimized code or scan epoch in the store: {error}"),
            OwnError::BootImage(error) => write!(f, "blaze run: warm boot image: {error}"),
            OwnError::Parent(error) => write!(f, "{error}"),
            OwnError::Loop(error) => write!(f, "{error}"),
            OwnError::Missing(missing) => write!(f, "{rule}: {missing}"),
            OwnError::NoLauncherFolder { exe } => write!(f, "{rule}: this binary's path `{exe}` has no folder, and `{LAUNCHER}` is looked for beside it"),
            OwnError::NotStarted { launcher, exe, there, error } => match there {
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
    let not_looked = |why: &dyn fmt::Display| Beside::NotLooked(std::boxed::Box::from(bstd::mem::format_in!(frame, "{why}").as_str()));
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
fn load_pgo_weights_into_table<'id, 'a, D: Driver, A: Allocator>(
    lent: &Lent<D, StoreAlloc>,
    pgo_key: Option<&CasKey>,
    tier_table: &mut SymbolTierTable<'id, '_>,
    brand_alloc: &BrandedAlloc<'id, A>,
    scratch: Alloc<'a>,
) -> Result<Option<CasKey>, OwnError> {
    let Some(key) = pgo_key else {
        return Ok(None);
    };
    let Some((rec_key, bytes)) = crate::pgo_store::load_pgo(lent, key).map_err(OwnError::Pgo)? else {
        return Ok(None);
    };
    let entries = crate::pgo_store::pgo_body_entries_in(bytes, scratch)
        .map_err(|why| OwnError::Pgo(crate::pgo_store::PgoStoreError::Decode(why)))?;
    for (sym, weight) in entries {
        tier_table.set_pgo_weight(brand_alloc, sym, weight);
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
    Ok(bstd::mem::format_in!(frame, "{folder}{sep}{LAUNCHER}"))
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

const WARM_META_PTR_DOMAIN: &str = "blaze-cli warm launch meta ptr 1";
const WARM_META_REC_DOMAIN: &str = "blaze-cli warm launch meta rec 1";
const SOTA_EPOCH_PTR_DOMAIN: &str = "blaze-cli sota scan epoch ptr 1";
const SOTA_EPOCH_REC_DOMAIN: &str = "blaze-cli sota scan epoch rec 1";
const WARM_ABI_DOMAIN: &str = "blaze-cli warm image target abi 1";
const WARM_PGO_DOMAIN: &str = "blaze-cli warm image pgo digest 1";
const WARM_META_LEN: usize = 164;

/// Compact persisted identity accompanying a `BZEX01` `WarmBootImage` (zero stored allocators).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct WarmLaunchMeta {
    pub(crate) manifest: [u8; 32],
    pub(crate) image: [u8; 32],
    pub(crate) identity: blaze_run::warm_reuse::WarmImageIdentity,
    pub(crate) closed_crates_digest: [u8; 32],
}

impl WarmLaunchMeta {
    pub(crate) fn encode(&self) -> [u8; WARM_META_LEN] {
        let mut out = [0u8; WARM_META_LEN];
        out[0..32].copy_from_slice(&self.identity.target_abi_digest);
        out[32..64].copy_from_slice(&self.identity.pgo_digest);
        out[64..68].copy_from_slice(&self.identity.sota_tier_epoch.to_le_bytes());
        out[68..100].copy_from_slice(&self.closed_crates_digest);
        out[100..132].copy_from_slice(&self.manifest);
        out[132..164].copy_from_slice(&self.image);
        out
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
        Some(WarmLaunchMeta {
            manifest: bytes.get(100..132)?.try_into().ok()?,
            image: bytes.get(132..164)?.try_into().ok()?,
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
    let Some(rec_key) = lent.pointed(tag, &ptr).map_err(OwnError::OptStore)? else {
        return Ok(SotaScanEpoch::INITIAL);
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
        let next = epoch.next()?;
        let (ptr, rec) = save_sota_scan_epoch(lent, shape, next)?;
        walked.extend_from_slice(&[ptr, rec]);
        return Ok(next);
    }
    let ptr = sota_epoch_ptr_key(shape);
    if let Some(rec) = lent.pointed(ReservedTag::Drive.tag(), &ptr).map_err(OwnError::OptStore)? {
        walked.extend_from_slice(&[ptr, rec]);
    }
    Ok(epoch)
}

fn load_warm_launch_meta<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    img_key: crate::boot_image::ImageKey,
) -> Option<(WarmLaunchMeta, (CasKey, CasKey))> {
    let ptr = warm_meta_ptr_key(img_key);
    let tag = ReservedTag::Drive.tag();
    let rec_key = match lent.pointed(tag, &ptr) {
        Ok(Some(k)) => k,
        Ok(None) => return None,
        Err(why) => {
            bstd::error::ignored(why, Ignore::WarmBootImageOptional);
            return None;
        }
    };
    let held = match lent.get(&rec_key) {
        Ok(Some(h)) => h,
        Ok(None) => return None,
        Err(why) => {
            bstd::error::ignored(why, Ignore::WarmBootImageOptional);
            return None;
        }
    };
    if CasKey(ContentId::of(WARM_META_REC_DOMAIN, held.bytes)) != rec_key {
        return None;
    }
    let meta = WarmLaunchMeta::decode(held.bytes)?;
    (meta.manifest == img_key.0.0).then_some((meta, (ptr, rec_key)))
}

pub(crate) fn save_warm_launch_meta<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    img_key: crate::boot_image::ImageKey,
    meta: WarmLaunchMeta,
) -> Option<(CasKey, CasKey)> {
    let ptr = warm_meta_ptr_key(img_key);
    let bytes = meta.encode();
    let rec = CasKey(blaze_ids::ContentId::of(WARM_META_REC_DOMAIN, &bytes));
    let tag = ReservedTag::Drive.tag();
    if let Err(why) = lent.put(&rec, Namespace::LOCAL, tag, &bytes) {
        bstd::error::ignored(why, Ignore::WarmBootImageOptional);
        return None;
    }
    if let Err(why) = lent.point(tag, &ptr, &rec) {
        bstd::error::ignored(why, Ignore::WarmBootImageOptional);
        return None;
    }
    Some((ptr, rec))
}

/// Computes deterministic target ABI digest for [`blaze_run::warm_reuse::WarmImageIdentity`].
pub(crate) fn warm_target_abi_digest(
    isa: Isa,
    features: u64,
    geom: crate::boot_image::Geometry,
    native_library: Option<[u8; 32]>,
) -> [u8; 32] {
    let os_byte: u8 = match isa.os {
        Os::MacOs => 1,
        Os::Linux => 2,
    };
    let mut h = Hasher::new(WARM_ABI_DOMAIN);
    h.update(&[os_byte, u8::from(isa.lse)]);
    h.update(&features.to_le_bytes());
    h.update(&geom.page_size.to_le_bytes());
    h.update(&geom.area_start.to_le_bytes());
    match native_library {
        Some(lib) => {
            h.update(&[1]);
            h.update(&lib);
        }
        None => {
            h.update(&[0]);
        }
    }
    h.finish().0
}

/// Computes deterministic PGO identity digest covering CAS `BPG1` record key, persisted home
/// `.blzpgo` digest, and optional external `--pgo-profile` digest.
pub(crate) fn warm_pgo_digest(
    bpg1_rec: Option<CasKey>,
    home_blzpgo_digest: Option<[u8; 32]>,
    external_blzpgo_digest: Option<[u8; 32]>,
) -> [u8; 32] {
    if bpg1_rec.is_none() && home_blzpgo_digest.is_none() && external_blzpgo_digest.is_none() {
        return [0u8; 32];
    }
    let mut h = Hasher::new(WARM_PGO_DOMAIN);
    match bpg1_rec {
        Some(k) => {
            h.update(&[1]);
            h.id(&k.0);
        }
        None => {
            h.update(&[0]);
        }
    }
    match home_blzpgo_digest {
        Some(d) => {
            h.update(&[1]);
            h.update(&d);
        }
        None => {
            h.update(&[0]);
        }
    }
    match external_blzpgo_digest {
        Some(d) => {
            h.update(&[1]);
            h.update(&d);
        }
        None => {
            h.update(&[0]);
        }
    }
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
        let ([name, verified], []) = held.bytes.as_chunks::<32>() else {
            return Err(OwnError::WarmPlan("invalid previous descriptor hint length"));
        };
        if ContentId::of(Self::RECORD, held.bytes) != rec.0 {
            return Err(OwnError::WarmPlan("previous descriptor hint digest mismatch"));
        }
        Ok(Some(Self { name: start_list::ListName::from_id(ContentId(*name)), verified: ContentId(*verified) }))
    }

    fn save<D: Driver>(self, lent: &Lent<D, StoreAlloc>, ptr: CasKey) -> Result<(), LentError> {
        let ids = [self.name.id().0, self.verified.0];
        let bytes = ids.as_flattened();
        let rec = CasKey(ContentId::of(Self::RECORD, bytes));
        let tag = ReservedTag::Drive.tag();
        lent.put(&rec, Namespace::LOCAL, tag, bytes)?;
        lent.point(tag, &ptr, &rec)?;
        Ok(())
    }
}

/// Indexed by launch descriptor. These rows only prioritize
/// speculative work. No key from this index can authorize code placement.
fn slot_index_ptr(name: start_list::ListName) -> CasKey {
    CasKey(ContentId::of("blaze-cli warm symbol index pointer 1", &name.id().0))
}

fn slot_index_keys<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    name: start_list::ListName,
) -> Result<Option<(CasKey, CasKey)>, LentError> {
    let ptr = slot_index_ptr(name);
    Ok(lent.pointed(ReservedTag::Drive.tag(), &ptr)?.map(|rec| (ptr, rec)))
}

fn slot_index<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    name: start_list::ListName,
) -> Result<Option<WarmSlotIndex<'_>>, LentError> {
    let Some((_, rec)) = slot_index_keys(lent, name)? else { return Ok(None) };
    let Some(held) = lent.get(&rec)? else { return Ok(None) };
    Ok(WarmSlotIndex::read(held.bytes))
}

fn persist_slot_index<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    name: start_list::ListName,
    rows: &mut [[u8; 68]],
) -> Result<(CasKey, CasKey), LentError> {
    rows.sort_unstable();
    let bytes = rows.as_flattened();
    let tag = ReservedTag::Drive.tag();
    let ptr = slot_index_ptr(name);
    let rec = CasKey(ContentId::of("blaze-cli warm symbol index record 1", bytes));
    lent.put(&rec, Namespace::LOCAL, tag, bytes)?;
    lent.point(tag, &ptr, &rec)?;
    Ok((ptr, rec))
}

/// Keep only slots requiring fresh CAS probes. The planner operates on baseline
/// keys here. An optimized override still needs all its dependencies checked.
fn plan_opt_probes<'id, A: Allocator>(
    previous: Option<PrevWarmImage<'_>>,
    cert: CertMatch,
    probes: &mut AVec<'_, CurrentSlotSpec>,
    identity: WarmImageIdentity,
    alloc: &BrandedAlloc<'id, A>,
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
            probes.extend(recompile.iter().chain(promote.iter()).map(|slot| CurrentSlotSpec {
                symbol_digest: slot.symbol_digest,
                code_key: slot.code_key,
                desired_tier: slot.tier,
            }));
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

/// Pure post-exit persistence decision for `run_own` (Rule 14, Rule 16, Rule 23).
///
/// On a trivial warm exit where an existing `Held::Today` `BZEX01` slab was reused verbatim and
/// zero new functions were compiled or promoted, skips synchronous `BZEX01` (2x), `BZTV`, and
/// `BPG3`/`BLZPGO01` writes and renews existing GC roots in O(1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PostExitPersistPlan {
    skip_boot_image_and_list: bool,
    skip_verified_cache: bool,
    skip_pgo_write: bool,
}

impl PostExitPersistPlan {
    #[expect(clippy::too_many_arguments, reason = "pure decision over run-exit facts for causal testing")]
    const fn decide(
        warm_boot_unchanged: bool,
        made: usize,
        observed_new_hot: bool,
        call_contexts_empty: bool,
        has_external_blzpgo: bool,
        hot_opt_symbols_empty: bool,
    ) -> Self {
        let zero_new_code = warm_boot_unchanged && made == 0;
        let skip_pgo_write = zero_new_code
            && !observed_new_hot
            && call_contexts_empty
            && !has_external_blzpgo
            && hot_opt_symbols_empty;
        Self {
            skip_boot_image_and_list: warm_boot_unchanged,
            skip_verified_cache: zero_new_code,
            skip_pgo_write,
        }
    }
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
) -> Option<[u8; 32]> {
    let geom = match crate::boot_image::Geometry::for_host() {
        Ok(g) => g,
        Err(why) => {
            bstd::error::ignored(why, Ignore::WarmBootImageOptional);
            return None;
        }
    };
    let held_bytes = match start_list::held(lent, pgo_keys.start_list()) {
        Ok(Some(b)) => b,
        Ok(None) => return None,
        Err(why) => {
            bstd::error::ignored(why, Ignore::WarmBootImageOptional);
            return None;
        }
    };
    let view = match start_list::read(held_bytes, alloc) {
        Ok(v) => v,
        Err(why) => {
            bstd::error::ignored(why, Ignore::WarmBootImageOptional);
            return None;
        }
    };
    let start_list::Held::Today(rows) = view.under(&today.certificate) else {
        return None;
    };
    let today_head = rows.head();
    if today_head.line.form == EntryForm::Comptime {
        return None;
    }
    let img_key = checked_opt_image_key(crate::boot_image::ImageKey::full(
        &today.certificate,
        today_head,
        held_bytes,
        geom,
        builder.isa,
        native_library,
    ));
    let (meta, _) = load_warm_launch_meta(lent, img_key)?;
    // Ensure the actual `BZEX01` image record is still live in CAS.
    let img_rec = match crate::boot_image::probe_cas(lent, img_key) {
        Ok(Some(r)) => r,
        Ok(None) => return None,
        Err(why) => {
            bstd::error::ignored(why, Ignore::WarmBootImageOptional);
            return None;
        }
    };
    let machine = if crate::store::TRUSTED_BUILDER {
        portable_opt_machine(builder.isa)
    } else {
        export_machine(builder.isa)
    };
    let bpg1_rec = pgo_key.and_then(|k| match crate::pgo_store::load_pgo(lent, k) {
        Ok(Some((r, _))) => Some(r),
        Ok(None) => None,
        Err(why) => {
            bstd::error::ignored(why, Ignore::WarmBootImageOptional);
            None
        }
    });
    // Only decline the speculative probe here. run_own reports epoch failures before launch.
    let sota_epoch = match load_sota_scan_epoch(lent, pgo_shape) {
        Ok(epoch) => epoch,
        Err(why) => {
            bstd::error::ignored(why, Ignore::WarmBootImageOptional);
            return None;
        }
    };
    let current_identity = blaze_run::warm_reuse::WarmImageIdentity {
        target_abi_digest: warm_target_abi_digest(builder.isa, machine.features, geom, native_library),
        pgo_digest: warm_pgo_digest(bpg1_rec, home_blzpgo_digest, external_blzpgo_digest),
        sota_tier_epoch: sota_epoch.0,
    };
    let decision = decide_today_warm_launch(Some(meta), img_key, img_rec, current_identity);
    (decision == CheckpointDelta::Unchanged).then_some(meta.closed_crates_digest)
}

/// Runs the root package `package` in a process of its own under the lazy parent: the
/// program's status. See the module's doc. `builder` is what its records are made for
/// (run_parent.rs `builder_for`: the edition, the profile's overflow checks and panic strategy,
/// the code builder's identity). `front` makes the front end on demand (run_parent.rs
/// `CommandFront`: the names records and the body ids, each made on the first need of it).
/// `lent` is the command's one store (main.rs opens it before the request and commits it after
/// the answer): the program's code entries are found in it and put into it
/// ([`crate::code_store::HomeCodeStore`]), so the next `blaze run` finds what this one made.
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
    package: &str,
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
    let base_producer = builder.producer;
    let base_start_list = today.name;
    let mut active_pgo_keys = *pgo_keys;
    active_pgo_keys.apply_to(&mut builder, &mut today);
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    with_brand(move |brand| {
        let brand_alloc = BrandedAlloc::new(alloc, brand);
        let pre_front_t0 = launch.clock.now().since_start();
        let pre_front_span = cx.span("program_run: pre_front");
        let toolchain = builder.toolchain;
        // Trusted builders compile portable opt features so R2-published `Namespace::PUBLIC` code
        // runs on every machine of the target OS/ISA; developer runs target full host-native features
        // while still hitting portable R2-fetched opt records via `load_opt_cas_for_machine`.
        let machine = if crate::store::TRUSTED_BUILDER {
            portable_opt_machine(builder.isa)
        } else {
            export_machine(builder.isa)
        };
        let mut fleet_stats = FleetJumpStartStats::default();
        let mut fleet_warmed = Vec::new_in(alloc);
        let mut fleet_hydrated = false;
        if let Some(program) = overrides.pgo_key
            && crate::pgo_store::load_pgo(lent, &program).map_err(OwnError::Pgo)?.is_none()
        {
            let pulled = FLEET_ORIGIN.with(|slot| {
                let origin = slot.borrow();
                let Some(origin) = origin.as_ref() else { return Ok(false); };
                let mut pull = |features| {
                    let key = fleet_snapshot_key(program, builder.isa, features);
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
                Err(why) if overrides.is_remote => return Err(OwnError::FleetJumpStart(why)),
                Err(why) => {
                    fleet_stats.rejected_untrusted = fleet_stats.rejected_untrusted.max(1);
                    err.line(cx, format_args!("blaze run fleet PGO: {why} ({fleet_stats})")).map_err(OwnError::Out)?;
                    return Err(OwnError::FleetJumpStart(why));
                }
            }
        }
        // Only derive/apply witness specialization keys via `PgoKeyBundle` when fleet jump-start
        // hydrated a fresh PGO record or the pre-derived `PgoKeyBundle` has active specializations.
        // Empty plans keep `(builder.producer, today.name)` 100% unmutated by construction.
        if (fleet_hydrated || active_pgo_keys.has_specializations())
            && let Some(key) = overrides.pgo_key
        {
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
        let producer_id = crate::producers::lto_producer_id(&builder);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let front = TierUpFront::new(front, lent, builder.isa, machine, producer_id, alloc);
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
        let previous = if held.is_none() && let Some(ptr) = hint_ptr() {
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
        let list = match candidate.map(|bytes| start_list::read(bytes, alloc)) {
            None => None,
            Some(Ok(view)) if previous.is_some() => match view.under(&today.certificate) {
                other @ start_list::Held::Other(_) => Some(other),
                start_list::Held::Today(_) => None,
            },
            Some(Ok(view)) => {
                // Seed pure `(CodeKey -> RecordId)` hash-skip memo before pre-placement/lazy resolution.
                let held_list = view.under(&today.certificate);
                if matches!(held_list, start_list::Held::Today(_)) {
                    for (key, record) in view.content_record_ids() {
                        lazy.seed_key_record(key, record);
                    }
                }
                Some(held_list)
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
            Err(why) => {
                bstd::error::ignored(why, Ignore::WarmBootImageOptional);
                None
            }
        };
        let mut boot_image_record: Option<CasKey> = None;
        let mut boot_image_reused = false;
        let mut boot_image_keys: Vec<(blaze_ids::ContentId, CasKey), _> = Vec::new_in(alloc);
        let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
            t.drop_with(&brand_alloc);
        });
        let mut pre_opt_cas_keys: Vec<(CasKey, CasKey), _> = Vec::new_in(alloc);
        let shared = heap.shared();
        let startup_avail_cores = host.cores().get().min(cx.workers() as usize);
        let startup_jit_config =
            JitConfig::for_cores(startup_avail_cores, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
        let spec_limit = startup_jit_config.max_speculative_queued;
        // Load persisted cross-run `BPG1` PGO hot-set weights (if present) directly into
        // `tier_table`; refuse corrupt `BPG1` records explicitly (Rule 3).
        let existing_pgo_rec = load_pgo_weights_into_table(
            lent,
            overrides.pgo_key.as_ref(),
            &mut tier_table,
            &brand_alloc,
            alloc,
        )?;
        // Load persisted home `.blzpgo` and optional `--pgo-profile <path.blzpgo>` via
        // `blaze_lir::portable_pgo::{decode_blzpgo, project_weights}` and merge into `tier_table`.
        let existing_home_blzpgo = match overrides.pgo_shape {
            Some(shape) => match crate::pgo_store::load_home_blzpgo(cx, fs, home_root, shape, frame) {
                Ok(found) => found,
                Err(why) => {
                    bstd::error::ignored(why, Ignore::WarmBootImageOptional);
                    None
                }
            },
            None => None,
        };
        let mut home_blzpgo_digest: Option<[u8; 32]> = None;
        if let Some(ref raw_home) = existing_home_blzpgo {
            if let Ok(verified) = blaze_lir::portable_pgo::decode_blzpgo(raw_home.as_slice()) {
                home_blzpgo_digest = Some(verified.digest());
                if let Ok(entries) = crate::pgo_store::project_blzpgo_body_weights(
                    raw_home.as_slice(),
                    blaze_lir::portable_pgo::SourceBucketWeights::DEFAULT,
                    alloc,
                ) {
                    for (sym, weight) in entries {
                        if weight > tier_table.pgo_weight(&sym) {
                            tier_table.set_pgo_weight(&brand_alloc, sym, weight);
                        }
                    }
                }
            }
        }
        if let Some(ext_bytes) = overrides.external_blzpgo {
            let entries = crate::pgo_store::project_blzpgo_body_weights(
                ext_bytes,
                blaze_lir::portable_pgo::SourceBucketWeights::DEFAULT,
                alloc,
            )
            .map_err(|e| {
                OwnError::Pgo(crate::pgo_store::PgoStoreError::Portable(
                    crate::pgo_store::portable_pgo_error_label(e),
                ))
            })?;
            for (sym, weight) in entries {
                if weight > tier_table.pgo_weight(&sym) {
                    tier_table.set_pgo_weight(&brand_alloc, sym, weight);
                }
            }
        }
        let sota_epoch = load_sota_scan_epoch(lent, overrides.pgo_shape)?;
        let active_pgo_digest = warm_pgo_digest(
            existing_pgo_rec,
            home_blzpgo_digest,
            overrides.external_blzpgo_digest,
        );
        let mut startup_spec_jobs: AVec<'_, (run_parent::PooledJob, u64)> = Vec::new_in(alloc);
        let mut startup_ready_cached: AVec<'_, ([u8; 32], u64)> = Vec::new_in(alloc);
        let native_library = native.map(|send| send.library.0);
        let mut today_warm_key: Option<crate::boot_image::ImageKey> = None;
        let head = match list {
            Some(start_list::Held::Today(rows)) => {
                listed = run_parent::ListHeld::Today;
                let today_head = rows.head();
                let mut hit = false;
                if today_head.line.form != EntryForm::Comptime
                    && let (Some(geom), Some(held_bytes)) = (boot_geom, held)
                {
                    let img_key = checked_opt_image_key(crate::boot_image::ImageKey::full(
                        &today.certificate,
                        today_head,
                        held_bytes,
                        geom,
                        builder.isa,
                        native_library,
                    ));
                    let current_identity = blaze_run::warm_reuse::WarmImageIdentity {
                        target_abi_digest: warm_target_abi_digest(
                            builder.isa,
                            machine.features,
                            geom,
                            native_library,
                        ),
                        pgo_digest: active_pgo_digest,
                        sota_tier_epoch: sota_epoch.0,
                    };
                    with alloc = alloc {
                        placed.extend_from_iter(rows.groups());
                    }
                    let extent = crate::boot_image::find_and_materialize(cx, &extent_dir, lent, img_key)
                        .map_err(OwnError::BootImage)?;
                    let existing = mapped_image(extent.as_ref(), today_head.line.symbol.0, geom, false)?;
                    let loaded = existing.as_ref().and_then(|(keys, _)| {
                        load_warm_launch_meta(lent, img_key)
                            .filter(|(m, _)| m.image == keys.record.0.0)
                    });
                    let (checkpoint, mut meta_keys) = match loaded {
                        Some((meta, keys)) => (Some(meta), Some(keys)),
                        None => (None, None),
                    };
                    let mut probes = Vec::new_in(alloc);
                    let mut previous = Vec::new_in(alloc);
                    let mut base_keys: ByHash<[u8; 32], [u8; 32], Alloc<'_>> = ByHash::new_in(alloc);
                    if checkpoint.is_none_or(|m| m.identity != current_identity) {
                        // Tier policy changed or is unknown. Every baseline slot is a
                        // candidate for a fresh optimized record, including cold slots.
                        for group in placed.iter() {
                            let row = group.code();
                            let symbol_digest = row.symbol.0;
                            let code_key = row.key.0.0;
                            if base_keys.insert(symbol_digest, code_key).is_none() {
                                probes.push(CurrentSlotSpec { symbol_digest, code_key, desired_tier: PlacedTier::Sota });
                                if checkpoint.is_some() {
                                    previous.push(PlacedSlotRecord {
                                        symbol_digest, code_key, tier: PlacedTier::Fast, sota_scanned: false,
                                    });
                                }
                            }
                        }
                    }
                    if plan_opt_probes(
                        checkpoint.map(|m| PrevWarmImage { identity: m.identity, slots: previous.as_slice() }),
                        CertMatch::Today,
                        &mut probes,
                        current_identity,
                        &brand_alloc,
                    )? {
                        let mut pre_opt: ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
                        let mut opt_sig_entries = with alloc = alloc { Scratch::new() };
                        let mut val_scratch: AVec<'_, u8> = Vec::new_in(alloc);
                        let mut scan_complete = true;
                        for probe in probes.iter() {
                            match load_opt_cas_for_machine_with_deps(
                                lent,
                                probe.symbol_digest,
                                probe.code_key,
                                builder.isa,
                                machine.features,
                                |s| base_keys.get(s).copied(),
                                &mut pre_opt_cas_keys,
                                alloc,
                            ) {
                                Ok(Some((p, r, opt_bytes))) => {
                                    if let Some(values) = resolve_opt_values_slice(
                                        &mut lazy,
                                        probe.symbol_digest,
                                        opt_bytes,
                                        |target| base_keys.contains_key(&target.0),
                                        frame,
                                        &mut val_scratch,
                                    ) {
                                        let rec_id = blaze_blake3::hash(opt_bytes);
                                        pre_opt_cas_keys.push((p, r));
                                        with alloc = alloc {
                                            opt_sig_entries.push((probe.symbol_digest, rec_id));
                                        }
                                        pre_opt.insert(
                                            probe.symbol_digest,
                                            OptOverride { record_id: rec_id, code_bytes: opt_bytes, values },
                                        );
                                    }
                                }
                                Ok(None) => {}
                                Err(why) => {
                                    scan_complete = false;
                                    bstd::error::ignored(why, Ignore::OptionalOptCas);
                                }
                            }
                        }
                        let new_opt_count = u32::try_from(opt_sig_entries.len()).unwrap_or(u32::MAX);
                        let new_opt_digest = opt_digest_of(&mut opt_sig_entries);
                        let opt_changed = existing.as_ref().is_none_or(|(_, v)| {
                            v.header.opt_slot_count != new_opt_count || v.header.opt_digest != new_opt_digest
                        });
                        if scan_complete && opt_changed && !placed.is_empty() {
                            let (img_front, img_store) = lazy.image_sources();
                            let opt_arg = (!pre_opt.is_empty()).then_some(&pre_opt);
                            let mut img_buf = Vec::new_in(alloc);
                            match crate::boot_image::build_from_today_groups_with_opt(
                                today_head,
                                placed.as_slice(),
                                img_front,
                                img_store,
                                opt_arg,
                                None,
                                geom,
                                false,
                                alloc,
                                &mut img_buf,
                            ) {
                                Ok(true) => match crate::boot_image::ImageView::read(img_buf.as_slice()) {
                                    Ok(view)
                                        if view.header.entry_symbol == today_head.line.symbol.0
                                            && view.header.geometry == geom =>
                                    {
                                        let saved: Result<crate::boot_image::ImageKeys, crate::boot_image::BootImageError> = (|| {
                                            let keys = crate::boot_image::save_cas(lent, img_key, img_buf.as_slice())?;
                                            crate::boot_image::materialize_record(cx, &extent_dir, keys.record, img_buf.as_slice())?;
                                            Ok(keys)
                                        })();
                                        match saved {
                                            Ok(keys) => {
                                                record_loaded_slot_flags(&view, &mut tier_table, &brand_alloc);
                                                needs.load_boot_image(&view, placed.as_slice()).map_err(OwnError::Parent)?;
                                                lazy.note_boot_image_loaded(placed.as_slice());
                                                boot_image_keys.extend_from_slice(&img_key.rooted(keys.all()));
                                                if let Some((mp, mr)) = save_warm_launch_meta(
                                                    lent,
                                                    img_key,
                                                    WarmLaunchMeta {
                                                        manifest: img_key.0.0,
                                                        image: keys.record.0.0,
                                                        identity: current_identity,
                                                        closed_crates_digest,
                                                    },
                                                ) {
                                                    boot_image_keys.extend_from_slice(&img_key.rooted([mp, mr]));
                                                }
                                                today_warm_key = Some(img_key);
                                                boot_image_record = Some(keys.record);
                                                hit = true;
                                            }
                                            Err(why) => return Err(OwnError::BootImage(why)),
                                        }
                                    }
                                    Ok(_) => return Err(OwnError::WarmPlan("rebuilt image disagrees with today's entry or geometry")),
                                    Err(why) => return Err(OwnError::BootImage(why)),
                                },
                                Ok(false) => {}
                                Err(why) => return Err(OwnError::BootImage(why)),
                            }
                        } else if scan_complete && !opt_changed && let Some((keys, _)) = existing.as_ref() {
                            // Scanned SOTA CAS and confirmed existing image matches this epoch:
                            // persist `WarmLaunchMeta` so future unchanged reruns take `DirectMmap`
                            // with zero SOTA CAS rescan even when `opt_slot_count == 0`.
                            if let Some(refreshed) = save_warm_launch_meta(
                                lent,
                                img_key,
                                WarmLaunchMeta {
                                    manifest: img_key.0.0,
                                    image: keys.record.0.0,
                                    identity: current_identity,
                                    closed_crates_digest,
                                },
                            ) {
                                meta_keys = Some(refreshed);
                            }
                        }
                    }
                    if !hit && let Some((keys, view)) = existing {
                        record_loaded_slot_flags(&view, &mut tier_table, &brand_alloc);
                        needs.load_boot_image(&view, placed.as_slice()).map_err(OwnError::Parent)?;
                        lazy.note_boot_image_loaded(placed.as_slice());
                        boot_image_keys.extend_from_slice(&img_key.rooted(keys.all()));
                        // Root replacement must retain the exact checkpoint we verified, even
                        // when unchanged reuse skipped publication or a refresh failed.
                        if let Some((ptr, rec)) = meta_keys {
                            boot_image_keys.extend_from_slice(&img_key.rooted([ptr, rec]));
                        }
                        today_warm_key = Some(img_key);
                        boot_image_record = Some(keys.record);
                        boot_image_reused = true;
                        hit = true;
                    }
                }
                if hit {
                    if let Some(send) = native {
                        needs.tell_native_lazy(send.library, send.words, &mut ahead).map_err(OwnError::Parent)?;
                    }
                    today_head
                } else {
                    placed.clear();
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
                        let closed_key = checked_opt_image_key(crate::boot_image::ImageKey::closed_prefix(
                            closed_crates_digest,
                            fresh_head,
                            closed_groups.as_slice(),
                            geom,
                            builder.isa,
                            native_library,
                        ));
                        let extent = crate::boot_image::find_and_materialize(cx, &extent_dir, lent, closed_key)
                            .map_err(OwnError::BootImage)?;
                        if let Some((keys, view)) = mapped_image(extent.as_ref(), fresh_head.line.symbol.0, geom, true)? {
                            record_loaded_slot_flags(&view, &mut tier_table, &brand_alloc);
                            needs.load_boot_image(&view, closed_groups.as_slice()).map_err(OwnError::Parent)?;
                            with alloc = alloc {
                                placed.extend_from_slice(closed_groups.as_slice());
                            }
                            lazy.note_boot_image_loaded(placed.as_slice());
                            boot_image_keys.extend_from_slice(&closed_key.rooted(keys.all()));
                            boot_image_record = Some(keys.record);
                            hit_head = Some(fresh_head);
                        }
                    }
                    if hit_head.is_none() {
                        let index = match slot_index(lent, previous.map_or(today.name, |hint| hint.name)) {
                            Ok(index) => index,
                            Err(why) => {
                                bstd::error::ignored(why, Ignore::WarmBootImageOptional);
                                None
                            }
                        };
                        let mut frontier = Vec::new_in(alloc);
                        frontier.push(WireSymbol(fresh_head.line.symbol.0));
                        if let Some(index) = index {
                            let mut hot = Vec::new_in(alloc);
                            tier_table.for_each(&mut |sym, weight| {
                                if weight >= crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD
                                    && sym != fresh_head.line.symbol.0
                                    && let Some((slot, _)) = index.lookup(&sym)
                                {
                                    hot.push((core::cmp::Reverse(weight), slot, sym));
                                }
                            });
                            hot.sort_unstable();
                            frontier.extend(hot.iter().take(spec_limit).map(|&(_, _, sym)| WireSymbol(sym)));
                        }
                        let mut closed_placed: Vec<([u8; 32], crate::run_ids::Runnable, CodeKey), _> =
                            Vec::with_capacity_in(closed_groups.len(), alloc);
                        let mut closed_statics: Vec<[u8; 32], _> = Vec::new_in(alloc);
                        for g in closed_groups.iter() {
                            closed_placed.push((g.code().symbol.0, crate::run_ids::Runnable::listed(g), g.code().key));
                            for d in g.view().data() {
                                closed_statics.push(d.symbol.0);
                            }
                        }
                        let unchanged_ws = match lazy.collect_unchanged_workspace_groups(
                            frontier.as_slice(),
                            closed_placed.as_slice(),
                            closed_statics.as_slice(),
                            alloc,
                        ) {
                            Ok(groups) => groups,
                            Err(why) => {
                                bstd::error::ignored(why, Ignore::WarmBootImageOptional);
                                Vec::new_in(alloc)
                            }
                        };

                        if !unchanged_ws.is_empty() {
                            // Build a combined opt-first `BZEX01` slab containing closed groups +
                            // unchanged workspace overlay groups; edited functions stay stubbed.
                            let mut combined_owned: Vec<crate::run_parent::OwnedGroup<'_>, _> =
                                Vec::with_capacity_in(closed_groups.len() + unchanged_ws.len(), alloc);
                            let mut overlay_hash = Hasher::new("blaze-cli warm boot overlay key 1");
                            for g in closed_groups.iter() {
                                let v = g.view();
                                let mut data = Vec::new_in(alloc);
                                data.extend(v.data());
                                let mut named = Vec::new_in(alloc);
                                named.extend(v.named());
                                let mut values = Vec::new_in(alloc);
                                for chunk in v.values() {
                                    values.extend_from_slice(chunk);
                                }
                                let code = g.code();
                                overlay_hash.part(&code.symbol.0).part(&code.key.0.0).part(&code.record.0);
                                combined_owned.push(crate::run_parent::OwnedGroup { data, named, values, code });
                            }
                            for (og, _) in unchanged_ws.iter() {
                                let code = og.code;
                                overlay_hash.part(&code.symbol.0).part(&code.key.0.0).part(&code.record.0);
                            }
                            let overlay_tag = overlay_hash.finish();
                            let overlay_key = checked_opt_image_key(crate::boot_image::ImageKey::full(
                                &today.certificate,
                                fresh_head,
                                &overlay_tag.0,
                                geom,
                                builder.isa,
                                native_library,
                            ));
                            let mut base_keys: ByHash<[u8; 32], [u8; 32], Alloc<'_>> =
                                ByHash::with_capacity_in(combined_owned.len() + unchanged_ws.len(), alloc);
                            for code in combined_owned.iter().map(|og| og.code)
                                .chain(unchanged_ws.iter().map(|(og, _)| og.code))
                            {
                                base_keys.insert(code.symbol.0, code.key.0.0);
                            }
                            let mut pre_opt: ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
                            let mut val_scratch: AVec<'_, u8> = Vec::new_in(alloc);
                            // Only the verified overlay can supply code. Project the index
                            // onto that frontier to schedule changed and hot overrides.
                            let identity = WarmImageIdentity {
                                target_abi_digest: warm_target_abi_digest(builder.isa, machine.features, geom, native_library),
                                pgo_digest: active_pgo_digest,
                                sota_tier_epoch: sota_epoch.0,
                            };
                            let mut probes = Vec::new_in(alloc);
                            let mut previous = Vec::new_in(alloc);
                            for symbol in frontier.iter() {
                                let Some(&code_key) = base_keys.get(&symbol.0) else { continue };
                                let hot = tier_table.pgo_weight(&symbol.0) >= crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD;
                                probes.push(CurrentSlotSpec {
                                    symbol_digest: symbol.0,
                                    code_key,
                                    desired_tier: if hot { PlacedTier::Sota } else { PlacedTier::Fast },
                                });
                                if let Some(row) = index.and_then(|idx| idx.baseline(symbol.0)) {
                                    previous.push(row);
                                }
                            }
                            plan_opt_probes(
                                index.map(|_| PrevWarmImage { identity, slots: previous.as_slice() }),
                                CertMatch::Other,
                                &mut probes,
                                identity,
                                &brand_alloc,
                            )?;
                            for probe in probes.iter() {
                                let symbol = WireSymbol(probe.symbol_digest);
                                let key = probe.code_key;
                                match load_opt_cas_for_machine_with_deps(
                                    lent,
                                    symbol.0,
                                    key,
                                    builder.isa,
                                    machine.features,
                                    |s| base_keys.get(s).copied(),
                                    &mut pre_opt_cas_keys,
                                    alloc,
                                ) {
                                    Ok(Some((p, r, opt_bytes))) => {
                                        if let Some(values) = resolve_opt_values_slice(
                                            &mut lazy,
                                            symbol.0,
                                            opt_bytes,
                                            |target| base_keys.contains_key(&target.0),
                                            frame,
                                            &mut val_scratch,
                                        ) {
                                            pre_opt_cas_keys.push((p, r));
                                            pre_opt.insert(
                                                symbol.0,
                                                OptOverride {
                                                    record_id: blaze_blake3::hash(opt_bytes),
                                                    code_bytes: opt_bytes,
                                                    values,
                                                },
                                            );
                                        }
                                    }
                                    Ok(None) => {}
                                    Err(why) => bstd::error::ignored(why, Ignore::OptionalOptCas),
                                }
                            }
                            let opt_arg = (!pre_opt.is_empty()).then_some(&pre_opt);
                            let (img_front, img_store) = lazy.image_sources();
                            let mut img_buf = Vec::new_in(alloc);
                            let mut combined_groups = Vec::with_capacity_in(combined_owned.len() + unchanged_ws.len(), alloc);
                            for og in combined_owned.iter() {
                                combined_groups.push(og.as_group());
                            }
                            for (og, _) in unchanged_ws.iter() {
                                combined_groups.push(og.as_group());
                            }
                            match crate::boot_image::build_from_groups_with_opt(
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
                            ) {
                                Ok(true) => match crate::boot_image::ImageView::read(img_buf.as_slice()) {
                                    Ok(view)
                                        if view.header.entry_symbol == fresh_head.line.symbol.0
                                            && view.header.geometry == geom =>
                                    {
                                        let saved: Result<crate::boot_image::ImageKeys, crate::boot_image::BootImageError> = (|| {
                                            let keys = crate::boot_image::save_cas(lent, overlay_key, img_buf.as_slice())?;
                                            crate::boot_image::materialize_record(cx, &extent_dir, keys.record, img_buf.as_slice())?;
                                            Ok(keys)
                                        })();
                                        match saved {
                                            Ok(keys) => {
                                                record_loaded_slot_flags(&view, &mut tier_table, &brand_alloc);
                                                needs.load_boot_image_groups(&view, combined_groups.iter().copied()).map_err(OwnError::Parent)?;
                                                with alloc = alloc {
                                                    placed.extend_from_slice(closed_groups.as_slice());
                                                }
                                                lazy.note_boot_image_loaded(placed.as_slice());
                                                lazy.note_boot_image_overlay_loaded(unchanged_ws.as_slice());
                                                boot_image_keys.extend_from_slice(&overlay_key.rooted(keys.all()));
                                                boot_image_record = Some(keys.record);
                                                hit_head = Some(fresh_head);
                                            }
                                            Err(why) => return Err(OwnError::BootImage(why)),
                                        }
                                    }
                                    Ok(_) => return Err(OwnError::WarmPlan("overlay disagrees with today's entry or geometry")),
                                    Err(why) => return Err(OwnError::BootImage(why)),
                                },
                                Ok(false) => {}
                                Err(why) => return Err(OwnError::BootImage(why)),
                            }
                        }
                    }
                }
            }
            let resolved = match hit_head {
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
            };
            if resolved.line.form != EntryForm::Comptime && tier_table.has_pgo_weights() {
                let _ = lazy.prewarm_pgo_frontier(
                    None,
                    placed.as_slice(),
                    Some(&*tier_table as &dyn PgoWeights),
                    spec_limit,
                    shared,
                    &mut startup_spec_jobs,
                    &mut startup_ready_cached,
                );
            }
            resolved
        }
        None => {
            if let Some(send) = native {
                needs.tell_native(send.library, send.words, &mut ahead).map_err(OwnError::Parent)?;
            }
            let h = run_parent::ahead_of(None, &mut lazy, &mut needs, &mut placed, &mut ahead).map_err(OwnError::Parent)?;
            if h.line.form != EntryForm::Comptime && tier_table.has_pgo_weights() {
                lazy.make_by(run_parent::Codes::Pooled);
                let _ = lazy.prewarm_pgo_frontier(
                    None,
                    placed.as_slice(),
                    Some(&*tier_table as &dyn PgoWeights),
                    spec_limit,
                    shared,
                    &mut startup_spec_jobs,
                    &mut startup_ready_cached,
                );
            }
            h
        }
    };
    if head.line.form != EntryForm::Comptime {
        for &(sym, _weight) in startup_ready_cached.iter() {
            let _ = needs
                .publish_unsolicited(SpeculatedSym(WireSymbol(sym)), &mut lazy, &mut ahead)
                .map_err(OwnError::Parent)?;
        }
    }
    let line = head.line;
    let entry = bstd::mem::format_in!(frame, "{line}");
    // 3. Resolve the binary and start it from the same decision. A grant wire only
    // takes effect at process startup, including a remote checkout's empty grant set.
    let route = launch_route(line.form, cx.is_simulated(), grants_wire);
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
    let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(frame);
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
    let boot_image_path = boot_image_record.map(|record| {
        let name_buf = crate::boot_image::record_file_name(record);
        let name = core::str::from_utf8(&name_buf).expect("ASCII boot image filename");
        let rel = bstd::mem::format_in!(frame, "{}/{name}", blaze_paths::home::EXTENTS);
        home_root.format_subpath(rel.as_str(), frame)
    });
    let boot_image_digest = boot_image_record.map(|record| {
        bstd::mem::format_in!(frame, "{}", blaze_hex::Hex(&record.0.0))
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
        Some(bstd::mem::format_in!(
            frame,
            "{}-{}",
            package,
            blaze_hex::Hex(&cert[..4]),
        ))
    } else {
        None
    };
    let telem_path = run_stem.as_ref().map(|stem| {
        let rel = bstd::mem::format_in!(frame, "{}/{}.telem", blaze_paths::home::RUN, stem.as_str());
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
        let body = bstd::mem::format_in!(
            frame,
            "{{\"id\":\"{}\",\"package\":\"{}\",\"command\":\"blaze run\",\"status\":\"running\",\"exit_code\":null,\"errors\":0,\"warnings\":0,\"reached\":{},\"found\":{},\"made\":0,\"placed\":{},\"resolved\":0,\"frontend_built\":\"pending\",\"recompile_reason\":\"{}\",\"phases\":[]}}\n",
            stem.as_str(),
            package,
            placed.len(),
            placed.len(),
            placed.len(),
            reason,
        );
        let name = bstd::mem::format_in!(frame, "{}.build.json", stem.as_str());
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
    // Non-comptime runs opt into background opt tier-up (`TierUpDown::Enable` appended after
    // any `Down::Native`, `Down::Personality`, and start-list pre-placements).
    let mut opt_cas_keys: Vec<(CasKey, CasKey), Alloc<'_>> = Vec::new_in(alloc);
    let mut blzlir_cas_keys: Vec<CasKey, Alloc<'_>> = Vec::new_in(alloc);
    let mut pending_typed_batches: Vec<WorkerTypedBatch, SharedAlloc<'static>> = Vec::new_in(shared);
    let mut pending_dep_air: Vec<DepBodyIrRecord, SharedAlloc<'static>> = Vec::new_in(shared);
    let mut hit_program_air: AVec<'_, CasKey> = Vec::new_in(alloc);
    drop(pre_front_span);
    let jit_loop_t0 = launch.clock.now().since_start();
    let pre_front_ms = u64::try_from(jit_loop_t0.saturating_sub(pre_front_t0).as_millis()).unwrap_or(u64::MAX);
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
            let mut enable_buf: AVec<'_, u8> = Vec::new_in(alloc);
            let max_inflight = u32::try_from(MAX_INFLIGHT_TIERUP).unwrap_or(u32::MAX);
            let enable_msg = TierUpDown::Enable { threshold: TIER_UP_CALL_THRESHOLD, max_inflight };
            if enable_msg.encode(0, &mut enable_buf).is_ok() {
                ahead.extend_from_slice(enable_buf.as_slice());
            }
            let mut live_session = if launch.live {
                match crate::hot_reload::LiveReloadSession::open(std::path::Path::new("."), heap) {
                    Ok(session) => {
                        let _ = launch.err.line(
                            &cx,
                            format_args!(
                                "[blaze live] watching {} path(s) — save any .rs file to hot-reload (Ctrl-C to exit)",
                                session.watched_count()
                            ),
                        );
                        Some(session)
                    }
                    Err(why) => {
                        let _ = launch.err.line(&cx, format_args!("{why}"));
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
            let ran = run_program_tiered(
                &cx,
                env,
                launch.out,
                launch.err,
                launch.clock,
                &spawner,
                &started,
                route,
                #[cfg(any(
                    all(target_os = "macos", target_arch = "aarch64"),
                    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
                    all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
                ))]
                &inproc,
                &mut needs,
                &mut lazy,
                &ahead,
                lent,
                &builder,
                machine,
                &tier_arena,
                procs,
                host.cores().get(),
                heap,
                &mut startup_spec_jobs,
                &mut tier_table,
                &brand_alloc,
                &mut opt_cas_keys,
                &mut blzlir_cas_keys,
                &mut pending_typed_batches,
                &mut pending_dep_air,
                &mut hit_program_air,
                live_session.as_mut(),
                alloc,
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
        tier_table.loaded_opt_len().saturating_add(lazy.image_sources().0.loaded_opt_count()),
    )
    .unwrap_or(u32::MAX);
    let opt_promoted = u32::try_from(tier_table.promoted_len()).unwrap_or(u32::MAX);
    *counted = Some(run_parent::RunTally {
        codes: tally,
        start: start_tally,
        lowerings: lazy.lowering_counts(),
        walk: lazy.walk_counts(),
        telemetry: files,
        boot_image_hit: boot_image_path.is_some(),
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
            Some(code) => bstd::mem::format_in!(frame, "{code}"),
            None => bstd::mem::format_in!(frame, "null"),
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
        let body = bstd::mem::format_in!(
            frame,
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
        );
        let name = bstd::mem::format_in!(frame, "{}.build.json", stem.as_str());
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
                let leaf = bstd::mem::format_in!(frame, "{}{ext}", stem.as_str());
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
            Some(spot) if spot.placed == blaze_launch::wire::fault::Placed::Code => Some(lazy.read_record(&spot.record, &mut struck_in).map(|()| struck_in.as_slice())),
            _ => None,
        };
        crate::run_fault::report(fault, &mut lazy, record)
    });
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
    // 100% warm hit fast path: when an existing `Held::Today` `BZEX01` slab was reused verbatim
    // with zero newly resolved functions and zero newly opt-promoted functions, neither the start
    // list nor the `BZEX01` slabs changed — skip re-encoding the start list, scanning 16k+ opt
    // CAS entries, and re-reading/rebuilding `full_key` and `closed_key` (retaining
    // `boot_image_keys` for GC rooting below).
    let warm_boot_unchanged = ran.is_ok()
        && boot_image_reused
        && boot_image_path.is_some()
        && listed == run_parent::ListHeld::Today
        && start_tally.resolved == 0
        && tally.placed_evicted == 0
        && !tier_table.has_promoted()
        && !tier_table.has_newly_no_tierup();
    // Encode this run's start list before dropping `lazy` so we can build & persist both the
    // full `Held::Today` and `Closed` prefix `WarmBootImage`s while `lazy.image_sources()` is live.
    let mut bytes = blaze_own::Vec::new_in(alloc);
    let encoded_list = if warm_boot_unchanged {
        Ok(())
    } else {
        needs.first().encode(&today.certificate, head, &mut bytes)
    };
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
    let mut checkpoint_image = None;
    let mut scan_complete = true;
    // Keep failed runs for post-run cleanup. Only a completed run can publish images.
    let ran = 'images: {
        let completed = match ran {
            Ok(completed) => completed,
            Err(why) => break 'images Err(why),
        };
        if warm_boot_unchanged || line.form == EntryForm::Comptime || encoded_list.is_err() {
            break 'images Ok(completed);
        }
        let Some(geom) = boot_geom else { break 'images Ok(completed) };
        let mut opt_overrides: ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
        let mut opt_sig_entries = with alloc = alloc { Scratch::new() };
        let mut val_scratch: AVec<'_, u8> = Vec::new_in(alloc);
        let mut image_symbols: ByHash<[u8; 32], (), Alloc<'_>> = ByHash::new_in(alloc);
        for group in needs.first().groups() {
            image_symbols.insert(group.code.symbol.0, ());
        }
        tier_table.for_each_promoted(|sym, prom| {
            if let Some(values) = resolve_opt_values_slice(
                &mut lazy, sym, prom.code_bytes, |target| image_symbols.contains_key(&target.0),
                frame, &mut val_scratch,
            ) {
                with alloc = alloc {
                    opt_sig_entries.push((sym, prom.record_id));
                }
                opt_overrides.insert(
                    sym,
                    OptOverride { record_id: prom.record_id, code_bytes: prom.code_bytes, values },
                );
            }
        });
        for group in needs.first().groups() {
            let sym = group.code.symbol.0;
            if opt_overrides.contains_key(&sym) {
                continue;
            }
            match load_opt_cas_for_machine_with_deps(
                lent,
                sym,
                group.code.key.0.0,
                builder.isa,
                machine.features,
                |s| needs.symbol_slot_key(s).map(|(_, k)| k.0.0),
                &mut opt_cas_keys,
                alloc,
            ) {
                Ok(Some((ptr, rec, opt_bytes))) => {
                    if let Some(values) = resolve_opt_values_slice(
                        &mut lazy, sym, opt_bytes, |target| image_symbols.contains_key(&target.0),
                        frame, &mut val_scratch,
                    ) {
                        let rec_id = blaze_blake3::hash(opt_bytes);
                        opt_cas_keys.push((ptr, rec));
                        with alloc = alloc {
                            opt_sig_entries.push((sym, rec_id));
                        }
                        opt_overrides.insert(
                            sym,
                            OptOverride { record_id: rec_id, code_bytes: opt_bytes, values },
                        );
                    }
                }
                Ok(None) => {}
                Err(why) => {
                    scan_complete = false;
                    bstd::error::ignored(why, Ignore::OptionalOptCas);
                }
            }
        }
        let (img_front, img_store) = lazy.image_sources();
        let has_opt = !opt_overrides.is_empty();
        let opt_arg = has_opt.then_some(&opt_overrides);
        let mut all_no_tierup: ByHash<[u8; 32], (), Alloc<'_>> = ByHash::new_in(alloc);
        tier_table.for_each_no_tierup(|sym| {
            if !opt_overrides.contains_key(&sym) {
                all_no_tierup.insert(sym, ());
            }
        });
        let no_tierup_arg = (!all_no_tierup.is_empty()).then_some(&all_no_tierup);
        let has_new_no_tierup = tier_table.has_newly_no_tierup();
        let new_opt_count = u32::try_from(opt_sig_entries.len()).unwrap_or(u32::MAX);
        let new_opt_digest = opt_digest_of(&mut opt_sig_entries);
        // 1. Full `Held::Today` warm-boot image (preferring opt records over -O0 when available).
        let full_key = checked_opt_image_key(crate::boot_image::ImageKey::full(
            &today.certificate,
            head,
            bytes.as_slice(),
            geom,
            builder.isa,
            native_library,
        ));
        today_warm_key = Some(full_key);
        match crate::boot_image::find_and_materialize(cx, &extent_dir, lent, full_key) {
            Ok(extent) => {
                let existing = mapped_image(extent.as_ref(), head.line.symbol.0, geom, false)?;
                let built: Result<Option<crate::boot_image::ImageKeys>, crate::boot_image::BootImageError> = (|| {
                    if !has_new_no_tierup
                        && let Some((keys, view)) = existing.as_ref()
                        && view.header.opt_slot_count == new_opt_count
                        && view.header.opt_digest == new_opt_digest
                    {
                        return Ok(Some(*keys));
                    }
                    let mut img_buf = Vec::new_in(alloc);
                    if !crate::boot_image::build_from_groups_with_opt(
                        head,
                        needs.first().groups(),
                        img_front,
                        img_store,
                        opt_arg,
                        no_tierup_arg,
                        geom,
                        false,
                        alloc,
                        &mut img_buf,
                    )? {
                        return Ok(None);
                    }
                    let keys = crate::boot_image::save_cas(lent, full_key, img_buf.as_slice())?;
                    crate::boot_image::materialize_record(cx, &extent_dir, keys.record, img_buf.as_slice())?;
                    Ok(Some(keys))
                })();
                let current = built.map_err(OwnError::BootImage)?;
                if let Some(keys) = current {
                    boot_image_keys.extend_from_slice(&full_key.rooted(keys.all()));
                    checkpoint_image = Some((full_key, keys.record));
                } else if let Some((keys, _)) = existing {
                    // Keep the prior image rooted without certifying it for the new epoch.
                    boot_image_keys.extend_from_slice(&full_key.rooted(keys.all()));
                }
            }
            Err(why) => return Err(OwnError::BootImage(why)),
        }
        // 2. `Closed` prefix warm-boot image so the next 1-line workspace edit (`Held::Other`)
        //    maps all closed toolchain/dependency functions in ~15 ms and only overlays changed fns.
        if let Some(ref verified_ref) = verified {
            let closed_set = verified_ref.closed_contents(alloc);
            if !closed_set.is_empty()
                && let Ok(list_view) = start_list::read(bytes.as_slice(), alloc)
                && let start_list::Held::Today(today_rows) = list_view.under(&today.certificate)
            {
                let closed_groups = crate::boot_image::filter_standing_groups(
                    today_rows.groups().filter(|g| closed_set.contains(&g.code().key.0.0)),
                    alloc,
                );
                if !closed_groups.is_empty() {
                    let closed_key = checked_opt_image_key(crate::boot_image::ImageKey::closed_prefix(
                        closed_crates_digest,
                        head,
                        closed_groups.as_slice(),
                        geom,
                        builder.isa,
                        native_library,
                    ));
                    let mut closed_symbols: ByHash<[u8; 32], (), Alloc<'_>> =
                        ByHash::with_capacity_in(closed_groups.len(), alloc);
                    for group in closed_groups.iter() {
                        closed_symbols.insert(group.code().symbol.0, ());
                    }
                    let mut closed_overrides: ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
                    let mut closed_sig = with alloc = alloc { Scratch::new() };
                    for group in closed_groups.iter() {
                        let sym = group.code().symbol.0;
                        if let Some(ov) = opt_overrides.get(&sym)
                            && read_record(ov.code_bytes).is_ok_and(|view| {
                                run_parent::opt_functions_known(&view, |target| closed_symbols.contains_key(&target.0))
                            })
                        {
                            closed_overrides.insert(sym, OptOverride {
                                record_id: ov.record_id, code_bytes: ov.code_bytes, values: ov.values,
                            });
                            with alloc = alloc {
                                closed_sig.push((sym, ov.record_id));
                            }
                        }
                    }
                    let closed_opt_arg = (!closed_overrides.is_empty()).then_some(&closed_overrides);
                    match crate::boot_image::find_and_materialize(cx, &extent_dir, lent, closed_key) {
                        Ok(extent) => {
                            let existing = mapped_image(extent.as_ref(), head.line.symbol.0, geom, true)?;
                            let built: Result<Option<crate::boot_image::ImageKeys>, crate::boot_image::BootImageError> = (|| {
                                if !has_new_no_tierup
                                    && let Some((keys, view)) = existing.as_ref()
                                    && u32::try_from(closed_sig.len()) == Ok(view.header.opt_slot_count)
                                    && view.header.opt_digest == opt_digest_of(&mut closed_sig)
                                {
                                    return Ok(Some(*keys));
                                }
                                let mut img_buf = Vec::new_in(alloc);
                                if !crate::boot_image::build_from_today_groups_with_opt(
                                    head,
                                    closed_groups.as_slice(),
                                    img_front,
                                    img_store,
                                    closed_opt_arg,
                                    no_tierup_arg,
                                    geom,
                                    true,
                                    alloc,
                                    &mut img_buf,
                                )? {
                                    return Ok(None);
                                }
                                let keys = crate::boot_image::save_cas(lent, closed_key, img_buf.as_slice())?;
                                crate::boot_image::materialize_record(cx, &extent_dir, keys.record, img_buf.as_slice())?;
                                Ok(Some(keys))
                            })();
                            let current = built.map_err(OwnError::BootImage)?;
                            if let Some(keys) = current.or_else(|| existing.map(|(keys, _)| keys)) {
                                boot_image_keys.extend_from_slice(&closed_key.rooted(keys.all()));
                            }
                        }
                        Err(why) => return Err(OwnError::BootImage(why)),
                    }
                }
            }
        }
        Ok(completed)
    };
    // Collect any opt and captured BLZLIR03 CAS keys (plus actually-executed opt symbols for
    // weighted PGO — never polluting `BPG1` with unexecuted speculative publishes) before
    // dropping `lazy`.
    lazy.image_sources().0.collect_loaded_opt_keys(&mut opt_cas_keys);
    lazy.image_sources().0.collect_captured_blzlir_keys(&mut blzlir_cas_keys);
    let mut first_need_opt: Vec<[u8; 32], Alloc<'_>> = Vec::new_in(alloc);
    lazy.image_sources().0.collect_loaded_opt_symbols(&mut first_need_opt);
    let mut hot_opt_symbols: Vec<[u8; 32], Alloc<'_>> = Vec::new_in(alloc);
    for sym in first_need_opt {
        if needs.is_executed(&sym) {
            hot_opt_symbols.push(sym);
        }
    }
    tier_table.for_each_loaded_opt(|sym| {
        if needs.is_executed(&sym) {
            hot_opt_symbols.push(sym);
        }
    });
    tier_table.for_each_promoted(|sym, _| {
        if needs.is_executed(&sym) {
            hot_opt_symbols.push(sym);
        }
    });
    let mut call_contexts = Vec::new_in(alloc);
    if overrides.pgo_key.is_some() {
        tier_table.for_each_counted_slot(|sym, calls| {
            if let Some(context) = lazy.witness_call_context(sym) {
                call_contexts.push((context, u64::from(calls)));
            }
        });
    }
    // Collect every placed / first-answer code key before dropping `lazy` so BOTH `code.<list>`
    // (`keep_program`) and `boot.<id>` (`keep_warm_boot_image_with_placed`) pin every placed
    // row's verified content key across `Liveness::Reached` disk-cap GC.
    let mut placed_cas_keys: std::vec::Vec<CasKey, _> = std::vec::Vec::new_in(*lent.alloc());
    lazy.collect_placed_code_keys(&mut placed_cas_keys);
    for group in needs.first().groups() {
        placed_cas_keys.push(CasKey(group.code.key.0));
    }
    placed_cas_keys.sort_unstable();
    placed_cas_keys.dedup();
    // The walk is over: what the code store served and made is final (the program root's half).
    drop(lazy);
    // A stderr line that fails before the run's own outcome is read is kept, not `?`-returned
    // (which dropped the run's error): the run's error, when it failed, is the one returned.
    let mut unsaid = None;
    if let Err(why) = codes.ensure_persisted() {
        let told = err.line(cx, format_args!("blaze run: refreshing persisted code entries before rooting failed: {why}"));
        bstd::error::ignored(why, Ignore::KeptAfterRun);
        keep_unsaid(&mut unsaid, told);
    }
    let mut walked = codes.reached();
    if let Err(why) = crate::store::roots::collect_code_keys_with_targets(lent, placed_cas_keys.as_slice(), &mut walked) {
        bstd::error::ignored(why, Ignore::KeptAfterRun);
    }
    for &(_, key) in boot_image_keys.iter() {
        walked.push(key);
    }
    for &(ptr, rec) in pre_opt_cas_keys.iter() {
        walked.push(ptr);
        walked.push(rec);
    }
    for &(ptr, rec) in opt_cas_keys.iter() {
        walked.push(ptr);
        walked.push(rec);
    }
    if !overrides.is_remote && fleet_stats.pgo_hits != 0 {
        fleet_stats.count_used(&fleet_warmed, &pre_opt_cas_keys, &opt_cas_keys);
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
        || !blzlir_cas_keys.is_empty()
        || !hit_program_air.is_empty()
        || !pending_typed_batches.is_empty()
        || !pending_dep_air.is_empty()
        || !toolchain_made.is_empty();
    // Flush worker-persisted dependency/toolchain `Typed` and `BZAIR01` records from `RunCratesSource`
    // (`reader_persisting` + `DepBodyIrPool`) into CAS and root them under program/toolchain roots.
    if !pending_typed_batches.is_empty() {
        let mut seen_puts: ByHash<[u8; 32], (), Alloc<'_>> = ByHash::new_in(alloc);
        for batch in pending_typed_batches.drain(..) {
            for &key in batch.hit_program.iter() {
                walked.push(key);
            }
            for &key in batch.hit_toolchain.iter() {
                toolchain_made.push(key);
            }
            for put in batch.puts {
                let cas_key = CasKey(put.key.0);
                if seen_puts.insert(put.key.0.0, ()).is_some() {
                    match put.class {
                        blaze_ladder::code_records::CodeClass::Program => walked.push(cas_key),
                        blaze_ladder::code_records::CodeClass::Toolchain if crate::store::TRUSTED_BUILDER => {
                            toolchain_made.push(cas_key);
                        }
                        blaze_ladder::code_records::CodeClass::Toolchain => {}
                    }
                    continue;
                }
                match crate::engine_body_record::put_dep_typed_if_absent(lent, put.key, put.class, put.bytes.as_slice()) {
                    Ok(wrote) => match put.class {
                        blaze_ladder::code_records::CodeClass::Program => walked.push(cas_key),
                        blaze_ladder::code_records::CodeClass::Toolchain if wrote || crate::store::TRUSTED_BUILDER => {
                            toolchain_made.push(cas_key);
                        }
                        blaze_ladder::code_records::CodeClass::Toolchain => {}
                    },
                    Err(why) => bstd::error::ignored(why, Ignore::KeptAfterRun),
                }
            }
        }
    }
    if !pending_dep_air.is_empty() {
        let mut seen_air: ByHash<[u8; 32], (), Alloc<'_>> = ByHash::new_in(alloc);
        for put in pending_dep_air.drain(..) {
            if seen_air.insert(put.key.0.0, ()).is_some() {
                continue;
            }
            let wrote = match lent.tag_of(&put.key) {
                Ok(Some(_)) => Ok(false),
                Ok(None) => {
                    let ns = crate::engine_body_record::namespace_for_class(put.class);
                    lent.put(&put.key, ns, ReservedTag::Drive.tag(), put.bytes.as_slice()).map(|_| true)
                }
                Err(why) => Err(why),
            };
            match wrote {
                Ok(wrote) => match put.class {
                    blaze_ladder::code_records::CodeClass::Program => walked.push(put.key),
                    blaze_ladder::code_records::CodeClass::Toolchain if wrote || crate::store::TRUSTED_BUILDER => {
                        toolchain_made.push(put.key);
                    }
                    blaze_ladder::code_records::CodeClass::Toolchain => {}
                },
                Err(why) => bstd::error::ignored(why, Ignore::KeptAfterRun),
            }
        }
    }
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
        warm_boot_unchanged,
        tally.made,
        observed_new_hot,
        call_contexts.is_empty(),
        has_external_blzpgo,
        hot_opt_symbols.is_empty(),
    );
    if !persist_plan.skip_verified_cache
        && let Some(verified) = verified
        && let Err(why) = verified.save_split(lent, run_verified_id, *today.certificate.bytes(), closed_crates_digest, alloc)
    {
        let told = err.line(cx, format_args!("blaze run: verified cache was not kept: {why:?}"));
        bstd::error::ignored(why, Ignore::KeptAfterRun);
        keep_unsaid(&mut unsaid, told);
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
                if let Ok(local_pgo_raw) = crate::pgo_store::build_local_portable_pgo(
                    call_counts.as_slice(),
                    hot_opt_symbols.as_slice(),
                    shape.0,
                    0,
                    &brand_alloc,
                ) {
                    let local_pgo = LinearGuard::new(
                        local_pgo_raw,
                        |p: blaze_lir::portable_pgo::PortablePgo<'_>| p.free(&brand_alloc),
                    );
                    if let Ok(merged_raw) = crate::pgo_store::merge_portable_pgo_bytes(
                        existing_home_blzpgo.as_ref().map(|b| b.as_slice()),
                        overrides.external_blzpgo,
                        &local_pgo,
                        &brand_alloc,
                    ) {
                        let merged = LinearGuard::new(
                            merged_raw,
                            |v: blaze_own::UnmanagedVec<'_, u8>| v.free(&brand_alloc),
                        );
                        if !merged.is_empty() {
                            if let Ok(verified) = blaze_lir::portable_pgo::decode_blzpgo(merged.as_slice()) {
                                final_home_blzpgo_digest = Some(verified.digest());
                            }
                            if let Err(why) = crate::pgo_store::export_home_blzpgo(
                                cx,
                                fs,
                                home_root,
                                shape,
                                merged.as_slice(),
                                frame,
                            ) {
                                bstd::error::ignored(why, Ignore::KeptAfterRun);
                            }
                        }
                    }
                }
            }
        }
    }
    let trivial_warm_renew_only = persist_plan.skip_boot_image_and_list
        && persist_plan.skip_verified_cache
        && persist_plan.skip_pgo_write
        && !had_new_aux;
    let final_sota_epoch = if trivial_warm_renew_only {
        sota_epoch
    } else {
        finish_sota_scan_epoch(lent, overrides.pgo_shape, sota_epoch, wrote_new_opt, &mut walked)?
    };
    // Record `WarmLaunchMeta` for the persisted full `BZEX01` slab whenever this run built or
    // updated it (so the very next unchanged rerun hits `DirectMmap` with zero `body_ids` /
    // zero SOTA CAS rescan / zero `BZEX01` rewrite).
    if scan_complete && let (Some((full_key, rec)), Some(geom)) = (checkpoint_image, boot_geom) {
        let meta = WarmLaunchMeta {
            manifest: full_key.0.0,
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
                ),
                sota_tier_epoch: final_sota_epoch.0,
            },
            closed_crates_digest,
        };
        if let Some((mp, mr)) = save_warm_launch_meta(lent, full_key, meta) {
            boot_image_keys.extend_from_slice(&full_key.rooted([mp, mr]));
        }
    }
    // This run's first answers, the next start's list, under today's certificate.
    let list = if warm_boot_unchanged {
        held
    } else {
        let wrote = encoded_list
            .map_err(start_list::ListError::Cap)
            .and_then(|()| start_list::write(lent, &today.name, held, bytes.as_slice()));
        match wrote {
            Ok(outcome) => {
                if outcome == start_list::Wrote::Written
                    && let Some(ptr) = hint_ptr()
                {
                    LaunchHint { name: today.name, verified: run_verified_id }.save(lent, ptr)
                        .map_err(|why| OwnError::StartList(start_list::ListError::Store(why)))?;
                }
                let mut rows = Vec::new_in(alloc);
                for group in needs.first().groups() {
                    let code = group.code;
                    if let Some((slot, key)) = needs.symbol_slot_key(&code.symbol.0) {
                        rows.push(WarmSlotIndex::row(code.symbol.0, slot.0, key.0.0));
                    }
                }
                if let Err(why) = persist_slot_index(lent, today.name, rows.as_mut_slice()) {
                    bstd::error::ignored(why, Ignore::KeptAfterRun);
                }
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
    if ran.status == 0
        // The pre-run profile selected the code's contexts and therefore its producer key.
        && let (Some(program), Some(profile)) = (overrides.pgo_key, existing_pgo_rec)
        && let Some(path) = own_var(env, "BLAZE_REMOTE_CACHE_FLEET_OUTPUT")?
    {
        let seed = own_var(env, "BLAZE_CACHE_SIGNING_SEED")?
            .ok_or(OwnError::FleetJumpStart("fleet publication requires BLAZE_CACHE_SIGNING_SEED"))?;
        let signer = blaze_remote::Signer::from_hex("the fleet signing seed", seed)
            .map_err(|_| OwnError::FleetJumpStart("fleet signing seed is invalid"))?;
        let path = Path::new(path).map_err(|_| OwnError::FleetJumpStart("fleet publication path is invalid"))?;
        let output = fs.open_dir(cx, &path).map_err(|_| OwnError::FleetJumpStart("fleet publication folder could not be opened"))?;
        let mut pairs = Vec::new_in(alloc);
        pairs.extend_from_slice(&pre_opt_cas_keys);
        pairs.extend_from_slice(&opt_cas_keys);
        publish_fleet_pgo(cx, &output, &signer, lent, fleet_snapshot_key(program, builder.isa, machine.features), profile, &pairs, alloc)
            .map_err(OwnError::FleetJumpStart)?;
    }
    if trivial_warm_renew_only {
        // Zero new code, PGO, or verified records: renew existing program and warm-boot roots in
        // O(1) without writing new CAS index records on trivial warm exits (e.g. `--version`).
        crate::store::roots::renew_program(lent, &active_pgo_keys);
        if !boot_image_keys.is_empty() {
            boot_image_keys.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            for group in boot_image_keys.chunk_by(|a, b| a.0 == b.0) {
                if let Some(&(root_id, _)) = group.first() {
                    crate::store::roots::renew_warm_boot_image(lent, &root_id);
                }
            }
        } else if let Some(full_key) = today_warm_key {
            crate::store::roots::renew_warm_boot_image(lent, &full_key.root_id());
        }
    } else {
        if let Some(ptr) = hint_ptr() {
            match lent.pointed(ReservedTag::Drive.tag(), &ptr) {
                Ok(Some(rec)) => walked.extend_from_slice(&[ptr, rec]),
                Ok(None) | Err(LentError::TargetGone { .. }) => {}
                Err(why) => return Err(OwnError::StartList(start_list::ListError::Store(why))),
            }
        }
        // Read the live index even on unchanged launches. If its pointer
        // cannot be read, preserve the old root instead of pruning its keys.
        let rooted = match slot_index_keys(lent, today.name) {
            Ok(index) => {
                if let Some((ptr, rec)) = index {
                    walked.push(ptr);
                    walked.push(rec);
                }
                crate::store::roots::keep_program(lent, &today, list, &walked)
            }
            Err(why) => Err(crate::store::roots::RootError::List(start_list::ListError::Store(why))),
        };
        match rooted {
            Ok((_rooted, kept)) if kept.stale_rows > 0 => {
                err.line(cx, format_args!("blaze run: {} start-list rows name code the store no longer holds; the next run builds them again", kept.stale_rows)).map_err(OwnError::Out)?;
            }
            Ok(_) => {}
            Err(why) => {
                let told = err.line(cx, format_args!("blaze run: the program ended with {}, and its code was not kept for the next run: {why}", ran.status));
                bstd::error::ignored(why, Ignore::KeptAfterRun);
                told.map_err(OwnError::Out)?;
            }
        }
        // Root each warm boot image under its own `WarmBootImage` GC root (`boot.<id>`), grouping
        // all keys sharing a `root_id` (both the `BZEX01` slab and its `WarmLaunchMeta`
        // so the meta entry never overwrites the slab root) and pinning all placed-row verified code
        // keys alongside the image so disk-cap GC cannot evict them while `boot.<id>` stays live.
        if !boot_image_keys.is_empty() {
            boot_image_keys.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            let mut img_keys: std::vec::Vec<CasKey, _> = std::vec::Vec::new_in(*lent.alloc());
            for group in boot_image_keys.chunk_by(|a, b| a.0 == b.0) {
                let Some(&(root_id, _)) = group.first() else {
                    continue;
                };
                img_keys.clear();
                for &(_, key) in group {
                    img_keys.push(key);
                }
                if let Err(why) = crate::store::roots::keep_warm_boot_image_with_placed(
                    lent,
                    &root_id,
                    img_keys.as_slice(),
                    placed_cas_keys.as_slice(),
                ) {
                    bstd::error::ignored(why, Ignore::KeptAfterRun);
                }
            }
        }
    }
    // The toolchain's code this run made, and the toolchain's root renewed: std's compiled code
    // outlives this program's root, for every project on this toolchain.
    if let Err(why) = crate::store::roots::keep_toolchain(lent, toolchain, &toolchain_made, &[]) {
        let told = err.line(cx, format_args!("blaze run: the program ended with {}, and the toolchain's code was not kept: {why}", ran.status));
        bstd::error::ignored(why, Ignore::KeptAfterRun);
        told.map_err(OwnError::Out)?;
    }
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
    vars: &mut Vec<(&'e str, &'e str), &Frame>,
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

/// The launcher run mode's environment for the entry line `entry` (`<form>:<64 hex>`, its form
/// `form`) and the command line's grants: the ONE place both are put. A HOSTED program is given
/// `BLAZE_LAUNCH_GRANTS`, even when empty: each `--grant` read by host_grants.rs `host_grant`,
/// written by blaze-launch grants.rs `format` into `granted`. Any other form is given no grants
/// variable, and a `--grant` for it is refused by count, never dropped.
#[expect(clippy::too_many_arguments, reason = "the environment's one home: each argument one part of it")]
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

fn start_env<'e>(
    env: impl Iterator<Item = (&'e str, &'e str)>,
    store: &'e str,
    entry: &'e str,
    form: EntryForm,
    grants: &'e [(&'e str, &'e str)],
    granted: &'e mut [u8; MOST_BYTES],
    frame: &Frame,
    out: &mut Vec<(&'e str, &'e str), &Frame>,
) -> Result<(), OwnError> {
    let value = match form {
        EntryForm::Hosted => {
            let mut pairs: Vec<(&str, &str), &Frame> = Vec::with_capacity_in(grants.len(), frame);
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
    vars: &mut Vec<(&'e str, &'e str), &Frame>,
    grants_wire: Option<&'e str>,
) {
    let Some(wire) = grants_wire else {
        return;
    };
    vars.retain(|(k, _)| *k != crate::grant_spec::VAR);
    vars.push((crate::grant_spec::VAR, wire));
}

/// Documented `caches.md` code-record pointer domain (`=blaze-ladder code record key`), tagged
/// internally with [`OPT_CODE_TAG`] so opt tier-up records never collide with `-O0` entries.
const OPT_CODE_KEY_DOMAIN: &str = "blaze-ladder code record key 1";
/// Documented `caches.md` code-record payload domain (`=blaze-ladder code`), shared from `blaze-ladder`.
const OPT_CODE_REC_DOMAIN: &str = blaze_ladder::place::CODE_DOMAIN;
/// Disambiguating tag inside [`opt_ptr_key`] so opt tier-up pointers stay disjoint from `-O0`
/// (wire/R2-CAS tag preserved for published std/bstd compatibility).
const OPT_CODE_TAG: &[u8] = b"sota-tier-up-v2";
/// Disambiguating tag inside [`opt_ptr_key_with_inlined`] for opt records that spliced one or
/// more cross-function `BLZLIR03` callees (wire/R2-CAS tag preserved for published std/bstd
/// compatibility; Rule 21: disjoint from non-inlined records and covers every inlined callee's
/// `(symbol, blzlir_digest)`).
const OPT_INLINED_CODE_TAG: &[u8] = b"sota-tier-up-v2-inlined";
/// CAS pointer domain mapping `(symbol, base_code_key, isa, features)` to a tiny `BZSI` manifest
/// of `(callee_sym, callee_base_key, callee_blzlir_digest)` rows verified before serving an
/// inlined opt `CodeRecord` (wire/CAS domain preserved for published/cache compatibility; see
/// `docs/plan/design/caches.md`; Rule 21: guarantees zero stale inlined bodies after a callee edit).
const OPT_DEPS_PTR_DOMAIN: &str = "blaze-cli sota inlined deps ptr 1";
/// CAS payload domain for `BZSI` opt inline-dependency manifests (wire/CAS domain preserved for
/// published/cache compatibility; see `docs/plan/design/caches.md`).
const OPT_DEPS_REC_DOMAIN: &str = "blaze-cli sota inlined deps rec 1";
/// Magic header for `BZSI` opt inline-dependency manifests.
const OPT_INLINED_DEPS_MAGIC: [u8; 4] = *b"BZSI";
/// Explicit upper bound on inlined callee dependencies persisted per opt record (Rule 18).
const MAX_OPT_INLINED_DEPS: usize = 256;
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
    let os_byte: u8 = match isa.os {
        Os::MacOs => 1,
        Os::Linux => 2,
    };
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
struct TierUpFront<'a, 'l, F, D: Driver> {
    inner: F,
    lent: &'l Lent<D, StoreAlloc>,
    isa: Isa,
    machine: ExportLtoMachine,
    producer: LtoProducerId,
    blzlir_keys: RefCell<ByHash<[u8; 32], [u8; 32], Alloc<'a>>>,
    captured_blzlir_keys: RefCell<AVec<'a, CasKey>>,
    loaded_opt_records: RefCell<ByHash<[u8; 32], &'l [u8], Alloc<'a>>>,
    loaded_opt_keys: RefCell<AVec<'a, (CasKey, CasKey)>>,
    loaded_opt_symbols: RefCell<ByHash<[u8; 32], (), Alloc<'a>>>,
}

impl<'a, 'l, F, D: Driver> TierUpFront<'a, 'l, F, D> {
    fn new(
        inner: F,
        lent: &'l Lent<D, StoreAlloc>,
        isa: Isa,
        machine: ExportLtoMachine,
        producer: LtoProducerId,
        alloc: Alloc<'a>,
    ) -> TierUpFront<'a, 'l, F, D> {
        TierUpFront {
            inner,
            lent,
            isa,
            machine,
            producer,
            blzlir_keys: RefCell::new(ByHash::new_in(alloc)),
            captured_blzlir_keys: RefCell::new(Vec::new_in(alloc)),
            loaded_opt_records: RefCell::new(ByHash::new_in(alloc)),
            loaded_opt_keys: RefCell::new(Vec::new_in(alloc)),
            loaded_opt_symbols: RefCell::new(ByHash::new_in(alloc)),
        }
    }

    fn blzlir_key(&self, symbol: &[u8; 32]) -> Option<[u8; 32]> {
        self.blzlir_keys.borrow().get(symbol).copied()
    }

    fn producer(&self) -> LtoProducerId {
        self.producer
    }

    fn is_opt_served_on_first_need(&self, symbol: &[u8; 32]) -> bool {
        self.loaded_opt_symbols.borrow().contains_key(symbol)
    }

    fn loaded_opt_count(&self) -> usize {
        self.loaded_opt_symbols.borrow().len()
    }

    fn collect_loaded_opt_keys(&self, out: &mut Vec<(CasKey, CasKey), Alloc<'_>>) {
        for &pair in self.loaded_opt_keys.borrow().iter() {
            out.push(pair);
        }
    }

    fn collect_loaded_opt_symbols(&self, out: &mut Vec<[u8; 32], Alloc<'_>>) {
        for &sym in self.loaded_opt_symbols.borrow().keys() {
            out.push(sym);
        }
    }

    fn collect_captured_blzlir_keys(&self, out: &mut Vec<CasKey, Alloc<'_>>) {
        for &key in self.captured_blzlir_keys.borrow().iter() {
            out.push(key);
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
                self.captured_blzlir_keys.borrow_mut().push(cas_key);
                let base_ptr = blzlir_base_ptr_key(symbol.0, base_key, self.producer, self.isa, self.machine.features);
                match self.lent.point(tag, &base_ptr, &cas_key) {
                    Ok(_) => self.captured_blzlir_keys.borrow_mut().push(base_ptr),
                    Err(why) => bstd::error::ignored(why, Ignore::OptionalOptCas),
                }
            }
            Err(why) => bstd::error::ignored(why, Ignore::OptionalOptCas),
        }
    }
}

impl<F: Publication, D: Driver> Publication for TierUpFront<'_, '_, F, D> {
    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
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

    fn statics_named(&self, entry: &[u8], out: &mut AVec<'_, WireSymbol>) -> Result<(), EntryError> {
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

    fn opt_record_for(&mut self, symbol: WireSymbol, base_key: CodeKey, out: &mut AVec<'_, u8>) -> bool {
        match load_opt_cas_for_machine(
            self.lent,
            symbol.0,
            base_key.0.0,
            self.isa,
            self.machine.features,
        ) {
            Ok(Some((ptr, rec, opt_bytes))) if read_record(opt_bytes).is_ok() => {
                let rec_id = blaze_blake3::hash(opt_bytes);
                self.loaded_opt_records.borrow_mut().insert(rec_id, opt_bytes);
                self.loaded_opt_keys.borrow_mut().push((ptr, rec));
                out.extend_from_slice(opt_bytes);
                true
            }
            Ok(_) => false,
            Err(why) => {
                bstd::error::ignored(why, Ignore::OptionalOptCas);
                false
            }
        }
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

    fn maker_timings(&self, maker: &Self::Maker) -> (u64, u64) {
        self.inner.maker_timings(maker)
    }

    fn take_last_make(&self, maker: &mut Self::Maker) -> Option<blaze_ladder::run::make_one::MakeSizes> {
        self.inner.take_last_make(maker)
    }

    fn persist_captured_lir(&self, ids: &Self::Ids, symbol: CodeSymbol, tabled: ItemKey, under: CodeKey, lir: &[u8]) {
        if let Some(body) = ids.body_check(tabled)
            && !body.reads.is_empty()
        {
            let key = LirKeyCtx::from_body(self.producer, self.machine, symbol, body).key_for(under);
            self.persist_blzlir_bytes(symbol, under.0.0, key, lir);
            self.blzlir_keys.borrow_mut().insert(symbol.0, key);
        }
    }
}

/// Hard bound on draining already-dispatched in-flight Tier-1 opt compiles after the child
/// exits (Rule 18). Zero time is spent when `tier_up_in_flight == 0` (e.g. 100%-warm runs).
const POST_EXIT_TIER_UP_DRAIN: Duration = Duration::from_millis(250);

/// Resolves late-bound `core::panic::Location` source-position values for an opt `CodeRecord`
/// into `out` via `lazy.resolve_opt_positions`. Returns `true` immediately with `out` empty when
/// `view.positions() == 0` (zero `names()` work); returns `false` if `opt_bytes` is malformed or
/// any position site cannot be resolved.
fn resolve_opt_values_in<'r, 'a, 'm, F: Front, StoreD: Driver>(
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    symbol: [u8; 32],
    opt_bytes: &[u8],
    out: &mut AVec<'_, u8>,
) -> bool {
    let Ok(view) = read_record(opt_bytes) else {
        return false;
    };
    out.clear();
    let count = view.position_slots();
    if count == 0 {
        return true;
    }
    let Some(want_bytes) = count.checked_mul(4) else {
        return false;
    };
    match lazy.resolve_opt_positions(symbol, opt_bytes, out) {
        Ok(()) if out.len() == want_bytes => true,
        Ok(()) => {
            out.clear();
            false
        }
        Err(why) => {
            out.clear();
            bstd::error::ignored(why, Ignore::OptionalOptCas);
            false
        }
    }
}

/// A boot image can substitute Opt only when it binds all of the record's function targets.
/// The previous live walk cannot answer a new child's first call.
fn resolve_opt_values_slice<'f, 'r, 'a, 'm, F: Front, StoreD: Driver>(
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    symbol: [u8; 32],
    opt_bytes: &[u8],
    in_image: impl FnMut(CodeSymbol) -> bool,
    frame: &'f Frame,
    scratch: &mut AVec<'_, u8>,
) -> Option<&'f [u8]> {
    let view = read_record(opt_bytes).ok()?;
    if !run_parent::opt_functions_known(&view, in_image) {
        return None;
    }
    if !resolve_opt_values_in(lazy, symbol, opt_bytes, scratch) {
        return None;
    }
    if scratch.is_empty() {
        Some(&[])
    } else {
        Some(frame.alloc_slice_copy(scratch.as_slice()))
    }
}

/// Persist images with checked Opt targets under a fresh key. Older images could already
/// contain an Opt-only stub with no baseline path to its definition.
fn checked_opt_image_key(key: crate::boot_image::ImageKey) -> crate::boot_image::ImageKey {
    crate::boot_image::ImageKey(blaze_ids::ContentId::of(
        "blaze-cli warm boot image with checked opt targets 1",
        &key.0.0,
    ))
}

bstd::packed_flags! {
    /// Per-symbol tiering and execution flags packed into 1 byte per row of [`SymbolTierTable`].
    struct SymbolTierFlags: u8 {
        /// Loaded at opt tier from `BZEX01` warm-boot slab.
        LOADED_OPT,
        /// Loaded with `SLOT_FLAG_NO_TIERUP` from `BZEX01` warm-boot slab.
        LOADED_NO_TIERUP,
        /// Newly found non-tierable or byte-identical to `-O0` during this run.
        NEWLY_NO_TIERUP,
        /// opt output verified byte-identical to the currently published `-O0` record.
        OPT_VERIFIED_IDENTICAL,
        /// Has a promoted opt payload in `SymbolTierTable::promoted`.
        HAS_PROMOTED,
        /// Observed executed by the child (`TierUpUp::Heat` with `calls > 0` or `TierUpUp::Request`).
        EXECUTED,
    }
}

const PROMOTED_NONE: u32 = u32::MAX;

bstd::soa::soa! {
    unmanaged
    #[derive(Clone, Copy, Debug)]
    struct SymbolTierRow, SymbolTierCols, SymbolTierRef {
        symbol: [u8; 32] => symbols / symbols_mut,
        flags: SymbolTierFlags => flags / flags_mut,
        tier: TierName => tiers / tiers_mut,
        pgo_weight: u64 => pgo_weights / pgo_weights_mut,
        observed_heat: u32 => observed_heats / observed_heats_mut,
        counted_calls: u32 => counted_calls / counted_calls_mut,
        promoted_idx: u32 => promoted_indices / promoted_indices_mut,
    }
}

/// Zero-stored-allocator SoA table collapsing all 6 parallel `[u8; 32]` per-symbol tiering/PGO
/// maps (`pgo_weights`, `loaded_opt_symbols`, `loaded_no_tierup_symbols`, `promoted_opt`,
/// `newly_no_tierup`, `observed_heat`, plus `opt_verified_identical`) into ONE branded SwissTable
/// index + packed SoA column slab + sparse `OptPromoted` array (`DropWith`, Rule 11).
#[blaze::linear]
struct SymbolTierTable<'id, 't> {
    index: UnmanagedMap<'id, [u8; 32], u32, BuildKeyHasher>,
    cols: SymbolTierCols<'id>,
    promoted: UnmanagedVec<'id, OptPromoted<'t>>,
    pgo_count: u32,
    loaded_opt_count: u32,
    newly_no_tierup_count: u32,
    wrote_new_opt: bool,
    // Let the child finish and drain all workers before reporting the first failed save.
    opt_save_error: Option<LentError>,
}

impl<'id, 't> SymbolTierTable<'id, 't> {
    const SKIP_TIERUP_MASK: SymbolTierFlags = SymbolTierFlags::from_bits(
        SymbolTierFlags::LOADED_OPT.bits()
            | SymbolTierFlags::LOADED_NO_TIERUP.bits()
            | SymbolTierFlags::NEWLY_NO_TIERUP.bits()
            | SymbolTierFlags::OPT_VERIFIED_IDENTICAL.bits()
            | SymbolTierFlags::HAS_PROMOTED.bits(),
    );

    fn new() -> Self {
        Self {
            index: UnmanagedMap::with_hasher(BuildKeyHasher::default()),
            cols: SymbolTierCols::new(),
            promoted: UnmanagedVec::new(),
            pgo_count: 0,
            loaded_opt_count: 0,
            newly_no_tierup_count: 0,
            wrote_new_opt: false,
            opt_save_error: None,
        }
    }

    /// Both drain paths stop saving after the first failure, but continue processing outcomes.
    fn save_opt(&mut self, save: impl FnOnce() -> Result<bool, LentError>) {
        if self.opt_save_error.is_some() {
            return;
        }
        match save() {
            Ok(wrote) => self.wrote_new_opt |= wrote,
            Err(why) => {
                if let Some(previous) = blaze_own::replace_linear(&mut self.opt_save_error, Some(why)) {
                    unreachable!("the empty opt save slot already held {previous}");
                }
            }
        }
    }

    #[inline]
    fn row_of(&self, sym: &[u8; 32]) -> Option<usize> {
        self.index.get(sym).map(|&idx| idx as usize)
    }

    #[inline]
    fn ensure_row<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, sym: [u8; 32]) -> usize {
        if let Some(&idx) = self.index.get(&sym) {
            return idx as usize;
        }
        let idx = u32::try_from(self.cols.len()).expect("SymbolTierTable row index fits u32");
        self.cols.push(
            alloc,
            SymbolTierRow {
                symbol: sym,
                flags: SymbolTierFlags::EMPTY,
                tier: TierName::Fast,
                pgo_weight: 0,
                observed_heat: 0,
                counted_calls: 0,
                promoted_idx: PROMOTED_NONE,
            },
        );
        self.index.insert(alloc, sym, idx);
        idx as usize
    }

    fn set_pgo_weight<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        sym: [u8; 32],
        weight: u64,
    ) {
        if weight == 0 {
            return;
        }
        let row = self.ensure_row(alloc, sym);
        let prev = self.cols.pgo_weights()[row];
        if prev == 0 {
            self.pgo_count = self.pgo_count.saturating_add(1);
        }
        self.cols.pgo_weights_mut()[row] = weight;
    }

    #[inline]
    fn has_pgo_weights(&self) -> bool {
        self.pgo_count > 0
    }

    #[inline]
    fn pgo_weight(&self, sym: &[u8; 32]) -> u64 {
        self.row_of(sym).map_or(0, |r| self.cols.pgo_weights()[r])
    }

    fn mark_loaded_opt<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, sym: [u8; 32]) {
        let row = self.ensure_row(alloc, sym);
        self.cols.tiers_mut()[row] = TierName::Optimizer;
        let flags = &mut self.cols.flags_mut()[row];
        if (*flags & SymbolTierFlags::LOADED_OPT).is_empty() {
            *flags |= SymbolTierFlags::LOADED_OPT;
            self.loaded_opt_count = self.loaded_opt_count.saturating_add(1);
        }
    }

    /// Records that `sym` was compiled/published on the cold [`TierName::Fast`] JIT path,
    /// preserving [`TierName::Optimizer`] if `sym` was already loaded or promoted at opt tier.
    fn record_fast_compiled<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, sym: [u8; 32]) {
        let row = self.ensure_row(alloc, sym);
        let flags = self.cols.flags()[row];
        if (flags & (SymbolTierFlags::LOADED_OPT | SymbolTierFlags::HAS_PROMOTED)).is_empty()
            && self.cols.tiers()[row] != TierName::Optimizer
        {
            self.cols.tiers_mut()[row] = TierName::Fast;
        }
    }

    #[cfg(test)]
    #[inline]
    fn active_tier(&self, sym: &[u8; 32]) -> Option<TierName> {
        self.row_of(sym).map(|r| self.cols.tiers()[r])
    }

    #[inline]
    fn loaded_opt_len(&self) -> usize {
        self.loaded_opt_count as usize
    }

    fn mark_loaded_no_tierup<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, sym: [u8; 32]) {
        let row = self.ensure_row(alloc, sym);
        self.cols.flags_mut()[row] |= SymbolTierFlags::LOADED_NO_TIERUP;
    }

    fn mark_newly_no_tierup<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, sym: [u8; 32]) {
        let row = self.ensure_row(alloc, sym);
        let flags = &mut self.cols.flags_mut()[row];
        if (*flags & (SymbolTierFlags::LOADED_NO_TIERUP | SymbolTierFlags::NEWLY_NO_TIERUP)).is_empty() {
            *flags |= SymbolTierFlags::NEWLY_NO_TIERUP;
            self.newly_no_tierup_count = self.newly_no_tierup_count.saturating_add(1);
        }
    }

    #[inline]
    fn has_newly_no_tierup(&self) -> bool {
        self.newly_no_tierup_count > 0
    }

    fn mark_opt_verified_identical<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        sym: [u8; 32],
    ) {
        let row = self.ensure_row(alloc, sym);
        self.cols.flags_mut()[row] |= SymbolTierFlags::OPT_VERIFIED_IDENTICAL;
    }

    #[inline]
    fn should_skip_tier_up(&self, sym: &[u8; 32]) -> bool {
        self.row_of(sym)
            .is_some_and(|r| !(self.cols.flags()[r] & Self::SKIP_TIERUP_MASK).is_empty())
    }

    fn record_promoted<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        sym: [u8; 32],
        prom: OptPromoted<'t>,
    ) {
        let row = self.ensure_row(alloc, sym);
        self.cols.tiers_mut()[row] = TierName::Optimizer;
        let pidx = self.cols.promoted_indices()[row];
        if pidx == PROMOTED_NONE {
            let new_idx = u32::try_from(self.promoted.len()).expect("promoted opt index fits u32");
            self.promoted.push(alloc, prom);
            self.cols.promoted_indices_mut()[row] = new_idx;
            self.cols.flags_mut()[row] |= SymbolTierFlags::HAS_PROMOTED;
        } else {
            self.promoted.as_mut_slice()[pidx as usize] = prom;
        }
    }

    #[inline]
    fn promoted_of(&self, sym: &[u8; 32]) -> Option<OptPromoted<'t>> {
        let row = self.row_of(sym)?;
        let pidx = self.cols.promoted_indices()[row];
        (pidx != PROMOTED_NONE).then(|| self.promoted.as_slice()[pidx as usize])
    }

    #[inline]
    fn promoted_len(&self) -> usize {
        self.promoted.len()
    }

    #[inline]
    fn has_promoted(&self) -> bool {
        !self.promoted.is_empty()
    }

    fn record_heat<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        sym: [u8; 32],
        calls: u32,
    ) {
        if calls == 0 {
            return;
        }
        let row = self.ensure_row(alloc, sym);
        self.cols.flags_mut()[row] |= SymbolTierFlags::EXECUTED;
        let slot = &mut self.cols.observed_heats_mut()[row];
        if calls > *slot {
            *slot = calls;
        }
    }

    fn record_call_count<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        sym: [u8; 32],
        calls: u32,
    ) {
        self.record_heat(alloc, sym, calls);
        if let Some(row) = self.row_of(&sym) {
            let count = &mut self.cols.counted_calls_mut()[row];
            *count = (*count).max(calls);
        }
    }

    #[cfg(test)]
    #[inline]
    fn observed_heat(&self, sym: &[u8; 32]) -> u32 {
        self.row_of(sym).map_or(0, |r| self.cols.observed_heats()[r])
    }

    #[cfg(test)]
    #[inline]
    fn is_newly_no_tierup(&self, sym: &[u8; 32]) -> bool {
        self.row_of(sym)
            .is_some_and(|r| !(self.cols.flags()[r] & SymbolTierFlags::NEWLY_NO_TIERUP).is_empty())
    }

    fn any_new_hot(&self, call_threshold: u32, pgo_threshold: u64) -> bool {
        let heats = self.cols.observed_heats();
        let weights = self.cols.pgo_weights();
        for i in 0..self.cols.len() {
            if heats[i] >= call_threshold && weights[i] < pgo_threshold {
                return true;
            }
        }
        false
    }

    fn for_each_promoted(&self, mut f: impl FnMut([u8; 32], OptPromoted<'t>)) {
        let syms = self.cols.symbols();
        let pidxs = self.cols.promoted_indices();
        let proms = self.promoted.as_slice();
        for i in 0..self.cols.len() {
            let pidx = pidxs[i];
            if pidx != PROMOTED_NONE {
                f(syms[i], proms[pidx as usize]);
            }
        }
    }

    fn for_each_no_tierup(&self, mut f: impl FnMut([u8; 32])) {
        let syms = self.cols.symbols();
        let flags = self.cols.flags();
        let mask = SymbolTierFlags::LOADED_NO_TIERUP | SymbolTierFlags::NEWLY_NO_TIERUP;
        for i in 0..self.cols.len() {
            if !(flags[i] & mask).is_empty() {
                f(syms[i]);
            }
        }
    }

    fn for_each_loaded_opt(&self, mut f: impl FnMut([u8; 32])) {
        let syms = self.cols.symbols();
        let flags = self.cols.flags();
        for i in 0..self.cols.len() {
            if !(flags[i] & SymbolTierFlags::LOADED_OPT).is_empty() {
                f(syms[i]);
            }
        }
    }

    fn for_each_heat(&self, mut f: impl FnMut([u8; 32], u32)) {
        let syms = self.cols.symbols();
        let heats = self.cols.observed_heats();
        for i in 0..self.cols.len() {
            if heats[i] > 0 {
                f(syms[i], heats[i]);
            }
        }
    }

    fn for_each_counted_slot(&self, mut f: impl FnMut([u8; 32], u32)) {
        for (&symbol, &calls) in self.cols.symbols().iter().zip(self.cols.counted_calls()) {
            if calls > 0 {
                f(symbol, calls);
            }
        }
    }

    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.index.free(alloc);
        self.cols.drop_with(alloc);
        self.promoted.free(alloc);
    }
}

impl<'a, 'id, 't, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SymbolTierTable<'id, 't> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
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
        let syms = self.cols.symbols();
        let weights = self.cols.pgo_weights();
        for i in 0..self.cols.len() {
            if weights[i] > 0 {
                f(syms[i], weights[i]);
            }
        }
    }
}

/// Borrow the standalone extent for structural checks. The child verifies the record digest.
fn mapped_image(
    extent: Option<&(crate::boot_image::ImageKeys, blaze_core::Mapping)>,
    entry_symbol: [u8; 32],
    geometry: crate::boot_image::Geometry,
    closed: bool,
) -> Result<Option<(crate::boot_image::ImageKeys, crate::boot_image::ImageView<'_>)>, OwnError> {
    let Some((keys, mapping)) = extent else { return Ok(None) };
    let view = crate::boot_image::ImageView::read(mapping.bytes()).map_err(OwnError::BootImage)?;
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

/// Records symbols whose `BZEX01` slot carries [`SLOT_FLAG_OPT`] or [`SLOT_FLAG_NO_TIERUP`]
/// into `tier_table` so redundant tier-up requests and front-end boots are skipped in O(N) without
/// hashing `-O0` records.
fn record_loaded_slot_flags<'id, A: Allocator>(
    view: &crate::boot_image::ImageView<'_>,
    tier_table: &mut SymbolTierTable<'id, '_>,
    brand_alloc: &BrandedAlloc<'id, A>,
) {
    for i in 0..view.slot_count() {
        let entry = view.slot(i);
        if (entry.flags & SLOT_FLAG_OPT) != 0 {
            tier_table.mark_loaded_opt(brand_alloc, entry.symbol);
        } else if (entry.flags & SLOT_FLAG_NO_TIERUP) != 0 {
            tier_table.mark_loaded_no_tierup(brand_alloc, entry.symbol);
        }
    }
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
        let os_byte: u8 = match isa.os {
            Os::MacOs => 1,
            Os::Linux => 2,
        };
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
    code_bytes: &'t [u8],
}

/// Short socket poll tick whenever `JitScheduler::has_inflight()` is true so completed Tier-0
/// compiles and Tier-1 opt promotions drain promptly with minimal latency.
const ACTIVE_POLL_TICK: Duration = Duration::from_millis(2);

/// Maximum wall-clock execution duration a trapped child thread may wait for a single Tier-0
/// compile before `JitScheduler` emits `DemandFailWhy::Overran` (Rule 18). With
/// `hard_total_bound = 1.5 * DEMAND_BOUND = 270s`, total wait stays strictly below the child
/// launcher's `ASK_BOUND = 300s`.
const DEMAND_BOUND: Nanos = Nanos(180_000_000_000);

/// Fixed `RunId` for the single child process driven by `drive_tiered`.
const TIERED_RUN_ID: RunId = RunId(0);

fn run_err_string(why: fmt::Arguments<'_>, alloc: SharedAlloc<'static>) -> blaze_own::String<SharedAlloc<'static>> {
    use core::fmt::Write as _;
    let mut s = blaze_own::String::new_in(alloc);
    let _ = write!(s, "{why}");
    s
}

struct CompileMade {
    entry: Vec<u8, SharedAlloc<'static>>,
    lir: Option<Vec<u8, SharedAlloc<'static>>>,
    poly_artifact: Option<blaze_ladder::code_records::PolyCanonicalArtifact>,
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
    /// Zero-frontend policy for proactive PGO (startup and post-compile): serve opt CAS hits and
    /// `BLZLIR03` `FromCachedLir` hits only; never call `lazy.begin_blzlir_job(...)` and never
    /// mark CAS-absent symbols `no_tierup` so an actual runtime `TierUpUp::Request` can still
    /// promote them when the current invocation executes them hotly.
    CachedOnly,
    /// Full lowering policy for actual runtime `TierUpUp::Request` frames from the running child:
    /// falls through to `lazy.begin_blzlir_job(...)` -> `TierUpDispatch::LowerAndOptimize` when
    /// neither opt nor `BLZLIR03` is in CAS.
    AllowFrontendLower,
}

/// Worker-pool seam driven by [`drive_tiered`]: implemented by [`LiveTieredPool`] (over
/// `crate::code_pool::CodePool::start_tiered_jit`) for real OS threads and by simulated pools in
/// multi-thread `SimChild` DST tests.
trait TieredPool<'r, 'a, 'm, 't, F: Front, StoreD: Driver> {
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
    /// `drive_tiered` multiplexes it into `poll()` instead of sleeping `ACTIVE_POLL_TICK`.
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

fn tiered_jit_error(symbol: [u8; 32], err: TieredJitError, shared: SharedAlloc<'static>) -> LoopError {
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
    let walk = run_err_string(format_args!("tiered JIT scheduler invariant violated: {err}"), shared);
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
    pending_typed: &'l mut Vec<WorkerTypedBatch, SharedAlloc<'static>>,
    pending_dep_air: &'l mut Vec<DepBodyIrRecord, SharedAlloc<'static>>,
    next_row: usize,
    tier_up_in_flight: usize,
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
        let want = self.pool_config.tier_up_workers as usize;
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
            let _ = started.join_and_drain(WALK_END_WAIT, |_| {});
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
        let wanted = cfg.compile_workers as usize;
        if started.compile_workers() < wanted {
            let spawned = started.compile_workers();
            let _ = started.join_and_drain(WALK_END_WAIT, |_| {}, |_| {});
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
        let req = CompileRequest {
            row,
            symbol,
            order: job.order,
            proof: job.proof,
            name: job.name,
            enclosers: job.enclosers,
            lir_key_spec: None,
            verify: job.verify,
            code_flight: None,
        };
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
        let shared = self.heap.shared();
        let result = match outcome.result {
            Ok(CompileSuccess::Made(entry)) => Ok(CompileResult::Made(CompileMade {
                entry,
                lir: outcome.lir_bytes,
                poly_artifact: outcome.poly_artifact,
                make_ns: outcome.make_ns,
                sizes: outcome.sizes,
            })),
            Ok(CompileSuccess::VerifiedHit { key, under }) => Ok(CompileResult::VerifiedHit { key, under }),
            Err(CompileError::Refused(refusal)) => Err(refusal),
            Err(CompileError::Fatal(msg)) | Err(CompileError::Panicked(msg)) => Err(run_parent::CodeRefusal {
                at: None,
                cause: None,
                walk: msg,
                instance: None,
                site: None,
                whole: true,
            }),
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
        if (self.pool.is_none() || self.cached_lir_pool.is_some())
            && let TierUpDispatch::FromCachedLir { slot, symbol, base_key, blzlir_bytes } = dispatch
        {
            if !self.ensure_cached_lir_pool()? {
                return Ok(false);
            }
            let Some(cached) = self.cached_lir_pool.as_ref() else {
                return Ok(false);
            };
            let dispatched = cached
                .dispatch(worker, CachedLirWork { slot, symbol, base_key, blzlir_bytes })
                .map_err(|err| tiered_jit_error(symbol, err, self.heap.shared()))?;
            if dispatched {
                self.tier_up_in_flight = self.tier_up_in_flight.saturating_add(1);
            }
            return Ok(dispatched);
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
        let dispatched = pool
            .dispatch_tier_up(worker, work)
            .map_err(|err| tiered_jit_error(symbol, err, self.heap.shared()))?;
        if dispatched {
            self.tier_up_in_flight = self.tier_up_in_flight.saturating_add(1);
        }
        Ok(dispatched)
    }

    fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> {
        let got = self
            .pool
            .as_ref()
            .and_then(TieredJitPool::try_recv_tier_up)
            .or_else(|| self.cached_lir_pool.as_ref().and_then(CachedLirTierPool::try_recv_tier_up));
        if got.is_some() {
            self.tier_up_in_flight = self.tier_up_in_flight.saturating_sub(1);
        }
        got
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

/// Opt bytes whose function targets can all be answered by this run.
struct OptForTierUp<'b>(&'b [u8]);

impl<'b> OptForTierUp<'b> {
    fn check<F: Front, D: run_parent::Folder>(
        bytes: &'b [u8],
        lazy: &Lazy<'_, '_, F, D>,
        needs: &Needs<'_>,
    ) -> Option<Self> {
        let view = read_record(bytes).ok()?;
        run_parent::opt_functions_known(&view, |target| {
            lazy.has_function_row(target) || needs.published_record(&target.0).is_some()
        }).then_some(Self(bytes))
    }
}

#[expect(clippy::too_many_arguments, reason = "TierUpReady wire encoder carrying slot, symbol, record, code, values, and output buffer")]
fn append_tier_up_ready(
    seq: &mut u64,
    slot: Slot,
    symbol: [u8; 32],
    record_id: [u8; 32],
    code: OptForTierUp<'_>,
    values: &[u8],
    alloc: Alloc<'_>,
    out: &mut WireOut<Alloc<'_>>,
) {
    let mut buf: AVec<'_, u8> = Vec::new_in(alloc);
    let msg = TierUpDown::Ready(TierUpReady {
        slot,
        symbol: WireSymbol(symbol),
        record: RecordId(record_id),
        code_record: code.0,
        values,
    });
    let max_wire_len = usize::try_from(LONGEST_FRAME).unwrap_or(usize::MAX).saturating_add(4);
    if msg.encode(*seq, &mut buf).is_ok() && buf.len() <= max_wire_len {
        *seq = seq.wrapping_add(1);
        out.extend_from_slice(buf.as_slice());
    }
}

fn append_tier_up_skip(
    seq: &mut u64,
    slot: Slot,
    symbol: [u8; 32],
    alloc: Alloc<'_>,
    out: &mut WireOut<Alloc<'_>>,
) {
    let mut buf: AVec<'_, u8> = Vec::new_in(alloc);
    let msg = TierUpDown::Skip { slot, symbol: WireSymbol(symbol) };
    if msg.encode(*seq, &mut buf).is_ok() {
        *seq = seq.wrapping_add(1);
        out.extend_from_slice(buf.as_slice());
    }
}

/// Staged compiled OSR loop-entry variant waiting for `JitEffect::EmitOsrReady` to place it onto
/// the run wire (`TierUpDown::OsrReady`).
struct PendingOsrReady<'a> {
    record_id: [u8; 32],
    code_bytes: AVec<'a, u8>,
    values: AVec<'a, u8>,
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
    alloc: Alloc<'_>,
    out: &mut WireOut<Alloc<'_>>,
) {
    let mut buf: AVec<'_, u8> = Vec::new_in(alloc);
    let msg = TierUpDown::OsrReady {
        slot,
        symbol: WireSymbol(symbol),
        header,
        record: RecordId(record_id),
        code_record: code_bytes,
        values,
    };
    let max_wire_len = usize::try_from(LONGEST_FRAME).unwrap_or(usize::MAX).saturating_add(4);
    if msg.encode(*seq, &mut buf).is_ok() && buf.len() <= max_wire_len {
        *seq = seq.wrapping_add(1);
        out.extend_from_slice(buf.as_slice());
    }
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
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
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
        let producer = lazy.image_sources().0.producer();
        let cas_hit: Option<(&'m [u8], Option<CasKey>, Option<CasKey>)> = lazy
            .image_sources()
            .0
            .blzlir_key(&symbol)
            .and_then(|lir_key| {
                let cas_key = CasKey(ContentId(lir_key));
                match lent.get(&cas_key) {
                    Ok(Some(held_lir)) => Some((held_lir.bytes, Some(cas_key), None)),
                    Ok(None) => None,
                    Err(why) => {
                        bstd::error::ignored(why, Ignore::OptionalOptCas);
                        None
                    }
                }
            })
            .or_else(|| {
                let (_, base_key) = needs.symbol_slot_key(&symbol)?;
                load_blzlir_by_base_key(lent, symbol, base_key.0.0, producer, isa, machine.features)
                    .map(|(bytes, ptr, rec)| (bytes, Some(ptr), Some(rec)))
                    .or_else(|| {
                        lazy.fetch_cached_blzlir(symbol, base_key.0.0, producer, machine, lent)
                            .map(|(bytes, key)| (bytes, Some(key), None))
                    })
            });
        let (bytes, k1, k2) = cas_hit?;
        if let Some(k) = k1 {
            blzlir_cas_keys.push(k);
        }
        if let Some(k) = k2 {
            blzlir_cas_keys.push(k);
        }
        bytes
    };

    let (record_id, code_bytes) =
        run_parent::compile_osr_variant_in(fast_buf.as_slice(), blzlir_bytes, header, machine, alloc)?;
    let mut values: AVec<'a, u8> = Vec::new_in(alloc);
    if !resolve_opt_values_in(lazy, symbol, code_bytes.as_slice(), &mut values) {
        return None;
    }
    Some(PendingOsrReady { record_id, code_bytes, values })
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
        let mut take = s.len().min(room);
        while take > 0 && !s.is_char_boundary(take) {
            take -= 1;
        }
        self.buf[self.len..self.len + take].copy_from_slice(&s.as_bytes()[..take]);
        self.len += take;
        Ok(())
    }
}

fn format_dock_symbol<'r, 'a, F: Front, R: run_parent::Folder>(
    lazy: &mut Lazy<'r, 'a, F, R>,
    symbol: [u8; 32],
    out: &mut DockLabelBuf,
) {
    use core::fmt::Write as _;
    match lazy.name_of(symbol) {
        crate::run_fault::Named::Shown { item, .. } => {
            let _ = write!(out, "{item}");
        }
        crate::run_fault::Named::Path(path) => {
            let _ = out.write_str(&path);
        }
        crate::run_fault::Named::Item(key) => {
            let _ = write!(out, "item:{:012x}", key.0 & 0xffff_ffff_ffff);
        }
        crate::run_fault::Named::NoRow => {
            let _ = write!(
                out,
                "sym:{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
                symbol[0], symbol[1], symbol[2], symbol[3], symbol[4], symbol[5]
            );
        }
    }
}

/// Whether this host target supports zero-socket 1-process in-process JIT execution.
const IN_PROCESS_JIT_SUPPORTED: bool = cfg!(any(
    all(target_os = "macos", target_arch = "aarch64"),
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

fn launch_route(form: EntryForm, simulated: bool, grants_wire: Option<&str>) -> LaunchRoute {
    if grants_wire.is_some() {
        LaunchRoute::WithGrants
    } else if form == EntryForm::Comptime || simulated || !IN_PROCESS_JIT_SUPPORTED {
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
        RunError, RunFault, RunStep, RunWaited, Waited, WakePipe, Write, whole_messages,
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
                        EntryForm::Unit => {
                            type NoHost = fn() -> Result<((), ()), &'static str>;
                            run_in_process::<_, _, NoHost, (), ()>(
                                &runner_bridge,
                                &folder,
                                entry_symbol,
                                native_start,
                                boot_image,
                                &arg_refs,
                                InProcessHanded::Unit,
                                LauncherOwn::new(Dlsym),
                                shared,
                            )
                        }
                        EntryForm::CMain => {
                            type NoHost = fn() -> Result<((), ()), &'static str>;
                            run_in_process::<_, _, NoHost, (), ()>(
                                &runner_bridge,
                                &folder,
                                entry_symbol,
                                native_start,
                                boot_image,
                                &arg_refs,
                                InProcessHanded::CMain,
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
                    if let Ok(mut slot) = lock.lock() {
                        *slot = Some(exit);
                        cv.notify_all();
                    }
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

        fn exit_to_bstd(exit: InProcessExit) -> Exit {
            match exit {
                InProcessExit::Returned(code) => Exit::Exited(code),
                InProcessExit::Unwound => Exit::Signaled(6),
                InProcessExit::Failed(msg) => {
                    if !msg.is_empty() {
                        drop(std::io::stderr().write_all(b"blaze: "));
                        drop(std::io::stderr().write_all(msg.as_bytes()));
                        drop(std::io::stderr().write_all(b"\n"));
                    }
                    Exit::Exited(STOPPED)
                }
            }
        }
    }

    impl Drop for InProcessJitChild<'_> {
        fn drop(&mut self) {
            self.bridge.request_stop();
        }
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
                if let Some(prefix) = into.as_slice().first_chunk::<PREFIX>() {
                    let body_len = u32::from_be_bytes(*prefix);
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
                        let want = into.as_slice().first_chunk::<PREFIX>().map_or(PREFIX, |p| {
                            PREFIX.saturating_add(
                                usize::try_from(u32::from_be_bytes(*p)).unwrap_or(usize::MAX),
                            )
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

        fn send_some(&mut self, bytes: &[u8], _deadline: Deadline) -> Result<Write, RunError> {
            if bytes.is_empty() {
                return Ok(Write::Bytes(0));
            }
            if self.bridge.send_to_guest(bytes) {
                Ok(Write::Bytes(bytes.len()))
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
            let woken = wake.is_some_and(WakePipe::clear_if_armed);
            let readable = want_read && self.bridge.has_parent_readable();
            if readable || want_write || woken {
                return Ok((ChannelReady { readable, writable: want_write }, woken));
            }
            loop {
                let now = self.now();
                if deadline.passed(now) {
                    let readable = want_read && self.bridge.has_parent_readable();
                    let woken = wake.is_some_and(WakePipe::clear_if_armed);
                    return Ok((ChannelReady { readable, writable: false }, woken));
                }
                let left = deadline.left(now);
                let slice = if wake.is_some() { left.min(Duration::from_micros(250)) } else { left };
                let readable = want_read && self.bridge.wait_parent_readable(slice);
                let woken = wake.is_some_and(WakePipe::clear_if_armed);
                if readable || woken {
                    return Ok((ChannelReady { readable, writable: false }, woken));
                }
            }
        }

        fn wait(mut self, deadline: Deadline) -> Result<RunWaited<Self>, RunError> {
            let (lock, cv) = &*self.finished;
            let Ok(mut guard) = lock.lock() else {
                return Ok(Waited::Ended(Reaped { exit: Exit::Exited(STOPPED), left: () }));
            };
            while guard.is_none() {
                let now = self.now();
                if deadline.passed(now) {
                    drop(guard);
                    return Ok(Waited::Running(self));
                }
                let slice = deadline.left(now).min(Duration::from_millis(50));
                let Ok((next, _)) = cv.wait_timeout(guard, slice) else {
                    return Ok(Waited::Ended(Reaped { exit: Exit::Exited(STOPPED), left: () }));
                };
                guard = next;
            }
            let exit = guard.take().expect("checked is_some");
            drop(guard);
            if let Some(handle) = self.runner.take() {
                drop(handle.join());
            }
            Ok(Waited::Ended(Reaped { exit: Self::exit_to_bstd(exit), left: () }))
        }

        fn kill(mut self) -> Result<Reaped<Self::Left>, RunError> {
            self.bridge.request_stop();
            let (lock, cv) = &*self.finished;
            let exit = if let Ok(mut guard) = lock.lock() {
                if let Some(ex) = guard.take() {
                    Self::exit_to_bstd(ex)
                } else if let Ok((mut guard, _)) = cv.wait_timeout(guard, Duration::from_millis(100)) {
                    guard.take().map_or(Exit::Signaled(9), Self::exit_to_bstd)
                } else {
                    Exit::Signaled(9)
                }
            } else {
                Exit::Signaled(9)
            };
            if let Some(handle) = self.runner.take() {
                drop(handle.join());
            }
            Ok(Reaped { exit, left: () })
        }

        fn terminate(&mut self) -> Result<(), RunError> {
            self.bridge.request_stop();
            Ok(())
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "tiered parent loop edge: each argument one handle, store, or output sink")]
fn run_program_tiered<'h, 'r, 'a, 'm, 't, 'b, 'id, F: Front<Maker = run_parent::VerifiedRunMaker<'h>>>(
    cx: &Cx,
    env: &bstd::env::Env,
    out_stream: &bstd::out::Out,
    err_stream: &bstd::out::Out,
    clock: &Clock,
    spawner: &Spawner,
    launch: &run_loop::Launch<'_>,
    route: LaunchRoute,
    #[cfg(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
        all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
    ))]
    inproc: &InProcessLaunch<'_>,
    needs: &mut Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, bstd::io::LentDriver>, Chosen<'r, 'a>>,
    ahead: &[u8],
    lent: &'m crate::store::CommandLent,
    builder: &'b Builder,
    machine: ExportLtoMachine,
    tier_arena: &'t Arena,
    procs: crate::job_texts::Procs<'_>,
    host_cores: usize,
    heap: &'static blaze_own::Heap,
    startup_spec_jobs: &mut AVec<'a, (run_parent::PooledJob, u64)>,
    tier_table: &mut SymbolTierTable<'id, 't>,
    brand_alloc: &BrandedAlloc<'id, Alloc<'a>>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'a>>,
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
    pending_typed_batches: &mut Vec<WorkerTypedBatch, SharedAlloc<'static>>,
    pending_dep_air: &mut Vec<DepBodyIrRecord, SharedAlloc<'static>>,
    hit_program_air: &mut AVec<'a, CasKey>,
    live_reload: Option<&mut crate::hot_reload::LiveReloadSession>,
    alloc: Alloc<'a>,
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
        lazy.watch().see(Step::Started);
        let child = in_process_jit::InProcessJitChild::start(inproc, clock, heap)
            .map_err(LoopError::Start)?;
        let mut dock = crate::split_pane_driver::NoopJitDock;
        let mut signals = in_process_jit::InProcessSignals;
        return run_program_tiered_with_child(
            cx,
            err_stream,
            clock,
            child,
            &mut dock,
            &mut signals,
            needs,
            lazy,
            ahead,
            lent,
            builder,
            machine,
            tier_arena,
            procs,
            host_cores,
            heap,
            startup_spec_jobs,
            tier_table,
            brand_alloc,
            opt_cas_keys,
            blzlir_cas_keys,
            pending_typed_batches,
            pending_dep_air,
            hit_program_air,
            live_reload,
            alloc,
        );
    }

    let (mut split_driver, pty_slave) = if route == LaunchRoute::WithGrants {
        (SplitPaneDriver::passthrough(), None)
    } else {
        SplitPaneDriver::prepare(env, out_stream, err_stream).map_err(LoopError::SplitPane)?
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
    lazy.watch().see(Step::Started);
    let Started { child, pipes: _ } = spawner.start_served(cx, &spec).map_err(LoopError::Start)?;
    split_driver.set_child_pid(child.id().0);
    // Close parent's copy of the PTY slave immediately after spawn so child exit triggers EOF/EIO
    // on the PTY master without hanging.
    drop(pty_slave);
    let mut held = ForegroundGuard::enter().map_err(LoopError::Signals)?;
    let ran = run_program_tiered_with_child(
        cx,
        err_stream,
        clock,
        child,
        &mut split_driver,
        &mut held,
        needs,
        lazy,
        ahead,
        lent,
        builder,
        machine,
        tier_arena,
        procs,
        host_cores,
        heap,
        startup_spec_jobs,
        tier_table,
        brand_alloc,
        opt_cas_keys,
        blzlir_cas_keys,
        pending_typed_batches,
        pending_dep_air,
        hit_program_air,
        live_reload,
        alloc,
    );
    drop(held);
    ran
}

#[expect(clippy::too_many_arguments, reason = "shared tiered JIT execution loop over in-process or simulated RunChild")]
fn run_program_tiered_with_child<
    'h,
    'r,
    'a,
    'm,
    't,
    'b,
    'id,
    C: RunChild,
    D: JitDock,
    S: ParentSignals,
    F: Front<Maker = run_parent::VerifiedRunMaker<'h>>,
>(
    cx: &Cx,
    err_stream: &bstd::out::Out,
    clock: &Clock,
    child: C,
    dock: &mut D,
    signals: &mut S,
    needs: &mut Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, bstd::io::LentDriver>, Chosen<'r, 'a>>,
    ahead: &[u8],
    lent: &'m crate::store::CommandLent,
    builder: &'b Builder,
    machine: ExportLtoMachine,
    tier_arena: &'t Arena,
    procs: crate::job_texts::Procs<'_>,
    host_cores: usize,
    heap: &'static blaze_own::Heap,
    startup_spec_jobs: &mut AVec<'a, (run_parent::PooledJob, u64)>,
    tier_table: &mut SymbolTierTable<'id, 't>,
    brand_alloc: &BrandedAlloc<'id, Alloc<'a>>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'a>>,
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
    pending_typed_batches: &mut Vec<WorkerTypedBatch, SharedAlloc<'static>>,
    pending_dep_air: &mut Vec<DepBodyIrRecord, SharedAlloc<'static>>,
    hit_program_air: &mut AVec<'a, CasKey>,
    mut live_reload: Option<&mut crate::hot_reload::LiveReloadSession>,
    alloc: Alloc<'a>,
) -> Result<Ran, LoopError>
where
    'm: 't,
    'h: 'b,
{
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

    let ran = {
        let scope = cx.scope();
        let avail_cores = host_cores.min(cx.workers() as usize);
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
        let pool_config = JitConfig {
            compile_workers: compile_want,
            tier_up_workers: tier_up_want,
            reserve_demand_workers: if compile_want >= 2 {
                base_jit_config.reserve_demand_workers.min(compile_want - 1).max(1)
            } else {
                0
            },
            max_speculative_queued: base_jit_config.max_speculative_queued,
            max_tier_up_inflight: tier_up_inflight,
            demand_bound: base_jit_config.demand_bound,
        };

        let result = {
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
                let (effective_compile_workers, effective_tier_up_workers) = match eager_pool.as_ref() {
                    Some(started) => (
                        u32::try_from(started.compile_workers()).unwrap_or(1).max(1),
                        u32::try_from(started.tier_up_workers()).unwrap_or(0),
                    ),
                    None => (compile_want, tier_up_want),
                };
                let jit_config = JitConfig {
                    compile_workers: effective_compile_workers,
                    tier_up_workers: effective_tier_up_workers,
                    reserve_demand_workers: if effective_compile_workers >= 2 {
                        base_jit_config.reserve_demand_workers.min(effective_compile_workers - 1).max(1)
                    } else {
                        0
                    },
                    max_speculative_queued: base_jit_config.max_speculative_queued,
                    max_tier_up_inflight: tier_up_inflight,
                    demand_bound: base_jit_config.demand_bound,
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
                    tier_up_in_flight: 0,
                };

                let result = drive_tiered_with_live(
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
                    tier_table,
                    brand_alloc,
                    opt_cas_keys,
                    blzlir_cas_keys,
                    live_reload.as_deref_mut().map(|s| (s, cx, err_stream)),
                    alloc,
                );
                dock.finish();

                // Persist any opt / BLZLIR03 / worker typed-batch records finished while the child
                // was exiting before shutting down the pool so `BZEX01` and post-run roots keep them.
                // When Tier-1 opt jobs were actually dispatched in flight (`tier_up_in_flight > 0`),
                // close worker inboxes first and drain `tier_up_done` up to `POST_EXIT_TIER_UP_DRAIN`
                // (250 ms, Rule 18 bounded; 0 ms on 100% warm runs) so short CLI runs persist opt,
                // then cooperatively stop remaining workers via `join_and_drain` so NO completed
                // opt or captured `BLZLIR03` outcome is ever discarded on shutdown.
                let mut remaining_tier_up = live_pool.tier_up_in_flight;
                let pool_opt = live_pool.pool.take();
                let cached_opt = live_pool.cached_lir_pool.take();
                if pool_opt.is_some() || cached_opt.is_some() {
                    let mut persist_done = |done: TierUpOutcome<'t>, remaining: &mut usize| {
                        *remaining = remaining.saturating_sub(1);
                        if let Some((lir_key, lir_bytes)) = done.built_lir {
                            blzlir_cache.insert(CodeSymbol(done.symbol), lir_bytes);
                            lazy.image_sources().0.persist_blzlir_bytes(
                                CodeSymbol(done.symbol),
                                done.base_key,
                                lir_key,
                                lir_bytes,
                            );
                        }
                        if let Some((record_id, code_bytes)) = done.compiled {
                            tier_table.save_opt(|| {
                                save_opt_cas_with_inlined(
                                    lent,
                                    done.symbol,
                                    done.base_key,
                                    isa,
                                    machine.features,
                                    code_bytes,
                                    done.inlined_callees,
                                    |s| needs.symbol_slot_key(s).map(|(_, k)| k.0.0),
                                    opt_cas_keys,
                                    alloc,
                                )
                            });
                            if needs.published_record(&done.symbol) == Some(RecordId(record_id)) {
                                tier_table.mark_newly_no_tierup(brand_alloc, done.symbol);
                            } else if OptForTierUp::check(code_bytes, lazy, needs).is_some() {
                                tier_table.record_promoted(
                                    brand_alloc,
                                    done.symbol,
                                    OptPromoted { record_id, code_bytes },
                                );
                            }
                        } else if !done.cancelled {
                            tier_table.mark_newly_no_tierup(brand_alloc, done.symbol);
                        }
                    };
                    if let Some(pool) = pool_opt.as_ref() {
                        while let Some(done) = pool.try_recv_tier_up() {
                            persist_done(done, &mut remaining_tier_up);
                        }
                    }
                    if let Some(cached) = cached_opt.as_ref() {
                        while let Some(done) = cached.try_recv_tier_up() {
                            persist_done(done, &mut remaining_tier_up);
                        }
                    }
                    if remaining_tier_up > 0 && result.is_ok() {
                        if let Some(pool) = pool_opt.as_ref() {
                            pool.close_inboxes();
                        }
                        if let Some(cached) = cached_opt.as_ref() {
                            cached.close_inboxes();
                        }
                        let drain_end = pool_clock.deadline_after(POST_EXIT_TIER_UP_DRAIN);
                        while remaining_tier_up > 0 {
                            if let Some(pool) = pool_opt.as_ref() {
                                let _ = pool.serve_procs();
                                while let Some(done) = pool.try_recv_tier_up() {
                                    persist_done(done, &mut remaining_tier_up);
                                }
                            }
                            if let Some(cached) = cached_opt.as_ref() {
                                while let Some(done) = cached.try_recv_tier_up() {
                                    persist_done(done, &mut remaining_tier_up);
                                }
                            }
                            if remaining_tier_up == 0 {
                                break;
                            }
                            let now_drain = clock.now().since_start();
                            if drain_end.passed(now_drain) {
                                break;
                            }
                            let slice = drain_end.left(now_drain).min(Duration::from_millis(20));
                            if let Some(pool) = pool_opt.as_ref() {
                                match pool.recv_tier_up_slice(slice) {
                                    Ok(Some(done)) => persist_done(done, &mut remaining_tier_up),
                                    Ok(None) => {}
                                    Err(()) => break,
                                }
                            } else if let Some(cached) = cached_opt.as_ref() {
                                match cached.recv_tier_up_slice(slice) {
                                    Ok(Some(done)) => persist_done(done, &mut remaining_tier_up),
                                    Ok(None) => {}
                                    Err(()) => break,
                                }
                            } else {
                                break;
                            }
                        }
                    }
                    if let Some(pool) = pool_opt {
                        let _ = pool.join_and_drain(
                            WALK_END_WAIT,
                            |done| persist_done(done, &mut remaining_tier_up),
                            |(_, outcome)| {
                                if let Some(batch) = outcome.pending {
                                    live_pool.pending_typed.push(batch);
                                }
                                if let Some(dep_ir) = outcome.dep_body_ir {
                                    live_pool.pending_dep_air.push(dep_ir);
                                }
                            },
                        );
                    }
                    if let Some(cached) = cached_opt {
                        let _ = cached.join_and_drain(WALK_END_WAIT, |done| {
                            persist_done(done, &mut remaining_tier_up);
                        });
                    }
                }
                drop(live_pool);
                result
            }
        }
        };

        let ending = cx.until(pool_clock.deadline_after(WALK_END_WAIT));
        let _ = scope.join(&ending);
        result
    };
    if let Some(backing) = backing_slot.get() {
        backing.source.drain_hit_program_air(hit_program_air);
    }

    ran
}

/// Resolves a Tier-1 opt tier-up dispatch payload for `(slot, sym, base_key)` without blocking
/// the parent thread on LIR lowering:
/// - O(1) `BLZLIR03` CAS hit -> warms [`BlzlirBodyCache`] (root + bounded CAS-cached direct callees)
///   and returns `TierUpDispatch::FromCachedLir`
/// - Otherwise -> `lazy.begin_blzlir_job(...)` -> `TierUpDispatch::LowerAndOptimize` (background worker!)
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
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Option<TierUpDispatch<'t>>
where
    'm: 't,
{
    let producer = lazy.image_sources().0.producer();
    let fast_hit: Option<(&'t [u8], Option<CasKey>, Option<CasKey>)> = lazy
        .image_sources()
        .0
        .blzlir_key(&sym)
        .and_then(|lir_key| {
            let cas_key = CasKey(ContentId(lir_key));
            match lent.get(&cas_key) {
                Ok(Some(held_lir)) => Some((held_lir.bytes, Some(cas_key), None)),
                Ok(None) => None,
                Err(why) => {
                    bstd::error::ignored(why, Ignore::OptionalOptCas);
                    None
                }
            }
        })
        .or_else(|| {
            load_blzlir_by_base_key(lent, sym, base_key, producer, isa, machine.features)
                .map(|(bytes, ptr, rec)| (bytes, Some(ptr), Some(rec)))
        })
        .or_else(|| {
            lazy.fetch_cached_blzlir(sym, base_key, producer, machine, lent)
                .map(|(bytes, key)| (bytes, Some(key), None))
        });
    if let Some((blzlir_bytes, k1, k2)) = fast_hit {
        if let Some(k) = k1 {
            blzlir_cas_keys.push(k);
        }
        if let Some(k) = k2 {
            blzlir_cas_keys.push(k);
        }
        if let Some(cache) = blzlir_cache {
            cache.insert(CodeSymbol(sym), blzlir_bytes);
            let mut direct_callees: AVec<'_, CodeSymbol> = Vec::new_in(alloc);
            scan_blzlir_direct_callees(blzlir_bytes, MAX_TIER1_CALLEE_PROBES, &mut direct_callees);
            for &callee_sym in direct_callees.iter() {
                if callee_sym.0 == sym || cache.contains(callee_sym) {
                    continue;
                }
                let callee_hit = lazy
                    .image_sources()
                    .0
                    .blzlir_key(&callee_sym.0)
                    .and_then(|lir_key| {
                        let cas_key = CasKey(ContentId(lir_key));
                        match lent.get(&cas_key) {
                            Ok(Some(h)) => Some((h.bytes, Some(cas_key), None)),
                            Ok(None) => None,
                            Err(why) => {
                                bstd::error::ignored(why, Ignore::OptionalOptCas);
                                None
                            }
                        }
                    })
                    .or_else(|| {
                        let (_, callee_base) = needs.symbol_slot_key(&callee_sym.0)?;
                        load_blzlir_by_base_key(
                            lent,
                            callee_sym.0,
                            callee_base.0.0,
                            producer,
                            isa,
                            machine.features,
                        )
                        .map(|(bytes, ptr, rec)| (bytes, Some(ptr), Some(rec)))
                    });
                if let Some((cbytes, ck1, ck2)) = callee_hit {
                    cache.insert(callee_sym, cbytes);
                    if let Some(k) = ck1 {
                        blzlir_cas_keys.push(k);
                    }
                    if let Some(k) = ck2 {
                        blzlir_cas_keys.push(k);
                    }
                }
            }
        }
        return Some(TierUpDispatch::FromCachedLir { slot, symbol: sym, base_key, blzlir_bytes });
    }
    match policy {
        TierUpLoweringPolicy::CachedOnly => None,
        TierUpLoweringPolicy::AllowFrontendLower => lazy
            .begin_blzlir_job(sym, base_key, producer, machine, shared)
            .map(|job| TierUpDispatch::LowerAndOptimize { slot, job }),
    }
}

/// Triggers proactive Tier-1 opt promotion for a published hot symbol (`weight >=
/// PGO_OPT_PROMOTE_THRESHOLD`) without waiting for `TIER_UP_CALL_THRESHOLD` runtime calls:
/// hits opt CAS immediately when available, otherwise dispatches `RequestTierUp { proactive: true }`
/// into `sched` under `policy` (`CachedOnly` never wakes a cold front end or poisons `no_tierup`).
/// Shared by startup promotion and live `JitEffect::FinishSpeculative` (Rule 30).
#[expect(clippy::too_many_arguments, reason = "proactive PGO Tier-1 opt trigger over CAS, Lazy, JitScheduler, and wire output")]
fn maybe_proactive_tier_up<'r, 'a, 'm, 't, 'id, F: Front, StoreD: Driver, BA: Allocator>(
    sym: [u8; 32],
    weight: u64,
    now: Nanos,
    policy: TierUpLoweringPolicy,
    needs: &Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    lent: &'m Lent<StoreD, StoreAlloc>,
    blzlir_cache: Option<&BlzlirBodyCache>,
    isa: Isa,
    machine: ExportLtoMachine,
    shared: SharedAlloc<'static>,
    tier_table: &mut SymbolTierTable<'id, 't>,
    brand_alloc: &BrandedAlloc<'id, BA>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'a>>,
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
    pending_tier_up_jobs: &mut ByHash<[u8; 32], TierUpDispatch<'t>, Alloc<'a>>,
    sched: &mut JitScheduler<'a>,
    out_flush: &mut OutFlush,
    out: &mut WireOut<Alloc<'a>>,
    tier_up_seq: &mut u64,
    out_effects: &mut AVec<'a, JitEffect>,
    alloc: Alloc<'a>,
) -> Result<(), LoopError>
where
    'm: 't,
{
    if weight < crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD
        || tier_table.should_skip_tier_up(&sym)
        || lazy.image_sources().0.is_opt_served_on_first_need(&sym)
        || sched.is_tier_up_known(TIERED_RUN_ID, RunSymbol(sym))
    {
        return Ok(());
    }
    let Some((slot, base_key)) = needs.symbol_slot_key(&sym) else {
        return Ok(());
    };
    let cached = match load_opt_cas_for_machine_with_deps(
        lent,
        sym,
        base_key.0.0,
        isa,
        machine.features,
        |s| needs.symbol_slot_key(s).map(|(_, k)| k.0.0),
        opt_cas_keys,
        alloc,
    ) {
        Ok(found) => found,
        Err(why) => {
            bstd::error::ignored(why, Ignore::OptionalOptCas);
            None
        }
    };
    let mut val_scratch: AVec<'_, u8> = Vec::new_in(alloc);
    if let Some((p, r, cached_bytes)) = cached
        && resolve_opt_values_in(lazy, sym, cached_bytes, &mut val_scratch)
    {
        opt_cas_keys.push((p, r));
        let Some(code) = OptForTierUp::check(cached_bytes, lazy, needs) else {
            return Ok(());
        };
        let record_id = blaze_blake3::hash(cached_bytes);
        if needs.published_record(&sym) == Some(RecordId(record_id)) {
            tier_table.mark_opt_verified_identical(brand_alloc, sym);
            tier_table.mark_newly_no_tierup(brand_alloc, sym);
            return Ok(());
        }
        tier_table.record_promoted(brand_alloc, sym, OptPromoted { record_id, code_bytes: cached_bytes });
        out_flush.compact(out);
        append_tier_up_ready(
            tier_up_seq,
            slot,
            sym,
            record_id,
            code,
            val_scratch.as_slice(),
            alloc,
            out,
        );
    } else if let Some(dispatch) = prepare_tier_up_dispatch(
        slot,
        sym,
        base_key.0.0,
        policy,
        needs,
        lazy,
        lent,
        blzlir_cache,
        isa,
        machine,
        shared,
        blzlir_cas_keys,
        alloc,
    ) {
        pending_tier_up_jobs.insert(sym, dispatch);
        sched
            .step(
                JitEvent::RequestTierUp {
                    run: TIERED_RUN_ID,
                    slot: SlotId(slot.0),
                    symbol: RunSymbol(sym),
                    priority: weight,
                    proactive: true,
                    now,
                },
                out_effects,
            )
            .map_err(|err| jit_sched_error(sym, err, shared))?;
    } else if policy == TierUpLoweringPolicy::AllowFrontendLower {
        tier_table.mark_newly_no_tierup(brand_alloc, sym);
    }
    Ok(())
}

/// Processes all queued `JitScheduler` effects (including cascading follow-on effects from
/// `ResumeBlockedDemand`, newly discovered static dependencies, cached pass-through publishes,
/// and newly discovered callees). Extracted from `drive_tiered` so the 5 loop drain points share
/// one code path instead of expanding a 450-line macro five times.
#[expect(clippy::too_many_arguments, reason = "shared effect-drain helper for drive_tiered")]
fn drain_tiered_effects<'r, 'a, 'm, 't, 'id, C, F, StoreD, P, D, BA>(
    now_ns: blaze_run::Nanos,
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
    brand_alloc: &BrandedAlloc<'id, BA>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'a>>,
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
    sched: &mut JitScheduler<'a>,
    open: &mut bool,
    served: &mut u64,
    out_flush: &mut OutFlush,
    tier_up_seq: &mut u64,
    pending_compile_jobs: &mut ByHash<[u8; 32], run_parent::PooledJob, Alloc<'a>>,
    pending_tier_up_jobs: &mut ByHash<[u8; 32], TierUpDispatch<'t>, Alloc<'a>>,
    pending_osr_ready: &mut ByHash<([u8; 32], u32), PendingOsrReady<'a>, Alloc<'a>>,
    settle_blocked: &mut ByHash<[u8; 32], [u8; 32], Alloc<'a>>,
    effects: &mut AVec<'a, JitEffect>,
    follow_effects: &mut AVec<'a, JitEffect>,
    new_spec_jobs: &mut AVec<'a, (run_parent::PooledJob, u64)>,
    new_cached_ready: &mut AVec<'a, [u8; 32]>,
    alloc: Alloc<'a>,
) -> Result<(), LoopError>
where
    'm: 't,
    C: RunChild,
    F: Front,
    StoreD: Driver,
    P: TieredPool<'r, 'a, 'm, 't, F, StoreD>,
    D: JitDock,
    BA: Allocator,
{
    let elapsed_ms_of = |at: Duration| u64::try_from(at.saturating_sub(run_start).as_millis()).unwrap_or(u64::MAX);
    loop {
        while !effects.is_empty() {
            follow_effects.clear();
            for effect in effects.iter().copied() {
                match effect {
                    JitEffect::DispatchCompile { worker, symbol, .. } => {
                        if let Some(job) = pending_compile_jobs.remove(&symbol.0) {
                            pool.dispatch_compile(worker, job, lazy)?;
                            let at_ms = elapsed_ms_of(child.now());
                            if dock.wants_labels() {
                                let mut lbl = DockLabelBuf::new();
                                format_dock_symbol(lazy, symbol.0, &mut lbl);
                                dock.begin_worker(u16::try_from(worker.0).unwrap_or(0), JitTier::Jit, lbl.as_str(), at_ms);
                            } else {
                                dock.begin_worker(u16::try_from(worker.0).unwrap_or(0), JitTier::Jit, "", at_ms);
                            }
                        } else {
                            // Never silently drop a dispatched compile (rule 3/18): if a
                            // resumed/re-blocked demand reached `DispatchCompile` without a
                            // staged job, re-probe `lazy` (clearing any stale in-flight mark
                            // for `symbol` itself) so the worker is either dispatched or
                            // released immediately instead of leaking until the 60s timeout.
                            let probe = match lazy
                                .begin_pooled_demand(&WireSymbol(symbol.0), shared)
                                .map_err(LoopError::Parent)?
                            {
                                run_parent::PooledLookup::AlreadyInFlight { waiting_on }
                                    if waiting_on == symbol.0 =>
                                {
                                    let _ = lazy
                                        .abandon_pooled_symbol(symbol.0)
                                        .map_err(LoopError::Parent)?;
                                    lazy.begin_pooled_demand(&WireSymbol(symbol.0), shared)
                                        .map_err(LoopError::Parent)?
                                }
                                other => other,
                            };
                            match probe {
                                run_parent::PooledLookup::Begun(job) if job.symbol == symbol.0 => {
                                    pool.dispatch_compile(worker, job, lazy)?;
                                    let at_ms = elapsed_ms_of(child.now());
                                    if dock.wants_labels() {
                                        let mut lbl = DockLabelBuf::new();
                                        format_dock_symbol(lazy, symbol.0, &mut lbl);
                                        dock.begin_worker(
                                            u16::try_from(worker.0).unwrap_or(0),
                                            JitTier::Jit,
                                            lbl.as_str(),
                                            at_ms,
                                        );
                                    } else {
                                        dock.begin_worker(u16::try_from(worker.0).unwrap_or(0), JitTier::Jit, "", at_ms);
                                    }
                                }
                                run_parent::PooledLookup::Begun(dep_job) => {
                                    let dep = dep_job.symbol;
                                    pending_compile_jobs.insert(dep, dep_job);
                                    settle_blocked.insert(symbol.0, dep);
                                    sched
                                        .step(
                                            JitEvent::CompileFinished {
                                                worker,
                                                run: TIERED_RUN_ID,
                                                symbol,
                                                ok: true,
                                                now: now_ns,
                                            },
                                            follow_effects,
                                        )
                                        .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                                }
                                run_parent::PooledLookup::Ready
                                | run_parent::PooledLookup::Unknown => {
                                    sched
                                        .step(
                                            JitEvent::CompileFinished {
                                                worker,
                                                run: TIERED_RUN_ID,
                                                symbol,
                                                ok: true,
                                                now: now_ns,
                                            },
                                            follow_effects,
                                        )
                                        .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                                }
                                run_parent::PooledLookup::AlreadyInFlight { waiting_on }
                                    if waiting_on != symbol.0 =>
                                {
                                    settle_blocked.insert(symbol.0, waiting_on);
                                    sched
                                        .step(
                                            JitEvent::CompileFinished {
                                                worker,
                                                run: TIERED_RUN_ID,
                                                symbol,
                                                ok: true,
                                                now: now_ns,
                                            },
                                            follow_effects,
                                        )
                                        .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                                }
                                run_parent::PooledLookup::AlreadyInFlight { .. } => {
                                    sched
                                        .step(
                                            JitEvent::CompileFinished {
                                                worker,
                                                run: TIERED_RUN_ID,
                                                symbol,
                                                ok: false,
                                                now: now_ns,
                                            },
                                            follow_effects,
                                        )
                                        .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                                }
                            }
                        }
                    }
                    JitEffect::SettleDemand { symbol, .. } => {
                        match lazy.begin_pooled_demand(&WireSymbol(symbol.0), shared).map_err(LoopError::Parent)? {
                            run_parent::PooledLookup::Ready | run_parent::PooledLookup::Unknown => {
                                settle_blocked.remove(&symbol.0);
                            }
                            run_parent::PooledLookup::Begun(dep_job) => {
                                let dep = dep_job.symbol;
                                pending_compile_jobs.insert(dep, dep_job);
                                settle_blocked.insert(symbol.0, dep);
                            }
                            run_parent::PooledLookup::AlreadyInFlight { waiting_on } => {
                                settle_blocked.insert(symbol.0, waiting_on);
                            }
                        }
                    }
                    JitEffect::WakeWaiter { symbol, waiter, .. } => {
                        if let Some(&dep) = settle_blocked.get(&symbol.0) {
                            let aff = pending_compile_jobs.get(&dep).map(|j| j.order.tabled.0 as u64);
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
                                let _ = out_flush.flush(child, out, bounds, open, false)?;
                                lazy.prefetch_last_served(
                                    tier_table.has_pgo_weights().then_some(&*tier_table as &dyn PgoWeights),
                                    jit_config.max_speculative_queued,
                                    shared,
                                    new_spec_jobs,
                                    new_cached_ready,
                                );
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
                                match lazy
                                    .begin_pooled_demand(&WireSymbol(symbol.0), shared)
                                    .map_err(LoopError::Parent)?
                                {
                                    run_parent::PooledLookup::Begun(dep_job) => {
                                        let dep = dep_job.symbol;
                                        let aff = Some(dep_job.order.tabled.0 as u64);
                                        pending_compile_jobs.insert(dep, dep_job);
                                        if dep == symbol.0 {
                                            sched
                                                .step_with_affinity(
                                                    JitEvent::DemandTrap {
                                                        run: TIERED_RUN_ID,
                                                        symbol,
                                                        waiter,
                                                    },
                                                    aff,
                                                    follow_effects,
                                                )
                                                .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                                        } else {
                                            settle_blocked.insert(symbol.0, dep);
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
                                        }
                                    }
                                    run_parent::PooledLookup::AlreadyInFlight { waiting_on } => {
                                        let aff = pending_compile_jobs
                                            .get(&waiting_on)
                                            .map(|j| j.order.tabled.0 as u64);
                                        if waiting_on == symbol.0 {
                                            sched
                                                .step_with_affinity(
                                                    JitEvent::DemandTrap {
                                                        run: TIERED_RUN_ID,
                                                        symbol,
                                                        waiter,
                                                    },
                                                    aff,
                                                    follow_effects,
                                                )
                                                .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                                        } else {
                                            settle_blocked.insert(symbol.0, waiting_on);
                                            sched
                                                .step_with_affinity(
                                                    JitEvent::BlockDemandOn {
                                                        run: TIERED_RUN_ID,
                                                        symbol,
                                                        dep: RunSymbol(waiting_on),
                                                        waiter: Some(waiter),
                                                        now: now_ns,
                                                    },
                                                    aff,
                                                    follow_effects,
                                                )
                                                .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                                        }
                                    }
                                    run_parent::PooledLookup::Ready
                                    | run_parent::PooledLookup::Unknown => {
                                        return Err(LoopError::Parent(ParentError::NotReady {
                                            symbol: symbol.0,
                                        }));
                                    }
                                }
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
                            DemandFailWhy::CompileFailed => {}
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
                                    maybe_proactive_tier_up(
                                        symbol.0,
                                        weight,
                                        now_ns,
                                        TierUpLoweringPolicy::CachedOnly,
                                        needs,
                                        lazy,
                                        lent,
                                        pool.blzlir_cache(),
                                        isa,
                                        machine,
                                        shared,
                                        tier_table,
                                        brand_alloc,
                                        opt_cas_keys,
                                        blzlir_cas_keys,
                                        pending_tier_up_jobs,
                                        sched,
                                        out_flush,
                                        out,
                                        tier_up_seq,
                                        follow_effects,
                                        alloc,
                                    )?;
                                }
                            }
                        }
                    }
                    JitEffect::AbandonSpeculative { symbol, .. }
                    | JitEffect::EvictSpeculative { symbol, .. }
                    | JitEffect::AbandonQueued { symbol, .. } => {
                        pending_compile_jobs.remove(&symbol.0);
                        let _ = lazy.abandon_pooled_symbol(symbol.0).map_err(LoopError::Parent)?;
                    }
                    JitEffect::ResumeBlockedDemand { symbol, .. } => {
                        match lazy.begin_pooled_demand(&WireSymbol(symbol.0), shared).map_err(LoopError::Parent)? {
                            run_parent::PooledLookup::Ready | run_parent::PooledLookup::Unknown => {
                                settle_blocked.remove(&symbol.0);
                                sched.settle_resumed_demand(TIERED_RUN_ID, symbol, follow_effects);
                            }
                            run_parent::PooledLookup::Begun(job) => {
                                let dep = job.symbol;
                                let aff = Some(job.order.tabled.0 as u64);
                                pending_compile_jobs.insert(dep, job);
                                if dep == symbol.0 {
                                    sched.promote_resumed_to_compile_with_affinity(
                                        TIERED_RUN_ID,
                                        symbol,
                                        aff,
                                        follow_effects,
                                    );
                                } else {
                                    sched
                                        .step_with_affinity(
                                            JitEvent::BlockDemandOn {
                                                run: TIERED_RUN_ID,
                                                symbol,
                                                dep: RunSymbol(dep),
                                                waiter: None,
                                                now: now_ns,
                                            },
                                            aff,
                                            follow_effects,
                                        )
                                        .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                                }
                            }
                            run_parent::PooledLookup::AlreadyInFlight { waiting_on } => {
                                let aff = pending_compile_jobs
                                    .get(&waiting_on)
                                    .map(|j| j.order.tabled.0 as u64);
                                if waiting_on == symbol.0 {
                                    sched.promote_resumed_to_compile_with_affinity(
                                        TIERED_RUN_ID,
                                        symbol,
                                        aff,
                                        follow_effects,
                                    );
                                } else {
                                    sched
                                        .step_with_affinity(
                                            JitEvent::BlockDemandOn {
                                                run: TIERED_RUN_ID,
                                                symbol,
                                                dep: RunSymbol(waiting_on),
                                                waiter: None,
                                                now: now_ns,
                                            },
                                            aff,
                                            follow_effects,
                                        )
                                        .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                                }
                            }
                        }
                    }
                    JitEffect::DispatchTierUp { worker, symbol, .. } => {
                        if let Some(dispatch) = pending_tier_up_jobs.remove(&symbol.0) {
                            if !pool.dispatch_tier_up(worker, dispatch, lazy)? {
                                sched
                                    .step(
                                        JitEvent::TierUpFinished {
                                            worker,
                                            run: TIERED_RUN_ID,
                                            symbol,
                                            ok: false,
                                            now: now_ns,
                                        },
                                        follow_effects,
                                    )
                                    .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                            } else {
                                let at_ms = elapsed_ms_of(child.now());
                                if dock.wants_labels() {
                                    let mut lbl = DockLabelBuf::new();
                                    format_dock_symbol(lazy, symbol.0, &mut lbl);
                                    dock.begin_worker(
                                        u16::try_from(worker.0).unwrap_or(0),
                                        JitTier::Opt,
                                        lbl.as_str(),
                                        at_ms,
                                    );
                                } else {
                                    dock.begin_worker(u16::try_from(worker.0).unwrap_or(0), JitTier::Opt, "", at_ms);
                                }
                            }
                        } else {
                            sched
                                .step(
                                    JitEvent::TierUpFinished {
                                        worker,
                                        run: TIERED_RUN_ID,
                                        symbol,
                                        ok: false,
                                        now: now_ns,
                                    },
                                    follow_effects,
                                )
                                .map_err(|err| jit_sched_error(symbol.0, err, shared))?;
                        }
                    }
                    JitEffect::EmitTierUpReady { slot, symbol, .. } => {
                        if *open
                            && let Some(prom) = tier_table.promoted_of(&symbol.0)
                        {
                            let mut val_scratch: AVec<'_, u8> = Vec::new_in(alloc);
                            out_flush.compact(out);
                            if let Some(code) = OptForTierUp::check(prom.code_bytes, lazy, needs)
                                && resolve_opt_values_in(lazy, symbol.0, prom.code_bytes, &mut val_scratch)
                            {
                                append_tier_up_ready(
                                    tier_up_seq,
                                    Slot(slot.0),
                                    symbol.0,
                                    prom.record_id,
                                    code,
                                    val_scratch.as_slice(),
                                    alloc,
                                    out,
                                );
                            } else {
                                append_tier_up_skip(tier_up_seq, Slot(slot.0), symbol.0, alloc, out);
                            }
                        }
                    }
                    JitEffect::EmitTierUpSkip { slot, symbol, .. } => {
                        pending_tier_up_jobs.remove(&symbol.0);
                        if *open {
                            out_flush.compact(out);
                            append_tier_up_skip(tier_up_seq, Slot(slot.0), symbol.0, alloc, out);
                        }
                    }
                    JitEffect::DispatchOsr { run, symbol, header, .. } => {
                        let ok = if let Some(ready) = compile_osr_ready_payload(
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
                            pending_osr_ready.insert((symbol.0, header), ready);
                            true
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
                        if let Some(ready) = pending_osr_ready.remove(&(symbol.0, header))
                            && *open
                        {
                            out_flush.compact(out);
                            append_osr_ready(
                                tier_up_seq,
                                Slot(slot.0),
                                symbol.0,
                                header,
                                ready.record_id,
                                ready.code_bytes.as_slice(),
                                ready.values.as_slice(),
                                alloc,
                                out,
                            );
                        }
                    }
                }
            }
            effects.clear();
            core::mem::swap(effects, follow_effects);
        }
        if !new_cached_ready.is_empty() {
            for sym in new_cached_ready.drain(..) {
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
                        maybe_proactive_tier_up(
                            sym,
                            weight,
                            now_ns,
                            TierUpLoweringPolicy::CachedOnly,
                            needs,
                            lazy,
                            lent,
                            pool.blzlir_cache(),
                            isa,
                            machine,
                            shared,
                            tier_table,
                            brand_alloc,
                            opt_cas_keys,
                            blzlir_cas_keys,
                            pending_tier_up_jobs,
                            sched,
                            out_flush,
                            out,
                            tier_up_seq,
                            effects,
                            alloc,
                        )?;
                    }
                }
            }
        }
        if new_spec_jobs.is_empty() && effects.is_empty() {
            break;
        }
        for (job, weight) in new_spec_jobs.drain(..) {
            let sym = job.symbol;
            if sched.is_compile_active(TIERED_RUN_ID, RunSymbol(sym)) {
                // Already promoted to Demand while draining `effects` above; keep `lazy.in_flight`
                // intact (never abandon an active compile!).
                continue;
            }
            let aff = Some(job.order.tabled.0 as u64);
            pending_compile_jobs.insert(sym, job);
            sched
                .step_with_affinity(
                    JitEvent::EnqueueSpeculative {
                        run: TIERED_RUN_ID,
                        symbol: RunSymbol(sym),
                        weight,
                        now: now_ns,
                    },
                    aff,
                    effects,
                )
                .map_err(|err| jit_sched_error(sym, err, shared))?;
        }
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "tiered loop driver over sans-IO JitScheduler, shared OutFlush, TieredPool, and JitDock")]
fn drive_tiered<'r, 'a, 'm, 't, 'id, C, S, F, StoreD, P, D, BA>(
    child: C,
    needs: &mut Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    ahead: &[u8],
    bounds: &Bounds,
    signals: &mut S,
    inbox: &mut AVec<'a, u8>,
    out: &mut WireOut<Alloc<'a>>,
    lent: &'m Lent<StoreD, StoreAlloc>,
    isa: Isa,
    machine: ExportLtoMachine,
    jit_config: JitConfig,
    pool: &mut P,
    dock: &mut D,
    shared: SharedAlloc<'static>,
    startup_spec_jobs: &mut AVec<'a, (run_parent::PooledJob, u64)>,
    tier_table: &mut SymbolTierTable<'id, 't>,
    brand_alloc: &BrandedAlloc<'id, BA>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'a>>,
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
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
    BA: Allocator,
{
    drive_tiered_with_live(
        child,
        needs,
        lazy,
        ahead,
        bounds,
        signals,
        inbox,
        out,
        lent,
        isa,
        machine,
        jit_config,
        pool,
        dock,
        shared,
        startup_spec_jobs,
        tier_table,
        brand_alloc,
        opt_cas_keys,
        blzlir_cas_keys,
        None,
        alloc,
    )
}

#[expect(clippy::too_many_arguments, reason = "tiered loop driver over sans-IO JitScheduler, shared OutFlush, TieredPool, JitDock, and optional live hot-reload session")]
fn drive_tiered_with_live<'r, 'a, 'm, 't, 'id, C, S, F, StoreD, P, D, BA>(
    mut child: C,
    needs: &mut Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    ahead: &[u8],
    bounds: &Bounds,
    signals: &mut S,
    inbox: &mut AVec<'a, u8>,
    out: &mut WireOut<Alloc<'a>>,
    lent: &'m Lent<StoreD, StoreAlloc>,
    isa: Isa,
    machine: ExportLtoMachine,
    jit_config: JitConfig,
    pool: &mut P,
    dock: &mut D,
    shared: SharedAlloc<'static>,
    startup_spec_jobs: &mut AVec<'a, (run_parent::PooledJob, u64)>,
    tier_table: &mut SymbolTierTable<'id, 't>,
    brand_alloc: &BrandedAlloc<'id, BA>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'a>>,
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
    mut live_reload: Option<(&mut crate::hot_reload::LiveReloadSession, &Cx, &bstd::out::Out)>,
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
    BA: Allocator,
{
    let mut sched = JitScheduler::new(jit_config, alloc).map_err(|_| LoopError::Parent(ParentError::NothingAsked))?;
    let run_start = child.now();
    let elapsed_ms_of = |at: Duration| u64::try_from(at.saturating_sub(run_start).as_millis()).unwrap_or(u64::MAX);
    let total_workers = u16::try_from(jit_config.compile_workers.saturating_add(jit_config.tier_up_workers))
        .unwrap_or(u16::MAX);
    dock.set_total_workers(total_workers);
    let mut open = true;
    let mut served = 0u64;
    let mut torn = None;
    let mut relay = Relay::new(bounds.grace);
    let mut out_flush = OutFlush::new();
    let mut tier_up_seq = 1u64;

    let mut pending_compile_jobs: ByHash<[u8; 32], run_parent::PooledJob, Alloc<'a>> = ByHash::new_in(alloc);
    let mut pending_tier_up_jobs: ByHash<[u8; 32], TierUpDispatch<'t>, Alloc<'a>> = ByHash::new_in(alloc);
    let mut pending_osr_ready: ByHash<([u8; 32], u32), PendingOsrReady<'a>, Alloc<'a>> = ByHash::new_in(alloc);
    let mut settle_blocked: ByHash<[u8; 32], [u8; 32], Alloc<'a>> = ByHash::new_in(alloc);
    let mut effects: AVec<'a, JitEffect> = Vec::new_in(alloc);
    let mut follow_effects: AVec<'a, JitEffect> = Vec::new_in(alloc);
    let mut new_spec_jobs: AVec<'a, (run_parent::PooledJob, u64)> = Vec::new_in(alloc);
    let mut new_cached_ready: AVec<'a, [u8; 32]> = Vec::new_in(alloc);

    out_flush.queue_ahead(ahead, out)?;

    macro_rules! drain_effects {
        ($now_ns:expr) => {
            drain_tiered_effects(
                $now_ns,
                run_start,
                &mut child,
                bounds,
                needs,
                lazy,
                out,
                lent,
                isa,
                machine,
                jit_config,
                pool,
                dock,
                shared,
                tier_table,
                brand_alloc,
                opt_cas_keys,
                blzlir_cas_keys,
                &mut sched,
                &mut open,
                &mut served,
                &mut out_flush,
                &mut tier_up_seq,
                &mut pending_compile_jobs,
                &mut pending_tier_up_jobs,
                &mut pending_osr_ready,
                &mut settle_blocked,
                &mut effects,
                &mut follow_effects,
                &mut new_spec_jobs,
                &mut new_cached_ready,
                alloc,
            )?;
        };
    }

    // 1. Enqueue PGO-weighted startup speculative pre-warm jobs immediately while the child boots.
    let boot_now = nanos_of(child.now());
    for (job, weight) in startup_spec_jobs.drain(..) {
        let sym = job.symbol;
        if sched.is_compile_active(TIERED_RUN_ID, RunSymbol(sym)) {
            continue;
        }
        let aff = Some(job.order.tabled.0 as u64);
        pending_compile_jobs.insert(sym, job);
        sched
            .step_with_affinity(
                JitEvent::EnqueueSpeculative {
                    run: TIERED_RUN_ID,
                    symbol: RunSymbol(sym),
                    weight,
                    now: boot_now,
                },
                aff,
                &mut effects,
            )
            .map_err(|err| jit_sched_error(sym, err, shared))?;
    }

    // 2. Proactive PGO Tier-1 opt promotion for already-placed hot symbols (`weight >= PGO_OPT_PROMOTE_THRESHOLD`).
    if tier_table.has_pgo_weights() {
        let mut raw: AVec<'a, ([u8; 32], u64)> = Vec::new_in(alloc);
        tier_table.for_each(&mut |sym, weight| {
            raw.push((sym, weight));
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
            maybe_proactive_tier_up(
                cand.symbol,
                cand.weight,
                boot_now,
                TierUpLoweringPolicy::CachedOnly,
                needs,
                lazy,
                lent,
                pool.blzlir_cache(),
                isa,
                machine,
                shared,
                tier_table,
                brand_alloc,
                opt_cas_keys,
                blzlir_cas_keys,
                &mut pending_tier_up_jobs,
                &mut sched,
                &mut out_flush,
                out,
                &mut tier_up_seq,
                &mut effects,
                alloc,
            )?;
        }
    }
    drain_effects!(boot_now);

    loop {
        // 1. Relay any pending proc-macro runner requests from Tier-0 / Tier-1 worker threads.
        pool.serve_procs()?;

        let now = child.now();
        let now_ns = nanos_of(now);

        // 2. Drain ALL completed Tier-0 compiles non-blockingly and feed `JitScheduler`.
        while let Some(done) = pool.try_recv_compile()? {
            let mut fatal_demand: Option<ParentError> = None;
            let ok = match done.result {
                Ok(CompileResult::Made(made)) => {
                    lazy.note_worker_make(made.make_ns, made.sizes.as_ref());
                    let finished = lazy
                        .finish_pooled_symbol(
                            done.symbol,
                            made.entry.as_slice(),
                            made.lir.as_deref(),
                            made.poly_artifact.as_ref(),
                            tier_table.has_pgo_weights().then_some(&*tier_table as &dyn PgoWeights),
                            jit_config.max_speculative_queued,
                            shared,
                            &mut new_spec_jobs,
                            &mut new_cached_ready,
                        )
                        .map_err(LoopError::Parent)?;
                    let _ = finished;
                    tier_table.record_fast_compiled(brand_alloc, done.symbol);
                    true
                }
                Ok(CompileResult::VerifiedHit { key, under }) => {
                    let finished = lazy
                        .finish_pooled_verified_hit(
                            done.symbol,
                            key,
                            under,
                            tier_table.has_pgo_weights().then_some(&*tier_table as &dyn PgoWeights),
                            jit_config.max_speculative_queued,
                            shared,
                            &mut new_spec_jobs,
                            &mut new_cached_ready,
                        )
                        .map_err(LoopError::Parent)?;
                    let _ = finished;
                    true
                }
                Err(refusal) => {
                    if let Some(err) = lazy.fail_pooled_demand(done.symbol, refusal).map_err(LoopError::Parent)? {
                        fatal_demand = Some(err);
                    }
                    false
                }
            };
            dock.end_worker(u16::try_from(done.worker.0).unwrap_or(0), JitTier::Jit, ok, elapsed_ms_of(now));
            let sched_err = sched
                .step(
                    JitEvent::CompileFinished {
                        worker: done.worker,
                        run: TIERED_RUN_ID,
                        symbol: RunSymbol(done.symbol),
                        ok,
                        now: now_ns,
                    },
                    &mut effects,
                )
                .err();
            if let Some(err) = fatal_demand {
                return Err(LoopError::Parent(err));
            }
            if let Some(err) = sched_err {
                return Err(jit_sched_error(done.symbol, err, shared));
            }
            drain_effects!(now_ns);
        }

        // 3. Drain ALL completed Tier-1 opt optimizations non-blockingly and persist to CAS.
        while let Some(done) = pool.try_recv_tier_up() {
            if let Some((lir_key, lir_bytes)) = done.built_lir {
                if let Some(cache) = pool.blzlir_cache() {
                    cache.insert(CodeSymbol(done.symbol), lir_bytes);
                }
                lazy.image_sources().0.persist_blzlir_bytes(CodeSymbol(done.symbol), done.base_key, lir_key, lir_bytes);
            }
            let ok = if let Some((record_id, code_bytes)) = done.compiled {
                tier_table.save_opt(|| {
                    save_opt_cas_with_inlined(
                        lent,
                        done.symbol,
                        done.base_key,
                        isa,
                        machine.features,
                        code_bytes,
                        done.inlined_callees,
                        |s| needs.symbol_slot_key(s).map(|(_, k)| k.0.0),
                        opt_cas_keys,
                        alloc,
                    )
                });
                if needs.published_record(&done.symbol) == Some(RecordId(record_id)) {
                    tier_table.mark_opt_verified_identical(brand_alloc, done.symbol);
                    tier_table.mark_newly_no_tierup(brand_alloc, done.symbol);
                    false
                } else if OptForTierUp::check(code_bytes, lazy, needs).is_some() {
                    tier_table.record_promoted(
                        brand_alloc,
                        done.symbol,
                        OptPromoted { record_id, code_bytes },
                    );
                    true
                } else {
                    false
                }
            } else {
                if !done.cancelled {
                    tier_table.mark_newly_no_tierup(brand_alloc, done.symbol);
                }
                false
            };
            dock.end_worker(u16::try_from(done.worker.0).unwrap_or(0), JitTier::Opt, ok, elapsed_ms_of(now));
            sched
                .step(
                    JitEvent::TierUpFinished {
                        worker: done.worker,
                        run: TIERED_RUN_ID,
                        symbol: RunSymbol(done.symbol),
                        ok,
                        now: now_ns,
                    },
                    &mut effects,
                )
                .map_err(|err| jit_sched_error(done.symbol, err, shared))?;
            drain_effects!(now_ns);
        }

        // 4. Advance `JitScheduler` deadline clock (Rule 18 bounded demand wait) and poll live
        //    hot-reload file watcher (`blaze run --live` / `--hot`).
        sched
            .step(JitEvent::Tick { now: now_ns }, &mut effects)
            .map_err(|err| jit_sched_error([0; 32], err, shared))?;
        drain_effects!(now_ns);
        if let Some((live, live_cx, live_err)) = live_reload.as_mut() {
            if open {
                out_flush.compact(out);
                let _ = live.sync_published_slots(needs, out, &mut tier_up_seq);
            }
            match live.poll_ready_batch(now_ns.0) {
                Ok(Some(batch)) if !batch.paths.is_empty() => {
                    match live.inspect_batch_changes(&batch) {
                        Ok(changed_fns) => {
                            for (path, fn_name, sig_changed) in changed_fns {
                                let fn_name = fn_name.as_str();
                                if sig_changed {
                                    let _ = live_err.line(
                                        live_cx,
                                        format_args!(
                                            "[blaze live] hot-reload refused ({fn_name} in {}): signature changed — live process untouched",
                                            path.display()
                                        ),
                                    );
                                } else {
                                    let _ = live_err.line(
                                        live_cx,
                                        format_args!(
                                            "[blaze live] change detected in {} ({fn_name}) [gen #{}]",
                                            path.display(),
                                            live.generation()
                                        ),
                                    );
                                }
                            }
                        }
                        Err(syntax_err) => {
                            // Rule 3: report exact compile error without killing live child.
                            let _ = live_err.line(
                                live_cx,
                                format_args!("[blaze live] compile error: {syntax_err}"),
                            );
                        }
                    }
                }
                Ok(Some(_)) | Ok(None) => {}
                Err(why) => {
                    let _ = live_err.line(live_cx, format_args!("{why}"));
                }
            }
        }

        // 5. Run deadline, signal relay, CommandInterrupt Ctrl-C check, and live split-pane pump.
        let now = child.now();
        dock.pump(elapsed_ms_of(now), signals.take_winch());
        if live_reload.is_some()
            && let Some(by) = bstd::procs::CancelToken::active().reason()
        {
            sched
                .step(JitEvent::RunEnded { run: TIERED_RUN_ID }, &mut effects)
                .map_err(|err| jit_sched_error([0; 32], err, shared))?;
            let killed = child.kill().map_err(LoopError::Child)?;
            dock.finish();
            return Ok(Ran {
                status: 128u8.saturating_add(by.number()),
                served,
                torn,
                terminated: true,
            });
        }
        if bounds.until.passed(now) {
            let killed = child.kill().map_err(LoopError::Child)?;
            dock.finish();
            return Err(LoopError::Deadline { at: now, killed: killed.exit });
        }
        let terminate = signals.take_terminate(now);
        match relay.turn(now, terminate) {
            RelayAct::Nothing => {}
            RelayAct::Kill => {
                sched
                    .step(JitEvent::RunEnded { run: TIERED_RUN_ID }, &mut effects)
                    .map_err(|err| jit_sched_error([0; 32], err, shared))?;
                let killed = child.kill().map_err(LoopError::Child)?;
                dock.finish();
                return Ok(Ran { status: status_of(killed.exit), served, torn, terminated: true });
            }
            RelayAct::Forward => child.terminate().map_err(LoopError::Child)?,
        }
        let grace_end = relay.bound();

        // 6. Flush pending wire bytes through shared `run_loop::OutFlush` (Rule 30).
        if let FlushAct::Deadline(at) = out_flush.flush(&mut child, out, bounds, &mut open, true)? {
            let killed = child.kill().map_err(LoopError::Child)?;
            dock.finish();
            return Err(LoopError::Deadline { at, killed: killed.exit });
        }

        // 7. Zero-missed-wakeup disarm before `poll()`: if any worker signaled the coalesced wake
        //    pipe since our last drain, clear it and loop back immediately to re-drain channels.
        if pool.wake_pipe().is_some_and(WakePipe::clear_if_armed) {
            continue;
        }

        let write_bound = out_flush.write_bound(bounds.write);
        let has_wake_pipe = pool.wake_pipe().is_some();
        let poll_tick = if live_reload.is_some() {
            bounds.tick.min(Duration::from_millis(25))
        } else if sched.has_inflight() && !has_wake_pipe {
            bounds.tick.min(ACTIVE_POLL_TICK)
        } else {
            bounds.tick
        };
        let live_dl = live_reload
            .as_ref()
            .and_then(|(live, _, _)| live.next_deadline_ns())
            .map_or(Deadline::NEVER, |dl_ns| {
                let cur_ns = nanos_of(now);
                Deadline::after(now, Duration::from_nanos(dl_ns.saturating_sub(cur_ns.0)))
            });
        let demand_dl = sched.next_deadline().map_or(Deadline::NEVER, |dl| {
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

        if open {
            let mut try_recv = true;
            let mut recv_deadline = tick;
            let wake = pool.wake_pipe();
            let pty_fd = dock.pty_master_fd();
            if wake.is_some() || pty_fd.is_some() || out_flush.has_pending(out) {
                let polled = child
                    .wait_ready_or_wake_fd(true, out_flush.has_pending(out), wake, pty_fd, tick)
                    .map_err(LoopError::Child)?;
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
                        out_flush.compact(out);
                        let msg_now_ns = nanos_of(child.now());
                        // Non-blocking FULL-inbox drain per turn: decode every whole frame in
                        // `inbox` with zero head-of-line blocking across child threads and zero
                        // serial compilation on the parent thread.
                        let mut taken = 0usize;
                        while let Some(rest) = inbox.get(taken..)
                            && let Some((item, len)) =
                                split(rest).map_err(|why| LoopError::Parent(ParentError::Wire(why)))?
                        {
                            if is_tier_up_frame(item) {
                                let (_, up) = TierUpUp::decode(item)
                                    .map_err(|why| LoopError::Parent(ParentError::Wire(why)))?;
                                match up {
                                    TierUpUp::Heat { entries } => {
                                        for (slot, calls) in iter_heat_entries(entries) {
                                            if calls == 0 {
                                                continue;
                                            }
                                            if let Some(sym) = needs.slot_symbol(slot) {
                                                if needs
                                                    .mark_executed(ExecutedSym(sym))
                                                    .map_err(LoopError::Parent)?
                                                {
                                                    lazy.note_executed_speculative();
                                                    lazy.prefetch_executed_symbol(
                                                        sym.0,
                                                        tier_table.has_pgo_weights().then_some(&*tier_table as &dyn PgoWeights),
                                                        jit_config.max_speculative_queued,
                                                        shared,
                                                        &mut new_spec_jobs,
                                                        &mut new_cached_ready,
                                                    );
                                                }
                                                tier_table.record_call_count(brand_alloc, sym.0, calls);
                                            }
                                        }
                                    }
                                    TierUpUp::Request(req) => {
                                        let sym = req.symbol.0;
                                        if needs
                                            .mark_executed(ExecutedSym(req.symbol))
                                            .map_err(LoopError::Parent)?
                                        {
                                            lazy.note_executed_speculative();
                                            lazy.prefetch_executed_symbol(
                                                sym,
                                                tier_table.has_pgo_weights().then_some(&*tier_table as &dyn PgoWeights),
                                                jit_config.max_speculative_queued,
                                                shared,
                                                &mut new_spec_jobs,
                                                &mut new_cached_ready,
                                            );
                                        }
                                        tier_table.record_heat(brand_alloc, sym, TIER_UP_CALL_THRESHOLD);
                                        let priority = {
                                            let w = tier_table.pgo_weight(&sym);
                                            if w > 0 { w } else { u64::from(TIER_UP_CALL_THRESHOLD) }
                                        };
                                        if sched.is_tier_up_known(TIERED_RUN_ID, RunSymbol(sym)) {
                                            sched
                                                .step(
                                                    JitEvent::RequestTierUp {
                                                        run: TIERED_RUN_ID,
                                                        slot: SlotId(req.slot.0),
                                                        symbol: RunSymbol(sym),
                                                        priority,
                                                        proactive: false,
                                                        now: msg_now_ns,
                                                    },
                                                    &mut effects,
                                                )
                                                .map_err(|err| jit_sched_error(sym, err, shared))?;
                                        } else if let Some(prom) = tier_table.promoted_of(&sym) {
                                            let mut val_scratch: AVec<'_, u8> = Vec::new_in(alloc);
                                            if let Some(code) = OptForTierUp::check(prom.code_bytes, lazy, needs)
                                                && resolve_opt_values_in(lazy, sym, prom.code_bytes, &mut val_scratch)
                                            {
                                                append_tier_up_ready(
                                                    &mut tier_up_seq,
                                                    req.slot,
                                                    sym,
                                                    prom.record_id,
                                                    code,
                                                    val_scratch.as_slice(),
                                                    alloc,
                                                    out,
                                                );
                                            } else {
                                                append_tier_up_skip(&mut tier_up_seq, req.slot, sym, alloc, out);
                                            }
                                        } else if tier_table.should_skip_tier_up(&sym)
                                            || lazy.image_sources().0.is_opt_served_on_first_need(&sym)
                                        {
                                            append_tier_up_skip(&mut tier_up_seq, req.slot, sym, alloc, out);
                                        } else if let Some((_slot, base_key)) = needs.symbol_slot_key(&sym) {
                                            let cached = match load_opt_cas_for_machine_with_deps(
                                                lent,
                                                sym,
                                                base_key.0.0,
                                                isa,
                                                machine.features,
                                                |s| needs.symbol_slot_key(s).map(|(_, k)| k.0.0),
                                                opt_cas_keys,
                                                alloc,
                                            ) {
                                                Ok(found) => found,
                                                Err(why) => {
                                                    bstd::error::ignored(why, Ignore::OptionalOptCas);
                                                    None
                                                }
                                            };
                                            let mut val_scratch: AVec<'_, u8> = Vec::new_in(alloc);
                                            if let Some((p, r, cached_bytes)) = cached
                                                && resolve_opt_values_in(lazy, sym, cached_bytes, &mut val_scratch)
                                            {
                                                opt_cas_keys.push((p, r));
                                                let record_id = blaze_blake3::hash(cached_bytes);
                                                if needs.published_record(&sym) == Some(RecordId(record_id)) {
                                                    tier_table.mark_opt_verified_identical(brand_alloc, sym);
                                                    tier_table.mark_newly_no_tierup(brand_alloc, sym);
                                                    append_tier_up_skip(&mut tier_up_seq, req.slot, sym, alloc, out);
                                                } else if let Some(code) = OptForTierUp::check(cached_bytes, lazy, needs) {
                                                    tier_table.record_promoted(
                                                        brand_alloc,
                                                        sym,
                                                        OptPromoted { record_id, code_bytes: cached_bytes },
                                                    );
                                                    append_tier_up_ready(
                                                        &mut tier_up_seq,
                                                        req.slot,
                                                        sym,
                                                        record_id,
                                                        code,
                                                        val_scratch.as_slice(),
                                                        alloc,
                                                        out,
                                                    );
                                                } else {
                                                    append_tier_up_skip(&mut tier_up_seq, req.slot, sym, alloc, out);
                                                }
                                            } else if let Some(dispatch) = prepare_tier_up_dispatch(
                                                req.slot,
                                                sym,
                                                base_key.0.0,
                                                TierUpLoweringPolicy::AllowFrontendLower,
                                                needs,
                                                lazy,
                                                lent,
                                                pool.blzlir_cache(),
                                                isa,
                                                machine,
                                                shared,
                                                blzlir_cas_keys,
                                                alloc,
                                            ) {
                                                pending_tier_up_jobs.insert(sym, dispatch);
                                                sched
                                                    .step(
                                                        JitEvent::RequestTierUp {
                                                            run: TIERED_RUN_ID,
                                                            slot: SlotId(req.slot.0),
                                                            symbol: RunSymbol(sym),
                                                            priority,
                                                            proactive: false,
                                                            now: msg_now_ns,
                                                        },
                                                        &mut effects,
                                                    )
                                                    .map_err(|err| jit_sched_error(sym, err, shared))?;
                                            } else {
                                                tier_table.mark_newly_no_tierup(brand_alloc, sym);
                                                append_tier_up_skip(&mut tier_up_seq, req.slot, sym, alloc, out);
                                            }
                                        } else {
                                            append_tier_up_skip(&mut tier_up_seq, req.slot, sym, alloc, out);
                                        }
                                    }
                                    TierUpUp::OsrRequest { slot, symbol, header, loop_depth, urgency: _ } => {
                                        let sym = symbol.0;
                                        if needs
                                            .mark_executed(ExecutedSym(symbol))
                                            .map_err(LoopError::Parent)?
                                        {
                                            lazy.note_executed_speculative();
                                            lazy.prefetch_executed_symbol(
                                                sym,
                                                tier_table.has_pgo_weights().then_some(&*tier_table as &dyn PgoWeights),
                                                jit_config.max_speculative_queued,
                                                shared,
                                                &mut new_spec_jobs,
                                                &mut new_cached_ready,
                                            );
                                        }
                                        tier_table.record_heat(brand_alloc, sym, TIER_UP_CALL_THRESHOLD);
                                        sched
                                            .step(
                                                JitEvent::RequestOsr {
                                                    run: TIERED_RUN_ID,
                                                    slot: SlotId(slot.0),
                                                    symbol: RunSymbol(sym),
                                                    header,
                                                    loop_depth,
                                                    now: msg_now_ns,
                                                },
                                                &mut effects,
                                            )
                                            .map_err(|err| jit_sched_error(sym, err, shared))?;
                                    }
                                }
                                served = served.saturating_add(1);
                            } else if blaze_launch::wire::run::is_hot_patch_frame(item) {
                                let (_, reply) = blaze_launch::wire::run::HotPatchUp::decode(item)
                                    .map_err(|why| LoopError::Parent(ParentError::Wire(why)))?;
                                if let Some((live, live_cx, live_err)) = live_reload.as_mut() {
                                    let status_line = live.on_child_reply(reply, msg_now_ns.0);
                                    let _ = live_err.line(live_cx, format_args!("[blaze live] {status_line}"));
                                }
                                served = served.saturating_add(1);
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
                                        if needs.try_answer_settled(need, out).map_err(LoopError::Parent)? {
                                            lazy.note_need_rpc();
                                            let _ = out_flush.flush(&mut child, out, bounds, &mut open, false)?;
                                            lazy.prefetch_executed_symbol(
                                                sym.0,
                                                tier_table.has_pgo_weights().then_some(&*tier_table as &dyn PgoWeights),
                                                jit_config.max_speculative_queued,
                                                shared,
                                                &mut new_spec_jobs,
                                                &mut new_cached_ready,
                                            );
                                            served = served.saturating_add(1);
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
                                            if sched.is_compile_active(TIERED_RUN_ID, RunSymbol(sym.0)) {
                                                lazy.upgrade_in_flight_to_demand(sym.0);
                                                sched
                                                    .step(
                                                        JitEvent::DemandTrap {
                                                            run: TIERED_RUN_ID,
                                                            symbol: RunSymbol(sym.0),
                                                            waiter,
                                                        },
                                                        &mut effects,
                                                    )
                                                    .map_err(|err| jit_sched_error(sym.0, err, shared))?;
                                            } else {
                                                match lazy
                                                    .begin_pooled_demand(&sym, shared)
                                                    .map_err(LoopError::Parent)?
                                                {
                                                    run_parent::PooledLookup::Ready
                                                    | run_parent::PooledLookup::Unknown => {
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
                                                            let _ = out_flush.flush(&mut child, out, bounds, &mut open, false)?;
                                                            lazy.prefetch_last_served(
                                                                tier_table.has_pgo_weights().then_some(&*tier_table as &dyn PgoWeights),
                                                                jit_config.max_speculative_queued,
                                                                shared,
                                                                &mut new_spec_jobs,
                                                                &mut new_cached_ready,
                                                            );
                                                            served = served.saturating_add(1);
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
                                                    run_parent::PooledLookup::Begun(job) => {
                                                        let dep = job.symbol;
                                                        let aff = Some(job.order.tabled.0 as u64);
                                                        pending_compile_jobs.insert(dep, job);
                                                        if dep == sym.0 {
                                                            sched
                                                                .step_with_affinity(
                                                                    JitEvent::DemandTrap {
                                                                        run: TIERED_RUN_ID,
                                                                        symbol: RunSymbol(sym.0),
                                                                        waiter,
                                                                    },
                                                                    aff,
                                                                    &mut effects,
                                                                )
                                                                .map_err(|err| jit_sched_error(sym.0, err, shared))?;
                                                        } else {
                                                            sched
                                                                .step_with_affinity(
                                                                    JitEvent::BlockDemandOn {
                                                                        run: TIERED_RUN_ID,
                                                                        symbol: RunSymbol(sym.0),
                                                                        dep: RunSymbol(dep),
                                                                        waiter: Some(waiter),
                                                                        now: msg_now_ns,
                                                                    },
                                                                    aff,
                                                                    &mut effects,
                                                                )
                                                                .map_err(|err| jit_sched_error(sym.0, err, shared))?;
                                                        }
                                                    }
                                                    run_parent::PooledLookup::AlreadyInFlight { waiting_on } => {
                                                        let aff = pending_compile_jobs
                                                            .get(&waiting_on)
                                                            .map(|j| j.order.tabled.0 as u64);
                                                        if waiting_on == sym.0 {
                                                            sched
                                                                .step_with_affinity(
                                                                    JitEvent::DemandTrap {
                                                                        run: TIERED_RUN_ID,
                                                                        symbol: RunSymbol(sym.0),
                                                                        waiter,
                                                                    },
                                                                    aff,
                                                                    &mut effects,
                                                                )
                                                                .map_err(|err| jit_sched_error(sym.0, err, shared))?;
                                                        } else {
                                                            sched
                                                                .step_with_affinity(
                                                                    JitEvent::BlockDemandOn {
                                                                        run: TIERED_RUN_ID,
                                                                        symbol: RunSymbol(sym.0),
                                                                        dep: RunSymbol(waiting_on),
                                                                        waiter: Some(waiter),
                                                                        now: msg_now_ns,
                                                                    },
                                                                    aff,
                                                                    &mut effects,
                                                                )
                                                                .map_err(|err| jit_sched_error(sym.0, err, shared))?;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            taken = taken.saturating_add(len);
                            drain_effects!(msg_now_ns);
                        }
                        if taken > 0 {
                            let left = inbox.len().saturating_sub(taken);
                            inbox.copy_within(taken.., 0);
                            inbox.truncate(left);
                        }
                        if let FlushAct::Deadline(at) = out_flush.flush(&mut child, out, bounds, &mut open, false)? {
                            let killed = child.kill().map_err(LoopError::Child)?;
                            dock.finish();
                            return Err(LoopError::Deadline { at, killed: killed.exit });
                        }
                        continue;
                    }
                    Ok(Message::Deadline) => {}
                    Ok(Message::Closed) => open = false,
                    Err(RunError { fault: RunFault::Channel(ChannelError::Torn { have, want }), .. }) => {
                        torn = Some((have, want));
                        inbox.clear();
                        open = false;
                    }
                    Err(error) => return Err(LoopError::Child(error)),
                }
            }
            if out_flush.has_pending(out) {
                continue;
            }
        }
        let look = match open {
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
                sched
                    .step(JitEvent::RunEnded { run: TIERED_RUN_ID }, &mut effects)
                    .map_err(|err| jit_sched_error([0; 32], err, shared))?;
                dock.finish();
                return Ok(Ran { status: status_of(ended.exit), served, torn, terminated: relay.forwarded() });
            }
            Waited::Running(running) => running,
        };
    }
}

#[cfg(test)]
mod tests {
    use core::num::NonZeroUsize;

    use blaze_ladder::run::make_one::BuiltLir;
    use blaze_mem::ArenaLocal;
    use bstd::sync::chan::owned as owned_chan;

    use crate::code_pool::{compile_blzlir_to_opt_in, decode_built_lir_in};

    use super::*;

    /// A variable the run reads that the command's env may not read is refused by name, not
    /// taken as unset: `HOME` is not "no home", `BLAZE_NO_TELEMETRY` is not "telemetry on".
    #[test]
    fn a_run_variable_the_env_may_not_read_is_an_error_not_unset() {
        let vars = bstd::env::Vars::from_pairs_in(&[("HOME", "/h"), ("BLAZE_NO_TELEMETRY", "1")], blaze_own::testing::heap().shared());
        let whole = bstd::env::Env::from_vars(vars);
        let path = VarName::new("PATH").expect("a name");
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
                assert_eq!(launch_route(form, false, Some(wire)), LaunchRoute::WithGrants);
            }
            assert_eq!(launch_route(form, true, None), LaunchRoute::External);
            assert_eq!(launch_route(form, false, None) == LaunchRoute::InProcess, IN_PROCESS_JIT_SUPPORTED);
        }
        assert_eq!(launch_route(EntryForm::Comptime, false, None), LaunchRoute::External);
    }

    /// Asserts: the launcher is found beside the binary; a hosted program gets
    /// `BLAZE_LAUNCH_GRANTS` (empty with no grant, the pair with one); a `c-main` program gets
    /// no grants variable, and a `--grant` for it is refused by count; the entry line is set
    /// once, over a command variable of the same name.
    /// Prints "own process: the launcher beside the binary; grants for a hosted entry alone".
    #[test]
    fn the_launcher_is_beside_and_grants_go_to_a_hosted_entry_alone() {
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        let expected = bstd::mem::format_in!(&frame, "/opt/blaze/bin/{LAUNCHER}");
        assert_eq!(launcher_beside("/opt/blaze/bin/blaze", &frame).expect("a folder").as_str(), expected.as_str());
        let windows = bstd::mem::format_in!(&frame, r"C:\bin\{LAUNCHER}");
        assert_eq!(launcher_beside(r"C:\bin\blaze.exe", &frame).expect("a folder").as_str(), windows.as_str());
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
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        start_env(command.iter().copied(), "/h/records", "hosted:00", EntryForm::Hosted, &[], &mut granted, &frame, &mut vars).expect("a hosted start");
        for name in ["BLAZE_LAUNCH_WORKSPACE", blaze_launch::telemetry::VAR, "BLAZE_LAUNCH_EXPLORE"] {
            assert!(var(&vars, name).is_empty(), "inherited {name}");
        }
        assert_eq!(var(&vars, grants::VAR), [""], "a hosted program with no grant is not told so");
        assert_eq!(var(&vars, "BLAZE_LAUNCH_ENTRY"), ["hosted:00"], "the command's own entry variable was kept");

        let mut granted = [0u8; MOST_BYTES];
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        let given = [("out", "whole")];
        start_env(command.iter().copied(), "/h/records", "hosted:00", EntryForm::Hosted, &given, &mut granted, &frame, &mut vars).expect("a hosted start");
        assert_eq!(var(&vars, grants::VAR).len(), 1);
        assert!(var(&vars, grants::VAR)[0].contains("out"), "the grant's name is not in the value: {:?}", var(&vars, grants::VAR));

        let mut granted = [0u8; MOST_BYTES];
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        start_env(command.iter().copied(), "/h/records", "c-main:00", EntryForm::CMain, &[], &mut granted, &frame, &mut vars).expect("a c-main start");
        assert!(var(&vars, grants::VAR).is_empty(), "a c-main program was given a grants variable");
        let mut granted = [0u8; MOST_BYTES];
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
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
        use bstd::io::{Io, Limits, SimWorld};
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
        let fs = io.need_fs().expect("files");
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        let exe = "/opt/blaze/bin/blaze";
        let launcher = launcher_beside(exe, &frame).expect("a folder");
        let there = beside(&cx, &fs, launcher.as_str(), &frame);
        assert!(matches!(there, Beside::Absent), "no launcher was written, and the probe said {there:?}");
        let error = OwnError::NotStarted {
            launcher: std::boxed::Box::from(launcher.as_str()),
            exe: std::boxed::Box::from(exe),
            there,
            error: bstd::procs::RunError { step: bstd::procs::RunStep::Start, proc: None, fault: bstd::procs::RunFault::Host { what: "starting it", os: 0 } },
        };
        let said = std::format!("{error}");
        let missing = bstd::mem::format_in!(&frame, "no `{LAUNCHER}` beside `{exe}`");
        assert!(said.contains(missing.as_str()) && said.contains(launcher.as_str()), "{said}");
        let relative = launcher.as_str().strip_prefix('/').expect("absolute launcher");
        fs.root().publish(&cx, &Path::new(relative).expect("a path"), Content::bytes(b"launcher"), Durable::No).expect("write");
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
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        fn var<'a, 'f>(vars: &[(&str, &'a str)], name: &str, frame: &'f Frame) -> Vec<&'a str, &'f Frame> {
            let mut out = Vec::new_in(frame);
            for &(n, v) in vars {
                if n == name {
                    out.push(v);
                }
            }
            out
        }

        let sample = bstd::mem::format_in!(&frame, "/h/{}/app.telem", blaze_paths::home::RUN);
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        explore_env(OpenExplore::No, Telemetry::On(sample.as_str()), &mut vars).expect("default run");
        assert_eq!(var(&vars, blaze_launch::telemetry::VAR, &frame).as_slice(), [sample.as_str()]);
        assert!(var(&vars, "BLAZE_LAUNCH_EXPLORE", &frame).is_empty(), "default `blaze run` must not set BLAZE_LAUNCH_EXPLORE");

        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        explore_env(OpenExplore::Open, Telemetry::On(sample.as_str()), &mut vars).expect("--open run");
        assert_eq!(var(&vars, blaze_launch::telemetry::VAR, &frame).as_slice(), [sample.as_str()]);
        assert_eq!(var(&vars, "BLAZE_LAUNCH_EXPLORE", &frame).as_slice(), ["1"]);

        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        explore_env(OpenExplore::No, Telemetry::Restricted, &mut vars).expect("sandboxed run");
        assert!(vars.is_empty());
        let refusal = explore_env(OpenExplore::Open, Telemetry::Restricted, &mut vars).expect_err("sandboxed --open");
        let message = bstd::mem::format_in!(&frame, "{refusal}");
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
        let k1 = opt_ptr_key(sym, base, mac_lse, 0x03);
        let k2 = opt_ptr_key(sym, base, mac_lse, 0x03);
        assert_eq!(k1, k2, "opt_ptr_key must be deterministic");
        assert_ne!(k1, opt_ptr_key([0x12u8; 32], base, mac_lse, 0x03), "symbol must affect key");
        assert_ne!(k1, opt_ptr_key(sym, [0x23u8; 32], mac_lse, 0x03), "base_code_key must affect key");
        assert_ne!(k1, opt_ptr_key(sym, base, Isa { arch: blaze_emit::Arch::Arm64, os: Os::Linux, lse: true }, 0x03), "os must affect key");
        assert_ne!(k1, opt_ptr_key(sym, base, Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: false }, 0x03), "lse must affect key");
        assert_ne!(k1, opt_ptr_key(sym, base, Isa { arch: blaze_emit::Arch::X86_64, os: Os::Linux, lse: false }, 0x03), "arch must affect key");
        assert_ne!(k1, opt_ptr_key(sym, base, mac_lse, 0x07), "host features must affect key");
    }

    #[test]
    fn sota_epoch_tracks_opt_writes_not_cached_roots() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
        let mut cfg = config(FileName::new("store").expect("dir"), &settings, Facts { boot: Some(1), nonce: 1 }, alloc);
        cfg.liveness = Liveness::Reached;
        let Ok(lent) = open(Sim::new(17, Faults::default()), cfg, alloc) else {
            panic!("open store");
        };
        let shape = ContentId([1; 32]);
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let code = fleet_test_code_record(alloc);
        // Write new code, repeat the identical save, then change only the callee's base key.
        for (callee_base, expected) in [(2, 2), (2, 2), (3, 3)] {
            let epoch = load_sota_scan_epoch(&lent, Some(shape)).expect("load epoch");
            let mut opt_cas_keys = Vec::new_in(alloc);
            let wrote = save_opt_cas_with_inlined(
                &lent, [4; 32], [5; 32], isa, 1, &code, &[([6; 32], [7; 32])],
                |_| Some([callee_base; 32]), &mut opt_cas_keys, alloc,
            ).expect("save optimized code and dependencies");
            assert_eq!(opt_cas_keys.len(), 2);
            assert_eq!(wrote, expected != epoch.0);
            let mut walked = std::vec::Vec::new_in(*lent.alloc());
            let after = finish_sota_scan_epoch(&lent, Some(shape), epoch, wrote, &mut walked).expect("finish epoch");
            assert_eq!(after.0, expected);
            assert_eq!(load_sota_scan_epoch(&lent, Some(shape)).expect("reload epoch").0, expected);
            let ptr = sota_epoch_ptr_key(shape);
            let rec = lent.pointed(ReservedTag::Drive.tag(), &ptr).expect("read epoch").expect("epoch");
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
            lent.put(&rec, Namespace::LOCAL, tag, bytes).expect("plant invalid epoch");
            lent.point(tag, &ptr, &rec).expect("point at invalid epoch");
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
        lent.put(&sota_epoch_ptr_key(bad_shape), Namespace::LOCAL, tag, b"not a pointer").expect("plant collision");
        let mut walked = std::vec::Vec::new_in(*lent.alloc());
        match finish_sota_scan_epoch(&lent, Some(bad_shape), SotaScanEpoch::INITIAL, true, &mut walked) {
            Err(OwnError::OptStore(LentError::PointerTag { .. })) => {}
            Err(other) => panic!("unexpected epoch pointer error: {other:?}"),
            Ok(_) => panic!("accepted epoch pointer collision"),
        }
        assert!(walked.is_empty());
    }

    #[test]
    fn opt_cas_round_trip_persists_and_verifies_code_record() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_tier::record::{Emitted, encode, seal};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(7, Faults::default());
        let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
        let mut cfg = config(FileName::new("store").expect("dir"), &settings, Facts { boot: Some(1), nonce: 1 }, alloc);
        cfg.liveness = Liveness::Reached;
        let lent = match open(sim, cfg, alloc) {
            Ok(v) => v,
            Err(err) => panic!("open store: {err:?}"),
        };

        let ptr = opt_ptr_key([0x33u8; 32], [0x44u8; 32], Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true }, 0x01);
        assert!(load_opt_cas(&lent, ptr).expect("miss").is_none());

        let mut rec = Emitted::new_in(alloc);
        rec.code.extend_from_slice(&0xd280_0540u32.to_le_bytes()); // mov x0, #42
        rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let mut code_bytes = Vec::new_in(alloc);
        encode(&seal(rec).expect("seal"), &mut code_bytes);

        let (saved_rec, wrote) = save_opt_cas(&lent, ptr, code_bytes.as_slice()).expect("save");
        assert!(wrote);
        let (loaded_ptr, loaded_rec, loaded_bytes) = load_opt_cas(&lent, ptr).expect("load").expect("hit");
        assert_eq!(loaded_ptr, ptr);
        assert_eq!(loaded_rec, saved_rec);
        assert_eq!(loaded_bytes, code_bytes.as_slice());

        // Direct `Namespace::PUBLIC` opt persistence (used by TRUSTED_BUILDER / R2 publish)
        // must hit via `load_opt_cas` AND `load_opt_cas_for_machine` portable fallback!
        let mac_isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let portable_features = portable_opt_machine(mac_isa).features;
        let pub_ptr = opt_ptr_key([0x66u8; 32], [0x77u8; 32], mac_isa, portable_features);
        let (pr, wrote) = save_opt_cas_public(&lent, pub_ptr, code_bytes.as_slice()).expect("save public");
        assert!(wrote);
        assert!(!save_opt_cas_public(&lent, pub_ptr, code_bytes.as_slice()).expect("save again").1);
        match save_opt_cas_public(&lent, pub_ptr, b"conflicting code") {
            Err(LentError::TwoValues { .. }) => {}
            Err(other) => panic!("unexpected public record conflict: {other:?}"),
            Ok(_) => panic!("accepted conflicting public record"),
        }
        assert_eq!(pr, pub_ptr);
        assert_eq!(lent.get(&pub_ptr).expect("get public").expect("present").namespace, Namespace::PUBLIC);
        // Simulate an M4 host with extra feature bits hitting the portable PUBLIC record:
        let m4_features = portable_features | ExportLtoMachine::SME | ExportLtoMachine::SME2;
        let (hp, hr, hbytes) = load_opt_cas_for_machine(&lent, [0x66u8; 32], [0x77u8; 32], mac_isa, m4_features)
            .expect("load portable")
            .expect("portable hit");
        assert_eq!(hp, pub_ptr);
        assert_eq!(hr, pub_ptr);
        assert_eq!(hbytes, code_bytes.as_slice());

        // Corrupt bytes stored under a separate pointer must be rejected by `CodeView::read`.
        let bad_ptr = opt_ptr_key([0x55u8; 32], [0x44u8; 32], Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true }, 0x01);
        let _ = save_opt_cas(&lent, bad_ptr, b"not a valid code record").expect("save bad");
        assert!(load_opt_cas(&lent, bad_ptr).expect("load bad").is_none());
    }

    #[test]
    fn apply_blaze_grants_overrides_inherited_var_and_capability_grants_coexist_with_unit_entry() {
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        let command = [("PATH", "/bin"), (crate::grant_spec::VAR, "1:all")];
        let cap_grants = [("fs", "ro:."), ("net", "example.com:443")];
        let mut granted = [0u8; MOST_BYTES];
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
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
        .expect("unit entry with capability grants");
        // Fail-closed remote checkout wire `"1:"` must replace any inherited `__BLAZE_GRANTS=1:all`.
        apply_blaze_grants(&mut vars, Some("1:"));
        let found: std::vec::Vec<&str> = vars
            .iter()
            .filter(|(k, _)| *k == crate::grant_spec::VAR)
            .map(|(_, v)| *v)
            .collect();
        assert_eq!(found, ["1:"]);
    }

    fn test_leaf_blzlir(alloc: Alloc<'static>) -> AVec<'static, u8> {
        use blaze_ladder::body_ids::DeclaredList;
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
        let func = b.finish_checked().expect("valid leaf LIR");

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
        let mut encoded: AVec<'static, u8> = Vec::new_in(alloc);
        crate::code_pool::encode_built_lir_in(&built, &declared, alloc, &mut encoded)
            .expect("encode_built_lir_in must succeed");
        encoded
    }

    #[test]
    fn tier_up_job_from_arena_blzlir_compiles_to_opt_and_persists_cas() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let encoded = test_leaf_blzlir(alloc);
        assert!(decode_built_lir_in(encoded.as_slice(), alloc).is_some(), "BLZLIR03 round-trip must decode");

        // Stage non-CAS `BLZLIR03` bytes in `tier_arena` (lifetime `'t`), send via `TierUpWork<'t>`,
        // compile to a verified opt `CodeRecord`, save to CAS, and reload cleanly.
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let producer_local = tier_arena.local();
        let arena_blzlir: &[u8] = producer_local.alloc_slice_copy(encoded.as_slice());

        let cap = NonZeroUsize::new(4).expect("nonzero");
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
            job_ch.try_recv().expect("dequeue TierUpWork")
        else {
            panic!("expected FromCachedLir variant");
        };
        assert_eq!(slot, Slot(3));
        assert_eq!(symbol, sym);
        assert_eq!(got_base, base_key);

        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let mut worker_frame = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
        let worker_out = tier_arena.local();
        let (record_id, code_bytes) =
            compile_blzlir_to_opt_in(blzlir_bytes, machine, &mut worker_frame, &worker_out)
                .expect("opt compilation of arena BLZLIR03 must succeed");
        assert_eq!(blaze_blake3::hash(code_bytes), record_id);
        let view = read_record(code_bytes).expect("sealed opt bzcode10 record");
        assert_eq!(view.position_slots(), 0);
        assert!(!view.code().is_empty());

        let sim = Sim::new(11, Faults::default());
        let settings = StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() };
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &settings,
            Facts { boot: Some(1), nonce: 2 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = match open(sim, cfg, alloc) {
            Ok(v) => v,
            Err(err) => panic!("open store: {err:?}"),
        };
        let ptr = opt_ptr_key(symbol, got_base, isa, machine.features);
        let (saved_rec, wrote) = save_opt_cas(&lent, ptr, code_bytes).expect("save opt CAS");
        assert!(wrote);
        let (loaded_ptr, loaded_rec, loaded_bytes) =
            load_opt_cas(&lent, ptr).expect("load opt CAS").expect("opt CAS hit");
        assert_eq!(loaded_ptr, ptr);
        assert_eq!(loaded_rec, saved_rec);
        assert_eq!(loaded_bytes, code_bytes);
    }

    #[test]
    fn blzlir_job_persists_for_warm_lookup_without_relowering() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::producer::{CodeBuilder, Producers};
        use blaze_ladder::body_ids::{BodyId, Make, Read};
        use blaze_ladder::code_records::MemoryStore;
        use blaze_ladder::run::special::{EntryLine, SpecialMade, StartHead};
        use blaze_ladder::run::{OverflowChecks, Panic, RunError as LadderRunError};
        use bstd::io::{Io, Limits, SimWorld};
        use crate::run_ids::{Checked, NotRunnable, Runnable};
        use crate::run_parent::{Gate, Start, builder_for};
        use crate::store::plain_place::{Facts, config, open};

        const ROOT_ITEM: u128 = 0x1001;
        const FACT: [u8; 32] = [0xfa; 32];
        const DIGEST: [u8; 32] = [0xd1; 32];

        struct StubStart {
            root_name: [u8; 20],
            root_sym: [u8; 32],
        }
        impl Start for StubStart {
            fn head(&self) -> StartHead {
                StartHead {
                    line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(self.root_sym) },
                    personality: None,
                }
            }
            fn root_count(&self) -> usize {
                1
            }
            fn root_row(&self, _i: usize) -> (ItemKey, &[u8]) {
                (ItemKey(ROOT_ITEM), &self.root_name)
            }
            fn maker_entry(&self) -> Option<ItemKey> {
                Some(ItemKey(ROOT_ITEM))
            }
            fn special(
                &self,
                _symbol: &CodeSymbol,
                _builder: &Builder,
                _store: &mut dyn CodeStore,
                _alloc: Alloc<'_>,
            ) -> Result<Option<SpecialMade>, ParentError> {
                Ok(None)
            }
        }

        struct StubIds {
            reads: [Read; 1],
        }
        impl BodyIds for StubIds {
            fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
                (item.0 == ROOT_ITEM).then_some(BodyId {
                    key: ContentId([0xab; 32]),
                    reads: &self.reads,
                })
            }
            fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
                (*fact == FACT).then_some(DIGEST)
            }
            fn crate_fact(&self, _item: ItemKey) -> Option<Read> {
                Some(self.reads[0])
            }
        }
        impl Gate for StubIds {
            fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
                Checked::Clean.runs(item)
            }
        }

        struct StubMaker;
        impl Make for StubMaker {
            type Error = LadderRunError;
            type Grant = crate::code_pool::PoolGrant<Runnable>;
            fn make(&mut self, _: &Self::Grant, _: ItemKey, _: &[u8], _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                unreachable!("on-demand BLZLIR03 test does not invoke -O0 make")
            }
            fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                unreachable!()
            }
            fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                unreachable!()
            }
            fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, LadderRunError> {
                Ok(None)
            }
        }

        struct StubFront {
            root_name: [u8; 20],
            root_sym: [u8; 32],
        }
        impl Publication for StubFront {
            fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
                Ok(false)
            }
        }
        impl Front for StubFront {
            type Start = StubStart;
            type Ids = StubIds;
            type Maker = StubMaker;
            fn start(&mut self) -> Result<StubStart, ParentError> {
                Ok(StubStart { root_name: self.root_name, root_sym: self.root_sym })
            }
            fn ids(&mut self) -> Result<StubIds, ParentError> {
                Ok(StubIds { reads: [Read { fact: FACT, digest: DIGEST }] })
            }
            fn maker(&mut self, _start: &StubStart, _ids: &StubIds) -> Result<StubMaker, ParentError> {
                Ok(StubMaker)
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let shared = blaze_own::testing::heap().shared();
        let mut root_name = [0u8; 20];
        root_name[..16].copy_from_slice(&ROOT_ITEM.to_le_bytes());
        let root_sym = blaze_ladder::symbols::fn_symbol_of_name(&root_name).0;

        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let producer = Producers::for_tests(b"tier-up-blzlir-test").get::<CodeBuilder>();
        let producer_bytes = LtoProducerId::from_parts(producer.id().0, b"test-driver", b"0.0.0-test");
        let builder = match builder_for("2024", OverflowChecks::Off, Panic::Abort, producer, isa) {
            Ok(b) => b,
            Err(e) => panic!("builder: {e:?}"),
        };

        let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root_dir = fs.root();

        let sim = Sim::new(13, Faults::default());
        let settings = StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() };
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &settings,
            Facts { boot: Some(1), nonce: 3 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = match open(sim, cfg, alloc) {
            Ok(v) => v,
            Err(err) => panic!("open store: {err:?}"),
        };

        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let base_key = [0x99u8; 32];

        let mut cold_store = MemoryStore::new_in(alloc);
        let cold_front = TierUpFront::new(
            StubFront { root_name, root_sym },
            &lent,
            isa,
            machine,
            producer_bytes,
            alloc,
        );
        let mut cold_lazy = Lazy::new(&cx, cold_front, RecordsDir { cx: &cx, dir: &root_dir }, &mut cold_store, builder, alloc);
        let _ = cold_lazy.head().expect("cold head");

        let job = cold_lazy
            .begin_blzlir_job(root_sym, base_key, producer_bytes, machine, shared)
            .expect("runnable root");
        assert_eq!(job.tabled.0, ROOT_ITEM);
        assert_eq!(job.name.as_slice(), root_name.as_slice());
        assert!(cold_lazy.fetch_cached_blzlir(root_sym, base_key, producer_bytes, machine, &lent).is_none());

        // Publish a worker result using the descriptor's exact key and base pointer.
        let lir_key = job.lir_cas_key.expect("keyed body");
        let encoded = test_leaf_blzlir(alloc);
        cold_lazy.image_sources().0.persist_blzlir_bytes(
            CodeSymbol(job.symbol), job.base_key, lir_key, encoded.as_slice(),
        );
        let (cold_bytes, _, cas_key) = load_blzlir_by_base_key(
            &lent, root_sym, base_key, producer_bytes, isa, machine.features,
        ).expect("base pointer resolves to persisted worker result");
        assert_eq!(cas_key, CasKey(ContentId(lir_key)));
        assert_eq!(cold_bytes, encoded.as_slice());

        let mut worker_frame = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
        let worker_out = tier_arena.local();
        let (record_id, opt_bytes) =
            compile_blzlir_to_opt_in(cold_bytes, machine, &mut worker_frame, &worker_out)
                .expect("opt compilation from cold on-demand BLZLIR03 must succeed");
        assert_eq!(blaze_blake3::hash(opt_bytes), record_id);
        let ptr = opt_ptr_key(root_sym, base_key, isa, machine.features);
        let _ = save_opt_cas(&lent, ptr, opt_bytes).expect("save opt CAS");
        assert_eq!(load_opt_cas(&lent, ptr).expect("load opt").expect("hit").2, opt_bytes);

        // Unknown symbol returns `None` without lowering.
        assert!(
            cold_lazy
                .begin_blzlir_job([0xee; 32], base_key, producer_bytes, machine, shared)
                .is_none()
        );

        // Initialize body IDs for a fresh walk, without dispatching another worker.
        let mut warm_store = MemoryStore::new_in(alloc);
        let warm_front = TierUpFront::new(
            StubFront { root_name, root_sym },
            &lent,
            isa,
            machine,
            producer_bytes,
            alloc,
        );
        let mut warm_lazy = Lazy::new(&cx, warm_front, RecordsDir { cx: &cx, dir: &root_dir }, &mut warm_store, builder, alloc);
        let warm_job = warm_lazy
            .begin_blzlir_job(root_sym, base_key, producer_bytes, machine, shared)
            .expect("warm root");
        assert_eq!(warm_job.lir_cas_key, Some(lir_key));
        let (warm_bytes, warm_cas_key) = warm_lazy
            .fetch_cached_blzlir(root_sym, base_key, producer_bytes, machine, &lent)
            .expect("warm keyed lookup must hit CAS");
        assert_eq!(warm_cas_key, cas_key);
        assert_eq!(warm_bytes, encoded.as_slice());
    }

    /// Multi-thread `SimChild` DST driving `drive_tiered` across 16 deterministic seeds:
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
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::producer::{CodeBuilder, Producers};
        use blaze_ladder::body_ids::{BodyId, DeclaredList, Make, Read, RowKind};
        use blaze_ladder::code_records::MemoryStore;
        use blaze_ladder::run::special::{EntryLine, SpecialMade, StartHead};
        use blaze_ladder::run::{OverflowChecks, Panic, RunError as LadderRunError};
        use blaze_launch::Thread;
        use blaze_launch::wire::tier_up::TierUpRequest;
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::procs::{Act, ProcId, Scripted, SimChild};
        use crate::run_ids::{Checked, NotRunnable, Runnable};
        use crate::run_parent::{Gate, Start, builder_for};
        use crate::store::plain_place::{Facts, config, open};

        const M_MAIN: u128 = 0x5001;
        const M_A: u128 = 0x5002;
        const M_B: u128 = 0x5003;
        const M_S: u128 = 0x5004;
        const FACT: [u8; 32] = [0xaa; 32];
        const DIGEST: [u8; 32] = [0xbb; 32];

        fn name_of(item: u128) -> [u8; 20] {
            let mut n = [0u8; 20];
            n[..16].copy_from_slice(&item.to_le_bytes());
            n
        }
        fn sym_of(item: u128) -> [u8; 32] {
            if item == M_S {
                blaze_ladder::symbols::static_symbol(ItemKey(item)).0
            } else {
                blaze_ladder::symbols::fn_symbol_of_name(&name_of(item)).0
            }
        }
        fn make_entry(item: u128, alloc: SharedAlloc<'static>) -> Vec<u8, SharedAlloc<'static>> {
            let mut out = Vec::new_in(alloc);
            out.extend_from_slice(&item.to_le_bytes());
            out
        }

        // Minimal `Form` whose entry bytes are the 16-byte item id:
        // - M_MAIN declares [M_A, M_B]
        // - M_A declares static M_S
        // - M_B declares static M_S
        // - M_S declares nothing
        struct DstForm;
        impl Form for DstForm {
            fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
                let raw: [u8; 16] = entry
                    .get(..16)
                    .and_then(|s| s.try_into().ok())
                    .ok_or(EntryError::Truncated { what: "item" })?;
                match u128::from_le_bytes(raw) {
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

        struct DstStart;
        impl Start for DstStart {
            fn head(&self) -> StartHead {
                StartHead {
                    line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(sym_of(M_MAIN)) },
                    personality: None,
                }
            }
            fn root_count(&self) -> usize {
                1
            }
            fn root_row(&self, _i: usize) -> (ItemKey, &[u8]) {
                // Static name slice for M_MAIN.
                static MAIN_NAME: [u8; 20] = [
                    0x01, 0x50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                ];
                (ItemKey(M_MAIN), &MAIN_NAME)
            }
            fn maker_entry(&self) -> Option<ItemKey> {
                Some(ItemKey(M_MAIN))
            }
            fn special(
                &self,
                _symbol: &CodeSymbol,
                _builder: &Builder,
                _store: &mut dyn CodeStore,
                _alloc: Alloc<'_>,
            ) -> Result<Option<SpecialMade>, ParentError> {
                Ok(None)
            }
        }

        struct DstIds {
            reads: [Read; 1],
        }
        impl BodyIds for DstIds {
            fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
                Some(BodyId { key: ContentId([item.0 as u8; 32]), reads: &self.reads })
            }
            fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
                (*fact == FACT).then_some(DIGEST)
            }
            fn crate_fact(&self, _item: ItemKey) -> Option<Read> {
                Some(self.reads[0])
            }
        }
        impl Gate for DstIds {
            fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
                Checked::Clean.runs(item)
            }
        }

        /// Main-thread `Make` that panics if invoked: proves ZERO serial compilation fallback (Rule 3).
        struct NoSerialMaker;
        impl Make for NoSerialMaker {
            type Error = LadderRunError;
            type Grant = crate::code_pool::PoolGrant<Runnable>;
            fn make(&mut self, _: &Self::Grant, _: ItemKey, _: &[u8], _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("drive_tiered MUST NOT compile on main thread (Rule 3: no serial fallback)")
            }
            fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("drive_tiered MUST NOT compile statics on main thread")
            }
            fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("drive_tiered MUST NOT compile TLS on main thread")
            }
            fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, LadderRunError> {
                Ok(None)
            }
        }

        struct DstFront;
        impl Publication for DstFront {
            fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
                Ok(false)
            }
        }
        impl Front for DstFront {
            type Start = DstStart;
            type Ids = DstIds;
            type Maker = NoSerialMaker;
            fn start(&mut self) -> Result<DstStart, ParentError> {
                Ok(DstStart)
            }
            fn ids(&mut self) -> Result<DstIds, ParentError> {
                Ok(DstIds { reads: [Read { fact: FACT, digest: DIGEST }] })
            }
            fn maker(&mut self, _: &DstStart, _: &DstIds) -> Result<NoSerialMaker, ParentError> {
                Ok(NoSerialMaker)
            }
            fn form(&self) -> &dyn Form {
                &DST_FORM
            }
            fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
                Ok(entry)
            }
            fn statics_named(&self, entry: &[u8], out: &mut AVec<'_, WireSymbol>) -> Result<(), EntryError> {
                let raw: [u8; 16] = entry
                    .get(..16)
                    .and_then(|s| s.try_into().ok())
                    .ok_or(EntryError::Truncated { what: "item" })?;
                if matches!(u128::from_le_bytes(raw), M_A | M_B) {
                    out.push(WireSymbol(sym_of(M_S)));
                }
                Ok(())
            }
            fn each_vtable(
                &self,
                _: [u8; 32],
                _: &[u8],
                _: &mut dyn FnMut(WireSymbol, &[u8]) -> Result<(), ParentError>,
            ) -> Result<(), ParentError> {
                Ok(())
            }
        }

        struct SimPool<'a, 't> {
            seed: u64,
            shared: SharedAlloc<'static>,
            machine: ExportLtoMachine,
            tier_local: ArenaLocal<'t>,
            leaf_blzlir: &'t [u8],
            in_flight_compiles: AVec<'a, (JitWorkerId, run_parent::PooledJob, u8)>,
            in_flight_tier_ups: AVec<'a, (TierUpWorkerId, TierUpDispatch<'t>, u8)>,
            compile_counts: ByHash<[u8; 32], usize, Alloc<'a>>,
            tier_up_dispatches: usize,
            max_concurrent_compiles: usize,
            fail_dispatch_symbol: Option<[u8; 32]>,
        }

        impl<'r, 'a, 'm, 't, StoreD: Driver> TieredPool<'r, 'a, 'm, 't, DstFront, StoreD> for SimPool<'a, 't> {
            fn serve_procs(&mut self) -> Result<(), LoopError> {
                Ok(())
            }

            fn dispatch_compile(
                &mut self,
                worker: JitWorkerId,
                job: run_parent::PooledJob,
                _lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, DstFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<(), LoopError> {
                if self.fail_dispatch_symbol == Some(job.symbol) {
                    let walk = run_err_string(
                        format_args!("sim: Tier-0 compile inbox closed while handing symbol"),
                        self.shared,
                    );
                    return Err(LoopError::Parent(ParentError::CodeRefused {
                        symbol: job.symbol,
                        why: run_parent::CodeRefusal {
                            at: None,
                            cause: None,
                            walk,
                            instance: None,
                            site: None,
                            whole: true,
                        },
                    }));
                }
                let count = self.compile_counts.entry(job.symbol).or_insert(0);
                *count += 1;
                // Seeded per-symbol delay so worker 1 can finish before worker 0 across seeds.
                let delay = (((self.seed.wrapping_mul(31) ^ u64::from(job.symbol[0]) ^ u64::from(worker.0)) % 3) + 1) as u8;
                self.in_flight_compiles.push((worker, job, delay));
                if self.in_flight_compiles.len() > self.max_concurrent_compiles {
                    self.max_concurrent_compiles = self.in_flight_compiles.len();
                }
                Ok(())
            }

            fn try_recv_compile(&mut self) -> Result<Option<CompileDone>, LoopError> {
                for i in 0..self.in_flight_compiles.len() {
                    if self.in_flight_compiles[i].2 > 0 {
                        self.in_flight_compiles[i].2 -= 1;
                    }
                    if self.in_flight_compiles[i].2 == 0 {
                        let (worker, job, _) = self.in_flight_compiles.remove_swap(i);
                        let item = job.order.tabled.0;
                        let entry = make_entry(item, self.shared);
                        let lir = (job.order.kind == RowKind::Instance && item == M_A).then(|| {
                            let mut v = Vec::with_capacity_in(self.leaf_blzlir.len(), self.shared);
                            v.extend_from_slice(self.leaf_blzlir);
                            v
                        });
                        return Ok(Some(CompileDone {
                            worker,
                            symbol: job.symbol,
                            result: Ok(CompileResult::Made(CompileMade { entry, lir, poly_artifact: None, make_ns: 100, sizes: None })),
                        }));
                    }
                }
                Ok(None)
            }

            fn dispatch_tier_up(
                &mut self,
                worker: TierUpWorkerId,
                job: TierUpDispatch<'t>,
                _lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, DstFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<bool, LoopError> {
                self.tier_up_dispatches += 1;
                self.in_flight_tier_ups.push((worker, job, 1));
                Ok(true)
            }

            fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> {
                for i in 0..self.in_flight_tier_ups.len() {
                    if self.in_flight_tier_ups[i].2 > 0 {
                        self.in_flight_tier_ups[i].2 -= 1;
                    }
                    if self.in_flight_tier_ups[i].2 == 0 {
                        let (worker, dispatch, _) = self.in_flight_tier_ups.remove_swap(i);
                        return Some(match dispatch {
                            TierUpDispatch::FromCachedLir { slot, symbol, base_key, blzlir_bytes } => {
                                let mut wf = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
                                let compiled = compile_blzlir_to_opt_in(
                                    blzlir_bytes,
                                    self.machine,
                                    &mut wf,
                                    &self.tier_local,
                                );
                                TierUpOutcome {
                                    worker,
                                    slot,
                                    symbol,
                                    base_key,
                                    compiled,
                                    built_lir: None,
                                    inlined_callees: &[],
                                    cancelled: false,
                                }
                            }
                            TierUpDispatch::LowerAndOptimize { slot, job } => {
                                // Simulate an ineligible / failed lowering for `M_B` -> must emit `TierUpDown::Skip`!
                                let compiled = if job.symbol == sym_of(M_A) {
                                    let mut wf = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
                                    compile_blzlir_to_opt_in(
                                        self.leaf_blzlir,
                                        self.machine,
                                        &mut wf,
                                        &self.tier_local,
                                    )
                                } else {
                                    None
                                };
                                TierUpOutcome {
                                    worker,
                                    slot,
                                    symbol: job.symbol,
                                    base_key: job.base_key,
                                    compiled,
                                    built_lir: None,
                                    inlined_callees: &[],
                                    cancelled: false,
                                }
                            }
                        });
                    }
                }
                None
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let producer = Producers::for_tests(b"drive-tiered-dst").get::<CodeBuilder>();
        let producer_bytes = LtoProducerId::from_parts(producer.id().0, b"test-driver", b"0.0.0-test");
        let builder = match builder_for("2024", OverflowChecks::Off, Panic::Abort, producer, isa) {
            Ok(b) => b,
            Err(e) => panic!("builder: {e:?}"),
        };

        let leaf_encoded = test_leaf_blzlir(alloc);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let leaf_blzlir: &[u8] = tier_arena.local().alloc_slice_copy(leaf_encoded.as_slice());

        let encode_need = |sym: [u8; 32], tid: u64, id: u64| {
            let mut buf = std::vec::Vec::new();
            Up::Need { need: Needed::Symbol(WireSymbol(sym)), thread: Thread(tid) }
                .encode(id, &mut buf)
                .expect("encode Up::Need");
            buf
        };
        let encode_tier_up = |slot: Slot, sym: [u8; 32], id: u64| {
            let mut buf: AVec<'_, u8> = Vec::new_in(alloc);
            TierUpUp::Request(TierUpRequest { slot, symbol: WireSymbol(sym) })
                .encode(id, &mut buf)
                .expect("encode TierUpUp::Request");
            buf
        };

        let m_main = encode_need(sym_of(M_MAIN), 1, 1);
        let m_a_t1 = encode_need(sym_of(M_A), 1, 2);
        let m_a_t2 = encode_need(sym_of(M_A), 2, 3);
        let m_b_t3 = encode_need(sym_of(M_B), 3, 4);
        let tu_a = encode_tier_up(Slot(1), sym_of(M_A), 5);
        let tu_b = encode_tier_up(Slot(2), sym_of(M_B), 6);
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
            let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
            let fs = io.need_fs().expect("fs");
            let root_dir = fs.root();

            let sim = Sim::new(seed + 200, Faults::default());
            let settings = StoreSettings { trusted_writer: false, ..StoreSettings::default() };
            let mut cfg = config(
                FileName::new("store").expect("dir"),
                &settings,
                Facts { boot: Some(1), nonce: seed + 1 },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            let lent = match open(sim, cfg, alloc) {
                Ok(l) => l,
                Err(e) => panic!("open store: {e:?}"),
            };

            let mut code_store = MemoryStore::new_in(alloc);
            let front = TierUpFront::new(DstFront, &lent, isa, machine, producer_bytes, alloc);
            let folder = Chosen::of(Delivery::Files, RecordsDir { cx: &cx, dir: &root_dir }, alloc);
            let mut lazy = Lazy::new(&cx, front, folder, &mut code_store, builder, alloc);
            lazy.make_by(run_parent::Codes::Pooled);

            let mut needs = Needs::new(alloc);
            let mut inbox = Vec::new_in(alloc);
            let mut out = wire_out(alloc);
            let mut signals = Scripted::new(&[]);
            let mut startup_spec = Vec::new_in(alloc);
            let mut opt_cas_keys = Vec::new_in(alloc);
            let mut blzlir_cas_keys = Vec::new_in(alloc);

            let mut pool = SimPool {
                seed,
                shared,
                machine,
                tier_local: tier_arena.local(),
                leaf_blzlir,
                in_flight_compiles: Vec::new_in(alloc),
                in_flight_tier_ups: Vec::new_in(alloc),
                compile_counts: ByHash::new_in(alloc),
                tier_up_dispatches: 0,
                max_concurrent_compiles: 0,
                fail_dispatch_symbol: None,
            };
            let jit_config = JitConfig::new(4, 2, DEMAND_BOUND);
            let bounds = Bounds {
                tick: Duration::from_millis(20),
                write: run_parent::WRITE_BOUND,
                until: Deadline::at(Duration::from_secs(30)),
                grace: Duration::from_secs(2),
            };
            let mut child = SimChild::new(&acts, seed, ProcId(99));
            let (ran, promoted_a, promoted_b, tier_main, tier_a, tier_b) = with_brand(|brand| {
                let brand_alloc = BrandedAlloc::new(alloc, brand);
                let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                    t.drop_with(&brand_alloc);
                });
                let ran = drive_tiered(
                    &mut child,
                    &mut needs,
                    &mut lazy,
                    &[],
                    &bounds,
                    &mut signals,
                    &mut inbox,
                    &mut out,
                    &lent,
                    isa,
                    machine,
                    jit_config,
                    &mut pool,
                    &mut crate::split_pane_driver::NoopJitDock,
                    shared,
                    &mut startup_spec,
                    &mut tier_table,
                    &brand_alloc,
                    &mut opt_cas_keys,
                    &mut blzlir_cas_keys,
                    alloc,
                )
                .unwrap_or_else(|e| panic!("seed {seed} failed: {e:?}"));
                let promoted_a = tier_table.promoted_of(&sym_of(M_A)).is_some();
                let promoted_b = tier_table.promoted_of(&sym_of(M_B)).is_some();
                let tier_main = tier_table.active_tier(&sym_of(M_MAIN));
                let tier_a = tier_table.active_tier(&sym_of(M_A));
                let tier_b = tier_table.active_tier(&sym_of(M_B));
                (ran, promoted_a, promoted_b, tier_main, tier_a, tier_b)
            });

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
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root_dir = fs.root();
        let sim = Sim::new(778, Faults::default());
        let settings = StoreSettings { trusted_writer: false, ..StoreSettings::default() };
        let mut cfg = config(FileName::new("store").expect("dir"), &settings, Facts { boot: Some(1), nonce: 99 }, alloc);
        cfg.liveness = Liveness::Reached;
        let lent = match open(sim, cfg, alloc) {
            Ok(v) => v,
            Err(err) => panic!("open store: {err:?}"),
        };

        let mut code_store = MemoryStore::new_in(alloc);
        let front = TierUpFront::new(DstFront, &lent, isa, machine, producer_bytes, alloc);
        let folder = Chosen::of(Delivery::Files, RecordsDir { cx: &cx, dir: &root_dir }, alloc);
        let mut lazy = Lazy::new(&cx, front, folder, &mut code_store, builder, alloc);
        lazy.make_by(run_parent::Codes::Pooled);

        // Pre-populate `needs` with `M_A` already published with a known `CodeKey`, and seed its
        // `BLZLIR03` in CAS so proactive PGO promotion dispatches `FromCachedLir` at startup!
        let a_sym = sym_of(M_A);
        let a_base_key = [0x42u8; 32];
        let a_rec = RecordId(blaze_blake3::hash(&M_A.to_le_bytes()));
        let mut needs = Needs::new(alloc);
        let mut boot_out = wire_out(alloc);
        let cert = start_list::Certificate::for_tests([0x33; 32]);
        let row_a = start_list::Row {
            symbol: WireSymbol(a_sym),
            key: CodeKey(ContentId(a_base_key)),
            record: a_rec,
        };
        let mut sl_bytes: AVec<'_, u8> = Vec::new_in(alloc);
        start_list::encode_lines(
            &cert,
            StartHead {
                line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(a_sym) },
                personality: None,
            },
            &[start_list::Line::Code(row_a)],
            &mut sl_bytes,
        )
        .expect("encode start list");
        let start_list::Held::Today(today_rows) =
            start_list::read(sl_bytes.as_slice(), alloc).expect("read").under(&cert)
        else {
            panic!("expected Today");
        };
        let mut groups = Vec::new_in(alloc);
        groups.extend(today_rows.groups());
        if let Err(err) = needs.place_ahead(groups.as_slice(), &mut boot_out) {
            panic!("place_ahead: {err:?}");
        }
        assert_eq!(needs.symbol_slot_key(&a_sym), Some((Slot(0), CodeKey(ContentId(a_base_key)))));

        // Persist `BLZLIR03` under `blzlir_base_ptr_key` so proactive PGO finds it in O(1).
        let lir_key = blaze_blake3::hash(leaf_blzlir);
        lazy.image_sources().0.persist_blzlir_bytes(CodeSymbol(a_sym), a_base_key, lir_key, leaf_blzlir);

        let pgo_acts = [
            Act::Await { answers: 1 }, // Proactive TierUpDown::Ready for M_A with ZERO requests!
            Act::Exit { after: ms(1), status: 0 },
        ];
        let mut pgo_child = SimChild::new(&pgo_acts, 1, ProcId(100));
        let mut inbox = Vec::new_in(alloc);
        let mut out = wire_out(alloc);
        let mut signals = Scripted::new(&[]);
        let mut startup_spec = Vec::new_in(alloc);
        let mut opt_cas_keys = Vec::new_in(alloc);
        let mut blzlir_cas_keys = Vec::new_in(alloc);
        let mut pool = SimPool {
            seed: 1,
            shared,
            machine,
            tier_local: tier_arena.local(),
            leaf_blzlir,
            in_flight_compiles: Vec::new_in(alloc),
            in_flight_tier_ups: Vec::new_in(alloc),
            compile_counts: ByHash::new_in(alloc),
            tier_up_dispatches: 0,
            max_concurrent_compiles: 0,
            fail_dispatch_symbol: None,
        };
        let bounds = Bounds {
            tick: Duration::from_millis(20),
            write: run_parent::WRITE_BOUND,
            until: Deadline::at(Duration::from_secs(30)),
            grace: Duration::from_secs(2),
        };
        let (ran, promoted_a) = with_brand(|brand| {
            let brand_alloc = BrandedAlloc::new(alloc, brand);
            let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                t.drop_with(&brand_alloc);
            });
            tier_table.set_pgo_weight(&brand_alloc, a_sym, crate::pgo_store::JIT_HOT_BODY_WEIGHT);
            let ran = drive_tiered(
                &mut pgo_child,
                &mut needs,
                &mut lazy,
                &[],
                &bounds,
                &mut signals,
                &mut inbox,
                &mut out,
                &lent,
                isa,
                machine,
                JitConfig::new(2, 2, DEMAND_BOUND),
                &mut pool,
                &mut crate::split_pane_driver::NoopJitDock,
                shared,
                &mut startup_spec,
                &mut tier_table,
                &brand_alloc,
                &mut opt_cas_keys,
                &mut blzlir_cas_keys,
                alloc,
            )
            .expect("proactive PGO run");
            let promoted_a = tier_table.promoted_of(&a_sym).is_some();
            (ran, promoted_a)
        });
        assert_eq!(ran.status, 0);
        assert_eq!(pgo_child.answers(), 1, "proactive PGO must deliver TierUpDown::Ready without child request");
        assert!(promoted_a, "hot PGO symbol must be proactively promoted to opt");
        assert_eq!(pool.tier_up_dispatches, 1);

        // Phase 3: Failure-injected compile-channel error during `dispatch_compile` must surface
        // immediately as a typed `LoopError::Parent(ParentError::CodeRefused)` naming `M_A`
        // instead of silently dropping the job and stalling until `DEMAND_BOUND` (rule 3/43).
        let io = Io::simulated(SimWorld::new(888, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root_dir = fs.root();
        let sim = Sim::new(889, Faults::default());
        let settings = StoreSettings { trusted_writer: false, ..StoreSettings::default() };
        let mut cfg = config(FileName::new("store").expect("dir"), &settings, Facts { boot: Some(1), nonce: 100 }, alloc);
        cfg.liveness = Liveness::Reached;
        let lent = match open(sim, cfg, alloc) {
            Ok(v) => v,
            Err(err) => panic!("open store: {err:?}"),
        };
        let mut code_store = MemoryStore::new_in(alloc);
        let front = TierUpFront::new(DstFront, &lent, isa, machine, producer_bytes, alloc);
        let folder = Chosen::of(Delivery::Files, RecordsDir { cx: &cx, dir: &root_dir }, alloc);
        let mut lazy = Lazy::new(&cx, front, folder, &mut code_store, builder, alloc);
        lazy.make_by(run_parent::Codes::Pooled);

        let mut needs = Needs::new(alloc);
        let mut inbox = Vec::new_in(alloc);
        let mut out = wire_out(alloc);
        let mut signals = Scripted::new(&[]);
        let mut startup_spec = Vec::new_in(alloc);
        let mut opt_cas_keys = Vec::new_in(alloc);
        let mut blzlir_cas_keys = Vec::new_in(alloc);
        let mut fail_pool = SimPool {
            seed: 9,
            shared,
            machine,
            tier_local: tier_arena.local(),
            leaf_blzlir,
            in_flight_compiles: Vec::new_in(alloc),
            in_flight_tier_ups: Vec::new_in(alloc),
            compile_counts: ByHash::new_in(alloc),
            tier_up_dispatches: 0,
            max_concurrent_compiles: 0,
            fail_dispatch_symbol: Some(sym_of(M_A)),
        };
        let fail_acts = [
            Act::Send { after: ms(1), message: &m_main },
            Act::Await { answers: 2 },
            Act::Send { after: ms(1), message: &m_a_t1 },
            Act::Await { answers: 3 },
            Act::Exit { after: ms(1), status: 0 },
        ];
        let mut fail_child = SimChild::new(&fail_acts, 9, ProcId(101));
        let err = with_brand(|brand| {
            let brand_alloc = BrandedAlloc::new(alloc, brand);
            let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                t.drop_with(&brand_alloc);
            });
            drive_tiered(
                &mut fail_child,
                &mut needs,
                &mut lazy,
                &[],
                &bounds,
                &mut signals,
                &mut inbox,
                &mut out,
                &lent,
                isa,
                machine,
                JitConfig::new(2, 2, DEMAND_BOUND),
                &mut fail_pool,
                &mut crate::split_pane_driver::NoopJitDock,
                shared,
                &mut startup_spec,
                &mut tier_table,
                &brand_alloc,
                &mut opt_cas_keys,
                &mut blzlir_cas_keys,
                alloc,
            )
            .expect_err("channel failure during dispatch_compile must surface immediately")
        });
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
        use bstd::io::{Io, Limits, NativeWorld};

        const WORKERS: usize = 4;
        const JOBS: u64 = 1_000;

        let shared = blaze_own::testing::heap().shared();
        let inbox_cap = NonZeroUsize::new(WORKERS * 4).expect("nonzero");
        let done_cap = NonZeroUsize::new(WORKERS * 4).expect("nonzero");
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
        .expect("native io");
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("parent cx");
        let clock = io.need_clock().expect("clock");
        let pool_clock = PoolClock::Bstd(&clock);
        std::thread::scope(|s| {
            for _ in 0..WORKERS {
                let worker_io = io.clone();
                let inbox_ref = &inbox;
                let done_ref = &done;
                s.spawn(move || {
                    let wcx = worker_io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("worker cx");
                    while let Ok(job_id) = inbox_ref.recv(&wcx) {
                        done_ref.send(&wcx, job_id).expect("worker done send");
                    }
                });
            }

            let mut sent = 0u64;
            let mut received = 0u64;
            let mut sum = 0u64;
            while received < JOBS {
                while sent < JOBS && sent.saturating_sub(received) < (WORKERS as u64) * 2 {
                    let by = cx.until(pool_clock.deadline_after(crate::code_pool::INTERACTIVE_HAND_WAIT));
                    let handing = by.span("test: hand rapid compile job");
                    inbox.send(&handing, sent).expect("bounded OwnedChan::send must never drop a job");
                    sent += 1;
                }
                let job_id = done.recv(&cx).expect("receive completed job");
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
        emitted.code.extend_from_slice(&0x1400_0000u32.to_le_bytes()); // b
        emitted.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        emitted.relocs.push(Reloc {
            at: 0,
            in_relro: false,
            kind: RelocKind::Branch26,
            target: blaze_code::record::OWN_CODE,
            addend: 4,
        });
        let mut code = Vec::new_in(alloc);
        encode(&seal(emitted).expect("seal relocatable code"), &mut code);
        code
    }

    #[test]
    fn fleet_pgo_signed_round_trip_is_visible_to_the_first_optimized_lookup() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_remote::read::{Ed25519Keys, Limits, Object, Origin, OriginError, Reader, Sealed, fetch};
        use crate::pgo_store::{CallContextKey, WitnessSpecializationPlanner};
        use crate::store::plain_place::{Facts, config, open};

        struct Publication<'a>(&'a [Sealed<'a>]);

        impl Origin for Publication<'_> {
            fn read(&mut self, object: &Object, at: u64, into: &mut [u8], _: u64) -> Result<usize, OriginError> {
                let entry = self.0.iter().find(|entry| &entry.object == object).ok_or(OriginError::Missing)?;
                let start = (at as usize).min(entry.bytes.len());
                let end = start + into.len().min(entry.bytes.len() - start);
                into[..end - start].copy_from_slice(&entry.bytes[start..end]);
                Ok(end - start)
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let store = |seed| {
            let mut cfg = config(
                FileName::new("store").expect("dir"),
                &StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() },
                Facts { boot: Some(1), nonce: seed },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            open(Sim::new(seed, Faults::default()), cfg, alloc).expect("open fleet store")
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
        ).expect("write profile").expect("profile produced");
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let ptr = opt_ptr_key([2; 32], [3; 32], isa, 1);
        let code = fleet_test_code_record(alloc);
        let (rec, _) = save_opt_cas(&source, ptr, &code).expect("save optimized code");
        let snapshot = fleet_snapshot_key(program, isa, 1);
        let signer = blaze_remote::Signer::from_seed(&[4; 32]);
        let objects = seal_fleet_pgo(&signer, &source, snapshot, profile, &[(ptr, rec)], alloc)
            .expect("seal fleet publication");
        let wrong_ledger = blaze_remote::trust::Ledger::new(alloc);
        let wrong_keys = [blaze_remote::Signer::from_seed(&[5; 32]).public()];
        let wrong_check = Ed25519Keys { namespace: Namespace::PUBLIC, keys: &wrong_keys, ledger: &wrong_ledger };
        let mut refused = Reader::new_in(Namespace::PUBLIC, &wrong_check, Limits::PUBLISHED, alloc);
        fetch(&mut refused, &mut Publication(&objects), &mut || 0, &[snapshot], alloc)
            .expect("read publication with a mismatched trust key");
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
            .expect("fetch signed fleet publication");
        assert!(load_opt_cas(&target, ptr).expect("cold lookup").is_none());
        assert!(crate::pgo_store::load_pgo(&target, &program).expect("cold PGO").is_none());

        let mut stats = FleetJumpStartStats::default();
        let mut warmed = Vec::new_in(alloc);
        hydrate_fleet_pgo(
            &target, program, isa, reader.found(0).expect("verified publication"), alloc, &mut stats, &mut warmed,
        ).expect("hydrate fleet publication");
        let (used_ptr, used_rec, used) = load_opt_cas_for_machine(&target, [2; 32], [3; 32], isa, 1)
            .expect("first lookup").expect("Tier-1 hit");
        assert_eq!(used, code.as_slice());
        assert_eq!(read_record(used).expect("relocatable Tier-1 record").relocs(), 1);
        stats.count_used(&warmed, &[(used_ptr, used_rec)], &[(used_ptr, used_rec)]);
        assert_eq!(stats.jump_start_hits, 1);
        assert_eq!(stats.pgo_hits, 1);
        let (imported_key, imported) = crate::pgo_store::load_pgo_record(&target, &program)
            .expect("warm PGO").expect("profile");
        assert_eq!(imported_key, profile);
        assert_eq!(WitnessSpecializationPlanner::new(Some(&imported), 800, 1, alloc).selected(), &[context]);
    }

    #[test]
    fn fleet_pgo_rejects_tampered_payloads_before_persisting_any_record() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let store = |seed| {
            let mut cfg = config(
                FileName::new("store").expect("dir"),
                &StoreSettings::default(),
                Facts { boot: Some(1), nonce: seed },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            open(Sim::new(seed, Faults::default()), cfg, alloc).expect("open fleet store")
        };
        let source = store(315);
        let target = store(316);
        let program = CasKey(ContentId([1; 32]));
        let (_, profile) = crate::pgo_store::record_jit_pgo_call_counts(
            &source, &program, &[([3; 32], 12)], &[], alloc,
        ).expect("write profile").expect("profile produced");
        let pgo = source.get(&profile).expect("read profile").expect("profile exists").bytes;
        let ptr = CasKey(ContentId([4; 32]));
        let code = fleet_test_code_record(alloc);
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let code_address = CasKey(ContentId::of(OPT_CODE_REC_DOMAIN, code.as_slice()));
        let mut snapshot = Vec::new_in(alloc);
        snapshot.extend_from_slice(b"BZFLPG01");
        snapshot.extend_from_slice(&(pgo.len() as u32).to_le_bytes());
        snapshot.extend_from_slice(&1u32.to_le_bytes());
        snapshot.extend_from_slice(&profile.0.0);
        snapshot.extend_from_slice(pgo);
        snapshot.extend_from_slice(&ptr.0.0);
        snapshot.extend_from_slice(&code_address.0.0);
        snapshot.extend_from_slice(&(code.len() as u32).to_le_bytes());
        snapshot.extend_from_slice(code.as_slice());

        let mut stats = FleetJumpStartStats::default();
        let mut warmed = Vec::new_in(alloc);
        for (byte, error) in [
            (48 + pgo.len() + 68, "fleet Tier-1 record failed verification"),
            (48, "fleet BPG3 record failed verification"),
        ] {
            snapshot[byte] ^= 1;
            assert_eq!(
                hydrate_fleet_pgo(&target, program, isa, &snapshot, alloc, &mut stats, &mut warmed),
                Err(error),
            );
            assert!(target.tag_of(&program).expect("read profile pointer").is_none());
            assert!(target.tag_of(&ptr).expect("read code pointer").is_none());
            assert!(target.get(&profile).expect("read profile payload").is_none());
            assert!(target.get(&code_address).expect("read code payload").is_none());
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
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(313, Faults::default());
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 3 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = match open(sim, cfg, alloc) {
            Ok(v) => v,
            Err(err) => panic!("open store: {err:?}"),
        };

        let shape = ContentId::of("own_process pgo load test", b"shape");
        let ptr = crate::pgo_store::pgo_ptr_key(shape);

        // Absent key and absent CAS profile both yield Ok(None).
        assert!(load_pgo_weights_in(&lent, None, alloc).expect("no key").is_none());
        assert!(load_pgo_weights_in(&lent, Some(&ptr), alloc).expect("absent profile").is_none());

        // Valid BPG1 profile loads cleanly.
        let hot = [0x44; 32];
        let cold = [0x55; 32];
        let _ = crate::pgo_store::record_jit_pgo_call_counts(&lent, &ptr, &[(cold, 12)], &[hot], alloc)
            .expect("record valid BPG1");
        let loaded = load_pgo_weights_in(&lent, Some(&ptr), alloc)
            .expect("valid BPG1")
            .expect("weights present");
        assert_eq!(loaded.get(&hot).copied(), Some(crate::pgo_store::JIT_HOT_BODY_WEIGHT));
        assert!(loaded.get(&cold).copied().unwrap_or(0) >= crate::pgo_store::PGO_WARMUP_MIN_WEIGHT);

        // Corrupt BPG1 payload in CAS must surface `Err(OwnError::Pgo(PgoStoreError::Decode(_)))`.
        let corrupt_bytes = b"CORRUPT_BPG1_PAYLOAD";
        let corrupt_rec = CasKey(ContentId::of("test corrupt bpg1", corrupt_bytes));
        let tag = ReservedTag::Drive.tag();
        lent.put(&corrupt_rec, Namespace::LOCAL, tag, corrupt_bytes).expect("put corrupt");
        lent.point(tag, &ptr, &corrupt_rec).expect("point corrupt");
        match load_pgo_weights_in(&lent, Some(&ptr), alloc) {
            Err(OwnError::Pgo(crate::pgo_store::PgoStoreError::Decode(_))) => {}
            Ok(_) => panic!("corrupt BPG1 must return Err(OwnError::Pgo(Decode)), got Ok"),
            Err(other) => panic!("corrupt BPG1 must return OwnError::Pgo(Decode), got {other:?}"),
        }
    }

    /// DST over `drive_tiered` with 18-core `JitConfig::for_cores`:
    /// - Child sends ONLY `Up::Need(M_MAIN)` (ZERO `Up::Need` traps for `M_HOT` / `M_WARM`, ZERO
    ///   `TierUpUp::Request` frames).
    /// - Speculatively compiled `M_HOT` and `M_WARM` push unsolicited `Down::Publish` frames via
    ///   `JitEffect::FinishSpeculative` -> `Needs::publish_unsolicited`.
    /// - `M_HOT` (`weight >= PGO_OPT_PROMOTE_THRESHOLD`) immediately chains proactive Tier-1
    ///   opt promotion (`RequestTierUp { proactive: true }`) and delivers `TierUpDown::Ready`,
    ///   while `M_WARM` (`weight < threshold`) stays at Tier-0.
    #[test]
    fn drive_tiered_finish_speculative_pushes_unsolicited_slots_and_chains_proactive_opt() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::producer::{CodeBuilder, Producers};
        use blaze_ladder::body_ids::{BodyId, DeclaredList, Make, Read, RowKind};
        use blaze_ladder::code_records::MemoryStore;
        use blaze_ladder::run::special::{EntryLine, SpecialMade, StartHead};
        use blaze_ladder::run::{OverflowChecks, Panic, RunError as LadderRunError};
        use blaze_launch::Thread;
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::procs::{Act, ProcId, Scripted, SimChild};
        use crate::run_ids::{Checked, NotRunnable, Runnable};
        use crate::run_parent::{Gate, Start, builder_for};
        use crate::store::plain_place::{Facts, config, open};

        const M_MAIN: u128 = 0x6001;
        const M_HOT: u128 = 0x6002;
        const M_WARM: u128 = 0x6003;
        const FACT: [u8; 32] = [0xcc; 32];
        const DIGEST: [u8; 32] = [0xdd; 32];

        fn name_of(item: u128) -> [u8; 20] {
            let mut n = [0u8; 20];
            n[..16].copy_from_slice(&item.to_le_bytes());
            n
        }
        fn sym_of(item: u128) -> [u8; 32] {
            blaze_ladder::symbols::fn_symbol_of_name(&name_of(item)).0
        }
        fn make_entry(item: u128, alloc: SharedAlloc<'static>) -> Vec<u8, SharedAlloc<'static>> {
            let mut out = Vec::new_in(alloc);
            out.extend_from_slice(&item.to_le_bytes());
            out
        }

        struct PushForm;
        impl Form for PushForm {
            fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
                let raw: [u8; 16] = entry
                    .get(..16)
                    .and_then(|s| s.try_into().ok())
                    .ok_or(EntryError::Truncated { what: "item" })?;
                if u128::from_le_bytes(raw) == M_MAIN {
                    out.push(ItemKey(M_HOT), &name_of(M_HOT));
                    out.push(ItemKey(M_WARM), &name_of(M_WARM));
                }
                Ok(())
            }
        }
        static PUSH_FORM: PushForm = PushForm;

        struct PushStart;
        impl Start for PushStart {
            fn head(&self) -> StartHead {
                StartHead {
                    line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(sym_of(M_MAIN)) },
                    personality: None,
                }
            }
            fn root_count(&self) -> usize {
                1
            }
            fn root_row(&self, _i: usize) -> (ItemKey, &[u8]) {
                static MAIN_NAME: [u8; 20] = [
                    0x01, 0x60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                ];
                (ItemKey(M_MAIN), &MAIN_NAME)
            }
            fn maker_entry(&self) -> Option<ItemKey> {
                Some(ItemKey(M_MAIN))
            }
            fn special(
                &self,
                _: &CodeSymbol,
                _: &Builder,
                _: &mut dyn CodeStore,
                _: Alloc<'_>,
            ) -> Result<Option<SpecialMade>, ParentError> {
                Ok(None)
            }
        }

        struct PushIds {
            reads: [Read; 1],
        }
        impl BodyIds for PushIds {
            fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
                Some(BodyId { key: ContentId([item.0 as u8; 32]), reads: &self.reads })
            }
            fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
                (*fact == FACT).then_some(DIGEST)
            }
            fn crate_fact(&self, _: ItemKey) -> Option<Read> {
                Some(self.reads[0])
            }
        }
        impl Gate for PushIds {
            fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
                Checked::Clean.runs(item)
            }
        }

        struct NoSerialMaker;
        impl Make for NoSerialMaker {
            type Error = LadderRunError;
            type Grant = crate::code_pool::PoolGrant<Runnable>;
            fn make(&mut self, _: &Self::Grant, _: ItemKey, _: &[u8], _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("FinishSpeculative DST must not compile on main thread")
            }
            fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("FinishSpeculative DST must not compile statics on main thread")
            }
            fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("FinishSpeculative DST must not compile TLS on main thread")
            }
            fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, LadderRunError> {
                Ok(None)
            }
        }

        struct PushFront;
        impl Publication for PushFront {
            fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
                Ok(false)
            }
        }
        impl Front for PushFront {
            type Start = PushStart;
            type Ids = PushIds;
            type Maker = NoSerialMaker;
            fn start(&mut self) -> Result<PushStart, ParentError> {
                Ok(PushStart)
            }
            fn ids(&mut self) -> Result<PushIds, ParentError> {
                Ok(PushIds { reads: [Read { fact: FACT, digest: DIGEST }] })
            }
            fn maker(&mut self, _: &PushStart, _: &PushIds) -> Result<NoSerialMaker, ParentError> {
                Ok(NoSerialMaker)
            }
            fn form(&self) -> &dyn Form {
                &PUSH_FORM
            }
            fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
                Ok(entry)
            }
            fn statics_named(&self, _: &[u8], _: &mut AVec<'_, WireSymbol>) -> Result<(), EntryError> {
                Ok(())
            }
            fn each_vtable(
                &self,
                _: [u8; 32],
                _: &[u8],
                _: &mut dyn FnMut(WireSymbol, &[u8]) -> Result<(), ParentError>,
            ) -> Result<(), ParentError> {
                Ok(())
            }
        }

        struct PushPool<'a, 't> {
            seed: u64,
            shared: SharedAlloc<'static>,
            machine: ExportLtoMachine,
            tier_local: ArenaLocal<'t>,
            leaf_blzlir: &'t [u8],
            in_flight_compiles: AVec<'a, (JitWorkerId, run_parent::PooledJob, u8)>,
            in_flight_tier_ups: AVec<'a, (TierUpWorkerId, TierUpDispatch<'t>, u8)>,
            compile_counts: ByHash<[u8; 32], usize, Alloc<'a>>,
            tier_up_dispatches: usize,
        }

        impl<'r, 'a, 'm, 't, StoreD: Driver> TieredPool<'r, 'a, 'm, 't, PushFront, StoreD> for PushPool<'a, 't> {
            fn serve_procs(&mut self) -> Result<(), LoopError> {
                Ok(())
            }
            fn dispatch_compile(
                &mut self,
                worker: JitWorkerId,
                job: run_parent::PooledJob,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, PushFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<(), LoopError> {
                *self.compile_counts.entry(job.symbol).or_insert(0) += 1;
                let delay = (((self.seed.wrapping_mul(17) ^ u64::from(job.symbol[0]) ^ u64::from(worker.0)) % 3) + 1) as u8;
                self.in_flight_compiles.push((worker, job, delay));
                Ok(())
            }
            fn try_recv_compile(&mut self) -> Result<Option<CompileDone>, LoopError> {
                for i in 0..self.in_flight_compiles.len() {
                    if self.in_flight_compiles[i].2 > 0 {
                        self.in_flight_compiles[i].2 -= 1;
                    }
                    if self.in_flight_compiles[i].2 == 0 {
                        let (worker, job, _) = self.in_flight_compiles.remove_swap(i);
                        let item = job.order.tabled.0;
                        let entry = make_entry(item, self.shared);
                        let lir = (job.order.kind == RowKind::Instance && item == M_HOT).then(|| {
                            let mut v = Vec::with_capacity_in(self.leaf_blzlir.len(), self.shared);
                            v.extend_from_slice(self.leaf_blzlir);
                            v
                        });
                        return Ok(Some(CompileDone {
                            worker,
                            symbol: job.symbol,
                            result: Ok(CompileResult::Made(CompileMade { entry, lir, poly_artifact: None, make_ns: 50, sizes: None })),
                        }));
                    }
                }
                Ok(None)
            }
            fn dispatch_tier_up(
                &mut self,
                worker: TierUpWorkerId,
                job: TierUpDispatch<'t>,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, PushFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<bool, LoopError> {
                self.tier_up_dispatches += 1;
                self.in_flight_tier_ups.push((worker, job, 1));
                Ok(true)
            }
            fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> {
                for i in 0..self.in_flight_tier_ups.len() {
                    if self.in_flight_tier_ups[i].2 > 0 {
                        self.in_flight_tier_ups[i].2 -= 1;
                    }
                    if self.in_flight_tier_ups[i].2 == 0 {
                        let (worker, dispatch, _) = self.in_flight_tier_ups.remove_swap(i);
                        return Some(match dispatch {
                            TierUpDispatch::FromCachedLir { slot, symbol, base_key, blzlir_bytes } => {
                                let mut wf = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
                                let compiled = compile_blzlir_to_opt_in(
                                    blzlir_bytes,
                                    self.machine,
                                    &mut wf,
                                    &self.tier_local,
                                );
                                TierUpOutcome {
                                    worker,
                                    slot,
                                    symbol,
                                    base_key,
                                    compiled,
                                    built_lir: None,
                                    inlined_callees: &[],
                                    cancelled: false,
                                }
                            }
                            TierUpDispatch::LowerAndOptimize { slot, job } => TierUpOutcome {
                                worker,
                                slot,
                                symbol: job.symbol,
                                base_key: job.base_key,
                                compiled: None,
                                built_lir: None,
                                inlined_callees: &[],
                                cancelled: false,
                            },
                        });
                    }
                }
                None
            }
        }

        let jit_config = JitConfig::for_cores(18, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
        assert_eq!(jit_config.compile_workers, 17);
        assert_eq!(jit_config.tier_up_workers, 3);
        assert!(jit_config.max_speculative_queued > 16, "18-core config must scale speculative queue past 16");

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let producer = Producers::for_tests(b"finish-spec-push-dst").get::<CodeBuilder>();
        let producer_bytes = LtoProducerId::from_parts(producer.id().0, b"test-driver", b"0.0.0-test");
        let builder = match builder_for("2024", OverflowChecks::Off, Panic::Abort, producer, isa) {
            Ok(b) => b,
            Err(e) => panic!("builder: {e:?}"),
        };

        let leaf_encoded = test_leaf_blzlir(alloc);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let leaf_blzlir: &[u8] = tier_arena.local().alloc_slice_copy(leaf_encoded.as_slice());

        let mut m_main = std::vec::Vec::new();
        Up::Need { need: Needed::Symbol(WireSymbol(sym_of(M_MAIN))), thread: Thread(1) }
            .encode(1, &mut m_main)
            .expect("encode Up::Need");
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
            let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
            let fs = io.need_fs().expect("fs");
            let root_dir = fs.root();
            let sim = Sim::new(seed + 500, Faults::default());
            let mut cfg = config(
                FileName::new("store").expect("dir"),
                &StoreSettings::default(),
                Facts { boot: Some(1), nonce: seed + 10 },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            let lent = match open(sim, cfg, alloc) {
                Ok(l) => l,
                Err(e) => panic!("open store: {e:?}"),
            };

            let mut code_store = MemoryStore::new_in(alloc);
            let front = TierUpFront::new(PushFront, &lent, isa, machine, producer_bytes, alloc);
            let folder = Chosen::of(Delivery::Files, RecordsDir { cx: &cx, dir: &root_dir }, alloc);
            let mut lazy = Lazy::new(&cx, front, folder, &mut code_store, builder, alloc);
            lazy.make_by(run_parent::Codes::Pooled);

            let mut needs = Needs::new(alloc);
            let mut inbox = Vec::new_in(alloc);
            let mut out = wire_out(alloc);
            let mut signals = Scripted::new(&[]);
            let mut startup_spec = Vec::new_in(alloc);
            let mut opt_cas_keys = Vec::new_in(alloc);
            let mut blzlir_cas_keys = Vec::new_in(alloc);

            let mut pool = PushPool {
                seed,
                shared,
                machine,
                tier_local: tier_arena.local(),
                leaf_blzlir,
                in_flight_compiles: Vec::new_in(alloc),
                in_flight_tier_ups: Vec::new_in(alloc),
                compile_counts: ByHash::new_in(alloc),
                tier_up_dispatches: 0,
            };
            let bounds = Bounds {
                tick: Duration::from_millis(20),
                write: run_parent::WRITE_BOUND,
                until: Deadline::at(Duration::from_secs(30)),
                grace: Duration::from_secs(2),
            };
            let mut child = SimChild::new(&acts, seed, ProcId(200));
            let (ran, promoted_hot, promoted_warm) = with_brand(|brand| {
                let brand_alloc = BrandedAlloc::new(alloc, brand);
                let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                    t.drop_with(&brand_alloc);
                });
                tier_table.set_pgo_weight(&brand_alloc, sym_of(M_MAIN), 100);
                tier_table.set_pgo_weight(&brand_alloc, sym_of(M_HOT), crate::pgo_store::JIT_HOT_BODY_WEIGHT);
                tier_table.set_pgo_weight(&brand_alloc, sym_of(M_WARM), 100);
                let ran = drive_tiered(
                    &mut child,
                    &mut needs,
                    &mut lazy,
                    &[],
                    &bounds,
                    &mut signals,
                    &mut inbox,
                    &mut out,
                    &lent,
                    isa,
                    machine,
                    jit_config,
                    &mut pool,
                    &mut crate::split_pane_driver::NoopJitDock,
                    shared,
                    &mut startup_spec,
                    &mut tier_table,
                    &brand_alloc,
                    &mut opt_cas_keys,
                    &mut blzlir_cas_keys,
                    alloc,
                )
                .unwrap_or_else(|e| panic!("seed {seed} failed: {e:?}"));
                let promoted_hot = tier_table.promoted_of(&sym_of(M_HOT)).is_some();
                let promoted_warm = tier_table.promoted_of(&sym_of(M_WARM)).is_some();
                (ran, promoted_hot, promoted_warm)
            });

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
    fn drive_tiered_cold_wavefront_saturates_workers_passes_through_cached_and_bounds_depth() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::producer::{CodeBuilder, Producers};
        use blaze_ladder::body_ids::{BodyId, DeclaredList, Make, Read};
        use blaze_ladder::code_records::MemoryStore;
        use blaze_ladder::run::special::{EntryLine, SpecialMade, StartHead};
        use blaze_ladder::run::{OverflowChecks, Panic, RunError as LadderRunError};
        use blaze_launch::Thread;
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::procs::{Act, ProcId, Scripted, SimChild};
        use crate::run_ids::{Checked, NotRunnable, Runnable};
        use crate::run_parent::{COLD_DEPTH2_MAX_TEXT_BYTES, COLD_SPEC_MAX_TEXT_BYTES, Gate, Start, builder_for};
        use crate::store::plain_place::{Facts, config, open};

        const C_MAIN: u128 = 0x7100;
        const C_D1_BASE: u128 = 0x7110; // 6 depth-1 callees (0 is 12 KiB > 4 KiB, <= 32 KiB)
        const C_D1_COUNT: usize = 6;
        const C_GIANT: u128 = 0x7120; // > 32 KiB: must wait until demanded
        const C_CACHED: u128 = 0x7130; // pre-cached in HomeCodeStore
        const C_BEHIND_0: u128 = 0x7131; // uncached callee behind C_CACHED
        const C_BEHIND_1: u128 = 0x7132; // uncached callee behind C_CACHED
        const C_D2_0: u128 = 0x7140; // small depth-2 callee of C_D1_BASE
        const C_D2_1: u128 = 0x7141; // small depth-2 callee of C_D1_BASE
        const C_D2_BIG: u128 = 0x7142; // 8 KiB depth-2 callee (> 4 KiB): must NOT prefetch at depth 2
        const C_D3: u128 = 0x7150; // depth-3 callee of C_D2_0: must wait until C_D2_0 executes
        const FACT: [u8; 32] = [0xaa; 32];
        const DIGEST: [u8; 32] = [0xbb; 32];

        fn name_of(item: u128) -> [u8; 20] {
            let mut n = [0u8; 20];
            n[..16].copy_from_slice(&item.to_le_bytes());
            n
        }
        fn sym_of(item: u128) -> [u8; 32] {
            blaze_ladder::symbols::fn_symbol_of_name(&name_of(item)).0
        }
        fn make_entry(item: u128, alloc: SharedAlloc<'static>) -> Vec<u8, SharedAlloc<'static>> {
            let mut out = Vec::new_in(alloc);
            out.extend_from_slice(&item.to_le_bytes());
            out
        }

        struct ColdForm;
        impl Form for ColdForm {
            fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
                let raw: [u8; 16] = entry
                    .get(..16)
                    .and_then(|s| s.try_into().ok())
                    .ok_or(EntryError::Truncated { what: "item" })?;
                match u128::from_le_bytes(raw) {
                    C_MAIN => {
                        for i in 0..C_D1_COUNT {
                            let id = C_D1_BASE + (i as u128);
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
                    C_D2_0 => {
                        out.push(ItemKey(C_D3), &name_of(C_D3));
                    }
                    _ => {}
                }
                Ok(())
            }
        }
        static COLD_FORM: ColdForm = ColdForm;

        struct ColdStart;
        impl Start for ColdStart {
            fn head(&self) -> StartHead {
                StartHead {
                    line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(sym_of(C_MAIN)) },
                    personality: None,
                }
            }
            fn root_count(&self) -> usize { 1 }
            fn root_row(&self, _i: usize) -> (ItemKey, &[u8]) {
                static MAIN_NAME: [u8; 20] = [
                    0x00, 0x71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                ];
                (ItemKey(C_MAIN), &MAIN_NAME)
            }
            fn maker_entry(&self) -> Option<ItemKey> { Some(ItemKey(C_MAIN)) }
            fn special(
                &self,
                _: &CodeSymbol,
                _: &Builder,
                _: &mut dyn CodeStore,
                _: Alloc<'_>,
            ) -> Result<Option<SpecialMade>, ParentError> {
                Ok(None)
            }
        }

        struct ColdIds { reads: [Read; 1] }
        impl BodyIds for ColdIds {
            fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
                Some(BodyId { key: ContentId::of("cold wavefront dst", &item.0.to_le_bytes()), reads: &self.reads })
            }
            fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
                (*fact == FACT).then_some(DIGEST)
            }
            fn crate_fact(&self, _: ItemKey) -> Option<Read> { Some(self.reads[0]) }
        }
        impl Gate for ColdIds {
            fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
                Checked::Clean.runs(item)
            }
        }

        struct NoSerialMaker;
        impl Make for NoSerialMaker {
            type Error = LadderRunError;
            type Grant = crate::code_pool::PoolGrant<Runnable>;
            fn make(&mut self, _: &Self::Grant, _: ItemKey, _: &[u8], _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("cold wavefront DST must not compile on main thread")
            }
            fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("cold wavefront DST must not compile statics on main thread")
            }
            fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("cold wavefront DST must not compile TLS on main thread")
            }
            fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, LadderRunError> {
                Ok(None)
            }
        }

        struct ColdFront;
        impl Publication for ColdFront {
            fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
                Ok(false)
            }
        }
        impl Front for ColdFront {
            type Start = ColdStart;
            type Ids = ColdIds;
            type Maker = NoSerialMaker;
            fn start(&mut self) -> Result<ColdStart, ParentError> { Ok(ColdStart) }
            fn ids(&mut self) -> Result<ColdIds, ParentError> { Ok(ColdIds { reads: [Read { fact: FACT, digest: DIGEST }] }) }
            fn maker(&mut self, _: &ColdStart, _: &ColdIds) -> Result<NoSerialMaker, ParentError> { Ok(NoSerialMaker) }
            fn form(&self) -> &dyn Form { &COLD_FORM }
            fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> { Ok(entry) }
            fn statics_named(&self, _: &[u8], _: &mut AVec<'_, WireSymbol>) -> Result<(), EntryError> { Ok(()) }
            fn each_vtable(
                &self,
                _: [u8; 32],
                _: &[u8],
                _: &mut dyn FnMut(WireSymbol, &[u8]) -> Result<(), ParentError>,
            ) -> Result<(), ParentError> {
                Ok(())
            }
            fn item_text_bytes(&mut self, item: ItemKey) -> Option<usize> {
                match item.0 {
                    C_D1_BASE => Some(12_000), // > 4 KiB old cap, <= 32 KiB depth-1 cap
                    C_GIANT => Some(COLD_SPEC_MAX_TEXT_BYTES + 1024), // > 32 KiB: skipped
                    C_D2_BIG => Some(COLD_DEPTH2_MAX_TEXT_BYTES + 1024), // > 4 KiB depth-2 cap: skipped
                    _ => Some(256),
                }
            }
        }

        struct ColdPool<'a> {
            seed: u64,
            shared: SharedAlloc<'static>,
            in_flight: AVec<'a, (JitWorkerId, run_parent::PooledJob, u8)>,
            compile_counts: ByHash<[u8; 32], usize, Alloc<'a>>,
            peak_in_flight: usize,
        }

        impl<'r, 'a, 'm, 't, StoreD: Driver> TieredPool<'r, 'a, 'm, 't, ColdFront, StoreD> for ColdPool<'a> {
            fn serve_procs(&mut self) -> Result<(), LoopError> { Ok(()) }
            fn dispatch_compile(
                &mut self,
                worker: JitWorkerId,
                job: run_parent::PooledJob,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, ColdFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<(), LoopError> {
                *self.compile_counts.entry(job.symbol).or_insert(0) += 1;
                let delay = (((self.seed.wrapping_mul(13) ^ u64::from(job.symbol[0]) ^ u64::from(worker.0)) % 3) + 2) as u8;
                self.in_flight.push((worker, job, delay));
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
                        let entry = make_entry(job.order.tabled.0, self.shared);
                        return Ok(Some(CompileDone {
                            worker,
                            symbol: job.symbol,
                            result: Ok(CompileResult::Made(CompileMade { entry, lir: None, poly_artifact: None, make_ns: 50, sizes: None })),
                        }));
                    }
                }
                Ok(None)
            }
            fn dispatch_tier_up(
                &mut self,
                _: TierUpWorkerId,
                _: TierUpDispatch<'t>,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, ColdFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<bool, LoopError> {
                Ok(false)
            }
            fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> { None }
        }

        let jit_config = JitConfig::for_cores(18, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let producer = Producers::for_tests(b"cold-wavefront-dst").get::<CodeBuilder>();
        let producer_bytes = LtoProducerId::from_parts(producer.id().0, b"test-driver", b"0.0.0-test");
        let builder = match builder_for("2024", OverflowChecks::Off, Panic::Abort, producer, isa) {
            Ok(b) => b,
            Err(e) => panic!("builder: {e:?}"),
        };

        let mut m_main = std::vec::Vec::new();
        Up::Need { need: Needed::Symbol(WireSymbol(sym_of(C_MAIN))), thread: Thread(1) }
            .encode(1, &mut m_main)
            .expect("encode Up::Need");
        let ms = Duration::from_millis;

        // Pre-compute the exact CodeKey of C_CACHED via `body_ids::instance_key` (Rule 30) so we
        // can pre-populate `code_store` (simulating a cached std/core combinator wrapper).
        let seed_ids = ColdIds { reads: [Read { fact: FACT, digest: DIGEST }] };
        let cached_key = blaze_ladder::body_ids::instance_key(
            CodeSymbol(sym_of(C_CACHED)),
            ItemKey(C_CACHED),
            &name_of(C_CACHED),
            &seed_ids,
            &builder,
            &builder.producer,
            alloc,
        )
        .expect("cached_key");
        let cached_entry = make_entry(C_CACHED, shared);

        for seed in 0..8u64 {
            let io = Io::simulated(SimWorld::new(seed + 700, Limits::USUAL));
            let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
            let fs = io.need_fs().expect("fs");
            let root_dir = fs.root();
            let sim = Sim::new(seed + 800, Faults::default());
            let mut cfg = config(
                FileName::new("store").expect("dir"),
                &StoreSettings::default(),
                Facts { boot: Some(1), nonce: seed + 20 },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            let lent = match open(sim, cfg, alloc) {
                Ok(l) => l,
                Err(e) => panic!("open store: {e:?}"),
            };

            let mut code_store = MemoryStore::new_in(alloc);
            code_store
                .put(blaze_ladder::code_records::CodeClass::Toolchain, cached_key, cached_entry.as_slice())
                .expect("seed C_CACHED");

            let front = TierUpFront::new(ColdFront, &lent, isa, machine, producer_bytes, alloc);
            let folder = Chosen::of(Delivery::Files, RecordsDir { cx: &cx, dir: &root_dir }, alloc);
            let mut lazy = Lazy::new(&cx, front, folder, &mut code_store, builder, alloc);
            lazy.make_by(run_parent::Codes::Pooled);

            let mut needs = Needs::new(alloc);
            let mut inbox = Vec::new_in(alloc);
            let mut out = wire_out(alloc);
            let mut signals = Scripted::new(&[]);
            let mut startup_spec = Vec::new_in(alloc);
            let mut opt_cas_keys = Vec::new_in(alloc);
            let mut blzlir_cas_keys = Vec::new_in(alloc);

            let mut pool = ColdPool {
                seed,
                shared,
                in_flight: Vec::new_in(alloc),
                compile_counts: ByHash::new_in(alloc),
                peak_in_flight: 0,
            };
            let bounds = Bounds {
                tick: Duration::from_millis(20),
                write: run_parent::WRITE_BOUND,
                until: Deadline::at(Duration::from_secs(30)),
                grace: Duration::from_secs(2),
            };

            // Child demands ONLY C_MAIN and waits for the full cold wavefront including depth-3 C_D3
            // (13 published code records: MAIN + C_CACHED + 6 D1 + 2 BEHIND + 2 D2 + C_D3, plus Declare frames).
            let acts = [
                Act::Send { after: ms(1), message: &m_main },
                Act::Await { answers: 16 },
                Act::Exit { after: ms(5), status: 0 },
            ];
            let mut child = SimChild::new(&acts, seed, ProcId(300));
            let ran = with_brand(|brand| {
                let brand_alloc = BrandedAlloc::new(alloc, brand);
                let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                    t.drop_with(&brand_alloc);
                });
                drive_tiered(
                    &mut child,
                    &mut needs,
                    &mut lazy,
                    &[],
                    &bounds,
                    &mut signals,
                    &mut inbox,
                    &mut out,
                    &lent,
                    isa,
                    machine,
                    jit_config,
                    &mut pool,
                    &mut crate::split_pane_driver::NoopJitDock,
                    shared,
                    &mut startup_spec,
                    &mut tier_table,
                    &brand_alloc,
                    &mut opt_cas_keys,
                    &mut blzlir_cas_keys,
                    alloc,
                )
                .unwrap_or_else(|e| panic!("seed {seed} failed: {e:?}"))
            });

            assert_eq!(ran.status, 0, "seed {seed}: clean exit");
            assert!(
                pool.peak_in_flight >= 8,
                "seed {seed}: 18-core cold wavefront must fan out past 4 onto workers (peak_in_flight={})",
                pool.peak_in_flight
            );
            // C_CACHED must be published unsolicited with ZERO compile worker invocations,
            // AND pass-through must discover and compile both C_BEHIND_0 and C_BEHIND_1!
            assert!(needs.symbol_slot_key(&sym_of(C_CACHED)).is_some(), "seed {seed}: C_CACHED published unsolicited");
            assert_eq!(pool.compile_counts.get(&sym_of(C_CACHED)).copied().unwrap_or(0), 0, "seed {seed}: C_CACHED must hit HomeCodeStore");
            for id in [C_MAIN, C_D1_BASE, C_D1_BASE + 1, C_D1_BASE + 5, C_BEHIND_0, C_BEHIND_1, C_D2_0, C_D2_1] {
                assert_eq!(
                    pool.compile_counts.get(&sym_of(id)).copied().unwrap_or(0),
                    1,
                    "seed {seed}: expected singleflight compile for {id:#x}"
                );
            }
            // C_D3 is at depth 3 (<= COLD_SPEC_MAX_DEPTH = 4), so cold multi-hop prefetch compiles it!
            assert_eq!(
                pool.compile_counts.get(&sym_of(C_D3)).copied().unwrap_or(0),
                1,
                "seed {seed}: depth-3 C_D3 must compile under COLD_SPEC_MAX_DEPTH = 4"
            );
            // Giant depth-1 (>32 KiB) and oversized depth-2 (>32 KiB) must NOT compile!
            for skipped in [C_GIANT, C_D2_BIG] {
                assert_eq!(
                    pool.compile_counts.get(&sym_of(skipped)).copied().unwrap_or(0),
                    0,
                    "seed {seed}: {skipped:#x} must NOT be speculatively compiled"
                );
            }
            // start_list must remain strictly clean: ONLY demanded C_MAIN!
            assert_eq!(needs.first().len(), 1, "seed {seed}: start_list must contain only demanded C_MAIN");
            assert!(needs.is_executed(&sym_of(C_MAIN)));
            assert!(!needs.is_executed(&sym_of(C_CACHED)));
            assert!(!needs.is_executed(&sym_of(C_D2_0)));
        }
    }

    /// Regression test: when an opt `CodeRecord` in CAS is byte-identical to the `-O0` `CodeRecord`
    /// already published in `needs` (same `RecordId`), neither startup proactive PGO promotion nor
    /// a runtime `TierUpUp::Request` may re-trigger `promoted_opt` or send `TierUpDown::Ready`
    /// (preventing repeated post-exit `BZEX01` rebuilds on warm runs).
    #[test]
    fn byte_identical_opt_record_skips_repromotion_and_emits_skip() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::producer::{CodeBuilder, Producers};
        use blaze_ladder::body_ids::{BodyId, DeclaredList, Make, Read};
        use blaze_ladder::code_records::MemoryStore;
        use blaze_ladder::run::special::{EntryLine, SpecialMade, StartHead};
        use blaze_ladder::run::{OverflowChecks, Panic, RunError as LadderRunError};
        use blaze_launch::wire::tier_up::TierUpRequest;
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::procs::{Act, ProcId, Scripted, SimChild};
        use crate::run_ids::{Checked, NotRunnable, Runnable};
        use crate::run_parent::{Gate, Start, builder_for};
        use crate::store::plain_place::{Facts, config, open};

        struct EmptyForm;
        impl Form for EmptyForm {
            fn declared(&self, _: &[u8], _: &mut DeclaredList<'_>) -> Result<(), EntryError> {
                Ok(())
            }
        }
        static EMPTY_FORM: EmptyForm = EmptyForm;

        struct EmptyStart([u8; 32]);
        impl Start for EmptyStart {
            fn head(&self) -> StartHead {
                StartHead {
                    line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(self.0) },
                    personality: None,
                }
            }
            fn root_count(&self) -> usize {
                0
            }
            fn root_row(&self, _: usize) -> (ItemKey, &[u8]) {
                unreachable!()
            }
            fn maker_entry(&self) -> Option<ItemKey> {
                None
            }
            fn special(
                &self,
                _: &CodeSymbol,
                _: &Builder,
                _: &mut dyn CodeStore,
                _: Alloc<'_>,
            ) -> Result<Option<SpecialMade>, ParentError> {
                Ok(None)
            }
        }

        struct EmptyIds;
        impl BodyIds for EmptyIds {
            fn body_check(&self, _: ItemKey) -> Option<BodyId<'_>> {
                None
            }
            fn today(&self, _: &[u8; 32]) -> Option<[u8; 32]> {
                None
            }
            fn crate_fact(&self, _: ItemKey) -> Option<Read> {
                None
            }
        }
        impl Gate for EmptyIds {
            fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
                Checked::Clean.runs(item)
            }
        }

        struct EmptyMaker;
        impl Make for EmptyMaker {
            type Error = LadderRunError;
            type Grant = crate::code_pool::PoolGrant<Runnable>;
            fn make(&mut self, _: &Self::Grant, _: ItemKey, _: &[u8], _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("no compiles expected")
            }
            fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("no statics expected")
            }
            fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("no TLS expected")
            }
            fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, LadderRunError> {
                Ok(None)
            }
        }

        struct EmptyFront([u8; 32]);
        impl Publication for EmptyFront {
            fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
                Ok(false)
            }
        }
        impl Front for EmptyFront {
            type Start = EmptyStart;
            type Ids = EmptyIds;
            type Maker = EmptyMaker;
            fn start(&mut self) -> Result<EmptyStart, ParentError> {
                Ok(EmptyStart(self.0))
            }
            fn ids(&mut self) -> Result<EmptyIds, ParentError> {
                Ok(EmptyIds)
            }
            fn maker(&mut self, _: &EmptyStart, _: &EmptyIds) -> Result<EmptyMaker, ParentError> {
                Ok(EmptyMaker)
            }
            fn form(&self) -> &dyn Form {
                &EMPTY_FORM
            }
            fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
                Ok(entry)
            }
            fn statics_named(&self, _: &[u8], _: &mut AVec<'_, WireSymbol>) -> Result<(), EntryError> {
                Ok(())
            }
            fn each_vtable(
                &self,
                _: [u8; 32],
                _: &[u8],
                _: &mut dyn FnMut(WireSymbol, &[u8]) -> Result<(), ParentError>,
            ) -> Result<(), ParentError> {
                Ok(())
            }
        }

        struct NoopPool {
            tier_up_dispatches: usize,
        }
        impl<'r, 'a, 'm, 't, StoreD: Driver> TieredPool<'r, 'a, 'm, 't, EmptyFront, StoreD> for NoopPool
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
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, EmptyFront, StoreD>, Chosen<'r, 'a>>,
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
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, EmptyFront, StoreD>, Chosen<'r, 'a>>,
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
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let producer = Producers::for_tests(b"opt-identical-test").get::<CodeBuilder>();
        let producer_bytes = LtoProducerId::from_parts(producer.id().0, b"test-driver", b"0.0.0-test");
        let builder = match builder_for("2024", OverflowChecks::Off, Panic::Abort, producer, isa) {
            Ok(b) => b,
            Err(e) => panic!("builder: {e:?}"),
        };

        let io = Io::simulated(SimWorld::new(901, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root_dir = fs.root();
        let sim = Sim::new(902, Faults::default());
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings { trusted_writer: true, ..StoreSettings::default() },
            Facts { boot: Some(1), nonce: 1 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = match open(sim, cfg, alloc) {
            Ok(v) => v,
            Err(err) => panic!("open store: {err:?}"),
        };

        // Compile a real 0-position opt `CodeRecord` and use the exact same bytes for both the
        // published `-O0` slot record and the cached opt CAS record.
        let leaf_encoded = test_leaf_blzlir(alloc);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let mut wf = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
        let (rec_hash, rec_bytes) = compile_blzlir_to_opt_in(
            leaf_encoded.as_slice(),
            machine,
            &mut wf,
            &tier_arena.local(),
        )
        .expect("compile test leaf CodeRecord");
        let rec_id = RecordId(rec_hash);

        let sym = blaze_blake3::hash(b"byte-identical-opt-fn");
        let base_key = [0x77u8; 32];

        // Seed opt CAS with the EXACT same bytes as the published `-O0` record.
        let opt_ptr = opt_ptr_key(sym, base_key, isa, machine.features);
        let (_, wrote) = save_opt_cas(&lent, opt_ptr, rec_bytes).expect("save opt cas");
        let shape = Some(ContentId([0x28; 32]));
        let mut walked = std::vec::Vec::new_in(*lent.alloc());
        let seeded = finish_sota_scan_epoch(&lent, shape, SotaScanEpoch::INITIAL, wrote, &mut walked).expect("seed epoch");
        assert_eq!(seeded.0, 2);
        walked.clear();

        // Pre-populate `needs` with `sym` already published at `rec_id` (simulating BZEX01 load
        // where `record_loaded_opt_symbols` skipped `sym` because `entry.record_id == o0_rec`).
        let mut needs = Needs::new(alloc);
        let mut boot_out = wire_out(alloc);
        let cert = start_list::Certificate::for_tests([0x55; 32]);
        let row = start_list::Row {
            symbol: WireSymbol(sym),
            key: CodeKey(ContentId(base_key)),
            record: rec_id,
        };
        let mut sl_bytes: AVec<'_, u8> = Vec::new_in(alloc);
        start_list::encode_lines(
            &cert,
            StartHead {
                line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(sym) },
                personality: None,
            },
            &[start_list::Line::Code(row)],
            &mut sl_bytes,
        )
        .expect("encode start list");
        let start_list::Held::Today(today_rows) =
            start_list::read(sl_bytes.as_slice(), alloc).expect("read").under(&cert)
        else {
            panic!("expected Today");
        };
        let mut groups = Vec::new_in(alloc);
        groups.extend(today_rows.groups());
        if let Err(err) = needs.place_ahead(groups.as_slice(), &mut boot_out) {
            panic!("place_ahead: {err:?}");
        }
        assert_eq!(needs.published_record(&sym), Some(rec_id));

        let mut code_store = MemoryStore::new_in(alloc);
        let front = TierUpFront::new(EmptyFront(sym), &lent, isa, machine, producer_bytes, alloc);
        let folder = Chosen::of(Delivery::Files, RecordsDir { cx: &cx, dir: &root_dir }, alloc);
        let mut lazy = Lazy::new(&cx, front, folder, &mut code_store, builder, alloc);
        lazy.make_by(run_parent::Codes::Pooled);

        // Child also sends a runtime `TierUpUp::Request` for `sym` and expects exactly 1 reply
        // (`TierUpDown::Skip`, with ZERO unsolicited proactive `TierUpDown::Ready` frames!).
        let mut tu_req: AVec<'_, u8> = Vec::new_in(alloc);
        TierUpUp::Request(TierUpRequest { slot: Slot(0), symbol: WireSymbol(sym) })
            .encode(1, &mut tu_req)
            .expect("encode TierUpUp::Request");
        let ms = Duration::from_millis;
        let acts = [
            Act::Send { after: ms(1), message: tu_req.as_slice() },
            Act::Await { answers: 1 },
            Act::Exit { after: ms(1), status: 0 },
        ];
        let mut child = SimChild::new(&acts, 1, ProcId(300));
        let mut inbox = Vec::new_in(alloc);
        let mut out = wire_out(alloc);
        let mut signals = Scripted::new(&[]);
        let mut startup_spec = Vec::new_in(alloc);
        let mut opt_cas_keys = Vec::new_in(alloc);
        let mut blzlir_cas_keys = Vec::new_in(alloc);
        let mut pool = NoopPool { tier_up_dispatches: 0 };
        let bounds = Bounds {
            tick: Duration::from_millis(20),
            write: run_parent::WRITE_BOUND,
            until: Deadline::at(Duration::from_secs(30)),
            grace: Duration::from_secs(2),
        };

        let (ran, promoted_empty) = with_brand(|brand| {
            let brand_alloc = BrandedAlloc::new(alloc, brand);
            let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                t.drop_with(&brand_alloc);
            });
            // Mark `sym` hot in PGO (`JIT_HOT_BODY_WEIGHT`) with empty `LOADED_OPT` flag.
            tier_table.set_pgo_weight(&brand_alloc, sym, crate::pgo_store::JIT_HOT_BODY_WEIGHT);
            let ran = drive_tiered(
                &mut child,
                &mut needs,
                &mut lazy,
                &[],
                &bounds,
                &mut signals,
                &mut inbox,
                &mut out,
                &lent,
                isa,
                machine,
                JitConfig::new(2, 2, DEMAND_BOUND),
                &mut pool,
                &mut crate::split_pane_driver::NoopJitDock,
                shared,
                &mut startup_spec,
                &mut tier_table,
                &brand_alloc,
                &mut opt_cas_keys,
                &mut blzlir_cas_keys,
                alloc,
            )
            .expect("drive_tiered byte-identical opt run");
            let warm = finish_sota_scan_epoch(&lent, shape, seeded, tier_table.wrote_new_opt, &mut walked).expect("warm epoch");
            assert_eq!(warm.0, seeded.0, "cached opt hits advanced the scan epoch");
            assert_eq!(load_sota_scan_epoch(&lent, shape).expect("reload epoch").0, seeded.0);
            assert_eq!(walked.len(), 2, "a warm root must retain the epoch pair");
            let promoted_empty = tier_table.promoted_len() == 0;
            (ran, promoted_empty)
        });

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
        assert!(!opt_cas_keys.is_empty(), "opt CAS record must still be collected for GC rooting");
    }

    /// Zero-leak proof (`Counting::assert_empty`) for the zero-stored-allocator `SymbolTierTable`
    /// (`UnmanagedMap` + `UnmanagedSoa` + `UnmanagedVec` + `bstd::packed_flags!`), exercising all
    /// six collapsed roles (`pgo_weight`, `loaded_opt`, `loaded_no_tierup`, `newly_no_tierup`,
    /// `opt_verified_identical`, `promoted_opt`, `observed_heat`) across growth/rehash cycles.
    #[test]
    fn symbol_tier_table_zero_leak_on_counting() {
        use crate::run_parent::PgoWeights as _;

        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let code_a: &[u8] = b"opt-code-a";
        let code_b: &[u8] = b"opt-code-b";
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                t.drop_with(&alloc);
            });
            assert!(!table.has_pgo_weights());
            assert_eq!(table.promoted_len(), 0);

            for i in 0..128u32 {
                let sym = blaze_blake3::hash(&i.to_le_bytes());
                table.set_pgo_weight(&alloc, sym, u64::from(i) * 10);
                if i % 3 == 0 {
                    table.mark_loaded_opt(&alloc, sym);
                }
                if i % 5 == 0 {
                    table.mark_loaded_no_tierup(&alloc, sym);
                }
                if i % 7 == 0 {
                    table.mark_newly_no_tierup(&alloc, sym);
                }
                if i % 11 == 0 {
                    table.mark_opt_verified_identical(&alloc, sym);
                }
                if i % 4 == 0 {
                    table.record_heat(&alloc, sym, i + 1);
                    table.record_heat(&alloc, sym, i + 3);
                }
                if i % 6 == 0 {
                    table.record_promoted(
                        &alloc,
                        sym,
                        OptPromoted {
                            record_id: [i as u8; 32],
                            code_bytes: if i % 12 == 0 { code_a } else { code_b },
                        },
                    );
                }
            }

            assert!(table.has_pgo_weights());
            let sym0 = blaze_blake3::hash(&0u32.to_le_bytes());
            let sym12 = blaze_blake3::hash(&12u32.to_le_bytes());
            let sym1 = blaze_blake3::hash(&1u32.to_le_bytes());
            table.record_fast_compiled(&alloc, sym1);
            table.record_fast_compiled(&alloc, sym12);
            assert_eq!(table.active_tier(&sym1), Some(TierName::Fast));
            assert_eq!(table.active_tier(&sym12), Some(TierName::Optimizer));
            assert_eq!(table.active_tier(&sym0), Some(TierName::Optimizer));
            assert_eq!(table.weight(&sym12), 120);
            assert!(table.should_skip_tier_up(&sym0));
            assert!(!table.should_skip_tier_up(&sym1));
            assert_eq!(table.promoted_of(&sym12).map(|p| p.code_bytes), Some(code_a));
            assert_eq!(table.observed_heat(&sym12), 15);
            assert!(table.has_newly_no_tierup());
            assert!(table.is_newly_no_tierup(&blaze_blake3::hash(&7u32.to_le_bytes())));
            assert!(table.promoted_len() > 0);
        });
        counting.assert_empty();
    }

    #[test]
    fn opt_inlined_cas_key_and_bzs1_manifest_invalidate_when_callee_changes() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_tier::record::{Emitted, encode, seal};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(91, Faults::default());
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 9 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = match open(sim, cfg, alloc) {
            Ok(v) => v,
            Err(err) => panic!("open store: {err:?}"),
        };

        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let features = ExportLtoMachine::LSE;
        let sym_caller = [0x11u8; 32];
        let base_caller = [0x22u8; 32];
        let sym_callee = [0x33u8; 32];
        let base_callee_v1 = [0x44u8; 32];
        let base_callee_v2 = [0x45u8; 32];
        let digest_v1 = [0x55u8; 32];
        let digest_v2 = [0x56u8; 32];

        // Rule 21: keys with different inlined callee digests are strictly disjoint from each
        // other AND from the non-inlined `opt_ptr_key`.
        let k_plain = opt_ptr_key(sym_caller, base_caller, isa, features);
        let k_v1 = opt_ptr_key_with_inlined(sym_caller, base_caller, isa, features, &[(sym_callee, digest_v1)]);
        let k_v2 = opt_ptr_key_with_inlined(sym_caller, base_caller, isa, features, &[(sym_callee, digest_v2)]);
        assert_ne!(k_plain, k_v1);
        assert_ne!(k_v1, k_v2);
        assert_eq!(opt_ptr_key_with_inlined(sym_caller, base_caller, isa, features, &[]), k_plain);

        // Build two distinct valid minimal `CodeRecord` payloads representing v1 and v2.
        let make_rec = |ret_word: u32| -> AVec<'_, u8> {
            let mut rec = Emitted::new_in(alloc);
            rec.code.extend_from_slice(&ret_word.to_le_bytes());
            let mut out = Vec::new_in(alloc);
            encode(&seal(rec).expect("seal"), &mut out);
            out
        };
        let code_v1 = make_rec(0xd65f_03c0);
        let code_v2 = make_rec(0xd503_201f);

        let mut rooted: Vec<(CasKey, CasKey), Alloc<'_>> = Vec::new_in(alloc);
        match save_opt_cas_with_inlined(
            &lent,
            sym_caller,
            base_caller,
            isa,
            features,
            code_v1.as_slice(),
            &[(sym_callee, digest_v1)],
            |s| (*s == sym_callee).then_some(base_callee_v1),
            &mut rooted,
            alloc,
        ) {
            Ok(wrote) => assert!(wrote),
            Err(err) => panic!("save v1 inlined opt: {err:?}"),
        }
        assert_eq!(rooted.len(), 2, "must root both inlined code record and BZS1 manifest");

        // Hit when callee `base_key` still equals `base_callee_v1`.
        let mut load_roots: Vec<(CasKey, CasKey), Alloc<'_>> = Vec::new_in(alloc);
        let hit = match load_opt_cas_for_machine_with_deps(
            &lent,
            sym_caller,
            base_caller,
            isa,
            features,
            |s| (*s == sym_callee).then_some(base_callee_v1),
            &mut load_roots,
            alloc,
        ) {
            Ok(Some(v)) => v,
            Ok(None) => panic!("must hit when callee unchanged"),
            Err(err) => panic!("load v1: {err:?}"),
        };
        assert_eq!(hit.2, code_v1.as_slice());

        // MISS (invalidated!) when callee was edited (`base_callee_v2 != base_callee_v1`).
        let miss = match load_opt_cas_for_machine_with_deps(
            &lent,
            sym_caller,
            base_caller,
            isa,
            features,
            |s| (*s == sym_callee).then_some(base_callee_v2),
            &mut load_roots,
            alloc,
        ) {
            Ok(v) => v,
            Err(err) => panic!("load after edit: {err:?}"),
        };
        assert!(miss.is_none(), "Rule 21: edited callee MUST invalidate cached inlined opt record");

        // Saving v2 refreshes the manifest and serves `code_v2` for `base_callee_v2`.
        match save_opt_cas_with_inlined(
            &lent,
            sym_caller,
            base_caller,
            isa,
            features,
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
            |s| (*s == sym_callee).then_some(base_callee_v2),
            &mut load_roots,
            alloc,
        ) {
            Ok(Some(v)) => v,
            Ok(None) => panic!("must hit refreshed v2"),
            Err(err) => panic!("load v2: {err:?}"),
        };
        assert_eq!(hit_v2.2, code_v2.as_slice());
    }

    #[test]
    fn opt_inlined_deps_previous_magic_is_rejected() {
        let alloc = blaze_own::testing::heap().alloc();
        let dep = OptInlinedDep {
            callee_sym: [0x11u8; 32],
            callee_base_key: [0x22u8; 32],
            callee_lir_digest: [0x33u8; 32],
        };
        let mut cur = encode_opt_inlined_deps_in(&[dep], alloc).expect("encode current BZSI");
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
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::producer::{CodeBuilder, Producers};
        use blaze_ladder::body_ids::{BodyId, DeclaredList, Make, Read};
        use blaze_ladder::code_records::MemoryStore;
        use blaze_ladder::run::special::{EntryLine, SpecialMade, StartHead};
        use blaze_ladder::run::{OverflowChecks, Panic, RunError as LadderRunError};
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::procs::{Act, ProcId, Scripted, SimChild};
        use crate::run_ids::{Checked, NotRunnable, Runnable};
        use crate::run_parent::{Gate, Start, builder_for};
        use crate::store::plain_place::{Facts, config, open};

        const M_CACHED: u128 = 0x8101;
        const M_UNCACHED: u128 = 0x8102;
        const FACT: [u8; 32] = [0xee; 32];
        const DIGEST: [u8; 32] = [0xff; 32];

        fn name_of(item: u128) -> [u8; 20] {
            let mut n = [0u8; 20];
            n[..16].copy_from_slice(&item.to_le_bytes());
            n
        }
        fn sym_of(item: u128) -> [u8; 32] {
            blaze_ladder::symbols::fn_symbol_of_name(&name_of(item)).0
        }

        struct WarmForm;
        impl Form for WarmForm {
            fn declared(&self, _entry: &[u8], _out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
                Ok(())
            }
        }
        static WARM_FORM: WarmForm = WarmForm;

        struct WarmStart;
        impl Start for WarmStart {
            fn head(&self) -> StartHead {
                StartHead {
                    line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(sym_of(M_CACHED)) },
                    personality: None,
                }
            }
            fn root_count(&self) -> usize {
                2
            }
            fn root_row(&self, i: usize) -> (ItemKey, &[u8]) {
                static N0: [u8; 20] = [0x01, 0x81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
                static N1: [u8; 20] = [0x02, 0x81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
                if i == 0 { (ItemKey(M_CACHED), &N0) } else { (ItemKey(M_UNCACHED), &N1) }
            }
            fn maker_entry(&self) -> Option<ItemKey> {
                Some(ItemKey(M_CACHED))
            }
            fn special(
                &self,
                _: &CodeSymbol,
                _: &Builder,
                _: &mut dyn CodeStore,
                _: Alloc<'_>,
            ) -> Result<Option<SpecialMade>, ParentError> {
                Ok(None)
            }
        }

        struct WarmIds {
            reads: [Read; 1],
        }
        impl BodyIds for WarmIds {
            fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
                Some(BodyId { key: ContentId([item.0 as u8; 32]), reads: &self.reads })
            }
            fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
                (*fact == FACT).then_some(DIGEST)
            }
            fn crate_fact(&self, _: ItemKey) -> Option<Read> {
                Some(self.reads[0])
            }
        }
        impl Gate for WarmIds {
            fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
                Checked::Clean.runs(item)
            }
        }
        struct WarmMaker;
        impl Make for WarmMaker {
            type Error = LadderRunError;
            type Grant = crate::code_pool::PoolGrant<Runnable>;
            fn make(&mut self, _: &Self::Grant, _: ItemKey, _: &[u8], _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("warm proactive PGO DST must not compile on main thread")
            }
            fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("warm proactive PGO DST must not compile statics on main thread")
            }
            fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                panic!("warm proactive PGO DST must not compile TLS on main thread")
            }
            fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, LadderRunError> {
                Ok(None)
            }
        }

        struct CountingFront {
            starts: core::cell::Cell<usize>,
        }
        impl Publication for CountingFront {
            fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
                Ok(false)
            }
        }
        impl Front for CountingFront {
            type Start = WarmStart;
            type Ids = WarmIds;
            type Maker = WarmMaker;
            fn start(&mut self) -> Result<WarmStart, ParentError> {
                self.starts.set(self.starts.get() + 1);
                Ok(WarmStart)
            }
            fn ids(&mut self) -> Result<WarmIds, ParentError> {
                Ok(WarmIds { reads: [Read { fact: FACT, digest: DIGEST }] })
            }
            fn maker(&mut self, _: &WarmStart, _: &WarmIds) -> Result<WarmMaker, ParentError> {
                Ok(WarmMaker)
            }
            fn form(&self) -> &dyn Form {
                &WARM_FORM
            }
            fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
                Ok(entry)
            }
            fn statics_named(&self, _: &[u8], _: &mut AVec<'_, WireSymbol>) -> Result<(), EntryError> {
                Ok(())
            }
            fn each_vtable(
                &self,
                _: [u8; 32],
                _: &[u8],
                _: &mut dyn FnMut(WireSymbol, &[u8]) -> Result<(), ParentError>,
            ) -> Result<(), ParentError> {
                Ok(())
            }
        }

        struct WarmPool<'a, 't> {
            machine: ExportLtoMachine,
            tier_local: blaze_mem::ArenaLocal<'t>,
            leaf_blzlir: &'t [u8],
            in_flight_tier_ups: AVec<'a, (TierUpWorkerId, TierUpDispatch<'t>)>,
            cached_dispatches: usize,
            lower_dispatches: usize,
        }
        impl<'r, 'a, 'm, 't, StoreD: Driver> TieredPool<'r, 'a, 'm, 't, CountingFront, StoreD>
            for WarmPool<'a, 't>
        {
            fn serve_procs(&mut self) -> Result<(), LoopError> {
                Ok(())
            }
            fn dispatch_compile(
                &mut self,
                _: JitWorkerId,
                _: run_parent::PooledJob,
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, CountingFront, StoreD>, Chosen<'r, 'a>>,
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
                _: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, CountingFront, StoreD>, Chosen<'r, 'a>>,
            ) -> Result<bool, LoopError> {
                match &job {
                    TierUpDispatch::FromCachedLir { .. } => self.cached_dispatches += 1,
                    TierUpDispatch::LowerAndOptimize { .. } => self.lower_dispatches += 1,
                }
                self.in_flight_tier_ups.push((worker, job));
                Ok(true)
            }
            fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> {
                if self.in_flight_tier_ups.is_empty() {
                    return None;
                }
                let (worker, dispatch) = self.in_flight_tier_ups.remove_swap(0);
                Some(match dispatch {
                    TierUpDispatch::FromCachedLir { slot, symbol, base_key, blzlir_bytes } => {
                        let mut wf = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
                        let compiled = compile_blzlir_to_opt_in(
                            blzlir_bytes,
                            self.machine,
                            &mut wf,
                            &self.tier_local,
                        );
                        TierUpOutcome {
                            worker,
                            slot,
                            symbol,
                            base_key,
                            compiled,
                            built_lir: None,
                            inlined_callees: &[],
                            cancelled: false,
                        }
                    }
                    TierUpDispatch::LowerAndOptimize { slot, job } => {
                        let mut wf = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
                        let compiled = compile_blzlir_to_opt_in(
                            self.leaf_blzlir,
                            self.machine,
                            &mut wf,
                            &self.tier_local,
                        );
                        TierUpOutcome {
                            worker,
                            slot,
                            symbol: job.symbol,
                            base_key: job.base_key,
                            compiled,
                            built_lir: None,
                            inlined_callees: &[],
                            cancelled: false,
                        }
                    }
                })
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let producer = Producers::for_tests(b"warm-proactive-cold-front").get::<CodeBuilder>();
        let producer_bytes = LtoProducerId::from_parts(producer.id().0, b"test-driver", b"0.0.0-test");
        let builder = match builder_for("2024", OverflowChecks::Off, Panic::Abort, producer, isa) {
            Ok(b) => b,
            Err(e) => panic!("builder: {e:?}"),
        };
        let leaf_encoded = test_leaf_blzlir(alloc);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let leaf_blzlir: &[u8] = tier_arena.local().alloc_slice_copy(leaf_encoded.as_slice());

        let io = Io::simulated(SimWorld::new(920, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root_dir = fs.root();
        let sim = Sim::new(921, Faults::default());
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 42 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = match open(sim, cfg, alloc) {
            Ok(l) => l,
            Err(e) => panic!("open store: {e:?}"),
        };
        let mut code_store = MemoryStore::new_in(alloc);
        let front = TierUpFront::new(
            CountingFront { starts: core::cell::Cell::new(0) },
            &lent,
            isa,
            machine,
            producer_bytes,
            alloc,
        );
        let folder = Chosen::of(Delivery::Files, RecordsDir { cx: &cx, dir: &root_dir }, alloc);
        let mut lazy = Lazy::new(&cx, front, folder, &mut code_store, builder, alloc);
        lazy.make_by(run_parent::Codes::Pooled);

        // Pre-place BOTH hot PGO symbols, but seed `BLZLIR03` ONLY for `M_CACHED`.
        let cached_sym = sym_of(M_CACHED);
        let uncached_sym = sym_of(M_UNCACHED);
        let cached_base = [0x51u8; 32];
        let uncached_base = [0x52u8; 32];
        let mut needs = Needs::new(alloc);
        let mut boot_out = wire_out(alloc);
        let cert = start_list::Certificate::for_tests([0x77; 32]);
        let mut sl_bytes: AVec<'_, u8> = Vec::new_in(alloc);
        start_list::encode_lines(
            &cert,
            StartHead {
                line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(cached_sym) },
                personality: None,
            },
            &[
                start_list::Line::Code(start_list::Row {
                    symbol: WireSymbol(cached_sym),
                    key: CodeKey(ContentId(cached_base)),
                    record: RecordId(blaze_blake3::hash(&M_CACHED.to_le_bytes())),
                }),
                start_list::Line::Code(start_list::Row {
                    symbol: WireSymbol(uncached_sym),
                    key: CodeKey(ContentId(uncached_base)),
                    record: RecordId(blaze_blake3::hash(&M_UNCACHED.to_le_bytes())),
                }),
            ],
            &mut sl_bytes,
        )
        .expect("encode start list");
        let start_list::Held::Today(today_rows) =
            start_list::read(sl_bytes.as_slice(), alloc).expect("read").under(&cert)
        else {
            panic!("expected Today");
        };
        let mut groups = Vec::new_in(alloc);
        groups.extend(today_rows.groups());
        if let Err(err) = needs.place_ahead(groups.as_slice(), &mut boot_out) {
            panic!("place_ahead: {err:?}");
        }
        let lir_key = blaze_blake3::hash(leaf_blzlir);
        lazy.image_sources().0.persist_blzlir_bytes(
            CodeSymbol(cached_sym),
            cached_base,
            lir_key,
            leaf_blzlir,
        );

        let ms = Duration::from_millis;
        let bounds = Bounds {
            tick: ms(20),
            write: run_parent::WRITE_BOUND,
            until: Deadline::at(Duration::from_secs(30)),
            grace: Duration::from_secs(2),
        };
        let mut inbox = Vec::new_in(alloc);
        let mut out = wire_out(alloc);
        let mut signals = Scripted::new(&[]);
        let mut startup_spec = Vec::new_in(alloc);
        let mut opt_cas_keys = Vec::new_in(alloc);
        let mut blzlir_cas_keys = Vec::new_in(alloc);
        let mut pool = WarmPool {
            machine,
            tier_local: tier_arena.local(),
            leaf_blzlir,
            in_flight_tier_ups: Vec::new_in(alloc),
            cached_dispatches: 0,
            lower_dispatches: 0,
        };

        // Phase 1: short `--version`-like run exits after `M_CACHED`'s proactive `FromCachedLir`
        // without calling `M_UNCACHED` — front end MUST stay 100% cold!
        let short_acts = [Act::Await { answers: 1 }, Act::Exit { after: ms(1), status: 0 }];
        let mut short_child = SimChild::new(&short_acts, 1, ProcId(301));
        let (promoted_cached, promoted_uncached, uncached_no_tierup, still_cold) = with_brand(|brand| {
            let brand_alloc = BrandedAlloc::new(alloc, brand);
            let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                t.drop_with(&brand_alloc);
            });
            tier_table.set_pgo_weight(&brand_alloc, cached_sym, crate::pgo_store::JIT_HOT_BODY_WEIGHT);
            tier_table.set_pgo_weight(&brand_alloc, uncached_sym, crate::pgo_store::JIT_HOT_BODY_WEIGHT);
            let ran = match drive_tiered(
                &mut short_child,
                &mut needs,
                &mut lazy,
                &[],
                &bounds,
                &mut signals,
                &mut inbox,
                &mut out,
                &lent,
                isa,
                machine,
                JitConfig::new(2, 2, DEMAND_BOUND),
                &mut pool,
                &mut crate::split_pane_driver::NoopJitDock,
                shared,
                &mut startup_spec,
                &mut tier_table,
                &brand_alloc,
                &mut opt_cas_keys,
                &mut blzlir_cas_keys,
                alloc,
            ) {
                Ok(ran) => ran,
                Err(err) => panic!("warm proactive run: {err:?}"),
            };
            assert_eq!(ran.status, 0);
            (
                tier_table.promoted_of(&cached_sym).is_some(),
                tier_table.promoted_of(&uncached_sym).is_some(),
                tier_table.is_newly_no_tierup(&uncached_sym),
                lazy.is_cold(),
            )
        });
        assert!(still_cold, "startup proactive PGO MUST keep warm run front end 100% cold");
        assert!(promoted_cached, "BLZLIR03-cached hot symbol must still proactively promote");
        assert!(!promoted_uncached, "uncached hot symbol must not trigger startup LowerAndOptimize");
        assert!(!uncached_no_tierup, "skipped startup proactive symbol must NOT be poisoned as no_tierup");
        assert_eq!(pool.cached_dispatches, 1);
        assert_eq!(pool.lower_dispatches, 0);

        // Phase 2: a real run that actually calls `M_UNCACHED` hotly sends `TierUpUp::Request`,
        // which MUST use `AllowFrontendLower` and promote `M_UNCACHED` via `LowerAndOptimize`.
        let (uncached_slot, _) = needs.symbol_slot_key(&uncached_sym).expect("slot");
        let mut req_frame: AVec<'_, u8> = Vec::new_in(alloc);
        TierUpUp::Request(blaze_launch::wire::tier_up::TierUpRequest {
            slot: uncached_slot,
            symbol: WireSymbol(uncached_sym),
        })
        .encode(1, &mut req_frame)
        .expect("encode TierUpUp::Request");
        let hot_acts = [
            Act::Send { after: ms(1), message: req_frame.as_slice() },
            Act::Await { answers: 1 },
            Act::Exit { after: ms(1), status: 0 },
        ];
        let mut hot_child = SimChild::new(&hot_acts, 2, ProcId(302));
        let promoted_after_req = with_brand(|brand| {
            let brand_alloc = BrandedAlloc::new(alloc, brand);
            let mut tier_table = LinearGuard::new(SymbolTierTable::new(), |t: SymbolTierTable<'_, '_>| {
                t.drop_with(&brand_alloc);
            });
            let ran = match drive_tiered(
                &mut hot_child,
                &mut needs,
                &mut lazy,
                &[],
                &bounds,
                &mut signals,
                &mut inbox,
                &mut out,
                &lent,
                isa,
                machine,
                JitConfig::new(2, 2, DEMAND_BOUND),
                &mut pool,
                &mut crate::split_pane_driver::NoopJitDock,
                shared,
                &mut startup_spec,
                &mut tier_table,
                &brand_alloc,
                &mut opt_cas_keys,
                &mut blzlir_cas_keys,
                alloc,
            ) {
                Ok(ran) => ran,
                Err(err) => panic!("runtime TierUpUp::Request run: {err:?}"),
            };
            assert_eq!(ran.status, 0);
            tier_table.promoted_of(&uncached_sym).is_some()
        });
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
    fn mapped_image_checks_entry_geometry_and_prefix_before_reuse() {
        use blaze_cas::plain::Settings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ladder::run::special::{EntryLine, StartHead};
        use crate::boot_image::{Geometry, GroupInput, ImageKey, build_image, save_cas};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let cfg = config(FileName::new("store").expect("dir"), &Settings::default(), Facts { boot: Some(1), nonce: 9 }, alloc);
        let Ok(lent) = open(Sim::new(2042, Faults::default()), cfg, alloc) else { panic!("open store") };
        let symbol = [1; 32];
        let head = StartHead { line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(symbol) }, personality: None };
        let geom = Geometry::for_page_size(4096).expect("geometry");
        let code = fleet_test_code_record(alloc);
        let group = GroupInput {
            symbol,
            record_id: blaze_blake3::hash(&code),
            code_bytes: &code,
            values: &[],
            datums: &[],
            names_tls_desc: false,
            slot_flags: 0,
        };
        let mut bytes = Vec::new_in(alloc);
        build_image(head, &[group], geom, false, alloc, &mut bytes).expect("build image");
        let keys = save_cas(&lent, ImageKey(ContentId([2; 32])), &bytes).expect("save image");
        let extent = (keys, blaze_core::Mapping::copy(&bytes));
        let (_, view) = mapped_image(Some(&extent), symbol, geom, false).expect("valid image").expect("hit");
        assert_eq!(view.raw().as_ptr(), extent.1.bytes().as_ptr());
        let other = Geometry::for_page_size(16_384).expect("geometry");
        for (entry, geometry, prefix) in [([3; 32], geom, false), (symbol, other, false), (symbol, geom, true)] {
            match mapped_image(Some(&extent), entry, geometry, prefix) {
                Err(OwnError::BootImage(crate::boot_image::BootImageError::BadSection { .. })) => {}
                Err(other) => panic!("unexpected image mismatch: {other:?}"),
                Ok(_) => panic!("accepted incompatible launch descriptor"),
            }
        }
    }

    #[test]
    fn previous_descriptor_hint_is_scoped_and_never_repoints_a_list() {
        use blaze_cas::plain::Settings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let cfg = config(FileName::new("store").expect("dir"), &Settings::default(), Facts { boot: Some(1), nonce: 9 }, alloc);
        let Ok(lent) = open(Sim::new(2041, Faults::default()), cfg, alloc) else { panic!("open store") };
        let shape = ContentId([1; 32]);
        let producer = ContentId([2; 32]);
        let ptr = LaunchHint::pointer(shape, &[3; 32], producer);
        let a = LaunchHint { name: start_list::ListName::of(&ContentId([4; 32])), verified: ContentId([5; 32]) };
        let b = LaunchHint { name: start_list::ListName::of(&ContentId([6; 32])), verified: ContentId([7; 32]) };
        for hint in [a, b] {
            start_list::write(&lent, &hint.name, None, &hint.name.id().0).expect("write descriptor");
            hint.save(&lent, ptr).expect("write hint");
            assert_eq!(LaunchHint::load(&lent, ptr).expect("read hint"), Some(hint));
        }
        for hint in [a, b] {
            assert_eq!(start_list::held(&lent, &hint.name).expect("read descriptor"), Some(hint.name.id().0.as_slice()));
        }
        for other in [
            LaunchHint::pointer(ContentId([8; 32]), &[3; 32], producer),
            LaunchHint::pointer(shape, &[8; 32], producer),
            LaunchHint::pointer(shape, &[3; 32], ContentId([8; 32])),
        ] {
            assert_eq!(LaunchHint::load(&lent, other).expect("read unrelated hint"), None);
        }
    }

    #[test]
    fn warm_launch_plan_skips_sota_rescan_when_sota_slot_count_is_zero_and_rescans_on_epoch_bump() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(2040, Faults::default());
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 9 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let Ok(lent) = open(sim, cfg, alloc) else {
            panic!("open store");
        };

        let shape = blaze_ids::ContentId::of("warm zero sota test shape", b"hello-world");
        let name = crate::start_list::ListName::of(&shape);
        let mut rows = [
            super::WarmSlotIndex::row([2; 32], 9, [3; 32]),
            super::WarmSlotIndex::row([1; 32], 4, [8; 32]),
        ];
        let Ok(keys) = super::persist_slot_index(&lent, name, &mut rows) else {
            panic!("persist slot index");
        };
        assert_eq!(super::slot_index_keys(&lent, name).expect("read slot index keys"), Some(keys));
        let Ok(Some(index)) = super::slot_index(&lent, name) else {
            panic!("persisted slot index missing");
        };
        assert_eq!(index.lookup(&[1; 32]), Some((4, [8; 32])));
        assert_eq!(index.lookup(&[2; 32]), Some((9, [3; 32])));
        assert!(index.lookup(&[0; 32]).is_none());
        let img_key = crate::boot_image::ImageKey(blaze_ids::ContentId::of("warm zero sota img", b"img"));
        let abi = [0x11u8; 32];
        let pgo = [0x22u8; 32];
        let closed_digest = [0x33u8; 32];

        // Initial epoch is 1. Before `WarmLaunchMeta` is stored, rescan is required once.
        let epoch1 = super::load_sota_scan_epoch(&lent, Some(shape)).expect("initial epoch");
        assert_eq!(epoch1.0, 1);
        let id1 = blaze_run::warm_reuse::WarmImageIdentity {
            target_abi_digest: abi,
            pgo_digest: pgo,
            sota_tier_epoch: epoch1.0,
        };

        super::with_brand(|brand| {
            let branded = super::BrandedAlloc::new(alloc, brand);
            let rows = [index.baseline([1; 32]).expect("first"), index.baseline([2; 32]).expect("second")];
            let prev = Some(super::PrevWarmImage { identity: id1, slots: &rows });
            let mut probes = super::Vec::new_in(alloc);
            assert!(!super::plan_opt_probes(prev, super::CertMatch::Today, &mut probes, id1, &branded).expect("direct"));
            for row in rows {
                probes.push(super::CurrentSlotSpec {
                    symbol_digest: row.symbol_digest,
                    code_key: row.code_key,
                    desired_tier: super::PlacedTier::Fast,
                });
            }
            probes[1].code_key = [4; 32];
            probes.push(super::CurrentSlotSpec {
                symbol_digest: [3; 32], code_key: [5; 32], desired_tier: super::PlacedTier::Sota,
            });
            assert!(super::plan_opt_probes(prev, super::CertMatch::Other, &mut probes, id1, &branded).expect("patch"));
            assert_eq!(probes.len(), 2);
            assert_eq!(probes[0].symbol_digest, [2; 32]);
            assert_eq!(probes[1].symbol_digest, [3; 32]);
        });

        let record = super::CasKey(blaze_ids::ContentId([0x77; 32]));
        let decide = |id| super::decide_today_warm_launch(
            super::load_warm_launch_meta(&lent, img_key).map(|(meta, _)| meta), img_key, record, id,
        );
        {
            let before_meta = decide(id1);
            assert!(before_meta == super::CheckpointDelta::Cold);

            // Persist `WarmLaunchMeta` for a `BZEX01` slab with 0 SOTA slots (`sota_slot_count == 0`).
            let saved = super::save_warm_launch_meta(
                &lent,
                img_key,
                super::WarmLaunchMeta { manifest: img_key.0.0, image: record.0.0, identity: id1, closed_crates_digest: closed_digest },
            );
            assert!(saved.is_some());
            assert!(super::load_warm_launch_meta(&lent, img_key).map(|(_, keys)| keys) == saved);

            // Unchanged rerun with `sota_slot_count == 0` MUST hit `DirectMmap` with zero rescan!
            let warm_hit = decide(id1);
            assert!(warm_hit == super::CheckpointDelta::Unchanged);

            // Bumping `SotaScanEpoch` (after a run promotes new SOTA records) invalidates DirectMmap
            // once so the next run picks up newly promoted SOTA slots.
            let epoch2 = epoch1.next().expect("advance epoch");
            super::save_sota_scan_epoch(&lent, shape, epoch2).expect("save epoch");
            assert_eq!(super::load_sota_scan_epoch(&lent, Some(shape)).expect("reload epoch").0, 2);
            let id2 = blaze_run::warm_reuse::WarmImageIdentity {
                target_abi_digest: abi,
                pgo_digest: pgo,
                sota_tier_epoch: epoch2.0,
            };
            let after_bump = decide(id2);
            assert!(after_bump == super::CheckpointDelta::TierPolicy);

            // Once `WarmLaunchMeta` is refreshed at epoch 2, unchanged reruns hit `DirectMmap` again.
            assert!(
                super::save_warm_launch_meta(
                    &lent,
                    img_key,
                    super::WarmLaunchMeta { manifest: img_key.0.0, image: record.0.0, identity: id2, closed_crates_digest: closed_digest },
                )
                .is_some()
            );
            let refreshed = decide(id2);
            assert!(refreshed == super::CheckpointDelta::Unchanged);
            assert!(super::decide_today_warm_launch(
                super::load_warm_launch_meta(&lent, img_key).map(|(meta, _)| meta), img_key,
                super::CasKey(blaze_ids::ContentId([0x78; 32])), id2,
            ) == super::CheckpointDelta::Slots);
        }
    }

    #[test]
    fn partition_tiered_workers_reserves_upfront_budget_without_shrinking_compile_workers() {
        for cores in [1usize, 2, 3, 4, 8, 12, 16, 18, 32] {
            let base = JitConfig::for_cores(cores, crate::code_pool::MAX_WORKERS, DEMAND_BOUND);
            let scope_workers = u32::try_from(cores).expect("small");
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
