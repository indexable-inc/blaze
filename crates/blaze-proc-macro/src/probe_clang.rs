//! Compiler probe answerer + content-addressed probe cache (`c-probe/<64-hex>`), implementing
//! [`blaze_build_script::c_tasks_probe::ProbeAnswerer`] (rule 78, D174/D177).
//!
//! - On Linux hosts with a pinned `clang-23` shelf (`tools/pins/clang.json`), [`open_command_c_probes`]
//!   opens [`HermeticClangProbe`]: every probe miss executes the kernel-sealed `MFD_EXEC`
//!   `clang-23` snapshot (`F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE`) via
//!   `execveat(..., AT_EMPTY_PATH)` inside `bstd::procs::hermetic::Hermetic` at `Level::Inputs`
//!   (Landlock + seccomp) with `-fintegrated-cc1 --no-default-config`, live pre/post-exec ELF
//!   runtime closure validation, and only the probe's own `OUT_DIR` inputs staged in a fresh
//!   task folder.
//! - On non-Linux hosts (e.g. macOS, where XNU lacks descriptor-bound `execveat` / sealed `memfd`),
//!   `spawn_route::ScriptSandbox::spawn_probe` preserves the existing `tools/pins/answers/clang.json`
//!   pinned-table route untouched, and [`open_command_c_probes`] returns
//!   [`CProbeSetting::Unavailable`].
//! - If a Linux host has no clang pin in `tools/pins/clang.json`, [`open_command_c_probes`] returns a
//!   named refusal retained as [`CProbeSetting::Unavailable`] so unrelated build scripts still
//!   run, while any script issuing a C compiler probe fails explicitly naming what is missing.
//! - Every resolved probe's canonical answer is cached in [`CProbeStore`] (`DirStore` under
//!   `c-probe/<64-hex>` or [`MemCProbeStore`] in tests), and [`c_probe_reply_now`] revalidates
//!   `cc-probe\n<answerer>\n<clang>\n<sdk>\n<key>` against BOTH the active `(answerer_id,
//!   clang_sha256, sdk_digest)` and the cached canonical answer without hashing any table into
//!   every script's base key.

#![blaze::host_glue]

use core::fmt;
#[cfg(target_os = "linux")]
use core::num::NonZeroUsize;
#[cfg(any(target_os = "linux", test))]
use core::sync::atomic::{AtomicU64, Ordering};
#[cfg(any(target_os = "linux", test))]
use core::time::Duration;
#[cfg(any(target_os = "linux", test))]
use std::process;
use std::path::Path;
#[cfg(target_os = "linux")]
use std::path::PathBuf;

use crate::hook::AtomicList;
#[cfg(any(target_os = "linux", test))]
use crate::guarded::{Guarded, Scratch, format_scratch};
#[cfg(target_os = "linux")]
use crate::guarded::guard;

use blaze_build_script::c_tasks_probe::{
    self, ProbeAnswerer, ProbeKey, canonical_reply_digest, decode_answer,
};
#[cfg(target_os = "linux")]
use blaze_build_script::c_tasks_probe::{CanonicalProbe, ProbeAnswer, Segment};
#[cfg(any(target_os = "linux", test))]
use blaze_build_script::c_tasks_probe::{OUT_DIR, SDKROOT};
use blaze_build_script::facts;
use blaze_build_script::guarded::{GuardedString, GuardedVec};
#[cfg(any(target_os = "linux", test))]
use blaze_build_script::shelf_pins;
use blaze_build_script::toolchain;
#[cfg(any(target_os = "linux", test))]
use blaze_core::wait::Deadline;
use blaze_ids::ContentId;
use blaze_own::{Alloc, Arc as OwnArc, SharedAlloc};
#[cfg(any(target_os = "linux", test))]
use blaze_own::cap::{String, Vec};
#[cfg(target_os = "linux")]
use blaze_own::{Share as _, String as OwnString};
use blaze_pins::CLANG_JSON;
#[cfg(any(target_os = "linux", test))]
use blaze_roots::{Digest, Mount, Root, RootId, RootKind, Roots};
#[cfg(target_os = "linux")]
use blaze_roots::{RelPath, Seen};
#[cfg(any(target_os = "linux", test))]
use bstd::procs::hermetic::{
    Budget, Capture, ClockSpec, Fault, HermeticOpts, HermeticSpec, HermeticStreams, Level, Program, ReportSpec,
};
#[cfg(target_os = "linux")]
use bstd::procs::{
    Exit,
    hermetic::{FilesError, FilesOp, Hermetic, HermeticCapOpts, RootFiles, Stop as HermeticStop},
};

use crate::record::{DirStore, FilesError as StoreFilesError};

#[cfg(target_os = "linux")]
type SharedStr = OwnString<SharedAlloc<'static>>;

/// Strategy id for [`HermeticClangProbe`] (hashed into [`ProbeKey`] and `cc-probe` read subjects).
#[cfg(target_os = "linux")]
const HERMETIC_STRATEGY_DOMAIN: &str = "blaze-build-script c-probe shelf clang 1";

/// Domain for hashing an SDK root id into [`HermeticClangProbe::sdk_digest`].
#[cfg(target_os = "linux")]
const SDK_ROOT_DOMAIN: &str = "blaze c-probe sdk root 1";

/// Maximum captured stdout or stderr bytes for one compiler probe.
const PROBE_STREAM_SHIFT: u32 = 20;
#[cfg(target_os = "linux")]
const PROBE_MOST_STREAM: u32 = 1 << PROBE_STREAM_SHIFT;

/// Maximum `OUT_DIR` input file size classified for hermetic probe execution; larger generated
/// sources stay on the ordinary compiler route so they never trip `PROBE_MOST_STREAM`.
#[cfg(any(target_os = "linux", test))]
pub(crate) const MAX_PROBE_INPUT_BYTES: usize = 64 << 10;

/// Error prefix emitted when a probe child exceeds `PROBE_MOST_STREAM` (`Stop::Stream`), signaling
/// `spawn_probe` to route the invocation to the ordinary compiler path instead of aborting.
#[cfg(any(target_os = "linux", test))]
pub(crate) const STREAM_OVERFLOW_PREFIX: &str = "c-probe stream limit exceeded:";

/// Returns whether any `OUT_DIR` input file referenced by `args` (excluding `-o` / `--output`
/// destination paths, and normalized via `normalize_under_out_dir` so spellings like
/// `/out/./flag_check.c` match the `OUT_DIR` map key) exceeds `MAX_PROBE_INPUT_BYTES`.
#[cfg(any(target_os = "linux", test))]
pub(crate) fn has_oversized_probe_input<'a, 'b>(
    args: &[&str],
    out_dir: &str,
    input_bytes: &mut impl FnMut(&str) -> Option<&'b [u8]>,
    alloc: Alloc<'a>,
) -> bool {
    let mut skip_output = false;
    for &arg in args {
        if skip_output {
            skip_output = false;
            continue;
        }
        if matches!(arg, "-o" | "--output") {
            skip_output = true;
            continue;
        }
        if arg.starts_with("-o") || arg.starts_with("--output=") {
            continue;
        }
        let Some(rel) = c_tasks_probe::normalize_under_out_dir(arg, out_dir, alloc) else {
            continue;
        };
        if input_bytes(rel.as_str()).map_or(false, |bytes| bytes.len() > MAX_PROBE_INPUT_BYTES) {
            return true;
        }
    }
    false
}

/// Returns whether a probe answerer error indicates stream-capture overflow (`Stop::Stream`).
#[cfg(test)]
pub(crate) fn is_stream_overflow_error(msg: &str) -> bool {
    msg.starts_with(STREAM_OVERFLOW_PREFIX)
}

/// Both captured streams can double when escaping literal dollars. Reserve the
/// binary header and seal as well, so even those answers are readable on replay.
pub const MAX_RECORD_BYTES: u64 = 4 * (1 << PROBE_STREAM_SHIFT) + 4096;

/// Per-probe wall and CPU deadline (rule 18).
#[cfg(target_os = "linux")]
const PROBE_DEADLINE: Duration = Duration::from_secs(30);

/// Virtual address-space cap for `clang-23` under `RLIMIT_AS` (342 MB binary + shared libs + LLVM).
#[cfg(target_os = "linux")]
const PROBE_MEMORY_BYTES: u64 = 8 << 30;

/// Monotonic sequence counter for per-probe isolated task folders.
#[cfg(any(target_os = "linux", test))]
static PROBE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Persistent content-addressed store of encoded `c_tasks_probe` records (`bzcp` v1).
pub trait CProbeStore: Send + Sync {
    fn get<'a>(&self, key: &ProbeKey, alloc: Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, CProbeStoreError>;
    fn put(&self, key: &ProbeKey, bytes: &[u8]) -> Result<(), CProbeStoreError>;
}

/// Why a [`CProbeStore`] operation failed.
#[derive(Debug)]
pub enum CProbeStoreError {
    Files(StoreFilesError),
    Twice(ProbeKey),
}

impl fmt::Display for CProbeStoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CProbeStoreError::Files(error) => write!(f, "the c-probe records: {error}"),
            CProbeStoreError::Twice(key) => {
                let prefix = key.0.0.get(..8).unwrap_or(&[]);
                write!(f, "another answer is already held under c-probe {prefix:02x?} (rule 21)")
            }
        }
    }
}

impl CProbeStore for DirStore {
    fn get<'a>(&self, key: &ProbeKey, alloc: Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, CProbeStoreError> {
        self.get_c_probe(&key.0, alloc).map_err(CProbeStoreError::Files)
    }

    fn put(&self, key: &ProbeKey, bytes: &[u8]) -> Result<(), CProbeStoreError> {
        self.put_c_probe(&key.0, bytes).map_err(CProbeStoreError::Files)
    }
}

/// In-memory [`CProbeStore`] for tests and isolated runs.
pub struct MemCProbeStore {
    rows: AtomicList<(ProbeKey, OwnArc<[u8], SharedAlloc<'static>>)>,
    /// Where each stored answer's bytes are copied: the caller's (a test's root).
    alloc: SharedAlloc<'static>,
}

impl MemCProbeStore {
    /// An empty store whose rows and answers live in `alloc`.
    pub fn new_in(alloc: SharedAlloc<'static>) -> Self {
        Self { rows: AtomicList::new(alloc), alloc }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Replaces the stored answer for `key` (test helper for rule 23 selective-invalidation proofs).
    #[cfg(test)]
    pub fn overwrite(&self, key: ProbeKey, bytes: &[u8]) {
        let owned = OwnArc::from_slice_in(bytes, self.alloc);
        let is_new = self.rows.find(|(have, _)| *have == key).is_none();
        self.rows.prepend((key, owned), is_new);
    }
}

impl CProbeStore for MemCProbeStore {
    fn get<'a>(&self, key: &ProbeKey, alloc: Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, CProbeStoreError> {
        Ok(self.rows.find(|(have, _)| have == key).map(|(_, bytes)| GuardedVec::from_slice_in(bytes, alloc)))
    }

    fn put(&self, key: &ProbeKey, bytes: &[u8]) -> Result<(), CProbeStoreError> {
        let owned = OwnArc::from_slice_in(bytes, self.alloc);
        self.rows.try_insert_with((*key, owned), |(have, held), (_, candidate)| {
            if have == key {
                Some(if held.as_ref() == candidate.as_ref() {
                    Ok(())
                } else {
                    Err(CProbeStoreError::Twice(*key))
                })
            } else {
                None
            }
        })
    }
}

/// Adapter bridging [`CProbeStore`] to [`c_tasks_probe::ProbeCache`].
#[cfg(any(target_os = "linux", test))]
pub(crate) struct CacheAdapter<'s>(pub(crate) &'s dyn CProbeStore);

#[cfg(any(target_os = "linux", test))]
impl<'a> c_tasks_probe::ProbeCache<'a> for CacheAdapter<'_> {
    type Bytes = GuardedVec<'a, u8>;

    fn get(&self, key: &ProbeKey, alloc: Alloc<'a>) -> Result<Option<Self::Bytes>, GuardedString<'a>> {
        self.0.get(key, alloc).map_err(|e| own_fmt(format_args!("{e}"), alloc))
    }

    fn put(&self, key: &ProbeKey, bytes: &[u8], alloc: Alloc<'a>) -> Result<(), GuardedString<'a>> {
        if u64::try_from(bytes.len()).map_or(true, |n| n > MAX_RECORD_BYTES - 32) {
            return Err(GuardedString::from_str_in("encoded c-probe answer exceeds sealed record limit", alloc));
        }
        self.0.put(key, bytes).map_err(|e| own_fmt(format_args!("{e}"), alloc))
    }
}

/// Shared C compiler probe configuration carried on `Script` and `script_unit::Setting`.
#[derive(Clone)]
pub struct CScriptProbes {
    pub answerer: OwnArc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>>,
    /// Optional cancellation-aware Linux hermetic probe handle backing [`Self::answerer_id_in_cx`]
    /// so live runtime-closure scans respect caller cancellation and deadlines.
    #[cfg(target_os = "linux")]
    pub hermetic: Option<OwnArc<HermeticClangProbe, SharedAlloc<'static>>>,
    pub records: OwnArc<dyn CProbeStore, SharedAlloc<'static>>,
    /// Configured host SDK directory (`""` when no SDK is active), verified against child
    /// `SDKROOT` overrides before canonicalizing a probe (rule 21).
    pub sdk_dir: OwnArc<str, SharedAlloc<'static>>,
    /// SDK / sysroot identity hashed into every [`ProbeKey`] (`""` on Linux with no sysroot).
    pub sdk_id: OwnArc<str, SharedAlloc<'static>>,
    /// Digest of `sdk_id` (`facts::sdk_id_digest`) verified in `cc-probe` read revalidation.
    pub sdk_digest: [u8; 32],
    /// Host pinned clang archive SHA-256 (verified in `cc-probe` read revalidation).
    pub clang_sha256: [u8; 32],
}

impl CScriptProbes {
    /// Computes the live answerer identity bounded by the caller's `cx` cancellation and deadline
    /// rather than spawning a fresh root context (rule 18).
    pub fn answerer_id_in_cx<'a>(
        &self,
        cx: &bstd::cx::Cx,
        alloc: Alloc<'a>,
    ) -> Result<ContentId, GuardedString<'a>> {
        cx.check().map_err(|stopped| match stopped {
            bstd::Stopped::Cancelled { .. } => GuardedString::from_str_in("c-probe answerer identity cancelled", alloc),
            bstd::Stopped::Deadline { .. } => GuardedString::from_str_in("c-probe answerer identity deadline exhausted", alloc),
            other @ (bstd::Stopped::OutOfMemory { .. } | bstd::Stopped::Stalled { .. }) => own_fmt(format_args!("c-probe answerer identity stopped: {other}"), alloc),
        })?;
        #[cfg(target_os = "linux")]
        if let Some(hermetic) = &self.hermetic {
            return hermetic.live_strategy_id(cx, alloc);
        }
        self.answerer.id(alloc)
    }

    /// Returns a view of this probe runner bound to the caller `cx`'s cancellation lineage and
    /// deadline so C compiler probes executed by a build script stop immediately on cancellation
    /// or an earlier caller deadline rather than draining an independent 30-second probe budget.
    pub fn with_cx(&self, cx: &bstd::cx::Cx) -> Self {
        let shared = *OwnArc::allocator(&self.answerer);
        let bound = cx.bound();
        #[cfg(target_os = "linux")]
        let answerer: OwnArc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>> = match &self.hermetic {
            Some(hermetic) => OwnArc::new_in(BoundHermetic { inner: hermetic.share(), bound }, shared),
            None => OwnArc::new_in(BoundAnswerer { inner: blaze_own::Share::share(&self.answerer), bound }, shared),
        };
        #[cfg(not(target_os = "linux"))]
        let answerer: OwnArc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>> =
            OwnArc::new_in(BoundAnswerer { inner: blaze_own::Share::share(&self.answerer), bound }, shared);
        Self {
            answerer,
            #[cfg(target_os = "linux")]
            hermetic: self.hermetic.as_ref().map(blaze_own::Share::share),
            records: blaze_own::Share::share(&self.records),
            sdk_dir: blaze_own::Share::share(&self.sdk_dir),
            sdk_id: blaze_own::Share::share(&self.sdk_id),
            sdk_digest: self.sdk_digest,
            clang_sha256: self.clang_sha256,
        }
    }
}

struct BoundAnswerer {
    inner: OwnArc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>>,
    bound: bstd::cx::CxBound,
}

impl ProbeAnswerer for BoundAnswerer {
    fn id<'a>(&self, alloc: Alloc<'a>) -> Result<ContentId, GuardedString<'a>> {
        match self.bound.check() {
            Ok(()) => self.inner.id(alloc),
            Err(bstd::Stopped::Cancelled { .. }) => Err(GuardedString::from_str_in("c-probe answerer identity cancelled", alloc)),
            Err(bstd::Stopped::Deadline { .. }) => Err(GuardedString::from_str_in("c-probe answerer identity deadline exhausted", alloc)),
            Err(other @ (bstd::Stopped::OutOfMemory { .. } | bstd::Stopped::Stalled { .. })) => Err(own_fmt(format_args!("c-probe answerer identity stopped: {other}"), alloc)),
        }
    }

    fn answer<'a, 'b>(
        &self,
        probe: &c_tasks_probe::CanonicalProbe<'_, '_>,
        input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
        alloc: Alloc<'a>,
    ) -> Result<c_tasks_probe::ProbeAnswer<'a>, GuardedString<'a>> {
        match self.bound.check() {
            Ok(()) => self.inner.answer(probe, input_bytes, alloc),
            Err(bstd::Stopped::Cancelled { .. }) => Err(GuardedString::from_str_in("c-probe cancelled", alloc)),
            Err(bstd::Stopped::Deadline { .. }) => Err(GuardedString::from_str_in("c-probe deadline exhausted", alloc)),
            Err(other @ (bstd::Stopped::OutOfMemory { .. } | bstd::Stopped::Stalled { .. })) => Err(own_fmt(format_args!("c-probe stopped: {other}"), alloc)),
        }
    }
}

#[cfg(target_os = "linux")]
struct BoundHermetic {
    inner: OwnArc<HermeticClangProbe, SharedAlloc<'static>>,
    bound: bstd::cx::CxBound,
}

#[cfg(target_os = "linux")]
impl ProbeAnswerer for BoundHermetic {
    fn id<'a>(&self, alloc: Alloc<'a>) -> Result<ContentId, GuardedString<'a>> {
        let cx = self
            .bound
            .child_on(self.inner.elf_record_io(), self.inner.deadline, bstd::mem::TASK_FRAME)
            .map_err(|stopped| match stopped {
                bstd::Stopped::Cancelled { .. } => GuardedString::from_str_in("c-probe answerer identity cancelled", alloc),
                bstd::Stopped::Deadline { .. } => GuardedString::from_str_in("c-probe answerer identity deadline exhausted", alloc),
                other @ (bstd::Stopped::OutOfMemory { .. } | bstd::Stopped::Stalled { .. }) => own_fmt(format_args!("c-probe answerer identity stopped: {other}"), alloc),
            })?;
        self.inner.live_strategy_id(&cx, alloc)
    }

    fn answer<'a, 'b>(
        &self,
        probe: &CanonicalProbe<'_, '_>,
        input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
        alloc: Alloc<'a>,
    ) -> Result<ProbeAnswer<'a>, GuardedString<'a>> {
        self.inner.answer_with_bound(Some(&self.bound), probe, input_bytes, alloc)
    }
}

#[cfg(target_os = "linux")]
struct SharedHermetic(OwnArc<HermeticClangProbe, SharedAlloc<'static>>);

#[cfg(target_os = "linux")]
impl ProbeAnswerer for SharedHermetic {
    fn id<'a>(&self, alloc: Alloc<'a>) -> Result<ContentId, GuardedString<'a>> {
        self.0.id(alloc)
    }

    fn answer<'a, 'b>(
        &self,
        probe: &CanonicalProbe<'_, '_>,
        input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
        alloc: Alloc<'a>,
    ) -> Result<ProbeAnswer<'a>, GuardedString<'a>> {
        self.0.answer(probe, input_bytes, alloc)
    }
}

impl blaze_own::Share for CScriptProbes {}

/// Command-level C probe state: either ready with a verified hermetic runner and CAS store, or
/// a retained refusal (`Unavailable`) that fails ONLY scripts that actually issue a C compiler
/// probe (never blocking unrelated build scripts on hosts without a clang pin or unpacked shelf).
#[derive(Clone)]
pub enum CProbeSetting {
    Ready(CScriptProbes),
    Unavailable(OwnArc<str, SharedAlloc<'static>>),
}

impl blaze_own::Share for CProbeSetting {}

impl CProbeSetting {
    pub fn ready(&self) -> Option<&CScriptProbes> {
        match self {
            CProbeSetting::Ready(probes) => Some(probes),
            CProbeSetting::Unavailable(_) => None,
        }
    }

    /// Returns a view of this probe setting bound to the caller `cx`'s cancellation and deadline.
    pub fn with_cx(&self, cx: &bstd::cx::Cx) -> Self {
        match self {
            CProbeSetting::Ready(probes) => CProbeSetting::Ready(probes.with_cx(cx)),
            CProbeSetting::Unavailable(why) => CProbeSetting::Unavailable(blaze_own::Share::share(why)),
        }
    }
}

/// Default strategy id for this host OS (used when no home/runtime-closure context is available
/// and by cross-platform `sweep` tests).
pub fn default_answerer_strategy_id() -> ContentId {
    #[cfg(target_os = "linux")]
    {
        HermeticClangProbe::strategy_id()
    }
    #[cfg(not(target_os = "linux"))]
    {
        let table_id = c_tasks_probe::table_id(blaze_pins::CLANG_ANSWERS_JSON.as_bytes());
        ContentId::of("blaze-build-script c-probe non-linux table 1", &table_id.0)
    }
}

/// Proof of verified `clang-23` held in [`HermeticClangProbe::verify_flight`]: keeps the
/// kernel-sealed `MFD_EXEC` [`bstd::procs::hermetic::VerifiedExec`]
/// (`F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE`) alive so Landlock and
/// `execveat(..., AT_EMPTY_PATH)` execute that exact verified snapshot with zero TOCTOU.
#[cfg(target_os = "linux")]
#[derive(Clone)]
struct VerifiedClang {
    exec: OwnArc<bstd::procs::hermetic::VerifiedExec, SharedAlloc<'static>>,
}

/// Hermetic pinned `clang-23` compiler probe runner (`bstd::procs::hermetic::Hermetic` at
/// `Level::Inputs` on Linux).
#[cfg(target_os = "linux")]
pub struct HermeticClangProbe {
    host: SharedStr,
    clang_path: SharedStr,
    shelf_dir: SharedStr,
    shelf_digest: [u8; 32],
    shelf_mode: crate::clang_shelf::ShelfMode,
    cert_file: Option<SharedStr>,
    cert_dir: Option<SharedStr>,
    heap: &'static blaze_own::Heap,
    sdk_dir: Option<SharedStr>,
    sdk_digest: Option<[u8; 32]>,
    io: bstd::io::Io,
    shelf_dir_cap: bstd::fs::Dir<bstd::fs::ReadWrite>,
    work_base_dir: bstd::fs::Dir<bstd::fs::ReadWrite>,
    elf_record_dir: Option<bstd::fs::Dir<bstd::fs::ReadWrite>>,
    work_rel: SharedStr,
    work_root: SharedStr,
    deadline: Duration,
    verify_flight: bstd::sync::Flight<(), VerifiedClang, OwnArc<str, SharedAlloc<'static>>, SharedAlloc<'static>>,
    root_reader: bstd::sync::Swap<Option<bstd::procs::hermetic::RootReader>, SharedAlloc<'static>>,
    /// The command's shared allocator, handed in at the edge: the verified binary's handle and
    /// a verification's failure text are made in it.
    shared: SharedAlloc<'static>,
}

#[cfg(target_os = "linux")]
impl HermeticClangProbe {
    /// Base strategy id of this answerer, derived directly from the complete transitive
    /// implementation source bytes of `probe_clang.rs`, `spawn_route.rs`, `record.rs`,
    /// `c_tasks_probe.rs`, and every runner/launcher/confinement source file across `blaze-std`,
    /// `blaze-core`, and `blaze-sys` (AGENTS.md rule 69).
    pub fn strategy_id() -> ContentId {
        let mut h = blaze_ids::Hasher::new(HERMETIC_STRATEGY_DOMAIN);
        h.part(include_bytes!("probe_clang.rs"))
            .part(include_bytes!("spawn_route.rs"))
            .part(include_bytes!("record.rs"))
            .id(&c_tasks_probe::implementation_id());
        for group in bstd::procs::hermetic::TRANSITIVE_CONFINEMENT_SOURCE {
            for part in *group {
                h.part(part);
            }
        }
        h.finish()
    }

    /// Strategy id bound to the selected `clang-23` shelf member (`shelf_path` + member SHA-256
    /// from `tools/pins/clang.json`) AND the host ELF runtime closure of `clang_path` under deadline
    /// `cx` (on both NixOS and standard FHS Linux hosts: resolved loader `PT_INTERP`, `nix-ld` /
    /// glibc `ld.so` or `/etc/ld.so.cache`, and transitive shared library paths and contents).
    /// Fallible: any I/O, permission, or deadline failure while reading the runtime closure is
    /// propagated loudly instead of forging a cache key (AGENTS.md rules 18, 21).
    pub fn strategy_id_for_clang<'a>(
        cx: &bstd::cx::Cx,
        host: &str,
        clang_path: &str,
        alloc: Alloc<'a>,
    ) -> Result<ContentId, GuardedString<'a>> {
        Self::strategy_id_for_clang_inner(None, None, cx, host, clang_path, alloc)
    }

    /// Same as [`Self::strategy_id_for_clang`], reusing a caller-owned
    /// [`bstd::procs::hermetic::RootReader`] and an optional caller-owned
    /// `bstd::fs::Dir<ReadWrite>` for immutable write-once on-disk ELF inode records (Rule 51:
    /// zero process-memory cache; relies on the kernel page cache).
    pub fn strategy_id_for_clang_with<'a>(
        reader: &bstd::procs::hermetic::RootReader,
        record_dir: Option<&bstd::fs::Dir<bstd::fs::ReadWrite>>,
        cx: &bstd::cx::Cx,
        host: &str,
        clang_path: &str,
        alloc: Alloc<'a>,
    ) -> Result<ContentId, GuardedString<'a>> {
        Self::strategy_id_for_clang_inner(Some(reader), record_dir, cx, host, clang_path, alloc)
    }

    fn strategy_id_for_clang_inner<'a>(
        reader: Option<&bstd::procs::hermetic::RootReader>,
        record_dir: Option<&bstd::fs::Dir<bstd::fs::ReadWrite>>,
        cx: &bstd::cx::Cx,
        host: &str,
        clang_path: &str,
        alloc: Alloc<'a>,
    ) -> Result<ContentId, GuardedString<'a>> {
        let base = Self::strategy_id();
        let prog = shelf_pins::shelf_program(CLANG_JSON, host, "clang-23")
            .map_err(|e| own_fmt(format_args!("{e}"), alloc))?;
        let mut h = blaze_ids::Hasher::new("blaze-build-script c-probe runtime closure 3");
        h.id(&base)
            .part(host.as_bytes())
            .part(prog.shelf_path.as_bytes())
            .part(&prog.sha256);
        let engaged = match reader {
            Some(r) => bstd::procs::hermetic::feed_nix_runtime_closure_with(
                r,
                record_dir,
                cx,
                clang_path,
                alloc,
                &mut |chunk| {
                    h.update(chunk);
                },
            ),
            None => bstd::procs::hermetic::feed_nix_runtime_closure(cx, clang_path, alloc, &mut |chunk| {
                h.update(chunk);
            }),
        }
        .map_err(|fault| own_fmt(format_args!("c-probe runtime closure for `{clang_path}`: {fault:?}"), alloc))?;
        if engaged {
            h.part(b"linux-elf-closure-ok");
        } else {
            h.part(b"no-elf-closure");
        }
        Ok(h.finish())
    }

    /// Strategy id for the pinned `clang-23` shelf beneath `home` on `host`, bounded by `cx`,
    /// used by `sweep.rs` when revalidating recorded `cc-probe` read subjects.
    pub fn strategy_id_for_home<'a>(
        cx: &bstd::cx::Cx,
        home: &str,
        host: &str,
        alloc: Alloc<'a>,
    ) -> Result<Option<ContentId>, GuardedString<'a>> {
        Self::strategy_id_for_home_inner(None, None, cx, home, host, alloc)
    }

    /// Same as [`Self::strategy_id_for_home`], reusing a caller-owned
    /// [`bstd::procs::hermetic::RootReader`] and an optional caller-owned on-disk ELF inode
    /// record directory.
    pub fn strategy_id_for_home_with<'a>(
        reader: &bstd::procs::hermetic::RootReader,
        record_dir: Option<&bstd::fs::Dir<bstd::fs::ReadWrite>>,
        cx: &bstd::cx::Cx,
        home: &str,
        host: &str,
        alloc: Alloc<'a>,
    ) -> Result<Option<ContentId>, GuardedString<'a>> {
        Self::strategy_id_for_home_inner(Some(reader), record_dir, cx, home, host, alloc)
    }

    fn strategy_id_for_home_inner<'a>(
        reader: Option<&bstd::procs::hermetic::RootReader>,
        record_dir: Option<&bstd::fs::Dir<bstd::fs::ReadWrite>>,
        cx: &bstd::cx::Cx,
        home: &str,
        host: &str,
        alloc: Alloc<'a>,
    ) -> Result<Option<ContentId>, GuardedString<'a>> {
        let Ok(pin) = toolchain::clang_pin(CLANG_JSON, host) else {
            return Ok(None);
        };
        let Ok(prog) = shelf_pins::shelf_program(CLANG_JSON, host, "clang-23") else {
            return Ok(None);
        };
        let mut shelf_hex = [0; 64];
        let shelf_hex = blaze_hex::encode_array_str(&pin.sha256, &mut shelf_hex);
        let clang_path = Path::new(home)
            .join(crate::native_setting::SHELF_DIR)
            .join(shelf_hex)
            .join(prog.shelf_path);
        let Some(path_str) = clang_path.to_str() else {
            return Err(GuardedString::from_str_in("c-probe clang shelf path is not UTF-8", alloc));
        };
        Self::strategy_id_for_clang_inner(reader, record_dir, cx, host, path_str, alloc).map(Some)
    }

    /// Opens [`HermeticClangProbe`] for `host` using already-open deadline-aware directory
    /// capabilities (`io`, `shelf_dir_cap`, `work_base_dir`) derived from the command's `bstd::fs::Fs`.
    /// Performs zero synchronous `std::fs` calls and never opens a `NativeWorld` outside a context:
    /// both work-directory creation and `clang-23` inode verification run lazily under the probe
    /// deadline on the first cache miss.
    #[expect(clippy::too_many_arguments, reason = "command-edge capability bundle passed explicitly without ambient globals")]
    pub fn open_from_shelf<'a>(
        home: &str,
        host: &str,
        sdk: Option<(&str, &str)>,
        shelf_mode: crate::clang_shelf::ShelfMode,
        tls: crate::clang_shelf::TlsCertPlaces<'_>,
        heap: &'static blaze_own::Heap,
        io: bstd::io::Io,
        shelf_dir_cap: bstd::fs::Dir<bstd::fs::ReadWrite>,
        work_base_dir: bstd::fs::Dir<bstd::fs::ReadWrite>,
        elf_record_dir: Option<bstd::fs::Dir<bstd::fs::ReadWrite>>,
        work_rel: &str,
        work_root: PathBuf,
        shared: SharedAlloc<'static>,
        alloc: Alloc<'a>,
    ) -> Result<(HermeticClangProbe, [u8; 32]), GuardedString<'a>> {
        let shelf_root = Path::new(home).join(crate::native_setting::SHELF_DIR);
        Self::open_from_shelf_at_root(
            &shelf_root,
            host,
            sdk,
            shelf_mode,
            tls,
            heap,
            io,
            shelf_dir_cap,
            work_base_dir,
            elf_record_dir,
            work_rel,
            work_root,
            shared,
            alloc,
        )
    }

    /// [`Self::open_from_shelf`] rooted directly at `shelf_root` (`<blaze_root>/toolchain/clang`),
    /// honoring `$BLAZE_HOME` without assuming `<home>/.blaze`.
    #[expect(clippy::too_many_arguments, reason = "command-edge capability bundle passed explicitly without ambient globals")]
    pub fn open_from_shelf_at_root<'a>(
        shelf_root: &Path,
        host: &str,
        sdk: Option<(&str, &str)>,
        shelf_mode: crate::clang_shelf::ShelfMode,
        tls: crate::clang_shelf::TlsCertPlaces<'_>,
        heap: &'static blaze_own::Heap,
        io: bstd::io::Io,
        shelf_dir_cap: bstd::fs::Dir<bstd::fs::ReadWrite>,
        work_base_dir: bstd::fs::Dir<bstd::fs::ReadWrite>,
        elf_record_dir: Option<bstd::fs::Dir<bstd::fs::ReadWrite>>,
        work_rel: &str,
        work_root: PathBuf,
        shared: SharedAlloc<'static>,
        alloc: Alloc<'a>,
    ) -> Result<(HermeticClangProbe, [u8; 32]), GuardedString<'a>> {
        let pin = toolchain::clang_pin(CLANG_JSON, host).map_err(|e| own_fmt(format_args!("{e}"), alloc))?;
        let mut shelf_hex = [0; 64];
        let shelf_hex = blaze_hex::encode_array_str(&pin.sha256, &mut shelf_hex);
        let shelf_path = shelf_root.join(shelf_hex);
        let prog = shelf_pins::shelf_program(CLANG_JSON, host, "clang-23").map_err(|e| own_fmt(format_args!("{e}"), alloc))?;
        let clang_candidate = shelf_path.join(prog.shelf_path);
        let shelf_str = path_utf8(&shelf_path, shared, alloc)?;
        let clang_str = path_utf8(&clang_candidate, shared, alloc)?;
        let work_str = path_utf8(&work_root, shared, alloc)?;
        let (sdk_dir, sdk_digest) = match sdk {
            Some(("", "")) | None => (None, None),
            Some((dir, id)) => {
                if dir.is_empty() || id.is_empty() {
                    return Err(GuardedString::from_str_in("c-probe requires both SDK directory and identity", alloc));
                }
                let dig = ContentId::of(SDK_ROOT_DOMAIN, id.as_bytes()).0;
                (Some(OwnString::from_str_in(dir, shared)), Some(dig))
            }
        };
        let probe = HermeticClangProbe {
            host: OwnString::from_str_in(host, shared),
            clang_path: clang_str,
            shelf_dir: shelf_str,
            shelf_digest: pin.sha256,
            shelf_mode,
            cert_file: tls.cert_file.map(|s| OwnString::from_str_in(s, shared)),
            cert_dir: tls.cert_dir.map(|s| OwnString::from_str_in(s, shared)),
            heap,
            sdk_dir,
            sdk_digest,
            io,
            shelf_dir_cap,
            work_base_dir,
            elf_record_dir,
            work_rel: OwnString::from_str_in(work_rel, shared),
            work_root: work_str,
            deadline: PROBE_DEADLINE,
            verify_flight: bstd::sync::Flight::with_capacity_in("c-probe.clang.verify", NonZeroUsize::MIN, shared),
            root_reader: bstd::sync::Swap::new_in("c_probe.root_reader", None, shared),
            shared,
        };
        Ok((probe, pin.sha256))
    }

    /// Opens [`HermeticClangProbe`] directly from an explicit shelf folder and pre-opened
    /// directory capabilities (for differential tests), performing zero synchronous `std::fs`
    /// calls at setup.
    #[expect(clippy::too_many_arguments, reason = "explicit capability bundle for differential tests")]
    pub fn from_shelf_dir<'a>(
        io: bstd::io::Io,
        shelf_dir_cap: bstd::fs::Dir<bstd::fs::ReadWrite>,
        work_base_dir: bstd::fs::Dir<bstd::fs::ReadWrite>,
        elf_record_dir: Option<bstd::fs::Dir<bstd::fs::ReadWrite>>,
        work_rel: &str,
        shelf_dir: &Path,
        host: &str,
        sdk: Option<(&Path, &str)>,
        work_root: PathBuf,
        shared: SharedAlloc<'static>,
        alloc: Alloc<'a>,
    ) -> Result<HermeticClangProbe, GuardedString<'a>> {
        let pin = toolchain::clang_pin(CLANG_JSON, host).map_err(|e| own_fmt(format_args!("{e}"), alloc))?;
        let prog = shelf_pins::shelf_program(CLANG_JSON, host, "clang-23").map_err(|e| own_fmt(format_args!("{e}"), alloc))?;
        let clang_candidate = shelf_dir.join(prog.shelf_path);
        let shelf_str = path_utf8(shelf_dir, shared, alloc)?;
        let clang_str = path_utf8(&clang_candidate, shared, alloc)?;
        let work_str = path_utf8(&work_root, shared, alloc)?;
        let (sdk_dir, sdk_digest) = match sdk {
            Some((dir, id)) => {
                if dir.as_os_str().is_empty() || id.is_empty() {
                    return Err(GuardedString::from_str_in("c-probe requires both SDK directory and identity", alloc));
                }
                let dir_str = path_utf8(dir, shared, alloc)?;
                let dig = ContentId::of(SDK_ROOT_DOMAIN, id.as_bytes()).0;
                (Some(dir_str), Some(dig))
            }
            None => (None, None),
        };
        Ok(HermeticClangProbe {
            host: OwnString::from_str_in(host, shared),
            clang_path: clang_str,
            shelf_dir: shelf_str,
            shelf_digest: pin.sha256,
            shelf_mode: crate::clang_shelf::ShelfMode::Offline,
            cert_file: None,
            cert_dir: None,
            heap: blaze_own::Heap::process(),
            sdk_dir,
            sdk_digest,
            io,
            shelf_dir_cap,
            work_base_dir,
            elf_record_dir,
            work_rel: OwnString::from_str_in(work_rel, shared),
            work_root: work_str,
            deadline: PROBE_DEADLINE,
            verify_flight: bstd::sync::Flight::with_capacity_in("c-probe.clang.verify", NonZeroUsize::MIN, shared),
            root_reader: bstd::sync::Swap::new_in("c_probe.root_reader", None, shared),
            shared,
        })
    }

    /// Ensures the probe work directory exists through the command's already-open `bstd::fs::Dir`
    /// capability under a `Cx` strictly bounded by `self.deadline` (zero `native_world()` calls
    /// outside a context, zero `std::fs::create_dir_all`).
    fn ensure_work_dir<'a>(
        &self,
        cx: &bstd::cx::Cx,
        alloc: Alloc<'a>,
    ) -> Result<bstd::fs::Dir<bstd::fs::ReadWrite>, GuardedString<'a>> {
        let mut dir = self.work_base_dir.share();
        for seg in self.work_rel.as_str().split('/').filter(|s| !s.is_empty()) {
            let rel = bstd::path::Path::new(seg)
                .map_err(|e| own_fmt(format_args!("invalid c-probe work dir segment `{seg}`: {e}"), alloc))?;
            dir = match dir.make_dir(cx, &rel, bstd::fs::Durable::No) {
                Ok(sub) => sub,
                Err(e) if e.kind == bstd::fs::FsKind::Exists => dir.subdir(&rel),
                Err(e) => return Err(own_fmt(format_args!("create c-probe work dir `{seg}`: {e}"), alloc)),
            };
        }
        Ok(dir)
    }

    /// Verifies `clang-23`'s presence and SHA-256 against `tools/pins/clang.json` lazily on the first
    /// cache miss via single-flight [`bstd::sync::Flight`] strictly bounded by `self.deadline`:
    /// - No lock is ever held across filesystem waits: `Flight` drops its table lock before
    ///   running verification and parks concurrent askers on a scheduler `Signal` under their own
    ///   `&Cx` deadline.
    /// - Opens `clang-23` ONCE as a kernel-sealed `MFD_EXEC` [`bstd::procs::hermetic::VerifiedExec`]
    ///   (`F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE`), hashes/validates that exact
    ///   snapshot, and retains its `OwnedFd` so Landlock and `execveat(..., AT_EMPTY_PATH)`
    ///   execute that exact verified snapshot with zero TOCTOU.
    fn ensure_verified<'a>(
        &self,
        bound: Option<&bstd::cx::CxBound>,
        clock: &bstd::clock::Clock,
        began: bstd::clock::Instant,
        alloc: Alloc<'a>,
    ) -> Result<VerifiedClang, GuardedString<'a>> {
        let (verify_cx, _rem) = self.make_cx(bound, clock, began, "before clang verification", alloc)?;
        let shared = self.shared;
        self.verify_flight
            .ask(&verify_cx, (), |vcx| {
                let fail = |msg: GuardedString<'_>| OwnArc::from_str_in(msg.as_str(), shared);
                let prog = shelf_pins::shelf_program(CLANG_JSON, self.host.as_str(), "clang-23")
                    .map_err(|e| fail(own_fmt(format_args!("{e}"), alloc)))?;
                let mut shelf_hex = [0; 64];
                let shelf_hex = blaze_hex::encode_array_str(&self.shelf_digest, &mut shelf_hex);
                // On-demand SHA-256-verified fetch & atomic unpack when the shelf directory is
                // absent (respecting `--offline` and never touching the network under simulation).
                let shelf_missing = if vcx.is_simulated() {
                    false
                } else {
                    match std::fs::symlink_metadata(self.shelf_dir.as_str()) {
                        Ok(_) => false,
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => true,
                        Err(e) => return Err(fail(own_fmt(format_args!("inspect clang shelf {}: {e}", self.shelf_dir.as_str()), alloc))),
                    }
                };
                if shelf_missing {
                    let shelf_root = Path::new(self.shelf_dir.as_str()).parent().and_then(Path::to_str)
                        .ok_or_else(|| fail(GuardedString::from_str_in("invalid clang shelf parent", alloc)))?;
                    let tls = crate::clang_shelf::TlsCertPlaces {
                        cert_file: self.cert_file.as_ref().map(|s| s.as_str()),
                        cert_dir: self.cert_dir.as_ref().map(|s| s.as_str()),
                    };
                    crate::clang_shelf::ensure_clang_shelf_at_root(
                        shelf_root,
                        self.host.as_str(),
                        self.shelf_mode,
                        tls,
                        self.heap,
                        None,
                    )
                    .map_err(|e| fail(own_fmt(format_args!("{e}"), alloc)))?;
                }
                let clang_rel = bstd::path::Path::new(prog.shelf_path)
                    .map_err(|e| fail(own_fmt(format_args!("invalid shelf path `{}`: {e}", prog.shelf_path), alloc)))?;
                let mut hasher = blaze_sha256::Sha256::new();
                let exec = bstd::procs::hermetic::VerifiedExec::open_and_seal(
                    vcx,
                    &self.shelf_dir_cap,
                    &clang_rel,
                    |chunk| {
                        hasher.update(chunk);
                    },
                )
                .map_err(|e| {
                    fail(own_fmt(
                        format_args!(
                            "pinned clang-23 shelf binary missing or unreadable at {} (expected archive sha256 {shelf_hex} from tools/pins/clang.json): {e}",
                            self.clang_path.as_str()
                        ),
                        alloc,
                    ))
                })?;
                let got_sha = hasher.finish();
                shelf_pins::check_member(self.host.as_str(), prog, got_sha)
                    .map_err(|e| fail(own_fmt(format_args!("{e}"), alloc)))?;
                Ok(VerifiedClang { exec: OwnArc::new_in(exec, shared) })
            })
            .map_err(|err| match err {
                bstd::sync::FlightError::Failed { error, .. } => GuardedString::from_str_in(error.as_ref(), alloc),
                bstd::sync::FlightError::Stopped(stopped) => {
                    own_fmt(format_args!("c-probe clang verification timed out waiting on flight: {stopped}"), alloc)
                }
                other @ (bstd::sync::FlightError::Panicked { .. } | bstd::sync::FlightError::Full { .. }) => own_fmt(format_args!("c-probe clang verification failed: {other}"), alloc),
            })
    }
}

/// Opens the command's [`CProbeSetting`] once at the command's edge (rule 75) through the
/// command's existing deadline-aware [`bstd::fs::Fs`] capability (never opening a separate
/// `NativeWorld` outside a context):
/// - On Linux, uses `DirStore::build_scripts` for `c-probe/<64-hex>` records and
///   [`HermeticClangProbe`] (kernel-sealed `MFD_EXEC` + `execveat`).
/// - On non-Linux hosts, returns [`CProbeSetting::Unavailable`] (non-Linux hosts continue using
///   `tools/pins/answers/clang.json` directly in `spawn_route::ScriptSandbox::spawn_probe`).
/// - On hosts without a clang pin, returns [`CProbeSetting::Unavailable`] immediately with zero
///   filesystem I/O.
pub fn open_command_c_probes<'a>(
    cx: &bstd::cx::Cx,
    fs: &bstd::fs::Fs,
    home: &str,
    host: &str,
    sdk: Option<(&str, &str)>,
    alloc: Alloc<'a>,
) -> CProbeSetting {
    open_command_c_probes_in(cx, fs, home, host, sdk, SharedAlloc::global(), alloc)
}

/// [`open_command_c_probes`] with the command's shared allocator `shared` named: the setting,
/// its records' handle, the answerer and every text it keeps live in it; `alloc` holds only
/// the call's scratch.
pub fn open_command_c_probes_in<'a>(
    cx: &bstd::cx::Cx,
    fs: &bstd::fs::Fs,
    home: &str,
    host: &str,
    sdk: Option<(&str, &str)>,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> CProbeSetting {
    open_command_c_probes_with_shelf(
        cx,
        fs,
        home,
        host,
        sdk,
        crate::clang_shelf::ShelfMode::Offline,
        crate::clang_shelf::TlsCertPlaces::default(),
        blaze_own::Heap::process(),
        shared,
        alloc,
    )
}

/// [`open_command_c_probes_in`] with explicit [`crate::clang_shelf::ShelfMode`], TLS certificate
/// overrides, and heap handle for on-demand SHA-256-verified clang shelf population on cache miss.
#[expect(clippy::too_many_arguments, reason = "command-edge capability bundle passed explicitly without ambient globals")]
pub fn open_command_c_probes_with_shelf<'a>(
    cx: &bstd::cx::Cx,
    fs: &bstd::fs::Fs,
    home: &str,
    host: &str,
    sdk: Option<(&str, &str)>,
    shelf_mode: crate::clang_shelf::ShelfMode,
    tls: crate::clang_shelf::TlsCertPlaces<'_>,
    heap: &'static blaze_own::Heap,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> CProbeSetting {
    let store_dir = Path::new(home).join(blaze_paths::home::ROOT);
    open_command_c_probes_at_root(
        cx,
        fs,
        home,
        blaze_paths::home::ROOT,
        &store_dir,
        host,
        sdk,
        shelf_mode,
        tls,
        heap,
        shared,
        alloc,
    )
}

/// [`open_command_c_probes_with_shelf`] rooted at an explicit `(home_parent, home_leaf, store_dir)`
/// so `$BLAZE_HOME` and `<user_home>/.blaze` share one canonical probe store, shelf, and work dir
/// (Rule 30).
#[expect(clippy::too_many_arguments, reason = "command-edge capability bundle passed explicitly without ambient globals")]
pub fn open_command_c_probes_at_root<'a>(
    cx: &bstd::cx::Cx,
    fs: &bstd::fs::Fs,
    home_parent: &str,
    home_leaf: &str,
    store_dir: &Path,
    host: &str,
    sdk: Option<(&str, &str)>,
    shelf_mode: crate::clang_shelf::ShelfMode,
    tls: crate::clang_shelf::TlsCertPlaces<'_>,
    heap: &'static blaze_own::Heap,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> CProbeSetting {
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (cx, fs, home_parent, home_leaf, store_dir, host, sdk, shelf_mode, tls, heap, alloc);
        CProbeSetting::Unavailable(OwnArc::from_str_in(
            "hermetic live C compiler probes require Linux kernel-sealed execveat (MFD_EXEC); non-Linux hosts use tools/pins/answers/clang.json",
            shared,
        ))
    }
    #[cfg(target_os = "linux")]
    {
        let effective_mode = if cx.is_simulated() {
            crate::clang_shelf::ShelfMode::Offline
        } else {
            shelf_mode
        };
        let pin = match toolchain::clang_pin(CLANG_JSON, host) {
            Ok(pin) => pin,
            Err(e) => {
                let msg = format_scratch(alloc, format_args!("{e}"));
                return CProbeSetting::Unavailable(OwnArc::from_str_in(msg.0.as_str(), shared));
            }
        };
        if let Err(e) = shelf_pins::shelf_program(CLANG_JSON, host, "clang-23") {
            let msg = format_scratch(alloc, format_args!("{e}"));
            return CProbeSetting::Unavailable(OwnArc::from_str_in(msg.0.as_str(), shared));
        }
        let Ok(home_rel) = bstd::path::Path::new(home_leaf) else {
            return CProbeSetting::Unavailable(OwnArc::from_str_in("invalid blaze home path", shared));
        };
        // Task publication and cleanup use the capability, while the compiler
        // mounts host paths. Both must designate the same store.
        if Path::new(home_parent).join(home_leaf).as_path() != store_dir {
            return CProbeSetting::Unavailable(OwnArc::from_str_in("c-probe store path disagrees with home capability", shared));
        }
        let blaze_v2 = match fs.home(cx, home_parent, &home_rel) {
            Ok(dir) => dir,
            Err(e) => {
                let msg = format_scratch(alloc, format_args!("c-probe home capability: {e}"));
                return CProbeSetting::Unavailable(OwnArc::from_str_in(msg.0.as_str(), shared));
            }
        };
        let io = blaze_v2.world().share();
        // `DirStore::build_scripts` appends `build-script/records` itself, so pass the `.blaze`
        // root directly (matching `sweep.rs` reading `build-script/records/c-probe/<hex>`).
        let records: OwnArc<dyn CProbeStore, SharedAlloc<'static>> =
            OwnArc::new_in(DirStore::build_scripts(io.spawner(), io.boot().ok(), &blaze_v2), shared);
        let mut shelf_hex = [0; 64];
        let shelf_hex = blaze_hex::encode_array_str(&pin.sha256, &mut shelf_hex);
        let shelf_sub_str = format_scratch(alloc, format_args!("toolchain/clang/{shelf_hex}"));
        let Ok(shelf_sub) = bstd::path::Path::new(shelf_sub_str.0.as_str()) else {
            return CProbeSetting::Unavailable(OwnArc::from_str_in("invalid c-probe shelf path", shared));
        };
        let shelf_dir_cap = blaze_v2.subdir(&shelf_sub);
        // Isolate `elf_record_dir` onto its own dedicated `Io` (`fs.home` -> `Io::beside`) so fast
        // ELF inode-record lookups during concurrent `Stage::Scripts` revalidation never queue
        // behind 30s `clang-23` probe waits or `VerifiedExec` streaming on `blaze_v2`'s poll lock.
        let elf_rel_str = format_scratch(
            alloc,
            format_args!("{home_leaf}/{}", bstd::procs::hermetic::ELF_INODE_RECORD_SUBDIR),
        );
        let Ok(elf_rel) = bstd::path::Path::new(elf_rel_str.0.as_str()) else {
            return CProbeSetting::Unavailable(OwnArc::from_str_in("invalid c-probe elf inode-record path", shared));
        };
        let elf_record_dir = match fs.home(cx, home_parent, &elf_rel) {
            Ok(dir) => Some(dir),
            Err(e) => {
                let msg = format_scratch(alloc, format_args!("c-probe elf inode-record capability: {e}"));
                return CProbeSetting::Unavailable(OwnArc::from_str_in(msg.0.as_str(), shared));
            }
        };
        let work_rel = "native-work/c-probes";
        let work_root = store_dir.join("native-work").join("c-probes");
        let shelf_root = store_dir.join("toolchain").join("clang");
        let (hermetic, clang_sha256) = match HermeticClangProbe::open_from_shelf_at_root(
            &shelf_root,
            host,
            sdk,
            effective_mode,
            tls,
            heap,
            io,
            shelf_dir_cap,
            blaze_v2.share(),
            elf_record_dir,
            work_rel,
            work_root,
            shared,
            alloc,
        ) {
            Ok(pair) => pair,
            Err(why) => return CProbeSetting::Unavailable(OwnArc::from_str_in(why.as_str(), shared)),
        };
        let (sdk_dir_str, sdk_str) = sdk.map_or(("", ""), |(dir, id)| (dir, id));
        let sdk_dir: OwnArc<str, SharedAlloc<'static>> = OwnArc::from_str_in(sdk_dir_str, shared);
        let sdk_id: OwnArc<str, SharedAlloc<'static>> = OwnArc::from_str_in(sdk_str, shared);
        let sdk_digest = facts::sdk_id_digest(sdk_str);
        let hermetic_arc = OwnArc::new_in(hermetic, shared);
        let answerer: OwnArc<dyn ProbeAnswerer + Send + Sync, SharedAlloc<'static>> =
            OwnArc::new_in(SharedHermetic(blaze_own::Share::share(&hermetic_arc)), shared);
        CProbeSetting::Ready(CScriptProbes {
            answerer,
            hermetic: Some(hermetic_arc),
            records,
            sdk_dir,
            sdk_id,
            sdk_digest,
            clang_sha256,
        })
    }
}

/// Host's pinned clang archive SHA-256 from `tools/pins/clang.json`, or `None` when `host` has no pin.
pub fn active_clang_pin(host: &str) -> Option<[u8; 32]> {
    toolchain::clang_pin(CLANG_JSON, host).ok().map(|pin| pin.sha256)
}

/// Re-checks a recorded `cc-probe\n<answerer>\n<clang>\n<sdk>\n<key>` read subject against the
/// command's active `(answerer_id, clang_sha256, sdk_digest)` and `store`:
/// - `Ok(None)`: `subject` is not a `cc-probe` subject, or no store was provided.
/// - `Ok(Some(None))`: active answerer, clang pin, or SDK changed, or the record is genuinely
///   absent/corrupt (differs from any recorded digest, so only scripts that asked this probe re-run).
/// - `Ok(Some(Some(digest)))`: active identity matches and cached canonical probe answer hashes to
///   `digest`.
/// - `Err(why)`: reading from `store` failed with a real [`CProbeStoreError`] (e.g. I/O,
///   permission, or deadline error), propagated instead of silently downgrading to a cache miss.
pub fn c_probe_reply_now<'a>(
    subject: &str,
    active_answerer: &ContentId,
    active_clang: &[u8; 32],
    active_sdk: &[u8; 32],
    store: Option<&dyn CProbeStore>,
    alloc: Alloc<'a>,
) -> Result<Option<Option<ContentId>>, GuardedString<'a>> {
    let Some(parsed) = facts::parse_cc_probe_subject(subject) else {
        return Ok(None);
    };
    if parsed.answerer != *active_answerer || parsed.clang != *active_clang || parsed.sdk != *active_sdk {
        return Ok(Some(None));
    }
    let Some(store) = store else {
        return Ok(None);
    };
    let Some(bytes) = store
        .get(&parsed.key, alloc)
        .map_err(|e| own_fmt(format_args!("{e}"), alloc))?
    else {
        return Ok(Some(None));
    };
    let Ok(ans) = decode_answer(bytes.as_slice(), alloc) else {
        return Ok(Some(None));
    };
    Ok(Some(Some(canonical_reply_digest(&ans))))
}

/// Bounded RAII cleanup of a per-probe task folder through deadline-aware `bstd::fs` (zero
/// unbounded `std::fs::remove_dir_all`). On the result-bearing success path [`Self::cleanup`]
/// removes the folder explicitly and propagates any cleanup error; `Drop` serves as a bounded
/// fallback on early error/unwind paths.
#[cfg(any(target_os = "linux", test))]
struct TaskDirGuard<'w> {
    io: &'w bstd::io::Io,
    work_root: &'w bstd::fs::Dir<bstd::fs::ReadWrite>,
    task_rel: bstd::path::Path,
    cleaned: bool,
}

#[cfg(any(target_os = "linux", test))]
impl TaskDirGuard<'_> {
    fn cleanup<'a>(mut self, cx: &bstd::cx::Cx, alloc: Alloc<'a>) -> Result<(), GuardedString<'a>> {
        let task_dir = self.work_root.subdir(&self.task_rel);
        let entries = task_dir
            .own_entries(cx)
            .map_err(|e| own_fmt(format_args!("list c-probe task dir for cleanup: {e}"), alloc))?;
        for i in 0..entries.len() {
            let p = entries
                .path(i)
                .map_err(|e| own_fmt(format_args!("c-probe cleanup entry path: {e}"), alloc))?;
            task_dir
                .remove(cx, &p, bstd::fs::Durable::No)
                .map_err(|e| own_fmt(format_args!("remove c-probe task entry `{}`: {e}", p.as_str()), alloc))?;
        }
        self.work_root
            .remove_dir(cx, &self.task_rel, bstd::fs::Durable::No)
            .map_err(|e| own_fmt(format_args!("remove c-probe task dir: {e}"), alloc))?;
        self.cleaned = true;
        Ok(())
    }
}

#[cfg(any(target_os = "linux", test))]
impl Drop for TaskDirGuard<'_> {
    fn drop(&mut self) {
        use crate::native_unit::UnitIgnore::WorkCleanup;
        use bstd::error::ignored;

        if self.cleaned {
            return;
        }
        let cx = match self.io.cx(Duration::from_secs(5), bstd::mem::TASK_FRAME) {
            Ok(cx) => cx,
            Err(error) => return ignored(error, WorkCleanup),
        };
        let task_dir = self.work_root.subdir(&self.task_rel);
        match task_dir.own_entries(&cx) {
            Ok(entries) => {
                for i in 0..entries.len() {
                    match entries.path(i) {
                        Ok(path) => {
                            if let Err(error) = task_dir.remove(&cx, &path, bstd::fs::Durable::No) {
                                ignored(error, WorkCleanup);
                            }
                        }
                        Err(error) => ignored(error, WorkCleanup),
                    }
                }
            }
            Err(error) => ignored(error, WorkCleanup),
        }
        if let Err(error) = self.work_root.remove_dir(&cx, &self.task_rel, bstd::fs::Durable::No) {
            ignored(error, WorkCleanup);
        }
    }
}

/// Minimal `RootFiles` for `ReportSpec::WholeRoots` on Tree + Output roots (no Package roots).
#[cfg(target_os = "linux")]
struct ProbeFiles;

#[cfg(target_os = "linux")]
impl RootFiles for ProbeFiles {
    fn package_files(&self, root: RootId, _: &mut dyn FnMut(RelPath<'_>, Digest, u64) -> Result<(), Fault>) -> Result<(), Fault> {
        Err(Fault::Files(FilesError { op: FilesOp::PackageFiles, root, code: 0 }))
    }

    fn seen(&self, _: RootId, _: RelPath<'_>) -> Result<Seen, Fault> {
        Ok(Seen::Absent)
    }

    fn read_output(&self, root_path: RelPath<'_>, _: u32, _: &mut Vec<u8>) -> Result<(), Fault> using alloc: Alloc<'_> {
        let _ = root_path;
        Ok(())
    }

    fn list_output(&self, _: &mut dyn FnMut(RelPath<'_>, Digest, u64) -> Result<(), Fault>) -> Result<(), Fault> {
        Ok(())
    }

    fn clear_output(&self) -> Result<(), Fault> {
        Ok(())
    }
}

/// Extracts or defaults `SOURCE_DATE_EPOCH` for the hermetic sandbox clock (`ClockSpec`), using
/// `ClockSpec::from_source_date_epoch` (the exact same parser `HermeticSpec::new` validates) so
/// leading-zero (`01`), invalid, or out-of-range values resolve to `ClockSpec::InvalidEnv` and
/// reach Clang cleanly.
#[cfg(any(target_os = "linux", test))]
fn resolve_source_date_epoch(env: &mut Vec<(&str, &str)>) -> ClockSpec using alloc: Alloc<'_> {
    if let Some((_, val)) = env.iter().find(|(key, _)| *key == "SOURCE_DATE_EPOCH") {
        ClockSpec::from_source_date_epoch(val)
    } else {
        env.push(("SOURCE_DATE_EPOCH", "0"));
        ClockSpec::Fixed { unix_secs: 0 }
    }
}

#[cfg(target_os = "linux")]
impl HermeticClangProbe {
    fn shared_root_reader<'a>(
        &self,
        cx: &bstd::cx::Cx,
        alloc: Alloc<'a>,
    ) -> Result<bstd::procs::hermetic::RootReader, GuardedString<'a>> {
        {
            let task = bstd::sync::reclaim::enter();
            if let Some(existing) = self.root_reader.read(&task).as_ref().filter(|reader| !reader.is_stalled()) {
                return Ok(existing.share());
            }
        }
        let created = bstd::procs::hermetic::RootReader::new(cx)
            .map_err(|fault| own_fmt(format_args!("c-probe root reader: {fault:?}"), alloc))?;
        let mut chosen: Option<bstd::procs::hermetic::RootReader> = None;
        self.root_reader
            .update(cx, |cur| {
                if let Some(existing) = cur.as_ref().filter(|reader| !reader.is_stalled()) {
                    chosen = Some(existing.share());
                    Some(existing.share())
                } else {
                    chosen = Some(created.share());
                    Some(created)
                }
            })
            .map_err(|e| own_fmt(format_args!("c-probe root reader stopped: {e}"), alloc))?;
        chosen.ok_or_else(|| GuardedString::from_str_in("c-probe root reader unavailable", alloc))
    }

    /// Dedicated `Io` for ELF inode-record lookups and live runtime-closure identity checks when
    /// `elf_record_dir` is present, avoiding `self.io`'s probe-execution poll lock.
    fn elf_record_io(&self) -> &bstd::io::Io {
        self.elf_record_dir.as_ref().map_or(&self.io, bstd::fs::Dir::world)
    }

    fn live_strategy_id<'a>(&self, cx: &bstd::cx::Cx, alloc: Alloc<'a>) -> Result<ContentId, GuardedString<'a>> {
        // When `elf_record_dir` owns its own isolated `Io` (distinct from `self.io`), rebind the
        // lookup context onto `elf_record_dir`'s `Io` so neither `wall_ns()` nor `RootReader::new()`
        // contends on `self.io`'s probe poll lock or the command's main `Io`.
        let rebound = if let Some(elf_dir) = self.elf_record_dir.as_ref().filter(|dir| !self.io.shares_world(dir.world())) {
            Some(
                cx.bound()
                    .child_on(elf_dir.world(), self.deadline, bstd::mem::TASK_FRAME)
                    .map_err(|stopped| match stopped {
                        bstd::Stopped::Cancelled { .. } => GuardedString::from_str_in("c-probe answerer identity cancelled", alloc),
                        bstd::Stopped::Deadline { .. } => GuardedString::from_str_in("c-probe answerer identity deadline exhausted", alloc),
                        other @ (bstd::Stopped::OutOfMemory { .. } | bstd::Stopped::Stalled { .. }) => own_fmt(format_args!("c-probe answerer identity stopped: {other}"), alloc),
                    })?,
            )
        } else {
            None
        };
        let id_cx = rebound.as_ref().unwrap_or(cx);
        let reader = self.shared_root_reader(id_cx, alloc)?;
        Self::strategy_id_for_clang_with(
            &reader,
            self.elf_record_dir.as_ref(),
            id_cx,
            self.host.as_str(),
            self.clang_path.as_str(),
            alloc,
        )
    }
    fn make_cx<'a>(
        &self,
        bound: Option<&bstd::cx::CxBound>,
        clock: &bstd::clock::Clock,
        began: bstd::clock::Instant,
        stage: &str,
        alloc: Alloc<'a>,
    ) -> Result<(bstd::cx::Cx, Duration), GuardedString<'a>> {
        let elapsed = clock.now().since(began).unwrap_or(Duration::ZERO);
        let Some(probe_rem) = self.deadline.checked_sub(elapsed).filter(|d| !d.is_zero()) else {
            return Err(own_fmt(format_args!("c-probe deadline exhausted {stage}"), alloc));
        };
        match bound {
            Some(b) => {
                let rem = b.remaining(probe_rem).map_err(|stopped| match stopped {
                    bstd::Stopped::Cancelled { .. } => own_fmt(format_args!("c-probe cancelled {stage}"), alloc),
                    bstd::Stopped::Deadline { .. } => own_fmt(format_args!("c-probe deadline exhausted {stage}"), alloc),
                    other @ (bstd::Stopped::OutOfMemory { .. } | bstd::Stopped::Stalled { .. }) => own_fmt(format_args!("c-probe stopped {stage}: {other}"), alloc),
                })?;
                let cx = b.child_on(&self.io, rem, bstd::mem::TASK_FRAME).map_err(|stopped| match stopped {
                    bstd::Stopped::Cancelled { .. } => own_fmt(format_args!("c-probe cancelled {stage}"), alloc),
                    bstd::Stopped::Deadline { .. } => own_fmt(format_args!("c-probe deadline exhausted {stage}"), alloc),
                    other @ (bstd::Stopped::OutOfMemory { .. } | bstd::Stopped::Stalled { .. }) => own_fmt(format_args!("c-probe stopped {stage}: {other}"), alloc),
                })?;
                Ok((cx, rem))
            }
            None => {
                let cx = self
                    .io
                    .cx(probe_rem, bstd::mem::TASK_FRAME)
                    .map_err(|e| own_fmt(format_args!("c-probe context stopped {stage}: {e}"), alloc))?;
                Ok((cx, probe_rem))
            }
        }
    }

    /// Executes `probe` bounded by the caller's `cx` cancellation lineage and deadline (as well as
    /// this probe's own cap) so cancelled callers stop immediately without spawning clang.
    pub fn answer_in_cx<'a, 'b>(
        &self,
        cx: &bstd::cx::Cx,
        probe: &CanonicalProbe<'_, '_>,
        input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
        alloc: Alloc<'a>,
    ) -> Result<ProbeAnswer<'a>, GuardedString<'a>> {
        let bound = cx.bound();
        self.answer_with_bound(Some(&bound), probe, input_bytes, alloc)
    }

    fn answer_with_bound<'a, 'b>(
        &self,
        bound: Option<&bstd::cx::CxBound>,
        probe: &CanonicalProbe<'_, '_>,
        input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
        alloc: Alloc<'a>,
    ) -> Result<ProbeAnswer<'a>, GuardedString<'a>> {
        if let Some(b) = bound {
            b.check().map_err(|stopped| match stopped {
                bstd::Stopped::Cancelled { .. } => GuardedString::from_str_in("c-probe cancelled before starting", alloc),
                bstd::Stopped::Deadline { .. } => GuardedString::from_str_in("c-probe deadline exhausted before starting", alloc),
                other @ (bstd::Stopped::OutOfMemory { .. } | bstd::Stopped::Stalled { .. }) => own_fmt(format_args!("c-probe stopped before starting: {other}"), alloc),
            })?;
        }
        let sdk_digest = if probe.sdk_id.as_str().is_empty() {
            None
        } else {
            Some(ContentId::of(SDK_ROOT_DOMAIN, probe.sdk_id.as_str().as_bytes()).0)
        };
        if probe.clang != self.shelf_digest || sdk_digest != self.sdk_digest {
            return Err(GuardedString::from_str_in("c-probe key disagrees with configured clang or SDK identity", alloc));
        }
        let clock = self
            .io
            .need_clock()
            .map_err(|m| own_fmt(format_args!("c-probe clock: {}", m.capability), alloc))?;
        let probe_began = clock.now();
        let (init_cx, _) = self.make_cx(bound, &clock, probe_began, "before work dir setup", alloc)?;
        let work_root = self.ensure_work_dir(&init_cx, alloc)?;
        let verified = self.ensure_verified(bound, &clock, probe_began, alloc)?;

        let (stage_cx, _) = self.make_cx(bound, &clock, probe_began, "before staging", alloc)?;
        let (dir_name, task_rel, task_dir) = with alloc = alloc {
            make_unique_task_dir(&work_root, &clock, &stage_cx)
        }?;
        let task_real = format_scratch(alloc, format_args!("{}/{}", self.work_root.as_str(), dir_name.0.as_str()));
        let guard = TaskDirGuard { io: &self.io, work_root: &work_root, task_rel, cleaned: false };

        let run_res = with alloc = alloc {
            self.run_in_task_dir(
                bound,
                probe,
                input_bytes,
                &verified,
                &clock,
                probe_began,
                &stage_cx,
                &task_dir,
                task_real.0.as_str(),
            )
        };
        // Cleanup runs on a short uncancelled context so already-created temporary task folders
        // are always removed even when the caller cancelled mid-probe.
        let cleanup_elapsed = clock.now().since(probe_began).unwrap_or(Duration::ZERO);
        let cleanup_rem = self.deadline.checked_sub(cleanup_elapsed).filter(|d| !d.is_zero());
        let cleanup_res = match cleanup_rem {
            Some(rem) => match self.io.cx(rem, bstd::mem::TASK_FRAME) {
                Ok(cleanup_cx) => guard.cleanup(&cleanup_cx, alloc),
                Err(error) => Err(own_fmt(format_args!("c-probe cleanup context stopped: {error}"), alloc)),
            },
            None => Err(GuardedString::from_str_in("c-probe deadline exhausted before cleanup", alloc)),
        };
        finish_with_cleanup(run_res, cleanup_res, alloc)
    }
}

#[cfg(target_os = "linux")]
impl ProbeAnswerer for HermeticClangProbe {
    fn id<'a>(&self, alloc: Alloc<'a>) -> Result<ContentId, GuardedString<'a>> {
        // Recompute the live runtime-closure identity on every lookup so a mid-command
        // `/run/current-system` switch invalidates cache hits as well as misses.
        let cx = self
            .elf_record_io()
            .cx(self.deadline, bstd::mem::TASK_FRAME)
            .map_err(|e| own_fmt(format_args!("c-probe strategy id context stopped: {e}"), alloc))?;
        self.live_strategy_id(&cx, alloc)
    }

    fn answer<'a, 'b>(
        &self,
        probe: &CanonicalProbe<'_, '_>,
        input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
        alloc: Alloc<'a>,
    ) -> Result<ProbeAnswer<'a>, GuardedString<'a>> {
        self.answer_with_bound(None, probe, input_bytes, alloc)
    }
}

/// Combines a probe run outcome with its mandatory task-directory cleanup outcome. When BOTH fail,
/// the combined error deliberately does NOT start with [`STREAM_OVERFLOW_PREFIX`] so
/// `is_stream_overflow_error` never reroutes past a failed cleanup and silently drops stale files.
#[cfg(any(target_os = "linux", test))]
fn finish_with_cleanup<'a, T>(
    run_res: Result<T, GuardedString<'a>>,
    cleanup_res: Result<(), GuardedString<'a>>,
    alloc: Alloc<'a>,
) -> Result<T, GuardedString<'a>> {
    match (run_res, cleanup_res) {
        (Ok(val), Ok(())) => Ok(val),
        (Ok(_), Err(clean_err)) => Err(clean_err),
        (Err(run_err), Ok(())) => Err(run_err),
        (Err(run_err), Err(clean_err)) => Err(own_fmt(
            format_args!("task-dir cleanup failed after probe error ({run_err}): {clean_err}"),
            alloc,
        )),
    }
}

#[cfg(target_os = "linux")]
impl HermeticClangProbe {
    #[expect(clippy::too_many_arguments, reason = "internal helper factoring result-bearing cleanup around probe execution")]
    fn run_in_task_dir<'a, 'b>(
        &self,
        bound: Option<&bstd::cx::CxBound>,
        probe: &CanonicalProbe<'_, '_>,
        input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
        verified: &VerifiedClang,
        clock: &bstd::clock::Clock,
        probe_began: bstd::clock::Instant,
        stage_cx: &bstd::cx::Cx,
        task_dir: &bstd::fs::Dir<bstd::fs::ReadWrite>,
        task_real: &str,
    ) -> Result<ProbeAnswer<'a>, GuardedString<'a>> using alloc: Alloc<'a> {
        // Materialize ONLY the probe's own OUT_DIR input files (`$IN<n><ext>` -> `<task>/in<n><ext>`)
        // through deadline-aware `bstd::fs`.
        let mut placeholders = Scratch::new();
        for (spelled, rel) in probe.input_rels.iter() {
            let Some(bytes) = input_bytes(rel.as_str()) else {
                return Err(own_fmt(format_args!("c-probe input `{}` missing from OUT_DIR", rel.as_str()), alloc));
            };
            let local_name = placeholder_filename(spelled.as_str());
            let file_rel = bstd::path::Path::new(local_name.0.as_str())
                .map_err(|e| own_fmt(format_args!("invalid probe input `{}`: {e}", local_name.0.as_str()), alloc))?;
            let host_file = format_scratch(alloc, format_args!("{task_real}/{}", local_name.0.as_str()));
            task_dir
                .publish(stage_cx, &file_rel, bstd::fs::Content::bytes(bytes), bstd::fs::Durable::No)
                .map_err(|e| own_fmt(format_args!("write probe input {}: {e}", host_file.0.as_str()), alloc))?;
            placeholders.push((spelled.as_str(), host_file));
        }

        // Collect output placeholders strictly from structural `Segment::Placeholder` nodes so
        // literal arguments containing `$OUT` are never mistaken for output files.
        for segs in probe.exec_args.iter() {
            for seg in segs.iter() {
                let Segment::Placeholder(spelled) = seg else { continue };
                if spelled.as_str().starts_with(c_tasks_probe::OUTPUT)
                    && !placeholders.iter().any(|(k, _)| *k == spelled.as_str()) {
                    let local_name = placeholder_filename(spelled.as_str());
                    let host_file = format_scratch(alloc, format_args!("{task_real}/{}", local_name.0.as_str()));
                    placeholders.push((spelled.as_str(), host_file));
                }
            }
        }

        // Build canonical argv executed by pinned `clang-23` from structural segments so literal
        // sentinel text like `-DROOT="$OUT_DIR"` is preserved verbatim.
        let mut owned_args = Scratch::with_capacity(probe.exec_args.len());
        // Pin Clang's builtin resource directory explicitly to the shelf since `argv[0]` carries
        // the requested compiler spelling (`cc`, `c++`, `gcc`, etc.) rather than `<shelf>/bin/clang-23`.
        let resource_dir = format_scratch(alloc, format_args!("{}/lib/clang/23", self.shelf_dir.as_str()));

        let sdk_str = self.sdk_dir.as_ref().map(OwnString::as_str);
        for segs in probe.exec_args.iter() {
            let rendered = render_segments(segs.as_slice(), task_real, sdk_str, placeholders.as_slice())?;
            owned_args.push(rendered);
        }
        let mut arg_refs = Scratch::with_capacity(owned_args.len() + 7);
        if matches!(probe.row.program.as_str(), "c++" | "clang++" | "g++") {
            arg_refs.push("--driver-mode=g++");
        }
        arg_refs.extend_from_slice(&["-fintegrated-cc1", "--no-default-config", "-resource-dir", resource_dir.0.as_str()]);
        // Canonicalization refuses explicit sysroot flags. Place the implicit
        // root before guest arguments so neither "--" nor an option operand
        // such as "-D --sysroot" can consume or suppress it.
        if let Some(sdk) = sdk_str {
            arg_refs.extend_from_slice(&["-isysroot", sdk]);
        }
        arg_refs.extend_from_iter(owned_args.iter().map(|arg| arg.0.as_str()));

        // Build strictly ascending environment (`CLANG_ENV` + synchronized `SOURCE_DATE_EPOCH`).
        let mut owned_env = Scratch::with_capacity(probe.exec_env.len());
        for (k, segs) in probe.exec_env.iter() {
            let value = render_segments(segs.as_slice(), task_real, sdk_str, placeholders.as_slice())?;
            owned_env.push((k.as_str(), value));
        }
        // Always give Clang its own confined output directory as `TMPDIR` (ambient host `TMPDIR`
        // values are intentionally excluded from `CLANG_ENV` / `ProbeKey` for machine independence).
        let mut env_refs = Scratch::with_capacity(owned_env.len() + 2);
        env_refs.extend_from_iter(owned_env.iter().map(|(key, value)| (*key, value.0.as_str())));
        env_refs.push(("TMPDIR", task_real));
        let epoch_clock = resolve_source_date_epoch(&mut env_refs);
        env_refs.sort_unstable_by(|a, b| a.0.cmp(b.0));
        let mut previous = None;
        env_refs.retain_mut(|entry| previous.replace(entry.0) != Some(entry.0));

        // Build hermetic roots: shelf (Tree), optional sdk (Tree), task dir (Output).
        let mut roots_vec = Scratch::with_capacity(3);
        let mut mounts_vec = Scratch::with_capacity(3);
        roots_vec.push(Root { name: "clang shelf", kind: RootKind::Tree { tree: Digest(self.shelf_digest) } });
        mounts_vec.push(Mount { spelling: self.shelf_dir.as_bytes(), root: RootId(0) });
        if let (Some(sdk_dir), Some(sdk_digest)) = (sdk_str, self.sdk_digest) {
            let id = RootId::from_index(roots_vec.len()).map_err(|e| own_fmt(format_args!("too many roots: {e:?}"), alloc))?;
            roots_vec.push(Root { name: "sdk", kind: RootKind::Tree { tree: Digest(sdk_digest) } });
            mounts_vec.push(Mount { spelling: sdk_dir.as_bytes(), root: id });
        }
        let out_id = RootId::from_index(roots_vec.len()).map_err(|e| own_fmt(format_args!("too many roots: {e:?}"), alloc))?;
        roots_vec.push(Root { name: "c-probe output", kind: RootKind::Output });
        mounts_vec.push(Mount { spelling: task_real.as_bytes(), root: out_id });
        let roots = Roots::new(roots_vec.as_slice()).map_err(|e| own_fmt(format_args!("c-probe roots refused: {e:?}"), alloc))?;

        let spawner = self
            .io
            .need_host()
            .and_then(|h| h.spawner())
            .map_err(|m| own_fmt(format_args!("c-probe spawner: {}", m.capability), alloc))?;
        let driver_clock = self
            .io
            .need_clock()
            .map_err(|m| own_fmt(format_args!("c-probe clock: {}", m.capability), alloc))?;
        let hermetic = Hermetic::new(HermeticCapOpts { spawner, clock: driver_clock });
        let (cx, run_rem) = self.make_cx(bound, clock, probe_began, "before clang execution", alloc)?;

        let exec_path = self.clang_path.as_str();
        let spec = HermeticSpec::new(HermeticOpts {
            program: Program::Stored { name: "clang-23", digest: Digest(self.shelf_digest), path: exec_path },
            args: arg_refs.as_slice(),
            env: env_refs.as_slice(),
            roots,
            mounts: mounts_vec.as_slice(),
            cwd: task_real,
            helpers: &[],
            helper_folders: &[],
            channels: &[],
            clock: epoch_clock,
            seed: 0,
            budget: Budget { cpu: run_rem, memory: PROBE_MEMORY_BYTES, steps: None },
            deadline: Deadline::after(clock.now().since_start(), run_rem),
            streams: HermeticStreams { stdout: Capture::Keep { most: PROBE_MOST_STREAM }, stderr: Capture::Keep { most: PROBE_MOST_STREAM } },
            level: Level::Inputs,
            report: ReportSpec::WholeRoots,
        })
        .map_err(|e| own_fmt(format_args!("c-probe spec refused: {:?} ({:?})", e.fault, e.rule), alloc))?;
        // Re-hash the Linux ELF runtime closure under `cx` immediately before launching to ensure
        // `/run/current-system` or host shared libraries did not switch since `probe.answerer_id`
        // was computed. `verified.exec` itself is already a kernel-sealed immutable `memfd`.
        let pre_id = self.live_strategy_id(&cx, alloc)?;
        if pre_id != probe.answerer_id {
            return Err(GuardedString::from_str_in("host runtime closure changed before probe execution (rule 21)", alloc));
        }
        let spec = spec
            .with_arg0(probe.row.program.as_str())
            .with_verified_exec(&verified.exec);

        let ran = hermetic.run(&cx, &spec, &ProbeFiles, alloc).map_err(|e| {
            if let Fault::Stopped(HermeticStop::Stream { stream, most }) = e.fault {
                own_fmt(format_args!("{STREAM_OVERFLOW_PREFIX} {:?} exceeded {} bytes", stream, most), alloc)
            } else {
                own_fmt(format_args!("c-probe hermetic run failed: {:?} ({:?})", e.fault, e.rule), alloc)
            }
        })?;

        let held = guard(ran, alloc);
        let ran = &held.0;
        let (post_cx, _) = self.make_cx(bound, clock, probe_began, "before post-exec runtime closure revalidation", alloc)?;
        let post_id = self.live_strategy_id(&post_cx, alloc)?;
        if post_id != probe.answerer_id {
            return Err(GuardedString::from_str_in("host runtime closure changed during probe execution (rule 21)", alloc));
        }

        let code = match ran.exit {
            Exit::Exited(code) => code,
            Exit::Signaled(sig) => return Err(own_fmt(format_args!("c-probe clang-23 killed by signal {sig}"), alloc)),
        };

        let raw_out = core::str::from_utf8(ran.stdout.as_slice())
            .map_err(|e| own_fmt(format_args!("c-probe stdout is not UTF-8: {e}"), alloc))?;
        let raw_err = core::str::from_utf8(ran.stderr.as_slice())
            .map_err(|e| own_fmt(format_args!("c-probe stderr is not UTF-8: {e}"), alloc))?;

        // Normalize host paths back to canonical placeholders (longest match first) while escaping
        // literal `$` -> `$$` so literal `$OUT_DIR`/`$IN0.c` in Clang output round-trip verbatim
        // through `CanonicalProbe::unspell` and `<shelf>/bin` (`InstalledDir:`) never leaks `$HOME`.
        // Driver diagnostics already carry the requested compiler spelling natively via `with_arg0`,
        // so user-produced preprocessor output (e.g. `clang-23: marker`) is never rewritten.
        let requested = probe.row.program.as_str();
        let placeholder_pairs = || placeholders.iter().map(|(key, path)| (*key, path.0.as_str()));
        let stdout = normalize_reply(raw_out, requested, self.clang_path.as_str(), self.shelf_dir.as_str(), task_real, sdk_str, placeholder_pairs());
        let stderr = normalize_reply(raw_err, requested, self.clang_path.as_str(), self.shelf_dir.as_str(), task_real, sdk_str, placeholder_pairs());
        Ok(ProbeAnswer { code, stdout, stderr })
    }
}

/// Stable placeholder replacing host clang shelf root paths (e.g. `InstalledDir: $CLANG_SHELF/bin`).
#[cfg(any(target_os = "linux", test))]
const CLANG_SHELF: &str = "$CLANG_SHELF";

#[cfg(any(target_os = "linux", test))]
#[expect(clippy::too_many_arguments, reason = "explicit host-root normalization arguments")]
fn normalize_reply<'a, 'p>(
    raw: &str,
    requested_program: &'p str,
    clang_path: &'p str,
    shelf_dir: &'p str,
    task_dir: &'p str,
    sdk_dir: Option<&'p str>,
    placeholders: impl Iterator<Item = (&'p str, &'p str)>,
) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut rev_pairs = Scratch::new();
    rev_pairs.extend_from_iter(placeholders.map(|(spelled, host_file)| (host_file, spelled)));
    let driver_name = if requested_program.is_empty() { "clang-23" } else { requested_program };
    rev_pairs.push((clang_path, driver_name));
    rev_pairs.push((shelf_dir, CLANG_SHELF));
    rev_pairs.push((task_dir, OUT_DIR));
    if let Some(sdk) = sdk_dir {
        rev_pairs.push((sdk, SDKROOT));
    }
    rev_pairs.sort_unstable_by(|a, b| b.0.len().cmp(&a.0.len()));
    replace_pairs_escape_dollar(raw, rev_pairs.as_slice())
}

#[cfg(target_os = "linux")]
fn render_segments<'a>(
    segs: &[Segment<'_>],
    task_dir: &str,
    sdk_dir: Option<&str>,
    placeholders: &[(&str, Guarded<'a, String>)],
) -> Result<Guarded<'a, String>, GuardedString<'a>> using alloc: Alloc<'a> {
    let mut out = guard(String::new(), alloc);
    for seg in segs {
        match seg {
            Segment::Literal(lit) => out.0.push_str(lit.as_str()),
            Segment::OutDir => out.0.push_str(task_dir),
            Segment::SdkRoot => match sdk_dir {
                Some(sdk) => out.0.push_str(sdk),
                None => {
                    return Err(GuardedString::from_str_in(
                        "c-probe references SDKROOT without a configured SDK root (rule 3)",
                        alloc,
                    ));
                }
            },
            Segment::Mount => out.0.push_str("/package"),
            Segment::Placeholder(spelled) => {
                if let Some((_, host_file)) = placeholders.iter().find(|(key, _)| *key == spelled.as_str()) {
                    out.0.push_str(host_file.0.as_str());
                } else {
                    return Err(own_fmt(format_args!("unbound c-probe placeholder `{}`", spelled.as_str()), alloc));
                }
            }
        }
    }
    Ok(out)
}

/// Creates a crash- and PID-reuse-safe per-probe task folder under `work_root`, mixing wall-clock
/// nanoseconds with `pid` and `PROBE_SEQ` and retrying on `FsKind::Exists` so stale directories
/// left by prior crashes never abort a valid probe.
#[cfg(any(target_os = "linux", test))]
fn make_unique_task_dir<'a>(
    work_root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    clock: &bstd::clock::Clock,
    cx: &bstd::cx::Cx,
) -> Result<(Guarded<'a, String>, bstd::path::Path, bstd::fs::Dir<bstd::fs::ReadWrite>), GuardedString<'a>>
using alloc: Alloc<'a>
{
    let wall = clock.wall().as_ns();
    let pid = process::id();
    for _ in 0..32u32 {
        let seq = PROBE_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir_name = format_scratch(alloc, format_args!("p-{pid}-{wall:x}-{seq}"));
        let task_rel = bstd::path::Path::new(dir_name.0.as_str())
            .map_err(|e| own_fmt(format_args!("invalid c-probe task dir `{}`: {e}", dir_name.0.as_str()), alloc))?;
        match work_root.make_dir(cx, &task_rel, bstd::fs::Durable::No) {
            Ok(dir) => return Ok((dir_name, task_rel, dir)),
            Err(e) if e.kind == bstd::fs::FsKind::Exists => continue,
            Err(e) => return Err(own_fmt(format_args!("create probe dir: {e}"), alloc)),
        }
    }
    Err(GuardedString::from_str_in("create probe dir: exhausted unique task directory attempts", alloc))
}

#[cfg(target_os = "linux")]
fn placeholder_filename<'a>(spelled: &str) -> Guarded<'a, String> using alloc: Alloc<'a> {
    if let Some(rest) = spelled.strip_prefix(c_tasks_probe::INPUT) {
        format_scratch(alloc, format_args!("in{rest}"))
    } else if let Some(rest) = spelled.strip_prefix(c_tasks_probe::OUTPUT) {
        format_scratch(alloc, format_args!("out{rest}"))
    } else {
        guard(String::from_str("file"), alloc)
    }
}

#[cfg(any(target_os = "linux", test))]
fn replace_pairs_escape_dollar<'a>(text: &str, pairs: &[(&str, &str)]) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut out = GuardedString::with_capacity(text.len());
    let mut at = 0usize;
    'scan: while let Some(rest) = text.get(at..) {
        if rest.is_empty() {
            break;
        }
        for (from, to) in pairs.iter().copied() {
            if !from.is_empty() && rest.starts_with(from) {
                out.push_str(to);
                at += from.len();
                continue 'scan;
            }
        }
        if let Some(ch) = rest.chars().next() {
            if ch == '$' {
                out.push_str("$$");
            } else {
                out.push(ch);
            }
            at += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

fn own_fmt<'a>(args: fmt::Arguments<'_>, alloc: Alloc<'a>) -> GuardedString<'a> {
    let mut out = GuardedString::new_in(alloc);
    if fmt::write(&mut out, args).is_err() {
        out.push_str(" [c-probe diagnostic formatting failed]");
    }
    out
}

#[cfg(target_os = "linux")]
fn path_utf8<'a>(path: &Path, shared: SharedAlloc<'static>, alloc: Alloc<'a>) -> Result<SharedStr, GuardedString<'a>> {
    match path.to_str() {
        Some(s) => Ok(OwnString::from_str_in(s, shared)),
        None => Err(own_fmt(format_args!("{}: path is not UTF-8", path.display()), alloc)),
    }
}

#[cfg(test)]
mod tests {
    use crate::TestValue as _;
    #[cfg(target_os = "linux")]
    use std::path::Path;
    #[cfg(target_os = "linux")]
    use std::sync::Arc;

    use blaze_build_script::c_tasks_probe::{self, ProbeAnswerer, Spawn, resolve};
    #[cfg(target_os = "linux")]
    use blaze_build_script::c_tasks_probe::{Answer, Table};
    use blaze_build_script::facts::{CcProbeSubject, cc_probe_subject, parse_cc_probe_subject};
    use blaze_build_script::guarded::{GuardedString, GuardedVec};
    use blaze_build_script::toolchain::clang_pin;
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    use blaze_own::ToOwnedIn;
    use blaze_pins::CLANG_JSON;

    #[cfg(target_os = "linux")]
    use super::{HermeticClangProbe, OwnString};
    use super::{
        CProbeSetting, CProbeStore as _, CacheAdapter, MemCProbeStore, c_probe_reply_now,
        open_command_c_probes_in, resolve_source_date_epoch,
    };

    /// Differential test (Rule 25 + D174): requires the unpacked Linux ARM64 `clang-23` shelf
    /// (`cargo test -p blaze-proc-macro --lib -- --ignored hermetic_clang_probe`). Fails hard if
    /// the shelf is absent instead of returning Ok without running assertions.
    #[cfg(target_os = "linux")]
    #[test]
    #[ignore = "requires unpacked Linux ARM64 clang-23 shelf; run with --ignored"]
    fn hermetic_clang_probe_matches_linux_arm64_corpus_and_answers_novel_flags() {
        assert!(cfg!(all(target_os = "linux", target_arch = "aarch64")), "differential test requires Linux ARM64");
        let host = "aarch64-unknown-linux-gnu";
        let home = std::env::var("HOME").required("HOME must be set");
        let alloc = blaze_own::testing::heap().alloc();
        let pin = clang_pin(CLANG_JSON, host).required("linux arm64 pin");
        let mut pin_hex = [0; 64];
        let pin_hex = blaze_hex::encode_array_str(&pin.sha256, &mut pin_hex);
        let shelf = Path::new(&home).join(crate::native_setting::SHELF_DIR).join(pin_hex);
        assert!(shelf.join("bin/clang-23").is_file(), "expected unpacked shelf binary at {}", shelf.join("bin/clang-23").display());
        let work_name = format!("blaze-cprobe-diff-{}", std::process::id());
        let work_parent = std::env::temp_dir();
        let work = work_parent.join(&work_name);
        let (_, shelf_cap) = crate::record::native_world(&shelf).required("shelf world");
        let (work_io, work_parent_cap) = crate::record::native_world(&work_parent).required("work world");
        let elf_rec_rel = bstd::path::Path::new(&format!("{work_name}/elf-inodes-v1")).required("elf rec rel");
        let elf_rec_cap = work_parent_cap.subdir(&elf_rec_rel);
        let answerer = HermeticClangProbe::from_shelf_dir(
            work_io,
            shelf_cap,
            work_parent_cap,
            Some(elf_rec_cap),
            &work_name,
            &shelf,
            host,
            None,
            work.clone(),
            blaze_own::testing::heap().shared(),
            alloc,
        )
        .required("open hermetic probe");
        let store = Arc::new(MemCProbeStore::new_in(blaze_own::testing::heap().shared()));
        let cache = CacheAdapter(store.as_ref());

        let raw_json = blaze_pins::CLANG_ANSWERS_JSON;
        let table = Table::parse(raw_json.as_bytes(), alloc).required("table parses");
        let flag_src: &[u8] = b"int main(void) { return 0; }";
        let flag_sha = blaze_sha256::digest(flag_src);
        let mut flag_hex = [0; 64];
        let flag_hex = blaze_hex::encode_array_str(&flag_sha, &mut flag_hex);
        let family_src: &[u8] = b"#ifdef __clang__\n#pragma message \"clang\"\n#endif\n\n#ifdef __GNUC__\n#pragma message \"gcc\"\n#endif\n\n#ifdef __EMSCRIPTEN__\n#pragma message \"emscripten\"\n#endif\n\n#ifdef __VXWORKS__\n#pragma message \"VxWorks\"\n#endif\n";
        let family_sha = blaze_sha256::digest(family_src);
        let mut family_hex = [0; 64];
        let family_hex = blaze_hex::encode_array_str(&family_sha, &mut family_hex);

        let mut checked = 0usize;
        for row in table.rows() {
            if row.clang.as_str() != pin_hex {
                continue;
            }
            let Answer::Known { code, stdout, stderr } = &row.answer else { continue };
            let out_dir = "/target/debug/build/diff-1/out";
            let mut spawned_args: std::vec::Vec<std::string::String> = std::vec::Vec::new();
            let mut file_map: std::vec::Vec<(std::string::String, [u8; 32], &[u8])> = std::vec::Vec::new();
            for arg in row.args.iter() {
                let s = arg.as_str();
                if let Some((_, sha_hex)) = row.files.iter().find(|(k, _)| k.as_str() == s) {
                    let bytes: &[u8] = if sha_hex.as_str() == flag_hex {
                        flag_src
                    } else if sha_hex.as_str() == family_hex {
                        family_src
                    } else {
                        panic!("unknown source sha {sha_hex}");
                    };
                    let rel = with alloc = alloc {
                        super::placeholder_filename(s).0.as_str().to_owned()
                    };
                    let sha = blaze_sha256::digest(bytes);
                    spawned_args.push(format!("{out_dir}/{rel}"));
                    file_map.push((rel, sha, bytes));
                } else if s.starts_with(c_tasks_probe::OUTPUT) {
                    with alloc = alloc {
                        let rel = super::placeholder_filename(s);
                        spawned_args.push(format!("{out_dir}/{}", rel.0.as_str()));
                    }
                } else {
                    spawned_args.push(s.to_owned());
                }
            }
            let arg_refs: std::vec::Vec<&str> = spawned_args.iter().map(std::string::String::as_str).collect();
            let env_refs: std::vec::Vec<(&str, &str)> = row.env.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
            let sp = Spawn {
                program: row.program.as_str(),
                args: &arg_refs,
                env: &env_refs,
                out_dir,
                sdk: "",
                mount: "/package",
                sdk_id: "",
                stdin: &[],
            };
            let file_dig = |rel: &str| file_map.iter().find(|(r, _, _)| r == rel).map(|(_, d, _)| *d);
            let mut file_bytes = |rel: &str| file_map.iter().find(|(r, _, _)| r == rel).map(|(_, _, b)| *b);
            let resolved = resolve(&answerer, &cache, &pin.sha256, &sp, file_dig, &mut file_bytes, alloc)
                .unwrap_or_else(|e| panic!("hermetic probe failed for {:?}: {e}", row.args));

            let raw_cached = store.get(&resolved.key, alloc).required("read cache").required("cached");
            let canonical = c_tasks_probe::decode_answer(raw_cached.as_slice(), alloc).required("decode");
            assert_eq!(canonical.code, *code, "code mismatch for {:?}", row.args);
            // Legacy `tools/pins/answers/clang.json` rows were captured with `argv[0] = clang-23`;
            // live hermetic probes pass the requested compiler spelling (`cc`, `c++`, etc.) as
            // `argv[0]` natively, so compare stderr after translating the legacy corpus prefix.
            let legacy_stderr: std::string::String = stderr
                .as_str()
                .split_inclusive('\n')
                .map(|line| match line.strip_prefix("clang-23:") {
                    Some(rest) => format!("{}:{rest}", row.program.as_str()),
                    None => line.to_owned(),
                })
                .collect();
            assert_eq!(canonical.stdout.as_str(), stdout.as_str(), "stdout mismatch for {:?}", row.args);
            assert_eq!(canonical.stderr.as_str(), legacy_stderr.as_str(), "stderr mismatch for {:?}", row.args);
            if row.args.len() == 1 && row.args[0].as_str() == "-?" {
                let want_prefix = format!("{}: error:", row.program.as_str());
                assert!(
                    canonical.stderr.as_str().starts_with(want_prefix.as_str()),
                    "diagnostic must preserve requested driver spelling `{want_prefix}` natively via argv[0], got: {}",
                    canonical.stderr.as_str()
                );
            }

            let empty_sdk = blaze_build_script::facts::sdk_id_digest("");
            let aid = answerer.id(alloc).required("answerer id");
            let subject = with alloc = alloc { cc_probe_subject(&aid, &pin.sha256, &empty_sdk, &resolved.key) };
            assert_eq!(
                parse_cc_probe_subject(subject.as_str()),
                Some(CcProbeSubject { answerer: aid, clang: pin.sha256, sdk: empty_sdk, key: resolved.key })
            );
            assert_eq!(
                c_probe_reply_now(subject.as_str(), &aid, &pin.sha256, &empty_sdk, Some(store.as_ref()), alloc),
                Ok(Some(Some(resolved.canonical_digest)))
            );
            checked += 1;
        }
        assert!(checked >= 27, "expected >= 27 Linux ARM64 rows checked, got {checked}");

        // User-produced preprocessor stdout beginning with `clang-23:` must NEVER be rewritten
        // because driver diagnostics get the requested `argv[0]` natively at launch.
        {
            let marker_src: &[u8] = b"clang-23: marker\n#pragma message \"clang\"\n";
            let marker_sha = blaze_sha256::digest(marker_src);
            let marker_out = "/target/debug/build/marker-1/out";
            let marker_path = format!("{marker_out}/1detect_compiler_family.c");
            let marker_args = ["-E", marker_path.as_str()];
            let sp_marker = Spawn {
                program: "cc",
                args: &marker_args,
                env: &[],
                out_dir: marker_out,
                sdk: "",
                mount: "/package",
                sdk_id: "",
                stdin: &[],
            };
            let dig = |rel: &str| (rel == "1detect_compiler_family.c").then_some(marker_sha);
            let mut bytes = |rel: &str| (rel == "1detect_compiler_family.c").then_some(marker_src);
            let res = resolve(&answerer, &cache, &pin.sha256, &sp_marker, dig, &mut bytes, alloc)
                .required("marker family probe");
            assert_eq!(res.answered.code, 0);
            assert!(
                res.answered.stdout.as_str().lines().any(|line| line == "clang-23: marker"),
                "user-produced stdout line `clang-23: marker` must stay untouched, got:\n{}",
                res.answered.stdout.as_str()
            );
        }

        // Novel flags + nonzero SOURCE_DATE_EPOCH (proves ClockSpec::Fixed agrees with env!).
        for (extra_flag, env) in [
            ("-Wshadow", &[("SOURCE_DATE_EPOCH", "1700000000")][..]),
            ("-Wuninitialized", &[][..]),
            ("-ffile-prefix-map=/workspace/vendored/aws-lc-sys=", &[][..]),
        ] {
            let out_dir = "/target/debug/build/novel-1/out";
            let args = [
                "-O0",
                "-ffunction-sections",
                "-fdata-sections",
                "-fPIC",
                "--target=aarch64-unknown-linux-gnu",
                "-Wall",
                "-Wextra",
                extra_flag,
                "-Wno-unused-command-line-argument",
                "-o",
                "/target/debug/build/novel-1/out/flag_check",
                "-c",
                "/target/debug/build/novel-1/out/flag_check.c",
            ];
            let sp = Spawn {
                program: "cc",
                args: &args,
                env,
                out_dir,
                sdk: "",
                mount: "/workspace/vendored/aws-lc-sys",
                sdk_id: "",
                stdin: &[],
            };
            let file_dig = |rel: &str| (rel == "flag_check.c").then_some(flag_sha);
            let mut file_bytes = |rel: &str| (rel == "flag_check.c").then_some(flag_src);
            let resolved = resolve(&answerer, &cache, &pin.sha256, &sp, file_dig, &mut file_bytes, alloc)
                .unwrap_or_else(|e| panic!("novel probe {extra_flag} failed: {e}"));
            assert_eq!(resolved.answered.code, 0, "{extra_flag}: {:?}", resolved.answered);
            assert_eq!(resolved.answered.stderr.as_str(), "", "{extra_flag}: {:?}", resolved.answered);
        }
        let _ = std::fs::remove_dir_all(&work);
    }

    /// Rule 23 selective invalidation + active `(answerer_id, clang_sha256)` revalidation +
    /// missing-shelf refusal + nonzero `SOURCE_DATE_EPOCH` parsing (runs on every host).
    #[test]
    fn selective_c_probe_invalidation_and_active_identity_checks() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc { selective_c_probe_invalidation_and_active_identity_checks_inner(); }
    }

    fn selective_c_probe_invalidation_and_active_identity_checks_inner() using alloc: blaze_own::Alloc<'_> {
        use blaze_build_script::c_tasks_probe::{ProbeAnswer, encode_answer};

        struct StubAnswerer;
        impl ProbeAnswerer for StubAnswerer {
            fn id<'a>(&self, _alloc: blaze_own::Alloc<'a>) -> Result<blaze_ids::ContentId, GuardedString<'a>> {
                Ok(blaze_ids::ContentId::of("stub-cprobe-selective-test", b"1"))
            }
            fn answer<'a, 'b>(
                &self,
                probe: &blaze_build_script::c_tasks_probe::CanonicalProbe<'_, '_>,
                _input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
                alloc: blaze_own::Alloc<'a>,
            ) -> Result<ProbeAnswer<'a>, GuardedString<'a>> {
                Ok(ProbeAnswer {
                    code: 0,
                    stdout: GuardedString::new_in(alloc),
                    stderr: GuardedString::from_str_in(probe.row.args.last().map_or("", |s| s.as_str()), alloc),
                })
            }
        }

        let store = MemCProbeStore::new_in(blaze_own::testing::heap().shared());
        let cache = CacheAdapter(&store);
        let pin = [7u8; 32];
        let src = b"int main(void) { return 0; }";
        let sha = blaze_sha256::digest(src);
        let dig = |r: &str| (r == "flag_check.c").then_some(sha);
        let mut bytes = |r: &str| (r == "flag_check.c").then_some(src.as_slice());

        let args_a = ["-c", "-Wshadow", "/out/flag_check.c", "-o", "/out/flag_check.o"];
        let args_b = ["-c", "-Wuninitialized", "/out/flag_check.c", "-o", "/out/flag_check.o"];
        let sp_a = Spawn { program: "cc", args: &args_a, env: &[], out_dir: "/out", sdk: "", mount: "/package", sdk_id: "", stdin: &[] };
        let sp_b = Spawn { program: "cc", args: &args_b, env: &[], out_dir: "/out", sdk: "", mount: "/package", sdk_id: "", stdin: &[] };

        let res_a = resolve(&StubAnswerer, &cache, &pin, &sp_a, dig, &mut bytes, alloc).required("probe A");
        let res_b = resolve(&StubAnswerer, &cache, &pin, &sp_b, dig, &mut bytes, alloc).required("probe B");
        let sdk_a = blaze_build_script::facts::sdk_id_digest("macos-sdk-15.2");
        let stub_id = StubAnswerer.id(alloc).required("stub id");
        let subj_a = cc_probe_subject(&stub_id, &pin, &sdk_a, &res_a.key);
        let subj_b = cc_probe_subject(&stub_id, &pin, &sdk_a, &res_b.key);

        assert_eq!(c_probe_reply_now(subj_a.as_str(), &stub_id, &pin, &sdk_a, Some(&store), alloc), Ok(Some(Some(res_a.canonical_digest))));
        assert_eq!(c_probe_reply_now(subj_b.as_str(), &stub_id, &pin, &sdk_a, Some(&store), alloc), Ok(Some(Some(res_b.canonical_digest))));

        // Upgrading clang pin, answerer id, or macOS SDK invalidates recorded probe reads even
        // though the old record file still exists on disk.
        let new_pin = [8u8; 32];
        assert_eq!(c_probe_reply_now(subj_a.as_str(), &stub_id, &new_pin, &sdk_a, Some(&store), alloc), Ok(Some(None)));
        let new_answerer = blaze_ids::ContentId::of("stub-cprobe-selective-test", b"2");
        assert_eq!(c_probe_reply_now(subj_a.as_str(), &new_answerer, &pin, &sdk_a, Some(&store), alloc), Ok(Some(None)));
        let new_sdk = blaze_build_script::facts::sdk_id_digest("macos-sdk-15.4");
        assert_eq!(c_probe_reply_now(subj_a.as_str(), &stub_id, &pin, &new_sdk, Some(&store), alloc), Ok(Some(None)));

        // Store read failures (I/O, permission, deadline) must propagate as Err instead of
        // silently downgrading to a cache miss in both `c_probe_reply_now` and `fact_now_with_probes`.
        struct FailingCProbeStore;
        impl super::CProbeStore for FailingCProbeStore {
            fn get<'a>(&self, key: &blaze_build_script::c_tasks_probe::ProbeKey, _alloc: blaze_own::Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, super::CProbeStoreError> {
                Err(super::CProbeStoreError::Twice(*key))
            }
            fn put(&self, key: &blaze_build_script::c_tasks_probe::ProbeKey, _bytes: &[u8]) -> Result<(), super::CProbeStoreError> {
                Err(super::CProbeStoreError::Twice(*key))
            }
        }
        let store_err = c_probe_reply_now(subj_a.as_str(), &stub_id, &pin, &sdk_a, Some(&FailingCProbeStore), alloc)
            .expect_err("store read failure must propagate from c_probe_reply_now");
        assert!(store_err.as_str().contains("already held"), "unexpected store error: {store_err}");
        let failing_probes = super::CScriptProbes {
            answerer: blaze_own::Arc::new_in(StubAnswerer, blaze_own::testing::heap().shared()),
            #[cfg(target_os = "linux")]
            hermetic: None,
            records: blaze_own::Arc::new_in(FailingCProbeStore, blaze_own::testing::heap().shared()),
            sdk_dir: blaze_own::Arc::from_str_in("", blaze_own::testing::heap().shared()),
            sdk_id: blaze_own::Arc::from_str_in("macos-sdk-15.2", blaze_own::testing::heap().shared()),
            sdk_digest: sdk_a,
            clang_sha256: pin,
        };
        let fact_store_err = crate::fact_pins::fact_now_with_probes(subj_a.as_str(), None, Some(&failing_probes), alloc)
            .expect_err("store read failure must propagate from fact_now_with_probes");
        assert!(fact_store_err.as_str().contains("already held"), "unexpected fact_now store error: {fact_store_err}");

        // Mutating ONLY probe A's cached record invalidates A and leaves B intact.
        let mut mutated = crate::guarded::Scratch::new();
        encode_answer(
            &ProbeAnswer { code: 1, stdout: GuardedString::new_in(alloc), stderr: GuardedString::from_str_in("error: unsupported", alloc) },
            &mut mutated,
        );
        store.overwrite(res_a.key, mutated.as_slice());

        assert_ne!(
            c_probe_reply_now(subj_a.as_str(), &stub_id, &pin, &sdk_a, Some(&store), alloc),
            Ok(Some(Some(res_a.canonical_digest))),
            "mutated probe A must invalidate its asking script"
        );
        assert_eq!(
            c_probe_reply_now(subj_b.as_str(), &stub_id, &pin, &sdk_a, Some(&store), alloc),
            Ok(Some(Some(res_b.canonical_digest))),
            "unrelated probe B must remain valid"
        );

        // Unsupported host returns Unavailable immediately with zero shelf I/O; on a supported host
        // with an absent shelf, setup uses the command's existing `bstd::fs::Fs` capability (zero
        // synchronous std::fs) and the first probe miss fails loudly naming the missing clang-23
        // shelf binary.
        let empty_home = std::env::temp_dir().join(format!("blaze-cprobe-empty-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&empty_home);
        let (tmp_io, tmp_dir) = crate::record::native_world(&std::env::temp_dir()).required("tmp world");
        let _ = &tmp_dir;
        let tmp_fs = tmp_io.fs().required("tmp fs");
        let tmp_cx = tmp_io.cx(super::Duration::from_secs(5), bstd::mem::TASK_FRAME).required("tmp cx");
        let unsupported = open_command_c_probes_in(&tmp_cx, &tmp_fs, &empty_home.to_string_lossy(), "riscv64-unknown-linux-gnu", None, blaze_own::testing::heap().shared(), alloc);
        assert!(matches!(unsupported, CProbeSetting::Unavailable(_)), "unsupported host must return Unavailable");
        // Opening a native world over a non-directory file must fail loudly (ENOTDIR), while a
        // not-yet-created directory is allowed (matching `blaze-core` lazy folder creation on a
        // fresh `$HOME`) and refuses `lock_exclusive` until the directory exists.
        let not_a_dir = std::env::temp_dir().join(format!("blaze-cprobe-notdir-{}", std::process::id()));
        std::fs::write(&not_a_dir, b"file").required("write non-dir file");
        assert!(crate::record::native_world(&not_a_dir).is_err(), "native_world over regular file must fail");
        let _ = std::fs::remove_file(&not_a_dir);
        let (lazy_io, lazy_dir) = crate::record::native_world(&empty_home).required("native_world over not-yet-created root");
        let lazy_cx = lazy_io.cx(super::Duration::from_secs(5), bstd::mem::TASK_FRAME).required("lazy cx");
        let lazy_lock_path = bstd::path::Path::new("sub/.repair.lock").required("lazy lock path");
        assert!(
            lazy_dir.lock_exclusive(&lazy_cx, &lazy_lock_path).is_err(),
            "lock_exclusive must fail with ENOENT while root directory does not exist"
        );
        std::fs::create_dir_all(&empty_home).required("create empty home");
        let lazy_held = lazy_dir.lock_exclusive(&lazy_cx, &lazy_lock_path).required("lock_exclusive after root created");
        lazy_held.unlock(&lazy_cx).required("unlock lazy lock");
        let _ = std::fs::remove_dir_all(&empty_home);
        let mkdir_all = |p: &std::path::Path| std::fs::create_dir_all(p);
        mkdir_all(&empty_home).required("recreate clean empty home");
        #[cfg(target_os = "linux")]
        {
            let x64_ready = open_command_c_probes_in(&tmp_cx, &tmp_fs, &empty_home.to_string_lossy(), "x86_64-unknown-linux-gnu", None, blaze_own::testing::heap().shared(), alloc);
            assert!(matches!(x64_ready, CProbeSetting::Ready(_)), "x86_64-unknown-linux-gnu must be Ready");
            let missing = open_command_c_probes_in(&tmp_cx, &tmp_fs, &empty_home.to_string_lossy(), "aarch64-unknown-linux-gnu", None, blaze_own::testing::heap().shared(), alloc);
            let CProbeSetting::Ready(missing_probes) = missing else {
                panic!("supported host setup must defer shelf check until first probe miss");
            };
            // Verify `open_command_c_probes` opens `DirStore::build_scripts` at `.blaze` so
            // records land at `.blaze/build-script/records/c-probe/<64-hex>` (matching `sweep.rs`).
            let sample_key = blaze_build_script::c_tasks_probe::ProbeKey(blaze_ids::ContentId([0xab; 32]));
            missing_probes.records.put(&sample_key, b"sample-record").required("put sample c-probe");
            let expected_path = empty_home
                .join(blaze_paths::home::BUILD_SCRIPT)
                .join("records/c-probe")
                .join(blaze_hex::encode_array_str(&sample_key.0.0, &mut [0; 64]));
            assert!(
                expected_path.is_file(),
                "c-probe store must write directly under {}/records/c-probe/, missing {}",
                blaze_paths::home::BUILD_SCRIPT,
                expected_path.display()
            );
            let err = resolve(&*missing_probes.answerer, &cache, &missing_probes.clang_sha256, &sp_a, dig, &mut bytes, alloc)
                .expect_err("missing shelf must fail loudly on first probe miss");
            assert!(
                err.as_str().contains("not unpacked at")
                    && err.as_str().contains("--offline")
                    && err.as_str().contains("blaze warm-toolchain"),
                "unexpected offline missing-shelf error: {err}"
            );
            // When the shelf directory exists but is missing `bin/clang-23`, `ensure_verified`
            // skips offline fetch refusal and fails loudly naming the missing shelf binary.
            let partial_shelf = crate::clang_shelf::resolve_shelf_paths(
                &empty_home.to_string_lossy(),
                "aarch64-unknown-linux-gnu",
            )
            .required("resolve aarch64 shelf path");
            mkdir_all(Path::new(&partial_shelf.dir)).required("create empty shelf dir");
            let partial_err = resolve(&*missing_probes.answerer, &cache, &missing_probes.clang_sha256, &sp_a, dig, &mut bytes, alloc)
                .expect_err("empty shelf dir without clang-23 must fail loudly");
            assert!(
                partial_err.as_str().contains("missing"),
                "unexpected empty-shelf-dir error: {partial_err}"
            );
        }
        #[cfg(not(target_os = "linux"))]
        {
            let non_linux = open_command_c_probes_in(&tmp_cx, &tmp_fs, &empty_home.to_string_lossy(), "aarch64-apple-darwin", None, blaze_own::testing::heap().shared(), alloc);
            assert!(matches!(non_linux, CProbeSetting::Unavailable(_)), "non-Linux hosts keep pinned-table route");
        }
        let _ = std::fs::remove_dir_all(&empty_home);

        // On Linux, `VerifiedExec::open_and_seal` copies into a kernel-sealed anonymous `memfd`
        // (`F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE`) so neither path replacement
        // nor in-place writes nor direct writes to the fd can ever alter the verified bytes.
        #[cfg(target_os = "linux")]
        {
            let pin_name = format!("blaze-cprobe-sealed-{}.bin", std::process::id());
            let pin_file = std::env::temp_dir().join(&pin_name);
            let pin_rel = bstd::path::Path::new(&pin_name).required("pin rel");
            std::fs::write(&pin_file, b"original-verified-bytes").required("write original");
            let mut hashed = blaze_sha256::Sha256::new();
            let vex = bstd::procs::hermetic::VerifiedExec::open_and_seal(
                &tmp_cx,
                &tmp_dir,
                &pin_rel,
                |chunk| { hashed.update(chunk); },
            )
            .required("open_and_seal VerifiedExec");
            assert_eq!(hashed.finish(), blaze_sha256::digest(b"original-verified-bytes"));
            // In-place write AND atomic path replacement on disk cannot alter the sealed memfd.
            {
                use std::io::Write as _;
                let mut f = std::fs::OpenOptions::new().write(true).open(&pin_file).required("open in-place");
                f.write_all(b"tampered-in-place!").required("write in-place");
            }
            let replacement = std::env::temp_dir().join(format!("blaze-cprobe-sealed-{}.new", std::process::id()));
            std::fs::write(&replacement, b"tampered-replacement-bytes").required("write replacement");
            std::fs::rename(&replacement, &pin_file).required("atomic replace");
            let mut seen = std::vec::Vec::new();
            vex.stream_chunks(&tmp_cx, |chunk| seen.extend_from_slice(chunk)).required("stream sealed memfd");
            assert_eq!(seen.as_slice(), b"original-verified-bytes");
            // Direct write against the sealed memfd is refused by the kernel (`F_SEAL_WRITE`).
            assert!(vex.try_write_for_test(b"evil").is_err(), "sealed memfd must reject writes");
            let _ = std::fs::remove_file(&pin_file);
        }

        // SOURCE_DATE_EPOCH parsing honors nonzero epoch, preserves invalid text for Clang, and
        // passes `HermeticSpec::new` end-to-end via `ClockSpec::InvalidEnv` (while rejecting
        // `InvalidEnv` when `SOURCE_DATE_EPOCH` is valid or absent).
        let bad_clock = {
            let mut env_nz = super::Scratch::new();
            env_nz.push(("SOURCE_DATE_EPOCH", "1700000000"));
            assert_eq!(resolve_source_date_epoch(&mut env_nz), super::ClockSpec::Fixed { unix_secs: 1_700_000_000 });
            let mut env_default = super::Scratch::new();
            assert_eq!(resolve_source_date_epoch(&mut env_default), super::ClockSpec::Fixed { unix_secs: 0 });
            assert_eq!(env_default.len(), 1);
            let mut env_bad = super::Scratch::new();
            env_bad.push(("SOURCE_DATE_EPOCH", "not-a-num"));
            let clock = resolve_source_date_epoch(&mut env_bad);
            assert_eq!(clock, super::ClockSpec::InvalidEnv);
            assert_eq!(env_bad[0].1, "not-a-num", "invalid SOURCE_DATE_EPOCH must be preserved for Clang");
            clock
        };
        let spec_roots_arr = [super::Root { name: "out", kind: super::RootKind::Output }];
        let spec_mounts_arr = [super::Mount { spelling: b"/tmp/out", root: super::RootId(0) }];
        let spec_roots = super::Roots::new(&spec_roots_arr).required("spec roots");
        let make_spec = |env: &[(&str, &str)], clock: super::ClockSpec| -> Result<(), super::Fault> {
            super::HermeticSpec::new(super::HermeticOpts {
                program: super::Program::Stored { name: "clang-23", digest: super::Digest([1; 32]), path: "/tmp/out/clang" },
                args: &["-c"],
                env,
                roots: spec_roots,
                mounts: &spec_mounts_arr,
                cwd: "/tmp/out",
                helpers: &[],
                helper_folders: &[],
                channels: &[],
                clock,
                seed: 0,
                budget: super::Budget { cpu: super::Duration::from_secs(5), memory: 1 << 28, steps: None },
                deadline: super::Deadline::after(super::Duration::ZERO, super::Duration::from_secs(5)),
                streams: super::HermeticStreams { stdout: super::Capture::Keep { most: 4096 }, stderr: super::Capture::Keep { most: 4096 } },
                level: super::Level::Inputs,
                report: super::ReportSpec::WholeRoots,
            })
            .map(|_| ())
            .map_err(|e| e.fault)
        };
        assert!(
            make_spec(&[("SOURCE_DATE_EPOCH", "not-a-num")], bad_clock).is_ok(),
            "HermeticSpec::new must accept ClockSpec::InvalidEnv when SOURCE_DATE_EPOCH is invalid"
        );
        // Leading-zero `SOURCE_DATE_EPOCH=01` must use the exact same parser as `HermeticSpec::new`
        // so it resolves to `ClockSpec::InvalidEnv` and reaches Clang instead of `ClockNotInEnv`.
        let lz_clock = {
            let mut env_lz = super::Scratch::new();
            env_lz.push(("SOURCE_DATE_EPOCH", "01"));
            resolve_source_date_epoch(&mut env_lz)
        };
        assert_eq!(lz_clock, super::ClockSpec::InvalidEnv);
        assert!(
            make_spec(&[("SOURCE_DATE_EPOCH", "01")], lz_clock).is_ok(),
            "HermeticSpec::new must accept leading-zero SOURCE_DATE_EPOCH=01 via ClockSpec::InvalidEnv"
        );
        // Nonempty-stdin and path-qualified compiler invocations must bypass `Fact::CcProbe` and
        // stay on the ordinary compiler route (`Deferred` in check mode, `Executor` in build mode).
        let probe_args = ["-c", "-Wshadow", "-o", "/out/flag_check", "/out/flag_check.c"];
        assert!(matches!(
            crate::spawn_route::route_with_stdin("cc", &probe_args, false, blaze_build_script::CMode::Deferred, true, true),
            crate::spawn_route::Route::Fact(blaze_build_script::facts::Fact::CcProbe { .. })
        ));
        assert!(matches!(
            crate::spawn_route::route_with_stdin("cc", &probe_args, true, blaze_build_script::CMode::Deferred, true, true),
            crate::spawn_route::Route::Deferred
        ));
        assert!(matches!(
            crate::spawn_route::route_with_stdin("cc", &probe_args, true, blaze_build_script::CMode::Built, true, true),
            crate::spawn_route::Route::Executor
        ));
        assert!(matches!(
            crate::spawn_route::route_with_stdin("/opt/gcc/bin/gcc", &probe_args, false, blaze_build_script::CMode::Built, true, true),
            crate::spawn_route::Route::Executor
        ));
        assert!(matches!(
            crate::spawn_route::route_with_stdin("/missing/cc", &probe_args, false, blaze_build_script::CMode::Built, true, true),
            crate::spawn_route::Route::Executor
        ));
        assert_eq!(
            make_spec(&[("SOURCE_DATE_EPOCH", "123")], super::ClockSpec::InvalidEnv),
            Err(super::Fault::ClockNotInEnv),
            "ClockSpec::InvalidEnv must reject valid numeric SOURCE_DATE_EPOCH"
        );
        assert_eq!(
            make_spec(&[], super::ClockSpec::InvalidEnv),
            Err(super::Fault::ClockNotInEnv),
            "ClockSpec::InvalidEnv must reject missing SOURCE_DATE_EPOCH"
        );

        // Native `Dir::lock_exclusive` resolves strictly beneath the opened root descriptor and
        // refuses symbolic links in both intermediate directories and the leaf lock file.
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let lock_root = std::env::temp_dir().join(format!("blaze-cprobe-locksym-{}", std::process::id()));
            let lock_outside = std::env::temp_dir().join(format!("blaze-cprobe-lockout-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&lock_root);
            let _ = std::fs::remove_dir_all(&lock_outside);
            std::fs::create_dir_all(&lock_root).required("lock root");
            std::fs::create_dir_all(&lock_outside).required("lock outside");
            std::os::unix::fs::symlink(&lock_outside, lock_root.join("escape-dir")).required("symlink dir");
            std::os::unix::fs::symlink(lock_outside.join("escaped.lock"), lock_root.join("escape.lock")).required("symlink leaf");
            let (lock_io, lock_dir) = crate::record::native_world(&lock_root).required("lock world");
            let lock_cx = lock_io.cx(super::Duration::from_secs(5), bstd::mem::TASK_FRAME).required("lock cx");
            let sym_dir_path = bstd::path::Path::new("escape-dir/.repair.lock").required("sym dir path");
            assert!(
                lock_dir.lock_exclusive(&lock_cx, &sym_dir_path).is_err(),
                "native lock_exclusive must refuse symlink intermediate directory"
            );
            let sym_leaf_path = bstd::path::Path::new("escape.lock").required("sym leaf path");
            assert!(
                lock_dir.lock_exclusive(&lock_cx, &sym_leaf_path).is_err(),
                "native lock_exclusive must refuse symlink leaf lock file"
            );
            assert!(
                !lock_outside.join(".repair.lock").exists() && !lock_outside.join("escaped.lock").exists(),
                "refused symlink locks must never create files outside native root"
            );
            let ok_path = bstd::path::Path::new("sub/.repair.lock").required("ok path");
            let rec_path = bstd::path::Path::new("sub/rec").required("rec path");
            std::fs::create_dir_all(lock_root.join("sub")).required("create sub");
            std::fs::write(lock_root.join("sub/rec"), b"corrupt-on-old-inode").required("write old inode record");
            let held = lock_dir.lock_exclusive(&lock_cx, &ok_path).required("legitimate lock beneath root");

            // Rename and replace the native world's root directory WHILE `held` is active:
            // protected read & publish through `held` must stay pinned to the exact opened root
            // directory inode holding the flock and NEVER touch the replacement tree.
            let moved_root = std::env::temp_dir().join(format!("blaze-cprobe-lockmoved-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&moved_root);
            std::fs::rename(&lock_root, &moved_root).required("rename lock root while locked");
            std::fs::create_dir_all(lock_root.join("sub")).required("recreate replacement lock root");
            std::fs::write(lock_root.join("sub/rec"), b"sentinel-on-new-inode").required("write new inode sentinel");

            let seen = held
                .read_bounded(&lock_cx, &rec_path, 4096, false, alloc)
                .required("read_bounded under held lock");
            let bstd::fs::BoundedRead::Whole(seen_bytes) = seen else {
                panic!("expected Whole read from locked old inode");
            };
            assert_eq!(
                seen_bytes.as_slice(),
                b"corrupt-on-old-inode",
                "locked read must stay on the locked inode rather than the replacement path"
            );
            held.publish_unsynced(&lock_cx, &rec_path, b"repaired-unsynced-on-old-inode")
                .required("publish_unsynced under held lock");
            held.publish_synced(&lock_cx, &rec_path, b"repaired-on-old-inode")
                .required("publish_synced under held lock");
            assert_eq!(
                std::fs::read(moved_root.join("sub/rec")).required("read old inode"),
                b"repaired-on-old-inode",
                "locked publish must update the locked inode"
            );
            assert_eq!(
                std::fs::read(lock_root.join("sub/rec")).required("read replacement inode"),
                b"sentinel-on-new-inode",
                "locked publish must never modify the replacement root directory"
            );
            held.unlock(&lock_cx).required("unlock legitimate lock");

            // Any subsequent lock attempt on the stale world must also refuse after root replacement.
            let replaced_err = lock_dir
                .lock_exclusive(&lock_cx, &ok_path)
                .err()
                .required("lock_exclusive must refuse after root directory replacement");
            assert!(
                std::format!("{replaced_err}").contains("replaced"),
                "unexpected replaced-root lock error: {replaced_err}"
            );
            let _ = std::fs::remove_dir_all(&moved_root);
            let _ = std::fs::remove_dir_all(&lock_root);
            let _ = std::fs::remove_dir_all(&lock_outside);
        }

        // Lazy verification runs through `bstd::sync::Flight` without holding any lock across
        // filesystem waits; concurrent waiters park on its Signal and honor their own deadline.
        #[cfg(target_os = "linux")]
        {
            let dummy = Arc::new(HermeticClangProbe {
                host: OwnString::from_str_in("aarch64-unknown-linux-gnu", blaze_own::testing::heap().shared()),
                clang_path: OwnString::from_str_in("/nonexistent/clang-23", blaze_own::testing::heap().shared()),
                shelf_dir: OwnString::from_str_in("/nonexistent", blaze_own::testing::heap().shared()),
                shelf_digest: [0u8; 32],
                shelf_mode: crate::clang_shelf::ShelfMode::Offline,
                cert_file: None,
                cert_dir: None,
                heap: blaze_own::testing::heap(),
                sdk_dir: None,
                sdk_digest: None,
                io: tmp_io.clone(),
                shelf_dir_cap: tmp_dir.clone(),
                work_base_dir: tmp_dir.clone(),
                elf_record_dir: None,
                work_rel: OwnString::new_in(blaze_own::testing::heap().shared()),
                work_root: OwnString::from_str_in(&std::env::temp_dir().to_string_lossy(), blaze_own::testing::heap().shared()),
                deadline: super::Duration::from_millis(25),
                verify_flight: bstd::sync::Flight::with_capacity_in(
                    "c-probe.clang.verify.test",
                    super::NonZeroUsize::MIN,
                    blaze_own::testing::heap().shared(),
                ),
                root_reader: bstd::sync::Swap::new_in(
                    "c_probe.root_reader.test",
                    None,
                    blaze_own::testing::heap().shared(),
                ),
                shared: blaze_own::testing::heap().shared(),
            });
            let clock = tmp_io.need_clock().required("clock");
            let (entered_tx, entered_rx) = std::sync::mpsc::channel();
            let (release_tx, release_rx) = std::sync::mpsc::channel();
            let holder = Arc::clone(&dummy);
            let holder_io = tmp_io.clone();
            let handle = std::thread::spawn(move || {
                let holder_cx = holder_io.cx(super::Duration::from_secs(5), bstd::mem::TASK_FRAME).required("holder cx");
                let _ = holder.verify_flight.ask(&holder_cx, (), |_vcx| {
                    let _ = entered_tx.send(());
                    let _ = release_rx.recv();
                    Err(blaze_own::Arc::from_str_in("simulated holder failure", blaze_own::testing::heap().shared()))
                });
            });
            entered_rx.recv().required("holder entered flight compute");
            let began = clock.now();
            let Err(err) = dummy.ensure_verified(None, &clock, began, alloc) else {
                panic!("must time out waiting on single-flight verification");
            };
            assert!(err.as_str().contains("timed out"), "unexpected error: {err}");
            let _ = release_tx.send(());
            handle.join().required("holder thread finished");

            // Structural segment rendering preserves literal `$OUT_DIR`, expands real `Segment::OutDir`,
            // and explicitly refuses `Segment::SdkRoot` when no SDK is configured.
            let lit_segs = [super::Segment::Literal(super::GuardedString::from_str_in("-DROOT=\"$OUT_DIR\"", alloc))];
            let real_segs = [
                super::Segment::Literal(super::GuardedString::from_str_in("-DROOT=\"", alloc)),
                super::Segment::OutDir,
                super::Segment::Literal(super::GuardedString::from_str_in("\"", alloc)),
            ];
            let unbound_sdk_segs = [super::Segment::SdkRoot];
            {
                let rendered_lit = super::render_segments(&lit_segs, "/tmp/task-1", None, &[]).required("lit");
                assert_eq!(rendered_lit.0.as_str(), "-DROOT=\"$OUT_DIR\"");
                let rendered_real = super::render_segments(&real_segs, "/tmp/task-1", None, &[]).required("real");
                assert_eq!(rendered_real.0.as_str(), "-DROOT=\"/tmp/task-1\"");
                assert!(
                    super::render_segments(&unbound_sdk_segs, "/tmp/task-1", None, &[]).is_err(),
                    "Segment::SdkRoot without sdk_dir must be refused"
                );
            }
        }

        // Reply normalization scrubs `<shelf>/bin/clang-23` + `<shelf>/bin` (`InstalledDir:`) AND
        // escapes literal `$` -> `$$` so literal `$OUT_DIR`/`$IN0.c` round-trip verbatim through
        // `CanonicalProbe::unspell` while real host paths substitute cleanly.
        let placeholders = [("$IN0.c", "/tmp/task-1/in0.c")];
        let shelf_dir = format!("/home/user/{}/abc", crate::native_setting::SHELF_DIR);
        let clang_bin = format!("{shelf_dir}/bin/clang-23");
        let raw_reply = format!(
            "clang: {clang_bin}\nclang-23: user-produced-stdout\nInstalledDir: {shelf_dir}/bin\nreal=/tmp/task-1/in0.c dir=/tmp/task-1 lit=$OUT_DIR lit2=$IN0.c\n"
        );
        let norm = super::normalize_reply(&raw_reply, "cc", &clang_bin, &shelf_dir, "/tmp/task-1", None, placeholders.into_iter());
        // Cleanup failures on early probe errors must be combined and reported, never discarded,
        // and a combined (stream-overflow + cleanup-error) MUST NOT trigger overflow rerouting.
        let combined = super::finish_with_cleanup::<()>(
            Err(super::GuardedString::from_str_in("probe run failed", alloc)),
            Err(super::GuardedString::from_str_in("remove_dir EIO", alloc)),
            alloc,
        )
        .expect_err("combined error");
        assert!(combined.as_str().contains("probe run failed") && combined.as_str().contains("remove_dir EIO"));
        let overflow_plus_cleanup = super::finish_with_cleanup::<()>(
            Err(super::own_fmt(format_args!("{} Stdout exceeded 1048576 bytes", super::STREAM_OVERFLOW_PREFIX), alloc)),
            Err(super::GuardedString::from_str_in("remove_dir EIO", alloc)),
            alloc,
        )
        .expect_err("combined overflow + cleanup error");
        assert!(
            !super::is_stream_overflow_error(overflow_plus_cleanup.as_str()),
            "combined overflow + cleanup error must NOT be misclassified as pure stream overflow: {overflow_plus_cleanup}"
        );
        assert!(
            overflow_plus_cleanup.as_str().contains(super::STREAM_OVERFLOW_PREFIX)
                && overflow_plus_cleanup.as_str().contains("remove_dir EIO"),
            "combined error must preserve both overflow and cleanup causes: {overflow_plus_cleanup}"
        );
        // Oversized probe inputs (> 64 KiB) are caught even through non-canonical OUT_DIR spellings
        // like `/out/./...` or `/out/.//...` so no probe bypasses the bounded input cap.
        let huge = std::vec![b'a'; super::MAX_PROBE_INPUT_BYTES + 1];
        let small = b"int main(void) { return 0; }";
        let mut get_huge = |rel: &str| (rel == "1detect_compiler_family.c").then_some(huge.as_slice());
        let mut get_small = |rel: &str| (rel == "1detect_compiler_family.c").then_some(small.as_slice());
        assert!(super::has_oversized_probe_input(&["-E", "/out/1detect_compiler_family.c"], "/out", &mut get_huge, alloc));
        assert!(super::has_oversized_probe_input(&["-E", "/out/./1detect_compiler_family.c"], "/out", &mut get_huge, alloc));
        assert!(super::has_oversized_probe_input(&["-E", "/out/.//1detect_compiler_family.c"], "/out", &mut get_huge, alloc));
        assert!(!super::has_oversized_probe_input(&["-E", "/out/1detect_compiler_family.c"], "/out", &mut get_small, alloc));
        assert!(!super::has_oversized_probe_input(&["-E", "/out/./1detect_compiler_family.c"], "/out", &mut get_small, alloc));
        // An oversized existing `-o` / `--output` destination must NOT trip the input-size cap.
        let mut get_huge_out_small_in = |rel: &str| match rel {
            "flag_check" => Some(huge.as_slice()),
            "flag_check.c" => Some(small.as_slice()),
            _ => None,
        };
        assert!(!super::has_oversized_probe_input(
            &["-c", "-o", "/out/flag_check", "/out/flag_check.c"],
            "/out",
            &mut get_huge_out_small_in,
            alloc,
        ));
        assert!(!super::has_oversized_probe_input(
            &["-c", "-o/out/flag_check", "/out/flag_check.c"],
            "/out",
            &mut get_huge_out_small_in,
            alloc,
        ));
        assert!(!super::has_oversized_probe_input(
            &["-c", "--output=/out/flag_check", "/out/flag_check.c"],
            "/out",
            &mut get_huge_out_small_in,
            alloc,
        ));
        // Equivalent current_dir spellings resolve to the script mount instead of refusing probes.
        assert!(!crate::spawn_route::same_guest_dir("", "/package"));
        assert!(crate::spawn_route::same_guest_dir(".", "/package"));
        assert!(crate::spawn_route::same_guest_dir("./", "/package"));
        assert!(crate::spawn_route::same_guest_dir("/package/.", "/package"));
        assert!(crate::spawn_route::same_guest_dir("/package//sub/..", "/package"));
        assert!(crate::spawn_route::same_guest_dir("sub/..", "/package"));
        assert!(!crate::spawn_route::same_guest_dir("/package/sub", "/package"));
        assert!(!crate::spawn_route::same_guest_dir("..", "/package"));
        // Empty or relative RPATH/RUNPATH entries are rejected, while memfd `$ORIGIN` (`"/"`)
        // expands to an absolute path matching glibc's memfd runtime search path.
        #[cfg(target_os = "linux")]
        {
            let mut rbuf = [0u8; 320];
            assert!(
                bstd::procs::hermetic::validate_rpath_entry(b"", b"/", b"lib", b"aarch64", &mut rbuf).is_err(),
                "empty RPATH/RUNPATH component must be refused"
            );
            assert!(
                bstd::procs::hermetic::validate_rpath_entry(b"relative/lib", b"/", b"lib", b"aarch64", &mut rbuf).is_err(),
                "relative RPATH/RUNPATH component must be refused"
            );
            let n = bstd::procs::hermetic::validate_rpath_entry(b"$ORIGIN/../lib", b"/", b"lib", b"aarch64", &mut rbuf)
                .required("memfd $ORIGIN entry");
            assert_eq!(&rbuf[..n], b"//../lib/");
        }
        assert!(super::is_stream_overflow_error("c-probe stream limit exceeded: Stdout exceeded 1048576 bytes"));
        assert!(!super::is_stream_overflow_error("c-probe hermetic run failed"));
        assert_eq!(
            norm.as_str(),
            "clang: cc\nclang-23: user-produced-stdout\nInstalledDir: $CLANG_SHELF/bin\nreal=$IN0.c dir=$OUT_DIR lit=$$OUT_DIR lit2=$$IN0.c\n"
        );
        let canon = c_tasks_probe::canonicalize(stub_id, &pin, &sp_a, dig, alloc).required("canon");
        let restored = canon.unspell(norm.as_str(), &sp_a, alloc);
        assert_eq!(
            restored.as_str(),
            "clang: cc\nclang-23: user-produced-stdout\nInstalledDir: $CLANG_SHELF/bin\nreal=/out/flag_check.c dir=/out lit=$OUT_DIR lit2=$IN0.c\n"
        );

        // Stale task directory collisions recover cleanly across crash / PID reuse, and explicit
        // `TaskDirGuard::cleanup` removes entries and reports success on the result-bearing path.
        let col_root = std::env::temp_dir().join(format!("blaze-cprobe-col-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&col_root);
        std::fs::create_dir_all(&col_root).required("col root");
        let (col_io, col_dir) = crate::record::native_world(&col_root).required("col world");
        let col_clock = col_io.need_clock().required("col clock");
        let col_cx = col_io.cx(super::Duration::from_secs(5), bstd::mem::TASK_FRAME).required("col cx");
        let (n1, rel1, d1) = super::make_unique_task_dir(&col_dir, &col_clock, &col_cx).required("dir 1");
        let (n2, rel2, _) = super::make_unique_task_dir(&col_dir, &col_clock, &col_cx).required("dir 2");
        assert_ne!(n1.0.as_str(), n2.0.as_str());
        let f_rel = bstd::path::Path::new("tmp.c").required("tmp.c");
        d1.publish(&col_cx, &f_rel, bstd::fs::Content::bytes(b"int x;"), bstd::fs::Durable::No).required("write tmp.c");
        let guard1 = super::TaskDirGuard { io: &col_io, work_root: &col_dir, task_rel: rel1, cleaned: false };
        guard1.cleanup(&col_cx, alloc).required("explicit cleanup succeeds");
        let _ = col_dir.remove_dir(&col_cx, &rel2, bstd::fs::Durable::No);
        let _ = std::fs::remove_dir_all(&col_root);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn ld_so_cache_parser_resolves_custom_dirs_and_hwcaps() {
        #[cfg(target_arch = "aarch64")]
        let (target_flags, other_flags) = (0x0a03u32, 0x0303u32);
        #[cfg(target_arch = "x86_64")]
        let (target_flags, other_flags) = (0x0303u32, 0x0a03u32);
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
        let (target_flags, other_flags) = (0x0003u32, 0x0000u32);

        let build_cache = |compat_prefix: bool| -> std::vec::Vec<u8> {
            let mut buf = std::vec::Vec::new();
            if compat_prefix {
                buf.extend_from_slice(b"ld.so-1.7.0\0");
                buf.extend_from_slice(&1u32.to_le_bytes());
                buf.extend_from_slice(&[0u8; 12]);
                while buf.len() % 8 != 0 {
                    buf.push(0);
                }
            }
            let base_off = buf.len();
            // Ordered v2-first (matching real glibc `ldconfig`), followed by v3, v4, and baselines.
            let entries: &[(u32, u64, &[u8], &[u8])] = &[
                (target_flags, (1u64 << 62) | 0, b"libz.so.1", b"/opt/custom/glibc-hwcaps/x86-64-v2/libz.so.1"),
                (target_flags, (1u64 << 62) | 1, b"libz.so.1", b"/opt/custom/glibc-hwcaps/x86-64-v3/libz.so.1"),
                (target_flags, (1u64 << 62) | 2, b"libz.so.1", b"/opt/custom/glibc-hwcaps/x86-64-v4/libz.so.1"),
                (target_flags, 0, b"libz.so.1", b"/opt/custom/libz.so.1"),
                (target_flags, 0, b"libz.so.1", b"/usr/lib/fallback/libz.so.1"),
                (other_flags, 0, b"libz.so.1", b"/usr/lib/wrong-arch/libz.so.1"),
            ];
            let str_base = 48 + entries.len() * 24;
            let field = |n: usize| u32::try_from(n).required("cache field fits u32");
            let mut strings = std::vec::Vec::new();
            let mut offsets = std::vec::Vec::new();
            for &(flags, hwcap, key, val) in entries {
                let k_off = str_base + strings.len();
                strings.extend_from_slice(key);
                strings.push(0);
                let v_off = str_base + strings.len();
                strings.extend_from_slice(val);
                strings.push(0);
                offsets.push((flags, hwcap, field(k_off), field(v_off)));
            }
            let mut subdir_offs = [0u32; 3];
            for (slot, name) in subdir_offs.iter_mut().zip([b"x86-64-v2\0".as_slice(), b"x86-64-v3\0", b"x86-64-v4\0"]) {
                *slot = field(str_base + strings.len());
                strings.extend_from_slice(name);
            }
            buf.extend_from_slice(b"glibc-ld.so.cache1.1");
            buf.extend_from_slice(&field(entries.len()).to_le_bytes());
            buf.extend_from_slice(&field(strings.len()).to_le_bytes());
            buf.resize(base_off + 48, 0);
            for (flags, hwcap, k_off, v_off) in offsets {
                buf.extend_from_slice(&flags.to_le_bytes());
                buf.extend_from_slice(&k_off.to_le_bytes());
                buf.extend_from_slice(&v_off.to_le_bytes());
                buf.extend_from_slice(&0u32.to_le_bytes());
                buf.extend_from_slice(&hwcap.to_le_bytes());
            }
            buf.extend_from_slice(&strings);
            while buf.len() % 4 != 0 {
                buf.push(0);
            }
            // Per glibc `elf/dl-cache.h`, `extension_offset` and section `offset` are file-relative
            // (starting from byte 0 even in compat caches).
            let ext_off = field(buf.len());
            buf[base_off + 32..base_off + 36].copy_from_slice(&ext_off.to_le_bytes());
            let data_off = ext_off + 8 + 16;
            buf.extend_from_slice(&0xeaa4_2174u32.to_le_bytes());
            buf.extend_from_slice(&1u32.to_le_bytes());
            buf.extend_from_slice(&1u32.to_le_bytes());
            buf.extend_from_slice(&0u32.to_le_bytes());
            buf.extend_from_slice(&data_off.to_le_bytes());
            buf.extend_from_slice(&12u32.to_le_bytes());
            for off in subdir_offs {
                buf.extend_from_slice(&off.to_le_bytes());
            }
            buf
        };

        let new_only = build_cache(false);
        let compat = build_cache(true);
        for buf in [&new_only, &compat] {
            // Even when rows are ordered v2 -> v3 -> v4, ranking picks the highest supported ISA.
            for (level, want) in [
                (4u8, b"/opt/custom/glibc-hwcaps/x86-64-v4/libz.so.1".as_slice()),
                (3u8, b"/opt/custom/glibc-hwcaps/x86-64-v3/libz.so.1".as_slice()),
                (2u8, b"/opt/custom/glibc-hwcaps/x86-64-v2/libz.so.1".as_slice()),
                (1u8, b"/opt/custom/libz.so.1".as_slice()),
            ] {
                let caps = bstd::procs::hermetic::HostLdCaps { at_hwcap: 0, x86_64_level: level };
                let mut found: std::vec::Vec<std::vec::Vec<u8>> = std::vec::Vec::new();
                let ok = bstd::procs::hermetic::parse_ld_so_cache_match(buf, b"libz.so.1", &caps, |path| {
                    found.push(path.to_vec());
                    Ok(true)
                })
                .required("ranked cache parse");
                assert!(ok);
                assert_eq!(found, std::vec![want.to_vec()]);
            }

            // Missing highest-priority entry falls through in ranked order.
            let caps_base = bstd::procs::hermetic::HostLdCaps { at_hwcap: 0, x86_64_level: 1 };
            let mut tried: std::vec::Vec<std::vec::Vec<u8>> = std::vec::Vec::new();
            let ok_fall = bstd::procs::hermetic::parse_ld_so_cache_match(buf, b"libz.so.1", &caps_base, |path| {
                tried.push(path.to_vec());
                Ok(path == b"/usr/lib/fallback/libz.so.1")
            })
            .required("fallthrough parse");
            assert!(ok_fall);
            assert_eq!(
                tried,
                std::vec![b"/opt/custom/libz.so.1".to_vec(), b"/usr/lib/fallback/libz.so.1".to_vec()]
            );
        }
        let err = bstd::procs::hermetic::parse_ld_so_cache_match(
            b"not-an-ld-cache",
            b"libz.so.1",
            &bstd::procs::hermetic::HostLdCaps { at_hwcap: 0, x86_64_level: 1 },
            |_| Ok(true),
        )
        .expect_err("corrupt ld.so.cache must fail loudly");
        assert!(matches!(err, bstd::procs::hermetic::Fault::Host { code: 22, .. }));

        // Streaming `/etc/ld.so.preload` scanner must detect entries past 4096 bytes of comments.
        let mut preload_bytes = std::vec![b'#'; 5000];
        preload_bytes.push(b'\n');
        preload_bytes.extend_from_slice(b"  /lib/evil.so\n");
        let mut scanner = bstd::procs::hermetic::PreloadScanner::new();
        let mut saw_entry = false;
        for chunk in preload_bytes.chunks(4096) {
            if scanner.feed(chunk) {
                saw_entry = true;
                break;
            }
        }
        assert!(saw_entry, "PreloadScanner must detect preload entry past byte 4096");
        let mut clean_scanner = bstd::procs::hermetic::PreloadScanner::new();
        assert!(!clean_scanner.feed(b"# comment\n   \n# another comment\n"));

        // FHS fallback glibc-hwcaps search order must descend v4 -> v3 -> v2.
        assert_eq!(
            bstd::procs::hermetic::x86_64_fhs_hwcap_subdirs(4),
            &[
                b"glibc-hwcaps/x86-64-v4/".as_slice(),
                b"glibc-hwcaps/x86-64-v3/".as_slice(),
                b"glibc-hwcaps/x86-64-v2/".as_slice(),
            ]
        );
        assert_eq!(
            bstd::procs::hermetic::x86_64_fhs_hwcap_subdirs(3),
            &[b"glibc-hwcaps/x86-64-v3/".as_slice(), b"glibc-hwcaps/x86-64-v2/".as_slice()]
        );
        assert!(bstd::procs::hermetic::x86_64_fhs_hwcap_subdirs(1).is_empty());

        // glibc standard ELF RUNPATH tokens (`$ORIGIN`, `$LIB`, `$PLATFORM`, and braced variants)
        // must expand accurately while unknown `$...` tokens fail loudly with ENOSYS.
        assert_eq!(bstd::procs::hermetic::dl_dst_lib_token(b"/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2"), b"lib/x86_64-linux-gnu");
        assert_eq!(bstd::procs::hermetic::dl_dst_lib_token(b"/lib64/ld-linux-x86-64.so.2"), b"lib64");
        assert_eq!(bstd::procs::hermetic::dl_dst_lib_token(b"/nix/store/abc-glibc/lib/ld-linux-aarch64.so.1"), b"lib");
        let mut exp_buf = [0u8; 320];
        let n = bstd::procs::hermetic::expand_rpath_tokens(
            b"$ORIGIN/../$LIB/${PLATFORM}",
            b"/opt/tool/bin",
            b"lib64",
            b"x86_64",
            &mut exp_buf,
        )
        .required("standard glibc tokens must expand");
        assert_eq!(&exp_buf[..n], b"/opt/tool/bin/../lib64/x86_64/");
        let n2 = bstd::procs::hermetic::expand_rpath_tokens(
            b"${ORIGIN}/${LIB}/$PLATFORM",
            b"/opt/tool/bin",
            b"lib/aarch64-linux-gnu",
            b"aarch64",
            &mut exp_buf,
        )
        .required("braced glibc tokens must expand");
        assert_eq!(&exp_buf[..n2], b"/opt/tool/bin/lib/aarch64-linux-gnu/aarch64/");
        assert!(
            bstd::procs::hermetic::expand_rpath_tokens(b"$ORIGIN/$UNKNOWN", b"/opt/bin", b"lib", b"aarch64", &mut exp_buf).is_err(),
            "unknown dynamic-loader token must fail loudly"
        );
        assert!(
            bstd::procs::hermetic::expand_rpath_tokens(b"$LIB_CUSTOM", b"/opt/bin", b"lib", b"aarch64", &mut exp_buf).is_err(),
            "non-delimited $LIB_CUSTOM must not misexpand as $LIB"
        );
    }

    #[cfg(target_os = "linux")]
    fn run_reaper_core_dst(plant: bstd::procs::hermetic::ReaperPlant) -> Result<(), &'static str> {
        use bstd::procs::hermetic::{ReaperCore, RetireAction};
        const MAX_WORKERS: usize = 64;
        const MAX_PENDING: usize = 64;
        const ITEMS: usize = 110;
        for seed in 0..300u64 {
            let mut rng = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(1);
            let mut next_u64 = || -> u64 {
                rng = rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = rng;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                z ^ (z >> 31)
            };
            let mut core: ReaperCore<(usize, bool)> =
                ReaperCore::new(MAX_WORKERS, MAX_PENDING, plant, blaze_own::testing::heap().shared());
            // Active simulated workers: `(item_id, permanently_wedged)`.
            let alloc = blaze_own::testing::heap().alloc();
            let mut workers = with alloc = alloc { crate::guarded::Scratch::new() };
            let mut reaped = 0usize;
            let mut stuck_total = 0usize;
            let mut retired = 0usize;
            // Phase 1: Initial burst past the 64/65 cap boundary BEFORE workers complete so
            // overflow queueing (`MAX_WORKERS + 12` concurrent retirements) and transient spawn
            // failures are guaranteed to execute on every seed.
            let spawn_item = |core: &mut ReaperCore<(usize, bool)>,
                                  workers: &mut super::Vec<(usize, bool)>,
                                  item: (usize, bool),
                                  fail_spawn: bool|
             -> Result<(), &'static str> {
                match core.retire(item) {
                    RetireAction::Spawn(first) => {
                        if fail_spawn {
                            core.on_spawn_failed(first);
                        } else {
                            with alloc = alloc {
                                workers.push(first);
                                while let Some(extra) = core.take_spawnable() {
                                    workers.push(extra);
                                }
                            }
                        }
                    }
                    RetireAction::Queued => {}
                    RetireAction::SyncDrop(_) => {
                        return Err("reaper oracle: caller synchronously dropped overflowed driver");
                    }
                }
                if core.active() > MAX_WORKERS {
                    return Err("reaper oracle: active reaper workers exceeded cap");
                }
                Ok(())
            };
            for step in 0..400u32 {
                // Burst the first 76 items without completing workers to force 64 -> 65 overflow.
                let in_burst = retired < MAX_WORKERS + 12;
                let retire_now = in_burst || (retired < ITEMS && next_u64() % 3 != 0);
                if retire_now {
                    let wedged = retired == 0 || (stuck_total < 8 && next_u64() % 17 == 0);
                    if wedged {
                        stuck_total += 1;
                    }
                    let id = retired;
                    retired += 1;
                    // Inject deterministic transient thread-spawn failures (~12%) once past the
                    // first 2 workers, never on the final recovery burst.
                    let fail_spawn = retired > 2 && retired + 4 < ITEMS && next_u64() % 8 == 0;
                    spawn_item(&mut core, &mut workers, (id, wedged), fail_spawn)?;
                }
                if in_burst {
                    continue;
                }
                // Let a random non-wedged active worker complete its drop and loop for pending work.
                let mut ready_idx = None;
                let wlen = workers.len();
                if wlen > 0 {
                    let start = usize::try_from(next_u64()).unwrap_or(0) % wlen;
                    for off in 0..wlen {
                        let idx = (start + off) % wlen;
                        if let Some(&(_, false)) = workers.get(idx) {
                            ready_idx = Some(idx);
                            break;
                        }
                    }
                }
                if let Some(idx) = ready_idx {
                    reaped += 1;
                    match core.next_after_drop() {
                        Some(next_item) => {
                            if let Some(slot) = workers.get_mut(idx) {
                                *slot = next_item;
                            }
                        }
                        None => {
                            let _ = workers.remove_swap(idx);
                        }
                    }
                }
                let _ = step;
            }
            // Recover any items queued during earlier transient spawn failures once OS thread
            // spawn succeeds again (`take_spawnable`).
            while let Some(item) = core.take_spawnable() {
                with alloc = alloc {
                    workers.push(item);
                }
            }
            // Drain all remaining non-wedged workers and verify every non-wedged item was reaped
            // even while permanently wedged mounts remain blocked in their own workers.
            loop {
                let mut found = None;
                for i in 0..workers.len() {
                    if let Some(&(_, false)) = workers.get(i) {
                        found = Some(i);
                        break;
                    }
                }
                let Some(idx) = found else {
                    break;
                };
                reaped += 1;
                match core.next_after_drop() {
                    Some(next_item) => {
                        if let Some(slot) = workers.get_mut(idx) {
                            *slot = next_item;
                        }
                    }
                    None => {
                        let _ = workers.remove_swap(idx);
                    }
                }
            }
            if reaped != retired - stuck_total {
                return Err("reaper oracle: non-wedged retired drivers were blocked from cleanup");
            }
            if core.pending_len() != 0 {
                return Err("reaper oracle: pending queue failed to drain despite free workers");
            }
            if core.active() != stuck_total {
                return Err("reaper oracle: active worker count diverged from wedged mount count");
            }
            if !core.has_capacity() {
                return Err("reaper oracle: drained core must report capacity available");
            }
        }
        // Admission-control reservation check: admitting `MAX_WORKERS + MAX_PENDING` live owners
        // while `pending == 0` must reserve every slot so the next admission is refused BEFORE
        // any of them wedge, and retiring all reserved owners keeps `active + pending + reserved`
        // strictly bounded at `MAX_WORKERS + MAX_PENDING`.
        let mut cap_core: ReaperCore<usize> =
            ReaperCore::new(MAX_WORKERS, MAX_PENDING, plant, blaze_own::testing::heap().shared());
        for _ in 0..(MAX_WORKERS + MAX_PENDING) {
            if !cap_core.try_reserve() {
                return Err("reaper oracle: try_reserve failed before MAX_WORKERS + MAX_PENDING");
            }
        }
        if cap_core.try_reserve() || cap_core.has_capacity() {
            return Err("reaper oracle: try_reserve succeeded past MAX_WORKERS + MAX_PENDING while pending was empty");
        }
        // Releasing one clean reservation immediately re-opens capacity, then re-reserving closes it.
        cap_core.release_reservation();
        if !cap_core.try_reserve() {
            return Err("reaper oracle: release_reservation failed to restore capacity");
        }
        for i in 0..(MAX_WORKERS + MAX_PENDING) {
            let _ = cap_core.retire_reserved(i);
            if cap_core.active() + cap_core.pending_len() + cap_core.reserved() > MAX_WORKERS + MAX_PENDING {
                return Err("reaper oracle: total live + wedged count exceeded MAX_WORKERS + MAX_PENDING");
            }
        }
        if cap_core.reserved() != 0 || cap_core.has_capacity() {
            return Err("reaper oracle: retired reserved core had wrong count or stale capacity");
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reaper_core_dst_survives_overflow_spawn_failures_and_wedged_mounts() {
        run_reaper_core_dst(bstd::procs::hermetic::ReaperPlant::None)
            .required("ReaperCore DST must reap all non-wedged drivers without blocking caller");
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reaper_core_dst_catches_planted_sync_drop_on_overflow() {
        let err = run_reaper_core_dst(bstd::procs::hermetic::ReaperPlant::SyncDropOnOverflow)
            .expect_err("planted SyncDropOnOverflow must be caught");
        assert!(err.contains("synchronously dropped"), "unexpected error: {err}");
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reaper_core_dst_catches_planted_single_fifo() {
        let err = run_reaper_core_dst(bstd::procs::hermetic::ReaperPlant::SingleFifo)
            .expect_err("planted SingleFifo must be caught");
        assert!(err.contains("blocked from cleanup"), "unexpected error: {err}");
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn run_standby_reaper_dst(plant: bstd::procs::hermetic::StandbyReaperPlant) -> Result<u64, &'static str> {
        use bstd::procs::hermetic::{StandbyReaperCore, StandbyWorkerStep};
        use std::collections::VecDeque;

        const MAX_WORKERS: usize = 4;
        const MAX_PENDING: usize = 4;
        const CAP: usize = MAX_WORKERS + MAX_PENDING;
        let mut total_reaped = 0u64;

        for seed in 0u64..100 {
            let mut rng = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(1);
            let mut next = || {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            };
            let mut core =
                StandbyReaperCore::<u64>::new(MAX_WORKERS, MAX_PENDING, plant, blaze_own::testing::heap().shared());
            let mut spawning_queue: VecDeque<bool> = VecDeque::new();
            let mut live_reserved = 0usize;
            let mut live_idle_workers = 0usize;
            let mut active_drops: VecDeque<u64> = VecDeque::new();
            let mut next_id = 1u64;
            let mut retired_count = 0u64;
            let mut reaped_count = 0u64;

            let check_oracle = |c: &StandbyReaperCore<u64>, live_res: usize, live_idle: usize, active_d: &VecDeque<u64>, sp: &VecDeque<bool>| -> Result<(), &'static str> {
                if c.active() + c.pending_len() + c.reserved() > CAP {
                    return Err("standby reaper exceeded total backlog cap");
                }
                if c.active() > MAX_WORKERS {
                    return Err("standby reaper exceeded max active workers");
                }
                if c.reserved() != live_res {
                    return Err("reserved counter diverged from oracle");
                }
                if c.idle() != live_idle {
                    return Err("idle counter diverged from oracle");
                }
                if c.active() != active_d.len() {
                    return Err("active counter diverged from oracle");
                }
                if c.spawning() != sp.len() {
                    return Err("spawning counter diverged from oracle");
                }
                // Zero-stranded invariant: whenever any item is pending and active < MAX_WORKERS,
                // there MUST be at least one live idle worker or confirmed in-flight spawn to wake.
                if c.pending_len() > 0 && c.active() < MAX_WORKERS && c.idle() + c.spawning() == 0 {
                    return Err("pending item stranded with zero active/idle/spawning workers");
                }
                Ok(())
            };

            for _ in 0..80 {
                let op = next() % 6;
                match op {
                    0 | 1 => {
                        // Reserve (with injected transient spawn failures).
                        if let Ok(need_spawn) = core.begin_reserve() {
                            if need_spawn {
                                if next() % 4 == 0 {
                                    core.abort_spawn_failed();
                                } else {
                                    live_reserved += 1;
                                    spawning_queue.push_back(true);
                                }
                            } else {
                                live_reserved += 1;
                            }
                        }
                    }
                    2 => {
                        // Clean close (release reservation).
                        if live_reserved > 0 {
                            live_reserved -= 1;
                            let _ = core.release_reservation();
                        }
                    }
                    3 => {
                        // Stalled retire (zero thread::spawn possible!).
                        if live_reserved > 0 {
                            live_reserved -= 1;
                            let id = next_id;
                            next_id += 1;
                            retired_count += 1;
                            core.retire_reserved(id);
                        }
                    }
                    4 => {
                        // Start one spawned worker OR poll one idle worker.
                        if let Some(_) = spawning_queue.pop_front() {
                            core.on_worker_started();
                            live_idle_workers += 1;
                        } else if live_idle_workers > 0 {
                            match core.worker_poll() {
                                StandbyWorkerStep::Work(id) => {
                                    live_idle_workers -= 1;
                                    active_drops.push_back(id);
                                }
                                StandbyWorkerStep::Exit => {
                                    live_idle_workers -= 1;
                                }
                                StandbyWorkerStep::Wait => {}
                            }
                        }
                    }
                    _ => {
                        // Complete one active drop.
                        if let Some(_id) = active_drops.pop_front() {
                            reaped_count += 1;
                            core.worker_finished_drop();
                            live_idle_workers += 1;
                        }
                    }
                }
                check_oracle(&core, live_reserved, live_idle_workers, &active_drops, &spawning_queue)?;
            }

            // Quiesce: finish all in-flight spawns, retire or release all remaining reservations,
            // and step all workers until nothing remains.
            while spawning_queue.pop_front().is_some() {
                core.on_worker_started();
                live_idle_workers += 1;
            }
            while live_reserved > 0 {
                live_reserved -= 1;
                if next() % 2 == 0 {
                    let id = next_id;
                    next_id += 1;
                    retired_count += 1;
                    core.retire_reserved(id);
                } else {
                    let _ = core.release_reservation();
                }
                check_oracle(&core, live_reserved, live_idle_workers, &active_drops, &spawning_queue)?;
            }
            for _ in 0..256 {
                if let Some(_id) = active_drops.pop_front() {
                    reaped_count += 1;
                    core.worker_finished_drop();
                    live_idle_workers += 1;
                }
                if live_idle_workers > 0 {
                    match core.worker_poll() {
                        StandbyWorkerStep::Work(id) => {
                            live_idle_workers -= 1;
                            active_drops.push_back(id);
                        }
                        StandbyWorkerStep::Exit => {
                            live_idle_workers -= 1;
                        }
                        StandbyWorkerStep::Wait => {}
                    }
                }
                check_oracle(&core, live_reserved, live_idle_workers, &active_drops, &spawning_queue)?;
                if core.pending_len() == 0 && core.active() == 0 && core.idle() == 0 {
                    break;
                }
            }
            if reaped_count != retired_count || core.pending_len() != 0 {
                return Err("retired items stranded after quiescence");
            }
            if core.active() != 0 || core.idle() != 0 || core.reserved() != 0 || core.spawning() != 0 {
                return Err("leaked standby worker or counter after quiescence");
            }
            total_reaped += reaped_count;
        }
        Ok(total_reaped)
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn standby_reaper_pool_dst_survives_interleavings_and_spawn_failures() {
        let reaped = run_standby_reaper_dst(bstd::procs::hermetic::StandbyReaperPlant::None)
            .required("StandbyReaperCore DST must satisfy backlog, non-stranding, and quiescence invariants");
        assert!(reaped > 0, "expected retired items across 100 seeds");
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn standby_reaper_pool_dst_catches_planted_stranded_item() {
        let err = run_standby_reaper_dst(bstd::procs::hermetic::StandbyReaperPlant::ExitWhileNeeded)
            .expect_err("planted ExitWhileNeeded must be caught by DST oracle");
        assert!(err.contains("stranded"), "unexpected error: {err}");
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn run_lock_runtime_dst(plant: bstd::procs::hermetic::LockPlant) -> Result<u64, &'static str> {
        use blaze_core::lock::Lock;
        use bstd::procs::hermetic::{AttemptSignal, LockBackend, LockFault, LockRuntime, LockRuntimeOpts};
        use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
        use std::collections::VecDeque;
        use std::sync::Arc as StdArc;

        struct TrackedHandle {
            in_worker: StdArc<AtomicBool>,
            unlocked: StdArc<AtomicBool>,
            closed_count: StdArc<AtomicUsize>,
            unlocked_count: StdArc<AtomicUsize>,
            dropped_on_caller: StdArc<AtomicUsize>,
        }

        impl Drop for TrackedHandle {
            fn drop(&mut self) {
                if !self.in_worker.load(Ordering::Acquire) {
                    self.dropped_on_caller.fetch_add(1, Ordering::AcqRel);
                }
                if self.unlocked.load(Ordering::Acquire) {
                    self.unlocked_count.fetch_add(1, Ordering::AcqRel);
                }
                self.closed_count.fetch_add(1, Ordering::AcqRel);
            }
        }

        struct SimState {
            rng: u64,
            fail_spawn_mask: u64,
            ready_queue: VecDeque<std::boxed::Box<dyn FnOnce() + Send + 'static>>,
            parked_reapers: usize,
            trace_hash: u64,
        }

        impl SimState {
            fn next_u64(&mut self) -> u64 {
                self.rng = self.rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = self.rng;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                let out = z ^ (z >> 31);
                self.trace_hash = self.trace_hash.rotate_left(7) ^ out;
                out
            }
        }

        /// 100% single-threaded deterministic discrete-event scheduler driving the EXACT
        /// production `LockRuntime<TrackedHandle>` seam with zero `std::thread::spawn` and zero
        /// `thread::sleep`. Any `u64` seed replays the exact same interleaving bit-for-bit.
        struct SimLockBackend {
            state: Lock<SimState>,
            in_worker: StdArc<AtomicBool>,
            acquired_count: StdArc<AtomicUsize>,
            unlocked_count: StdArc<AtomicUsize>,
            closed_count: StdArc<AtomicUsize>,
            dropped_on_caller: StdArc<AtomicUsize>,
            rt_slot: std::sync::OnceLock<LockRuntime<TrackedHandle>>,
            self_slot: std::sync::OnceLock<blaze_own::Arc<SimLockBackend, blaze_own::SharedAlloc<'static>>>,
        }

        impl SimLockBackend {
            fn step_one(&self, pick_from_back: bool) -> bool {
                let task = {
                    let mut st = self.state.lock();
                    if pick_from_back {
                        st.ready_queue.pop_back()
                    } else {
                        st.ready_queue.pop_front()
                    }
                };
                if let Some(f) = task {
                    self.in_worker.store(true, Ordering::Release);
                    f();
                    self.in_worker.store(false, Ordering::Release);
                    true
                } else {
                    false
                }
            }

            fn drain_all(&self) {
                while self.step_one(false) {}
            }
        }

        impl LockBackend<TrackedHandle> for SimLockBackend {
            fn open_and_try_lock(&self) -> Result<Option<TrackedHandle>, LockFault> {
                let r = self.state.lock().next_u64();
                if r % 5 == 0 {
                    // Contended attempt.
                    return Ok(None);
                }
                self.acquired_count.fetch_add(1, Ordering::AcqRel);
                Ok(Some(TrackedHandle {
                    in_worker: StdArc::clone(&self.in_worker),
                    unlocked: StdArc::new(AtomicBool::new(false)),
                    closed_count: StdArc::clone(&self.closed_count),
                    unlocked_count: StdArc::clone(&self.unlocked_count),
                    dropped_on_caller: StdArc::clone(&self.dropped_on_caller),
                }))
            }

            fn unlock_and_close(&self, handle: TrackedHandle) -> Result<(), LockFault> {
                handle.unlocked.store(true, Ordering::Release);
                drop(handle);
                Ok(())
            }

            fn spawn_worker<F: FnOnce() + Send + 'static>(&self, _name: &str, f: F) -> Result<(), ()> {
                let mut st = self.state.lock();
                if st.fail_spawn_mask > 0 && st.next_u64() % st.fail_spawn_mask == 0 {
                    return Err(());
                }
                st.ready_queue.push_back(std::boxed::Box::new(f));
                Ok(())
            }

            fn wait_signal(&self, _signal: &AttemptSignal) {
                // Deterministically decide whether this poll tick sees:
                // - 0 tasks run (stalled worker -> poll timeout -> caller may abandon `Running`),
                // - oldest queued worker run (FIFO completion), or
                // - newest queued worker run (LIFO reordering / worker finishes right before caller
                //   checks `is_stopped()`, hitting the atomic `Done(res)` retirement branch!).
                let roll = self.state.lock().next_u64() % 4;
                match roll {
                    0 => {} // Simulate stalled worker on this tick.
                    1 => {
                        let _ = self.step_one(false);
                    }
                    2 => {
                        let _ = self.step_one(true);
                    }
                    _ => {
                        // Run two tasks to interleave unlock/reaper completions with acquire.
                        let _ = self.step_one(false);
                        let _ = self.step_one(true);
                    }
                }
            }

            fn park_reaper(&self, _wake_seq: &AtomicU64, _expected_seq: u64) -> bool {
                self.state.lock().parked_reapers += 1;
                false
            }

            fn notify_reaper(&self, _wake_seq: &AtomicU64, all: bool) {
                let mut st = self.state.lock();
                let wake_count = if all { st.parked_reapers } else { st.parked_reapers.min(1) };
                st.parked_reapers -= wake_count;
                let Some(rt) = self.rt_slot.get() else {
                    return;
                };
                let Some(me) = self.self_slot.get() else {
                    return;
                };
                for _ in 0..wake_count {
                    let rt_w = blaze_own::Share::share(rt);
                    let me_w = blaze_own::Share::share(me);
                    // Waking an already-spawned parked standby reaper does NOT call `spawn_worker`.
                    st.ready_queue.push_back(std::boxed::Box::new(move || {
                        rt_w.run_standby_reaper_loop(&*me_w);
                    }));
                }
            }
        }

        let mut combined_trace = 0u64;
        for seed in 0..300u64 {
            let in_worker = StdArc::new(AtomicBool::new(false));
            let acquired_count = StdArc::new(AtomicUsize::new(0));
            let unlocked_count = StdArc::new(AtomicUsize::new(0));
            let closed_count = StdArc::new(AtomicUsize::new(0));
            let dropped_on_caller = StdArc::new(AtomicUsize::new(0));
            // Small cap (`max_workers = 2, max_pending = 4`) deterministically saturates workers,
            // queues reapers, and exercises spawn failures on every seed.
            let rt = LockRuntime::new(LockRuntimeOpts {
                max_workers: 2,
                max_pending: 4,
                plant,
                alloc: blaze_own::testing::heap().shared(),
            });
            let backend = blaze_own::Arc::new_in(
                SimLockBackend {
                    state: Lock::new(
                        "c_probe.dst.sim_state",
                        SimState {
                            rng: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(17),
                            fail_spawn_mask: 7,
                            ready_queue: VecDeque::new(),
                            parked_reapers: 0,
                            trace_hash: seed,
                        },
                    ),
                    in_worker: StdArc::clone(&in_worker),
                    acquired_count: StdArc::clone(&acquired_count),
                    unlocked_count: StdArc::clone(&unlocked_count),
                    closed_count: StdArc::clone(&closed_count),
                    dropped_on_caller: StdArc::clone(&dropped_on_caller),
                    rt_slot: std::sync::OnceLock::new(),
                    self_slot: std::sync::OnceLock::new(),
                },
                blaze_own::testing::heap().shared(),
            );
            let _ = backend.rt_slot.set(blaze_own::Share::share(&rt));
            let _ = backend.self_slot.set(blaze_own::Share::share(&backend));
            let mut held = std::vec::Vec::new();
            for op in 0..24u64 {
                let choice = (seed.wrapping_add(op)) % 4;
                if choice < 2 || held.is_empty() {
                    // Half the acquires cancel after 1..=2 ticks, deterministically hitting BOTH
                    // `Running -> Abandoned` (worker runs later) AND `Done(Ok(Some(h)))` on a
                    // stopped tick (caller retires `h` immediately without blocking).
                    let cancel_after = if (seed + op) % 2 == 0 {
                        usize::try_from(1 + ((seed + op) % 2)).unwrap_or(1)
                    } else {
                        6
                    };
                    let mut polls = 0usize;
                    let mut is_stopped = || {
                        polls += 1;
                        if polls > cancel_after {
                            Some(bstd::Stopped::Cancelled { span: "lock_runtime_dst" })
                        } else {
                            None
                        }
                    };
                    let mut sleep_backoff = || Ok(());
                    if let Ok(handle) = rt.lock_exclusive(&backend, &mut is_stopped, &mut sleep_backoff) {
                        held.push(handle);
                    }
                } else if let Some(handle) = held.pop() {
                    if choice == 2 {
                        let mut polls = 0usize;
                        let mut is_stopped = || {
                            polls += 1;
                            if polls > 2 {
                                Some(bstd::Stopped::Cancelled { span: "lock_runtime_dst.unlock" })
                            } else {
                                None
                            }
                        };
                        let _ = rt.unlock(handle, &backend, &mut is_stopped);
                    } else {
                        rt.retire_handle(handle, &backend);
                    }
                }
            }
            for (idx, handle) in held.drain(..).enumerate() {
                if idx % 2 == 0 {
                    let mut polls = 0usize;
                    let mut is_stopped = || {
                        polls += 1;
                        if polls > 1 {
                            Some(bstd::Stopped::Cancelled { span: "lock_runtime_dst.drain" })
                        } else {
                            None
                        }
                    };
                    let _ = rt.unlock(handle, &backend, &mut is_stopped);
                } else {
                    rt.retire_handle(handle, &backend);
                }
            }
            // Force 100% spawn failure during quiescence (NO `pump_reapers`, NO new spawns):
            // pre-spawned standby reapers MUST still unlock, close, and exit cleanly!
            backend.state.lock().fail_spawn_mask = 1;
            backend.drain_all();

            if dropped_on_caller.load(Ordering::Acquire) != 0 {
                return Err("lock runtime oracle: handle dropped synchronously on caller thread");
            }
            let acq = acquired_count.load(Ordering::Acquire);
            let unl = unlocked_count.load(Ordering::Acquire);
            let cls = closed_count.load(Ordering::Acquire);
            if cls != acq {
                return Err("lock runtime oracle: acquired handle was leaked without closing");
            }
            if unl != acq {
                return Err("lock runtime oracle: acquired handle was dropped without unlocking");
            }
            if rt.active_workers() != 0 {
                return Err("lock runtime oracle: active_workers counter leaked");
            }
            if rt.reaper_active() != 0
                || rt.reaper_idle() != 0
                || rt.reaper_spawning() != 0
                || rt.reaper_pending() != 0
                || rt.reaper_reserved() != 0
            {
                return Err("lock runtime oracle: reaper slot/pending/active/idle state leaked");
            }
            combined_trace ^= backend.state.lock().trace_hash;
        }
        Ok(combined_trace)
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn run_locked_io_handshake_dst(plant: bstd::procs::hermetic::LockedIoPlant) -> Result<(), &'static str> {
        use bstd::procs::hermetic::{AttemptSignal, LockedIoHandshake};
        use core::sync::atomic::{AtomicUsize, Ordering};

        static TEST_ACTIVE: AtomicUsize = AtomicUsize::new(0);
        for iter in 0..100usize {
            let in_flight = blaze_own::Arc::new_in(AtomicUsize::new(1), blaze_own::testing::heap().shared());
            TEST_ACTIVE.store(1, Ordering::Release);
            let slot = LockedIoHandshake::<usize>::empty_slot(blaze_own::testing::heap().shared());
            let signal = blaze_own::Arc::new_in(AttemptSignal::new(), blaze_own::testing::heap().shared());
            let handshake = LockedIoHandshake::new(
                blaze_own::Share::share(&in_flight),
                &TEST_ACTIVE,
                blaze_own::Share::share(&slot),
                blaze_own::Share::share(&signal),
                plant,
            );
            let mut saw_in_flight_on_unlock = false;
            let mut saw_active_on_unlock = false;
            handshake.complete_with_hook(iter, || {
                // Simulate a fast caller waking the instant `Some(res)` is published and
                // immediately invoking `FileLock::unlock` BEFORE any post-publish worker teardown.
                let taken = slot.take();
                assert_eq!(taken, Some(iter));
                if in_flight.load(Ordering::Acquire) > 0 {
                    saw_in_flight_on_unlock = true;
                }
                if TEST_ACTIVE.load(Ordering::Acquire) > 0 {
                    saw_active_on_unlock = true;
                }
            });
            if saw_in_flight_on_unlock {
                return Err("locked-I/O handshake: caller unlock observed in_flight > 0 after completion");
            }
            if saw_active_on_unlock {
                return Err("locked-I/O handshake: active_workers remained > 0 after completion");
            }
            if in_flight.load(Ordering::Acquire) != 0 || TEST_ACTIVE.load(Ordering::Acquire) != 0 {
                return Err("locked-I/O handshake: counters did not return to zero");
            }
        }
        Ok(())
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn locked_io_handshake_decrements_in_flight_before_publish_and_catches_planted_order() {
        run_locked_io_handshake_dst(bstd::procs::hermetic::LockedIoPlant::None)
            .required("normal LockedIoHandshake must decrement in_flight before publishing completion");
        let err = run_locked_io_handshake_dst(bstd::procs::hermetic::LockedIoPlant::PublishBeforeDecrement)
            .expect_err("planted PublishBeforeDecrement must be caught immediately");
        assert!(err.contains("in_flight > 0"), "unexpected error: {err}");
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn lock_runtime_dst_survives_races_cap_overflow_and_spawn_failures() {
        let trace_a = run_lock_runtime_dst(bstd::procs::hermetic::LockPlant::None)
            .required("deterministic LockRuntime DST must never drop on caller, leak slots, or skip unlock");
        let trace_b = run_lock_runtime_dst(bstd::procs::hermetic::LockPlant::None)
            .required("deterministic LockRuntime DST second run must also pass");
        assert_eq!(trace_a, trace_b, "deterministic LockRuntime DST must replay identical traces across runs");
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn lock_runtime_dst_catches_planted_sync_drop_on_unlock_cap() {
        let err = run_lock_runtime_dst(bstd::procs::hermetic::LockPlant::SyncDropOnUnlockCap)
            .expect_err("planted SyncDropOnUnlockCap must be caught");
        assert!(err.contains("dropped synchronously on caller thread"), "unexpected error: {err}");
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn lock_runtime_dst_catches_planted_skip_abandon_unlock() {
        let err = run_lock_runtime_dst(bstd::procs::hermetic::LockPlant::SkipAbandonUnlock)
            .expect_err("planted SkipAbandonUnlock must be caught");
        assert!(err.contains("dropped without unlocking"), "unexpected error: {err}");
    }

    #[test]
    fn x86_64_linux_clang_pin_and_shelf_program_are_present() {
        let pin = super::toolchain::clang_pin(super::CLANG_JSON, "x86_64-unknown-linux-gnu")
            .required("x86_64-unknown-linux-gnu must be pinned in tools/pins/clang.json");
        assert_eq!(pin.name, "LLVM-23.1.4-Linux-X64.tar.xz");
        assert_eq!(pin.size, 2_017_061_664);
        let prog = super::shelf_pins::shelf_program(super::CLANG_JSON, "x86_64-unknown-linux-gnu", "clang-23")
            .required("x86_64-unknown-linux-gnu clang-23 shelf_program must be pinned");
        assert_eq!(prog.shelf_path, "bin/clang-23");
    }

    #[test]
    fn fact_now_with_probes_propagates_answerer_id_errors() {
        use blaze_ids::ContentId;
        use blaze_own::Alloc;
        let alloc = blaze_own::testing::heap().alloc();
        struct FailingAnswerer;
        impl ProbeAnswerer for FailingAnswerer {
            fn id<'a>(&self, alloc: Alloc<'a>) -> Result<ContentId, GuardedString<'a>> {
                Err(GuardedString::from_str_in("simulated nix runtime closure timeout", alloc))
            }
            fn answer<'a, 'b>(
                &self,
                _probe: &c_tasks_probe::CanonicalProbe<'_, '_>,
                _input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
                alloc: Alloc<'a>,
            ) -> Result<c_tasks_probe::ProbeAnswer<'a>, GuardedString<'a>> {
                Err(GuardedString::from_str_in("unused", alloc))
            }
        }
        struct EmptyStore;
        impl super::CProbeStore for EmptyStore {
            fn get<'a>(&self, _key: &c_tasks_probe::ProbeKey, _alloc: Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, super::CProbeStoreError> {
                Ok(None)
            }
            fn put(&self, _key: &c_tasks_probe::ProbeKey, _bytes: &[u8]) -> Result<(), super::CProbeStoreError> {
                Ok(())
            }
        }
        let shared = blaze_own::testing::heap().shared();
        let probes = super::CScriptProbes {
            answerer: super::OwnArc::new_in(FailingAnswerer, shared),
            #[cfg(target_os = "linux")]
            hermetic: None,
            records: super::OwnArc::new_in(EmptyStore, shared),
            sdk_dir: super::OwnArc::from_str_in("", shared),
            sdk_id: super::OwnArc::from_str_in("", shared),
            sdk_digest: [0u8; 32],
            clang_sha256: [1u8; 32],
        };
        let key = c_tasks_probe::ProbeKey(ContentId::of("test", b"k"));
        let subj = with alloc = alloc {
            blaze_build_script::facts::cc_probe_subject(&ContentId::of("test", b"a"), &[1u8; 32], &[0u8; 32], &key)
        };
        let err = crate::fact_pins::fact_now_with_probes(subj.as_str(), None, Some(&probes), alloc)
            .expect_err("identity failure must propagate as Err, never downgrade to Answer(None)");
        assert!(err.as_str().contains("simulated nix runtime closure timeout"), "unexpected error: {err}");
        let match_err = crate::spawn_route::fact_reply_matches_with_probes(
            subj.as_str(),
            Some(ContentId::of("test", b"reply")),
            None,
            Some(&probes),
            alloc,
        )
        .expect_err("fact_reply_matches_with_probes must also propagate identity failures");
        assert!(match_err.as_str().contains("simulated nix runtime closure timeout"), "unexpected error: {match_err}");
    }

    /// Proves that immutable write-once on-disk ELF inode records (Rule 51: zero process-memory
    /// cache, relying on the kernel page cache):
    /// 1. Produce 100% bit-for-bit identical closure streams & `strategy_id` on cold (`None`),
    ///    first-write, and warm-read with a FRESH `RootReader` (proving zero process-local state).
    /// 2. Safely detect and recover from corrupted, truncated, or oversized on-disk record files.
    /// 3. Immediately invalidate on same-size in-place mutation, size-changing mutation, and atomic
    ///    rename replacement of a dependency shared library.
    /// 4. Scale cleanly across 32 concurrent threads with identical digests.
    #[cfg(target_os = "linux")]
    #[test]
    fn elf_inode_records_match_cold_hash_invalidate_on_mutation_and_scale_concurrently() {
        let alloc = blaze_own::testing::heap().alloc();
        let rec_root = std::env::temp_dir().join(format!("blaze-cprobe-elfrec-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&rec_root);
        std::fs::create_dir_all(&rec_root).required("create rec_root");
        let (io, rec_root_cap) = crate::record::native_world(&rec_root).required("rec native world");
        let rec_rel = bstd::path::Path::new(bstd::procs::hermetic::ELF_INODE_RECORD_SUBDIR).required("rec rel");
        let rec_dir = rec_root_cap.subdir(&rec_rel);
        let cx = io.cx(super::Duration::from_secs(30), bstd::mem::TASK_FRAME).required("cx");

        // 1. Real ELF binary (prefer unpacked clang-23 shelf binary if present, else current test exe).
        let host = if cfg!(target_arch = "aarch64") {
            "aarch64-unknown-linux-gnu"
        } else {
            "x86_64-unknown-linux-gnu"
        };
        let mut target_exe = std::env::current_exe().required("current_exe");
        let mut is_clang = false;
        if let (Ok(home), Ok(pin)) = (std::env::var("HOME"), clang_pin(CLANG_JSON, host)) {
            let mut pin_hex = [0; 64];
            let pin_hex = blaze_hex::encode_array_str(&pin.sha256, &mut pin_hex);
            let candidate = Path::new(&home)
                .join(crate::native_setting::SHELF_DIR)
                .join(pin_hex)
                .join("bin/clang-23");
            if candidate.is_file() {
                target_exe = candidate;
                is_clang = true;
            }
        }
        let target_str = target_exe.to_str().required("utf8 target exe");

        let mut cold_bytes = std::vec::Vec::new();
        let cold_t0 = std::time::Instant::now();
        let cold_ok = bstd::procs::hermetic::feed_nix_runtime_closure(&cx, target_str, alloc, &mut |chunk| {
            cold_bytes.extend_from_slice(chunk);
        })
        .required("cold closure walk");
        let cold_elapsed = cold_t0.elapsed();
        assert!(cold_ok, "expected ELF runtime closure for {target_str}");

        let reader1 = bstd::procs::hermetic::RootReader::new(&cx).required("root reader 1");
        let mut first_bytes = std::vec::Vec::new();
        let first_t0 = std::time::Instant::now();
        let first_ok = bstd::procs::hermetic::feed_nix_runtime_closure_with(
            &reader1,
            Some(&rec_dir),
            &cx,
            target_str,
            alloc,
            &mut |chunk| {
                first_bytes.extend_from_slice(chunk);
            },
        )
        .required("first on-disk record write walk");
        let first_elapsed = first_t0.elapsed();
        assert!(first_ok);
        assert_eq!(cold_bytes, first_bytes, "cold walk and first on-disk record write must feed identical bytes");

        // Verify immutable on-disk records were written into `elf-inodes-v1`.
        let on_disk_dir = rec_root.join(bstd::procs::hermetic::ELF_INODE_RECORD_SUBDIR);
        let written_files: std::vec::Vec<_> = std::fs::read_dir(&on_disk_dir)
            .required("read elf-inodes-v1 dir")
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.is_file())
            .collect();
        assert!(
            written_files.len() >= 2,
            "expected >= 2 persisted ELF inode records on disk, found {}",
            written_files.len()
        );
        for f in &written_files {
            let meta = std::fs::metadata(f).required("record metadata");
            assert!(
                meta.len() <= u64::try_from(bstd::procs::hermetic::MAX_INODE_RECORD_BYTES).required("record limit"),
                "record {} exceeds MAX_INODE_RECORD_BYTES",
                f.display()
            );
        }

        // Warm walk using a BRAND NEW RootReader (proves zero process-memory state is needed!).
        let reader2 = bstd::procs::hermetic::RootReader::new(&cx).required("fresh root reader 2");
        let mut warm_bytes = std::vec::Vec::new();
        let warm_t0 = std::time::Instant::now();
        let warm_ok = bstd::procs::hermetic::feed_nix_runtime_closure_with(
            &reader2,
            Some(&rec_dir),
            &cx,
            target_str,
            alloc,
            &mut |chunk| {
                warm_bytes.extend_from_slice(chunk);
            },
        )
        .required("warm page-cache walk");
        let warm_elapsed = warm_t0.elapsed();
        assert!(warm_ok);
        assert_eq!(cold_bytes, warm_bytes, "warm page-cache hit must be 100% bit-for-bit identical to cold miss");

        let cold_sid = HermeticClangProbe::strategy_id_for_clang(&cx, host, target_str, alloc).required("cold sid");
        let warm_sid = HermeticClangProbe::strategy_id_for_clang_with(
            &reader2,
            Some(&rec_dir),
            &cx,
            host,
            target_str,
            alloc,
        )
        .required("warm sid");
        assert_eq!(cold_sid, warm_sid, "strategy_id must be bit-for-bit identical on cold miss vs warm hit");

        // Corrupt on-disk records (bit flip, truncation, oversized) MUST fail loudly with typed
        // EBADMSG (`code: 74`) instead of silently falling back to live hashing (AGENTS.md Rule 3).
        let orig0 = std::fs::read(&written_files[0]).required("read record 0");
        let mut corrupted = orig0.clone();
        let mid = corrupted.len() / 2;
        corrupted[mid] ^= 0xff;
        std::fs::write(&written_files[0], &corrupted).required("corrupt record 0");
        let err_flip = bstd::procs::hermetic::feed_nix_runtime_closure_with(
            &reader2,
            Some(&rec_dir),
            &cx,
            target_str,
            alloc,
            &mut |_| {},
        )
        .expect_err("bit-flipped on-disk record must fail loudly with EBADMSG");
        assert!(
            matches!(err_flip, bstd::procs::hermetic::Fault::Host { code: 74, call } if call.contains("corrupt")),
            "expected EBADMSG corruption error on bit-flip, got {err_flip:?}"
        );
        std::fs::write(&written_files[0], b"BZELFIN1").required("truncate record 0");
        let err_trunc = bstd::procs::hermetic::feed_nix_runtime_closure_with(
            &reader2,
            Some(&rec_dir),
            &cx,
            target_str,
            alloc,
            &mut |_| {},
        )
        .expect_err("truncated on-disk record must fail loudly with EBADMSG");
        assert!(
            matches!(err_trunc, bstd::procs::hermetic::Fault::Host { code: 74, call } if call.contains("corrupt")),
            "expected EBADMSG corruption error on truncation, got {err_trunc:?}"
        );
        std::fs::write(
            &written_files[0],
            std::vec![0u8; bstd::procs::hermetic::MAX_INODE_RECORD_BYTES + 16],
        )
        .required("oversize record 0");
        let err_big = bstd::procs::hermetic::feed_nix_runtime_closure_with(
            &reader2,
            Some(&rec_dir),
            &cx,
            target_str,
            alloc,
            &mut |_| {},
        )
        .expect_err("oversized on-disk record must fail loudly with EBADMSG");
        assert!(
            matches!(err_big, bstd::procs::hermetic::Fault::Host { code: 74, call } if call.contains("corrupt")),
            "expected EBADMSG corruption error on oversized record, got {err_big:?}"
        );
        // Removing the corrupted file cleanly recomputes & republishes the exact same bytes.
        std::fs::remove_file(&written_files[0]).required("remove corrupt record 0");
        let mut recovered_bytes = std::vec::Vec::new();
        let rec_ok = bstd::procs::hermetic::feed_nix_runtime_closure_with(
            &reader2,
            Some(&rec_dir),
            &cx,
            target_str,
            alloc,
            &mut |chunk| {
                recovered_bytes.extend_from_slice(chunk);
            },
        )
        .required("clean recompute after removing corrupt record");
        assert!(rec_ok);
        assert_eq!(cold_bytes, recovered_bytes, "recomputed closure after removing corrupt record must match cold");

        // 32-thread concurrent burst over on-disk records via the kernel page cache.
        let conc_t0 = std::time::Instant::now();
        let handles: std::vec::Vec<_> = (0..32)
            .map(|_| {
                let r = blaze_own::Share::share(&reader2);
                let io_c = blaze_own::Share::share(&io);
                let d_c = blaze_own::Share::share(&rec_dir);
                let path = target_str.to_owned();
                let want = cold_bytes.clone();
                std::thread::spawn(move || {
                    let a = blaze_own::testing::heap().alloc();
                    let tcx = io_c.cx(super::Duration::from_secs(30), bstd::mem::TASK_FRAME).required("tcx");
                    for _ in 0..3 {
                        let mut got = std::vec::Vec::new();
                        let ok = bstd::procs::hermetic::feed_nix_runtime_closure_with(
                            &r,
                            Some(&d_c),
                            &tcx,
                            &path,
                            a,
                            &mut |c| {
                                got.extend_from_slice(c);
                            },
                        )
                        .required("concurrent walk");
                        assert!(ok);
                        assert_eq!(got, want);
                    }
                })
            })
            .collect();
        for h in handles {
            h.join().required("concurrent worker");
        }
        let conc_elapsed = conc_t0.elapsed();
        std::println!(
            "c-probe closure ({}): cold={cold_elapsed:?}, first_disk={first_elapsed:?}, warm_page_cache={warm_elapsed:?}, 32x3_concurrent={conc_elapsed:?}, on_disk_records={}",
            if is_clang { "clang-23" } else { "test-exe" },
            written_files.len(),
        );

        // 2. Synthetic ELF64 executable + temp DT_RUNPATH shared library: prove same-size in-place
        //    mutation, size-changing mutation, and atomic rename replacement all change the digest.
        let e_machine: u16 = if cfg!(target_arch = "aarch64") { 183 } else { 62 };
        let build_so = |payload: &[u8]| -> std::vec::Vec<u8> {
            let mut buf = std::vec![0u8; 128];
            buf[0..6].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1]);
            buf[6] = 1;
            buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
            buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
            buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
            buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
            buf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum = 1 (PT_LOAD)
            buf[64..68].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
            buf[72..80].copy_from_slice(&0u64.to_le_bytes()); // p_offset
            buf[80..88].copy_from_slice(&0u64.to_le_bytes()); // p_vaddr
            buf[96..104].copy_from_slice(&(128u64 + u64::try_from(payload.len()).required("payload size")).to_le_bytes()); // p_filesz
            buf.extend_from_slice(payload);
            buf
        };
        let host_interp: &[u8] = if cfg!(target_arch = "aarch64") {
            b"/lib/ld-linux-aarch64.so.1"
        } else {
            b"/lib64/ld-linux-x86-64.so.2"
        };
        let tmp_dir = std::env::temp_dir().join(format!("blaze-cprobe-mut-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).required("create tmp_dir");
        let tmp_dir_bytes = tmp_dir.to_str().required("utf8 tmp_dir").as_bytes();

        let build_exe = || -> std::vec::Vec<u8> {
            let interp_off = 256u64;
            let dyn_off = 512u64;
            let strtab_off = 768u64;
            let soname = b"libblaze_mut_test.so\0";
            let mut strtab = std::vec::Vec::new();
            strtab.push(0); // off 0: ""
            let needed_str_off = u64::try_from(strtab.len()).required("string offset");
            strtab.extend_from_slice(soname);
            let runpath_str_off = u64::try_from(strtab.len()).required("string offset");
            strtab.extend_from_slice(tmp_dir_bytes);
            strtab.push(0);

            let soff = usize::try_from(strtab_off).required("string table offset");
            let total_size = soff + strtab.len() + 16;
            let mut buf = std::vec![0u8; total_size];
            buf[0..6].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1]);
            buf[6] = 1;
            buf[16..18].copy_from_slice(&3u16.to_le_bytes());
            buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
            buf[32..40].copy_from_slice(&64u64.to_le_bytes());
            buf[54..56].copy_from_slice(&56u16.to_le_bytes());
            buf[56..58].copy_from_slice(&3u16.to_le_bytes()); // PT_LOAD, PT_INTERP, PT_DYNAMIC
            let p0 = 64;
            buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
            buf[p0 + 8..p0 + 16].copy_from_slice(&0u64.to_le_bytes());
            buf[p0 + 16..p0 + 24].copy_from_slice(&0u64.to_le_bytes());
            buf[p0 + 32..p0 + 40].copy_from_slice(&u64::try_from(total_size).required("ELF size").to_le_bytes());
            let p1 = 64 + 56;
            buf[p1..p1 + 4].copy_from_slice(&3u32.to_le_bytes());
            buf[p1 + 8..p1 + 16].copy_from_slice(&interp_off.to_le_bytes());
            buf[p1 + 32..p1 + 40].copy_from_slice(&u64::try_from(host_interp.len() + 1).required("interpreter size").to_le_bytes());
            let p2 = 64 + 112;
            buf[p2..p2 + 4].copy_from_slice(&2u32.to_le_bytes());
            buf[p2 + 8..p2 + 16].copy_from_slice(&dyn_off.to_le_bytes());
            buf[p2 + 32..p2 + 40].copy_from_slice(&64u64.to_le_bytes());
            let ioff = usize::try_from(interp_off).required("interpreter offset");
            buf[ioff..ioff + host_interp.len()].copy_from_slice(host_interp);
            buf[ioff + host_interp.len()] = 0;
            let doff = usize::try_from(dyn_off).required("dynamic table offset");
            let entries: [(u64, u64); 4] = [
                (5, strtab_off),
                (1, needed_str_off),
                (29, runpath_str_off),
                (0, 0),
            ];
            for (i, (tag, val)) in entries.into_iter().enumerate() {
                buf[doff + i * 16..doff + i * 16 + 8].copy_from_slice(&tag.to_le_bytes());
                buf[doff + i * 16 + 8..doff + i * 16 + 16].copy_from_slice(&val.to_le_bytes());
            }
            buf[soff..soff + strtab.len()].copy_from_slice(&strtab);
            buf
        };

        let exe_path = tmp_dir.join("probe_bin");
        let so_path = tmp_dir.join("libblaze_mut_test.so");
        std::fs::write(&exe_path, build_exe()).required("write probe_bin");
        std::fs::write(&so_path, build_so(b"PAYLOAD_AAAA")).required("write so A");

        let hash_closure = |r: &bstd::procs::hermetic::RootReader, d: Option<&bstd::fs::Dir<bstd::fs::ReadWrite>>| -> [u8; 32] {
            let mut h = blaze_sha256::Sha256::new();
            let ok = bstd::procs::hermetic::feed_nix_runtime_closure_with(
                r,
                d,
                &cx,
                exe_path.to_str().required("utf8 exe"),
                alloc,
                &mut |chunk| { h.update(chunk); },
            )
            .required("synthetic closure walk");
            assert!(ok);
            h.finish()
        };

        let dig_a = hash_closure(&reader2, Some(&rec_dir));
        // Same-size in-place write (racy-clean window prevents stale hit!).
        {
            use std::io::Write as _;
            let mut f = std::fs::OpenOptions::new().write(true).open(&so_path).required("open so in-place");
            f.write_all(&build_so(b"PAYLOAD_BBBB")).required("overwrite same-size in-place");
        }
        let dig_b = hash_closure(&reader2, Some(&rec_dir));
        assert_ne!(dig_a, dig_b, "same-size in-place mutation of shared library must invalidate closure digest");

        // Size-changing in-place write.
        std::fs::write(&so_path, build_so(b"PAYLOAD_CCCCCCCC")).required("write so C");
        let dig_c = hash_closure(&reader2, Some(&rec_dir));
        assert_ne!(dig_b, dig_c, "size-changing mutation of shared library must invalidate closure digest");

        // Atomic rename replacement (new inode).
        let so_tmp = tmp_dir.join("libblaze_mut_test.so.new");
        std::fs::write(&so_tmp, build_so(b"PAYLOAD_DDDDDDDD")).required("write so D");
        std::fs::rename(&so_tmp, &so_path).required("atomic rename so");
        let dig_d = hash_closure(&reader2, Some(&rec_dir));
        assert_ne!(dig_c, dig_d, "atomic rename replacement of shared library must invalidate closure digest");

        // Fresh cold RootReader without record_dir must agree bit-for-bit with dig_d.
        let fresh_reader = bstd::procs::hermetic::RootReader::new(&cx).required("fresh reader");
        assert_eq!(dig_d, hash_closure(&fresh_reader, None), "cold reader must match on-disk record reader after mutation");

        let _ = std::fs::remove_dir_all(&tmp_dir);
        let _ = std::fs::remove_dir_all(&rec_root);
    }

    /// Real `bstd::test::seeded` (`blaze_core::sim::Sim`) DST driving the ACTUAL production
    /// `DirInodeRecordIo` publisher across power cuts, write/sync/rename faults, and two racing
    /// independent peer worlds sharing the simulated disk (AGENTS.md Rules 23, 43 & 51).
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn elf_inode_dir_sim_program(
        io: &bstd::io::Io,
        plant: bstd::procs::hermetic::InodeRecordPlant,
    ) -> Result<(), bstd::procs::hermetic::Fault> {
        use bstd::procs::hermetic::{
            DirInodeRecordIo, ELF_INODE_RECORD_SUBDIR, Fault, InodeRecord, InodeStamp,
            lookup_inode_record, publish_inode_record,
        };
        const NOW_SEC: i64 = 1_700_000_100;
        const KEYS: usize = 8;
        let make_rec = |idx: usize| -> InodeRecord {
            let st = InodeStamp {
                dev: 42,
                ino: 2000 + u64::try_from(idx).unwrap_or(0),
                mode: 0o100_644,
                size: 4096 + i64::try_from(idx).unwrap_or(0) * 512,
                mtime_sec: NOW_SEC - 3600 - i64::try_from(idx).unwrap_or(0) * 10,
                mtime_nsec: 123_456,
                ctime_sec: NOW_SEC - 3600 - i64::try_from(idx).unwrap_or(0) * 10,
                ctime_nsec: 123_456,
            };
            let shared = blaze_own::testing::heap().shared();
            // InodeRecord owns shared byte buffers. Copy only at the record boundary.
            // Span > 1 KiB (multiple simulated disk sectors) so unsynced/direct writes tear on power cuts.
            let needed = with alloc = shared.local() {
                let mut bytes = crate::guarded::Scratch::new();
                for j in 0..48usize {
                    let s = std::format!("libprobe_sim_{idx}_{j:02}.so.1\0");
                    bytes.extend_from_slice(s.as_bytes());
                }
                bytes
            };
            let tag = u8::try_from((idx * 19 + 3) & 0xff).unwrap_or(1);
            InodeRecord {
                stamp: st,
                digest: Some((u64::try_from(st.size).unwrap_or(0), [tag; 32])),
                e_machine: 183,
                has_dyn: true,
                interp: b"/lib/ld-linux-aarch64.so.1".as_slice().to_owned_in(shared),
                runpath: Some(b"/nix/store/demo-clang-closure/lib".as_slice().to_owned_in(shared)),
                rpath: None,
                needed_blob: needed.as_slice().to_owned_in(shared),
            }
        };

        let root = io.need_fs().map_err(|_| Fault::Host { call: "sim fs", code: 5 })?.root();
        let sub_path = bstd::path::Path::new(ELF_INODE_RECORD_SUBDIR)
            .map_err(|_| Fault::Host { call: "sub path", code: 22 })?;
        let rec_dir = root.subdir(&sub_path);
        let cx = io
            .cx(super::Duration::from_secs(30), bstd::mem::TASK_FRAME)
            .map_err(|_| Fault::Host { call: "sim cx", code: 110 })?;
        let dir_io = DirInodeRecordIo::new(&rec_dir, &cx);

        // Post-crash oracle: after ANY power cut or I/O failure, every key must read back either
        // Absent (`Ok(None)`) or the exact oracle record — NEVER a torn/corrupt record (`code: 74`).
        for k in 0..KEYS {
            let want = make_rec(k);
            match lookup_inode_record(&dir_io, want.stamp, NOW_SEC, true, plant) {
                Ok(None) => {}
                Ok(Some(got)) => {
                    assert_eq!(got, want, "elf inode sim oracle: key {k} survived crash with mismatched record");
                }
                Err(Fault::Host { code: 74, call }) => {
                    panic!("elf inode sim oracle: key {k} left torn/corrupt after power cut ({call})");
                }
                Err(other) => return Err(other),
            }
        }

        // Two independent racing peer worlds sharing the simulated disk.
        let peer_a = io
            .peer_world_for_test(Some(0x1111_aaaa_0000_0001))
            .ok_or(Fault::Host { call: "peer a", code: 5 })?;
        let peer_b = io
            .peer_world_for_test(Some(0x2222_bbbb_0000_0002))
            .ok_or(Fault::Host { call: "peer b", code: 5 })?;
        let cx_a = peer_a
            .cx(super::Duration::from_secs(30), bstd::mem::TASK_FRAME)
            .map_err(|_| Fault::Host { call: "cx a", code: 110 })?;
        let cx_b = peer_b
            .cx(super::Duration::from_secs(30), bstd::mem::TASK_FRAME)
            .map_err(|_| Fault::Host { call: "cx b", code: 110 })?;
        let dir_a = peer_a.need_fs().map_err(|_| Fault::Host { call: "fs a", code: 5 })?.root().subdir(&sub_path);
        let dir_b = peer_b.need_fs().map_err(|_| Fault::Host { call: "fs b", code: 5 })?.root().subdir(&sub_path);
        let io_a = DirInodeRecordIo::new(&dir_a, &cx_a);
        let io_b = DirInodeRecordIo::new(&dir_b, &cx_b);

        for k in 0..KEYS {
            let want = make_rec(k);
            if k % 2 == 0 {
                let _ = publish_inode_record(&io_a, &want, NOW_SEC, plant)?;
                let _ = publish_inode_record(&io_b, &want, NOW_SEC, plant)?;
            } else {
                let _ = publish_inode_record(&io_b, &want, NOW_SEC, plant)?;
                let _ = publish_inode_record(&io_a, &want, NOW_SEC, plant)?;
            }
            let got_a = lookup_inode_record(&io_a, want.stamp, NOW_SEC, true, plant)?;
            let got_b = lookup_inode_record(&io_b, want.stamp, NOW_SEC, true, plant)?;
            assert_eq!(got_a.as_ref(), Some(&want), "elf inode sim oracle: peer A mismatch on key {k}");
            assert_eq!(got_b.as_ref(), Some(&want), "elf inode sim oracle: peer B mismatch on key {k}");
        }
        Ok(())
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn elf_inode_record_dst_survives_sim_crashes_and_concurrent_peers() {
        match bstd::test::seeded(
            "blaze-proc-macro",
            module_path!(),
            "elf_inode_dir_crash",
            bstd::test::Seeds::DEFAULT.from(0, 200),
            bstd::test::Given::NOTHING,
            |_: &bstd::cx::Cx, io: bstd::io::Io| {
                elf_inode_dir_sim_program(&io, bstd::procs::hermetic::InodeRecordPlant::None)
                    .map_err(|e| std::format!("{e:?}"))
            },
        ) {
            Ok(passed) => {
                assert!(passed.counts.cuts > 50, "too few power cuts: {:?}", passed.counts);
                assert!(passed.counts.failures > 50, "too few failures: {:?}", passed.counts);
            }
            Err(failed) => panic!("{failed}"),
        }
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn elf_inode_record_dst_catches_all_four_planted_bugs() {
        use bstd::procs::hermetic::{
            DirInodeRecordIo, ELF_INODE_RECORD_SUBDIR, Fault, InodeRecord, InodeRecordPlant,
            InodeStamp, MAX_INODE_RECORD_BYTES, RecordCorrupt, decode_record_with_parser,
            encode_record, encode_record_with_parser, lookup_inode_record, publish_inode_record,
            publish_inode_record_capped,
        };

        // 1. Planted DirectWrite caught by `bstd::test::seeded` power cuts on production DirInodeRecordIo!
        match bstd::test::seeded(
            "blaze-proc-macro",
            module_path!(),
            "elf_inode_dir_direct_write_plant",
            bstd::test::Seeds::DEFAULT.from(0, 100),
            bstd::test::Given::NOTHING,
            |_: &bstd::cx::Cx, io: bstd::io::Io| {
                elf_inode_dir_sim_program(&io, InodeRecordPlant::DirectWrite)
                    .map_err(|e| std::format!("{e:?}"))
            },
        ) {
            Ok(passed) => panic!("planted DirectWrite was not caught in {} starts", passed.starts),
            Err(failed) => {
                let said = std::format!("{failed}");
                assert!(
                    said.contains("elf inode sim oracle"),
                    "planted DirectWrite failed for unexpected reason: {said}"
                );
            }
        }

        // 2. Parser-identity rollover + production `DirInodeRecordIo` under `Io::sim` +
        //    `Sim::short_reads` + bounded cap + corruption reporting + 3 remaining planted bugs.
        let run_validation = |plant: InodeRecordPlant| -> Result<(), std::string::String> {
            const NOW_SEC: i64 = 1_700_000_100;
            let make_rec = |idx: u64| -> InodeRecord {
                let st = InodeStamp {
                    dev: 9,
                    ino: 5000 + idx,
                    mode: 0o100_644,
                    size: 4096 + i64::try_from(idx).unwrap_or(0) * 64,
                    mtime_sec: NOW_SEC - 3600,
                    mtime_nsec: 1,
                    ctime_sec: NOW_SEC - 3600,
                    ctime_nsec: 1,
                };
                let shared = blaze_own::testing::heap().shared();
                let needed = with alloc = shared.local() {
                    let mut bytes = crate::guarded::Scratch::new();
                    for j in 0..32u32 {
                        let s = std::format!("libsim_{idx}_{j:02}.so.1\0");
                        bytes.extend_from_slice(s.as_bytes());
                    }
                    bytes
                };
                InodeRecord {
                    stamp: st,
                    digest: Some((u64::try_from(st.size).unwrap_or(0), [u8::try_from(idx & 0xff).unwrap_or(1); 32])),
                    e_machine: 183,
                    has_dyn: true,
                    interp: b"/lib/ld-linux-aarch64.so.1".as_slice().to_owned_in(shared),
                    runpath: None,
                    rpath: None,
                    needed_blob: needed.as_slice().to_owned_in(shared),
                }
            };

            let rec0 = make_rec(1);
            let rec1 = make_rec(2);
            // Parser-identity rollover check.
            assert_ne!(
                rec0.stamp.record_key_hex_with_parser(&[0xaa; 32]),
                rec0.stamp.record_key_hex_with_parser(&[0xbb; 32]),
                "parser identity change must roll inode record key"
            );
            let enc_a = encode_record_with_parser(&rec0, &[0xaa; 32]).ok_or("enc_a")?;
            if plant != InodeRecordPlant::SkipChecksum {
                assert_eq!(
                    decode_record_with_parser(enc_a.as_slice(), rec0.stamp, &[0xbb; 32], plant),
                    Err(RecordCorrupt::BadChecksum)
                );
            }

            let io = bstd::io::Io::sim(77);
            let root = io.need_fs().map_err(|_| "no fs")?.root();
            let sub = bstd::path::Path::new(ELF_INODE_RECORD_SUBDIR).map_err(|_| "sub")?;
            let rec_dir = root.subdir(&sub);
            let cx = io.cx(super::Duration::from_secs(30), bstd::mem::TASK_FRAME).map_err(|_| "cx")?;
            let dir_io = DirInodeRecordIo::new(&rec_dir, &cx);

            publish_inode_record(&dir_io, &rec0, NOW_SEC, plant).map_err(|e| std::format!("pub0: {e:?}"))?;
            let short_dir = blaze_core::FileName::new(ELF_INODE_RECORD_SUBDIR).ok_or("short dir")?;
            io.with_sim(|sim| sim.short_reads(short_dir, 1)).ok_or("expected sim")?;
            let got = lookup_inode_record(&dir_io, rec0.stamp, NOW_SEC, true, plant)
                .map_err(|e| std::format!("short read: {e:?}"))?;
            if got.as_ref() != Some(&rec0) {
                return Err("short-read oracle: truncated record under Sim::short_reads".into());
            }

            let k0_buf = rec0.stamp.record_key_hex();
            let k0_str = core::str::from_utf8(&k0_buf).required("UTF-8 key");
            let k0 = bstd::path::Path::new(k0_str).map_err(|_| "k0")?;

            // Bit-flip -> EBADMSG (catches SkipChecksum).
            let mut flipped = encode_record(&rec0).ok_or("enc0")?.as_slice().to_vec();
            flipped[85] ^= 0x5a;
            rec_dir.publish(&cx, &k0, bstd::fs::Content::bytes(&flipped), bstd::fs::Durable::No).map_err(|_| "flip")?;
            match lookup_inode_record(&dir_io, rec0.stamp, NOW_SEC, true, plant) {
                Err(Fault::Host { code: 74, .. }) => {}
                other @ (Ok(_) | Err(_)) => return Err(std::format!("corrupt checksum oracle: got {other:?}")),
            }

            // Wrong-stamp valid record under k0 -> EBADMSG (catches SkipStampCheck).
            let raw1 = encode_record(&rec1).ok_or("enc1")?;
            rec_dir.publish(&cx, &k0, bstd::fs::Content::bytes(raw1.as_slice()), bstd::fs::Durable::No).map_err(|_| "swap")?;
            match lookup_inode_record(&dir_io, rec0.stamp, NOW_SEC, true, plant) {
                Err(Fault::Host { code: 74, .. }) => {}
                other @ (Ok(_) | Err(_)) => return Err(std::format!("wrong-stamp oracle: got {other:?}")),
            }

            // Oversized -> EBADMSG.
            rec_dir
                .publish(&cx, &k0, bstd::fs::Content::bytes(&std::vec![0u8; MAX_INODE_RECORD_BYTES + 1]), bstd::fs::Durable::No)
                .map_err(|_| "big")?;
            match lookup_inode_record(&dir_io, rec0.stamp, NOW_SEC, true, plant) {
                Err(Fault::Host { code: 74, .. }) => {}
                other @ (Ok(_) | Err(_)) => return Err(std::format!("oversized oracle: got {other:?}")),
            }
            rec_dir.remove(&cx, &k0, bstd::fs::Durable::No).map_err(|_| "rm")?;

            // Racy-clean guard (catches SkipRacyClean).
            let racy_st = InodeStamp { ctime_sec: NOW_SEC - 1, ..rec1.stamp };
            let racy_rec = InodeRecord { stamp: racy_st, ..make_rec(3) };
            if publish_inode_record(&dir_io, &racy_rec, NOW_SEC, plant).map_err(|e| std::format!("racy: {e:?}"))? {
                return Err("racy-clean oracle: published record within 2s window".into());
            }

            // Bounded cap eviction (`max_entries = 4` across 10 distinct stamps).
            let clock = io.need_clock().map_err(|_| "clock")?;
            for i in 10..20u64 {
                let rec = make_rec(i);
                let _ = publish_inode_record_capped(&dir_io, &rec, NOW_SEC, 4, plant)
                    .map_err(|e| std::format!("cap {i}: {e:?}"))?;
                let _ = clock.sleep(&cx, super::Duration::from_millis(5));
            }
            let entries = rec_dir.own_entries(&cx).map_err(|_| "entries")?;
            let count = (0..entries.len())
                .filter(|&i| entries.kind(i) == bstd::fs::EntryKind::File && !entries.name(i).ends_with(".bstd-new"))
                .count();
            if count > 4 {
                return Err(std::format!("bounded cap oracle: expected <= 4 files, found {count}"));
            }
            Ok(())
        };

        run_validation(InodeRecordPlant::None).required("clean validation sim must pass");
        let e_ck = run_validation(InodeRecordPlant::SkipChecksum).expect_err("must catch SkipChecksum");
        assert!(e_ck.contains("corrupt checksum oracle"), "unexpected: {e_ck}");
        let e_rc = run_validation(InodeRecordPlant::SkipRacyClean).expect_err("must catch SkipRacyClean");
        assert!(e_rc.contains("racy-clean oracle"), "unexpected: {e_rc}");
        let e_st = run_validation(InodeRecordPlant::SkipStampCheck).expect_err("must catch SkipStampCheck");
        assert!(e_st.contains("wrong-stamp oracle"), "unexpected: {e_st}");
    }

    #[test]
    fn c_probe_propagates_caller_cancellation_and_deadline_without_spawning_clang() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use blaze_build_script::c_tasks_probe::{
            self, CanonicalProbe, ProbeAnswer, ProbeAnswerer,
        };
        use blaze_ids::ContentId;
        use blaze_own::{Alloc, Arc as OwnArc, Share, SharedAlloc};

        struct CountingAnswerer {
            id_calls: OwnArc<AtomicUsize, SharedAlloc<'static>>,
            answer_calls: OwnArc<AtomicUsize, SharedAlloc<'static>>,
        }
        impl ProbeAnswerer for CountingAnswerer {
            fn id<'a>(&self, _alloc: Alloc<'a>) -> Result<ContentId, GuardedString<'a>> {
                self.id_calls.fetch_add(1, Ordering::SeqCst);
                Ok(ContentId([0xaa; 32]))
            }
            fn answer<'a, 'b>(
                &self,
                _probe: &CanonicalProbe<'_, '_>,
                _input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
                alloc: Alloc<'a>,
            ) -> Result<ProbeAnswer<'a>, GuardedString<'a>> {
                self.answer_calls.fetch_add(1, Ordering::SeqCst);
                Ok(ProbeAnswer {
                    code: 0,
                    stdout: GuardedString::from_str_in("ok", alloc),
                    stderr: GuardedString::from_str_in("", alloc),
                })
            }
        }

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let alloc = heap.alloc();
        let clang_pin = [0x11u8; 32];
        let spawn = c_tasks_probe::Spawn {
            program: "cc",
            args: &["-E", "-"],
            env: &[],
            out_dir: "/out",
            sdk: "",
            mount: "/out",
            sdk_id: "",
            stdin: b"",
        };
        let probe = c_tasks_probe::canonicalize(
            ContentId([0xaa; 32]),
            &clang_pin,
            &spawn,
            |_| None,
            alloc,
        )
        .required("canonicalize probe");

        let id_calls = OwnArc::new_in(AtomicUsize::new(0), shared);
        let answer_calls = OwnArc::new_in(AtomicUsize::new(0), shared);
        let base_probes = super::CScriptProbes {
            answerer: OwnArc::new_in(
                CountingAnswerer {
                    id_calls: id_calls.share(),
                    answer_calls: answer_calls.share(),
                },
                shared,
            ),
            #[cfg(target_os = "linux")]
            hermetic: None,
            records: OwnArc::new_in(super::MemCProbeStore::new_in(shared), shared),
            sdk_dir: OwnArc::from_str_in("", shared),
            sdk_id: OwnArc::from_str_in("", shared),
            sdk_digest: [0; 32],
            clang_sha256: clang_pin,
        };
        let setting = super::CProbeSetting::Ready(base_probes);

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(79, bstd::io::Limits::USUAL));
        let cx = io.cx(super::Duration::from_secs(10), bstd::mem::TASK_FRAME).required("sim cx");

        // 1. Pre-cancelled caller Cx bound through `CProbeSetting::with_cx` rejects immediately
        //    with zero calls to `answerer.id` or `answerer.answer`.
        let mut saw_cancelled_answer = false;
        let mut saw_cancelled_id = false;
        let _ = cx.scope_with(|scope| {
            scope.cancel();
            let bound_setting = setting.with_cx(scope.cx());
            let ready = bound_setting.ready().required("ready setting");
            let id_err = ready.answerer.id(alloc).expect_err("cancelled id must fail");
            saw_cancelled_id = id_err.as_str().contains("cancelled");
            let ans_err = ready
                .answerer
                .answer(&probe, &mut |_| None, alloc)
                .expect_err("cancelled answer must fail");
            saw_cancelled_answer = ans_err.as_str().contains("cancelled");
        });
        assert!(saw_cancelled_id, "cancelled bound id must report cancellation");
        assert!(saw_cancelled_answer, "cancelled bound answer must report cancellation");
        assert_eq!(id_calls.load(Ordering::SeqCst), 0, "cancelled bound id must not invoke underlying answerer");
        assert_eq!(answer_calls.load(Ordering::SeqCst), 0, "cancelled bound answer must not invoke underlying answerer");

        // 2. Expired caller deadline rejects immediately without invoking the answerer.
        let clock = io.need_clock().required("sim clock");
        let short_cx = io.cx(super::Duration::from_millis(5), bstd::mem::TASK_FRAME).required("short cx");
        let _ = clock.sleep(&cx, super::Duration::from_millis(20));
        let expired_setting = setting.with_cx(&short_cx);
        let expired_ready = expired_setting.ready().required("ready expired");
        let exp_err = expired_ready
            .answerer
            .answer(&probe, &mut |_| None, alloc)
            .expect_err("expired deadline must fail");
        assert!(exp_err.as_str().contains("deadline"), "unexpected expired error: {exp_err}");
        assert_eq!(answer_calls.load(Ordering::SeqCst), 0, "expired bound answer must not invoke underlying answerer");

        // 3. On Linux, real `HermeticClangProbe::answer_in_cx` AND `CScriptProbes::with_cx`
        //    (`BoundHermetic`) under a pre-cancelled caller Cx return `cancelled` immediately
        //    BEFORE creating any work dir or spawning clang.
        #[cfg(target_os = "linux")]
        {
            let sim_fs = io.need_fs().required("sim fs");
            let sim_root = sim_fs.root();
            let shelf_rel = bstd::path::Path::new("shelf").required("rel");
            let work_rel = bstd::path::Path::new("work").required("rel");
            let shelf_cap = sim_root
                .make_dir(&cx, &shelf_rel, bstd::fs::Durable::No)
                .required("mkdir shelf");
            let work_base = sim_root
                .make_dir(&cx, &work_rel, bstd::fs::Durable::No)
                .required("mkdir work");
            let hermetic = super::HermeticClangProbe::from_shelf_dir(
                blaze_own::Share::share(&io),
                shelf_cap,
                work_base.clone(),
                None,
                "tasks",
                Path::new("/shelf"),
                "x86_64-unknown-linux-gnu",
                None,
                Path::new("/work/tasks").to_path_buf(),
                shared,
                alloc,
            )
            .required("construct HermeticClangProbe");
            let hermetic_arc = OwnArc::new_in(hermetic, shared);
            let hermetic_probes = super::CScriptProbes {
                answerer: OwnArc::new_in(super::SharedHermetic(blaze_own::Share::share(&hermetic_arc)), shared),
                hermetic: Some(blaze_own::Share::share(&hermetic_arc)),
                records: OwnArc::new_in(super::MemCProbeStore::new_in(shared), shared),
                sdk_dir: OwnArc::from_str_in("", shared),
                sdk_id: OwnArc::from_str_in("", shared),
                sdk_digest: [0; 32],
                clang_sha256: clang_pin,
            };
            let mut hermetic_cancelled = false;
            let mut bound_hermetic_cancelled = false;
            let _ = cx.scope_with(|scope| {
                scope.cancel();
                let err = hermetic_arc
                    .answer_in_cx(scope.cx(), &probe, &mut |_| None, alloc)
                    .expect_err("cancelled HermeticClangProbe::answer_in_cx must fail immediately");
                hermetic_cancelled = err.as_str().contains("cancelled");

                let bound_hp = hermetic_probes.with_cx(scope.cx());
                let err2 = bound_hp
                    .answerer
                    .answer(&probe, &mut |_| None, alloc)
                    .expect_err("cancelled BoundHermetic::answer must fail immediately");
                bound_hermetic_cancelled = err2.as_str().contains("cancelled");
            });
            assert!(hermetic_cancelled, "HermeticClangProbe::answer_in_cx must report cancellation");
            assert!(bound_hermetic_cancelled, "BoundHermetic::answer must report cancellation");
            let work_entries = work_base.own_entries(&cx).required("list work dir").len();
            assert_eq!(work_entries, 0, "cancelled probe must not create any task directory or spawn clang");
        }
    }

    /// Positive + negative proof (Rules 3, 19, 23, 43) that `open_command_c_probes` isolates
    /// `elf_record_dir` onto its own dedicated `Io` (distinct from `blaze_v2` /
    /// `HermeticClangProbe.io`):
    /// 1. Native `open_command_c_probes` creates `elf_record_dir` on an independent driver world
    ///    (`!hermetic.io.shares_world(...)`) writing directly under
    ///    `.blaze/build-script/records/elf-inodes-v1/`.
    /// 2. Deterministic simulation contention proof (zero real threads, zero wall-clock sleeps)
    ///    with a planted pre-fix control (`ElfIoPlant::SharedWithProbeIo`): while `probe_io` has
    ///    reads held (`Sim::hold_reads`), `DirInodeRecordIo` on the isolated `elf_record_dir`
    ///    world completes cleanly under both an isolated `Cx` and a `probe_io`-hosted `Cx`,
    ///    whereas the planted pre-fix shared-`Io` case deterministically stops at its virtual
    ///    deadline with typed `Fault::HostStopped { call: "read elf inode record", why:
    ///    Stopped::Deadline { .. } }` (never collapsing to opaque `Fault::Host { code: 110 }`).
    ///    Pre-cancelled callers also surface typed `Fault::HostStopped { why: Stopped::Cancelled }`.
    /// 3. If `.blaze/build-script/records/elf-inodes-v1` is a regular file,
    ///    `open_command_c_probes` refuses loudly with `CProbeSetting::Unavailable` rather than
    ///    silently downgrading.
    #[cfg(target_os = "linux")]
    #[test]
    fn open_command_c_probes_isolates_elf_record_io_and_reports_typed_deadline_stop() {
        use bstd::procs::hermetic::{DirInodeRecordIo, ELF_INODE_RECORD_SUBDIR, Fault, InodeRecordIo, RecordRead};

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum ElfIoPlant {
            /// Post-fix: `elf_record_dir` sits on its own dedicated `Io`.
            Isolated,
            /// Planted pre-fix bug: `elf_record_dir` shares `probe_io` (`blaze_v2.subdir(...)`).
            SharedWithProbeIo,
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let base = std::env::temp_dir().join(format!(
            "blaze-cprobe-elf-iso-{}-{}",
            std::process::id(),
            super::PROBE_SEQ.fetch_add(1, super::Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).required("create temp home");

        let (tmp_io, _tmp_dir) = crate::record::native_world(&std::env::temp_dir()).required("tmp world");
        let tmp_fs = tmp_io.fs().required("tmp fs");
        let tmp_cx = tmp_io.cx(super::Duration::from_secs(5), bstd::mem::TASK_FRAME).required("tmp cx");

        let setting = super::open_command_c_probes(
            &tmp_cx,
            &tmp_fs,
            &base.to_string_lossy(),
            "x86_64-unknown-linux-gnu",
            None,
            alloc,
        );
        let CProbeSetting::Ready(probes) = setting else {
            panic!("expected Ready CProbeSetting for x86_64-unknown-linux-gnu");
        };
        let hermetic = probes.hermetic.as_ref().required("Linux Ready setting must hold HermeticClangProbe");
        let elf_dir = hermetic
            .elf_record_dir
            .as_ref()
            .required("open_command_c_probes must provide dedicated elf_record_dir");

        // 1. Structural isolation: `elf_record_dir` must NOT share `hermetic.io`'s world/poll lock.
        assert!(
            !hermetic.io.shares_world(elf_dir.world()),
            "elf_record_dir must use its own dedicated Io, not blaze_v2's probe Io"
        );
        assert!(
            !hermetic.shelf_dir_cap.world().shares_world(elf_dir.world()),
            "elf_record_dir must not share shelf_dir_cap's Io"
        );
        assert!(
            !hermetic.work_base_dir.world().shares_world(elf_dir.world()),
            "elf_record_dir must not share work_base_dir's Io"
        );
        assert!(
            hermetic.elf_record_io().shares_world(elf_dir.world()),
            "HermeticClangProbe::elf_record_io must select elf_record_dir's dedicated Io"
        );

        // Publish and read back through the isolated `elf_record_dir` and verify path parity.
        let sample_key = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let payload = b"isolated-elf-inode-record-payload";
        let pub_cx = elf_dir
            .world()
            .cx(super::Duration::from_secs(5), bstd::mem::TASK_FRAME)
            .required("elf pub cx");
        DirInodeRecordIo::new(elf_dir, &pub_cx)
            .publish_atomic(sample_key, payload)
            .required("publish via isolated elf_record_dir");
        let on_disk = base
            .join(blaze_paths::home::ROOT)
            .join(ELF_INODE_RECORD_SUBDIR)
            .join(sample_key);
        assert!(on_disk.is_file(), "expected record at {}", on_disk.display());
        match DirInodeRecordIo::new(elf_dir, &pub_cx)
            .read_bounded(sample_key, 4096)
            .required("read back via isolated elf_record_dir")
        {
            RecordRead::Bytes(bytes) => assert_eq!(bytes.as_slice(), payload),
            RecordRead::Absent => panic!("expected RecordRead::Bytes, got Absent"),
            RecordRead::Oversized => panic!("expected RecordRead::Bytes, got Oversized"),
        }

        // 2. Deterministic simulation contention proof with planted pre-fix control (zero real
        //    threads, zero wall-clock sleeps): `probe_io` models a contended 30s probe driver
        //    (`max_latency = 30s` + held syncs/lists), while `isolated_elf_io` remains fast and
        //    independent.
        let run_sim = |seed: u64, elf_latency_us: u64, plant: ElfIoPlant| -> Result<(), std::string::String> {
            let mut probe_world = bstd::io::SimWorld::new(seed, bstd::io::Limits::USUAL);
            probe_world.faults = blaze_core::sim::Faults {
                max_latency: super::Duration::from_secs(30),
                ..blaze_core::sim::Faults::default()
            };
            let probe_io = bstd::io::Io::simulated(probe_world);

            let mut elf_world = bstd::io::SimWorld::new(seed ^ 0x51a7_cafe, bstd::io::Limits::USUAL);
            elf_world.faults = blaze_core::sim::Faults {
                max_latency: super::Duration::from_micros(elf_latency_us),
                ..blaze_core::sim::Faults::default()
            };
            let isolated_elf_io = bstd::io::Io::simulated(elf_world);

            // Virtual-clock setup (300 virtual seconds = 0ms real time) seeds both worlds cleanly.
            let probe_setup_cx = probe_io
                .cx(super::Duration::from_secs(300), bstd::mem::TASK_FRAME)
                .map_err(|e| std::format!("probe setup cx: {e}"))?;
            let elf_setup_cx = isolated_elf_io
                .cx(super::Duration::from_secs(300), bstd::mem::TASK_FRAME)
                .map_err(|e| std::format!("elf setup cx: {e}"))?;

            let probe_root = probe_io.need_fs().map_err(|e| std::format!("probe fs: {e}"))?.root();
            let isolated_root = isolated_elf_io.need_fs().map_err(|e| std::format!("elf fs: {e}"))?.root();
            let shelf_rel = bstd::path::Path::new("shelf").map_err(|_| "shelf rel")?;
            let work_rel = bstd::path::Path::new("work").map_err(|_| "work rel")?;
            let elf_sub = bstd::path::Path::new(ELF_INODE_RECORD_SUBDIR).map_err(|_| "elf sub")?;
            let shelf_cap = probe_root
                .make_dir(&probe_setup_cx, &shelf_rel, bstd::fs::Durable::No)
                .map_err(|e| std::format!("mkdir shelf: {e}"))?;
            let work_base = probe_root
                .make_dir(&probe_setup_cx, &work_rel, bstd::fs::Durable::No)
                .map_err(|e| std::format!("mkdir work: {e}"))?;

            let shared_elf_dir = probe_root.subdir(&elf_sub);
            let isolated_elf_dir = isolated_root.subdir(&elf_sub);
            DirInodeRecordIo::new(&shared_elf_dir, &probe_setup_cx)
                .publish_atomic(sample_key, payload)
                .map_err(|e| std::format!("seed shared elf record: {e:?}"))?;
            DirInodeRecordIo::new(&isolated_elf_dir, &elf_setup_cx)
                .publish_atomic(sample_key, payload)
                .map_err(|e| std::format!("seed isolated elf record: {e:?}"))?;

            let chosen_elf_dir = match plant {
                ElfIoPlant::Isolated => isolated_elf_dir,
                ElfIoPlant::SharedWithProbeIo => shared_elf_dir,
            };
            let sim_hermetic = super::HermeticClangProbe::from_shelf_dir(
                blaze_own::Share::share(&probe_io),
                shelf_cap,
                work_base,
                Some(chosen_elf_dir),
                "tasks",
                Path::new("/shelf"),
                "x86_64-unknown-linux-gnu",
                None,
                Path::new("/work/tasks").to_path_buf(),
                heap.shared(),
                alloc,
            )
            .map_err(|e| std::format!("from_shelf_dir: {e}"))?;
            let sim_elf_dir = sim_hermetic.elf_record_dir.as_ref().ok_or("missing elf_record_dir")?;

            // Also deterministically hold syncs and directory listings on `probe_io` so cold-miss
            // publish/prune paths are proven isolated too.
            let held_dir = blaze_core::FileName::new(ELF_INODE_RECORD_SUBDIR).ok_or("held dir name")?;
            let held_dir2 = blaze_core::FileName::new(ELF_INODE_RECORD_SUBDIR).ok_or("held dir name 2")?;
            probe_io
                .with_sim(|sim| {
                    sim.hold_syncs(held_dir);
                    sim.hold_lists(held_dir2);
                })
                .ok_or("expected sim probe_io")?;

            // Lookup through `sim_hermetic.elf_record_io()` AND through a `probe_io`-hosted caller
            // `Cx` (matching both `BoundHermetic::id` and `run_in_task_dir` pre/post-exec calls).
            let elf_cx = sim_hermetic
                .elf_record_io()
                .cx(super::Duration::from_millis(5), bstd::mem::TASK_FRAME)
                .map_err(|e| std::format!("elf cx: {e}"))?;
            let probe_caller_cx = probe_io
                .cx(super::Duration::from_millis(5), bstd::mem::TASK_FRAME)
                .map_err(|e| std::format!("probe caller cx: {e}"))?;

            for (label, cx) in [("elf_record_io", &elf_cx), ("probe_caller_cx", &probe_caller_cx)] {
                match DirInodeRecordIo::new(sim_elf_dir, cx).read_bounded(sample_key, 4096) {
                    Ok(RecordRead::Bytes(bytes)) if bytes.as_slice() == payload => {}
                    Ok(_) => return Err(std::format!("seed {seed} ({label}): unexpected record payload")),
                    Err(fault) => {
                        return Err(std::format!("seed {seed} ({label}): contended read fault: {fault:?}"));
                    }
                }
            }

            // Cold-miss publish + prune must also bypass contended `probe_io`.
            let sample_key2 = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";
            DirInodeRecordIo::new(sim_elf_dir, &elf_cx)
                .publish_atomic(sample_key2, payload)
                .map_err(|fault| std::format!("seed {seed}: contended publish fault: {fault:?}"))?;
            DirInodeRecordIo::new(sim_elf_dir, &elf_cx)
                .prune_to_cap(16, sample_key2)
                .map_err(|fault| std::format!("seed {seed}: contended prune fault: {fault:?}"))?;

            // Pre-cancelled caller must surface typed `Fault::HostStopped(Cancelled)`, never errno 110.
            let mut cancel_fault: Option<Fault> = None;
            let _ = elf_cx.scope_with(|scope| {
                scope.cancel();
                cancel_fault = DirInodeRecordIo::new(sim_elf_dir, scope.cx())
                    .read_bounded(sample_key, 4096)
                    .err();
            });
            match cancel_fault {
                Some(Fault::HostStopped {
                    call: "elf inode record context",
                    why: bstd::Stopped::Cancelled { .. },
                }) => {}
                other @ (Some(_) | None) => {
                    return Err(std::format!(
                        "seed {seed}: expected HostStopped(Cancelled), got {other:?}"
                    ));
                }
            }
            Ok(())
        };

        for (seed, elf_latency_us) in [(1u64, 0u64), (7, 50), (42, 100), (99, 250)] {
            run_sim(seed, elf_latency_us, ElfIoPlant::Isolated)
                .unwrap_or_else(|e| panic!("isolated elf_record_dir must succeed under contended probe_io: {e}"));

            let planted_err = run_sim(seed, elf_latency_us, ElfIoPlant::SharedWithProbeIo)
                .expect_err("planted SharedWithProbeIo control must fail under contended probe_io");
            assert!(
                planted_err.contains("HostStopped")
                    && planted_err.contains("open elf inode record")
                    && planted_err.contains("Deadline"),
                "planted SharedWithProbeIo must surface typed HostStopped(Deadline) on open elf inode record, got: {planted_err}"
            );
            assert!(
                !planted_err.contains("code: 110"),
                "planted timeout must not collapse to opaque errno 110: {planted_err}"
            );
        }

        // 3. Negative refusal test (Rule 3): a regular file at the ELF inode-record path must make
        //    `open_command_c_probes` return `Unavailable` loudly instead of silently dropping it.
        let bad_home = std::env::temp_dir().join(format!(
            "blaze-cprobe-elf-bad-{}-{}",
            std::process::id(),
            super::PROBE_SEQ.fetch_add(1, super::Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&bad_home);
        let bad_elf_path = bad_home.join(blaze_paths::home::ROOT).join(ELF_INODE_RECORD_SUBDIR);
        std::fs::create_dir_all(bad_elf_path.parent().required("parent")).required("create parent");
        std::fs::write(&bad_elf_path, b"not-a-dir").required("write blocking file");
        let refused = super::open_command_c_probes(
            &tmp_cx,
            &tmp_fs,
            &bad_home.to_string_lossy(),
            "x86_64-unknown-linux-gnu",
            None,
            alloc,
        );
        match refused {
            CProbeSetting::Unavailable(why) => {
                assert!(
                    why.as_ref().contains("elf inode-record"),
                    "refusal must name elf inode-record capability: {why}"
                );
            }
            CProbeSetting::Ready(_) => {
                panic!("regular file at elf-inodes-v1 must not silently downgrade to Ready");
            }
        }

        let _ = std::fs::remove_dir_all(&base);
        let _ = std::fs::remove_dir_all(&bad_home);
    }
}
