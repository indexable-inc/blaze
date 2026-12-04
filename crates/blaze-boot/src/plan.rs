//! Pure sans-IO progressive hydration planner, Rule-74 verify-once proof tokens, Rule-18 bounded
//! deadlines, `~/.blaze/hydrate.sock` / `~/.blaze/hydrate.status` wire codecs, and TTY progress
//! renderer.
//!
//! Zero heap allocation, zero `core::fmt`, zero integer `as` casts, zero `unsafe`, zero stored
//! allocators.

#![blaze::sans_io]

use blaze_own::FixedString;
use blaze_text::{Put, Show, Writes};

/// Default release distribution origin (R2 / CDN hosting `<origin>/<tag>/SHA256SUMS` and assets).
pub const DEFAULT_ORIGIN_URL: &str = "https://blaze-releases.ix.dev";
/// Default content-addressed store seed & Bloom endpoint.
pub const DEFAULT_CAS_URL: &str = "https://pkg.ix.dev";

/// Maximum byte length of a remote target / argument hint carried in [`PreemptRequest::RunRemote`].
pub const MAX_ARGS_HINT_LEN: usize = 128;
/// Maximum byte length of an encoded wire frame over `~/.blaze/hydrate.sock` or status file.
pub const MAX_WIRE_FRAME_LEN: usize = 256;
/// Maximum byte length of a constructed HTTPS download URL.
pub const MAX_URL_LEN: usize = 512;
/// Number of hydration priority tiers (`P0`..=`P3`).
pub const PRIORITY_COUNT: usize = 4;

/// Progressive hydration priority tiers.
///
/// Background order is `P0 -> P1 -> P2`; `P3` (`LazyClangOnDemand`) is skipped during normal
/// background hydration and only runs if explicitly requested.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum HydratePriority {
    /// Core compiler executables: `blaze`, `blaze-launcher`, `blaze-fact-shim`.
    P0CompilerBinaries,
    /// Pre-warmed `std` + `bstd` CAS seed from `<cas>/v1/cas/seed/std/<target>`.
    P1StdAndBstdSeed,
    /// Hot/cold CAS chunks and `BLZBLM01` Bloom filter (`<cas>/v1/cas/bloom/<target>.blzblm01`).
    P2HotAndColdChunksAndBloom,
    /// Lazy C toolchain / `clang` on demand — skipped by default until explicitly requested.
    P3LazyClangOnDemand,
}

impl HydratePriority {
    /// The three background tiers hydrated by default before daemon auto-exit.
    pub const BACKGROUND_DEFAULT: [HydratePriority; 3] = [
        HydratePriority::P0CompilerBinaries,
        HydratePriority::P1StdAndBstdSeed,
        HydratePriority::P2HotAndColdChunksAndBloom,
    ];

    /// Dense array index (`0..4`) without integer `as` casts.
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        match self {
            HydratePriority::P0CompilerBinaries => 0,
            HydratePriority::P1StdAndBstdSeed => 1,
            HydratePriority::P2HotAndColdChunksAndBloom => 2,
            HydratePriority::P3LazyClangOnDemand => 3,
        }
    }

    /// Short stable wire token (`p0`, `p1`, `p2`, `p3`).
    #[inline]
    #[must_use]
    pub const fn wire_key(self) -> &'static str {
        match self {
            HydratePriority::P0CompilerBinaries => "p0",
            HydratePriority::P1StdAndBstdSeed => "p1",
            HydratePriority::P2HotAndColdChunksAndBloom => "p2",
            HydratePriority::P3LazyClangOnDemand => "p3",
        }
    }

    /// Human-readable phase label for single-line TTY progress.
    #[inline]
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            HydratePriority::P0CompilerBinaries => "compiler binaries",
            HydratePriority::P1StdAndBstdSeed => "std & bstd seed",
            HydratePriority::P2HotAndColdChunksAndBloom => "CAS chunks & bloom",
            HydratePriority::P3LazyClangOnDemand => "clang toolchain",
        }
    }
}

impl Show for HydratePriority {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let _ = out.str(self.label());
    }
}

/// Specific artifact verified before atomic rename (Rule 74).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ArtifactKind {
    /// Main `blaze` compiler binary (or its verified release archive).
    Blaze,
    /// `blaze-launcher` JIT execution helper.
    BlazeLauncher,
    /// `blaze-fact-shim` build-script probe shim.
    BlazeFactShim,
    /// Pre-warmed `std` + `bstd` CAS seed archive.
    StdAndBstdSeed,
    /// `BLZBLM01` CAS Bloom filter & chunk manifest.
    ChunksBloom,
    /// Parallel `.bzst01.boot` remote execution bundle.
    RemoteBoot,
    /// On-demand `clang` / C toolchain bundle.
    LazyClang,
}

impl ArtifactKind {
    /// Hydration priority tier that owns this artifact.
    #[inline]
    #[must_use]
    pub const fn priority(self) -> HydratePriority {
        match self {
            ArtifactKind::Blaze
            | ArtifactKind::BlazeLauncher
            | ArtifactKind::BlazeFactShim
            | ArtifactKind::RemoteBoot => HydratePriority::P0CompilerBinaries,
            ArtifactKind::StdAndBstdSeed => HydratePriority::P1StdAndBstdSeed,
            ArtifactKind::ChunksBloom => HydratePriority::P2HotAndColdChunksAndBloom,
            ArtifactKind::LazyClang => HydratePriority::P3LazyClangOnDemand,
        }
    }

    /// Stable name used in error reports and atomic staging filenames.
    #[inline]
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            ArtifactKind::Blaze => "blaze",
            ArtifactKind::BlazeLauncher => "blaze-launcher",
            ArtifactKind::BlazeFactShim => "blaze-fact-shim",
            ArtifactKind::StdAndBstdSeed => "std-bstd-seed",
            ArtifactKind::ChunksBloom => "chunks.blzblm01",
            ArtifactKind::RemoteBoot => "remote.bzst01.boot",
            ArtifactKind::LazyClang => "clang-on-demand",
        }
    }
}

impl Show for ArtifactKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let _ = out.str(self.name());
    }
}

/// Typed failure reason for any hydration phase (Rule 3 & Rule 19: names what and where).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FailReason {
    /// Downloaded bytes failed SHA-256 or BLAKE3 verification (tampered or truncated).
    DigestMismatch { artifact: ArtifactKind },
    /// Expected checksum entry was absent from `SHA256SUMS` or CAS manifest.
    MissingChecksum { artifact: ArtifactKind },
    /// Phase download exceeded its Rule-18 explicit deadline.
    HttpTimeout { priority: HydratePriority },
    /// Foreground wait on `~/.blaze/hydrate.sock` exceeded its explicit deadline.
    SocketTimeout,
    /// Acquiring `~/.blaze/hydrate.lock` exceeded its explicit deadline.
    LockTimeout,
    /// HTTP fetch or helper process returned a non-zero status.
    FetchFailed { priority: HydratePriority, code: u16 },
    /// OS I/O error on a named step.
    IoError { op: &'static str, errno: u16 },
    /// Malformed status or wire frame.
    ProtocolError,
}

impl Show for FailReason {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            FailReason::DigestMismatch { artifact } => {
                let _ = out
                    .str("digest mismatch for ")
                    .show(artifact)
                    .str(" (refusing atomic install)");
            }
            FailReason::MissingChecksum { artifact } => {
                let _ = out.str("missing checksum entry for ").show(artifact);
            }
            FailReason::HttpTimeout { priority } => {
                let _ = out.str("download timed out during ").show(priority);
            }
            FailReason::SocketTimeout => {
                let _ = out.str("hydrate socket wait timed out");
            }
            FailReason::LockTimeout => {
                let _ = out.str("hydrate lock acquisition timed out");
            }
            FailReason::FetchFailed { priority, code } => {
                let _ = out
                    .str("fetch failed for ")
                    .show(priority)
                    .str(" (exit ")
                    .int(*code)
                    .str(")");
            }
            FailReason::IoError { op, errno } => {
                let _ = out
                    .str("OS I/O error in ")
                    .str(op)
                    .str(" (errno ")
                    .int(*errno)
                    .str(")");
            }
            FailReason::ProtocolError => {
                let _ = out.str("malformed hydrate protocol frame");
            }
        }
    }
}

/// Lifecycle state of a single [`HydratePriority`] phase.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HydratePhaseState {
    Pending,
    Streaming { bytes_done: u64, bytes_total: u64 },
    Verified,
    Installed,
    Failed(FailReason),
}

impl HydratePhaseState {
    /// Stable short wire token for `~/.blaze/hydrate.status`.
    #[inline]
    #[must_use]
    pub const fn wire_tag(self) -> &'static str {
        match self {
            HydratePhaseState::Pending => "pending",
            HydratePhaseState::Streaming { .. } => "streaming",
            HydratePhaseState::Verified => "verified",
            HydratePhaseState::Installed => "installed",
            HydratePhaseState::Failed(_) => "failed",
        }
    }

    /// True only when the phase is verified and atomically installed.
    #[inline]
    #[must_use]
    pub const fn is_installed(self) -> bool {
        matches!(self, HydratePhaseState::Installed)
    }

    /// True when the phase reached a terminal failure.
    #[inline]
    #[must_use]
    pub const fn is_failed(self) -> bool {
        matches!(self, HydratePhaseState::Failed(_))
    }
}

/// Foreground preemption command sent by a `blaze` invocation before P0 finishes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PreemptRequest {
    /// User invoked `blaze run <remote>` at `t = 0.2s`: immediately preempts P1 (`std`/`bstd`)
    /// to finish P0 (`blaze` + `blaze-launcher` + `blaze-fact-shim`) FIRST and streams the
    /// target `.bzst01.boot` in parallel.
    RunRemote { args_hint: FixedString<MAX_ARGS_HINT_LEN> },
    /// User invoked `blaze check` / `blaze test` / `blaze build`: prioritizes P0 + P1
    /// (`std` + `bstd` CAS seed from `<cas>/v1/cas/seed/std/<target>`) so the first check hits
    /// 100% warm stdlib.
    CheckOrBuild,
    /// Query current hydration status without reordering priorities.
    Status,
}

/// Which hydration tiers a foreground command must wait for before `execv`ing `~/.blaze/bin/blaze`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RequiredBarrier {
    /// Do not block (status query).
    None,
    /// Block only on `P0CompilerBinaries` (`blaze run`, `--version`, `--help`).
    P0Only,
    /// Block on `P0CompilerBinaries` + `P1StdAndBstdSeed` (`blaze check`, `build`, `test`).
    /// Never blocks on P2 (`ChunksBloom`) or P3 (`LazyClangOnDemand`).
    P0AndP1,
}

impl PreemptRequest {
    /// Constructs [`PreemptRequest::RunRemote`] truncating safely to [`MAX_ARGS_HINT_LEN`] bytes
    /// on a UTF-8 boundary and stripping control bytes (`\r`, `\n`, `\0`).
    #[must_use]
    pub fn run_remote(hint: &str) -> PreemptRequest {
        let mut out: FixedString<MAX_ARGS_HINT_LEN> = FixedString::new();
        for ch in hint.chars() {
            if ch == '\n' || ch == '\r' || ch == '\0' {
                continue;
            }
            if out.try_push(ch).is_err() {
                break;
            }
        }
        PreemptRequest::RunRemote { args_hint: out }
    }

    /// Which barrier a foreground proxy must wait on for this request.
    #[inline]
    #[must_use]
    pub const fn required_barrier(&self) -> RequiredBarrier {
        match self {
            PreemptRequest::RunRemote { .. } => RequiredBarrier::P0Only,
            PreemptRequest::CheckOrBuild => RequiredBarrier::P0AndP1,
            PreemptRequest::Status => RequiredBarrier::None,
        }
    }
}

/// Classifies raw foreground `blaze <args...>` into the matching [`PreemptRequest`] and
/// [`RequiredBarrier`].
///
/// - `blaze run <target>` -> [`PreemptRequest::RunRemote`] (waits only for P0; streams
///   `.bzst01.boot` in parallel when `<target>` is a remote ref/URL).
/// - `blaze check` / `test` / `build` / `clippy` / `fmt` / `bench` -> [`PreemptRequest::CheckOrBuild`]
///   (waits for P0 + P1 so stdlib is 100% warm; never waits for P2 or P3).
/// - `blaze --version` / `-V` / `--help` / `-h` / other quick flags -> waits only for P0 via
///   [`PreemptRequest::RunRemote`] with an empty hint (no `.bzst01.boot` prefetch).
#[must_use]
pub fn classify_blaze_args(args: &[&str]) -> (PreemptRequest, RequiredBarrier) {
    let mut subcmd: Option<&str> = None;
    let mut subcmd_arg: Option<&str> = None;
    for &arg in args {
        if subcmd.is_none() {
            if arg == "--version" || arg == "-V" || arg == "--help" || arg == "-h" {
                return (
                    PreemptRequest::RunRemote { args_hint: FixedString::new() },
                    RequiredBarrier::P0Only,
                );
            }
            if arg.starts_with('-') {
                continue;
            }
            subcmd = Some(arg);
        } else if subcmd_arg.is_none() && !arg.starts_with('-') {
            subcmd_arg = Some(arg);
            break;
        }
    }
    match subcmd {
        Some("run") => {
            let hint = match subcmd_arg {
                Some(target) if is_remote_target_hint(target) => target,
                _ => "",
            };
            (PreemptRequest::run_remote(hint), RequiredBarrier::P0Only)
        }
        Some("check" | "build" | "test" | "bench" | "clippy" | "fmt" | "doc" | "warm-toolchain") => {
            (PreemptRequest::CheckOrBuild, RequiredBarrier::P0AndP1)
        }
        Some("boot-status") => (PreemptRequest::Status, RequiredBarrier::None),
        _ => (
            PreemptRequest::RunRemote { args_hint: FixedString::new() },
            RequiredBarrier::P0Only,
        ),
    }
}

/// Returns `true` when `arg` looks like a remote package/URL target for `blaze run <remote>`.
#[must_use]
pub fn is_remote_target_hint(arg: &str) -> bool {
    arg.starts_with("https://")
        || arg.starts_with("http://")
        || arg.starts_with("github:")
        || arg.starts_with("gh:")
        || arg.starts_with("ix:")
        || arg.starts_with("pkg:")
        || arg.starts_with('@')
        || arg.contains("ix.dev/")
        || arg.contains("github.com/")
}

/// Cryptographic digest expected for an artifact (Rule 74 verify-once).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DigestKind {
    Sha256([u8; 32]),
    Blake3([u8; 32]),
}

/// Unverified downloaded bytes paired with their expected cryptographic digest.
///
/// Must be consumed by [`verify_payload_once`] to mint a [`VerifiedArtifact`] before any atomic
/// rename into `~/.blaze/bin/` or `~/.blaze/v2/` is permitted.
#[derive(Clone, Copy)]
pub struct UnverifiedPayload<'a> {
    pub artifact: ArtifactKind,
    pub expected: DigestKind,
    pub bytes: &'a [u8],
}

/// Rule-74 proof token proving that an artifact's bytes matched its expected SHA-256 or BLAKE3
/// digest. Private `_sealed` field makes it impossible to forge outside [`verify_payload_once`]
/// or [`VerifiedArtifact::from_verified_digest`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedArtifact {
    artifact: ArtifactKind,
    digest: DigestKind,
    byte_len: u64,
    _sealed: (),
}

impl VerifiedArtifact {
    /// Which artifact was verified.
    #[inline]
    #[must_use]
    pub const fn artifact(&self) -> ArtifactKind {
        self.artifact
    }

    /// Its verified digest.
    #[inline]
    #[must_use]
    pub const fn digest(&self) -> DigestKind {
        self.digest
    }

    /// Number of bytes verified.
    #[inline]
    #[must_use]
    pub const fn byte_len(&self) -> u64 {
        self.byte_len
    }

    /// Streaming verification constructor: compares an incrementally hashed `actual` digest
    /// against `expected` in constant time and mints a [`VerifiedArtifact`] only on exact match.
    pub fn from_streamed_digest(
        artifact: ArtifactKind,
        expected: DigestKind,
        actual: DigestKind,
        byte_len: u64,
    ) -> Result<VerifiedArtifact, VerifyError> {
        match (expected, actual) {
            (DigestKind::Sha256(exp), DigestKind::Sha256(got)) => {
                if ct_eq_32(&exp, &got) {
                    Ok(VerifiedArtifact { artifact, digest: expected, byte_len, _sealed: () })
                } else {
                    Err(VerifyError::DigestMismatch { artifact, expected, actual })
                }
            }
            (DigestKind::Blake3(exp), DigestKind::Blake3(got)) => {
                if ct_eq_32(&exp, &got) {
                    Ok(VerifiedArtifact { artifact, digest: expected, byte_len, _sealed: () })
                } else {
                    Err(VerifyError::DigestMismatch { artifact, expected, actual })
                }
            }
            _ => Err(VerifyError::AlgorithmMismatch { artifact }),
        }
    }
}

/// Typed verification error (Rule 3 & Rule 74: tampered bytes immediately abort install).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum VerifyError {
    DigestMismatch {
        artifact: ArtifactKind,
        expected: DigestKind,
        actual: DigestKind,
    },
    AlgorithmMismatch {
        artifact: ArtifactKind,
    },
}

impl VerifyError {
    /// Converts into a [`FailReason`] for recording on the owning [`HydratePriority`] phase.
    #[inline]
    #[must_use]
    pub const fn into_fail_reason(self) -> FailReason {
        match self {
            VerifyError::DigestMismatch { artifact, .. }
            | VerifyError::AlgorithmMismatch { artifact } => {
                FailReason::DigestMismatch { artifact }
            }
        }
    }
}

impl Show for VerifyError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            VerifyError::DigestMismatch { artifact, expected, actual } => {
                let (algo, exp_bytes, got_bytes) = match (expected, actual) {
                    (DigestKind::Sha256(e), DigestKind::Sha256(g)) => ("sha256", e, g),
                    (DigestKind::Blake3(e), DigestKind::Blake3(g)) => ("blake3", e, g),
                    _ => ("digest", &[0u8; 32], &[0u8; 32]),
                };
                let mut exp_hex = [0u8; 64];
                let mut got_hex = [0u8; 64];
                let exp_str = blaze_hex::encode_array_str(exp_bytes, &mut exp_hex);
                let got_str = blaze_hex::encode_array_str(got_bytes, &mut got_hex);
                let _ = out
                    .str("verification failed for ")
                    .show(artifact)
                    .str(" (")
                    .str(algo)
                    .str(" expected ")
                    .str(exp_str)
                    .str(", got ")
                    .str(got_str)
                    .str(")");
            }
            VerifyError::AlgorithmMismatch { artifact } => {
                let _ = out
                    .str("verification algorithm mismatch for ")
                    .show(artifact);
            }
        }
    }
}

/// Constant-time 32-byte digest comparison (no short-circuit branching).
#[inline]
#[must_use]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < 32 {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    diff == 0
}

/// Rule-74 verify-once gate: hashes `payload.bytes` with SHA-256 or BLAKE3 and returns a
/// [`VerifiedArtifact`] proof token ONLY if the digest matches byte-for-byte.
pub fn verify_payload_once(payload: UnverifiedPayload<'_>) -> Result<VerifiedArtifact, VerifyError> {
    let byte_len = u64::try_from(payload.bytes.len()).unwrap_or(u64::MAX);
    let actual = match payload.expected {
        DigestKind::Sha256(_) => DigestKind::Sha256(blaze_sha256::digest(payload.bytes)),
        DigestKind::Blake3(_) => DigestKind::Blake3(blaze_blake3::hash(payload.bytes)),
    };
    VerifiedArtifact::from_streamed_digest(payload.artifact, payload.expected, actual, byte_len)
}

/// Parses a `SHA256SUMS` text file (`<64-hex>  <asset>` or `<64-hex> *<asset>`) and returns the
/// 32-byte SHA-256 digest for `asset_name`, or `None` if absent or malformed.
#[must_use]
pub fn parse_sha256sums_line(contents: &str, asset_name: &str) -> Option<[u8; 32]> {
    for raw_line in contents.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.split_whitespace();
        let hex_part = parts.next()?;
        let name_part = parts.next()?;
        let normalized = name_part.strip_prefix('*').unwrap_or(name_part);
        if normalized == asset_name {
            return blaze_hex::decode_array::<32>(hex_part.as_bytes()).ok();
        }
    }
    None
}

/// Rule-18 explicit deadlines for every download, socket wait, and lockfile acquisition.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HydrateDeadlines {
    /// Maximum wait to acquire `~/.blaze/hydrate.lock` (ms).
    pub lock_acquire_timeout_ms: u64,
    /// Maximum wait for daemon's `~/.blaze/hydrate.sock` to accept a connection (ms).
    pub socket_connect_timeout_ms: u64,
    /// Maximum wait for one socket request/response exchange (ms).
    pub socket_io_timeout_ms: u64,
    /// Maximum duration for downloading & verifying one priority phase (ms).
    pub download_phase_timeout_ms: u64,
    /// Maximum total foreground proxy wait before failing loudly (ms).
    pub foreground_wait_timeout_ms: u64,
    /// Step-fuel cap for any driver polling loop so nothing can spin indefinitely.
    pub max_poll_steps: u32,
}

impl HydrateDeadlines {
    /// Production defaults: fast socket/lock bounds, generous single-phase HTTPS bound.
    pub const DEFAULT: HydrateDeadlines = HydrateDeadlines {
        lock_acquire_timeout_ms: 5_000,
        socket_connect_timeout_ms: 2_000,
        socket_io_timeout_ms: 3_000,
        download_phase_timeout_ms: 120_000,
        foreground_wait_timeout_ms: 180_000,
        max_poll_steps: 60_000,
    };
}

/// Result returned when [`HydratePlan::handle_preempt`] processes a foreground request.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PreemptOutcome {
    /// True if the active/queued priority order changed to satisfy the foreground request.
    pub reordered: bool,
    /// Barrier the foreground caller should wait for.
    pub barrier: RequiredBarrier,
    /// Optional remote `.bzst01.boot` target to stream in parallel with P0.
    pub parallel_boot_hint: Option<FixedString<MAX_ARGS_HINT_LEN>>,
}

/// Command emitted by [`HydratePlan::next_action`] for the thin driver to perform.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HydrateAction {
    /// Start downloading & verifying `priority`, bounded by absolute `deadline_ms`.
    FetchPhase {
        priority: HydratePriority,
        deadline_ms: u64,
        parallel_remote_boot: Option<FixedString<MAX_ARGS_HINT_LEN>>,
    },
    /// Keep servicing the currently streaming phase until progress, completion, or `deadline_ms`.
    WaitActive {
        priority: HydratePriority,
        deadline_ms: u64,
    },
    /// Abort the currently streaming phase because `now_ms >= deadline_ms`.
    AbortPhaseTimeout {
        priority: HydratePriority,
    },
    /// P0 + P1 + P2 (and P3 if requested) are all `Installed`: exit daemon cleanly immediately!
    ExitClean,
    /// A required phase failed (Rule 3: hard failure, never silent).
    ExitFailed {
        priority: HydratePriority,
        reason: FailReason,
    },
}

/// Atomic install directive produced ONLY from a Rule-74 [`VerifiedArtifact`] proof token.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct InstallAction {
    pub artifact: ArtifactKind,
    pub priority: HydratePriority,
    pub byte_len: u64,
}

/// Pure sans-IO progressive hydration state machine (`#![blaze::sans_io]`).
///
/// Tracks the four priority phases (`P0..=P3`), schedules default background hydration
/// (`P0 -> P1 -> P2`, skipping `P3` unless requested), handles foreground preemption
/// (`blaze run <remote>` and `blaze check`/`build`/`test`), enforces Rule-74 verify-once install
/// gating, enforces Rule-18 explicit deadlines via injected `now_ms`, and transitions immediately
/// to [`HydrateAction::ExitClean`] as soon as all scheduled tiers reach [`HydratePhaseState::Installed`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HydratePlan {
    phases: [HydratePhaseState; PRIORITY_COUNT],
    queue: [HydratePriority; PRIORITY_COUNT],
    queue_len: usize,
    active: Option<HydratePriority>,
    active_deadline_ms: Option<u64>,
    parallel_remote_boot: Option<FixedString<MAX_ARGS_HINT_LEN>>,
    p3_requested: bool,
    deadlines: HydrateDeadlines,
    now_ms: u64,
}

impl HydratePlan {
    /// Creates a new hydration plan at injected clock time `now_ms` with default order
    /// `P0 -> P1 -> P2` (`P3` skipped until [`HydratePlan::request_lazy_clang`] is called).
    #[must_use]
    pub const fn new(now_ms: u64, deadlines: HydrateDeadlines) -> HydratePlan {
        HydratePlan {
            phases: [HydratePhaseState::Pending; PRIORITY_COUNT],
            queue: [
                HydratePriority::P0CompilerBinaries,
                HydratePriority::P1StdAndBstdSeed,
                HydratePriority::P2HotAndColdChunksAndBloom,
                HydratePriority::P3LazyClangOnDemand,
            ],
            queue_len: 3,
            active: None,
            active_deadline_ms: None,
            parallel_remote_boot: None,
            p3_requested: false,
            deadlines,
            now_ms,
        }
    }

    /// Current state of `priority`.
    #[inline]
    #[must_use]
    pub const fn phase_state(&self, priority: HydratePriority) -> HydratePhaseState {
        self.phases[priority.index()]
    }

    /// Currently active priority tier, if any.
    #[inline]
    #[must_use]
    pub const fn active_priority(&self) -> Option<HydratePriority> {
        self.active
    }

    /// Pending priority queue slice in execution order.
    #[inline]
    #[must_use]
    pub fn queued_priorities(&self) -> &[HydratePriority] {
        &self.queue[..self.queue_len]
    }

    /// Current injected clock timestamp in milliseconds.
    #[inline]
    #[must_use]
    pub const fn now_ms(&self) -> u64 {
        self.now_ms
    }

    /// Configured Rule-18 deadlines.
    #[inline]
    #[must_use]
    pub const fn deadlines(&self) -> HydrateDeadlines {
        self.deadlines
    }

    /// Optional parallel `.bzst01.boot` hint requested by `blaze run <remote>`.
    #[inline]
    #[must_use]
    pub const fn parallel_remote_boot(&self) -> Option<&FixedString<MAX_ARGS_HINT_LEN>> {
        self.parallel_remote_boot.as_ref()
    }

    /// Explicitly schedules `P3LazyClangOnDemand` (skipped by default).
    pub fn request_lazy_clang(&mut self) {
        self.p3_requested = true;
        if matches!(self.phases[HydratePriority::P3LazyClangOnDemand.index()], HydratePhaseState::Pending)
            && !self.is_queued(HydratePriority::P3LazyClangOnDemand)
            && self.active != Some(HydratePriority::P3LazyClangOnDemand)
            && self.queue_len < PRIORITY_COUNT
        {
            self.queue[self.queue_len] = HydratePriority::P3LazyClangOnDemand;
            self.queue_len += 1;
        }
    }

    /// Returns `true` when `barrier` is completely satisfied and foreground `blaze` may `execv`.
    #[must_use]
    pub const fn is_barrier_satisfied(&self, barrier: RequiredBarrier) -> bool {
        match barrier {
            RequiredBarrier::None => true,
            RequiredBarrier::P0Only => {
                self.phases[HydratePriority::P0CompilerBinaries.index()].is_installed()
            }
            RequiredBarrier::P0AndP1 => {
                self.phases[HydratePriority::P0CompilerBinaries.index()].is_installed()
                    && self.phases[HydratePriority::P1StdAndBstdSeed.index()].is_installed()
            }
        }
    }

    /// Returns `true` when every scheduled background tier (`P0`, `P1`, `P2`, plus `P3` if
    /// requested) is `Installed` so the daemon must auto-exit cleanly.
    #[must_use]
    pub const fn is_complete(&self) -> bool {
        let base_done = self.phases[HydratePriority::P0CompilerBinaries.index()].is_installed()
            && self.phases[HydratePriority::P1StdAndBstdSeed.index()].is_installed()
            && self.phases[HydratePriority::P2HotAndColdChunksAndBloom.index()].is_installed();
        if !base_done {
            return false;
        }
        if self.p3_requested {
            self.phases[HydratePriority::P3LazyClangOnDemand.index()].is_installed()
        } else {
            true
        }
    }

    /// Advances the injected monotonic clock and enforces Rule-18 active phase deadlines.
    pub fn advance_clock(&mut self, now_ms: u64) -> Option<HydrateAction> {
        if now_ms > self.now_ms {
            self.now_ms = now_ms;
        }
        if let (Some(priority), Some(deadline)) = (self.active, self.active_deadline_ms) {
            if self.now_ms >= deadline {
                self.phases[priority.index()] =
                    HydratePhaseState::Failed(FailReason::HttpTimeout { priority });
                self.active = None;
                self.active_deadline_ms = None;
                return Some(HydrateAction::AbortPhaseTimeout { priority });
            }
        }
        None
    }

    /// Applies a foreground [`PreemptRequest`] from `~/.blaze/hydrate.sock`, reordering pending or
    /// preemptable lower-priority work so the foreground invocation finishes at speed of light.
    pub fn handle_preempt(&mut self, req: PreemptRequest) -> PreemptOutcome {
        let barrier = req.required_barrier();
        match req {
            PreemptRequest::Status => PreemptOutcome {
                reordered: false,
                barrier,
                parallel_boot_hint: self.parallel_remote_boot,
            },
            PreemptRequest::RunRemote { args_hint } => {
                let mut reordered = false;
                if !args_hint.is_empty() {
                    self.parallel_remote_boot = Some(args_hint);
                }
                if !self.phases[HydratePriority::P0CompilerBinaries.index()].is_installed() {
                    // If P1/P2/P3 is currently active, suspend it and put P0 at the front!
                    if let Some(active) = self.active {
                        if active != HydratePriority::P0CompilerBinaries {
                            self.active = None;
                            self.active_deadline_ms = None;
                            self.phases[active.index()] = HydratePhaseState::Pending;
                            self.push_front(active);
                            reordered = true;
                        }
                    }
                    if self.promote_to_front(HydratePriority::P0CompilerBinaries) {
                        reordered = true;
                    }
                }
                PreemptOutcome {
                    reordered,
                    barrier,
                    parallel_boot_hint: self.parallel_remote_boot,
                }
            }
            PreemptRequest::CheckOrBuild => {
                let mut reordered = false;
                // Ensure P1 precedes P2/P3, then ensure P0 precedes P1.
                if !self.phases[HydratePriority::P1StdAndBstdSeed.index()].is_installed() {
                    if let Some(active) = self.active {
                        if active == HydratePriority::P2HotAndColdChunksAndBloom
                            || active == HydratePriority::P3LazyClangOnDemand
                        {
                            self.active = None;
                            self.active_deadline_ms = None;
                            self.phases[active.index()] = HydratePhaseState::Pending;
                            self.push_front(active);
                            reordered = true;
                        }
                    }
                    if self.promote_to_front(HydratePriority::P1StdAndBstdSeed) {
                        reordered = true;
                    }
                }
                if !self.phases[HydratePriority::P0CompilerBinaries.index()].is_installed() {
                    if let Some(active) = self.active {
                        if active != HydratePriority::P0CompilerBinaries {
                            self.active = None;
                            self.active_deadline_ms = None;
                            self.phases[active.index()] = HydratePhaseState::Pending;
                            self.push_front(active);
                            reordered = true;
                        }
                    }
                    if self.promote_to_front(HydratePriority::P0CompilerBinaries) {
                        reordered = true;
                    }
                }
                PreemptOutcome {
                    reordered,
                    barrier,
                    parallel_boot_hint: None,
                }
            }
        }
    }

    /// Returns the next deterministic action for the thin driver.
    pub fn next_action(&mut self) -> HydrateAction {
        // Check for any terminal failure on required phases (Rule 3: fail loudly).
        let mut idx: usize = 0;
        while idx < PRIORITY_COUNT {
            let prio = match idx {
                0 => HydratePriority::P0CompilerBinaries,
                1 => HydratePriority::P1StdAndBstdSeed,
                2 => HydratePriority::P2HotAndColdChunksAndBloom,
                _ => HydratePriority::P3LazyClangOnDemand,
            };
            if let HydratePhaseState::Failed(reason) = self.phases[idx] {
                if prio != HydratePriority::P3LazyClangOnDemand || self.p3_requested {
                    return HydrateAction::ExitFailed { priority: prio, reason };
                }
            }
            idx += 1;
        }

        // Auto-exit immediately once all scheduled tiers are installed!
        if self.is_complete() {
            return HydrateAction::ExitClean;
        }

        // If a phase is already streaming, continue waiting on it until its deadline.
        if let (Some(priority), Some(deadline_ms)) = (self.active, self.active_deadline_ms) {
            if self.now_ms >= deadline_ms {
                self.phases[priority.index()] =
                    HydratePhaseState::Failed(FailReason::HttpTimeout { priority });
                self.active = None;
                self.active_deadline_ms = None;
                return HydrateAction::AbortPhaseTimeout { priority };
            }
            return HydrateAction::WaitActive { priority, deadline_ms };
        }

        // Pop the highest-priority pending phase from the front of the queue.
        while self.queue_len > 0 {
            let next = self.pop_front();
            if self.phases[next.index()].is_installed() {
                continue;
            }
            let deadline_ms = self
                .now_ms
                .saturating_add(self.deadlines.download_phase_timeout_ms);
            self.active = Some(next);
            self.active_deadline_ms = Some(deadline_ms);
            self.phases[next.index()] = HydratePhaseState::Streaming {
                bytes_done: 0,
                bytes_total: 0,
            };
            let parallel_remote_boot = if next == HydratePriority::P0CompilerBinaries {
                self.parallel_remote_boot
            } else {
                None
            };
            return HydrateAction::FetchPhase {
                priority: next,
                deadline_ms,
                parallel_remote_boot,
            };
        }

        HydrateAction::ExitClean
    }

    /// Updates streaming progress bytes for `priority`.
    pub fn record_progress(&mut self, priority: HydratePriority, bytes_done: u64, bytes_total: u64) {
        if !self.phases[priority.index()].is_installed() && !self.phases[priority.index()].is_failed() {
            self.phases[priority.index()] = HydratePhaseState::Streaming {
                bytes_done,
                bytes_total,
            };
        }
    }

    /// Rule-74 verify-once transition: accepts ONLY a [`VerifiedArtifact`] proof token, moves its
    /// owning priority tier through `Verified`, and returns an [`InstallAction`] authorizing the
    /// thin driver to perform atomic `rename()`.
    #[must_use]
    pub fn authorize_atomic_install(&mut self, proof: VerifiedArtifact) -> InstallAction {
        let priority = proof.artifact().priority();
        self.phases[priority.index()] = HydratePhaseState::Verified;
        InstallAction {
            artifact: proof.artifact(),
            priority,
            byte_len: proof.byte_len(),
        }
    }

    /// Marks `action.priority` as [`HydratePhaseState::Installed`] after the driver's atomic
    /// `rename()` succeeds, clearing the active slot so [`HydratePlan::next_action`] advances.
    pub fn mark_installed(&mut self, action: InstallAction) {
        self.phases[action.priority.index()] = HydratePhaseState::Installed;
        if self.active == Some(action.priority) {
            self.active = None;
            self.active_deadline_ms = None;
        }
        self.remove_from_queue(action.priority);
    }

    /// Convenience helper combining [`verify_payload_once`] + [`HydratePlan::authorize_atomic_install`].
    ///
    /// On tamper/mismatch, immediately transitions the owning tier to `Failed(DigestMismatch)` and
    /// returns `Err(VerifyError)` so no atomic install can ever occur (Rule 74 + Rule 3).
    pub fn verify_and_authorize(
        &mut self,
        payload: UnverifiedPayload<'_>,
    ) -> Result<InstallAction, VerifyError> {
        let priority = payload.artifact.priority();
        match verify_payload_once(payload) {
            Ok(proof) => Ok(self.authorize_atomic_install(proof)),
            Err(err) => {
                self.record_failure(priority, err.into_fail_reason());
                Err(err)
            }
        }
    }

    /// Records a terminal failure on `priority` and clears the active slot.
    pub fn record_failure(&mut self, priority: HydratePriority, reason: FailReason) {
        self.phases[priority.index()] = HydratePhaseState::Failed(reason);
        if self.active == Some(priority) {
            self.active = None;
            self.active_deadline_ms = None;
        }
        self.remove_from_queue(priority);
    }

    /// Builds a serializable [`StatusSnapshot`] of all four tiers and aggregate byte progress.
    #[must_use]
    pub fn snapshot(&self) -> StatusSnapshot {
        let mut bytes_done: u64 = 0;
        let mut bytes_total: u64 = 0;
        let mut idx: usize = 0;
        while idx < PRIORITY_COUNT {
            if let HydratePhaseState::Streaming {
                bytes_done: d,
                bytes_total: t,
            } = self.phases[idx]
            {
                bytes_done = bytes_done.saturating_add(d);
                bytes_total = bytes_total.saturating_add(t);
            }
            idx += 1;
        }
        StatusSnapshot {
            p0: self.phases[0],
            p1: self.phases[1],
            p2: self.phases[2],
            p3: self.phases[3],
            active: self.active,
            bytes_done,
            bytes_total,
        }
    }

    fn is_queued(&self, target: HydratePriority) -> bool {
        let mut i: usize = 0;
        while i < self.queue_len {
            if self.queue[i] == target {
                return true;
            }
            i += 1;
        }
        false
    }

    fn pop_front(&mut self) -> HydratePriority {
        let first = self.queue[0];
        let mut i: usize = 1;
        while i < self.queue_len {
            self.queue[i - 1] = self.queue[i];
            i += 1;
        }
        self.queue_len = self.queue_len.saturating_sub(1);
        first
    }

    fn push_front(&mut self, target: HydratePriority) {
        self.remove_from_queue(target);
        if self.queue_len >= PRIORITY_COUNT {
            return;
        }
        let mut i = self.queue_len;
        while i > 0 {
            self.queue[i] = self.queue[i - 1];
            i -= 1;
        }
        self.queue[0] = target;
        self.queue_len += 1;
    }

    fn remove_from_queue(&mut self, target: HydratePriority) {
        let mut write: usize = 0;
        let mut read: usize = 0;
        while read < self.queue_len {
            if self.queue[read] != target {
                self.queue[write] = self.queue[read];
                write += 1;
            }
            read += 1;
        }
        self.queue_len = write;
    }

    fn promote_to_front(&mut self, target: HydratePriority) -> bool {
        if self.queue_len > 0 && self.queue[0] == target {
            return false;
        }
        let was_present = self.is_queued(target);
        if !was_present && self.active == Some(target) {
            return false;
        }
        self.push_front(target);
        true
    }
}

/// Decoded snapshot of `~/.blaze/hydrate.status` or a socket reply from the background daemon.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StatusSnapshot {
    pub p0: HydratePhaseState,
    pub p1: HydratePhaseState,
    pub p2: HydratePhaseState,
    pub p3: HydratePhaseState,
    pub active: Option<HydratePriority>,
    pub bytes_done: u64,
    pub bytes_total: u64,
}

impl StatusSnapshot {
    /// True when the required foreground barrier is satisfied in this snapshot.
    #[must_use]
    pub const fn satisfies(&self, barrier: RequiredBarrier) -> bool {
        match barrier {
            RequiredBarrier::None => true,
            RequiredBarrier::P0Only => self.p0.is_installed(),
            RequiredBarrier::P0AndP1 => self.p0.is_installed() && self.p1.is_installed(),
        }
    }

    /// Returns the first failing tier that blocks `barrier`, if any.
    #[must_use]
    pub const fn blocking_failure(&self, barrier: RequiredBarrier) -> Option<HydratePriority> {
        match barrier {
            RequiredBarrier::None => None,
            RequiredBarrier::P0Only => {
                if self.p0.is_failed() {
                    Some(HydratePriority::P0CompilerBinaries)
                } else {
                    None
                }
            }
            RequiredBarrier::P0AndP1 => {
                if self.p0.is_failed() {
                    Some(HydratePriority::P0CompilerBinaries)
                } else if self.p1.is_failed() {
                    Some(HydratePriority::P1StdAndBstdSeed)
                } else {
                    None
                }
            }
        }
    }
}

/// Encodes a [`PreemptRequest`] into a single newline-terminated ASCII wire frame for
/// `~/.blaze/hydrate.sock`.
#[must_use]
pub fn encode_preempt_frame(req: &PreemptRequest) -> FixedString<MAX_WIRE_FRAME_LEN> {
    let mut out: FixedString<MAX_WIRE_FRAME_LEN> = FixedString::new();
    match req {
        PreemptRequest::RunRemote { args_hint } => {
            let _ = out.str("PREEMPT RUN");
            if !args_hint.is_empty() {
                let _ = out.byte(b' ').str(args_hint.as_str());
            }
            let _ = out.byte(b'\n');
        }
        PreemptRequest::CheckOrBuild => {
            let _ = out.str("PREEMPT CHECK\n");
        }
        PreemptRequest::Status => {
            let _ = out.str("STATUS\n");
        }
    }
    out
}

/// Decodes a line received on `~/.blaze/hydrate.sock` into a [`PreemptRequest`].
#[must_use]
pub fn decode_preempt_frame(raw: &str) -> Option<PreemptRequest> {
    let line = raw.trim();
    if line == "STATUS" {
        return Some(PreemptRequest::Status);
    }
    if line == "PREEMPT CHECK" {
        return Some(PreemptRequest::CheckOrBuild);
    }
    if line == "PREEMPT RUN" {
        return Some(PreemptRequest::RunRemote {
            args_hint: FixedString::new(),
        });
    }
    if let Some(hint) = line.strip_prefix("PREEMPT RUN ") {
        return Some(PreemptRequest::run_remote(hint.trim()));
    }
    None
}

/// Encodes a [`StatusSnapshot`] into a deterministic single-line ASCII record for
/// `~/.blaze/hydrate.status` and `~/.blaze/hydrate.sock` replies.
#[must_use]
pub fn encode_status_line(snap: &StatusSnapshot) -> FixedString<MAX_WIRE_FRAME_LEN> {
    let mut out: FixedString<MAX_WIRE_FRAME_LEN> = FixedString::new();
    let active_tag = match snap.active {
        Some(p) => p.wire_key(),
        None => "none",
    };
    let _ = out
        .str("v1 p0=")
        .str(snap.p0.wire_tag())
        .str(" p1=")
        .str(snap.p1.wire_tag())
        .str(" p2=")
        .str(snap.p2.wire_tag())
        .str(" p3=")
        .str(snap.p3.wire_tag())
        .str(" active=")
        .str(active_tag)
        .str(" done=")
        .int(snap.bytes_done)
        .str(" total=")
        .int(snap.bytes_total)
        .byte(b'\n');
    out
}

fn decode_phase_tag(tag: &str, priority: HydratePriority) -> Option<HydratePhaseState> {
    match tag {
        "pending" => Some(HydratePhaseState::Pending),
        "streaming" => Some(HydratePhaseState::Streaming {
            bytes_done: 0,
            bytes_total: 0,
        }),
        "verified" => Some(HydratePhaseState::Verified),
        "installed" => Some(HydratePhaseState::Installed),
        "failed" => Some(HydratePhaseState::Failed(FailReason::FetchFailed {
            priority,
            code: 1,
        })),
        _ => None,
    }
}

fn parse_u64_ascii(s: &str) -> Option<u64> {
    if s.is_empty() {
        return None;
    }
    let mut acc: u64 = 0;
    for b in s.bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        let digit = u64::from(b - b'0');
        acc = acc.checked_mul(10)?.checked_add(digit)?;
    }
    Some(acc)
}

/// Decodes a status line produced by [`encode_status_line`].
#[must_use]
pub fn decode_status_line(raw: &str) -> Option<StatusSnapshot> {
    let line = raw.trim();
    let mut parts = line.split_whitespace();
    if parts.next()? != "v1" {
        return None;
    }
    let mut p0 = HydratePhaseState::Pending;
    let mut p1 = HydratePhaseState::Pending;
    let mut p2 = HydratePhaseState::Pending;
    let mut p3 = HydratePhaseState::Pending;
    let mut active: Option<HydratePriority> = None;
    let mut bytes_done: u64 = 0;
    let mut bytes_total: u64 = 0;
    for tok in parts {
        if let Some(v) = tok.strip_prefix("p0=") {
            p0 = decode_phase_tag(v, HydratePriority::P0CompilerBinaries)?;
        } else if let Some(v) = tok.strip_prefix("p1=") {
            p1 = decode_phase_tag(v, HydratePriority::P1StdAndBstdSeed)?;
        } else if let Some(v) = tok.strip_prefix("p2=") {
            p2 = decode_phase_tag(v, HydratePriority::P2HotAndColdChunksAndBloom)?;
        } else if let Some(v) = tok.strip_prefix("p3=") {
            p3 = decode_phase_tag(v, HydratePriority::P3LazyClangOnDemand)?;
        } else if let Some(v) = tok.strip_prefix("active=") {
            active = match v {
                "p0" => Some(HydratePriority::P0CompilerBinaries),
                "p1" => Some(HydratePriority::P1StdAndBstdSeed),
                "p2" => Some(HydratePriority::P2HotAndColdChunksAndBloom),
                "p3" => Some(HydratePriority::P3LazyClangOnDemand),
                "none" => None,
                _ => return None,
            };
        } else if let Some(v) = tok.strip_prefix("done=") {
            bytes_done = parse_u64_ascii(v)?;
        } else if let Some(v) = tok.strip_prefix("total=") {
            bytes_total = parse_u64_ascii(v)?;
        } else {
            return None;
        }
    }
    Some(StatusSnapshot {
        p0,
        p1,
        p2,
        p3,
        active,
        bytes_done,
        bytes_total,
    })
}

/// Renders a crisp single-line TTY progress bar (carriage-return overwritten; caller emits only
/// when stderr is a TTY, staying silent in non-TTY/CI).
#[must_use]
pub fn format_tty_progress(snap: &StatusSnapshot, barrier: RequiredBarrier) -> FixedString<160> {
    let mut out: FixedString<160> = FixedString::new();
    let label = match snap.active {
        Some(p) => p.label(),
        None => match barrier {
            RequiredBarrier::P0AndP1 if !snap.p0.is_installed() => {
                HydratePriority::P0CompilerBinaries.label()
            }
            RequiredBarrier::P0AndP1 => HydratePriority::P1StdAndBstdSeed.label(),
            RequiredBarrier::P0Only | RequiredBarrier::None => {
                HydratePriority::P0CompilerBinaries.label()
            }
        },
    };
    let pct: u64 = if snap.bytes_total > 0 {
        snap.bytes_done
            .saturating_mul(100)
            .checked_div(snap.bytes_total)
            .unwrap_or(0)
            .min(100)
    } else {
        let mut done_tiers: u64 = 0;
        let total_tiers: u64 = match barrier {
            RequiredBarrier::P0AndP1 => 2,
            RequiredBarrier::P0Only | RequiredBarrier::None => 1,
        };
        if snap.p0.is_installed() {
            done_tiers += 1;
        }
        if matches!(barrier, RequiredBarrier::P0AndP1) && snap.p1.is_installed() {
            done_tiers += 1;
        }
        done_tiers
            .saturating_mul(100)
            .checked_div(total_tiers)
            .unwrap_or(0)
    };
    let filled = usize::try_from(pct / 10).unwrap_or(0).min(10);
    let _ = out.str("\rblaze: hydrating ").str(label).str(" [");
    let mut i: usize = 0;
    while i < 10 {
        let _ = out.str(if i < filled { "#" } else { "-" });
        i += 1;
    }
    let _ = out.str("] ").int(pct).str("%  ");
    out
}

/// Compile-time target triple matching `site/install.sh` and `release.yaml`.
#[inline]
#[must_use]
pub const fn host_target_triple() -> &'static str {
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        "aarch64-apple-darwin"
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        "x86_64-unknown-linux-gnu"
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        "aarch64-unknown-linux-gnu"
    }
    #[cfg(not(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", target_arch = "x86_64"),
        all(target_os = "linux", target_arch = "aarch64"),
    )))]
    {
        "unsupported-target"
    }
}

/// Builds `<origin>/<tag>/<asset>`, normalizing any trailing `/` on `origin` and leading `v` on
/// `version`.
#[must_use]
pub fn build_release_url(origin: &str, version: &str, asset: &str) -> FixedString<MAX_URL_LEN> {
    let mut out: FixedString<MAX_URL_LEN> = FixedString::new();
    let base = origin.trim_end_matches('/');
    let ver = version.strip_prefix('v').unwrap_or(version);
    let _ = out
        .str(base)
        .str("/v")
        .str(ver)
        .byte(b'/')
        .str(asset);
    out
}

/// Builds `<cas_url>/v1/cas/seed/std/<target>` for P1 warm stdlib (`std` + `bstd`) hydration.
#[must_use]
pub fn build_std_seed_url(cas_url: &str, target: &str) -> FixedString<MAX_URL_LEN> {
    let mut out: FixedString<MAX_URL_LEN> = FixedString::new();
    let base = cas_url.trim_end_matches('/');
    let _ = out.str(base).str("/v1/cas/seed/std/").str(target);
    out
}

/// Builds `<cas_url>/v1/cas/bloom/<target>.blzblm01` for P2 CAS Bloom filter hydration.
#[must_use]
pub fn build_bloom_url(cas_url: &str, target: &str) -> FixedString<MAX_URL_LEN> {
    let mut out: FixedString<MAX_URL_LEN> = FixedString::new();
    let base = cas_url.trim_end_matches('/');
    let _ = out
        .str(base)
        .str("/v1/cas/bloom/")
        .str(target)
        .str(".blzblm01");
    out
}

/// Builds `<cas_url>/v1/boot/<target>/<hint>.bzst01.boot` for parallel `blaze run <remote>`
/// streaming.
#[must_use]
pub fn build_remote_boot_url(
    cas_url: &str,
    target: &str,
    remote_hint: &str,
) -> FixedString<MAX_URL_LEN> {
    let mut out: FixedString<MAX_URL_LEN> = FixedString::new();
    let base = cas_url.trim_end_matches('/');
    let _ = out.str(base).str("/v1/boot/").str(target).byte(b'/');
    for b in remote_hint.bytes() {
        let ok = b.is_ascii_alphanumeric() || b == b'-' || b == b'_' || b == b'.';
        let _ = out.byte(if ok { b } else { b'_' });
    }
    let _ = out.str(".bzst01.boot");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn install_dummy(plan: &mut HydratePlan, artifact: ArtifactKind, payload: &[u8]) {
        let digest = DigestKind::Sha256(blaze_sha256::digest(payload));
        let action = plan
            .verify_and_authorize(UnverifiedPayload {
                artifact,
                expected: digest,
                bytes: payload,
            })
            .expect("valid digest must verify");
        assert!(plan.phase_state(artifact.priority()) == HydratePhaseState::Verified);
        plan.mark_installed(action);
        assert!(plan.phase_state(artifact.priority()) == HydratePhaseState::Installed);
    }

    #[test]
    fn default_priority_order_skips_p3_and_auto_exits() {
        let mut plan = HydratePlan::new(1_000, HydrateDeadlines::DEFAULT);
        assert!(plan.queued_priorities() == HydratePriority::BACKGROUND_DEFAULT);
        assert!(!plan.is_complete());

        // Step 1: P0
        let a0 = plan.next_action();
        assert!(matches!(
            a0,
            HydrateAction::FetchPhase {
                priority: HydratePriority::P0CompilerBinaries,
                parallel_remote_boot: None,
                ..
            }
        ));
        install_dummy(&mut plan, ArtifactKind::Blaze, b"real-blaze-elf-or-macho");

        // Step 2: P1
        let a1 = plan.next_action();
        assert!(matches!(
            a1,
            HydrateAction::FetchPhase {
                priority: HydratePriority::P1StdAndBstdSeed,
                ..
            }
        ));
        install_dummy(&mut plan, ArtifactKind::StdAndBstdSeed, b"warm-std-bstd-seed");

        // Step 3: P2
        let a2 = plan.next_action();
        assert!(matches!(
            a2,
            HydrateAction::FetchPhase {
                priority: HydratePriority::P2HotAndColdChunksAndBloom,
                ..
            }
        ));
        install_dummy(&mut plan, ArtifactKind::ChunksBloom, b"BLZBLM01-bloom-bytes");

        // Step 4: P3 is skipped by default and daemon auto-exits cleanly!
        assert!(plan.phase_state(HydratePriority::P3LazyClangOnDemand) == HydratePhaseState::Pending);
        assert!(plan.is_complete());
        assert!(plan.next_action() == HydrateAction::ExitClean);
    }

    #[test]
    fn p3_lazy_clang_runs_only_when_explicitly_requested() {
        let mut plan = HydratePlan::new(0, HydrateDeadlines::DEFAULT);
        plan.request_lazy_clang();

        let _ = plan.next_action();
        install_dummy(&mut plan, ArtifactKind::Blaze, b"p0");
        let _ = plan.next_action();
        install_dummy(&mut plan, ArtifactKind::StdAndBstdSeed, b"p1");
        let _ = plan.next_action();
        install_dummy(&mut plan, ArtifactKind::ChunksBloom, b"p2");

        // Because P3 was requested, daemon is NOT complete yet and schedules P3 next.
        assert!(!plan.is_complete());
        assert!(matches!(
            plan.next_action(),
            HydrateAction::FetchPhase {
                priority: HydratePriority::P3LazyClangOnDemand,
                ..
            }
        ));
        install_dummy(&mut plan, ArtifactKind::LazyClang, b"p3-clang");
        assert!(plan.is_complete());
        assert!(plan.next_action() == HydrateAction::ExitClean);
    }

    #[test]
    fn foreground_run_remote_preempts_p1_for_p0_and_streams_boot_in_parallel() {
        let mut plan = HydratePlan::new(200, HydrateDeadlines::DEFAULT);
        // Simulate P1 somehow running ahead of P0 (e.g. a resumed seed fetch).
        plan.queue[0] = HydratePriority::P1StdAndBstdSeed;
        plan.queue[1] = HydratePriority::P0CompilerBinaries;
        plan.queue[2] = HydratePriority::P2HotAndColdChunksAndBloom;

        let started = plan.next_action();
        assert!(matches!(
            started,
            HydrateAction::FetchPhase {
                priority: HydratePriority::P1StdAndBstdSeed,
                ..
            }
        ));

        // At t = 0.2s user runs `blaze run https://ix.dev/demo`.
        let req = PreemptRequest::run_remote("https://ix.dev/demo");
        let outcome = plan.handle_preempt(req);
        assert!(outcome.reordered);
        assert!(outcome.barrier == RequiredBarrier::P0Only);
        assert!(outcome.parallel_boot_hint.is_some());

        // Next action MUST be P0 FIRST with the parallel `.bzst01.boot` hint attached!
        let next = plan.next_action();
        match next {
            HydrateAction::FetchPhase {
                priority,
                parallel_remote_boot,
                ..
            } => {
                assert!(priority == HydratePriority::P0CompilerBinaries);
                let hint = parallel_remote_boot.expect("parallel .bzst01.boot hint must be present");
                assert!(hint.as_str() == "https://ix.dev/demo");
            }
            _ => panic!("expected FetchPhase for P0CompilerBinaries after preemption"),
        }

        // Foreground `blaze run` barrier is NOT satisfied before P0 installs.
        assert!(!plan.is_barrier_satisfied(RequiredBarrier::P0Only));

        // Once P0 installs, `blaze run` unblocks immediately even while P1 and P2 remain Pending!
        install_dummy(&mut plan, ArtifactKind::Blaze, b"verified-p0-compiler");
        assert!(plan.is_barrier_satisfied(RequiredBarrier::P0Only));
        assert!(plan.phase_state(HydratePriority::P1StdAndBstdSeed) == HydratePhaseState::Pending);
        assert!(plan.phase_state(HydratePriority::P2HotAndColdChunksAndBloom) == HydratePhaseState::Pending);
    }

    #[test]
    fn foreground_check_blocks_only_on_p0_and_p1_not_p2_or_p3() {
        let mut plan = HydratePlan::new(200, HydrateDeadlines::DEFAULT);
        let (req, barrier) = classify_blaze_args(&["check", "--workspace"]);
        assert!(req == PreemptRequest::CheckOrBuild);
        assert!(barrier == RequiredBarrier::P0AndP1);

        let outcome = plan.handle_preempt(req);
        assert!(outcome.barrier == RequiredBarrier::P0AndP1);

        // P0 alone is NOT enough for `blaze check` (wants 100% warm std + bstd!).
        let _ = plan.next_action();
        install_dummy(&mut plan, ArtifactKind::Blaze, b"p0-bin");
        assert!(plan.is_barrier_satisfied(RequiredBarrier::P0Only));
        assert!(!plan.is_barrier_satisfied(RequiredBarrier::P0AndP1));

        // As soon as P1 completes, `blaze check` unblocks — even though P2 and P3 are still Pending!
        let _ = plan.next_action();
        install_dummy(&mut plan, ArtifactKind::StdAndBstdSeed, b"p1-std-bstd");
        assert!(plan.is_barrier_satisfied(RequiredBarrier::P0AndP1));
        assert!(plan.phase_state(HydratePriority::P2HotAndColdChunksAndBloom) == HydratePhaseState::Pending);
        assert!(plan.phase_state(HydratePriority::P3LazyClangOnDemand) == HydratePhaseState::Pending);
    }

    #[test]
    fn tampered_digest_refuses_atomic_install_for_sha256_and_blake3() {
        // 1. Tampered SHA-256 on P0 compiler binary -> refused!
        let mut plan = HydratePlan::new(0, HydrateDeadlines::DEFAULT);
        let _ = plan.next_action();
        let good = b"legitimate-blaze-binary-bytes";
        let expected_sha = DigestKind::Sha256(blaze_sha256::digest(good));
        let mut tampered = *good;
        tampered[0] ^= 0x01;

        let res = plan.verify_and_authorize(UnverifiedPayload {
            artifact: ArtifactKind::Blaze,
            expected: expected_sha,
            bytes: &tampered,
        });
        assert!(matches!(
            res,
            Err(VerifyError::DigestMismatch {
                artifact: ArtifactKind::Blaze,
                ..
            })
        ));
        assert!(
            plan.phase_state(HydratePriority::P0CompilerBinaries)
                == HydratePhaseState::Failed(FailReason::DigestMismatch {
                    artifact: ArtifactKind::Blaze,
                })
        );
        assert!(!plan.is_barrier_satisfied(RequiredBarrier::P0Only));
        assert!(matches!(
            plan.next_action(),
            HydrateAction::ExitFailed {
                priority: HydratePriority::P0CompilerBinaries,
                reason: FailReason::DigestMismatch {
                    artifact: ArtifactKind::Blaze,
                },
            }
        ));

        // 2. Tampered BLAKE3 on P1 CAS seed -> refused!
        let mut plan2 = HydratePlan::new(0, HydrateDeadlines::DEFAULT);
        let _ = plan2.next_action();
        install_dummy(&mut plan2, ArtifactKind::Blaze, b"ok-p0");
        let _ = plan2.next_action();

        let seed = b"legitimate-std-bstd-seed";
        let expected_b3 = DigestKind::Blake3(blaze_blake3::hash(seed));
        let mut bad_seed = *seed;
        bad_seed[seed.len() - 1] ^= 0x80;

        let res2 = plan2.verify_and_authorize(UnverifiedPayload {
            artifact: ArtifactKind::StdAndBstdSeed,
            expected: expected_b3,
            bytes: &bad_seed,
        });
        assert!(matches!(
            res2,
            Err(VerifyError::DigestMismatch {
                artifact: ArtifactKind::StdAndBstdSeed,
                ..
            })
        ));
        assert!(!plan2.is_barrier_satisfied(RequiredBarrier::P0AndP1));
    }

    #[test]
    fn bounded_deadline_aborts_stalled_phase() {
        let deadlines = HydrateDeadlines {
            download_phase_timeout_ms: 5_000,
            ..HydrateDeadlines::DEFAULT
        };
        let mut plan = HydratePlan::new(10_000, deadlines);
        let action = plan.next_action();
        assert!(matches!(
            action,
            HydrateAction::FetchPhase {
                priority: HydratePriority::P0CompilerBinaries,
                deadline_ms: 15_000,
                ..
            }
        ));

        // Before deadline: still active.
        assert!(plan.advance_clock(14_999).is_none());
        assert!(matches!(
            plan.next_action(),
            HydrateAction::WaitActive {
                priority: HydratePriority::P0CompilerBinaries,
                deadline_ms: 15_000,
            }
        ));

        // At deadline: hard Rule-18 timeout!
        let timed_out = plan.advance_clock(15_000);
        assert!(
            timed_out
                == Some(HydrateAction::AbortPhaseTimeout {
                    priority: HydratePriority::P0CompilerBinaries,
                })
        );
        assert!(matches!(
            plan.next_action(),
            HydrateAction::ExitFailed {
                priority: HydratePriority::P0CompilerBinaries,
                reason: FailReason::HttpTimeout {
                    priority: HydratePriority::P0CompilerBinaries,
                },
            }
        ));
    }

    #[test]
    fn wire_codec_sha256sums_urls_and_tty_bar_roundtrip() {
        let req = PreemptRequest::run_remote("github:indexable-inc/hello");
        let encoded = encode_preempt_frame(&req);
        assert!(encoded.as_str() == "PREEMPT RUN github:indexable-inc/hello\n");
        assert!(decode_preempt_frame(encoded.as_str()) == Some(req));

        let check_enc = encode_preempt_frame(&PreemptRequest::CheckOrBuild);
        assert!(decode_preempt_frame(check_enc.as_str()) == Some(PreemptRequest::CheckOrBuild));

        let status_enc = encode_preempt_frame(&PreemptRequest::Status);
        assert!(decode_preempt_frame(status_enc.as_str()) == Some(PreemptRequest::Status));

        let mut plan = HydratePlan::new(0, HydrateDeadlines::DEFAULT);
        let _ = plan.next_action();
        plan.record_progress(HydratePriority::P0CompilerBinaries, 6_000, 10_000);
        let snap = plan.snapshot();
        let line = encode_status_line(&snap);
        let decoded = decode_status_line(line.as_str()).expect("status line decodes");
        assert!(decoded.p0 == HydratePhaseState::Streaming { bytes_done: 0, bytes_total: 0 });
        assert!(decoded.active == Some(HydratePriority::P0CompilerBinaries));
        assert!(decoded.bytes_done == 6_000);
        assert!(decoded.bytes_total == 10_000);

        let bar = format_tty_progress(&snap, RequiredBarrier::P0Only);
        assert!(bar.as_str().contains("60%"));
        assert!(bar.as_str().contains("compiler binaries"));

        // SHA256SUMS parser handles both `  ` and ` *` formats.
        let sample_bytes = b"blaze-boot-sample";
        let digest = blaze_sha256::digest(sample_bytes);
        let mut hex_buf = [0u8; 64];
        let hex_str = blaze_hex::encode_array_str(&digest, &mut hex_buf);
        let mut sums: FixedString<256> = FixedString::new();
        let _ = sums
            .str(hex_str)
            .str("  blaze-v0.20261204.1-aarch64-apple-darwin.tar.xz\n");
        let parsed = parse_sha256sums_line(
            sums.as_str(),
            "blaze-v0.20261204.1-aarch64-apple-darwin.tar.xz",
        );
        assert!(parsed == Some(digest));

        // URL builders.
        assert!(
            build_std_seed_url(DEFAULT_CAS_URL, "aarch64-apple-darwin").as_str()
                == "https://pkg.ix.dev/v1/cas/seed/std/aarch64-apple-darwin"
        );
        assert!(
            build_bloom_url(DEFAULT_CAS_URL, "aarch64-apple-darwin").as_str()
                == "https://pkg.ix.dev/v1/cas/bloom/aarch64-apple-darwin.blzblm01"
        );
        assert!(
            build_release_url(DEFAULT_ORIGIN_URL, "0.20261204.1", "SHA256SUMS").as_str()
                == "https://blaze-releases.ix.dev/v0.20261204.1/SHA256SUMS"
        );
    }
}
