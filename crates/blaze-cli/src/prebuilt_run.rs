//! Attested minimal-prebuilt resolution driver for `blaze run`.
//!
//! Drives [`blaze_fetch::attested::PrebuiltRunResolver`] for `blaze run`.
//!
//! - Local workspace runs (`blaze run --bin ...` inside a local Cargo workspace) bypass prebuilt
//!   probing and compile/run locally with zero warning.
//! - Remote GitHub runs (`github:owner/repo[@rev]` / `https://github.com/owner/repo...`) resolve
//!   under [`PrebuiltPolicy`]:
//!   - `--from-source` -> [`PrebuiltPolicy::FromSource`] (zero probes, zero warning, JIT compile).
//!   - `--require-attested` -> [`PrebuiltPolicy::RequireAttestedPrebuilt`] (exit non-zero unless a
//!     verified GitHub Actions OIDC SLSA v1 minimal prebuilt is available).
//!   - Default -> [`PrebuiltPolicy::PreferPrebuilt`] (accept ONLY verified GitHub Actions OIDC
//!     SLSA v1 minimal prebuilts, otherwise compile from source without a warning).
//!   - Inconsistent claims and payload digests abort immediately with
//!     [`PrebuiltResolveError::SecurityRefusal`] (zero fallback, Rule 3).
//! BZPA01 has no issuer signature. Trust in the envelope depends on the registry transport.
//!
//! Zero `core::fmt`, zero `as` casts, zero `stored_alloc_adts`, zero `unsafe`.

use core::alloc::Allocator;
#[cfg(feature = "fetch")]
use core::time::Duration;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, Namespace as CasNamespace};
use blaze_core::Driver;
use blaze_fetch::attested::{
    ArtifactKind, AttestedBuildManifest, AttestedManifestInput, EntryKind, FetchOutcome,
    IX_REGISTRY_DEFAULT_URL, MAX_MINIMAL_ENTRIES, ManifestBuildError,
    MinimalEntry, OidcSlsaAttestation, OidcSlsaInput, PrebuiltPolicy, PrebuiltResolveError,
    PrebuiltRunResolver, PrebuiltSource, PrebuiltStep, PrebuiltTargetInput, PrebuiltTargetSpec,
    ProbeTransportError, UnattestedReason, VerifiedPrebuiltArtifact,
};
#[cfg(test)]
use blaze_fetch::attested::{LocalCompileReason, UnattestedWarning};
#[cfg(test)]
use blaze_fetch::stream_exec::FaultResolution;
use blaze_fetch::digest::Blake3;
use blaze_fetch::github::{RemoteRev, is_remote_spec, parse_remote_spec};
#[cfg(feature = "fetch")]
use blaze_fetch::p2p_swarm::RaceStats;
use blaze_fetch::p2p_swarm::{
    ChunkSource, PeerId, PeerStats, SwarmPeerScheduler, SwarmStartOutcome,
};
use blaze_fetch::peer::is_lan_ip;
use blaze_fetch::stream_exec::{
    BOOT_STREAM_MAGIC, BootStreamDecoder, BootStreamEvent, ByteRange, ChunkPriority, ChunkState,
    LaunchMode, MAX_IDENT_BYTES, MAX_MONOREPO_BINARIES, MAX_URL_BYTES,
    MonorepoIndex, PgoSlotWeight, PgoSpinePackSpec, PgoSpinePlanner, PgoStartupProfile, STREAM_CHUNK_SIZE, STREAM_MAGIC, SlotPayload, StreamAction,
    StreamBinaryRef, StreamExecError, encode_boot_stream,
    verify_stream_header,
};
use blaze_keyed::kind::ReservedTag;
use blaze_own::fixed::FixedString;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard};
use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use blaze_remote::store_bundle::{
    BundleDirEntry, BundlePrefix, CoalescedSegmentRange, StoreBundleLimits, parse_bundle_prefix_checked,
    plan_missing_segment_ranges,
};
use blaze_run::guarded::GuardedVec;
use crate::guarded::{Guarded, Scratch, guard};
use blaze_text::{Put, Show, Writes};
use bstd::Cx;
use bstd::clock::Clock;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Durable, Fs, FsError, FsKind, HomeError, ReadWrite};
use bstd::host::Host;
use bstd::mem::Frame;
use bstd::net::Net;
use bstd::out::Out;
use bstd::path::{Path, PathError as BstdPathError};

use crate::CliError;
use crate::profile_cmd::{self, ProfileCliError};
use crate::store::plain_place::StoreAlloc;

#[cfg(feature = "fetch")]
#[path = "prebuilt_run/range_race.rs"]
mod range_race;

#[cfg(all(test, feature = "fetch"))]
#[path = "prebuilt_run/streaming_tests.rs"]
mod streaming_tests;

/// Maximum state-machine steps for [`PrebuiltRunResolver`] (`LocalCas -> IxEdgeR2 ->
/// GitHubRelease -> terminal`; Rule 18).
const MAX_RESOLVE_STEPS: usize = 8;

/// Host target triple used when probing attested prebuilt artifacts.
pub(crate) const fn host_target_triple() -> &'static str {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "aarch64-apple-darwin"
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        "x86_64-apple-darwin"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "aarch64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "x86_64-unknown-linux-gnu"
    } else {
        "unknown-unknown-unknown"
    }
}

/// Environment variable overriding the prebuilt artifact origin (edge + releases) for custom
/// mirrors and loopback E2E tests.
pub(crate) const BLAZE_PREBUILT_ORIGIN_VAR: &str = "BLAZE_PREBUILT_ORIGIN";

/// Environment variable overriding the ix prebuilt edge registry URL (default `https://pkg.ix.dev`).
pub(crate) const BLAZE_IX_REGISTRY_URL_VAR: &str = "BLAZE_IX_REGISTRY_URL";

/// Wire magic for canonical `BZPA01` attested prebuilt envelopes (`manifest + attestation + mode + payload`).
pub(crate) const PREBUILT_ENVELOPE_MAGIC: [u8; 6] = *b"BZPA01";

/// Current `BZPA01` wire format version.
pub(crate) const PREBUILT_ENVELOPE_VERSION: u16 = 1;

/// Domain prefix for verified `BZPA01` prebuilt envelopes persisted in `~/.blaze/store`.
const PREBUILT_ENVELOPE_CAS_DOMAIN: &str = "blaze-cli bzpa01 selection pointer v2";

/// Maximum `BZPA01` attested prebuilt envelope accepted over HTTP (128 MiB + 1 MiB header, Rule 18).
const MAX_PREBUILT_ENVELOPE_BYTES: u64 = 129 * 1024 * 1024;

/// Maximum `BZBT01` single-flight boot stream accepted over HTTP (128 MiB, Rule 18).
const MAX_BOOT_STREAM_BYTES: u64 = 128 * 1024 * 1024;

/// Maximum `BZMI01` monorepo index wire size accepted over HTTP (4 MiB, Rule 18).
const MAX_MONOREPO_INDEX_BYTES: u64 = 4 * 1024 * 1024;

/// Incremental slice size fed into [`BootStreamSession::feed_network_slice`] (64 KiB).
const BOOT_FEED_SLICE_BYTES: usize = 64 * 1024;

/// Directory beneath `<home>/.blaze/` holding verified materialized prebuilt executables.
const PREBUILT_BINS_DIR: &str = ".blaze/prebuilt-bins";

/// Directory beneath `<home>/.blaze/` holding materialized `.blzcap` capability manifests for
/// prebuilt runs.
const PREBUILT_CAPS_DIR: &str = ".blaze/prebuilt-caps";

/// Decision produced by prebuilt resolution for one `blaze run` invocation.
#[cfg(test)]
#[must_use = "PrebuiltRunDecision must be matched: never discard RunVerifiedPrebuilt"]
#[derive(Clone, Copy, PartialEq, Eq)]
enum PrebuiltRunDecision {
    /// Verified GitHub Actions OIDC SLSA v1 minimal prebuilt artifact ready for execution.
    RunVerifiedPrebuilt { source: PrebuiltSource, artifact: VerifiedPrebuiltArtifact },
    /// Compile from source. The resolver's reason is metadata, never a diagnostic.
    CompileFromSource { reason: LocalCompileReason, warning: Option<UnattestedWarning> },
}

/// How a verified prebuilt artifact is streamed/decoded before launch.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PrebuiltStreamMode {
    /// Single-flight `BZBT01` framed boot stream verified incrementally via [`BootStreamSession`].
    BootStreamBzbt01,
    /// `BZST01` header + `Range`-GET / `--peer` P2P swarm chunks via [`StreamExecDriver`].
    StreamBundleBzst01,
    /// Standalone attested executable bytes carried directly in the verified `BZPA01` envelope.
    StandaloneBinary,
    /// A signed byte-zero BZEX01 directory followed by verified segment ranges.
    StoreBundleBzex01,
}

impl PrebuiltStreamMode {
    #[cfg(all(test, feature = "fetch"))]
    #[inline]
    const fn to_u8(self) -> u8 {
        match self {
            PrebuiltStreamMode::StandaloneBinary => 0,
            PrebuiltStreamMode::BootStreamBzbt01 => 1,
            PrebuiltStreamMode::StreamBundleBzst01 => 2,
            PrebuiltStreamMode::StoreBundleBzex01 => 3,
        }
    }

    #[inline]
    const fn from_u8(raw: u8) -> Result<PrebuiltStreamMode, StreamDriverError> {
        match raw {
            0 => Ok(PrebuiltStreamMode::StandaloneBinary),
            1 => Ok(PrebuiltStreamMode::BootStreamBzbt01),
            2 => Ok(PrebuiltStreamMode::StreamBundleBzst01),
            3 => Ok(PrebuiltStreamMode::StoreBundleBzex01),
            _ => Err(StreamDriverError::InvalidPrebuiltEnvelope),
        }
    }
}

/// Metadata header of a canonical `BZPA01` attested prebuilt envelope.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct PrebuiltEnvelopeHeader {
    pub(crate) manifest: AttestedBuildManifest,
    pub(crate) attestation: OidcSlsaAttestation,
    pub(crate) stream_mode: PrebuiltStreamMode,
    pub(crate) boot_stream_url: FixedString<MAX_URL_BYTES>,
    pub(crate) header_url: FixedString<MAX_URL_BYTES>,
    pub(crate) payload_url: FixedString<MAX_URL_BYTES>,
    pub(crate) monorepo_index_url: FixedString<MAX_URL_BYTES>,
}

/// Verified delivery plan handed from [`resolve_for_run`] to [`execute_verified_prebuilt`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct VerifiedStreamPlan {
    pub(crate) stream_mode: PrebuiltStreamMode,
    pub(crate) boot_stream_url: FixedString<MAX_URL_BYTES>,
    pub(crate) header_url: FixedString<MAX_URL_BYTES>,
    pub(crate) payload_url: FixedString<MAX_URL_BYTES>,
    pub(crate) monorepo_index_url: FixedString<MAX_URL_BYTES>,
    pub(crate) cas_envelope_key: CasKey,
}

/// Live end-to-end prebuilt resolution decision returned by [`resolve_for_run`].
#[must_use = "LivePrebuiltDecision must be matched: RunVerifiedPrebuilt must stream and launch the attested binary"]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LivePrebuiltDecision {
    /// Local Cargo workspace run: build and run locally with zero warning and zero prebuilt probe.
    LocalWorkspace,
    /// Verified GitHub Actions OIDC SLSA v1 minimal prebuilt ready for direct streamed launch
    /// WITHOUT running `check_for_start` or local source compile.
    RunVerifiedPrebuilt {
        source: PrebuiltSource,
        artifact: VerifiedPrebuiltArtifact,
        plan: VerifiedStreamPlan,
    },
    /// The default response to a missing or unattested prebuilt.
    CompileFromSource,
}

/// Live metrics returned by [`stream_and_verify_prebuilt_payload`] after streaming & Merkle-verifying
/// a prebuilt binary into [`StreamChunkStore`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct StreamedPrebuiltReport {
    pub(crate) launch_mode: LaunchMode,
    pub(crate) chunks_verified: u32,
    pub(crate) bytes_downloaded: u64,
    pub(crate) bytes_from_local_store: u64,
    pub(crate) peer_count: u32,
    pub(crate) total_binary_bytes: u64,
}

/// Target coordinates extracted for a remote `blaze run` invocation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum RunTargetKind {
    /// Local directory / workspace checkout (no remote prebuilt probe).
    LocalWorkspace,
    /// Remote GitHub repository with validated [`PrebuiltTargetSpec`].
    Remote(PrebuiltTargetSpec),
}

/// Error produced while preparing or resolving a prebuilt run target.
pub(crate) enum PrebuiltRunError {
    Store(blaze_cas::plain::LentError),
    InvalidRemoteSpec,
    Manifest(ManifestBuildError),
    Resolve(PrebuiltResolveError),
    Stream(StreamDriverError),
}

impl Show for PrebuiltRunError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            PrebuiltRunError::Store(_) => {
                out.str("prebuilt envelope store operation failed");
            }
            PrebuiltRunError::InvalidRemoteSpec => {
                out.str("invalid remote repository specifier for prebuilt resolution");
            }
            PrebuiltRunError::Manifest(err) => {
                out.str("prebuilt target spec refused: ").show(err);
            }
            PrebuiltRunError::Resolve(err) => {
                out.show(err);
            }
            PrebuiltRunError::Stream(err) => {
                out.show(err);
            }
        }
    }
}

/// Converts a [`PrebuiltRunError`] into [`CliError::Prebuilt`] via `blaze_text` (zero `core::fmt`).
fn to_cli_error(err: &PrebuiltRunError) -> CliError {
    let mut msg = FixedString::<256>::new();
    if let PrebuiltRunError::Resolve(PrebuiltResolveError::UnattestedRefusal(w)) = err {
        let _ = msg.str("no attested prebuilt for `").str(w.bin.as_str()).str("`")
            .str("\nRemove `--require-attested` to build from source.");
    } else {
        let _ = msg.show(err);
    }
    CliError::Prebuilt(msg)
}


/// Classifies a `blaze run` target (`dir_arg`) as either [`RunTargetKind::LocalWorkspace`] or
/// [`RunTargetKind::Remote`] with a validated [`PrebuiltTargetSpec`].
///
/// When `dir_arg` is a floating remote ref (e.g. `github:owner/repo` without `@<40-hex>`),
/// `resolved_commit_sha` supplies the 40-hex commit resolved by `remote_checkout`.
#[cfg(test)]
fn classify_run_target(
    dir_arg: Option<&str>,
    resolved_commit_sha: Option<&str>,
    package_override: Option<&str>,
    bin_override: Option<&str>,
    target_triple: &str,
) -> Result<RunTargetKind, PrebuiltRunError> {
    classify_run_target_with_origin(
        dir_arg,
        resolved_commit_sha,
        package_override,
        bin_override,
        target_triple,
        None,
    )
}

/// Applies an optional `BLAZE_PREBUILT_ORIGIN` /
/// `BLAZE_IX_REGISTRY_URL` base URL override for custom mirrors and loopback testing.
fn classify_run_target_with_origin(
    dir_arg: Option<&str>,
    resolved_commit_sha: Option<&str>,
    package_override: Option<&str>,
    bin_override: Option<&str>,
    target_triple: &str,
    ix_registry_override: Option<&str>,
) -> Result<RunTargetKind, PrebuiltRunError> {
    let Some(raw) = dir_arg else {
        return Ok(RunTargetKind::LocalWorkspace);
    };
    if !is_remote_spec(raw) {
        return Ok(RunTargetKind::LocalWorkspace);
    }
    let parsed = parse_remote_spec(raw).map_err(|_| PrebuiltRunError::InvalidRemoteSpec)?;
    // parse_remote_spec allows two 100-byte segments. Let the target spec
    // reject oversized coordinates before they can alias a shorter CAS key.
    let mut repo_buf = FixedString::<201>::new();
    let _ = repo_buf.str(parsed.owner).str("/").str(parsed.repo);

    let mut pinned_sha_buf = FixedString::<40>::new();
    let commit_sha: &str = match parsed.rev {
        RemoteRev::Commit(sha) => {
            let hex = sha.hex();
            let s = core::str::from_utf8(&hex).map_err(|_| PrebuiltRunError::InvalidRemoteSpec)?;
            let _ = pinned_sha_buf.str(s);
            pinned_sha_buf.as_str()
        }
        RemoteRev::DefaultBranch | RemoteRev::Ref(_) => match resolved_commit_sha {
            Some(sha) => sha,
            // A floating selector has no prebuilt identity until the ref has been resolved.
            None => return Ok(RunTargetKind::LocalWorkspace),
        },
    };

    let package = package_override.unwrap_or(parsed.repo);
    let bin = bin_override.or(package_override).unwrap_or(parsed.repo);
    let ix_registry_url = ix_registry_override
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(IX_REGISTRY_DEFAULT_URL);
    if !ix_registry_url.starts_with("https://") && !crate::remote_checkout::is_loopback_http(ix_registry_url) {
        return Err(PrebuiltRunError::Stream(StreamDriverError::InsecureRegistry));
    }
    let spec = PrebuiltTargetSpec::try_new(PrebuiltTargetInput {
        repo: repo_buf.as_str(),
        commit_sha,
        target_triple,
        package,
        bin,
        ix_registry_url,
    })
    .map_err(PrebuiltRunError::Manifest)?;
    Ok(RunTargetKind::Remote(spec.for_run(package_override.is_some(), bin_override.is_some())))
}

/// Pure sans-IO driver loop over [`PrebuiltRunResolver`] (Rule 14, Rule 18).
///
/// Probes `LocalCas -> IxEdgeR2 -> GitHubRelease` using `probe` and stops as soon as the resolver
/// reaches a terminal decision (`ReadyPrebuilt`, `UseLocalJitCompile`, or `Failed`).
#[cfg(test)]
fn resolve_prebuilt_with_probes<'a, F>(
    spec: PrebuiltTargetSpec,
    policy: PrebuiltPolicy,
    mut probe: F,
) -> Result<PrebuiltRunDecision, PrebuiltResolveError>
where
    F: FnMut(PrebuiltSource, &PrebuiltTargetSpec) -> FetchOutcome<'a>,
{
    let mut resolver = PrebuiltRunResolver::new(spec, policy);
    for _ in 0..MAX_RESOLVE_STEPS {
        match resolver.step() {
            PrebuiltStep::NeedProbe(source) => {
                let spec_copy = *resolver.spec();
                let outcome = probe(source, &spec_copy);
                let _ = resolver.on_fetch_outcome(source, outcome);
            }
            PrebuiltStep::ReadyPrebuilt { source, artifact } => {
                return Ok(PrebuiltRunDecision::RunVerifiedPrebuilt { source, artifact });
            }
            PrebuiltStep::UseLocalJitCompile { reason, warning } => {
                return Ok(PrebuiltRunDecision::CompileFromSource { reason, warning });
            }
            PrebuiltStep::Failed(err) => {
                return Err(err);
            }
        }
    }
    Err(PrebuiltResolveError::ProtocolViolation)
}

/// Computes the `~/.blaze/store` CAS key for a verified `BZPA01` prebuilt envelope.
#[inline]
fn envelope_cas_key(spec: &PrebuiltTargetSpec, release_origin: Option<&str>) -> CasKey {
    CasKey(blaze_ids::ContentId::of(PREBUILT_ENVELOPE_CAS_DOMAIN, &spec.local_cas_key(release_origin).0))
}

/// Formats the `IxEdgeR2` `BZPA01` attestation envelope URL:
/// `<ix_registry_url>/v1/artifacts/<repo>/<commit_sha>/<target_triple>/<bin>/attestation.bzpa`.
fn format_ix_attestation_url(spec: &PrebuiltTargetSpec) -> Result<FixedString<512>, StreamDriverError> {
    let base = spec.ix_registry_url.as_str().trim_end_matches('/');
    let mut out = FixedString::<512>::new();
    let _ = out
        .str(base)
        .str("/v1/artifacts/")
        .str(spec.repo.as_str())
        .str("/")
        .str(spec.commit_sha.as_str())
        .str("/")
        .str(spec.target_triple.as_str())
        .str("/")
        .str(spec.bin.as_str())
        .str("/attestation.bzpa");
    if out.is_refused() {
        return Err(StreamDriverError::InvalidPeerUrl);
    }
    Ok(out)
}

/// Formats the `GitHubRelease` `BZPA01` attestation envelope URL (respecting an optional
/// `BLAZE_PREBUILT_ORIGIN` loopback/mirror override).
fn format_github_attestation_url(
    spec: &PrebuiltTargetSpec,
    origin_override: Option<&str>,
) -> Result<FixedString<512>, StreamDriverError> {
    let mut out = FixedString::<512>::new();
    if let Some(origin) = origin_override.map(str::trim).filter(|s| !s.is_empty()) {
        let _ = out
            .str(origin.trim_end_matches('/'))
            .str("/v1/releases/")
            .str(spec.repo.as_str())
            .str("/")
            .str(spec.commit_sha.as_str())
            .str("/")
            .str(spec.bin.as_str())
            .str("-")
            .str(spec.target_triple.as_str())
            .str(".bzpa");
    } else {
        let base_bundle = spec.github_release_bundle_url();
        let _ = out.str(base_bundle.as_str()).str(".bzpa");
    }
    if out.is_refused() {
        return Err(StreamDriverError::InvalidPeerUrl);
    }
    Ok(out)
}

#[cfg(all(test, feature = "fetch"))]
fn push_len16_str(
    out: &mut CapVec<u8>,
    s: &str,
) -> Result<(), StreamDriverError> using alloc: Alloc<'_> {
    let bytes = s.as_bytes();
    let len = u16::try_from(bytes.len()).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;
    out.try_extend_from_slice(&len.to_le_bytes())
        .map_err(|_| StreamDriverError::AllocFailure)?;
    out.try_extend_from_slice(bytes)
        .map_err(|_| StreamDriverError::AllocFailure)
}

fn take_len16_str<'a>(bytes: &'a [u8], pos: &mut usize) -> Result<&'a str, StreamDriverError> {
    let len = usize::from(u16::from_le_bytes(take_fixed(bytes, pos, StreamDriverError::InvalidPrebuiltEnvelope)?));
    let str_end = pos.checked_add(len).ok_or(StreamDriverError::InvalidPrebuiltEnvelope)?;
    let raw = bytes.get(*pos..str_end).ok_or(StreamDriverError::InvalidPrebuiltEnvelope)?;
    *pos = str_end;
    core::str::from_utf8(raw).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)
}

fn take_fixed<const N: usize>(
    bytes: &[u8], pos: &mut usize, malformed: StreamDriverError,
) -> Result<[u8; N], StreamDriverError> {
    let end = pos.checked_add(N).ok_or(malformed)?;
    let raw = bytes.get(*pos..end).ok_or(malformed)?.try_into().map_err(|_| malformed)?;
    *pos = end;
    Ok(raw)
}

fn take_u8(bytes: &[u8], pos: &mut usize) -> Result<u8, StreamDriverError> {
    let b = *bytes.get(*pos).ok_or(StreamDriverError::InvalidPrebuiltEnvelope)?;
    *pos += 1;
    Ok(b)
}

fn copy_fixed_url(raw: &str) -> Result<FixedString<MAX_URL_BYTES>, StreamDriverError> {
    let mut out = FixedString::<MAX_URL_BYTES>::new();
    if out.try_push_str(raw).is_err() {
        return Err(StreamDriverError::InvalidPrebuiltEnvelope);
    }
    Ok(out)
}

/// Encodes a canonical `BZPA01` attested prebuilt envelope (`manifest + attestation + stream URLs
/// + attested payload bytes`).
#[cfg(all(test, feature = "fetch"))]
fn encode_prebuilt_envelope<'a>(
    hdr: &PrebuiltEnvelopeHeader,
    payload: &[u8],
) -> Result<Guarded<'a, CapVec<u8>>, StreamDriverError> using alloc: Alloc<'a> {
    let entries = hdr.manifest.entries();
    let entry_count =
        u16::try_from(entries.len()).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;
    let payload_len =
        u32::try_from(payload.len()).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;

    let mut out = guard(
        CapVec::try_with_capacity(1024usize.saturating_add(payload.len()))
            .map_err(|_| StreamDriverError::AllocFailure)?,
        alloc,
    );
    out.0.try_extend_from_slice(&PREBUILT_ENVELOPE_MAGIC)
        .map_err(|_| StreamDriverError::AllocFailure)?;
    out.0.try_extend_from_slice(&PREBUILT_ENVELOPE_VERSION.to_le_bytes())
        .map_err(|_| StreamDriverError::AllocFailure)?;
    out.0.try_push(hdr.stream_mode.to_u8())
        .map_err(|_| StreamDriverError::AllocFailure)?;
    let kind_byte: u8 = match hdr.manifest.artifact_kind {
        ArtifactKind::StandaloneAot => 0,
        ArtifactKind::SignedJitRecords => 1,
    };
    out.0.try_push(kind_byte).map_err(|_| StreamDriverError::AllocFailure)?;

    // AttestedBuildManifest fields.
    push_len16_str(&mut out.0, hdr.manifest.repo.as_str())?;
    push_len16_str(&mut out.0, hdr.manifest.commit_sha.as_str())?;
    push_len16_str(&mut out.0, hdr.manifest.workflow_ref.as_str())?;
    push_len16_str(&mut out.0, hdr.manifest.target_triple.as_str())?;
    push_len16_str(&mut out.0, hdr.manifest.blaze_version.as_str())?;
    push_len16_str(&mut out.0, hdr.manifest.package.as_str())?;
    push_len16_str(&mut out.0, hdr.manifest.bin.as_str())?;
    out.0.try_extend_from_slice(&hdr.manifest.bundle_blake3.0)
        .map_err(|_| StreamDriverError::AllocFailure)?;
    out.0.try_extend_from_slice(&hdr.manifest.slsa_predicate_digest)
        .map_err(|_| StreamDriverError::AllocFailure)?;
    out.0.try_extend_from_slice(&entry_count.to_le_bytes())
        .map_err(|_| StreamDriverError::AllocFailure)?;
    for entry in entries {
        let ek: u8 = match entry.kind {
            EntryKind::RegularFile => 0,
            EntryKind::Executable => 1,
            EntryKind::Symlink => 2,
        };
        out.0.try_push(ek).map_err(|_| StreamDriverError::AllocFailure)?;
        push_len16_str(&mut out.0, entry.path.as_str())?;
        out.0.try_extend_from_slice(&entry.size_bytes.to_le_bytes())
            .map_err(|_| StreamDriverError::AllocFailure)?;
        out.0.try_extend_from_slice(&entry.blake3.0)
            .map_err(|_| StreamDriverError::AllocFailure)?;
    }

    // OidcSlsaAttestation fields.
    push_len16_str(&mut out.0, hdr.attestation.oidc_issuer.as_str())?;
    push_len16_str(&mut out.0, hdr.attestation.predicate_type.as_str())?;
    push_len16_str(&mut out.0, hdr.attestation.repo.as_str())?;
    push_len16_str(&mut out.0, hdr.attestation.commit_sha.as_str())?;
    push_len16_str(&mut out.0, hdr.attestation.workflow_ref.as_str())?;
    push_len16_str(&mut out.0, hdr.attestation.target_triple.as_str())?;
    out.0.try_extend_from_slice(&hdr.attestation.subject_sha256)
        .map_err(|_| StreamDriverError::AllocFailure)?;
    out.0.try_extend_from_slice(&hdr.attestation.subject_blake3.0)
        .map_err(|_| StreamDriverError::AllocFailure)?;
    out.0.try_extend_from_slice(&hdr.attestation.slsa_predicate_digest)
        .map_err(|_| StreamDriverError::AllocFailure)?;

    // Optional stream URLs + attested payload bytes.
    push_len16_str(&mut out.0, hdr.boot_stream_url.as_str())?;
    push_len16_str(&mut out.0, hdr.header_url.as_str())?;
    push_len16_str(&mut out.0, hdr.payload_url.as_str())?;
    push_len16_str(&mut out.0, hdr.monorepo_index_url.as_str())?;
    out.0.try_extend_from_slice(&payload_len.to_le_bytes())
        .map_err(|_| StreamDriverError::AllocFailure)?;
    out.0.try_extend_from_slice(payload)
        .map_err(|_| StreamDriverError::AllocFailure)?;
    Ok(out)
}

/// Zero-copy decoder for a canonical `BZPA01` attested prebuilt envelope.
fn decode_prebuilt_envelope<'a>(
    bytes: &'a [u8],
) -> Result<(PrebuiltEnvelopeHeader, &'a [u8]), StreamDriverError> {
    if bytes.len() < 10 || bytes.get(0..6) != Some(&PREBUILT_ENVELOPE_MAGIC[..]) {
        return Err(StreamDriverError::InvalidPrebuiltEnvelope);
    }
    let malformed = StreamDriverError::InvalidPrebuiltEnvelope;
    let mut pos = PREBUILT_ENVELOPE_MAGIC.len();
    let ver = u16::from_le_bytes(take_fixed(bytes, &mut pos, malformed)?);
    if ver != PREBUILT_ENVELOPE_VERSION {
        return Err(StreamDriverError::InvalidPrebuiltEnvelope);
    }
    let stream_mode = PrebuiltStreamMode::from_u8(take_u8(bytes, &mut pos)?)?;
    let artifact_kind = match take_u8(bytes, &mut pos)? {
        0 => ArtifactKind::StandaloneAot,
        1 => ArtifactKind::SignedJitRecords,
        _ => return Err(StreamDriverError::InvalidPrebuiltEnvelope),
    };

    let m_repo = take_len16_str(bytes, &mut pos)?;
    let m_sha = take_len16_str(bytes, &mut pos)?;
    let m_wf = take_len16_str(bytes, &mut pos)?;
    let m_target = take_len16_str(bytes, &mut pos)?;
    let m_ver = take_len16_str(bytes, &mut pos)?;
    let m_pkg = take_len16_str(bytes, &mut pos)?;
    let m_bin = take_len16_str(bytes, &mut pos)?;
    let m_b3 = Blake3(take_fixed(bytes, &mut pos, malformed)?);
    let m_pred = take_fixed(bytes, &mut pos, malformed)?;

    let entry_count = usize::from(u16::from_le_bytes(take_fixed(bytes, &mut pos, malformed)?));
    let mut entries = [MinimalEntry::EMPTY; MAX_MINIMAL_ENTRIES];
    let entries = entries.get_mut(..entry_count).ok_or(malformed)?;
    for entry in entries.iter_mut() {
        let ek = match take_u8(bytes, &mut pos)? {
            0 => EntryKind::RegularFile,
            1 => EntryKind::Executable,
            2 => EntryKind::Symlink,
            _ => return Err(StreamDriverError::InvalidPrebuiltEnvelope),
        };
        let ep = take_len16_str(bytes, &mut pos)?;
        let esz = u64::from_le_bytes(take_fixed(bytes, &mut pos, malformed)?);
        let eb3 = Blake3(take_fixed(bytes, &mut pos, malformed)?);
        *entry = MinimalEntry::try_new(ep, ek, esz, eb3)
            .map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;
    }

    let manifest = AttestedBuildManifest::try_new(
        AttestedManifestInput {
            repo: m_repo,
            commit_sha: m_sha,
            workflow_ref: m_wf,
            target_triple: m_target,
            blaze_version: m_ver,
            package: m_pkg,
            bin: m_bin,
            artifact_kind,
            bundle_blake3: m_b3,
            slsa_predicate_digest: m_pred,
        },
        entries,
    )
    .map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;

    let a_iss = take_len16_str(bytes, &mut pos)?;
    let a_pred_ty = take_len16_str(bytes, &mut pos)?;
    let a_repo = take_len16_str(bytes, &mut pos)?;
    let a_sha = take_len16_str(bytes, &mut pos)?;
    let a_wf = take_len16_str(bytes, &mut pos)?;
    let a_target = take_len16_str(bytes, &mut pos)?;
    let a_sha256 = take_fixed(bytes, &mut pos, malformed)?;
    let a_b3 = Blake3(take_fixed(bytes, &mut pos, malformed)?);
    let a_pred = take_fixed(bytes, &mut pos, malformed)?;
    let attestation = OidcSlsaAttestation::try_new(OidcSlsaInput {
        oidc_issuer: a_iss,
        predicate_type: a_pred_ty,
        repo: a_repo,
        commit_sha: a_sha,
        workflow_ref: a_wf,
        target_triple: a_target,
        subject_sha256: a_sha256,
        subject_blake3: a_b3,
        slsa_predicate_digest: a_pred,
    })
    .map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;

    let boot_stream_url = copy_fixed_url(take_len16_str(bytes, &mut pos)?)?;
    let header_url = copy_fixed_url(take_len16_str(bytes, &mut pos)?)?;
    let payload_url = copy_fixed_url(take_len16_str(bytes, &mut pos)?)?;
    let monorepo_index_url = copy_fixed_url(take_len16_str(bytes, &mut pos)?)?;

    let payload_len = usize::try_from(u32::from_le_bytes(take_fixed(bytes, &mut pos, malformed)?))
        .map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;
    let payload_end = pos.checked_add(payload_len).ok_or(StreamDriverError::InvalidPrebuiltEnvelope)?;
    if payload_end != bytes.len() {
        return Err(StreamDriverError::InvalidPrebuiltEnvelope);
    }
    let payload = bytes.get(pos..payload_end).ok_or(StreamDriverError::InvalidPrebuiltEnvelope)?;

    Ok((
        PrebuiltEnvelopeHeader {
            manifest,
            attestation,
            stream_mode,
            boot_stream_url,
            header_url,
            payload_url,
            monorepo_index_url,
        },
        payload,
    ))
}

/// Evaluates attested prebuilt resolution for a `blaze run` command across live
/// `LocalCas -> IxEdgeR2 -> GitHubRelease` using [`LocalCasChunkStore`] and [`HttpStreamTransport`].
///
/// - Local workspace runs return `Ok(LivePrebuiltDecision::LocalWorkspace)` with zero warning.
/// - Remote runs drive [`PrebuiltRunResolver`] against `LocalCas -> IxEdgeR2 -> GitHubRelease`:
///   - Verified GitHub Actions SLSA v1 minimal prebuilt -> persists the verified `BZPA01` envelope
///     into `chunk_store` and returns `Ok(LivePrebuiltDecision::RunVerifiedPrebuilt { .. })`.
///   - Missing or unattested: compile from source unless attestation was required.
///   - Invalid provenance: return the refusal for the CLI to render once.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and CLI inputs at command edge (rule 75)")]
pub(crate) fn resolve_for_run<D: Driver>(
    cx: &Cx,
    fetching: &dyn Fn(),
    dir_arg: Option<&str>,
    resolved_commit_sha: Option<&str>,
    package_override: Option<&str>,
    bin_override: Option<&str>,
    policy: PrebuiltPolicy,
    offline: bool,
    refresh: bool,
    net: Option<&Net>,
    origin_override: Option<&str>,
    ix_registry_override: Option<&str>,
    transport: &mut HttpStreamTransport<'_>,
    chunk_store: Option<&mut LocalCasChunkStore<'_, D>>,
    frame: &Frame,
) -> Result<LivePrebuiltDecision, CliError> {
    let effective_origin = origin_override
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let effective_registry = effective_origin.or_else(|| {
        ix_registry_override
            .map(str::trim)
            .filter(|s| !s.is_empty())
    });

    let target_kind = match classify_run_target_with_origin(
        dir_arg,
        resolved_commit_sha,
        package_override,
        bin_override,
        host_target_triple(),
        effective_registry,
    ) {
        Ok(kind) => kind,
        Err(e) => {
            let cli = to_cli_error(&e);
            bstd::error::ignored(e, Ignore::TargetErrorTranslated);
            return Err(cli);
        }
    };

    let RunTargetKind::Remote(spec) = target_kind else {
        return Ok(LivePrebuiltDecision::LocalWorkspace);
    };

    // Allow live HTTP probing whenever online and network capability is granted (or an explicit
    // loopback origin override is configured for testing); simulated worlds without an explicit
    // loopback origin stay offline and only probe `LocalCas`.
    let allow_remote_http =
        !offline && (effective_registry.is_some() || (net.is_some() && !cx.is_simulated()));
    transport.offline = offline;

    resolve_spec_live(
        fetching,
        spec,
        policy,
        allow_remote_http,
        refresh,
        effective_origin,
        transport,
        chunk_store,
        frame,
    )
}

/// Core live `LocalCas -> IxEdgeR2 -> GitHubRelease` probe driver over any [`StreamTransport`]
/// and optional [`LocalCasChunkStore`].
#[expect(clippy::too_many_arguments, reason = "explicit sans-IO transport, store, and policy inputs (rule 75)")]
fn resolve_spec_live<D: Driver, T: StreamTransport>(
    fetching: &dyn Fn(),
    spec: PrebuiltTargetSpec,
    policy: PrebuiltPolicy,
    allow_remote_http: bool,
    refresh: bool,
    origin_override: Option<&str>,
    transport: &mut T,
    mut chunk_store: Option<&mut LocalCasChunkStore<'_, D>>,
    frame: &Frame,
) -> Result<LivePrebuiltDecision, CliError> {
    let selection = envelope_cas_key(&spec, origin_override);
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();

    let resolved = (move || -> Result<LivePrebuiltDecision, PrebuiltRunError> {
        let mut resolver = PrebuiltRunResolver::new(spec, policy);
        let mut envelope_key = None;
        let mut matched_header: Option<PrebuiltEnvelopeHeader> = None;

        for _ in 0..MAX_RESOLVE_STEPS {
            match resolver.step() {
                PrebuiltStep::NeedProbe(source) => {
                    let mut wire = with alloc = alloc { Scratch::new() };
                    let mut decoded_for_hit: Option<PrebuiltEnvelopeHeader> = None;
                    let step_after = match source {
                        PrebuiltSource::LocalCas => {
                            let hit = if let Some(store) = chunk_store.as_deref().filter(|_| !refresh) {
                                envelope_key = store.lent.pointed(ReservedTag::Drive.tag(), &selection)
                                    .map_err(PrebuiltRunError::Store)?;
                                match &envelope_key {
                                    Some(key) => store.get_envelope(key).map_err(PrebuiltRunError::Stream)?,
                                    None => None,
                                }
                            } else {
                                None
                            };
                            if let Some((hdr, payload)) = hit {
                                decoded_for_hit = Some(hdr);
                                resolver.on_fetch_outcome(
                                    source,
                                    FetchOutcome::Attested {
                                        manifest: &hdr.manifest,
                                        attestation: &hdr.attestation,
                                        payload_bytes: payload,
                                    },
                                )
                            } else {
                                resolver.on_fetch_outcome(source, FetchOutcome::NotFound)
                            }
                        }
                        PrebuiltSource::IxEdgeR2 | PrebuiltSource::GitHubRelease => {
                            if !allow_remote_http {
                                resolver.on_fetch_outcome(source, FetchOutcome::NotFound)
                            } else {
                                fetching();
                                let url_res = match source {
                                    PrebuiltSource::IxEdgeR2 => format_ix_attestation_url(&spec),
                                    PrebuiltSource::GitHubRelease => {
                                        format_github_attestation_url(&spec, origin_override)
                                    }
                                    PrebuiltSource::LocalCas => Err(StreamDriverError::InvalidPeerUrl),
                                };
                                match url_res {
                                    Err(_) => resolver.on_fetch_outcome(
                                        source,
                                        FetchOutcome::TransportError(ProbeTransportError::Io),
                                    ),
                                    Ok(url) => match transport.fetch_bytes(
                                        url.as_str(),
                                        MAX_PREBUILT_ENVELOPE_BYTES,
                                        &mut wire,
                                        alloc,
                                    ) {
                                        Ok(()) => match decode_prebuilt_envelope(wire.as_slice()) {
                                            Ok((hdr, payload)) => {
                                                decoded_for_hit = Some(hdr);
                                                resolver.on_fetch_outcome(
                                                    source,
                                                    FetchOutcome::Attested {
                                                        manifest: &hdr.manifest,
                                                        attestation: &hdr.attestation,
                                                        payload_bytes: payload,
                                                    },
                                                )
                                            }
                                            Err(error) if wire.as_slice().starts_with(&PREBUILT_ENVELOPE_MAGIC) => {
                                                return Err(PrebuiltRunError::Stream(error));
                                            }
                                            Err(_) => {
                                                let reason = if source == PrebuiltSource::GitHubRelease {
                                                    UnattestedReason::ManualReleaseUpload
                                                } else {
                                                    UnattestedReason::MissingAttestationBundle
                                                };
                                                resolver.on_fetch_outcome(
                                                    source,
                                                    FetchOutcome::Unattested { reason },
                                                )
                                            }
                                        },
                                        Err(StreamDriverError::HttpStatus { status: 404 | 410 }) => {
                                            resolver.on_fetch_outcome(source, FetchOutcome::NotFound)
                                        }
                                        Err(StreamDriverError::TransportTimedOut) => resolver
                                            .on_fetch_outcome(
                                                source,
                                                FetchOutcome::TransportError(
                                                    ProbeTransportError::Timeout,
                                                ),
                                            ),
                                        Err(StreamDriverError::HttpStatus { status }) => resolver
                                            .on_fetch_outcome(
                                                source,
                                                FetchOutcome::TransportError(
                                                    ProbeTransportError::HttpStatus(status),
                                                ),
                                            ),
                                        Err(_) => resolver.on_fetch_outcome(
                                            source,
                                            FetchOutcome::TransportError(ProbeTransportError::Io),
                                        ),
                                    },
                                }
                            }
                        }
                    };
                    if matches!(step_after, PrebuiltStep::ReadyPrebuilt { .. }) {
                        matched_header = decoded_for_hit;
                        // The resolver has verified this exact wire payload. Publish
                        // before releasing the probe buffer, without a second copy.
                        if source != PrebuiltSource::LocalCas {
                            let key = CasKey(blaze_ids::ContentId::of("blaze-cli bzpa01 wire v1", wire.as_slice()));
                            if let Some(store) = chunk_store.as_deref_mut() {
                                let tag = ReservedTag::Drive.tag();
                                store.lent.put(&key, CasNamespace::LOCAL, tag, wire.as_slice())
                                    .map_err(PrebuiltRunError::Store)?;
                                store.lent.point(tag, &selection, &key).map_err(PrebuiltRunError::Store)?;
                            }
                            envelope_key = Some(key);
                        }
                    }
                }
                PrebuiltStep::ReadyPrebuilt { source, artifact } => {
                    let Some(hdr) = matched_header else {
                        return Err(PrebuiltRunError::Resolve(PrebuiltResolveError::ProtocolViolation));
                    };
                    let plan = VerifiedStreamPlan {
                        stream_mode: hdr.stream_mode,
                        boot_stream_url: hdr.boot_stream_url,
                        header_url: hdr.header_url,
                        payload_url: hdr.payload_url,
                        monorepo_index_url: hdr.monorepo_index_url,
                        cas_envelope_key: envelope_key.ok_or_else(|| PrebuiltRunError::Resolve(PrebuiltResolveError::ProtocolViolation))?,
                    };
                    return Ok(LivePrebuiltDecision::RunVerifiedPrebuilt { source, artifact, plan });
                }
                PrebuiltStep::UseLocalJitCompile { .. } => {
                    return Ok(LivePrebuiltDecision::CompileFromSource);
                }
                PrebuiltStep::Failed(resolve_err) => {
                    return Err(PrebuiltRunError::Resolve(resolve_err));
                }
            }
        }
        Err(PrebuiltRunError::Resolve(PrebuiltResolveError::ProtocolViolation))
    })();

    match resolved {
        Ok(decision) => Ok(decision),
        Err(PrebuiltRunError::Store(why)) => Err(CliError::Store(
            crate::store::StoreFailure::Place(crate::store::PlaceError::Lent(why)),
        )),
        Err(why) => Err(to_cli_error(&why)),
    }
}

// ---------------------------------------------------------------------------
// Streaming Execution (`BZST01`), Monorepo Index (`BZMI01`), & P2P Swarming
// ---------------------------------------------------------------------------

/// Environment variable listing comma-separated P2P chunk swarm peer base URLs.
pub(crate) const BLAZE_PEERS_VAR: &str = "BLAZE_PEERS";

/// Magic bytes for canonical `monorepo-index.bzmi` wire files.
pub(crate) const MONOREPO_INDEX_MAGIC: [u8; 6] = *b"BZMI01";

/// Wire version of `monorepo-index.bzmi`.
pub(crate) const MONOREPO_INDEX_VERSION: u16 = 1;

/// Fixed prefix size of `BZMI01` (`magic[6] + version[2] + count[4] + reserved[4]`).
const BZMI_HEADER_BYTES: usize = 16;

/// Trailing domain-separated BLAKE3 digest length on `BZMI01` files.
const BZMI_TRAILER_BYTES: usize = 32;

/// Domain separation prefix for `BZMI01` BLAKE3 integrity trailers.
const BZMI_TRAILER_DOMAIN: &[u8] = b"blaze-bzmi01-v1\0";

/// Domain prefix for local `~/.blaze/store` content-addressed `BZST01` chunks.
const STREAM_CHUNK_CAS_DOMAIN: &str = "blaze-cli bzst01 chunk v1";

/// Domain prefix for deterministic build-time stream bundle attestation digests.
const STREAM_BUNDLE_ATTEST_DOMAIN: &[u8] = b"blaze-bzst01-build-attest-v1\0";

/// Maximum `BZST01` header wire size accepted over transport (8 MiB, Rule 18).
const MAX_STREAM_HEADER_BYTES: u64 = 8 * 1024 * 1024;

/// Maximum configured P2P swarm peers parsed from CLI + `BLAZE_PEERS` (Rule 18).
const MAX_CONFIGURED_PEERS: usize = 64;

/// Maximum `pump_until_launch` loop iterations before refusing a non-converging stream (Rule 18).
const MAX_LAUNCH_PUMP_STEPS: usize = 8192;

#[cfg(feature = "fetch")]
const STREAM_HTTP_USER_AGENT: &str = "blaze-stream-exec/1";

#[cfg(feature = "fetch")]
const STREAM_HTTP_TIMEOUT: Duration = Duration::from_secs(30);

#[cfg(feature = "fetch")]
const STREAM_HTTP_WAIT_SLACK: Duration = Duration::from_secs(5);

/// Typed error produced by the `BZST01` streaming execution & P2P swarm driver (zero `core::fmt`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum StreamDriverError {
    InsecureRegistry,
    Stream(StreamExecError),
    InvalidPrebuiltEnvelope,
    InvalidStoreBundle,
    InvalidMonorepoIndex,
    MonorepoIndexDigestMismatch,
    HeaderDigestMismatch,
    StreamIdentityMismatch,
    DescriptorAllocation(blaze_own::AllocFailure),
    InvalidPeerUrl,
    OfflineMiss,
    #[cfg(not(feature = "fetch"))]
    TransportUnavailable,
    TransportFailed,
    TransportTimedOut,
    HttpStatus { status: u16 },
    ChunkStoreFailed,
    BundleIoFailed,
    BundleEmptyArtifact,
    LaunchFailed,
    PumpStalled,
    AllocFailure,
}

impl Show for StreamDriverError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            StreamDriverError::InsecureRegistry => {
                out.str("prebuilt registries require HTTPS except on loopback");
            }
            StreamDriverError::Stream(ref err) => {
                out.str("streaming exec refused: ").show(err);
            }
            StreamDriverError::InvalidPrebuiltEnvelope => {
                out.str("BZPA01 prebuilt attestation envelope is malformed or truncated");
            }
            StreamDriverError::InvalidStoreBundle => {
                out.str("BZEX01 startup directory, segment, or executable layout failed verification");
            }
            StreamDriverError::InvalidMonorepoIndex => {
                out.str("monorepo-index.bzmi is malformed or truncated");
            }
            StreamDriverError::MonorepoIndexDigestMismatch => {
                out.str("SECURITY REFUSAL: monorepo-index.bzmi failed BLAKE3 integrity trailer check");
            }
            StreamDriverError::HeaderDigestMismatch => {
                out.str("SECURITY REFUSAL: stream bytes do not match the verified BLAKE3 digest");
            }
            StreamDriverError::StreamIdentityMismatch => {
                out.str("SECURITY REFUSAL: BZST01 package, binary or target differs from the attested manifest");
            }
            StreamDriverError::DescriptorAllocation(why) => {
                out.str("failed to allocate stream descriptor for ").str(why.what());
            }
            StreamDriverError::InvalidPeerUrl => {
                out.str("invalid P2P swarm peer URL (expected http(s)://... without whitespace)");
            }
            StreamDriverError::OfflineMiss => {
                out.str("offline run requires a prebuilt segment or descriptor missing from the local cache");
            }
            #[cfg(not(feature = "fetch"))]
            StreamDriverError::TransportUnavailable => {
                out.str("streaming HTTP transport unavailable (blaze built without `fetch` feature)");
            }
            StreamDriverError::TransportFailed => {
                out.str("streaming HTTP Range-GET / peer fetch failed");
            }
            StreamDriverError::TransportTimedOut => {
                out.str("streaming HTTP Range-GET / peer fetch timed out");
            }
            StreamDriverError::HttpStatus { status } => {
                out.str("streaming HTTP fetch refused with status ").int(status);
            }
            StreamDriverError::ChunkStoreFailed => {
                out.str("local ~/")
                    .str(blaze_paths::home::ROOT)
                    .str("/")
                    .str(blaze_paths::home::STORE)
                    .str(" chunk cache read/write failed");
            }
            StreamDriverError::BundleIoFailed => {
                out.str("failed to read built artifact or publish BZST01 stream bundle directory");
            }
            StreamDriverError::BundleEmptyArtifact => {
                out.str("cannot emit BZST01 stream bundle from empty built artifact");
            }
            StreamDriverError::LaunchFailed => {
                out.str("failed to materialize or launch verified prebuilt executable");
            }
            StreamDriverError::PumpStalled => {
                out.str("streaming startup pump exceeded bounded step limit without completing StartupSpine");
            }
            StreamDriverError::AllocFailure => {
                out.str("streaming execution driver allocation failed");
            }
        }
    }
}

/// Converts [`StreamDriverError`] into [`CliError::Prebuilt`] via `blaze_text` (zero `core::fmt`).
pub(crate) fn stream_error_to_cli(err: &StreamDriverError) -> CliError {
    let mut msg = FixedString::<256>::new();
    let _ = msg.show(err);
    CliError::Prebuilt(msg)
}

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    let mut i = 0usize;
    while i < 32 {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    diff == 0
}

/// Encodes a [`MonorepoIndex`] into canonical, BLAKE3-authenticated `BZMI01` wire bytes.
fn encode_monorepo_index<'a>(
    index: &MonorepoIndex<'_>,
) -> Result<Guarded<'a, CapVec<u8>>, StreamDriverError> using alloc: Alloc<'a> {
    let entries = index.entries();
    let count = u32::try_from(entries.len()).map_err(|_| StreamDriverError::InvalidMonorepoIndex)?;
    let mut out = guard(
        CapVec::try_with_capacity(BZMI_HEADER_BYTES + BZMI_TRAILER_BYTES)
            .map_err(|_| StreamDriverError::AllocFailure)?,
        alloc,
    );
    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(BZMI_TRAILER_DOMAIN);

    let push_h = |dst: &mut CapVec<u8>,
                  h: &mut blaze_ids::b3::Hasher,
                  bytes: &[u8]|
     -> Result<(), StreamDriverError> {
        h.update(bytes);
        with alloc = alloc {
            dst.try_extend_from_slice(bytes).map_err(|_| StreamDriverError::AllocFailure)
        }
    };

    push_h(&mut out.0, &mut hasher, &MONOREPO_INDEX_MAGIC)?;
    push_h(&mut out.0, &mut hasher, &MONOREPO_INDEX_VERSION.to_le_bytes())?;
    push_h(&mut out.0, &mut hasher, &count.to_le_bytes())?;
    push_h(&mut out.0, &mut hasher, &0u32.to_le_bytes())?;

    for entry in entries {
        let pkg = entry.key.package.as_str().as_bytes();
        let bin = entry.key.bin.as_str().as_bytes();
        let target = entry.key.target.as_str().as_bytes();
        let url = entry.binary.header_url.as_str().as_bytes();
        let pkg_len = u16::try_from(pkg.len()).map_err(|_| StreamDriverError::InvalidMonorepoIndex)?;
        let bin_len = u16::try_from(bin.len()).map_err(|_| StreamDriverError::InvalidMonorepoIndex)?;
        let target_len =
            u16::try_from(target.len()).map_err(|_| StreamDriverError::InvalidMonorepoIndex)?;
        let url_len = u16::try_from(url.len()).map_err(|_| StreamDriverError::InvalidMonorepoIndex)?;

        push_h(&mut out.0, &mut hasher, &pkg_len.to_le_bytes())?;
        push_h(&mut out.0, &mut hasher, &bin_len.to_le_bytes())?;
        push_h(&mut out.0, &mut hasher, &target_len.to_le_bytes())?;
        push_h(&mut out.0, &mut hasher, &url_len.to_le_bytes())?;
        push_h(&mut out.0, &mut hasher, &entry.binary.header_digest)?;
        push_h(&mut out.0, &mut hasher, &entry.binary.total_bytes.to_le_bytes())?;
        push_h(&mut out.0, &mut hasher, &entry.binary.startup_bytes.to_le_bytes())?;
        push_h(&mut out.0, &mut hasher, pkg)?;
        push_h(&mut out.0, &mut hasher, bin)?;
        push_h(&mut out.0, &mut hasher, target)?;
        push_h(&mut out.0, &mut hasher, url)?;
    }

    let trailer = hasher.finalize();
    out.0.try_extend_from_slice(&trailer)
        .map_err(|_| StreamDriverError::AllocFailure)?;
    Ok(out)
}

/// Rule-74 verify-once decoder for `BZMI01` `monorepo-index.bzmi` wire bytes.
fn decode_monorepo_index<'id, A: Allocator>(
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<MonorepoIndex<'id>, StreamDriverError> {
    if bytes.len() < BZMI_HEADER_BYTES + BZMI_TRAILER_BYTES {
        return Err(StreamDriverError::InvalidMonorepoIndex);
    }
    let body_end = bytes.len() - BZMI_TRAILER_BYTES;
    let body = bytes.get(..body_end).ok_or(StreamDriverError::InvalidMonorepoIndex)?;
    let trailer_slice = bytes.get(body_end..).ok_or(StreamDriverError::InvalidMonorepoIndex)?;
    let mut wire_trailer = [0u8; 32];
    wire_trailer.copy_from_slice(trailer_slice);

    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(BZMI_TRAILER_DOMAIN);
    hasher.update(body);
    let expected_trailer = hasher.finalize();
    if !ct_eq_32(&expected_trailer, &wire_trailer) {
        return Err(StreamDriverError::MonorepoIndexDigestMismatch);
    }

    if body.get(0..6) != Some(&MONOREPO_INDEX_MAGIC[..]) {
        return Err(StreamDriverError::InvalidMonorepoIndex);
    }
    let malformed = StreamDriverError::InvalidMonorepoIndex;
    let mut pos = MONOREPO_INDEX_MAGIC.len();
    let ver = u16::from_le_bytes(take_fixed(body, &mut pos, malformed)?);
    if ver != MONOREPO_INDEX_VERSION {
        return Err(StreamDriverError::InvalidMonorepoIndex);
    }
    let count = usize::try_from(u32::from_le_bytes(take_fixed(body, &mut pos, malformed)?))
        .map_err(|_| malformed)?;
    let reserved = u32::from_le_bytes(take_fixed(body, &mut pos, malformed)?);
    if reserved != 0 || count > MAX_MONOREPO_BINARIES {
        return Err(StreamDriverError::InvalidMonorepoIndex);
    }

    let mut index = LinearGuard::new(MonorepoIndex::new(), move |m| m.free(alloc));
    for _ in 0..count {
        let pkg_len = usize::from(u16::from_le_bytes(take_fixed(body, &mut pos, malformed)?));
        let bin_len = usize::from(u16::from_le_bytes(take_fixed(body, &mut pos, malformed)?));
        let target_len = usize::from(u16::from_le_bytes(take_fixed(body, &mut pos, malformed)?));
        let url_len = usize::from(u16::from_le_bytes(take_fixed(body, &mut pos, malformed)?));
        if pkg_len > MAX_IDENT_BYTES
            || bin_len > MAX_IDENT_BYTES
            || target_len > MAX_IDENT_BYTES
            || url_len > MAX_URL_BYTES
        {
            return Err(StreamDriverError::InvalidMonorepoIndex);
        }
        let header_digest = take_fixed(body, &mut pos, malformed)?;
        let total_bytes = u64::from_le_bytes(take_fixed(body, &mut pos, malformed)?);
        let startup_bytes = u64::from_le_bytes(take_fixed(body, &mut pos, malformed)?);

        let take_str = |cursor: &mut usize, len: usize| -> Result<&str, StreamDriverError> {
            let end = cursor.checked_add(len).ok_or(StreamDriverError::InvalidMonorepoIndex)?;
            let raw = body.get(*cursor..end).ok_or(StreamDriverError::InvalidMonorepoIndex)?;
            *cursor = end;
            core::str::from_utf8(raw).map_err(|_| StreamDriverError::InvalidMonorepoIndex)
        };
        let pkg = take_str(&mut pos, pkg_len)?;
        let bin = take_str(&mut pos, bin_len)?;
        let target = take_str(&mut pos, target_len)?;
        let url = take_str(&mut pos, url_len)?;

        let bin_ref = StreamBinaryRef::try_new(url, header_digest, total_bytes, startup_bytes)
            .map_err(StreamDriverError::Stream)?;
        index
            .register(pkg, bin, target, bin_ref, alloc)
            .map_err(StreamDriverError::Stream)?;
    }

    if pos != body.len() {
        return Err(StreamDriverError::InvalidMonorepoIndex);
    }
    Ok(LinearGuard::dismiss(index))
}

/// Validated P2P swarm peer parsed from `--peer <URL>` or `BLAZE_PEERS`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct ConfiguredSwarmPeer {
    pub(crate) id: PeerId,
    pub(crate) is_lan: bool,
    pub(crate) endpoint: FixedString<MAX_URL_BYTES>,
    pub(crate) initial_stats: PeerStats,
}

/// Classifies whether `url` points at a private LAN / loopback IP using [`blaze_fetch::peer::is_lan_ip`]
/// (Rule 30: one LAN/SSRF classifier across `blaze-fetch` and `blaze-cli`).
fn is_lan_peer_url(url: &str) -> bool {
    let after_scheme = if let Some(rest) = url.strip_prefix("http://") {
        rest
    } else if let Some(rest) = url.strip_prefix("https://") {
        rest
    } else if let Some(rest) = url.strip_prefix("lan://") {
        rest
    } else {
        return false;
    };
    let authority = after_scheme.split('/').next().unwrap_or("");
    let host = if let Some(rest) = authority.strip_prefix('[') {
        rest.split(']').next().unwrap_or("")
    } else {
        authority.split(':').next().unwrap_or("")
    };
    if host.eq_ignore_ascii_case("localhost") {
        return true;
    }
    host.parse::<core::net::IpAddr>().is_ok_and(is_lan_ip)
}

/// Parses `--peer <URL>` CLI flags and optional comma-separated `BLAZE_PEERS` env entries into
/// validated [`ConfiguredSwarmPeer`] records.
pub(crate) fn collect_configured_peers<'a>(
    cli_peers: &[&str],
    env_peers: Option<&str>,
) -> Result<Scratch<'a, ConfiguredSwarmPeer>, StreamDriverError> using alloc: Alloc<'a> {
    let mut out = Scratch::new();
    let mut next_id = 1u32;

    let mut push_one = |raw: &str| -> Result<(), StreamDriverError> {
        let trimmed = raw.trim().trim_end_matches('/');
        if trimmed.is_empty() {
            return Ok(());
        }
        if out.len() >= MAX_CONFIGURED_PEERS || trimmed.len() > MAX_URL_BYTES {
            return Err(StreamDriverError::InvalidPeerUrl);
        }
        if !(trimmed.starts_with("http://")
            || trimmed.starts_with("https://")
            || trimmed.starts_with("lan://"))
        {
            return Err(StreamDriverError::InvalidPeerUrl);
        }
        for &b in trimmed.as_bytes() {
            if b <= 0x20 || b >= 0x7f {
                return Err(StreamDriverError::InvalidPeerUrl);
            }
        }
        let mut endpoint = FixedString::<MAX_URL_BYTES>::new();
        if endpoint.try_push_str(trimmed).is_err() {
            return Err(StreamDriverError::InvalidPeerUrl);
        }
        let is_lan = is_lan_peer_url(trimmed);
        let initial_stats = if is_lan {
            PeerStats::default_lan_peer()
        } else {
            PeerStats::default_wan_peer()
        };
        let id = PeerId(next_id);
        next_id = next_id.saturating_add(1);
        with alloc = alloc { out.try_push(ConfiguredSwarmPeer { id, is_lan, endpoint, initial_stats }) }
            .map_err(|_| StreamDriverError::AllocFailure)
    };

    for &p in cli_peers {
        push_one(p)?;
    }
    if let Some(raw_env) = env_peers {
        for part in raw_env.split(',') {
            push_one(part)?;
        }
    }
    Ok(out)
}

/// Formats a content-addressed peer chunk URL `<peer_base>/v1/chunk/<64-hex-blake3>`.
#[cfg(feature = "fetch")]
fn format_peer_chunk_url(
    peer_base: &str,
    digest: &[u8; 32],
) -> Result<FixedString<MAX_URL_BYTES>, StreamDriverError> {
    let mut hex_buf = [0u8; 64];
    let hex = blaze_hex::encode_array_str::<32, 64>(digest, &mut hex_buf);
    let mut out = FixedString::<MAX_URL_BYTES>::new();
    let _ = out.str(peer_base.trim_end_matches('/')).str("/v1/chunk/").str(hex);
    if out.is_refused() {
        return Err(StreamDriverError::InvalidPeerUrl);
    }
    Ok(out)
}

/// Formats the speed-of-light single-flight `BZBT01` framed boot stream URL:
/// `<base_url>/v1/stream/<owner>/<repo>/<bin>-<target>.bzst01.boot`.
#[cfg(test)]
fn format_boot_stream_url(
    base_url: &str,
    repo: &str,
    bin: &str,
    target: &str,
) -> Result<FixedString<MAX_URL_BYTES>, StreamDriverError> {
    let base = base_url.trim().trim_end_matches('/');
    if base.is_empty() || repo.is_empty() || bin.is_empty() || target.is_empty() {
        return Err(StreamDriverError::InvalidPeerUrl);
    }
    if repo.contains("..") || bin.contains("..") || target.contains("..") {
        return Err(StreamDriverError::InvalidPeerUrl);
    }
    let mut out = FixedString::<MAX_URL_BYTES>::new();
    let _ = out
        .str(base)
        .str("/v1/stream/")
        .str(repo.trim_matches('/'))
        .str("/")
        .str(bin)
        .str("-")
        .str(target)
        .str(".bzst01.boot");
    if out.is_refused() {
        return Err(StreamDriverError::InvalidPeerUrl);
    }
    Ok(out)
}

/// Sans-IO network transport boundary for `BZST01` headers, `Range`-GET payloads, and P2P chunks
/// (Rule 14).
pub(crate) trait StreamTransport {
    /// Fetches a full bounded object (`BZMI01` monorepo index or `BZST01` header) into `out_buf`.
    fn fetch_bytes(
        &mut self,
        url: &str,
        max_bytes: u64,
        out_buf: &mut CapVec<u8>,
        alloc: Alloc<'_>,
    ) -> Result<(), StreamDriverError>;

    /// Fetches one chunk from `source` (`OriginCdn` via HTTP `Range`, or `LanPeer`/`WanPeer` via
    /// content-addressed `/v1/chunk/<blake3>`) into `out_buf`, returning elapsed microseconds for
    /// live integer EWMA speed ranking.
    fn fetch_chunk_timed(
        &mut self,
        source: ChunkSource,
        url: &str,
        range: ByteRange,
        chunk_digest: &[u8; 32],
        out_buf: &mut CapVec<u8>,
        alloc: Alloc<'_>,
    ) -> Result<u64, StreamDriverError>;

    /// Proactively cancels an in-flight losing or stalled chunk transfer on `source`.
    fn cancel_transfer(&mut self, _source: ChunkSource, _chunk_id: u32) {}
}

/// Real HTTP Range-GET + P2P chunk transport adapter backed by `blaze-http` and `bstd::clock::Clock`.
pub(crate) struct HttpStreamTransport<'c> {
    clock: &'c Clock,
    offline: bool,
    alloc: blaze_own::Alloc<'static>,
    #[cfg(feature = "fetch")]
    shared: blaze_own::SharedAlloc<'static>,
    #[cfg(feature = "fetch")]
    http_handle: Option<blaze_http::driver::Handle>,
    #[cfg(feature = "fetch")]
    https_handle: Option<blaze_http::driver::Handle>,
    #[cfg(feature = "fetch")]
    next_key: u64,
    #[cfg(feature = "fetch")]
    range_race: range_race::RaceDriverCache,
}

impl<'c> HttpStreamTransport<'c> {
    pub(crate) fn new(clock: &'c Clock, heap: &'static blaze_own::Heap) -> HttpStreamTransport<'c> {
        HttpStreamTransport {
            clock,
            offline: false,
            alloc: heap.alloc(),
            #[cfg(feature = "fetch")]
            shared: heap.shared(),
            #[cfg(feature = "fetch")]
            http_handle: None,
            #[cfg(feature = "fetch")]
            https_handle: None,
            #[cfg(feature = "fetch")]
            next_key: 1,
            #[cfg(feature = "fetch")]
            range_race: range_race::RaceDriverCache::new(),
        }
    }

    #[cfg(feature = "fetch")]
    fn ensure_handle(&mut self, https: bool) -> Result<&blaze_http::driver::Handle, StreamDriverError> {
        if self.offline {
            return Err(StreamDriverError::OfflineMiss);
        }
        let slot = if https { &mut self.https_handle } else { &mut self.http_handle };
        if slot.is_none() {
            let tls = if https {
                let places = blaze_http::roots::Places { cert_file: None, cert_dir: None };
                blaze_http::roots::system(places, self.alloc)
                    .map_err(|_| StreamDriverError::TransportFailed)?
            } else {
                blaze_http::roots::with_roots(blaze_http::roots::empty_roots())
                    .map_err(|_| StreamDriverError::TransportFailed)?
            };
            let config = blaze_http::Config::new(blaze_http::ConfigOpts {
                tls,
                user_agent: STREAM_HTTP_USER_AGENT,
                timeout: STREAM_HTTP_TIMEOUT,
                alloc: self.shared,
            });
            let handle = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 8)
                .map_err(|_| StreamDriverError::TransportFailed)?;
            *slot = Some(handle);
        }
        slot.as_ref().ok_or(StreamDriverError::TransportFailed)
    }
}

impl StreamTransport for HttpStreamTransport<'_> {
    fn fetch_bytes(
        &mut self,
        url: &str,
        max_bytes: u64,
        out_buf: &mut CapVec<u8>,
        alloc: Alloc<'_>,
    ) -> Result<(), StreamDriverError> {
        #[cfg(feature = "fetch")]
        {
            use blaze_http::driver::Fetched;
            use blaze_http::{Method, Request, mailbox};

            let shared = self.shared;
            let key = self.next_key;
            self.next_key = self.next_key.wrapping_add(1);
            let https_only = url.starts_with("https://");
            let handle = self.ensure_handle(https_only)?;
            let request = Request {
                method: Method::Get,
                url: blaze_own::String::from_str_in(url, shared),
                range: None,
                headers: blaze_own::Vec::new_in(shared),
                body: blaze_own::Vec::new_in(shared),
                gzip: false,
                most: max_bytes,
                https_only,
            };
            let (tx, rx) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
            handle.fetch(request, STREAM_HTTP_TIMEOUT, key, &tx);
            drop(tx);
            let wait = STREAM_HTTP_TIMEOUT.saturating_add(STREAM_HTTP_WAIT_SLACK);
            match mailbox::answer("BZST01 stream header GET", &rx, wait) {
                Ok(Some((got_key, fetched))) if got_key == key => match fetched {
                    Fetched::Answered { status: 200, body, .. } => {
                        with alloc = alloc { out_buf.try_extend_from_slice(body.as_slice()) }
                            .map_err(|_| StreamDriverError::AllocFailure)?;
                        Ok(())
                    }
                    Fetched::Answered { status, .. } => Err(StreamDriverError::HttpStatus { status }),
                    Fetched::TimedOut => Err(StreamDriverError::TransportTimedOut),
                    Fetched::Failed(_) => Err(StreamDriverError::TransportFailed),
                },
                Ok(_) => Err(StreamDriverError::TransportFailed),
                Err(_) => Err(StreamDriverError::TransportTimedOut),
            }
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (url, max_bytes, out_buf, alloc, self.clock);
            Err(StreamDriverError::TransportUnavailable)
        }
    }

    fn fetch_chunk_timed(
        &mut self,
        source: ChunkSource,
        url: &str,
        range: ByteRange,
        chunk_digest: &[u8; 32],
        out_buf: &mut CapVec<u8>,
        alloc: Alloc<'_>,
    ) -> Result<u64, StreamDriverError> {
        #[cfg(feature = "fetch")]
        {
            use blaze_http::driver::Fetched;
            use blaze_http::{Method, Range, Request, mailbox};

            let t0 = self.clock.now();
            let shared = self.shared;
            let key = self.next_key;
            self.next_key = self.next_key.wrapping_add(1);

            let (req_url, req_range) = match source {
                ChunkSource::OriginCdn => {
                    let delta = range.len.checked_sub(1).ok_or(StreamDriverError::TransportFailed)?;
                    let last = range
                        .offset
                        .checked_add(delta)
                        .ok_or(StreamDriverError::TransportFailed)?;
                    let mut owned = FixedString::<MAX_URL_BYTES>::new();
                    if owned.try_push_str(url).is_err() {
                        return Err(StreamDriverError::InvalidPeerUrl);
                    }
                    (owned, Some(Range { first: range.offset, last: Some(last) }))
                }
                ChunkSource::LanPeer(_) | ChunkSource::WanPeer(_) => {
                    let peer_url = format_peer_chunk_url(url, chunk_digest)?;
                    (peer_url, None)
                }
            };

            let https_only = req_url.as_str().starts_with("https://");
            let handle = self.ensure_handle(https_only)?;
            let request = Request {
                method: Method::Get,
                url: blaze_own::String::from_str_in(req_url.as_str(), shared),
                range: req_range,
                headers: blaze_own::Vec::new_in(shared),
                body: blaze_own::Vec::new_in(shared),
                gzip: false,
                most: range.len,
                https_only,
            };
            let (tx, rx) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
            handle.fetch(request, STREAM_HTTP_TIMEOUT, key, &tx);
            drop(tx);
            let wait = STREAM_HTTP_TIMEOUT.saturating_add(STREAM_HTTP_WAIT_SLACK);
            let expected_status = if req_range.is_some() { 206 } else { 200 };
            match mailbox::answer("BZST01 stream chunk Range-GET", &rx, wait) {
                Ok(Some((got_key, fetched))) if got_key == key => match fetched {
                    Fetched::Answered { status, body, .. } if status == expected_status => {
                        with alloc = alloc { out_buf.try_extend_from_slice(body.as_slice()) }
                            .map_err(|_| StreamDriverError::AllocFailure)?;
                        let elapsed_us = u64::try_from(
                            self.clock.now().since(t0).unwrap_or_default().as_micros(),
                        )
                        .unwrap_or(1)
                        .max(1);
                        Ok(elapsed_us)
                    }
                    Fetched::Answered { status, .. } => Err(StreamDriverError::HttpStatus { status }),
                    Fetched::TimedOut => Err(StreamDriverError::TransportTimedOut),
                    Fetched::Failed(_) => Err(StreamDriverError::TransportFailed),
                },
                Ok(_) => Err(StreamDriverError::TransportFailed),
                Err(_) => Err(StreamDriverError::TransportTimedOut),
            }
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (source, url, range, chunk_digest, out_buf, alloc, self.clock);
            Err(StreamDriverError::TransportUnavailable)
        }
    }
}

/// Content-addressed local chunk cache & LAN seeder registry abstracting `~/.blaze/store`.
pub(crate) trait StreamChunkStore {
    /// Returns `true` if the verified 64 KiB chunk with BLAKE3 `digest` is already cached locally.
    fn has_chunk(&self, digest: &[u8; 32]) -> bool;

    /// Appends the verified chunk bytes for `digest` into `out_buf`; returns `Ok(true)` on hit.
    fn get_chunk(
        &self,
        digest: &[u8; 32],
        out_buf: &mut CapVec<u8>,
        alloc: Alloc<'_>,
    ) -> Result<bool, StreamDriverError>;

    /// Persists a newly BLAKE3+Merkle-verified chunk under `digest`.
    fn put_chunk(&mut self, digest: &[u8; 32], bytes: &[u8]) -> Result<(), StreamDriverError>;

    /// Registers a newly verified chunk for immediate P2P LAN/swarm seeding (Rule 100).
    fn advertise_local_chunk(&mut self, digest: &[u8; 32], chunk_id: u32);
}

/// `~/.blaze/store` adapter backing [`StreamChunkStore`] over [`Lent`].
pub(crate) struct LocalCasChunkStore<'l, D: Driver> {
    lent: &'l Lent<D, StoreAlloc>,
    advertised_count: u64,
}

impl<'l, D: Driver> LocalCasChunkStore<'l, D> {
    #[inline]
    pub(crate) const fn new(lent: &'l Lent<D, StoreAlloc>) -> LocalCasChunkStore<'l, D> {
        LocalCasChunkStore { lent, advertised_count: 0 }
    }

    #[inline]
    fn chunk_cas_key(digest: &[u8; 32]) -> CasKey {
        CasKey(blaze_ids::ContentId::of(STREAM_CHUNK_CAS_DOMAIN, digest))
    }

    /// Decode in the store mapping. Only absence is a cache miss.
    fn get_envelope(
        &self,
        cas_key: &CasKey,
    ) -> Result<Option<(PrebuiltEnvelopeHeader, &[u8])>, StreamDriverError> {
        match self.lent.get(cas_key) {
            Ok(Some(held)) => decode_prebuilt_envelope(held.bytes).map(Some),
            Ok(None) => Ok(None),
            Err(why) => {
                bstd::error::ignored(why, Ignore::ChunkStoreErrorTranslated);
                Err(StreamDriverError::ChunkStoreFailed)
            }
        }
    }

}

#[derive(Clone, Copy)]
enum Ignore {
    ChunkStoreErrorTranslated,
    TargetErrorTranslated,
    #[cfg(target_os = "macos")]
    UnlinkFailureWins,
    ChildStatusWins,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::ChunkStoreErrorTranslated => "chunk-store-error-translated: local CAS store error is translated to StreamDriverError::ChunkStoreFailed or a cache miss so the streaming machine fetches from origin",
            Ignore::TargetErrorTranslated => "target-error-translated: the CLI diagnostic carries the remote target refusal",
            #[cfg(target_os = "macos")]
            Ignore::UnlinkFailureWins => "unlink-failure-wins: report the executable left on disk even when launch also failed",
            Ignore::ChildStatusWins => "child-status-wins: a prefetch or diagnostic failure cannot replace the launched program's exit status",
        }
    }
}

impl<D: Driver> StreamChunkStore for LocalCasChunkStore<'_, D> {
    fn has_chunk(&self, digest: &[u8; 32]) -> bool {
        let key = Self::chunk_cas_key(digest);
        match self.lent.tag_of(&key) {
            Ok(opt) => opt.is_some(),
            Err(why) => {
                bstd::error::ignored(why, Ignore::ChunkStoreErrorTranslated);
                false
            }
        }
    }

    fn get_chunk(
        &self,
        digest: &[u8; 32],
        out_buf: &mut CapVec<u8>,
        alloc: Alloc<'_>,
    ) -> Result<bool, StreamDriverError> {
        let key = Self::chunk_cas_key(digest);
        match self.lent.get(&key) {
            Ok(Some(held)) => {
                let start = out_buf.len();
                with alloc = alloc { out_buf.try_extend_from_slice(held.bytes) }
                    .map_err(|_| StreamDriverError::AllocFailure)?;
                if !ct_eq_32(&blaze_ids::b3::hash(&out_buf.as_slice()[start..]), digest) {
                    return Err(StreamDriverError::ChunkStoreFailed);
                }
                Ok(true)
            }
            Ok(None) => Ok(false),
            Err(why) => {
                bstd::error::ignored(why, Ignore::ChunkStoreErrorTranslated);
                Err(StreamDriverError::ChunkStoreFailed)
            }
        }
    }

    fn put_chunk(&mut self, digest: &[u8; 32], bytes: &[u8]) -> Result<(), StreamDriverError> {
        let key = Self::chunk_cas_key(digest);
        match self.lent.put(&key, CasNamespace::LOCAL, ReservedTag::Drive.tag(), bytes) {
            Ok(_) => Ok(()),
            Err(why) => {
                bstd::error::ignored(why, Ignore::ChunkStoreErrorTranslated);
                Err(StreamDriverError::ChunkStoreFailed)
            }
        }
    }

    fn advertise_local_chunk(&mut self, _digest: &[u8; 32], _chunk_id: u32) {
        self.advertised_count = self.advertised_count.saturating_add(1);
    }
}

/// Snapshot returned the exact instant all `StartupSpine` chunks are verified and mapped.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct StreamLaunchReady {
    pub(crate) launch_mode: LaunchMode,
    pub(crate) startup_bytes_downloaded: u64,
    pub(crate) local_store_bytes_reused: u64,
    pub(crate) remaining_background_chunks: u32,
}

/// Result of resolving one lazy-slot fault through [`StreamExecDriver`].
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq)]
struct LazyFaultOutcome {
    chunk_id: u32,
    already_mapped: bool,
    woken_slots: u32,
}

/// A transfer is identified by both its source and its chunk. Keep the three
/// launch priorities separate so selecting a winner and cancelling its hedge
/// never scan the remaining batch. Background retries use a single queue.
struct PendingFetches<'a> {
    queues: [Guarded<'a, blaze_hash::cap::OrderMap<(ChunkSource, u32), ByteRange>>; 3],
    launching: bool,
}

impl<'a> PendingFetches<'a> {
    fn new(launching: bool) -> Self using alloc: Alloc<'a> {
        Self {
            queues: core::array::from_fn(|_| guard(blaze_hash::cap::OrderMap::new(), alloc)),
            launching,
        }
    }

    fn tier(&self, source: ChunkSource) -> usize {
        if !self.launching {
            return 0;
        }
        match source {
            ChunkSource::LanPeer(_) => 0,
            ChunkSource::WanPeer(_) => 1,
            ChunkSource::OriginCdn => 2,
        }
    }

    fn is_empty(&self) -> bool {
        self.queues.iter().all(|queue| queue.0.is_empty())
    }

    fn schedule(&mut self, source: ChunkSource, chunk: u32, range: ByteRange) -> Result<(), StreamDriverError> {
        let tier = self.tier(source);
        let queue = &mut self.queues[tier];
        let owner = queue.1;
        with alloc = owner {
            let _ = queue.0.try_insert((source, chunk), range)
                .map_err(|_| StreamDriverError::AllocFailure)?;
        }
        Ok(())
    }

    fn cancel(&mut self, source: ChunkSource, chunk: u32) {
        let tier = self.tier(source);
        let _ = self.queues[tier].0.swap_remove(&(source, chunk));
    }

    fn next_fetch(&mut self) -> Option<((ChunkSource, u32), ByteRange)> {
        self.queues.iter_mut().find_map(|queue| queue.0.swap_remove_index(0))
    }
}

/// End-to-end streaming execution driver bridging `MonorepoIndex`, `verify_stream_header`,
/// `SwarmPeerScheduler`, `StreamExecMachine`, `StreamTransport`, and `StreamChunkStore`.
#[blaze::linear]
pub(crate) struct StreamExecDriver<'id> {
    // Reuse the scheduler's own action buffer for each batch and free both together.
    swarm: SwarmStartOutcome<'id>,
    // Verified chunks never revert. Skip the completed prefix on subsequent background steps.
    background_start: usize,
    payload_url: FixedString<MAX_URL_BYTES>,
}

impl<'id> StreamExecDriver<'id> {
    /// Resolves ONLY `(package, bin, target)` from a verified [`MonorepoIndex`] (0 sibling bytes!),
    /// fetches & verifies the `BZST01` header (Rule 74: attestation + `.blzcap` + Merkle root),
    /// probes local `~/.blaze/store` chunks, and registers speed-ranked P2P swarm peers.
    #[expect(clippy::too_many_arguments, reason = "explicit sans-IO inputs and branded allocator")]
    fn start_from_monorepo_index<
        T: StreamTransport,
        S: StreamChunkStore,
        A: Allocator,
    >(
        index: &MonorepoIndex<'_>,
        package: &str,
        bin: &str,
        target: &str,
        payload_url: &str,
        origin_stats: PeerStats,
        peers: &[ConfiguredSwarmPeer],
        transport: &mut T,
        chunk_store: &mut S,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StreamExecDriver<'id>, StreamDriverError> {
        // Strict monorepo isolation: plan_fetch yields ONLY this single binary (0 sibling bytes!).
        let plan = LinearGuard::new(
            index
                .plan_fetch(package, bin, target, alloc)
                .map_err(StreamDriverError::Stream)?,
            move |p| p.free(alloc),
        );
        let target_entry = plan
            .targets()
            .first()
            .copied()
            .ok_or(StreamDriverError::Stream(StreamExecError::MonorepoBinaryNotFound))?;

        let erased = blaze_own::Erased::new(alloc.alloc());
        let mut header_bytes = with alloc = erased.handle() { Scratch::new() };
        Descriptor::HEADER.fetch(
            &target_entry.binary.header_digest,
            target_entry.binary.header_url.as_str(),
            transport,
            chunk_store,
            &mut header_bytes,
            erased.handle(),
        )?;

        Self::start_from_header(
            header_bytes.as_slice(),
            payload_url,
            Some((package, bin, target)),
            origin_stats,
            peers,
            chunk_store,
            alloc,
        )
    }

    /// Starts [`StreamExecDriver`] directly from raw `BZST01` header bytes (Rule 74 verify-once).
    #[expect(clippy::too_many_arguments, reason = "explicit sans-IO inputs and branded allocator")]
    fn start_from_header<S: StreamChunkStore, A: Allocator>(
        header_bytes: &[u8],
        payload_url: &str,
        expected_identity: Option<(&str, &str, &str)>,
        origin_stats: PeerStats,
        peers: &[ConfiguredSwarmPeer],
        chunk_store: &mut S,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StreamExecDriver<'id>, StreamDriverError> {
        let mut stored_url = FixedString::<MAX_URL_BYTES>::new();
        if stored_url.try_push_str(payload_url).is_err() {
            return Err(StreamDriverError::InvalidPeerUrl);
        }
        // Rule 74: verify BZST01 magic, OIDC SLSA attestation, .blzcap digest, and Merkle root
        // BEFORE accepting a single chunk!
        let verified_header =
            verify_stream_header(header_bytes, expected_identity.is_some(), alloc)
                .map_err(StreamDriverError::Stream)?;
        if Some((verified_header.package(), verified_header.bin(), verified_header.target())) != expected_identity {
            verified_header.free(alloc);
            return Err(StreamDriverError::StreamIdentityMismatch);
        }

        let swarm = SwarmPeerScheduler::start(
            verified_header,
            |digest| chunk_store.has_chunk(digest),
            origin_stats,
            alloc,
        )
        .map_err(StreamDriverError::Stream)?;

        let mut swarm = LinearGuard::new(swarm, move |s| s.free(alloc));
        for act in swarm.actions.as_slice() {
            if let StreamAction::AdvertiseLocalChunk { digest, chunk_id } = *act {
                chunk_store.advertise_local_chunk(&digest, chunk_id);
            }
        }
        swarm.actions.clear();

        for peer in peers {
            swarm.scheduler
                .register_peer_full(
                    peer.id,
                    peer.is_lan,
                    peer.endpoint.as_str(),
                    peer.initial_stats,
                    alloc,
                )
                .map_err(StreamDriverError::Stream)?;
        }

        Ok(StreamExecDriver {
            swarm: LinearGuard::dismiss(swarm),
            background_start: 0,
            payload_url: stored_url,
        })
    }

    #[inline]
    fn scheduler(&self) -> &SwarmPeerScheduler<'id> {
        &self.swarm.scheduler
    }

    #[inline]
    const fn initial_launch_mode(&self) -> LaunchMode {
        self.swarm.launch_mode
    }

    /// Streams ONLY `StartupSpine` chunks (selecting fastest P2P peer or `OriginCdn`, banning
    /// tampered peers automatically without corrupting state), and returns [`StreamLaunchReady`]
    /// the EXACT step `LaunchMainNow` fires while `HotCore` and `ColdTail` remain un-downloaded
    /// for background streaming!
    fn pump_until_launch<
        T: StreamTransport,
        S: StreamChunkStore,
        A: Allocator,
    >(
        &mut self,
        transport: &mut T,
        chunk_store: &mut S,
        now_us: &mut u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StreamLaunchReady, StreamDriverError> {
        if self.swarm.scheduler.machine().is_launched() {
            return Ok(StreamLaunchReady {
                launch_mode: self.swarm.launch_mode,
                startup_bytes_downloaded: self.swarm.scheduler.machine().bytes_downloaded(),
                local_store_bytes_reused: self.swarm.scheduler.machine().bytes_from_local_store(),
                remaining_background_chunks: self.swarm.scheduler.machine().total_remaining(),
            });
        }

        let erased = blaze_own::Erased::new(alloc.alloc());
        let scratch = erased.handle();
        let mut pending = with alloc = scratch { PendingFetches::new(true) };

        for _step in 0..MAX_LAUNCH_PUMP_STEPS {
            if self.swarm.scheduler.machine().is_launched() {
                return Ok(StreamLaunchReady {
                    launch_mode: LaunchMode::StreamingStartup,
                    startup_bytes_downloaded: self.swarm.scheduler.machine().bytes_downloaded(),
                    local_store_bytes_reused: self.swarm.scheduler.machine().bytes_from_local_store(),
                    remaining_background_chunks: self.swarm.scheduler.machine().total_remaining(),
                });
            }

            if pending.is_empty() {
                self.swarm.actions.clear();
                let _ = self
                    .swarm.scheduler
                    .plan_next_fetches(*now_us, &mut self.swarm.actions, alloc)
                    .map_err(StreamDriverError::Stream)?;
                for act in self.swarm.actions.as_slice() {
                    if let StreamAction::FetchChunkFrom {
                        source,
                        chunk_id,
                        byte_offset,
                        byte_len,
                        ..
                    } = *act
                    {
                        let is_startup = self
                            .swarm.scheduler
                            .machine()
                            .header()
                            .chunk(chunk_id)
                            .map_or(false, |d| d.priority == ChunkPriority::StartupSpine);
                        if is_startup {
                            pending.schedule(
                                source,
                                chunk_id,
                                ByteRange {
                                    offset: byte_offset,
                                    len: u64::from(byte_len),
                                },
                            )?;
                        }
                    }
                }
            }

            let ((source, chunk_id), range) = pending.next_fetch()
                .ok_or(StreamDriverError::PumpStalled)?;
            self.execute_one_fetch(
                source,
                chunk_id,
                range,
                transport,
                chunk_store,
                now_us,
                &mut pending,
                scratch,
                alloc,
            )?;
        }

        Err(StreamDriverError::PumpStalled)
    }

    /// Streams and verifies ONE background (`HotCore` -> `ColdTail`) chunk via the speed-ranked
    /// P2P swarm, persisting it into `chunk_store` and advertising it for LAN seeding.
    /// Returns `Ok(true)` if a chunk was fetched, or `Ok(false)` if the stream is already complete.
    fn step_background_chunk<
        T: StreamTransport,
        S: StreamChunkStore,
        A: Allocator,
    >(
        &mut self,
        transport: &mut T,
        chunk_store: &mut S,
        now_us: &mut u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, StreamDriverError> {
        if self.swarm.scheduler.machine().is_complete() {
            return Ok(false);
        }
        // Pick the next unmapped chunk in strict priority order (HotCore -> ColdTail).
        let machine = self.swarm.scheduler.machine();
        let chunks = machine.header().chunks();
        let desc = loop {
            let Some(&desc) = chunks.get(self.background_start) else {
                return Ok(false);
            };
            if machine.chunk_state(desc.chunk_id) != Some(ChunkState::VerifiedAndMapped) {
                break desc;
            }
            self.background_start += 1;
        };

        self.swarm.actions.clear();
        let _ = self
            .swarm.scheduler
            .plan_next_fetches(*now_us, &mut self.swarm.actions, alloc)
            .map_err(StreamDriverError::Stream)?;

        let chosen_source = self.swarm.actions
            .as_slice()
            .iter()
            .find_map(|act| match *act {
                StreamAction::FetchChunkFrom { source, chunk_id, .. } if chunk_id == desc.chunk_id => {
                    Some(source)
                }
                StreamAction::FetchChunkFrom { .. }
                | StreamAction::StartSequentialStream { .. }
                | StreamAction::MapChunkAndPatchSlots { .. }
                | StreamAction::LaunchMainNow { .. }
                | StreamAction::PriorityRangeFetch { .. }
                | StreamAction::WakeParkedSlots { .. }
                | StreamAction::BanPeer { .. }
                | StreamAction::AdvertiseLocalChunk { .. }
                | StreamAction::CancelTransfer { .. } => None,
            })
            .unwrap_or(ChunkSource::OriginCdn);

        let erased = blaze_own::Erased::new(alloc.alloc());
        let scratch = erased.handle();
        let mut pending = with alloc = scratch { PendingFetches::new(false) };
        pending.schedule(
            chosen_source,
            desc.chunk_id,
            ByteRange { offset: desc.byte_offset, len: u64::from(desc.byte_len) },
        )?;

        for _retry in 0..MAX_CONFIGURED_PEERS + 2 {
            if self.swarm.scheduler.machine().chunk_state(desc.chunk_id)
                == Some(ChunkState::VerifiedAndMapped)
            {
                return Ok(true);
            }
            let Some(((src, cid), range)) = pending.next_fetch() else { break };
            self.execute_one_fetch(
                src,
                cid,
                range,
                transport,
                chunk_store,
                now_us,
                &mut pending,
                scratch,
                alloc,
            )?;
        }
        Ok(self.swarm.scheduler.machine().chunk_state(desc.chunk_id) == Some(ChunkState::VerifiedAndMapped))
    }

    /// Registers a lazy-slot fault without blocking on the network yet (exposing deduplicated
    /// `FaultResolution::PreemptAndPark` vs `FaultResolution::ParkedWaitingInFlight`).
    #[cfg(test)]
    fn begin_lazy_slot_fault<A: Allocator>(
        &mut self,
        slot_id: u32,
        now_us: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<FaultResolution, StreamDriverError> {
        self.swarm.actions.clear();
        self.swarm.scheduler
            .on_lazy_slot_fault(slot_id, now_us, &mut self.swarm.actions, alloc)
            .map_err(StreamDriverError::Stream)
    }

    /// Completes the preemptive Range-GET / peer fetch for a faulted chunk `chunk_id`, verifies it
    /// via BLAKE3 against the authenticated descriptor, caches & advertises it, and returns the woken parked slot count.
    #[cfg(test)]
    fn complete_lazy_slot_preempt<
        T: StreamTransport,
        S: StreamChunkStore,
        A: Allocator,
    >(
        &mut self,
        chunk_id: u32,
        transport: &mut T,
        chunk_store: &mut S,
        now_us: &mut u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, StreamDriverError> {
        let chunk_count = self.swarm.scheduler.machine().header().chunk_count();
        let desc = self
            .swarm.scheduler
            .machine()
            .header()
            .chunk(chunk_id)
            .copied()
            .ok_or(StreamDriverError::Stream(StreamExecError::UnknownChunkId {
                chunk_id,
                chunk_count,
            }))?;
        let erased = blaze_own::Erased::new(alloc.alloc());
        let scratch = erased.handle();
        let mut pending = with alloc = scratch { PendingFetches::new(false) };
        // Prefer the fastest registered active peer or OriginCdn.
        self.swarm.actions.clear();
        let _ = self
            .swarm.scheduler
            .plan_next_fetches(*now_us, &mut self.swarm.actions, alloc)
            .map_err(StreamDriverError::Stream)?;
        let initial_src = self.swarm.actions
            .as_slice()
            .iter()
            .find_map(|act| match *act {
                StreamAction::FetchChunkFrom { source, chunk_id: cid, .. } if cid == chunk_id => {
                    Some(source)
                }
                StreamAction::FetchChunkFrom { .. }
                | StreamAction::StartSequentialStream { .. }
                | StreamAction::MapChunkAndPatchSlots { .. }
                | StreamAction::LaunchMainNow { .. }
                | StreamAction::PriorityRangeFetch { .. }
                | StreamAction::WakeParkedSlots { .. }
                | StreamAction::BanPeer { .. }
                | StreamAction::AdvertiseLocalChunk { .. }
                | StreamAction::CancelTransfer { .. } => None,
            })
            .unwrap_or(ChunkSource::OriginCdn);
        pending.schedule(
            initial_src,
            chunk_id,
            ByteRange { offset: desc.byte_offset, len: u64::from(desc.byte_len) },
        )?;

        let mut total_woken = 0u32;
        for _retry in 0..MAX_CONFIGURED_PEERS + 2 {
            if self.swarm.scheduler.machine().chunk_state(chunk_id) == Some(ChunkState::VerifiedAndMapped)
            {
                return Ok(total_woken);
            }
            let Some(((src, cid), range)) = pending.next_fetch() else { break };
            let woken = self.execute_one_fetch(
                src,
                cid,
                range,
                transport,
                chunk_store,
                now_us,
                &mut pending,
                scratch,
                alloc,
            )?;
            total_woken = total_woken.saturating_add(woken);
        }
        Ok(total_woken)
    }

    /// One-shot lazy-slot fault handler: emits deduplicated `PriorityRangeFetch`, fetches via
    /// fastest peer/origin, verifies BLAKE3 against the authenticated descriptor, stores & wakes parked slots.
    #[cfg(test)]
    fn handle_lazy_slot_fault<
        T: StreamTransport,
        S: StreamChunkStore,
        A: Allocator,
    >(
        &mut self,
        slot_id: u32,
        transport: &mut T,
        chunk_store: &mut S,
        now_us: &mut u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<LazyFaultOutcome, StreamDriverError> {
        match self.begin_lazy_slot_fault(slot_id, *now_us, alloc)? {
            FaultResolution::AlreadyMapped { chunk_id } => {
                Ok(LazyFaultOutcome { chunk_id, already_mapped: true, woken_slots: 0 })
            }
            FaultResolution::ParkedWaitingInFlight { chunk_id } => {
                let woken = self.complete_lazy_slot_preempt(
                    chunk_id,
                    transport,
                    chunk_store,
                    now_us,
                    alloc,
                )?;
                Ok(LazyFaultOutcome { chunk_id, already_mapped: false, woken_slots: woken })
            }
            FaultResolution::PreemptAndPark { action } => {
                let chunk_id = match action {
                    StreamAction::PriorityRangeFetch { chunk_id, .. } => chunk_id,
                    StreamAction::FetchChunkFrom { .. }
                    | StreamAction::StartSequentialStream { .. }
                    | StreamAction::MapChunkAndPatchSlots { .. }
                    | StreamAction::LaunchMainNow { .. }
                    | StreamAction::WakeParkedSlots { .. }
                    | StreamAction::BanPeer { .. }
                    | StreamAction::AdvertiseLocalChunk { .. }
                    | StreamAction::CancelTransfer { .. } => return Err(StreamDriverError::PumpStalled),
                };
                let woken = self.complete_lazy_slot_preempt(
                    chunk_id,
                    transport,
                    chunk_store,
                    now_us,
                    alloc,
                )?;
                Ok(LazyFaultOutcome { chunk_id, already_mapped: false, woken_slots: woken })
            }
        }
    }

    #[expect(clippy::too_many_arguments, reason = "explicit transport, cache, clock, pending queue, and branded allocator")]
    fn execute_one_fetch<T: StreamTransport, S: StreamChunkStore, A: Allocator>(
        &mut self,
        source: ChunkSource,
        chunk_id: u32,
        range: ByteRange,
        transport: &mut T,
        chunk_store: &mut S,
        now_us: &mut u64,
        requeue: &mut PendingFetches<'_>,
        scratch: Alloc<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, StreamDriverError> {
        let chunk_count = self.swarm.scheduler.machine().header().chunk_count();
        let desc = self
            .swarm.scheduler
            .machine()
            .header()
            .chunk(chunk_id)
            .copied()
            .ok_or(StreamDriverError::Stream(StreamExecError::UnknownChunkId {
                chunk_id,
                chunk_count,
            }))?;

        let target_url: FixedString<MAX_URL_BYTES> = match source {
            ChunkSource::OriginCdn => self.payload_url,
            ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) => {
                let ep = self
                    .swarm.scheduler
                    .peer_endpoint(id)
                    .ok_or(StreamDriverError::InvalidPeerUrl)?;
                let mut u = FixedString::<MAX_URL_BYTES>::new();
                if u.try_push_str(ep).is_err() {
                    return Err(StreamDriverError::InvalidPeerUrl);
                }
                u
            }
        };

        let mut chunk_buf = with alloc = scratch { Scratch::new() };
        let fetch_res = transport.fetch_chunk_timed(
            source,
            target_url.as_str(),
            range,
            &desc.digest,
            &mut chunk_buf,
            scratch,
        );
        let elapsed_us = match fetch_res {
            Ok(us) => us,
            Err(err) => {
                // On peer transport failure / timeout / reset, mark peer Suspect/DeadTransient and
                // let the scheduler immediately steal/re-dispatch onto OriginCdn or a healthy peer.
                let is_peer = !matches!(source, ChunkSource::OriginCdn);
                if is_peer
                    && matches!(
                        err,
                        StreamDriverError::TransportFailed
                            | StreamDriverError::TransportTimedOut
                            | StreamDriverError::HttpStatus { .. }
                    )
                {
                    let is_reset = matches!(err, StreamDriverError::TransportFailed);
                    self.swarm.actions.clear();
                    self.swarm.scheduler
                        .on_transfer_failed(
                            source,
                            chunk_id,
                            *now_us,
                            is_reset,
                            &mut self.swarm.actions,
                            alloc,
                        )
                        .map_err(StreamDriverError::Stream)?;
                    for act in self.swarm.actions.as_slice() {
                        if let StreamAction::FetchChunkFrom {
                            source: next_src,
                            chunk_id: next_cid,
                            byte_offset,
                            byte_len,
                            ..
                        } = *act
                        {
                            requeue.schedule(
                                next_src,
                                next_cid,
                                ByteRange {
                                    offset: byte_offset,
                                    len: u64::from(byte_len),
                                },
                            )?;
                        }
                    }
                    return Ok(0);
                }
                return Err(err);
            }
        };
        *now_us = now_us.saturating_add(elapsed_us);

        self.swarm.actions.clear();
        self.swarm.scheduler
            .on_chunk_received_from(
                source,
                chunk_id,
                chunk_buf.as_slice(),
                None,
                elapsed_us,
                *now_us,
                &mut self.swarm.actions,
                alloc,
            )
            .map_err(StreamDriverError::Stream)?;

        let mut woken_slots = 0u32;
        for act in self.swarm.actions.as_slice() {
            match *act {
                StreamAction::MapChunkAndPatchSlots { from_local_store: false, .. } => {
                    // Rule 74: persist ONLY after `on_chunk_received_from` checked the authenticated descriptor digest.
                    chunk_store.put_chunk(&desc.digest, chunk_buf.as_slice())?;
                }
                StreamAction::AdvertiseLocalChunk { digest, chunk_id: adv_id } => {
                    chunk_store.advertise_local_chunk(&digest, adv_id);
                }
                StreamAction::WakeParkedSlots { parked_count, .. } => {
                    woken_slots = woken_slots.saturating_add(parked_count);
                }
                StreamAction::CancelTransfer { source: cancel_src, chunk_id: cancel_cid } => {
                    transport.cancel_transfer(cancel_src, cancel_cid);
                    requeue.cancel(cancel_src, cancel_cid);
                }
                StreamAction::FetchChunkFrom {
                    source: next_src,
                    chunk_id: next_cid,
                    byte_offset,
                    byte_len,
                    ..
                } => {
                    // Peer was banned for tamper or stolen by faster peer -> immediately re-dispatch!
                    requeue.schedule(
                        next_src,
                        next_cid,
                        ByteRange { offset: byte_offset, len: u64::from(byte_len) },
                    )?;
                }
                StreamAction::MapChunkAndPatchSlots { from_local_store: true, .. }
                | StreamAction::StartSequentialStream { .. }
                | StreamAction::LaunchMainNow { .. }
                | StreamAction::PriorityRangeFetch { .. }
                | StreamAction::BanPeer { .. } => {}
            }
        }
        Ok(woken_slots)
    }

    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.swarm.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StreamExecDriver<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Incremental single-flight `BZBT01` boot-stream session (Rule 100: zero full-buffer barrier!).
///
/// Feeds arbitrary HTTP/3 / TCP read slices from `GET /v1/stream/{owner}/{repo}/{bin}-{target}.bzst01.boot`
/// into [`BootStreamDecoder`], runs Rule-74 header + attestation verification once on arrival,
/// pipes verified chunks into [`StreamExecDriver`] + [`StreamChunkStore`], and signals
/// [`StreamLaunchReady`] the exact instant `StartupSpine` finishes while `HotCore` and `ColdTail`
/// continue streaming in the background.
#[blaze::linear]
pub(crate) struct BootStreamSession<'id> {
    decoder: BootStreamDecoder<'id>,
    driver: Option<StreamExecDriver<'id>>,
    payload_url: FixedString<MAX_URL_BYTES>,
    launched_reported: bool,
    chunks_verified: u32,
}

impl<'id> BootStreamSession<'id> {
    fn new(payload_url: &str) -> Result<BootStreamSession<'id>, StreamDriverError> {
        let mut stored = FixedString::<MAX_URL_BYTES>::new();
        if stored.try_push_str(payload_url).is_err() {
            return Err(StreamDriverError::InvalidPeerUrl);
        }
        Ok(BootStreamSession {
            decoder: BootStreamDecoder::new(),
            driver: None,
            payload_url: stored,
            launched_reported: false,
            chunks_verified: 0,
        })
    }

    #[inline]
    fn is_finished(&self) -> bool {
        self.decoder.is_finished()
    }

    #[inline]
    fn is_complete(&self) -> bool {
        self.driver
            .as_ref()
            .map_or(false, |d| d.scheduler().machine().is_complete())
    }

    #[cfg(test)]
    #[inline]
    const fn chunks_verified(&self) -> u32 {
        self.chunks_verified
    }

    #[inline]
    fn driver(&self) -> Option<&StreamExecDriver<'id>> {
        self.driver.as_ref()
    }

    /// Feeds one arbitrary network read slice into the `BZBT01` stream without waiting for EOF.
    /// Returns `Ok(Some(StreamLaunchReady))` on the EXACT slice where `StartupSpine` finishes!
    #[expect(clippy::too_many_arguments, reason = "explicit sans-IO session inputs and branded allocator")]
    fn feed_network_slice<S: StreamChunkStore, A: Allocator>(
        &mut self,
        incoming: &[u8],
        expected_identity: Option<(&str, &str, &str)>,
        origin_stats: PeerStats,
        peers: &[ConfiguredSwarmPeer],
        chunk_store: &mut S,
        elapsed_us: u64,
        now_us: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Option<StreamLaunchReady>, StreamDriverError> {
        self.decoder
            .push_bytes(incoming, alloc)
            .map_err(StreamDriverError::Stream)?;

        let mut launch_ready: Option<StreamLaunchReady> = None;

        while let Some(ev) = self.decoder.next_event().map_err(StreamDriverError::Stream)? {
            match ev {
                BootStreamEvent::HeaderAndAttestation { header_bytes, .. } => {
                    let drv = StreamExecDriver::start_from_header(
                        header_bytes,
                        self.payload_url.as_str(),
                        expected_identity,
                        origin_stats,
                        peers,
                        chunk_store,
                        alloc,
                    )?;
                    if !self.launched_reported && drv.scheduler().machine().is_launched() {
                        self.launched_reported = true;
                        launch_ready = Some(StreamLaunchReady {
                            launch_mode: drv.initial_launch_mode(),
                            startup_bytes_downloaded: drv.scheduler().machine().bytes_downloaded(),
                            local_store_bytes_reused: drv
                                .scheduler()
                                .machine()
                                .bytes_from_local_store(),
                            remaining_background_chunks: drv.scheduler().machine().total_remaining(),
                        });
                    }
                    if let Some(old) = blaze_own::replace_linear(&mut self.driver, Some(drv)) {
                        old.free(alloc);
                    }
                }
                BootStreamEvent::Chunk { chunk_id, proof, payload } => {
                    let Some(drv) = self.driver.as_mut() else {
                        return Err(StreamDriverError::Stream(StreamExecError::InvalidHeader));
                    };
                    let Some(desc) = drv.scheduler().machine().header().chunk(chunk_id).copied()
                    else {
                        let chunk_count = drv.scheduler().machine().header().chunk_count();
                        return Err(StreamDriverError::Stream(StreamExecError::UnknownChunkId {
                            chunk_id,
                            chunk_count,
                        }));
                    };
                    drv.swarm.actions.clear();
                    drv.swarm.scheduler
                        .on_chunk_received_from(
                            ChunkSource::OriginCdn,
                            chunk_id,
                            payload,
                            &proof,
                            elapsed_us.max(1),
                            now_us,
                            &mut drv.swarm.actions,
                            alloc,
                        )
                        .map_err(StreamDriverError::Stream)?;
                    for act in drv.swarm.actions.as_slice() {
                        match *act {
                            StreamAction::MapChunkAndPatchSlots {
                                from_local_store: false, ..
                            } => {
                                chunk_store.put_chunk(&desc.digest, payload)?;
                            }
                            StreamAction::AdvertiseLocalChunk { digest, chunk_id: adv_id } => {
                                chunk_store.advertise_local_chunk(&digest, adv_id);
                            }
                            StreamAction::MapChunkAndPatchSlots { from_local_store: true, .. }
                            | StreamAction::StartSequentialStream { .. }
                            | StreamAction::LaunchMainNow { .. }
                            | StreamAction::PriorityRangeFetch { .. }
                            | StreamAction::WakeParkedSlots { .. }
                            | StreamAction::FetchChunkFrom { .. }
                            | StreamAction::BanPeer { .. }
                            | StreamAction::CancelTransfer { .. } => {}
                        }
                    }
                    self.chunks_verified = self.chunks_verified.saturating_add(1);
                    if !self.launched_reported && drv.scheduler().machine().is_launched() {
                        self.launched_reported = true;
                        launch_ready = Some(StreamLaunchReady {
                            launch_mode: LaunchMode::StreamingStartup,
                            startup_bytes_downloaded: drv.scheduler().machine().bytes_downloaded(),
                            local_store_bytes_reused: drv
                                .scheduler()
                                .machine()
                                .bytes_from_local_store(),
                            remaining_background_chunks: drv.scheduler().machine().total_remaining(),
                        });
                    }
                }
                BootStreamEvent::EndOfStream => {}
            }
        }

        Ok(launch_ready)
    }

    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let BootStreamSession { decoder, driver, .. } = self;
        let _g = LinearGuard::new(decoder, move |d| d.free(alloc));
        if let Some(drv) = driver {
            drv.free(alloc);
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for BootStreamSession<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Summary returned after `blaze build --emit-stream-bundle <DIR>` writes canonical `BZST01` files.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct EmittedStreamBundle {
    pub(crate) chunk_count: u32,
    pub(crate) total_bytes: u64,
    pub(crate) startup_bytes: u64,
    pub(crate) header_digest: [u8; 32],
    pub(crate) merkle_root: [u8; 32],
    pub(crate) cap_manifest_digest: [u8; 32],
}

fn open_or_create_bundle_dir(
    cx: &Cx,
    fs: &Fs,
    raw_dir: &str,
) -> Result<bstd::fs::Dir<bstd::fs::ReadWrite>, StreamDriverError> {
    let trimmed = raw_dir.trim_end_matches('/');
    if trimmed.is_empty() {
        return Err(StreamDriverError::BundleIoFailed);
    }
    if trimmed.starts_with('/') {
        let Some((parent, leaf)) = trimmed.rsplit_once('/') else {
            return Err(StreamDriverError::BundleIoFailed);
        };
        let parent_root = if parent.is_empty() { "/" } else { parent };
        let leaf_path = Path::new(leaf).map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
        fs.home(cx, parent_root, &leaf_path)
            .map_err(|_: HomeError| StreamDriverError::BundleIoFailed)
    } else {
        let mut rel = trimmed;
        while let Some(rest) = rel.strip_prefix("./") {
            rel = rest;
        }
        let mut cur = FixedString::<256>::new();
        for comp in rel.split('/') {
            if comp.is_empty() || comp == "." {
                continue;
            }
            if !cur.is_empty() && cur.try_push('/').is_err() {
                return Err(StreamDriverError::BundleIoFailed);
            }
            if cur.try_push_str(comp).is_err() {
                return Err(StreamDriverError::BundleIoFailed);
            }
            let p = Path::new(cur.as_str())
                .map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
            match fs.root().make_dir(cx, &p, Durable::No) {
                Ok(_) => {}
                Err(err) if err.kind == FsKind::Exists => {}
                Err(_) => return Err(StreamDriverError::BundleIoFailed),
            }
        }
        let dir_path =
            Path::new(cur.as_str()).map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
        fs.open_dir(cx, &dir_path)
            .map_err(|_: FsError| StreamDriverError::BundleIoFailed)
    }
}

/// Packs a built artifact + optional `.blzpgo` profile weights + canonical `.blzcap` digest into
/// `BZST01` chunks (`<bin>-<target>.bzst01.hdr`, `<bin>-<target>.bzst01.bin`, `chunks/<hex>.blzchk`)
/// and updates/writes `monorepo-index.bzmi` inside `bundle_dir` (`blaze build --emit-stream-bundle`).
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and build metadata at command edge (rule 75)")]
pub(crate) fn emit_stream_bundle_to_dir(
    cx: &Cx,
    fs: &Fs,
    bundle_dir: &str,
    package: &str,
    bin: &str,
    target: &str,
    artifact_bytes: &[u8],
    pgo_weights_hint: &[PgoSlotWeight],
    frame: &Frame,
) -> Result<EmittedStreamBundle, CliError> {
    if artifact_bytes.is_empty() {
        return Err(stream_error_to_cli(&StreamDriverError::BundleEmptyArtifact));
    }
    let out_dir =
        open_or_create_bundle_dir(cx, fs, bundle_dir).map_err(|e| stream_error_to_cli(&e))?;
    let chunks_rel = Path::new("chunks")
        .map_err(|_: BstdPathError| stream_error_to_cli(&StreamDriverError::BundleIoFailed))?;
    match out_dir.make_dir(cx, &chunks_rel, Durable::No) {
        Ok(_) => {}
        Err(err) if err.kind == FsKind::Exists => {}
        Err(_) => return Err(stream_error_to_cli(&StreamDriverError::BundleIoFailed)),
    }

    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    let emitted = BrandedAlloc::scope(alloc, move |ba| -> Result<EmittedStreamBundle, StreamDriverError> {

        // Compute canonical remote-run `.blzcap` capability manifest digest (Rule 74).
        let cap_manifest_digest = crate::cap_sandbox::with_cap_bundle(
            crate::cap_sandbox::CapRunKind::RemoteRun,
            crate::cap_sandbox::CapCliFlags::EMPTY,
            None,
            false,
            ba,
            |bundle| Ok(bundle.manifest_digest),
        )
        .map_err(|_| StreamDriverError::BundleIoFailed)?;

        // Compute deterministic build attestation digest binding (package, bin, target, artifact).
        let artifact_hash = blaze_ids::b3::hash(artifact_bytes);
        let mut att_hasher = blaze_ids::b3::Hasher::new();
        att_hasher.update(STREAM_BUNDLE_ATTEST_DOMAIN);
        att_hasher.update(package.as_bytes());
        att_hasher.update(&[0]);
        att_hasher.update(bin.as_bytes());
        att_hasher.update(&[0]);
        att_hasher.update(target.as_bytes());
        att_hasher.update(&[0]);
        att_hasher.update(&artifact_hash);
        let attestation_digest = att_hasher.finalize();

        // Partition built artifact into deterministic <= 64 KiB `SlotPayload` slices.
        let chunk_sz = usize::try_from(STREAM_CHUNK_SIZE).map_err(|_| StreamDriverError::BundleIoFailed)?;
        let chunks = artifact_bytes.chunks(chunk_sz);
        let slot_count = chunks.len();
        let mut slots = with alloc = alloc { Scratch::new() };
        let mut profiles = with alloc = alloc { Scratch::new() };
        let mut weights = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            slots.try_reserve_exact(slot_count).map_err(|_| StreamDriverError::AllocFailure)?;
            if !pgo_weights_hint.is_empty() {
                weights.try_resize(slot_count, 0u64).map_err(|_| StreamDriverError::AllocFailure)?;
                for hint in pgo_weights_hint {
                    let index = usize::try_from(hint.slot_id).map_err(|_| StreamDriverError::BundleIoFailed)?;
                    if let Some(weight) = weights.as_mut_slice().get_mut(index) {
                        *weight = (*weight).max(hint.weight);
                    }
                }
            }
        }
        for (idx, slice) in chunks.enumerate() {
            let sid = u32::try_from(idx).map_err(|_| StreamDriverError::BundleIoFailed)?;
            let hot_entry_count = weights.as_slice().get(idx).copied().unwrap_or(0);
            with alloc = alloc {
                if idx < 2 || hot_entry_count != 0 {
                    profiles.try_push(PgoStartupProfile {
                        slot_id: sid,
                        startup_rank: (idx < 2).then_some(sid),
                        hot_entry_count,
                    }).map_err(|_| StreamDriverError::AllocFailure)?;
                }
                slots.try_push(SlotPayload { slot_id: sid, bytes: slice, shared_dep: false })
                    .map_err(|_| StreamDriverError::AllocFailure)?;
            }
        }

        let bundle = LinearGuard::new(
            PgoSpinePlanner::pack(
                &PgoSpinePackSpec {
                    package,
                    bin,
                    target,
                    slots: slots.as_slice(),
                    profiles: profiles.as_slice(),
                    cap_manifest_digest,
                    attestation_digest,
                    max_chunk_bytes: STREAM_CHUNK_SIZE,
                },
                ba,
            )
            .map_err(StreamDriverError::Stream)?,
            |b| b.free(ba),
        );
        let header = LinearGuard::new(
            verify_stream_header(bundle.header_bytes(), true, ba).map_err(StreamDriverError::Stream)?,
            |h| h.free(ba),
        );
        PgoSpinePlanner::verify_contiguous_offset_zero(&header).map_err(StreamDriverError::Stream)?;

        let mut hdr_name = FixedString::<224>::new();
        let _ = hdr_name.str(bin).str("-").str(target).str(".bzst01.hdr");
        let mut bin_name = FixedString::<224>::new();
        let _ = bin_name.str(bin).str("-").str(target).str(".bzst01.bin");
        let mut boot_name = FixedString::<224>::new();
        let _ = boot_name.str(bin).str("-").str(target).str(".bzst01.boot");
        if hdr_name.is_refused() || bin_name.is_refused() || boot_name.is_refused() {
            return Err(StreamDriverError::BundleIoFailed);
        }

        let hdr_path =
            Path::new(hdr_name.as_str()).map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
        let bin_path =
            Path::new(bin_name.as_str()).map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
        let boot_path =
            Path::new(boot_name.as_str()).map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
        out_dir
            .publish(cx, &hdr_path, Content::bytes(bundle.header_bytes()), Durable::No)
            .map_err(|_: FsError| StreamDriverError::BundleIoFailed)?;
        out_dir
            .publish(cx, &bin_path, Content::bytes(bundle.payload_bytes()), Durable::No)
            .map_err(|_: FsError| StreamDriverError::BundleIoFailed)?;

        // Also emit single-flight `BZBT01` framed boot stream (`<bin>-<target>.bzst01.boot`) for 0-RTT HTTP/3!
        let boot_wire = LinearGuard::new(
            with alloc = alloc { encode_boot_stream(&bundle, &[]) }.map_err(StreamDriverError::Stream)?,
            |v| v.drop_with(alloc),
        );
        out_dir
            .publish(cx, &boot_path, Content::bytes(boot_wire.as_slice()), Durable::No)
            .map_err(|_: FsError| StreamDriverError::BundleIoFailed)?;

        // Write individual content-addressed 64 KiB chunk files (`chunks/<64-hex>.blzchk`).
        for desc in bundle.chunks() {
            let Some(chunk_data) = bundle.chunk_bytes(desc.chunk_id) else {
                return Err(StreamDriverError::BundleIoFailed);
            };
            let mut hex_buf = [0u8; 64];
            let hex = blaze_hex::encode_array_str::<32, 64>(&desc.digest, &mut hex_buf);
            let mut rel = FixedString::<96>::new();
            let _ = rel.str("chunks/").str(hex).str(".blzchk");
            let p = Path::new(rel.as_str())
                .map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
            out_dir
                .publish(cx, &p, Content::bytes(chunk_data), Durable::No)
                .map_err(|_: FsError| StreamDriverError::BundleIoFailed)?;
        }

        // Load existing `monorepo-index.bzmi` if present and merge-register this binary, or start fresh.
        let idx_path = Path::new("monorepo-index.bzmi")
            .map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
        let mut existing_bytes = bstd::mem::Bytes::new_in(frame, "existing monorepo-index.bzmi");
        let raw_index = match out_dir.read_all(cx, &idx_path, &mut existing_bytes) {
            Ok(_) if !existing_bytes.as_slice().is_empty() => {
                decode_monorepo_index(existing_bytes.as_slice(), ba)?
            }
            Ok(_) => MonorepoIndex::new(),
            Err(err) if err.kind == FsKind::NotFound => MonorepoIndex::new(),
            Err(_) => return Err(StreamDriverError::BundleIoFailed),
        };
        let mut index = LinearGuard::new(raw_index, |m| m.free(ba));

        let mut header_url = FixedString::<MAX_URL_BYTES>::new();
        let _ = header_url.str("cas://").str(hdr_name.as_str());
        let bin_ref = bundle
            .binary_ref(header_url.as_str())
            .map_err(StreamDriverError::Stream)?;
        match index.register(package, bin, target, bin_ref, ba) {
            Ok(()) | Err(StreamExecError::DuplicateMonorepoBinary) => {}
            Err(err) => return Err(StreamDriverError::Stream(err)),
        }
        let encoded_index = with alloc = alloc { encode_monorepo_index(&index)? };
        out_dir
            .publish(cx, &idx_path, Content::bytes(encoded_index.0.as_slice()), Durable::No)
            .map_err(|_: FsError| StreamDriverError::BundleIoFailed)?;

        Ok(EmittedStreamBundle {
            chunk_count: u32::try_from(bundle.chunks().len()).map_err(|_| StreamDriverError::BundleIoFailed)?,
            total_bytes: bundle.total_bytes(),
            startup_bytes: bundle.startup_bytes(),
            header_digest: bundle.header_digest(),
            merkle_root: bundle.merkle_root(),
            cap_manifest_digest,
        })
    })
    .map_err(|e| stream_error_to_cli(&e))?;

    Ok(emitted)
}

/// The only authenticated roots for streaming are the manifest's BLAKE3
/// subject and, transitively, the selected header digest in a verified index.
/// URLs are locators only. An inline subject contains the complete descriptor.
/// A detached subject contains exactly its 32-byte BLAKE3 digest.
#[derive(Clone, Copy)]
struct Descriptor {
    magic: [u8; 6],
    limit: u64,
}

impl Descriptor {
    const BOOT: Self = Self { magic: BOOT_STREAM_MAGIC, limit: MAX_BOOT_STREAM_BYTES };
    const INDEX: Self = Self { magic: MONOREPO_INDEX_MAGIC, limit: MAX_MONOREPO_INDEX_BYTES };
    const HEADER: Self = Self { magic: STREAM_MAGIC, limit: MAX_STREAM_HEADER_BYTES };

    fn check_format(self, bytes: &[u8]) -> Result<(), StreamDriverError> {
        if !bytes.starts_with(&self.magic) || u64::try_from(bytes.len()).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)? > self.limit {
            return Err(StreamDriverError::InvalidPrebuiltEnvelope);
        }
        Ok(())
    }

    #[expect(clippy::too_many_arguments, reason = "explicit descriptor source, destination and allocator")]
    fn load<D: Driver, T: StreamTransport>(
        self,
        artifact: &VerifiedPrebuiltArtifact,
        plan: &VerifiedStreamPlan,
        url: &str,
        transport: &mut T,
        store: &mut LocalCasChunkStore<'_, D>,
        out: &mut CapVec<u8>,
        alloc: Alloc<'_>,
    ) -> Result<(), StreamDriverError> {
        let subject = artifact.bundle_blake3().0;
        let digest = if let Some((_, payload)) = store.get_envelope(&plan.cas_envelope_key)? {
            if !ct_eq_32(&blaze_ids::b3::hash(payload), &subject) {
                return Err(StreamDriverError::HeaderDigestMismatch);
            }
            if let Ok(digest) = <[u8; 32]>::try_from(payload) {
                digest
            } else {
                self.check_format(payload)?;
                return with alloc = alloc { out.try_extend_from_slice(payload) }
                    .map_err(StreamDriverError::DescriptorAllocation);
            }
        } else {
            // A different execution store can retrieve the original subject
            // by digest. It cannot dereference a missing detached subject.
            subject
        };
        self.fetch(&digest, url, transport, store, out, alloc)
    }

    fn fetch<T: StreamTransport, S: StreamChunkStore>(
        self,
        digest: &[u8; 32],
        url: &str,
        transport: &mut T,
        store: &mut S,
        out: &mut CapVec<u8>,
        alloc: Alloc<'_>,
    ) -> Result<(), StreamDriverError> {
        // get_chunk verifies cached bytes under the same content digest.
        if store.get_chunk(digest, out, alloc)? {
            return self.check_format(out.as_slice());
        }
        if url.is_empty() {
            return Err(StreamDriverError::InvalidPrebuiltEnvelope);
        }
        transport.fetch_bytes(url, self.limit, out, alloc)?;
        if !ct_eq_32(&blaze_ids::b3::hash(out.as_slice()), digest) {
            return Err(StreamDriverError::HeaderDigestMismatch);
        }
        self.check_format(out.as_slice())?;
        store.put_chunk(digest, out.as_slice())
    }
}

/// Streams, Merkle-verifies, and reassembles a verified prebuilt executable using
/// [`BootStreamSession`] (`BZBT01`), [`StreamExecDriver`] (`BZST01` + `--peer` P2P swarm),
/// or direct `LocalCas` verified bytes, persisting every verified chunk into `chunk_store`.
#[expect(clippy::too_many_arguments, reason = "explicit sans-IO transport, store, peers, and branded allocator")]
fn stream_and_verify_prebuilt_payload<'bytes, 'id, D: Driver, T: StreamTransport>(
    artifact: &VerifiedPrebuiltArtifact,
    plan: &VerifiedStreamPlan,
    peers: &[ConfiguredSwarmPeer],
    transport: &mut T,
    chunk_store: &'bytes mut LocalCasChunkStore<'_, D>,
    out_binary: &'bytes mut CapVec<u8>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<(&'bytes [u8], StreamedPrebuiltReport), StreamDriverError> {
    let scratch = *alloc.alloc();
    let peer_count = u32::try_from(peers.len()).map_err(|_| StreamDriverError::InvalidPeerUrl)?;

    match plan.stream_mode {
        PrebuiltStreamMode::BootStreamBzbt01 => {
            let mut boot_wire = with alloc = scratch { Scratch::new() };
            Descriptor::BOOT.load(
                artifact, plan, plan.boot_stream_url.as_str(), transport,
                chunk_store, &mut boot_wire, scratch,
            )?;

            let session_url = if !plan.payload_url.is_empty() {
                plan.payload_url.as_str()
            } else if !plan.boot_stream_url.is_empty() {
                plan.boot_stream_url.as_str()
            } else {
                "https://pkg.ix.dev/v1/stream/local.bzst01.boot"
            };
            let mut session = LinearGuard::new(
                BootStreamSession::new(session_url)?,
                |s: BootStreamSession<'id>| s.free(alloc),
            );

            let mut launch_ready: Option<StreamLaunchReady> = None;
            let mut off = 0usize;
            let mut now_us = 0u64;
            while off < boot_wire.len() {
                let end = off.saturating_add(BOOT_FEED_SLICE_BYTES).min(boot_wire.len());
                now_us = now_us.saturating_add(100);
                let slice = boot_wire
                    .as_slice()
                    .get(off..end)
                    .ok_or(StreamDriverError::InvalidPrebuiltEnvelope)?;
                let ready = session.feed_network_slice(
                    slice,
                    Some((artifact.package(), artifact.bin(), artifact.target_triple())),
                    PeerStats::default_origin_cdn(),
                    peers,
                    chunk_store,
                    100,
                    now_us,
                    alloc,
                )?;
                if launch_ready.is_none() && ready.is_some() {
                    launch_ready = ready;
                }
                off = end;
            }
            if !session.is_finished() || !session.is_complete() {
                return Err(StreamDriverError::PumpStalled);
            }
            let Some(drv) = session.driver() else {
                return Err(StreamDriverError::Stream(StreamExecError::InvalidHeader));
            };
            let chunks = drv.scheduler().machine().header().chunks();
            for desc in chunks {
                let found = chunk_store.get_chunk(&desc.digest, out_binary, scratch)?;
                if !found {
                    return Err(StreamDriverError::ChunkStoreFailed);
                }
            }
            let launch_mode = launch_ready
                .map(|r| r.launch_mode)
                .unwrap_or_else(|| drv.initial_launch_mode());
            let bytes_downloaded = drv.scheduler().machine().bytes_downloaded();
            let bytes_from_local_store = drv.scheduler().machine().bytes_from_local_store();
            let chunks_verified = u32::try_from(chunks.len()).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;
            let total_binary_bytes = u64::try_from(out_binary.len()).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;
            Ok((out_binary.as_slice(), StreamedPrebuiltReport {
                launch_mode,
                chunks_verified,
                bytes_downloaded,
                bytes_from_local_store,
                peer_count,
                total_binary_bytes,
            }))
        }

        PrebuiltStreamMode::StreamBundleBzst01 => {
            if plan.payload_url.is_empty() {
                return Err(StreamDriverError::InvalidPrebuiltEnvelope);
            }
            let raw_driver = if !plan.monorepo_index_url.is_empty() {
                let mut bzmi_bytes = with alloc = scratch { Scratch::new() };
                Descriptor::INDEX.load(
                    artifact, plan, plan.monorepo_index_url.as_str(), transport,
                    chunk_store, &mut bzmi_bytes, scratch,
                )?;
                let index = LinearGuard::new(
                    decode_monorepo_index(bzmi_bytes.as_slice(), alloc)?,
                    |m: MonorepoIndex<'id>| m.free(alloc),
                );
                StreamExecDriver::start_from_monorepo_index(
                    &index,
                    artifact.package(),
                    artifact.bin(),
                    artifact.target_triple(),
                    plan.payload_url.as_str(),
                    PeerStats::default_origin_cdn(),
                    peers,
                    transport,
                    chunk_store,
                    alloc,
                )?
            } else {
                let mut hdr_bytes = with alloc = scratch { Scratch::new() };
                Descriptor::HEADER.load(
                    artifact, plan, plan.header_url.as_str(), transport,
                    chunk_store, &mut hdr_bytes, scratch,
                )?;
                StreamExecDriver::start_from_header(
                    hdr_bytes.as_slice(),
                    plan.payload_url.as_str(),
                    Some((artifact.package(), artifact.bin(), artifact.target_triple())),
                    PeerStats::default_origin_cdn(),
                    peers,
                    chunk_store,
                    alloc,
                )?
            };
            let mut driver = LinearGuard::new(
                raw_driver,
                |d: StreamExecDriver<'id>| d.free(alloc),
            );

            let ready = run_bzst01_streaming_package(
                &mut driver, transport, chunk_store, alloc,
                |_, _, _, _, _| Ok(()),
            )?;

            let chunks = driver.scheduler().machine().header().chunks();
            for desc in chunks {
                let found = chunk_store.get_chunk(&desc.digest, out_binary, scratch)?;
                if !found {
                    return Err(StreamDriverError::ChunkStoreFailed);
                }
            }
            let chunks_verified = u32::try_from(chunks.len()).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;
            let bytes_downloaded = driver.scheduler().machine().bytes_downloaded();
            let bytes_from_local_store = driver.scheduler().machine().bytes_from_local_store();
            let total_binary_bytes = u64::try_from(out_binary.len()).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;
            Ok((out_binary.as_slice(), StreamedPrebuiltReport {
                launch_mode: ready.launch_mode,
                chunks_verified,
                bytes_downloaded,
                bytes_from_local_store,
                peer_count,
                total_binary_bytes,
            }))
        }

        PrebuiltStreamMode::StoreBundleBzex01 => Err(StreamDriverError::InvalidPrebuiltEnvelope),

        PrebuiltStreamMode::StandaloneBinary => {
            let (_, payload) = chunk_store.get_envelope(&plan.cas_envelope_key)?
                .ok_or(StreamDriverError::ChunkStoreFailed)?;
            if payload.is_empty() {
                return Err(StreamDriverError::BundleEmptyArtifact);
            }
            if !ct_eq_32(&blaze_ids::b3::hash(payload), &artifact.bundle_blake3().0) {
                return Err(StreamDriverError::InvalidPrebuiltEnvelope);
            }
            let total_binary_bytes = u64::try_from(payload.len()).map_err(|_| StreamDriverError::InvalidPrebuiltEnvelope)?;
            Ok((payload, StreamedPrebuiltReport {
                launch_mode: LaunchMode::DirectMmap,
                chunks_verified: 1,
                bytes_downloaded: 0,
                bytes_from_local_store: total_binary_bytes,
                peer_count,
                total_binary_bytes,
            }))
        }
    }
}

fn run_bzst01_streaming_package<'id, T: StreamTransport, S: StreamChunkStore, A: Allocator>(
    driver: &mut StreamExecDriver<'id>,
    transport: &mut T,
    chunk_store: &mut S,
    alloc: &BrandedAlloc<'id, A>,
    handoff: impl FnOnce(
        StreamLaunchReady, &mut StreamExecDriver<'id>, &mut T, &mut S, &mut u64,
    ) -> Result<(), StreamDriverError>,
) -> Result<StreamLaunchReady, StreamDriverError> {
    let mut now_us = 0;
    let ready = driver.pump_until_launch(transport, chunk_store, &mut now_us, alloc)?;
    handoff(ready, driver, transport, chunk_store, &mut now_us)?;
    while driver.step_background_chunk(transport, chunk_store, &mut now_us, alloc)? {}
    Ok(ready)
}

#[derive(Clone, Copy)]
pub(crate) struct Bzex01StreamingReport {
    #[cfg(all(test, feature = "fetch"))]
    cold_bytes_fetched_at_launch: u64,
    pub(crate) cold_bytes_fetched: u64,
    pub(crate) fast_path_hits: u32,
    #[cfg(all(test, feature = "fetch"))]
    bytes_fetched_shared: u64,
    pub(crate) bytes_saved_via_range: u64,
    pub(crate) segments_completed: u32,
    #[cfg(all(test, feature = "fetch"))]
    segment_count: u32,
    #[cfg(feature = "fetch")]
    pub(crate) race_stats: RaceStats,
    bytes_downloaded: u64,
}

fn invalid_store_bundle() -> CliError {
    stream_error_to_cli(&StreamDriverError::InvalidStoreBundle)
}

#[cfg(feature = "fetch")]
fn record_race_stats(total: &mut RaceStats, sample: RaceStats) {
    total.races_started = total.races_started.saturating_add(sample.races_started);
    total.lan_wins = total.lan_wins.saturating_add(sample.lan_wins);
    total.r2_wins = total.r2_wins.saturating_add(sample.r2_wins);
    total.cancels_emitted = total.cancels_emitted.saturating_add(sample.cancels_emitted);
    total.verified_bytes_committed = total.verified_bytes_committed.saturating_add(sample.verified_bytes_committed);
    total.verified_bytes_wasted_after_win = total.verified_bytes_wasted_after_win.saturating_add(sample.verified_bytes_wasted_after_win);
    total.unverified_bytes_rejected = total.unverified_bytes_rejected.saturating_add(sample.unverified_bytes_rejected);
    total.sources_banned = total.sources_banned.saturating_add(sample.sources_banned);
}

type StartupRange = CoalescedSegmentRange<StoreAlloc>;

struct StoreBundleSource<'a, 'c> {
    cx: &'a Cx,
    fs: &'a Fs,
    cwd: &'a str,
    name: &'a str,
    transport: &'a mut HttpStreamTransport<'c>,
    profile_dir: &'a Dir<ReadWrite>,
}

impl StoreBundleSource<'_, '_> {
    fn is_http(&self) -> bool {
        self.name.starts_with("https://") || self.name.starts_with("http://")
    }

    fn read(
        &mut self,
        range: core::ops::Range<u64>,
        alloc: StoreAlloc,
    ) -> Result<blaze_own::Vec<u8, StoreAlloc>, ProfileCliError> {
        if self.is_http() {
            profile_cmd::read_http_range(self.transport, self.name, range, alloc)
        } else {
            profile_cmd::read_local_range(self.cx, self.fs, self.cwd, self.name, range, alloc)
        }
    }

    fn read_startup_ranges(
        &mut self,
        ranges: &[StartupRange],
        heap: StoreAlloc,
        mut receive: impl FnMut(&StartupRange, &[u8]) -> Result<(), CliError>,
    ) -> Result<(), CliError> {
        #[cfg(feature = "fetch")]
        if self.is_http() && !ranges.is_empty() {
            use blaze_http::driver::Fetched;
            use blaze_http::{Method, Range, Request, mailbox};

            let shared = self.transport.shared;
            let https_only = self.name.starts_with("https://");
            let handle = self.transport.ensure_handle(https_only)
                .map_err(|err| stream_error_to_cli(&err))?;
            // The mailbox belongs to this plan. Keys are plan indices, so out-of-order
            // completions never select a segment by arrival order.
            let (tx, rx) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
            let mut pending = ranges.iter().enumerate();
            let mut in_flight = 0;
            loop {
                while in_flight < 8 {
                    let Some((index, span)) = pending.next() else { break };
                    let request = Request {
                        method: Method::Get,
                        url: blaze_own::String::from_str_in(self.name, shared),
                        range: Some(Range { first: span.start_offset, last: Some(span.end_offset - 1) }),
                        headers: blaze_own::Vec::new_in(shared),
                        body: blaze_own::Vec::new_in(shared),
                        gzip: false,
                        most: span.byte_len(),
                        https_only,
                    };
                    let key = u64::try_from(index).map_err(|_| invalid_store_bundle())?;
                    handle.fetch(request, STREAM_HTTP_TIMEOUT, key, &tx);
                    in_flight += 1;
                }
                if in_flight == 0 {
                    return Ok(());
                }
                let wait = STREAM_HTTP_TIMEOUT.saturating_add(STREAM_HTTP_WAIT_SLACK);
                let (key, fetched) = mailbox::answer("BZEX01 startup ranges", &rx, wait)
                    .map_err(|_| stream_error_to_cli(&StreamDriverError::TransportTimedOut))?
                    .ok_or_else(|| stream_error_to_cli(&StreamDriverError::TransportFailed))?;
                let index = usize::try_from(key).map_err(|_| invalid_store_bundle())?;
                let span = ranges.get(index).ok_or_else(invalid_store_bundle)?;
                let body = match fetched {
                    Fetched::Answered { status: 206, body, .. } => body,
                    Fetched::Answered { status, .. } => return Err(stream_error_to_cli(&StreamDriverError::HttpStatus { status })),
                    Fetched::Failed(_) => return Err(stream_error_to_cli(&StreamDriverError::TransportFailed)),
                    Fetched::TimedOut => return Err(stream_error_to_cli(&StreamDriverError::TransportTimedOut)),
                };
                receive(span, body.as_slice())?;
                in_flight -= 1;
            }
        }
        for span in ranges {
            let wire = self.read(span.start_offset..span.end_offset, heap)
                .map_err(|error| error.into_cli(heap))?;
            receive(span, wire.as_slice())?;
        }
        Ok(())
    }
}

pub(crate) struct Bzex01StreamingSession<'a, 'c, D: Driver> {
    source: StoreBundleSource<'a, 'c>,
    lent: &'a Lent<D, StoreAlloc>,
    prefix: BundlePrefix<StoreAlloc>,
    complete: GuardedVec<'static, bool>,
    // Sorted by bundle index. Some(empty) also caches an entirely negative lookup.
    cold_profile: Option<BundlePages>,
    report: Bzex01StreamingReport,
    alloc: StoreAlloc,
    startup: usize,
    next_cold: usize,
}

impl<D: Driver> Bzex01StreamingSession<'_, '_, D> {
    fn report(&self) -> Bzex01StreamingReport {
        self.report
    }

    fn complete(&mut self, index: usize, downloaded: u64) -> Result<(), CliError> {
        let done = self.complete.get_mut(index).ok_or_else(invalid_store_bundle)?;
        self.report.segments_completed = self.report.segments_completed.checked_add(1).ok_or_else(invalid_store_bundle)?;
        *done = true;
        self.report.bytes_downloaded = self.report.bytes_downloaded.saturating_add(downloaded);
        if index >= self.startup {
            self.report.cold_bytes_fetched = self.report.cold_bytes_fetched.saturating_add(downloaded);
        }
        Ok(())
    }

    /// Fetches, verifies, and commits the exact segment required by a cold fault.
    fn fault_fill_cold_segment(&mut self, index: u32) -> Result<bool, CliError> {
        let index = usize::try_from(index).map_err(|_| invalid_store_bundle())?;
        if index < self.startup {
            return Err(invalid_store_bundle());
        }
        let &entry = self.prefix.entries.get(index).ok_or_else(invalid_store_bundle)?;
        if *self.complete.get(index).ok_or_else(invalid_store_bundle)? {
            return Ok(false);
        }
        let heap = self.alloc;
        let cached = profile_cmd::cached_bundle_segment(self.lent, &entry)
            .map_err(|error| error.into_cli(heap))?;
        // Keep the all-CAS path free of profile I/O. On the first cold miss,
        // own the remaining matching bytes so the lock and decoded registry
        // are released before any transport request or segment decode.
        if cached.is_none() && self.cold_profile.is_none() {
            let hits = BrandedAlloc::scope(heap, |alloc| {
                profile_cmd::with_profile(self.source.cx, self.source.profile_dir, alloc, |profile| {
                    let mut hits = BundlePages::new_in(heap);
                    for (candidate, &done) in self.prefix.entries.iter().zip(self.complete.iter()).skip(self.startup) {
                        if done {
                            continue;
                        }
                        if let Some(raw) = profile_cmd::profile_segment(profile, candidate) {
                            let mut bytes = with alloc = heap { Scratch::with_capacity(raw.len()) };
                            with alloc = heap { bytes.extend_from_slice(raw); }
                            hits.push((candidate.index, bytes));
                        }
                    }
                    Ok(hits)
                })
            }).map_err(|error| error.into_cli(heap))?;
            self.cold_profile = Some(hits);
        }
        let local = cached.or_else(|| {
            let hits = self.cold_profile.as_ref()?;
            let Ok(pos) = hits.binary_search_by_key(&entry.index, |(i, _)| *i) else { return None };
            hits.get(pos).map(|(_, bytes)| bytes.as_slice())
        });
        if let Some(raw) = local {
            entry.verify_raw(raw).map_err(|error| ProfileCliError::from(error).into_cli(heap))?;
            consume_bundle_segment(self.lent, entry, raw, None)
                .map_err(|error| error.into_cli(heap))?;
            self.report.fast_path_hits = self.report.fast_path_hits.checked_add(1)
                .ok_or_else(invalid_store_bundle)?;
            self.report.bytes_saved_via_range = self.report.bytes_saved_via_range.saturating_add(entry.wire_len);
        } else {
            let wire = self.source.read(entry.wire_offset..entry.wire_end(), heap)
                .map_err(|error| error.into_cli(heap))?;
            decode_bundle_segment(self.lent, entry, wire.as_slice(), heap, None)
                .map_err(|error| error.into_cli(heap))?;
        }
        if cached.is_none() {
            self.lent.commit().map_err(|error| ProfileCliError::from(error).into_cli(heap))?;
        }
        self.complete(index, if local.is_some() { 0 } else { entry.wire_len })?;
        Ok(true)
    }

    /// Completes one remaining cold segment from cache or transport while the child runs.
    fn step_background_cold_prefetch(&mut self) -> Result<bool, CliError> {
        while self.next_cold < self.prefix.entries.len() {
            let index = self.next_cold;
            let index = u32::try_from(index).map_err(|_| invalid_store_bundle())?;
            let fetched = self.fault_fill_cold_segment(index)?;
            self.next_cold += 1;
            if fetched {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn complete_cold_prefetch(&mut self) -> Result<(), CliError> {
        while self.step_background_cold_prefetch()? {}
        Ok(())
    }
}

type BundlePages = GuardedVec<'static, (u32, Scratch<'static, u8>)>;

fn decode_bundle_segment<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    entry: BundleDirEntry,
    wire: &[u8],
    heap: StoreAlloc,
    pages: Option<&mut BundlePages>,
) -> Result<(), ProfileCliError> {
    let raw = entry.decode_raw(wire, heap)?;
    consume_bundle_segment(lent, entry, raw.as_slice(), pages)
}

fn consume_bundle_segment<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    entry: BundleDirEntry,
    raw: &[u8],
    mut executable: Option<&mut BundlePages>,
) -> Result<(), ProfileCliError> {
    for row in profile_cmd::bundle_records(entry, raw)? {
        let (key, tag, payload) = row?;
        if tag != profile_cmd::EXECUTABLE_PAGE_TAG {
            continue;
        }
        let index = profile_cmd::executable_page_index(key, tag)
            .ok_or_else(|| ProfileCliError::Transport(StreamDriverError::InvalidStoreBundle))?;
        let pages = executable.as_deref_mut()
            .ok_or_else(|| ProfileCliError::Transport(StreamDriverError::InvalidStoreBundle))?;
        let mut bytes = with alloc = pages.alloc() { Scratch::new() };
        with alloc = pages.alloc() { bytes.try_extend_from_slice(payload) }
            .map_err(|_| ProfileCliError::Transport(StreamDriverError::AllocFailure))?;
        pages.try_push((index, bytes))
            .map_err(|_| ProfileCliError::Transport(StreamDriverError::AllocFailure))?;
    }
    profile_cmd::cache_verified_bundle_segment(lent, &entry, raw)
}

#[expect(clippy::too_many_arguments, reason = "explicit profile, transport, store and launch capabilities")]
fn run_bzex01_streaming_package<'id, D: Driver, T>(
    cx: &Cx,
    fs: &Fs,
    cwd: &str,
    profile_dir: &Dir<ReadWrite>,
    lent: &Lent<D, StoreAlloc>,
    name: &str,
    expected_prefix: Option<&[u8]>,
    target: &str,
    peers: &[ConfiguredSwarmPeer],
    transport: &mut HttpStreamTransport<'_>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    launch: impl FnOnce(&[u8], &mut Bzex01StreamingSession<'_, '_, D>) -> Result<T, CliError>,
) -> Result<(T, Bzex01StreamingReport), CliError> {
    let heap = *alloc.alloc();
    let mut source = StoreBundleSource { cx, fs, cwd, name, transport, profile_dir };
    let prefix = match expected_prefix {
        Some(signed) => {
            let length = u64::try_from(signed.len()).map_err(|_| invalid_store_bundle())?;
            let prefix = parse_bundle_prefix_checked(signed, None, StoreBundleLimits::DEFAULT, heap)
                .map_err(|_| invalid_store_bundle())?;
            // The authenticated directory already binds every extent digest.
            // Verify each local or remote extent against it before use.
            if prefix.dir_end != length {
                return Err(invalid_store_bundle());
            }
            prefix
        }
        None => profile_cmd::fetch_bundle_prefix(&mut |range| source.read(range, heap), heap)
            .map_err(|error| error.into_cli(heap))?,
    };
    if prefix.header.target.as_str() != target || prefix.entries.is_empty() {
        return Err(invalid_store_bundle());
    }
    // A zero startup count declares no partition, so verify every segment before launch.
    let startup = if prefix.header.startup_segments == 0 {
        prefix.entries.len()
    } else {
        usize::try_from(prefix.header.startup_segments).map_err(|_| invalid_store_bundle())?
    };
    let entries = prefix.entries.as_slice().get(..startup).ok_or_else(invalid_store_bundle)?;
    let mut pages = BundlePages::new_in(heap);
    let mut complete = GuardedVec::new_in(heap);
    complete.try_reserve(prefix.entries.len())
        .map_err(|_| stream_error_to_cli(&StreamDriverError::AllocFailure))?;
    for entry in entries {
        let hit = profile_cmd::cached_bundle_segment(lent, entry)
            .map_err(|error| error.into_cli(heap))?;
        if let Some(raw) = hit {
            entry.verify_raw(raw).map_err(|error| ProfileCliError::from(error).into_cli(heap))?;
            consume_bundle_segment(lent, *entry, raw, Some(&mut pages))
                .map_err(|error| error.into_cli(heap))?;
        }
        complete.push(hit.is_some());
    }
    // Avoid locking and decoding the entire installation profile on an all-CAS hit.
    if complete.contains(&false) {
        profile_cmd::with_profile(cx, profile_dir, alloc, |profile| {
            for (entry, done) in entries.iter().zip(complete.iter_mut()) {
                if *done {
                    continue;
                }
                if let Some(raw) = profile_cmd::profile_segment(profile, entry) {
                    entry.verify_raw(raw)?;
                    consume_bundle_segment(lent, *entry, raw, Some(&mut pages))?;
                    *done = true;
                }
            }
            Ok(())
        }).map_err(|error| error.into_cli(heap))?;
    }
    // The planner visits the directory once in order. Pair it with the exact
    // startup bitmap before appending cold slots.
    let mut startup_hits = complete.iter().copied().enumerate();
    let mut invalid_index = false;
    let plan = plan_missing_segment_ranges(entries, |entry| {
        match startup_hits.next() {
            Some((index, hit)) if usize::try_from(entry.index) == Ok(index) => hit,
            Some(_) | None => {
                invalid_index = true;
                false
            }
        }
    }, 0, heap).map_err(|_| invalid_store_bundle())?;
    if invalid_index || startup_hits.next().is_some() {
        return Err(invalid_store_bundle());
    }
    let mut report = Bzex01StreamingReport {
        #[cfg(all(test, feature = "fetch"))]
        cold_bytes_fetched_at_launch: 0,
        cold_bytes_fetched: 0,
        fast_path_hits: plan.cached_segments,
        #[cfg(all(test, feature = "fetch"))]
        bytes_fetched_shared: plan.range_fetch_bytes.saturating_sub(plan.missing_wire_bytes),
        bytes_saved_via_range: plan.bytes_saved_via_range,
        segments_completed: plan.cached_segments,
        #[cfg(all(test, feature = "fetch"))]
        segment_count: prefix.header.segment_count,
        #[cfg(feature = "fetch")]
        race_stats: RaceStats::ZERO,
        bytes_downloaded: 0,
    };
    let ranges = plan.ranges.as_slice();
    if source.transport.offline && source.is_http() && !ranges.is_empty() {
        return Err(stream_error_to_cli(&StreamDriverError::OfflineMiss));
    }
    // Peers address individual digests. Only a singleton plan can race a peer
    // without breaking up a merged request or serializing independent spans.
    #[cfg(feature = "fetch")]
    let race = match ranges {
        [span] if source.is_http() && !peers.is_empty() => match span.segment_indices.as_slice() {
            [index] => Some(*index),
            [] | [_, _, ..] => None,
        },
        [] | [_] | [_, _, ..] => None,
    };
    #[cfg(feature = "fetch")]
    let ranges: &[StartupRange] = if let Some(index) = race {
        let &entry = entries.get(index).ok_or_else(invalid_store_bundle)?;
        let done = complete.get_mut(index).ok_or_else(invalid_store_bundle)?;
        if *done {
            return Err(invalid_store_bundle());
        }
        let (raw, stats) = range_race::race_wire(source.transport, source.name, peers, entry)
            .map_err(|err| stream_error_to_cli(&err))?;
        consume_bundle_segment(lent, entry, raw.as_slice(), Some(&mut pages))
            .map_err(|error| error.into_cli(heap))?;
        record_race_stats(&mut report.race_stats, stats);
        *done = true;
        &[]
    } else {
        ranges
    };
    #[cfg(not(feature = "fetch"))]
    let _ = peers;
    source.read_startup_ranges(ranges, heap, |span, body| {
        for segment in span.split_response(entries, body).map_err(|_| invalid_store_bundle())? {
            let (index, entry, wire) = segment.map_err(|_| invalid_store_bundle())?;
            let done = complete.get_mut(index).ok_or_else(invalid_store_bundle)?;
            if *done {
                return Err(invalid_store_bundle());
            }
            decode_bundle_segment(lent, entry, wire, heap, Some(&mut pages))
                .map_err(|error| error.into_cli(heap))?;
            *done = true;
        }
        Ok(())
    })?;
    if complete.contains(&false) {
        return Err(invalid_store_bundle());
    }
    complete.resize(prefix.entries.len(), false);
    report.segments_completed = report.segments_completed.checked_add(plan.missing_segments).ok_or_else(invalid_store_bundle)?;
    report.bytes_downloaded = plan.range_fetch_bytes;
    let mut session = Bzex01StreamingSession {
        source, lent, prefix, complete, cold_profile: None, report, alloc: heap, startup, next_cold: startup,
    };
    lent.commit().map_err(|error| ProfileCliError::from(error).into_cli(heap))?;
    let binary = assemble_bundle_image(pages, session.prefix.header.executable_len, heap)?;
    if session.source.transport.offline && session.source.is_http() {
        // Detect an incomplete local bundle before starting a child with side effects.
        session.complete_cold_prefetch()?;
    }
    #[cfg(all(test, feature = "fetch"))]
    {
        session.report.cold_bytes_fetched_at_launch = session.report.cold_bytes_fetched;
    }
    // The launcher owns optional prefetch. Never retry a failed range after
    // the child exits, which would replace its status with a transport error.
    let result = launch(binary.as_slice(), &mut session)?;
    Ok((result, session.report()))
}

fn assemble_bundle_image(
    mut pages: BundlePages,
    executable_len: u64,
    heap: StoreAlloc,
) -> Result<Scratch<'static, u8>, CliError> {
    pages.sort_unstable_by_key(|(index, _)| *index);
    let mut binary = with alloc = heap { Scratch::new() };
    for (expected, (index, page)) in pages.iter().enumerate() {
        if u32::try_from(expected) != Ok(*index) || page.is_empty() {
            return Err(invalid_store_bundle());
        }
        with alloc = heap { binary.try_extend_from_slice(page.as_slice()) }
            .map_err(|_| stream_error_to_cli(&StreamDriverError::AllocFailure))?;
    }
    // Consecutive indices alone cannot distinguish a full image from its prefix.
    // The authenticated size covers executable pages in every partition.
    if binary.is_empty() || u64::try_from(binary.len()) != Ok(executable_len) {
        return Err(invalid_store_bundle());
    }
    Ok(binary)
}

// A held descriptor pins the inode until the child exits, including when an
// interpreter reopens a script by name. Neither launch path resolves the cache name.
#[cfg(unix)]
struct PinnedExecutable {
    file: blaze_sys::posix::io::OwnedFd,
    program: FixedString<96>,
    stamp: bstd::fs::Stamp,
}

#[cfg(unix)]
impl PinnedExecutable {
    fn checked_path(&self) -> Result<&str, CliError> {
        if executable_stamp(self.file.fd())? != self.stamp {
            return Err(invalid_store_bundle());
        }
        self.program.text().map_err(|_| invalid_store_bundle())
    }
}

#[cfg(unix)]
fn executable_stamp(fd: blaze_sys::Fd) -> Result<bstd::fs::Stamp, CliError> {
    use blaze_sys::posix::proc::{S_IFMT, S_IFREG, stat_fd};

    let stat = stat_fd(fd).map_err(|_| invalid_store_bundle())?;
    if stat.st_mode & S_IFMT != S_IFREG || stat.st_ino == 0 || stat.st_nlink > 1 {
        return Err(invalid_store_bundle());
    }
    #[cfg(target_os = "linux")]
    let dev = stat.st_dev;
    #[cfg(target_os = "macos")]
    let dev = u64::from(u32::from_ne_bytes(stat.st_dev.to_ne_bytes()));
    let bits = |value: i64| u64::from_ne_bytes(value.to_ne_bytes());
    let ns = |s: i64, n: i64| bits(s).wrapping_mul(1_000_000_000).wrapping_add(bits(n));
    Ok(bstd::fs::Stamp {
        dev,
        ino: stat.st_ino,
        len: u64::try_from(stat.st_size).map_err(|_| invalid_store_bundle())?,
        modified_ns: if stat.st_mtime < 0 {
            0
        } else {
            bits(stat.st_mtime).saturating_mul(1_000_000_000)
                .saturating_add(bits(stat.st_mtime_nsec))
        },
        changed_ns: ns(stat.st_ctime, stat.st_ctime_nsec),
    })
}

#[cfg(unix)]
fn verify_open_executable(fd: blaze_sys::Fd, expected: &[u8]) -> Result<bstd::fs::Stamp, CliError> {
    let before = executable_stamp(fd)?;
    if usize::try_from(before.len) != Ok(expected.len()) {
        return Err(invalid_store_bundle());
    }
    let mut scratch = [0; 16384];
    let mut at = 0;
    while at < expected.len() {
        let len = scratch.len().min(expected.len() - at);
        let offset = u64::try_from(at).map_err(|_| invalid_store_bundle())?;
        let buf = scratch.get_mut(..len).ok_or_else(invalid_store_bundle)?;
        let n = blaze_sys::posix::io::pread(fd, buf, offset)
            .map_err(|_| invalid_store_bundle())?;
        let end = at.checked_add(n).ok_or_else(invalid_store_bundle)?;
        let read = buf.get(..n).ok_or_else(invalid_store_bundle)?;
        if n == 0 || expected.get(at..end) != Some(read) {
            return Err(invalid_store_bundle());
        }
        at = end;
    }
    if executable_stamp(fd)? != before {
        return Err(invalid_store_bundle());
    }
    Ok(before)
}

// Linux needs no named publication or reusable receipt. Seal first, then
// authenticate exactly the object the kernel will execute.
#[cfg(target_os = "linux")]
fn sealed_executable(bytes: &[u8]) -> Result<PinnedExecutable, CliError> {
    use blaze_sys::posix::io::{MemfdExec, MemfdFlags, Seals, add_seals, memfd_create, probe_memfd_exec, write};
    use blaze_sys::posix::proc::change_mode;

    let failed = |_| stream_error_to_cli(&StreamDriverError::LaunchFailed);
    let flags = MemfdFlags::CLOSE_ON_EXEC.with(MemfdFlags::ALLOW_SEALING);
    let flags = match probe_memfd_exec().map_err(failed)? {
        MemfdExec::Supported => flags.with(MemfdFlags::EXEC),
        MemfdExec::LegacyKernel => flags,
        MemfdExec::Denied(error) => return Err(failed(error)),
    };
    let file = memfd_create(blaze_sys::Path::new(c"blaze-bundle"), flags).map_err(failed)?;
    let fd = file.fd();
    let mut remaining = bytes;
    while !remaining.is_empty() {
        let n = write(fd, remaining).map_err(failed)?;
        if n == 0 {
            return Err(invalid_store_bundle());
        }
        remaining = remaining.get(n..).ok_or_else(invalid_store_bundle)?;
    }
    change_mode(fd, 0o500).map_err(failed)?;
    add_seals(fd, Seals::WRITE.with(Seals::GROW).with(Seals::SHRINK).with(Seals::SEAL)).map_err(failed)?;
    let stamp = verify_open_executable(fd, bytes)?;
    let mut program = FixedString::new();
    // The parent keeps its CLOEXEC descriptor through wait, even for shebangs.
    let _ = program.str("/proc/").int(blaze_sys::linux::getpid()).str("/fd/").int(fd.raw());
    Ok(PinnedExecutable { file, program, stamp })
}

#[cfg(target_os = "macos")]
fn with_private_executable<T>(
    home: &str,
    bytes: &[u8],
    launch: impl FnOnce(&PinnedExecutable) -> Result<T, CliError>,
) -> Result<T, CliError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, getentropy, openat, write};
    use blaze_sys::posix::proc::{Unlink, change_mode, unlink_at};

    // Never reuse a cache inode. Even chmod cannot revoke an existing writer.
    // Create without access permissions and grant only read/execute after writing.
    let failed = |_| stream_error_to_cli(&StreamDriverError::LaunchFailed);
    let mut nonce = [0; 16];
    getentropy(&mut nonce).map_err(failed)?;
    let mut hex = [0; 32];
    let mut name = FixedString::<96>::new();
    let _ = name.str(".blaze-exec-").str(blaze_hex::encode_array_str::<16, 32>(&nonce, &mut hex));
    let mut base = [0; 4096];
    let directory = blaze_sys::Path::in_buffer(home.as_bytes(), &mut base).map_err(failed)?;
    let dir = openat(CWD, directory, OpenFlags::READ.with(OpenFlags::DIRECTORY).with(OpenFlags::CLOSE_ON_EXEC), 0)
        .map_err(failed)?;
    let mut buffer = [0; 96];
    let path = blaze_sys::Path::in_buffer(name.as_str().as_bytes(), &mut buffer).map_err(failed)?;
    let flags = OpenFlags::CLOSE_ON_EXEC.with(OpenFlags::NO_FOLLOW);
    let writer = openat(dir.fd(), path, flags.with(OpenFlags::CREATE).with(OpenFlags::EXCLUSIVE).with(OpenFlags::WRITE), 0)
        .map_err(failed)?;
    let result = (|| {
        let fd = writer.fd();
        let mut remaining = bytes;
        while !remaining.is_empty() {
            let n = write(fd, remaining).map_err(failed)?;
            if n == 0 {
                return Err(invalid_store_bundle());
            }
            remaining = remaining.get(n..).ok_or_else(invalid_store_bundle)?;
        }
        change_mode(fd, 0o500).map_err(failed)?;
        let original = executable_stamp(fd)?;
        // Keep the inode live across the handoff to the read-only descriptor.
        // Darwin volfs also pins interpreter reopens independently of the name.
        let mut program = FixedString::new();
        let _ = program.str("/.vol/").int(original.dev).str("/").int(original.ino);
        let mut lookup = [0; 96];
        let volume_path = blaze_sys::Path::in_buffer(program.as_str().as_bytes(), &mut lookup).map_err(failed)?;
        let file = openat(CWD, volume_path, flags.with(OpenFlags::READ).with(OpenFlags::NONBLOCK), 0)
            .map_err(failed)?;
        drop(writer);
        let stamp = verify_open_executable(file.fd(), bytes)?;
        if stamp.dev != original.dev || stamp.ino != original.ino {
            return Err(invalid_store_bundle());
        }
        launch(&PinnedExecutable { file, program, stamp })
    })();
    if let Err(why) = unlink_at(dir.fd(), path, Unlink::File) {
        let mut msg = FixedString::<256>::new();
        let _ = msg.str("failed to unlink private executable ").str(name.as_str())
            .str(": ").str(why.what()).str(" (errno ").int(why.raw()).str(")");
        if let Err(error) = result {
            bstd::error::ignored(error, Ignore::UnlinkFailureWins);
        }
        return Err(CliError::Prebuilt(msg));
    }
    result
}

#[expect(clippy::too_many_arguments, reason = "explicit command capabilities and stream coordinates")]
fn execute_store_bundle<D: Driver>(
    watch: &dyn blaze_screen::Watch,
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    err: &Out,
    user_home: &str,
    flags: &crate::Flags<'_>,
    source: &str,
    signed_prefix: Option<&[u8]>,
    target: &str,
    command: &str,
    peers: &[ConfiguredSwarmPeer],
    transport: &mut HttpStreamTransport<'_>,
    lent: &Lent<D, StoreAlloc>,
    frame: &Frame,
) -> Result<(Status, StreamedPrebuiltReport), CliError> {
    let root = crate::store::HomeRoot::from_env(env)?
        .ok_or_else(|| CliError::Store(crate::store::StoreFailure::NoHome))?;
    let home = crate::store::Home::of(cx, fs, Some(root))?;
    let heap = transport.alloc;
    let profile = profile_cmd::open_profile_dir(cx, &home).map_err(|error| error.into_cli(heap))?;
    let cwd = profile_cmd::profile_cwd(cx, env)?;
    let peer_count = u32::try_from(peers.len()).map_err(|_| CliError::Usage("too many prebuilt peers"))?;
    let mut image_len = 0;
    let (status, report) = BrandedAlloc::scope(heap, |alloc| {
        run_bzex01_streaming_package(
            cx, fs, cwd.as_str(), &profile, lent, source, signed_prefix, target, peers, transport, alloc,
            |bytes, cold| {
                image_len = u64::try_from(bytes.len()).map_err(|_| invalid_store_bundle())?;
                let mut launch = |program: LaunchProgram<'_>| {
                    watch.see(blaze_screen::Step::Started);
                    launch_verified_executable_during(
                        cx, fs, env, host, user_home, flags, program, command, frame,
                        || {
                            // The child is running independently while the parent services cold ranges.
                            if let Err(error) = cold.complete_cold_prefetch() {
                                let message = blaze_own::text::format(frame, core::format_args!("could not finish downloading the program: {error}"));
                                let told = crate::write_run_diagnostic(cx, err, env, flags.view, flags.color, message.as_str());
                                bstd::error::ignored(error, Ignore::ChildStatusWins);
                                if let Err(unsaid) = told {
                                    bstd::error::ignored(unsaid, Ignore::ChildStatusWins);
                                }
                            }
                        },
                    )
                };
                if cx.is_simulated() {
                    use blaze_ids::extent::{ExtentKind, ExtentRef, STORE_EXTENT_ALIGNMENT};
                    let digest = ExtentRef::new(ExtentKind::Executable, STORE_EXTENT_ALIGNMENT, bytes).id.0;
                    let mut hex = [0; 64];
                    let encoded = blaze_hex::encode_array_str::<32, 64>(&digest, &mut hex);
                    let mut leaf = FixedString::<96>::new();
                    let _ = leaf.str("run-bin-").str(encoded);
                    let path = Path::new(leaf.as_str())?;
                    let mut relative = FixedString::<112>::new();
                    let _ = relative.str("profile/").str(leaf.as_str());
                    let executable = root.format_subpath(relative.as_str(), frame);
                    profile.publish_synced(cx, &path, Content::bytes(bytes))?;
                    return launch(LaunchProgram::Path(executable.as_str()));
                }
                with_pinned_executable(user_home, bytes, launch)
            },
        )
    })?;
    let launch_mode = if report.bytes_downloaded == report.cold_bytes_fetched {
        LaunchMode::DirectMmap
    } else {
        LaunchMode::StreamingStartup
    };
    Ok((status, StreamedPrebuiltReport {
        launch_mode,
        chunks_verified: report.segments_completed,
        bytes_downloaded: report.bytes_downloaded,
        bytes_from_local_store: 0,
        peer_count,
        total_binary_bytes: image_len,
    }))
}

#[expect(clippy::too_many_arguments, reason = "explicit command capabilities and stream coordinates")]
pub(crate) fn execute_bzex01<D: Driver>(
    cx: &Cx,
    fs: &Fs,
    env: &Env,
    host: &Host,
    err: &Out,
    home: &str,
    flags: &crate::Flags<'_>,
    source: &str,
    peers: &[ConfiguredSwarmPeer],
    transport: &mut HttpStreamTransport<'_>,
    lent: &Lent<D, StoreAlloc>,
    frame: &Frame,
) -> Result<Status, CliError> {
    let command = flags.select.bin.unwrap_or("blaze-bundle");
    transport.offline = flags.offline;
    execute_store_bundle(
        &blaze_screen::Unwatched, cx, fs, Some(env), host, err, home, flags, source, None,
        host_target_triple(), command, peers, transport, lent, frame,
    ).map(|(status, _)| status)
}

fn with_pinned_executable(
    home: &str,
    bytes: &[u8],
    launch: impl FnOnce(LaunchProgram<'_>) -> Result<Status, CliError>,
) -> Result<Status, CliError> {
    #[cfg(target_os = "linux")]
    {
        let _ = home;
        let pinned = sealed_executable(bytes)?;
        launch(LaunchProgram::Pinned(&pinned))
    }
    #[cfg(target_os = "macos")]
    {
        with_private_executable(home, bytes, |pinned| launch(LaunchProgram::Pinned(pinned)))
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let _ = (home, bytes, launch);
        Err(stream_error_to_cli(&StreamDriverError::LaunchFailed))
    }
}

/// Streams and launches the verified image with a remote capability manifest.
/// The grants are enforced by cooperating runtimes. Spawner::start does not
/// install a kernel sandbox for arbitrary native code.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and verified launch plan at command edge (rule 75)")]
pub(crate) fn execute_verified_prebuilt<D: Driver>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    err: &Out,
    home_str: Option<&str>,
    flags: &crate::Flags<'_>,
    watch: &dyn blaze_screen::Watch,
    artifact: &VerifiedPrebuiltArtifact,
    plan: &VerifiedStreamPlan,
    peers: &[ConfiguredSwarmPeer],
    transport: &mut HttpStreamTransport<'_>,
    chunk_store: &mut LocalCasChunkStore<'_, D>,
    frame: &Frame,
) -> Result<(Status, StreamedPrebuiltReport), CliError> {
    let Some(home) = home_str else {
        return Err(stream_error_to_cli(&StreamDriverError::LaunchFailed));
    };
    transport.offline = flags.offline;
    if plan.stream_mode == PrebuiltStreamMode::StoreBundleBzex01 {
        if plan.payload_url.is_empty() {
            return Err(invalid_store_bundle());
        }
        let (header, signed_prefix) = chunk_store.get_envelope(&plan.cas_envelope_key)
            .map_err(|err| stream_error_to_cli(&err))?
            .ok_or_else(|| stream_error_to_cli(&StreamDriverError::ChunkStoreFailed))?;
        if header.stream_mode != plan.stream_mode || header.payload_url != plan.payload_url
            || !ct_eq_32(&blaze_ids::b3::hash(signed_prefix), &artifact.bundle_blake3().0)
        {
            return Err(stream_error_to_cli(&StreamDriverError::InvalidPrebuiltEnvelope));
        }
        return execute_store_bundle(
            watch, cx, fs, env, host, err, home, flags, plan.payload_url.as_str(), Some(signed_prefix),
            artifact.target_triple(), artifact.bin(), peers, transport, chunk_store.lent, frame,
        );
    }
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();

    BrandedAlloc::scope(alloc, |ba| {
        let mut binary_bytes = with alloc = alloc { Scratch::new() };
        let (executable, report) = stream_and_verify_prebuilt_payload(
            artifact,
            plan,
            peers,
            transport,
            chunk_store,
            &mut binary_bytes,
            ba,
        ).map_err(|error| stream_error_to_cli(&error))?;
        if executable.is_empty() {
            return Err(stream_error_to_cli(&StreamDriverError::BundleEmptyArtifact));
        }

        watch.see(blaze_screen::Step::Started);
        let status = launch_verified_executable(
            cx, fs, env, host, home, flags, executable, artifact.bin(), frame,
        )?;
        Ok((status, report))
    })
}

#[expect(clippy::too_many_arguments, reason = "explicit launch capabilities")]
pub(crate) fn launch_verified_executable(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    home: &str,
    flags: &crate::Flags<'_>,
    bytes: &[u8],
    arg0: &str,
    frame: &Frame,
) -> Result<Status, CliError> {
    let launch = |program: LaunchProgram<'_>| {
        launch_verified_executable_during(cx, fs, env, host, home, flags, program, arg0, frame, || {})
    };
    if cx.is_simulated() {
        let digest = blaze_ids::b3::hash(bytes);
        let mut hex = [0; 64];
        let leaf = blaze_hex::encode_array_str::<32, 64>(&digest, &mut hex);
        let dir = fs
            .home(cx, home, &Path::new(PREBUILT_BINS_DIR)?)
            .map_err(|_: HomeError| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
        dir.publish_synced(cx, &Path::new(leaf)?, Content::bytes(bytes))?;
        let mut path = FixedString::<512>::new();
        let _ = path.str(home.trim_end_matches('/')).str("/").str(PREBUILT_BINS_DIR).str("/").str(leaf);
        return launch(LaunchProgram::Path(path.text().map_err(|_| invalid_store_bundle())?));
    }
    with_pinned_executable(home, bytes, launch)
}

enum LaunchProgram<'a> {
    Path(&'a str),
    #[cfg(unix)]
    Pinned(&'a PinnedExecutable),
}

/// The runtime grant wire is separate from the attenuated BLZCAP01 policy.
/// Without a proof that a grant is within the inherited ceiling, only the
/// empty wire is safe to pass alongside that ceiling.
fn checked_prebuilt_grants<'a>(
    inherited: Option<&str>,
    wire: Option<&'a str>,
) -> Result<&'a str, CliError> {
    let wire = wire.ok_or_else(|| CliError::Text { what: "missing remote prebuilt grants" })?;
    if inherited == Some("") {
        return Err(CliError::Text { what: "empty inherited BLAZE_CAP_MANIFEST path" });
    }
    if inherited.is_some() && wire.as_bytes() != crate::grant_spec::VERSION_PREFIX {
        return Err(CliError::Text {
            what: "cannot verify prebuilt --grant or --grants against inherited BLAZE_CAP_MANIFEST",
        });
    }
    Ok(wire)
}

#[expect(clippy::too_many_arguments, reason = "explicit launch capabilities")]
fn launch_verified_executable_during(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    home: &str,
    flags: &crate::Flags<'_>,
    program: LaunchProgram<'_>,
    arg0: &str,
    frame: &Frame,
    while_running: impl FnOnce(),
) -> Result<Status, CliError> {
    // Supply only explicit capability variables, never the ambient environment.
    let inherited_cap = crate::env_var(env, crate::cap_sandbox::BLAZE_CAP_MANIFEST_VAR)?;
    let grants_erased = blaze_own::Erased::new(frame);
    let grants_wire = crate::program::encode_grants_wire(flags, true, grants_erased.handle())?;
    let wire = checked_prebuilt_grants(inherited_cap, grants_wire.as_ref().map(|wire| wire.0.as_str()))?;
    let cap_flags = crate::cap_sandbox::CapCliFlags {
        allow_read: flags.cap_allow_read.as_slice(),
        allow_write: flags.cap_allow_write.as_slice(),
        allow_net: flags.cap_allow_net.as_slice(),
        allow_env: flags.cap_allow_env.as_slice(),
        allow_run: flags.cap_allow_run.as_slice(),
        allow_all: flags.cap_allow_all,
    };
    let caps_rel = Path::new(PREBUILT_CAPS_DIR)
        .map_err(|_: BstdPathError| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
    let caps_dir = fs
        .home(cx, home, &caps_rel)
        .map_err(|_: HomeError| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
    let caps_abs = blaze_own::text::format(frame, core::format_args!("{}/{PREBUILT_CAPS_DIR}", home.trim_end_matches('/')));
    let cap_paths = crate::cap_sandbox::materialize_cap_launch_paths(
        cx,
        fs,
        &caps_dir,
        caps_abs.as_str(),
        inherited_cap,
        crate::cap_sandbox::CapRunKind::RemoteRun,
        cap_flags,
        true,
        frame,
    )
    .map_err(|e| crate::cap_sandbox::to_cli_error(&e))?;
    let mut launch_env = GuardedVec::new_in(frame.arena().alloc());
    crate::cap_sandbox::apply_cap_env(&mut launch_env, cap_paths);

    launch_env.push((crate::grant_spec::VAR, frame.alloc_str(wire)));

    // Spawn the verified executable with inherited stdio via `bstd::procs::Spawner` and wait!
    let spawner = host
        .spawner()
        .map_err(|_| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
    let spec = bstd::procs::RunSpec {
        program: match program {
            LaunchProgram::Path(path) => path,
            #[cfg(unix)]
            LaunchProgram::Pinned(pinned) => pinned.checked_path()?,
        },
        arg0: Some(arg0),
        args: flags.program.as_slice(),
        env: launch_env.as_slice(),
        dir: ".",
        streams: bstd::procs::Streams::INHERIT,
        own_group: false,
        parent_death: bstd::procs::ParentDeath::STRONGEST,
    };
    let held = bstd::procs::ForegroundGuard::enter()
        .map_err(|_| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
    let bstd::procs::Started { mut child, pipes: _ } = spawner
        .start(cx, &spec)
        .map_err(|_| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
    while_running();
    let exit = loop {
        match child
            .wait(bstd::Deadline::NEVER)
            .map_err(|_| stream_error_to_cli(&StreamDriverError::LaunchFailed))?
        {
            bstd::procs::Waited::Ended(exit) => break exit,
            bstd::procs::Waited::Running(still) => child = still,
        }
    };
    drop(held);
    Ok(Status(crate::run_parent::status_of(exit)))
}

#[cfg(test)]
mod tests {
    #[cfg(feature = "fetch")]
    use super::{
        BundlePages, CasNamespace, Content, Durable, Duration, Frame, HttpStreamTransport,
        LivePrebuiltDecision, LocalCasChunkStore, Path, PrebuiltEnvelopeHeader, PrebuiltStreamMode,
        Status, StoreBundleLimits, assemble_bundle_image, copy_fixed_url, emit_stream_bundle_to_dir,
        encode_prebuilt_envelope, execute_verified_prebuilt, host_target_triple,
        parse_bundle_prefix_checked, profile_cmd, resolve_for_run, run_bzex01_streaming_package,
        stream_and_verify_prebuilt_payload,
    };
    #[cfg(target_os = "linux")]
    use super::sealed_executable;
    #[cfg(target_os = "macos")]
    use super::with_private_executable;
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    use super::verify_open_executable;
    use super::{
        Alloc, ArtifactKind, AttestedBuildManifest, AttestedManifestInput, BootStreamSession,
        BrandedAlloc, ByteRange, CapVec, ChunkSource, CliError, Descriptor, DropWith, EntryKind,
        FaultResolution, FetchOutcome, FixedString, IX_REGISTRY_DEFAULT_URL, LaunchMode,
        LinearGuard, LocalCompileReason, MAX_URL_BYTES, MinimalEntry, MonorepoIndex,
        OidcSlsaAttestation, OidcSlsaInput, PeerId, PeerStats, PgoSlotWeight, PrebuiltPolicy,
        PrebuiltResolveError, PrebuiltRunDecision, PrebuiltRunError, PrebuiltSource,
        PrebuiltTargetInput, PrebuiltTargetSpec, RunTargetKind, Scratch, SlotPayload, StreamAction,
        StreamChunkStore, StreamDriverError, StreamExecDriver, StreamExecError, StreamLaunchReady,
        StreamTransport, UnattestedReason, Writes, checked_prebuilt_grants, classify_run_target,
        classify_run_target_with_origin, collect_configured_peers, decode_monorepo_index,
        encode_boot_stream, encode_monorepo_index, format_boot_stream_url,
        resolve_prebuilt_with_probes, to_cli_error,
    };
    use blaze_fetch::attested::{
        GITHUB_OIDC_ISSUER, SLSA_PROVENANCE_PREDICATE_V1, compute_slsa_predicate_digest,
    };
    use blaze_fetch::digest::{Algo, Hashed};

    #[test]
    fn prebuilt_runtime_grants_cannot_bypass_an_inherited_ceiling() {
        let parent = Some("/parent.blzcap");
        bstd::test::assert_err(checked_prebuilt_grants(None, None));
        bstd::test::assert_err(checked_prebuilt_grants(Some(""), Some("1:")));
        bstd::test::assert_err(checked_prebuilt_grants(parent, Some("1:all")));
        bstd::test::assert_err(checked_prebuilt_grants(parent, Some("1:fs=/")));
        assert_eq!(checked_prebuilt_grants(parent, Some("1:")).expect("deny all"), "1:");
        assert_eq!(checked_prebuilt_grants(None, Some("1:time")).expect("explicit grant"), "1:time");
    }

    #[cfg(feature = "fetch")]
    use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    #[cfg(feature = "fetch")]
    use std::io::{Read as _, Write as _};
    #[cfg(feature = "fetch")]
    use std::net::{TcpListener, TcpStream};
    #[cfg(feature = "fetch")]
    use std::sync::Arc;

    #[cfg(target_os = "linux")]
    #[test]
    fn sealed_bundle_rejects_overwrite_and_truncation() {
        use blaze_sys::posix::io::{ftruncate, pwrite};

        let pinned = sealed_executable(b"good").expect("sealed launch image");
        assert!(pwrite(pinned.file.fd(), b"evil", 0).is_err());
        assert!(ftruncate(pinned.file.fd(), 0).is_err());
        assert_eq!(std::fs::read(pinned.checked_path().expect("pinned")).expect("read memfd"), b"good");
        assert!(verify_open_executable(pinned.file.fd(), b"evil").is_err());
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn retained_cache_writer_cannot_change_the_private_image() {
        use std::os::unix::fs::FileExt as _;

        let dir = blaze_core::temp::TempDir::for_test("blaze-bundle-private-");
        let cache = std::fs::File::create(dir.path().join("cached-image")).expect("cache writer");
        cache.write_all_at(b"good", 0).expect("publish cache image");
        with_private_executable(dir.path().to_str().expect("path"), b"good", |pinned| {
            cache.write_all_at(b"evil", 0).expect("mutate through retained writer");
            assert_eq!(std::fs::read(pinned.checked_path()?).expect("private image"), b"good");
            cache.set_len(0).expect("truncate cache image");
            verify_open_executable(pinned.file.fd(), b"good")?;
            Ok(())
        }).expect("launch private image");
    }

    #[cfg(feature = "fetch")]
    #[test]
    fn bzex01_fetches_merged_spans_concurrently_and_defers_bad_cached_cold_bytes() {
        use blaze_cas::plain::{Settings, seal_segment};
        use blaze_ids::ContentId;
        use blaze_keyed::exec::RecordRef;
        use blaze_own::Share as _;
        use blaze_remote::store_bundle::{StoreBundleMeta, pack_startup_store_bundle};
        use crate::store::plain_place::{self, Facts};
        use std::io::{BufRead, BufReader};

        let heap = blaze_own::testing::heap();
        let namespace = CasNamespace::PUBLIC;
        let page = |index: u32, payload: &[u8]| {
            let mut key = [0; 32];
            key[..8].copy_from_slice(b"BZEXE001");
            key[28..].copy_from_slice(&index.to_be_bytes());
            let record = RecordRef { key: ContentId(key), tag: profile_cmd::EXECUTABLE_PAGE_TAG };
            let mut raw = std::vec::Vec::new_in(heap.alloc());
            seal_segment(namespace, &[(record, payload)], &mut raw).expect("seal page");
            raw
        };
        let cold = |id: u8| {
            let mut raw = std::vec::Vec::new_in(heap.alloc());
            let record = RecordRef { key: ContentId([id; 32]), tag: blaze_keyed::kind::Tag(3) };
            seal_segment(namespace, &[(record, &b"cold"[..])], &mut raw).expect("seal cold segment");
            raw
        };
        let mut bundle = blaze_own::Vec::new_in(heap.alloc());
        // A perfectly consecutive startup prefix must not launch if the last
        // executable page was assigned to the cold partition.
        pack_startup_store_bundle(
            StoreBundleMeta { namespace, toolchain: "stable", target: SAMPLE_TARGET, cfg: "default" },
            &[&page(0, b"a"), &page(1, b"bc")], 1, &mut bundle, heap.alloc(),
        ).expect("pack split executable");
        let split = parse_bundle_prefix_checked(bundle.as_slice(), None, StoreBundleLimits::DEFAULT, heap.alloc())
            .expect("split prefix");
        assert_eq!(split.header.executable_len, 3);
        let mut partial = BundlePages::new_in(heap.alloc());
        let mut first = with alloc = heap.alloc() { Scratch::new() };
        with alloc = heap.alloc() { first.push(b'a'); }
        partial.push((0, first));
        bstd::test::assert_err(assemble_bundle_image(partial, split.header.executable_len, heap.alloc()));
        pack_startup_store_bundle(
            StoreBundleMeta { namespace, toolchain: "stable", target: SAMPLE_TARGET, cfg: "default" },
            &[&page(0, b"a"), &page(1, b"b"), &page(2, b"c"), &page(3, b"d"), &page(4, b"ef"),
              &cold(9), &cold(10), &cold(11)],
            5, &mut bundle, heap.alloc(),
        ).expect("pack startup pages");
        let prefix = parse_bundle_prefix_checked(bundle.as_slice(), None, StoreBundleLimits::DEFAULT, heap.alloc())
            .expect("bundle prefix");
        let start = usize::try_from(prefix.dir_end).expect("prefix length");
        let middle = prefix.entries[2];
        let left = usize::try_from(middle.wire_offset).expect("cached start");
        let right = usize::try_from(middle.wire_end()).expect("cached end");
        let end = usize::try_from(prefix.entries[5].wire_offset).expect("cold boundary");
        let cold_ranges = [6usize, 7].map(|i| {
            let entry = prefix.entries[i];
            (usize::try_from(entry.wire_offset).expect("start"), usize::try_from(entry.wire_end()).expect("end"))
        });
        let listener = TcpListener::bind("127.0.0.1:0").expect("range listener");
        let url = std::format!("http://{}/bundle", listener.local_addr().expect("address"));
        let wire = bundle.as_slice().to_vec();
        let server = std::thread::spawn(move || {
            let request = || {
                let (mut socket, _) = listener.accept().expect("range connection");
                let mut input = BufReader::new(&mut socket);
                let mut line = std::string::String::new();
                let mut found = None;
                loop {
                    line.clear();
                    assert_ne!(input.read_line(&mut line).expect("request header"), 0);
                    if line == "\r\n" { break; }
                    if let Some((name, value)) = line.split_once(':')
                        && name.eq_ignore_ascii_case("range")
                    {
                        let (first, last) = value.trim().strip_prefix("bytes=").expect("range").split_once('-').expect("bounds");
                        found = Some((first.parse::<usize>().expect("first"), last.parse::<usize>().expect("last") + 1));
                    }
                }
                drop(input);
                (socket, found.expect("range header"))
            };
            let send = |mut socket: TcpStream, (first, limit): (usize, usize)| {
                let head = std::format!(
                    "HTTP/1.1 206 Partial Content\r\nContent-Length: {}\r\nContent-Range: bytes {first}-{}/{}\r\nConnection: close\r\n\r\n",
                    limit - first, limit - 1, wire.len(),
                );
                socket.write_all(head.as_bytes()).expect("response headers");
                socket.write_all(&wire[first..limit]).expect("response body");
            };
            // Neither range gets a response until both are in flight.
            let (a, first) = request();
            let (b, second) = request();
            let mut spans = [first, second];
            spans.sort_unstable();
            assert_eq!(spans, [(start, left), (right, end)]);
            send(b, second);
            send(a, first);
            for expected in cold_ranges {
                let (socket, range) = request();
                assert_eq!(range, expected);
                send(socket, range);
            }
        });
        let temp = blaze_core::temp::TempDir::for_test("blaze-merged-startup-");
        let io = bstd::test::native(temp.path()).expect("native world");
        let cx = io.cx(core::time::Duration::from_secs(15), bstd::mem::TASK_FRAME).expect("context");
        let fs = io.need_fs().expect("filesystem");
        let clock = io.need_clock().expect("clock");
        let root = fs.root();
        let profile = root.make_dir(&cx, &Path::new("profile").expect("path"), Durable::Yes).expect("profile");
        let driver = root.lend(&Path::new("store").expect("store path"));
        let cfg = plain_place::config(driver.dir().share(), &Settings::default(), Facts { boot: Some(1), nonce: 3704 }, heap.alloc());
        let lent = plain_place::open(driver, cfg, heap.alloc()).expect("store");
        let cached = &bundle.as_slice()[left..right];
        let raw = middle.decode_raw(cached, heap.alloc())
            .expect("verify middle page");
        profile_cmd::cache_verified_bundle_segment(&lent, &middle, raw.as_slice()).expect("cache middle page");
        // Deliberately inject corrupt storage under the genuine cold key.
        profile_cmd::cache_verified_bundle_segment(&lent, &prefix.entries[5], b"corrupt").expect("inject corruption");
        lent.commit().expect("commit fixture");
        let mut transport = HttpStreamTransport::new(&clock, heap);
        BrandedAlloc::scope(heap.alloc(), |alloc| {
            let mut launched = false;
            let result = run_bzex01_streaming_package(
                &cx, &fs, "/", &profile, &lent, &url, Some(&bundle.as_slice()[..start]),
                SAMPLE_TARGET, &[], &mut transport, alloc,
                |image, session| {
                    launched = true;
                    assert_eq!(image, b"abcdef");
                    assert_eq!(session.report().segments_completed, 5);
                    assert_eq!(session.report().fast_path_hits, 1);
                    assert_eq!(session.report().bytes_downloaded, u64::try_from(left - start + end - right).expect("span bytes"));
                    bstd::test::assert_err(session.fault_fill_cold_segment(5));
                    assert!(session.cold_profile.is_none());
                    assert!(session.fault_fill_cold_segment(6).expect("first cold miss"));
                    // The first miss captured an empty profile. A second lookup
                    // would try to decode this deliberately invalid replacement.
                    profile.publish_synced(&cx, &Path::new("profile.bzex01").expect("path"), Content::bytes(b"invalid"))
                        .expect("replace profile");
                    assert!(session.fault_fill_cold_segment(7).expect("second miss must reuse profile snapshot"));
                    bstd::test::assert_err(session.complete_cold_prefetch());
                    Ok(Status(2))
                },
            );
            assert!(launched);
            assert!(result.expect("prefetch cannot mask the child's status").0 == Status(2));
        });
        server.join().expect("only merged startup and cold requests");

        // The server has exited and the installation profile is invalid. A
        // complete CAS hit must still launch, while corrupt cold bytes must
        // fail before the offline child can have any side effects.
        transport.offline = true;
        BrandedAlloc::scope(heap.alloc(), |alloc| {
            let result = run_bzex01_streaming_package(
                &cx, &fs, "/", &profile, &lent, &url, Some(&bundle.as_slice()[..start]),
                SAMPLE_TARGET, &[], &mut transport, alloc,
                |_, _| -> Result<(), CliError> { panic!("corrupt offline bundle launched") },
            );
            bstd::test::assert_err(result);
            pack_startup_store_bundle(
                StoreBundleMeta { namespace, toolchain: "stable", target: SAMPLE_TARGET, cfg: "default" },
                &[&page(0, b"a"), &cold(10)], 1, &mut bundle, heap.alloc(),
            ).expect("pack cached pages");
            let cached = parse_bundle_prefix_checked(bundle.as_slice(), None, StoreBundleLimits::DEFAULT, heap.alloc())
                .expect("cached prefix");
            let length = usize::try_from(cached.dir_end).expect("cached directory length");
            let (_, report) = run_bzex01_streaming_package(
                &cx, &fs, "/", &profile, &lent, &url, Some(&bundle.as_slice()[..length]),
                SAMPLE_TARGET, &[], &mut transport, alloc,
                |image, _| {
                    assert_eq!(image, b"a");
                    Ok(())
                },
            ).expect("offline launch from verified cached extents");
            assert_eq!(report.bytes_downloaded, 0);
            assert_eq!(report.fast_path_hits, 2);
        });
    }

    const SAMPLE_SHA: &str = "0123456789abcdef0123456789abcdef01234567";
    const SAMPLE_REPO: &str = "indexable-inc/demo-cli";
    const SAMPLE_TARGET: &str = "aarch64-apple-darwin";
    const SAMPLE_WORKFLOW: &str =
        "indexable-inc/demo-cli/.github/workflows/release.yml@refs/tags/v1.0.0";

    fn sample_spec() -> PrebuiltTargetSpec {
        let Ok(spec) = PrebuiltTargetSpec::try_new(PrebuiltTargetInput {
            repo: SAMPLE_REPO,
            commit_sha: SAMPLE_SHA,
            target_triple: SAMPLE_TARGET,
            package: "demo-cli",
            bin: "demo-cli",
            ix_registry_url: IX_REGISTRY_DEFAULT_URL,
        }) else {
            panic!("valid sample spec");
        };
        spec
    }

    fn valid_attested_fixture(
        payload: &[u8],
    ) -> (AttestedBuildManifest, OidcSlsaAttestation) {
        let hashed = Hashed::of(Algo::Sha256, payload);
        let blake3 = hashed.blake3;
        let mut sha256 = [0u8; 32];
        sha256.copy_from_slice(hashed.digest.bytes());
        let predicate = compute_slsa_predicate_digest(
            SAMPLE_REPO,
            SAMPLE_SHA,
            SAMPLE_WORKFLOW,
            SAMPLE_TARGET,
            ArtifactKind::StandaloneAot,
            &blake3,
        );
        let Ok(e0) = MinimalEntry::try_new("bin/demo-cli", EntryKind::Executable, 4096, blake3) else {
            panic!("bin entry");
        };
        let Ok(e1) = MinimalEntry::try_new("manifest.json", EntryKind::RegularFile, 256, blake3) else {
            panic!("manifest entry");
        };
        let Ok(e2) = MinimalEntry::try_new("SHA256SUMS", EntryKind::RegularFile, 128, blake3) else {
            panic!("sums entry");
        };
        let entries = [e0, e1, e2];
        let Ok(manifest) = AttestedBuildManifest::try_new(
            AttestedManifestInput {
                repo: SAMPLE_REPO,
                commit_sha: SAMPLE_SHA,
                workflow_ref: SAMPLE_WORKFLOW,
                target_triple: SAMPLE_TARGET,
                blaze_version: "0.2-dev",
                package: "demo-cli",
                bin: "demo-cli",
                artifact_kind: ArtifactKind::StandaloneAot,
                bundle_blake3: blake3,
                slsa_predicate_digest: predicate,
            },
            &entries,
        ) else {
            panic!("valid manifest");
        };
        let Ok(attestation) = OidcSlsaAttestation::try_new(OidcSlsaInput {
            oidc_issuer: GITHUB_OIDC_ISSUER,
            predicate_type: SLSA_PROVENANCE_PREDICATE_V1,
            repo: SAMPLE_REPO,
            commit_sha: SAMPLE_SHA,
            workflow_ref: SAMPLE_WORKFLOW,
            target_triple: SAMPLE_TARGET,
            subject_sha256: sha256,
            subject_blake3: blake3,
            slsa_predicate_digest: predicate,
        }) else {
            panic!("valid attestation");
        };
        (manifest, attestation)
    }

    #[test]
    fn local_workspace_run_skips_prebuilt_probes_with_zero_warning() {
        let Ok(kind_none) =
            classify_run_target(None, None, Some("my-pkg"), Some("my-bin"), SAMPLE_TARGET)
        else {
            panic!("classify None");
        };
        assert!(kind_none == RunTargetKind::LocalWorkspace);

        let Ok(kind_dir) =
            classify_run_target(Some("./crates/foo"), None, None, Some("foo"), SAMPLE_TARGET)
        else {
            panic!("classify local dir");
        };
        assert!(kind_dir == RunTargetKind::LocalWorkspace);
    }

    #[test]
    fn envelope_origin_allows_plain_http_only_on_loopback() {
        for origin in ["http://registry.example", "http://localhost:80@registry.example", "http://[::1]other"] {
            match bstd::test::expect_err(classify_run_target_with_origin(
                Some("github:BurntSushi/ripgrep"), Some(SAMPLE_SHA), None, None, SAMPLE_TARGET, Some(origin),
            )) {
                PrebuiltRunError::Stream(StreamDriverError::InsecureRegistry) => {}
                other => panic!("unexpected rejection of {origin}: {}", blaze_text::Shown(&other)),
            }
        }
        for origin in ["https://registry.example", "http://[::1]:8080", "http://localhost", "http://127.0.0.1:80"] {
            let target = bstd::test::expect_ok(classify_run_target_with_origin(
                Some("github:BurntSushi/ripgrep"), Some(SAMPLE_SHA), None, None, SAMPLE_TARGET, Some(origin),
            ));
            assert!(matches!(target, RunTargetKind::Remote(_)));
        }
    }

    #[test]
    fn remote_pinned_and_resolved_refs_produce_target_spec() {
        let pinned_arg = "github:indexable-inc/demo-cli@0123456789abcdef0123456789abcdef01234567";
        let Ok(kind) = classify_run_target(Some(pinned_arg), None, None, None, SAMPLE_TARGET)
        else {
            panic!("classify pinned remote");
        };
        let RunTargetKind::Remote(spec) = kind else {
            panic!("expected Remote target kind");
        };
        assert_eq!(spec.repo.as_str(), SAMPLE_REPO);
        assert_eq!(spec.commit_sha.as_str(), SAMPLE_SHA);
        assert_eq!(spec.bin.as_str(), "demo-cli");

        for selector in ["github:BurntSushi/ripgrep", "github:BurntSushi/ripgrep@release"] {
            let Ok(RunTargetKind::Remote(target)) = classify_run_target(
                Some(selector), Some(SAMPLE_SHA), None, Some("rg"), SAMPLE_TARGET,
            ) else {
                panic!("expected resolved GitHub target");
            };
            assert_eq!(target.commit_sha.as_str(), SAMPLE_SHA);
            assert_eq!(target.package.as_str(), "ripgrep");
            assert_eq!(target.bin.as_str(), "rg");
        }
    }

    #[test]
    fn from_source_skips_all_probes_and_emits_zero_warning() {
        let spec = sample_spec();
        let mut probed = 0usize;
        let Ok(decision) =
            resolve_prebuilt_with_probes(spec, PrebuiltPolicy::FromSource, |_, _| {
                probed += 1;
                FetchOutcome::NotFound
            })
        else {
            panic!("from-source succeeds");
        };
        assert_eq!(probed, 0);
        assert!(
            decision
                == PrebuiltRunDecision::CompileFromSource {
                    reason: LocalCompileReason::PolicyFromSource,
                    warning: None,
                }
        );
    }

    #[test]
    fn verified_github_actions_attested_prebuilt_is_accepted_with_zero_warning() {
        let spec = sample_spec();
        let payload = b"minimal-attested-aot-binary-payload";
        let (manifest, attestation) = valid_attested_fixture(payload);
        let Ok(decision) =
            resolve_prebuilt_with_probes(spec, PrebuiltPolicy::PreferPrebuilt, |source, _| {
                if source == PrebuiltSource::IxEdgeR2 {
                    FetchOutcome::Attested {
                        manifest: &manifest,
                        attestation: &attestation,
                        payload_bytes: payload,
                    }
                } else {
                    FetchOutcome::NotFound
                }
            })
        else {
            panic!("verified prebuilt accepted");
        };
        match decision {
            PrebuiltRunDecision::RunVerifiedPrebuilt { source, artifact } => {
                assert!(source == PrebuiltSource::IxEdgeR2);
                assert_eq!(artifact.repo(), SAMPLE_REPO);
                assert_eq!(artifact.commit_sha(), SAMPLE_SHA);
                assert_eq!(artifact.bin(), "demo-cli");
            }
            _ => panic!("expected RunVerifiedPrebuilt"),
        }
    }

    #[test]
    fn unattested_or_missing_compiles_from_source_without_a_diagnostic() {
        let spec = sample_spec();
        let Ok(decision) =
            resolve_prebuilt_with_probes(spec, PrebuiltPolicy::PreferPrebuilt, |source, _| {
                if source == PrebuiltSource::GitHubRelease {
                    FetchOutcome::Unattested { reason: UnattestedReason::ManualReleaseUpload }
                } else {
                    FetchOutcome::NotFound
                }
            })
        else {
            panic!("PreferPrebuilt falls through to safe local compile");
        };
        let PrebuiltRunDecision::CompileFromSource { reason, warning } = decision else {
            panic!("expected CompileFromSource");
        };
        assert!(reason == LocalCompileReason::UnattestedPrebuiltRefused);
        assert!(warning.is_some(), "preserve the resolver's reason");
    }

    #[test]
    fn require_attested_refuses_unattested_or_missing_without_local_compile() {
        let spec = sample_spec();
        let Err(err) = resolve_prebuilt_with_probes(
            spec,
            PrebuiltPolicy::RequireAttestedPrebuilt,
            |_, _| FetchOutcome::NotFound,
        ) else {
            panic!("require-attested must refuse missing release");
        };
        assert!(matches!(err, PrebuiltResolveError::UnattestedRefusal(_)));
        let CliError::Prebuilt(message) = to_cli_error(&PrebuiltRunError::Resolve(err)) else {
            panic!("expected an attestation refusal");
        };
        let text = message.as_str();
        assert_eq!(text.lines().count(), 2);
        assert!(text.starts_with("no attested prebuilt for `demo-cli`"));
        assert!(text.ends_with("Remove `--require-attested` to build from source."));
    }

    #[test]
    fn tampered_payload_always_triggers_security_refusal_even_under_prefer_prebuilt() {
        let spec = sample_spec();
        let original = b"minimal-attested-aot-binary-payload";
        let (manifest, attestation) = valid_attested_fixture(original);
        let mut tampered = *original;
        tampered[0] ^= 0x01;
        let Err(err) =
            resolve_prebuilt_with_probes(spec, PrebuiltPolicy::PreferPrebuilt, |source, _| {
                if source == PrebuiltSource::LocalCas {
                    FetchOutcome::Attested {
                        manifest: &manifest,
                        attestation: &attestation,
                        payload_bytes: &tampered,
                    }
                } else {
                    FetchOutcome::NotFound
                }
            })
        else {
            panic!("1-bit tampered payload MUST abort with SecurityRefusal");
        };
        assert!(matches!(err, PrebuiltResolveError::SecurityRefusal { .. }));
    }

    #[derive(Clone, Copy)]
    struct CachedChunk {
        digest: [u8; 32],
        buf: [u8; 1024],
        len: usize,
    }

    struct InMemoryChunkStore {
        items: blaze_own::FixedVec<CachedChunk, 16>,
        advertised_count: u64,
    }

    impl InMemoryChunkStore {
        fn new() -> InMemoryChunkStore {
            InMemoryChunkStore { items: blaze_own::FixedVec::new(), advertised_count: 0 }
        }

        fn len(&self) -> usize {
            self.items.len()
        }
    }

    impl StreamChunkStore for InMemoryChunkStore {
        fn has_chunk(&self, digest: &[u8; 32]) -> bool {
            self.items.as_slice().iter().any(|c| &c.digest == digest)
        }

        fn get_chunk(
            &self,
            digest: &[u8; 32],
            out_buf: &mut CapVec<u8>,
            alloc: Alloc<'_>,
        ) -> Result<bool, StreamDriverError> {
            for c in self.items.as_slice() {
                if &c.digest == digest {
                    with alloc = alloc { out_buf.try_extend_from_slice(&c.buf[..c.len]) }
                        .map_err(|_| StreamDriverError::AllocFailure)?;
                    return Ok(true);
                }
            }
            Ok(false)
        }

        fn put_chunk(&mut self, digest: &[u8; 32], bytes: &[u8]) -> Result<(), StreamDriverError> {
            if self.has_chunk(digest) {
                return Ok(());
            }
            let mut buf = [0u8; 1024];
            let len = bytes.len();
            let dst = buf.get_mut(..len).ok_or(StreamDriverError::AllocFailure)?;
            dst.copy_from_slice(bytes);
            self.items
                .try_push(CachedChunk { digest: *digest, buf, len })
                .map_err(|_| StreamDriverError::AllocFailure)
        }

        fn advertise_local_chunk(&mut self, _digest: &[u8; 32], _chunk_id: u32) {
            self.advertised_count = self.advertised_count.saturating_add(1);
        }
    }

    #[derive(Clone, Copy)]
    struct HostedHeader<'a> {
        url: &'a str,
        bytes: &'a [u8],
    }

    struct InMemoryStreamTransport<'a> {
        headers: blaze_own::FixedVec<HostedHeader<'a>, 16>,
        payload: &'a [u8],
        origin_rtt_us: u64,
        lan_rtt_us: u64,
        tamper_origin_offset: Option<u64>,
        tamper_peer: Option<PeerId>,
        dead_peer: Option<PeerId>,
        header_fetches: usize,
        fetched_header_urls: blaze_own::FixedVec<FixedString<MAX_URL_BYTES>, 16>,
        chunk_fetches: usize,
        origin_chunk_fetches: usize,
        lan_peer_chunk_fetches: usize,
        cancelled_transfers: usize,
        network_bytes: u64,
    }

    impl<'a> InMemoryStreamTransport<'a> {
        fn new(payload: &'a [u8]) -> InMemoryStreamTransport<'a> {
            InMemoryStreamTransport {
                headers: blaze_own::FixedVec::new(),
                payload,
                origin_rtt_us: 25_000,
                lan_rtt_us: 200,
                tamper_origin_offset: None,
                tamper_peer: None,
                dead_peer: None,
                header_fetches: 0,
                fetched_header_urls: blaze_own::FixedVec::new(),
                chunk_fetches: 0,
                origin_chunk_fetches: 0,
                lan_peer_chunk_fetches: 0,
                cancelled_transfers: 0,
                network_bytes: 0,
            }
        }

        fn register_header(&mut self, url: &'a str, bytes: &'a [u8]) {
            let _ = self.headers.try_push(HostedHeader { url, bytes });
        }

        fn reset_counters(&mut self) {
            self.header_fetches = 0;
            self.chunk_fetches = 0;
            self.origin_chunk_fetches = 0;
            self.lan_peer_chunk_fetches = 0;
            self.cancelled_transfers = 0;
            self.network_bytes = 0;
        }
    }

    impl StreamTransport for InMemoryStreamTransport<'_> {
        fn fetch_bytes(
            &mut self,
            url: &str,
            _max_bytes: u64,
            out_buf: &mut CapVec<u8>,
            alloc: Alloc<'_>,
        ) -> Result<(), StreamDriverError> {
            self.header_fetches += 1;
            let mut u = FixedString::<MAX_URL_BYTES>::new();
            let _ = u.try_push_str(url);
            let _ = self.fetched_header_urls.try_push(u);
            for h in self.headers.as_slice() {
                if h.url == url {
                    with alloc = alloc { out_buf.try_extend_from_slice(h.bytes) }
                        .map_err(|_| StreamDriverError::AllocFailure)?;
                    self.network_bytes = self
                        .network_bytes
                        .saturating_add(u64::try_from(h.bytes.len()).unwrap_or(u64::MAX));
                    return Ok(());
                }
            }
            Err(StreamDriverError::HttpStatus { status: 404 })
        }

        fn fetch_chunk_timed(
            &mut self,
            source: ChunkSource,
            _url: &str,
            range: ByteRange,
            _chunk_digest: &[u8; 32],
            out_buf: &mut CapVec<u8>,
            alloc: Alloc<'_>,
        ) -> Result<u64, StreamDriverError> {
            if let ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) = source
                && self.dead_peer == Some(id)
            {
                return Err(StreamDriverError::TransportFailed);
            }
            self.chunk_fetches += 1;
            match source {
                ChunkSource::OriginCdn => self.origin_chunk_fetches += 1,
                ChunkSource::LanPeer(_) => self.lan_peer_chunk_fetches += 1,
                ChunkSource::WanPeer(_) => {}
            }
            let start = usize::try_from(range.offset).map_err(|_| StreamDriverError::TransportFailed)?;
            let len = usize::try_from(range.len).map_err(|_| StreamDriverError::TransportFailed)?;
            let end = start.checked_add(len).ok_or(StreamDriverError::TransportFailed)?;
            let slice = self.payload.get(start..end).ok_or(StreamDriverError::HttpStatus { status: 416 })?;
            let out_start = out_buf.len();
            with alloc = alloc { out_buf.try_extend_from_slice(slice) }
                .map_err(|_| StreamDriverError::AllocFailure)?;
            self.network_bytes = self.network_bytes.saturating_add(range.len);

            let tamper_now = match source {
                ChunkSource::OriginCdn => self.tamper_origin_offset == Some(range.offset),
                ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) => self.tamper_peer == Some(id),
            };
            if tamper_now
                && let Some(first) = out_buf.as_mut_slice().get_mut(out_start)
            {
                *first ^= 0x01;
            }
            let rtt = match source {
                ChunkSource::LanPeer(_) => self.lan_rtt_us,
                _ => self.origin_rtt_us,
            };
            Ok(rtt)
        }

        fn cancel_transfer(&mut self, _source: ChunkSource, _chunk_id: u32) {
            self.cancelled_transfers += 1;
        }
    }

    #[derive(Clone, Copy)]
    struct TestSlotBytes {
        buf: [u8; 64],
        len: usize,
    }

    impl TestSlotBytes {
        const EMPTY: TestSlotBytes = TestSlotBytes { buf: [0u8; 64], len: 0 };

        fn make(seed: u8, id: u32, len: usize) -> TestSlotBytes {
            let mut buf = [0u8; 64];
            let h = blaze_ids::b3::hash(&[seed, id.to_le_bytes()[0], id.to_le_bytes()[1]]);
            let mut i = 0usize;
            while i < len {
                buf[i] = h[i % 32] ^ u8::try_from(i & 0xff).unwrap_or(0);
                i += 1;
            }
            TestSlotBytes { buf, len }
        }

        fn as_slice(&self) -> &[u8] {
            &self.buf[..self.len]
        }
    }

    use blaze_fetch::p2p_swarm::PeerState;
    use blaze_fetch::stream_exec::SecurityFailure;

    fn must_ok<#[blaze::linear] T, #[blaze::linear] E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(_e) => panic!("{msg}"),
        }
    }

    fn must_err<#[blaze::linear] T, #[blaze::linear] E>(res: Result<T, E>, msg: &str) -> E {
        match res {
            Ok(_v) => panic!("{msg}"),
            Err(e) => e,
        }
    }

    fn must_some<T>(opt: Option<T>, msg: &str) -> T {
        match opt {
            Some(v) => v,
            None => panic!("{msg}"),
        }
    }

    #[test]
    fn detached_descriptors_reject_substitution_and_replay_from_cas() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        {
            let erased = blaze_own::Erased::new(&counting);
            let alloc = erased.handle();
            for descriptor in [Descriptor::BOOT, Descriptor::INDEX, Descriptor::HEADER] {
                let mut store = InMemoryChunkStore::new();
                let mut wire = [0u8; 64];
                wire[..6].copy_from_slice(&descriptor.magic);
                let digest = blaze_ids::b3::hash(&wire);
                let mut substituted = wire;
                substituted[63] ^= 1;
                let mut transport = InMemoryStreamTransport::new(&[]);
                transport.register_header("bad", &substituted);
                transport.register_header("good", &wire);
                for url in ["bad", "good", "offline"] {
                    let mut out = with alloc = alloc { Scratch::new() };
                    let result = descriptor.fetch(
                        &digest, url, &mut transport, &mut store, &mut out, alloc,
                    );
                    if url == "bad" {
                        assert!(matches!(result, Err(StreamDriverError::HeaderDigestMismatch)));
                        assert_eq!(store.len(), 0);
                    } else {
                        must_ok(result, "descriptor fetch");
                        assert_eq!(out.as_slice(), &wire[..]);
                    }
                }
                assert_eq!(transport.header_fetches, 2);
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_driver_launches_main_after_startup_spine_while_hot_and_cold_stream_in_background() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            // 8 slots packed into 8 x 64-byte chunks: 2 StartupSpine, 2 HotCore (.blzpgo), 4 ColdTail.
            let mut bufs = [TestSlotBytes::EMPTY; 8];
            for i in 0usize..8usize {
                bufs[i] = TestSlotBytes::make(11, u32::try_from(i).unwrap_or(0), 64);
            }
            let mut payloads = blaze_own::FixedVec::<SlotPayload<'_>, 8>::new();
            for i in 0usize..8usize {
                let _ = payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(i).unwrap_or(0),
                    bytes: bufs[i].as_slice(),
                    shared_dep: false,
                });
            }
            let pgo = [
                PgoSlotWeight { slot_id: 2, weight: 900 },
                PgoSlotWeight { slot_id: 3, weight: 300 },
            ];
            let bundle = LinearGuard::new(
                must_ok(
                    blaze_fetch::stream_exec::pack_stream_bundle_with_chunk_size(
                        "app-pkg",
                        "app-bin",
                        SAMPLE_TARGET,
                        payloads.as_slice(),
                        &[0, 1],
                        &pgo,
                        blaze_ids::b3::hash(b"cap-1"),
                        blaze_ids::b3::hash(b"att-1"),
                        64,
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );

            let mut transport = InMemoryStreamTransport::new(bundle.payload_bytes());
            let mut store = InMemoryChunkStore::new();
            let mut driver = LinearGuard::new(
                must_ok(
                    StreamExecDriver::start_from_header(
                        bundle.header_bytes(),
                        "https://pkg.ix.dev/app-bin.bzst01.bin",
                        Some((bundle.package(), bundle.bin(), bundle.target())),
                        PeerStats::default_origin_cdn(),
                        &[],
                        &mut store,
                        alloc,
                    ),
                    "start driver",
                ),
                |d| d.free(alloc),
            );

            let mut now_us = 0u64;
            let ready = must_ok(
                driver.pump_until_launch(&mut transport, &mut store, &mut now_us, alloc),
                "launch ready",
            );
            // LaunchMainNow fired IMMEDIATELY after ONLY the 2 StartupSpine chunks (128 of 512 B)!
            assert!(ready.launch_mode == LaunchMode::StreamingStartup);
            assert_eq!(ready.startup_bytes_downloaded, 128);
            assert_eq!(ready.remaining_background_chunks, 6);
            assert_eq!(transport.chunk_fetches, 2);
            assert_eq!(store.len(), 2);

            // Background streaming drains the remaining 6 HotCore + ColdTail chunks cleanly.
            let mut bg_steps = 0usize;
            while must_ok(
                driver.step_background_chunk(&mut transport, &mut store, &mut now_us, alloc),
                "bg step",
            ) {
                bg_steps += 1;
            }
            assert_eq!(bg_steps, 6);
            assert!(driver.scheduler().machine().is_complete());
            assert_eq!(store.len(), 8);
            assert_eq!(store.advertised_count, 8);
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_driver_cold_slot_fault_preempts_with_priority_range_fetch_and_dedups() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            // 8 slots, 32 B each, packed 2 slots per 64 B chunk -> 4 chunks (chunk 3 holds slots 6 & 7).
            let mut bufs = [TestSlotBytes::EMPTY; 8];
            for i in 0usize..8usize {
                bufs[i] = TestSlotBytes::make(12, u32::try_from(i).unwrap_or(0), 32);
            }
            let mut payloads = blaze_own::FixedVec::<SlotPayload<'_>, 8>::new();
            for i in 0usize..8usize {
                let _ = payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(i).unwrap_or(0),
                    bytes: bufs[i].as_slice(),
                    shared_dep: false,
                });
            }
            let bundle = LinearGuard::new(
                must_ok(
                    blaze_fetch::stream_exec::pack_stream_bundle_with_chunk_size(
                        "cold-pkg",
                        "cold-bin",
                        SAMPLE_TARGET,
                        payloads.as_slice(),
                        &[0, 1],
                        &[],
                        blaze_ids::b3::hash(b"cap-2"),
                        blaze_ids::b3::hash(b"att-2"),
                        64,
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );
            let mut transport = InMemoryStreamTransport::new(bundle.payload_bytes());
            let mut store = InMemoryChunkStore::new();
            let mut driver = LinearGuard::new(
                must_ok(
                    StreamExecDriver::start_from_header(
                        bundle.header_bytes(),
                        "https://pkg.ix.dev/cold-bin.bzst01.bin",
                        Some((bundle.package(), bundle.bin(), bundle.target())),
                        PeerStats::default_origin_cdn(),
                        &[],
                        &mut store,
                        alloc,
                    ),
                    "start",
                ),
                |d| d.free(alloc),
            );
            let mut now_us = 0u64;
            let _ = must_ok(
                driver.pump_until_launch(&mut transport, &mut store, &mut now_us, alloc),
                "launch",
            );
            let fetches_after_launch = transport.chunk_fetches;

            // Fault cold slot 6 -> PreemptAndPark (PriorityRangeFetch for chunk 3).
            let r1 = must_ok(driver.begin_lazy_slot_fault(6, now_us, alloc), "fault slot 6");
            let FaultResolution::PreemptAndPark {
                action: StreamAction::PriorityRangeFetch { chunk_id: 3, .. },
            } = r1
            else {
                panic!("expected PreemptAndPark for cold chunk 3");
            };

            // Fault sibling cold slot 7 in the SAME chunk 3 -> deduplicated ParkedWaitingInFlight!
            let r2 = must_ok(driver.begin_lazy_slot_fault(7, now_us, alloc), "fault slot 7");
            assert!(r2 == FaultResolution::ParkedWaitingInFlight { chunk_id: 3 });

            // Complete the single preemptive Range-GET -> wakes BOTH parked slots (6 and 7)!
            let woken = must_ok(
                driver.complete_lazy_slot_preempt(3, &mut transport, &mut store, &mut now_us, alloc),
                "complete preempt",
            );
            assert_eq!(woken, 2);
            assert_eq!(transport.chunk_fetches, fetches_after_launch + 1);

            // Subsequent fault on slot 6 is AlreadyMapped with 0 network calls.
            let already = must_ok(
                driver.handle_lazy_slot_fault(6, &mut transport, &mut store, &mut now_us, alloc),
                "already mapped",
            );
            assert!(already.already_mapped);
            assert_eq!(already.chunk_id, 3);
            assert_eq!(already.woken_slots, 0);
            assert_eq!(transport.chunk_fetches, fetches_after_launch + 1);
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_driver_second_run_is_zero_network_bytes_direct_mmap() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let mut bufs = [TestSlotBytes::EMPTY; 4];
            for i in 0usize..4usize {
                bufs[i] = TestSlotBytes::make(13, u32::try_from(i).unwrap_or(0), 64);
            }
            let payloads = [
                SlotPayload { slot_id: 0, bytes: bufs[0].as_slice(), shared_dep: false },
                SlotPayload { slot_id: 1, bytes: bufs[1].as_slice(), shared_dep: false },
                SlotPayload { slot_id: 2, bytes: bufs[2].as_slice(), shared_dep: false },
                SlotPayload { slot_id: 3, bytes: bufs[3].as_slice(), shared_dep: false },
            ];
            let bundle = LinearGuard::new(
                must_ok(
                    blaze_fetch::stream_exec::pack_stream_bundle_with_chunk_size(
                        "warm-pkg",
                        "warm-bin",
                        SAMPLE_TARGET,
                        &payloads,
                        &[0],
                        &[],
                        blaze_ids::b3::hash(b"cap-3"),
                        blaze_ids::b3::hash(b"att-3"),
                        64,
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );

            let mut transport = InMemoryStreamTransport::new(bundle.payload_bytes());
            let mut store = InMemoryChunkStore::new();
            let mut now_us = 0u64;

            // Run 1 (cold): downloads all 4 chunks into local `~/.blaze/store` chunk cache.
            {
                let mut drv1 = LinearGuard::new(
                    must_ok(
                        StreamExecDriver::start_from_header(
                            bundle.header_bytes(),
                            "https://pkg.ix.dev/warm-bin.bzst01.bin",
                            Some((bundle.package(), bundle.bin(), bundle.target())),
                            PeerStats::default_origin_cdn(),
                            &[],
                            &mut store,
                            alloc,
                        ),
                        "run1 start",
                    ),
                    |d| d.free(alloc),
                );
                let _ = must_ok(
                    drv1.pump_until_launch(&mut transport, &mut store, &mut now_us, alloc),
                    "run1 launch",
                );
                while must_ok(
                    drv1.step_background_chunk(&mut transport, &mut store, &mut now_us, alloc),
                    "run1 bg",
                ) {}
            }
            assert_eq!(store.len(), 4);

            // Run 2 (warm): 0 HTTP requests, 0 network bytes, instant DirectMmap!
            transport.reset_counters();
            let mut drv2 = LinearGuard::new(
                must_ok(
                    StreamExecDriver::start_from_header(
                        bundle.header_bytes(),
                        "https://pkg.ix.dev/warm-bin.bzst01.bin",
                        Some((bundle.package(), bundle.bin(), bundle.target())),
                        PeerStats::default_origin_cdn(),
                        &[],
                        &mut store,
                        alloc,
                    ),
                    "run2 start",
                ),
                |d| d.free(alloc),
            );
            let ready2 = must_ok(
                drv2.pump_until_launch(&mut transport, &mut store, &mut now_us, alloc),
                "run2 launch",
            );
            assert!(ready2.launch_mode == LaunchMode::DirectMmap);
            assert_eq!(ready2.startup_bytes_downloaded, 0);
            assert_eq!(ready2.local_store_bytes_reused, 256);
            assert_eq!(ready2.remaining_background_chunks, 0);
            assert_eq!(transport.chunk_fetches, 0);
            assert_eq!(transport.network_bytes, 0);
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_driver_ten_binary_monorepo_fetches_zero_sibling_bytes_and_reuses_shared_deps() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let shared_std = TestSlotBytes::make(99, 0, 64);
            let shared_bstd = TestSlotBytes::make(99, 1, 64);

            let mut index = LinearGuard::new(MonorepoIndex::new(), |m| m.free(alloc));
            let mut pkg_names = [FixedString::<32>::new(); 10];
            let mut bin_names = [FixedString::<32>::new(); 10];
            let mut hdr_urls = [FixedString::<96>::new(); 10];
            let mut uniq_bufs = [TestSlotBytes::EMPTY; 10];

            let erased = blaze_own::Erased::new(&counting);
            let mut target7_hdr = with alloc = erased.handle() { Scratch::new() };
            let mut target7_payload = with alloc = erased.handle() { Scratch::new() };
            let mut target3_hdr = with alloc = erased.handle() { Scratch::new() };
            let mut target3_payload = with alloc = erased.handle() { Scratch::new() };

            for i in 0usize..10usize {
                let _ = pkg_names[i].str("pkg-").int(i);
                let _ = bin_names[i].str("bin-").int(i);
                let _ = hdr_urls[i].str("https://pkg.ix.dev/mono/bin-").int(i).str(".hdr");
                uniq_bufs[i] = TestSlotBytes::make(u8::try_from(20 + i).unwrap_or(20), 2, 64);
                let slots = [
                    SlotPayload { slot_id: 0, bytes: shared_std.as_slice(), shared_dep: true },
                    SlotPayload { slot_id: 1, bytes: shared_bstd.as_slice(), shared_dep: true },
                    SlotPayload { slot_id: 2, bytes: uniq_bufs[i].as_slice(), shared_dep: false },
                ];
                let b = LinearGuard::new(
                    must_ok(
                        blaze_fetch::stream_exec::pack_stream_bundle_with_chunk_size(
                            pkg_names[i].as_str(),
                            bin_names[i].as_str(),
                            SAMPLE_TARGET,
                            &slots,
                            &[0, 2],
                            &[],
                            blaze_ids::b3::hash(b"cap-mono"),
                            blaze_ids::b3::hash(b"att-mono"),
                            64,
                            alloc,
                        ),
                        "pack mono",
                    ),
                    |x| x.free(alloc),
                );
                let bref = must_ok(b.binary_ref(hdr_urls[i].as_str()), "bref");
                must_ok(
                    index.register(
                        pkg_names[i].as_str(),
                        bin_names[i].as_str(),
                        SAMPLE_TARGET,
                        bref,
                        alloc,
                    ),
                    "reg mono",
                );
                if i == 7 {
                    must_ok(with alloc = erased.handle() { target7_hdr.try_extend_from_slice(b.header_bytes()) }, "h7");
                    must_ok(with alloc = erased.handle() { target7_payload.try_extend_from_slice(b.payload_bytes()) }, "p7");
                } else if i == 3 {
                    must_ok(with alloc = erased.handle() { target3_hdr.try_extend_from_slice(b.header_bytes()) }, "h3");
                    must_ok(with alloc = erased.handle() { target3_payload.try_extend_from_slice(b.payload_bytes()) }, "p3");
                }
            }

            // Round-trip `monorepo-index.bzmi` through BZMI01 encode/decode (Rule 74!).
            let bzmi = with alloc = erased.handle() { must_ok(encode_monorepo_index(&index), "bzmi") };
            let decoded_index = LinearGuard::new(
                must_ok(decode_monorepo_index(bzmi.0.as_slice(), alloc), "decode bzmi"),
                |m| m.free(alloc),
            );
            assert_eq!(decoded_index.len(), 10);

            // Run binary #7: fetches ONLY bin-7 header + chunks (0 bytes for the 9 sibling binaries!).
            let mut store = InMemoryChunkStore::new();
            let mut t7 = InMemoryStreamTransport::new(target7_payload.as_slice());
            t7.register_header(hdr_urls[7].as_str(), target7_hdr.as_slice());
            let mut now_us = 0u64;
            {
                let mut drv7 = LinearGuard::new(
                    must_ok(
                        StreamExecDriver::start_from_monorepo_index(
                            &decoded_index,
                            "pkg-7",
                            "bin-7",
                            SAMPLE_TARGET,
                            "https://pkg.ix.dev/mono/bin-7.bin",
                            PeerStats::default_origin_cdn(),
                            &[],
                            &mut t7,
                            &mut store,
                            alloc,
                        ),
                        "start bin-7",
                    ),
                    |d| d.free(alloc),
                );
                let _ = must_ok(
                    drv7.pump_until_launch(&mut t7, &mut store, &mut now_us, alloc),
                    "launch bin-7",
                );
                while must_ok(
                    drv7.step_background_chunk(&mut t7, &mut store, &mut now_us, alloc),
                    "bg bin-7",
                ) {}
            }
            assert_eq!(t7.header_fetches, 1);
            assert_eq!(t7.fetched_header_urls.as_slice()[0].as_str(), hdr_urls[7].as_str());
            assert_eq!(t7.chunk_fetches, 3);

            // Run sibling binary #3: reuses 100% of shared std/bstd chunks from local store,
            // downloading ONLY binary #3's single unique 64 B chunk!
            let mut t3 = InMemoryStreamTransport::new(target3_payload.as_slice());
            t3.register_header(hdr_urls[3].as_str(), target3_hdr.as_slice());
            let mut drv3 = LinearGuard::new(
                must_ok(
                    StreamExecDriver::start_from_monorepo_index(
                        &decoded_index,
                        "pkg-3",
                        "bin-3",
                        SAMPLE_TARGET,
                        "https://pkg.ix.dev/mono/bin-3.bin",
                        PeerStats::default_origin_cdn(),
                        &[],
                        &mut t3,
                        &mut store,
                        alloc,
                    ),
                    "start bin-3",
                ),
                |d| d.free(alloc),
            );
            let ready3 = must_ok(
                drv3.pump_until_launch(&mut t3, &mut store, &mut now_us, alloc),
                "launch bin-3",
            );
            assert_eq!(ready3.local_store_bytes_reused, 128); // both shared std/bstd chunks!
            assert_eq!(ready3.startup_bytes_downloaded, 64); // ONLY bin-3's own unique chunk!
            assert_eq!(t3.chunk_fetches, 1);
            assert!(drv3.scheduler().machine().is_complete());
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_driver_tampered_chunk_and_unattested_header_trigger_security_refusal() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let b0 = TestSlotBytes::make(14, 0, 64);
            let slots = [SlotPayload { slot_id: 0, bytes: b0.as_slice(), shared_dep: false }];
            let bundle = LinearGuard::new(
                must_ok(
                    blaze_fetch::stream_exec::pack_stream_bundle_with_chunk_size(
                        "sec-pkg",
                        "sec-bin",
                        SAMPLE_TARGET,
                        &slots,
                        &[0],
                        &[],
                        blaze_ids::b3::hash(b"cap-sec"),
                        blaze_ids::b3::hash(b"att-sec"),
                        64,
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );

            // 1. Unattested header MUST abort loudly with SecurityRefusal before any chunk fetch!
            let mut store = InMemoryChunkStore::new();
            let err_unatt = match StreamExecDriver::start_from_header(
                bundle.header_bytes(),
                "https://pkg.ix.dev/sec-bin.bin",
                None,
                PeerStats::default_origin_cdn(),
                &[],
                &mut store,
                alloc,
            ) {
                Ok(drv) => {
                    drv.free(alloc);
                    panic!("unattested header must fail");
                }
                Err(e) => e,
            };
            assert!(matches!(
                err_unatt,
                StreamDriverError::Stream(StreamExecError::SecurityRefusal(
                    SecurityFailure::AttestationNotVerified
                ))
            ));

            match StreamExecDriver::start_from_header(
                bundle.header_bytes(),
                "https://pkg.ix.dev/sec-bin.bin",
                Some(("sec-pkg", "wrong-bin", SAMPLE_TARGET)),
                PeerStats::default_origin_cdn(),
                &[],
                &mut store,
                alloc,
            ) {
                Ok(driver) => {
                    driver.free(alloc);
                    panic!("another binary's header must fail");
                }
                Err(error) => assert!(matches!(error, StreamDriverError::StreamIdentityMismatch)),
            }

            // 2. 1-bit tampered chunk from OriginCdn MUST abort with SecurityRefusal & store 0 bytes!
            let mut transport = InMemoryStreamTransport::new(bundle.payload_bytes());
            transport.tamper_origin_offset = Some(0);
            let mut drv = LinearGuard::new(
                must_ok(
                    StreamExecDriver::start_from_header(
                        bundle.header_bytes(),
                        "https://pkg.ix.dev/sec-bin.bin",
                        Some((bundle.package(), bundle.bin(), bundle.target())),
                        PeerStats::default_origin_cdn(),
                        &[],
                        &mut store,
                        alloc,
                    ),
                    "start",
                ),
                |d| d.free(alloc),
            );
            let mut now_us = 0u64;
            let err_tamper = must_err(
                drv.pump_until_launch(&mut transport, &mut store, &mut now_us, alloc),
                "tampered chunk must trigger SecurityRefusal",
            );
            assert!(matches!(
                err_tamper,
                StreamDriverError::Stream(StreamExecError::SecurityRefusal(
                    SecurityFailure::ChunkDigestMismatch { chunk_id: 0 }
                ))
            ));
            assert!(drv.scheduler().machine().is_halted());
            assert_eq!(store.len(), 0);
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_driver_p2p_prefers_fast_lan_peer_and_bans_tampered_peer_cleanly() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let mut bufs = [TestSlotBytes::EMPTY; 4];
            for i in 0usize..4usize {
                bufs[i] = TestSlotBytes::make(15, u32::try_from(i).unwrap_or(0), 64);
            }
            let payloads = [
                SlotPayload { slot_id: 0, bytes: bufs[0].as_slice(), shared_dep: false },
                SlotPayload { slot_id: 1, bytes: bufs[1].as_slice(), shared_dep: false },
                SlotPayload { slot_id: 2, bytes: bufs[2].as_slice(), shared_dep: false },
                SlotPayload { slot_id: 3, bytes: bufs[3].as_slice(), shared_dep: false },
            ];
            let bundle = LinearGuard::new(
                must_ok(
                    blaze_fetch::stream_exec::pack_stream_bundle_with_chunk_size(
                        "p2p-pkg",
                        "p2p-bin",
                        SAMPLE_TARGET,
                        &payloads,
                        &[0, 1],
                        &[],
                        blaze_ids::b3::hash(b"cap-p2p"),
                        blaze_ids::b3::hash(b"att-p2p"),
                        64,
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );

            // Configure 2 LAN peers: Peer 1 (malicious, faster initial RTT) + Peer 2 (honest fast LAN).
            let erased = blaze_own::Erased::new(&counting);
            let peers = with alloc = erased.handle() {
                must_ok(
                    collect_configured_peers(
                        &["http://10.0.0.1:41729"],
                        Some("http://10.0.0.2:41729"),
                    ),
                    "collect peers",
                )
            };
            assert_eq!(peers.len(), 2);
            assert!(peers.as_slice()[0].is_lan);
            assert!(peers.as_slice()[1].is_lan);

            let mut transport = InMemoryStreamTransport::new(bundle.payload_bytes());
            transport.tamper_peer = Some(PeerId(1)); // Peer 1 serves 1-bit tampered chunk!
            let mut store = InMemoryChunkStore::new();
            let mut drv = LinearGuard::new(
                must_ok(
                    StreamExecDriver::start_from_header(
                        bundle.header_bytes(),
                        "https://pkg.ix.dev/p2p-bin.bin",
                        Some((bundle.package(), bundle.bin(), bundle.target())),
                        PeerStats::default_origin_cdn(),
                        peers.as_slice(),
                        &mut store,
                        alloc,
                    ),
                    "start p2p",
                ),
                |d| d.free(alloc),
            );

            let mut now_us = 0u64;
            let ready = must_ok(
                drv.pump_until_launch(&mut transport, &mut store, &mut now_us, alloc),
                "p2p launch recovers cleanly from malicious peer",
            );
            assert!(ready.launch_mode == LaunchMode::StreamingStartup);
            assert_eq!(ready.startup_bytes_downloaded, 128);
            // Peer 1 MUST be permanently banned, Peer 2 MUST serve cleanly over slow CDN!
            assert!(must_some(drv.scheduler().peer_stats(PeerId(1)), "p1").state == PeerState::BannedTamper);
            assert!(must_some(drv.scheduler().peer_stats(PeerId(2)), "p2").state == PeerState::Active);
            assert!(transport.lan_peer_chunk_fetches >= 2);
            assert_eq!(transport.origin_chunk_fetches, 0);
            assert_eq!(store.len(), 2);
            assert_eq!(store.advertised_count, 2);
            assert!(transport.cancelled_transfers >= 2);
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_driver_bzbt01_single_flight_incremental_launch_and_tamper_refusal() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let url = must_ok(
                format_boot_stream_url("https://pkg.ix.dev", "acme/tool", "tool", SAMPLE_TARGET),
                "boot url",
            );
            assert_eq!(
                url.as_str(),
                "https://pkg.ix.dev/v1/stream/acme/tool/tool-aarch64-apple-darwin.bzst01.boot"
            );

            let mut bufs = [TestSlotBytes::EMPTY; 6];
            for i in 0usize..6usize {
                bufs[i] = TestSlotBytes::make(21, u32::try_from(i).unwrap_or(0), 64);
            }
            let mut payloads = blaze_own::FixedVec::<SlotPayload<'_>, 6>::new();
            for i in 0usize..6usize {
                let _ = payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(i).unwrap_or(0),
                    bytes: bufs[i].as_slice(),
                    shared_dep: false,
                });
            }
            let bundle = LinearGuard::new(
                must_ok(
                    blaze_fetch::stream_exec::pack_stream_bundle_with_chunk_size(
                        "boot-pkg",
                        "tool",
                        SAMPLE_TARGET,
                        payloads.as_slice(),
                        &[0, 1],
                        &[PgoSlotWeight { slot_id: 2, weight: 700 }],
                        blaze_ids::b3::hash(b"cap-boot"),
                        blaze_ids::b3::hash(b"att-boot"),
                        64,
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );
            let erased = blaze_own::Erased::new(&counting);
            let att_json = br#"{"predicateType":"https://slsa.dev/provenance/v1"}"#;
            let boot_wire = LinearGuard::new(
                must_ok(with alloc = erased.handle() { encode_boot_stream(&bundle, att_json) }, "encode bzbt01"),
                |v| v.drop_with(erased.handle()),
            );

            // 1. Feed 37 bytes at a time -> launches main() well BEFORE full stream EOF!
            let mut store = InMemoryChunkStore::new();
            let mut session = LinearGuard::new(
                must_ok(BootStreamSession::new(url.as_str()), "new session"),
                |s| s.free(alloc),
            );
            let mut launch_ready: Option<StreamLaunchReady> = None;
            let mut launch_offset = 0usize;
            let mut off = 0usize;
            let mut now_us = 0u64;
            while off < boot_wire.len() {
                let end = (off + 37).min(boot_wire.len());
                now_us += 150;
                let res = must_ok(
                    session.feed_network_slice(
                        &boot_wire.as_slice()[off..end],
                        Some((bundle.package(), bundle.bin(), bundle.target())),
                        PeerStats::default_origin_cdn(),
                        &[],
                        &mut store,
                        150,
                        now_us,
                        alloc,
                    ),
                    "feed bzbt01 slice",
                );
                off = end;
                if launch_ready.is_none() && res.is_some() {
                    launch_ready = res;
                    launch_offset = off;
                }
            }
            let ready = must_some(launch_ready, "expected LaunchMainNow");
            assert!(ready.launch_mode == LaunchMode::StreamingStartup);
            assert_eq!(ready.startup_bytes_downloaded, 128);
            assert_eq!(ready.remaining_background_chunks, 4);
            assert!(launch_offset < boot_wire.len());
            assert!(session.is_finished());
            assert!(session.is_complete());
            assert_eq!(session.chunks_verified(), 6);
            assert_eq!(store.len(), 6);

            // 2. Flip 1 bit in the last payload byte -> MUST abort with SecurityRefusal!
            let mut bad_wire = with alloc = erased.handle() { Scratch::new() };
            must_ok(with alloc = erased.handle() {
                bad_wire.try_extend_from_slice(boot_wire.as_slice())
            }, "copy");
            // 4 bytes before EOF terminator (u32::MAX) sits the final payload byte.
            let flip_at = bad_wire.len() - 5;
            bad_wire.as_mut_slice()[flip_at] ^= 0x01;
            let mut bad_store = InMemoryChunkStore::new();
            let mut bad_session = LinearGuard::new(
                must_ok(BootStreamSession::new(url.as_str()), "bad session"),
                |s| s.free(alloc),
            );
            let err = must_err(
                bad_session.feed_network_slice(
                    bad_wire.as_slice(),
                    Some((bundle.package(), bundle.bin(), bundle.target())),
                    PeerStats::default_origin_cdn(),
                    &[],
                    &mut bad_store,
                    150,
                    150,
                    alloc,
                ),
                "tampered BZBT01 payload MUST fail SecurityRefusal",
            );
            assert!(matches!(
                err,
                StreamDriverError::Stream(StreamExecError::SecurityRefusal(
                    SecurityFailure::ChunkDigestMismatch { .. }
                ))
            ));
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_driver_happy_eyeballs_cancels_loser_and_recovers_from_dead_lan_peer() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let mut bufs = [TestSlotBytes::EMPTY; 4];
            for i in 0usize..4usize {
                bufs[i] = TestSlotBytes::make(22, u32::try_from(i).unwrap_or(0), 64);
            }
            let payloads = [
                SlotPayload { slot_id: 0, bytes: bufs[0].as_slice(), shared_dep: false },
                SlotPayload { slot_id: 1, bytes: bufs[1].as_slice(), shared_dep: false },
                SlotPayload { slot_id: 2, bytes: bufs[2].as_slice(), shared_dep: false },
                SlotPayload { slot_id: 3, bytes: bufs[3].as_slice(), shared_dep: false },
            ];
            let bundle = LinearGuard::new(
                must_ok(
                    blaze_fetch::stream_exec::pack_stream_bundle_with_chunk_size(
                        "dead-lan-pkg",
                        "dead-lan-bin",
                        SAMPLE_TARGET,
                        &payloads,
                        &[0],
                        &[],
                        blaze_ids::b3::hash(b"cap-dead"),
                        blaze_ids::b3::hash(b"att-dead"),
                        64,
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );

            // Configure 1 LAN peer that dies with connection reset right after launch!
            let erased = blaze_own::Erased::new(&counting);
            let peers = with alloc = erased.handle() {
                must_ok(collect_configured_peers(&["http://10.0.0.44:41729"], None), "peers")
            };
            let mut transport = InMemoryStreamTransport::new(bundle.payload_bytes());
            let mut store = InMemoryChunkStore::new();
            let mut drv = LinearGuard::new(
                must_ok(
                    StreamExecDriver::start_from_header(
                        bundle.header_bytes(),
                        "https://pkg.ix.dev/dead-lan-bin.bin",
                        Some((bundle.package(), bundle.bin(), bundle.target())),
                        PeerStats::default_origin_cdn(),
                        peers.as_slice(),
                        &mut store,
                        alloc,
                    ),
                    "start",
                ),
                |d| d.free(alloc),
            );

            // StartupSpine chunk 0: LAN peer wins Happy-Eyeballs race -> proactively cancels OriginCdn!
            let mut now_us = 0u64;
            let ready = must_ok(
                drv.pump_until_launch(&mut transport, &mut store, &mut now_us, alloc),
                "launch",
            );
            assert!(ready.launch_mode == LaunchMode::StreamingStartup);
            assert_eq!(transport.lan_peer_chunk_fetches, 1);
            assert_eq!(transport.origin_chunk_fetches, 0);
            assert!(transport.cancelled_transfers >= 1);

            // Now LAN peer dies (laptop closed -> TCP reset)! Background streaming seamlessly
            // transitions Peer 1 to DeadTransient and steals chunks 1..=3 onto OriginCdn!
            transport.dead_peer = Some(PeerId(1));
            while must_ok(
                drv.step_background_chunk(&mut transport, &mut store, &mut now_us, alloc),
                "bg recover from dead lan",
            ) {}
            assert!(drv.scheduler().machine().is_complete());
            assert!(matches!(
                must_some(drv.scheduler().peer_stats(PeerId(1)), "p1").state,
                PeerState::DeadTransient { .. }
            ));
            assert_eq!(transport.origin_chunk_fetches, 3);
            assert_eq!(store.len(), 4);
        });
        counting.assert_empty();
    }

    #[cfg(feature = "fetch")]
    #[test]
    fn live_loopback_http_e2e_bzbt01_and_bzst01_p2p_resolve_stream_verify_cache_and_launch() {
        let host_target = host_target_triple();
        let pid = std::process::id();
        let mut root_dir_str = FixedString::<256>::new();
        let _ = root_dir_str
            .str("/tmp/blaze-e2e-prebuilt-")
            .int(pid);
        let root_path = std::path::PathBuf::from(root_dir_str.as_str());
        let _ = std::fs::remove_dir_all(&root_path);
        let bundle_dir_boot = root_path.join("bundle-boot");
        let bundle_dir_swarm = root_path.join("bundle-swarm");
        let home_dir = root_path.join("home");
        std::fs::create_dir_all(&bundle_dir_boot).expect("create bundle-boot dir");
        std::fs::create_dir_all(&bundle_dir_swarm).expect("create bundle-swarm dir");
        std::fs::create_dir_all(&home_dir).expect("create home dir");

        // Build a real multi-chunk (> 130 KiB -> 3 x 64 KiB chunks) POSIX shell executable so
        // `emit_stream_bundle_to_dir` produces 2 StartupSpine + 1 background chunk AND the OS can
        // actually execute the reassembled verified binary!
        let mut exe_payload = std::vec::Vec::with_capacity(140_000);
        exe_payload.extend_from_slice(b"#!/bin/sh\nexit 0\n");
        let pad_line = b"# blaze-e2e-stream-exec-padding-0123456789abcdef0123456789abcdef\n";
        while exe_payload.len() < 135_000 {
            exe_payload.extend_from_slice(pad_line);
        }

        let io = bstd::test::native(root_path.as_path()).expect("native io");
        let cx = io
            .cx(Duration::from_secs(60), bstd::mem::TASK_FRAME)
            .expect("native cx");
        let fs = io.need_fs().expect("native fs");
        let host = io.need_host().expect("native host");
        let clock = io.need_clock().expect("native clock");
        let net = io.need_net().expect("native net");
        let err = io.need_err().expect("native err");
        let frame = Frame::new(bstd::mem::Tag::Other).expect("e2e frame");
        let heap = blaze_own::testing::heap();

        let emitted_boot = must_ok(
            emit_stream_bundle_to_dir(
                &cx,
                &fs,
                bundle_dir_boot.to_str().expect("utf8 boot dir"),
                "live-boot",
                "live-boot",
                host_target,
                exe_payload.as_slice(),
                &[],
                &frame,
            ),
            "emit BZST01/BZBT01 bundle for boot scenario",
        );
        assert!(emitted_boot.chunk_count >= 3, "expected >=3 chunks for multi-chunk E2E");

        let emitted_swarm = must_ok(
            emit_stream_bundle_to_dir(
                &cx,
                &fs,
                bundle_dir_swarm.to_str().expect("utf8 swarm dir"),
                "live-swarm",
                "live-swarm",
                host_target,
                exe_payload.as_slice(),
                &[],
                &frame,
            ),
            "emit BZST01/BZBT01 bundle for swarm scenario",
        );
        assert!(emitted_swarm.chunk_count >= 3);

        // Read emitted bundle artifacts from disk to serve over real loopback HTTP.
        let mut boot_file_name = FixedString::<224>::new();
        let _ = boot_file_name.str("live-boot-").str(host_target).str(".bzst01.boot");
        let boot_bytes =
            std::fs::read(bundle_dir_boot.join(boot_file_name.as_str())).expect("read .bzst01.boot");

        let mut swarm_hdr_name = FixedString::<224>::new();
        let _ = swarm_hdr_name.str("live-swarm-").str(host_target).str(".bzst01.hdr");
        let mut swarm_bin_name = FixedString::<224>::new();
        let _ = swarm_bin_name.str("live-swarm-").str(host_target).str(".bzst01.bin");
        let swarm_hdr_bytes =
            std::fs::read(bundle_dir_swarm.join(swarm_hdr_name.as_str())).expect("read .bzst01.hdr");
        let swarm_bin_bytes =
            std::fs::read(bundle_dir_swarm.join(swarm_bin_name.as_str())).expect("read .bzst01.bin");

        let listener = TcpListener::bind("127.0.0.1:0").expect("bind 127.0.0.1:0");
        let port = listener.local_addr().expect("local addr").port();
        let mut origin_url = FixedString::<64>::new();
        let _ = origin_url.str("http://127.0.0.1:").int(port);

        let make_envelope = |repo: &str,
                             bin: &str,
                             mode: PrebuiltStreamMode,
                             boot_url: &str,
                             hdr_url: &str,
                             pay_url: &str,
                             attested_bytes: &[u8],
                             tamper: bool|
         -> std::vec::Vec<u8> {
            let mut wf = FixedString::<256>::new();
            let _ = wf.str(repo).str("/.github/workflows/release.yml@refs/tags/v1.0.0");
            let hashed = Hashed::of(Algo::Sha256, attested_bytes);
            let blake3 = hashed.blake3;
            let mut sha256 = [0u8; 32];
            sha256.copy_from_slice(hashed.digest.bytes());
            let predicate = compute_slsa_predicate_digest(
                repo,
                SAMPLE_SHA,
                wf.as_str(),
                host_target,
                ArtifactKind::StandaloneAot,
                &blake3,
            );
            let mut bin_entry_path = FixedString::<128>::new();
            let _ = bin_entry_path.str("bin/").str(bin);
            let e0 = must_ok(
                MinimalEntry::try_new(
                    bin_entry_path.as_str(),
                    EntryKind::Executable,
                    u64::try_from(exe_payload.len()).unwrap_or(0),
                    blake3,
                ),
                "e0",
            );
            let e1 = must_ok(
                MinimalEntry::try_new("manifest.json", EntryKind::RegularFile, 128, blake3),
                "e1",
            );
            let e2 = must_ok(
                MinimalEntry::try_new("SHA256SUMS", EntryKind::RegularFile, 64, blake3),
                "e2",
            );
            let manifest = must_ok(
                AttestedBuildManifest::try_new(
                    AttestedManifestInput {
                        repo,
                        commit_sha: SAMPLE_SHA,
                        workflow_ref: wf.as_str(),
                        target_triple: host_target,
                        blaze_version: "0.2-dev",
                        package: bin,
                        bin,
                        artifact_kind: ArtifactKind::StandaloneAot,
                        bundle_blake3: blake3,
                        slsa_predicate_digest: predicate,
                    },
                    &[e0, e1, e2],
                ),
                "manifest",
            );
            let attestation = must_ok(
                OidcSlsaAttestation::try_new(OidcSlsaInput {
                    oidc_issuer: GITHUB_OIDC_ISSUER,
                    predicate_type: SLSA_PROVENANCE_PREDICATE_V1,
                    repo,
                    commit_sha: SAMPLE_SHA,
                    workflow_ref: wf.as_str(),
                    target_triple: host_target,
                    subject_sha256: sha256,
                    subject_blake3: blake3,
                    slsa_predicate_digest: predicate,
                }),
                "attestation",
            );
            let mut wire_payload = attested_bytes.to_vec();
            if tamper && !wire_payload.is_empty() {
                wire_payload[0] ^= 0x01;
            }
            let hdr = PrebuiltEnvelopeHeader {
                manifest,
                attestation,
                stream_mode: mode,
                boot_stream_url: must_ok(copy_fixed_url(boot_url), "boot url"),
                header_url: must_ok(copy_fixed_url(hdr_url), "hdr url"),
                payload_url: must_ok(copy_fixed_url(pay_url), "pay url"),
                monorepo_index_url: FixedString::new(),
            };
            let erased = blaze_own::Erased::new(&frame);
            let alloc = erased.handle();
            let encoded = with alloc = alloc {
                must_ok(encode_prebuilt_envelope(&hdr, wire_payload.as_slice()), "encode bzpa")
            };
            encoded.0.as_slice().to_vec()
        };

        let boot_stream_url = must_ok(
            format_boot_stream_url(
                origin_url.as_str(),
                "indexable-inc/live-boot",
                "live-boot",
                host_target,
            ),
            "boot stream url",
        );
        let mut swarm_hdr_url = FixedString::<MAX_URL_BYTES>::new();
        let _ = swarm_hdr_url.str(origin_url.as_str()).str("/bundle/").str(swarm_hdr_name.as_str());
        let mut swarm_bin_url = FixedString::<MAX_URL_BYTES>::new();
        let _ = swarm_bin_url.str(origin_url.as_str()).str("/bundle/").str(swarm_bin_name.as_str());

        // Scenario A: BZBT01 envelope carries small attested descriptor bytes while `boot_stream_url`
        // points at the live loopback HTTP `.bzst01.boot` endpoint so `BootStreamSession` fetches
        // it live over HTTP!
        let boot_env_bytes = make_envelope(
            "indexable-inc/live-boot",
            "live-boot",
            PrebuiltStreamMode::BootStreamBzbt01,
            boot_stream_url.as_str(),
            "",
            boot_stream_url.as_str(),
            &blaze_ids::b3::hash(boot_bytes.as_slice()),
            false,
        );
        // Scenario B: BZST01 envelope points at live loopback `.bzst01.hdr` + `.bzst01.bin` + P2P
        // `/v1/chunk/<64-hex>` served by the loopback peer!
        let swarm_env_bytes = make_envelope(
            "indexable-inc/live-swarm",
            "live-swarm",
            PrebuiltStreamMode::StreamBundleBzst01,
            "",
            swarm_hdr_url.as_str(),
            swarm_bin_url.as_str(),
            swarm_hdr_bytes.as_slice(),
            false,
        );
        // Scenario C: 1-bit tampered BZPA01 envelope -> MUST abort with SecurityRefusal!
        let tamper_env_bytes = make_envelope(
            "indexable-inc/live-tamper",
            "live-tamper",
            PrebuiltStreamMode::StandaloneBinary,
            "",
            "",
            "",
            b"tampered-attested-payload",
            true,
        );

        let mut boot_att_path = FixedString::<256>::new();
        let _ = boot_att_path
            .str("/v1/artifacts/indexable-inc/live-boot/")
            .str(SAMPLE_SHA)
            .str("/")
            .str(host_target)
            .str("/live-boot/attestation.bzpa");
        let mut swarm_att_path = FixedString::<256>::new();
        let _ = swarm_att_path
            .str("/v1/artifacts/indexable-inc/live-swarm/")
            .str(SAMPLE_SHA)
            .str("/")
            .str(host_target)
            .str("/live-swarm/attestation.bzpa");
        let mut tamper_att_path = FixedString::<256>::new();
        let _ = tamper_att_path
            .str("/v1/artifacts/indexable-inc/live-tamper/")
            .str(SAMPLE_SHA)
            .str("/")
            .str(host_target)
            .str("/live-tamper/attestation.bzpa");
        let mut boot_stream_path = FixedString::<256>::new();
        let _ = boot_stream_path
            .str("/v1/stream/indexable-inc/live-boot/live-boot-")
            .str(host_target)
            .str(".bzst01.boot");
        let mut swarm_hdr_path = FixedString::<256>::new();
        let _ = swarm_hdr_path.str("/bundle/").str(swarm_hdr_name.as_str());
        let mut swarm_bin_path = FixedString::<256>::new();
        let _ = swarm_bin_path.str("/bundle/").str(swarm_bin_name.as_str());

        let stop = Arc::new(AtomicBool::new(false));
        let att_hits = Arc::new(AtomicUsize::new(0));
        let boot_hits = Arc::new(AtomicUsize::new(0));
        let peer_chunk_hits = Arc::new(AtomicUsize::new(0));

        let stop_srv = Arc::clone(&stop);
        let att_hits_srv = Arc::clone(&att_hits);
        let boot_hits_srv = Arc::clone(&boot_hits);
        let peer_chunk_hits_srv = Arc::clone(&peer_chunk_hits);
        let chunks_dir_swarm = bundle_dir_swarm.join("chunks");

        let server_thread = std::thread::spawn(move || {
            for stream_res in listener.incoming() {
                if stop_srv.load(Ordering::Acquire) {
                    break;
                }
                let Ok(mut stream) = stream_res else { break };
                let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                let mut req_buf = [0u8; 4096];
                let Ok(n) = stream.read(&mut req_buf) else { continue };
                if n == 0 {
                    continue;
                }
                let Ok(head) = core::str::from_utf8(&req_buf[..n]) else { continue };
                let Some(path) = head.lines().next().and_then(|l| l.split(' ').nth(1)) else {
                    continue;
                };
                let range_hdr = head.lines().find_map(|l| {
                    let (k, v) = l.split_once(':')?;
                    if k.eq_ignore_ascii_case("range") { Some(v.trim()) } else { None }
                });

                let mut send_reply = |status_line: &str, body: &[u8], extra_hdr: Option<&str>| {
                    let mut hdr_str = FixedString::<256>::new();
                    let _ = hdr_str
                        .str("HTTP/1.1 ")
                        .str(status_line)
                        .str("\r\nContent-Length: ")
                        .int(body.len())
                        .str("\r\nConnection: close\r\n");
                    if let Some(ex) = extra_hdr {
                        let _ = hdr_str.str(ex).str("\r\n");
                    }
                    let _ = hdr_str.str("\r\n");
                    let _ = stream.write_all(hdr_str.as_bytes());
                    let _ = stream.write_all(body);
                    let _ = stream.flush();
                };

                if path == boot_att_path.as_str() {
                    att_hits_srv.fetch_add(1, Ordering::Relaxed);
                    send_reply("200 OK", boot_env_bytes.as_slice(), None);
                } else if path == swarm_att_path.as_str() {
                    att_hits_srv.fetch_add(1, Ordering::Relaxed);
                    send_reply("200 OK", swarm_env_bytes.as_slice(), None);
                } else if path == tamper_att_path.as_str() {
                    att_hits_srv.fetch_add(1, Ordering::Relaxed);
                    send_reply("200 OK", tamper_env_bytes.as_slice(), None);
                } else if path == boot_stream_path.as_str() {
                    boot_hits_srv.fetch_add(1, Ordering::Relaxed);
                    send_reply("200 OK", boot_bytes.as_slice(), None);
                } else if path == swarm_hdr_path.as_str() {
                    send_reply("200 OK", swarm_hdr_bytes.as_slice(), None);
                } else if path == swarm_bin_path.as_str() {
                    if let Some(r) = range_hdr.and_then(|v| v.strip_prefix("bytes="))
                        && let Some((a, b)) = r.split_once('-')
                        && let (Ok(first), Ok(last)) = (a.parse::<usize>(), b.parse::<usize>())
                        && first < swarm_bin_bytes.len()
                    {
                        let end = last.saturating_add(1).min(swarm_bin_bytes.len());
                        let slice = &swarm_bin_bytes[first..end];
                        let mut cr = FixedString::<128>::new();
                        let _ = cr
                            .str("Content-Range: bytes ")
                            .int(first)
                            .str("-")
                            .int(end.saturating_sub(1))
                            .str("/")
                            .int(swarm_bin_bytes.len());
                        send_reply("206 Partial Content", slice, Some(cr.as_str()));
                    } else {
                        send_reply("200 OK", swarm_bin_bytes.as_slice(), None);
                    }
                } else if let Some(hex) = path.strip_prefix("/v1/chunk/") {
                    peer_chunk_hits_srv.fetch_add(1, Ordering::Relaxed);
                    let mut fname = FixedString::<96>::new();
                    let _ = fname.str(hex).str(".blzchk");
                    match std::fs::read(chunks_dir_swarm.join(fname.as_str())) {
                        Ok(chunk_data) => send_reply("200 OK", chunk_data.as_slice(), None),
                        Err(_) => send_reply("404 Not Found", &[], None),
                    }
                } else {
                    send_reply("404 Not Found", &[], None);
                }
            }
        });

        let home_str = home_dir.to_str().expect("utf8 home");
        let home = must_ok(crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome(home_str))), "open e2e home");
        let lent = must_ok(
            home.open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 777 }, heap.alloc()),
            "open e2e store",
        );
        let mut chunk_store = LocalCasChunkStore::new(&lent);
        let mut transport = HttpStreamTransport::new(&clock, heap);
        let mut flags = crate::Flags::empty();
        flags.quiet = true;

        // --- Scenario A: Live loopback HTTP BZBT01 -> BootStreamSession -> LocalCasChunkStore -> real OS launch! ---
        let mut boot_spec_arg = FixedString::<160>::new();
        let _ = boot_spec_arg.str("github:indexable-inc/live-boot@").str(SAMPLE_SHA);
        let fetching = core::cell::Cell::new(false);
        let decision_a = must_ok(
            resolve_for_run(
                &cx,
                &|| fetching.set(true),
                Some(boot_spec_arg.as_str()),
                None,
                None,
                None,
                PrebuiltPolicy::PreferPrebuilt,
                false,
                false,
                Some(&net),
                Some(origin_url.as_str()),
                None,
                &mut transport,
                Some(&mut chunk_store),
                &frame,
            ),
            "live loopback resolve_for_run (BZBT01) must succeed",
        );

        let LivePrebuiltDecision::RunVerifiedPrebuilt { source: src_a, artifact: art_a, plan: plan_a } = decision_a else {
            panic!("expected RunVerifiedPrebuilt for Scenario A");
        };
        assert!(src_a == PrebuiltSource::IxEdgeR2);
        assert!(fetching.replace(false), "a cold probe should signal network activity");
        assert_eq!(att_hits.load(Ordering::Relaxed), 1);

        let (status_a, report_a) = must_ok(
            execute_verified_prebuilt(
                &cx,
                &fs,
                None,
                &host,
                &err,
                Some(home_str),
                &flags,
                &blaze_screen::Unwatched,
                &art_a,
                &plan_a,
                &[],
                &mut transport,
                &mut chunk_store,
                &frame,
            ),
            "live execute_verified_prebuilt (BZBT01) must succeed",
        );
        assert!(status_a == Status::OK);
        assert_eq!(boot_hits.load(Ordering::Relaxed), 1);
        assert_eq!(report_a.chunks_verified, emitted_boot.chunk_count);
        assert_eq!(report_a.total_binary_bytes, u64::try_from(exe_payload.len()).unwrap_or(0));

        // Offline execution needs both the envelope and its detached boot stream.
        let decision_a2 = must_ok(
            resolve_for_run(
                &cx,
                &|| fetching.set(true),
                Some(boot_spec_arg.as_str()),
                None,
                None,
                None,
                PrebuiltPolicy::PreferPrebuilt,
                true,
                false,
                Some(&net),
                Some(origin_url.as_str()),
                None,
                &mut transport,
                Some(&mut chunk_store),
                &frame,
            ),
            "2nd resolve_for_run must hit LocalCas",
        );
        let LivePrebuiltDecision::RunVerifiedPrebuilt {
            source: src_a2, artifact: art_a2, plan: plan_a2,
        } = decision_a2 else {
            panic!("expected RunVerifiedPrebuilt on 2nd run");
        };
        assert!(src_a2 == PrebuiltSource::LocalCas);
        assert!(!fetching.get(), "a local hit must not start the fetching line");
        BrandedAlloc::scope(heap.alloc(), |alloc| {
            let mut binary = with alloc = heap.alloc() { Scratch::new() };
            let (bytes, _) = must_ok(
                stream_and_verify_prebuilt_payload(
                    &art_a2, &plan_a2, &[], &mut transport, &mut chunk_store, &mut binary, alloc,
                ),
                "offline BZBT01 replay",
            );
            assert!(bytes == exe_payload.as_slice());
        });
        assert_eq!(boot_hits.load(Ordering::Relaxed), 1);
        assert_eq!(att_hits.load(Ordering::Relaxed), 1, "2nd run must hit LocalCas with 0 HTTP attestation requests");

        let refreshed = must_ok(
            resolve_for_run(
                &cx, &|| fetching.set(true), Some(boot_spec_arg.as_str()), None, None, None,
                PrebuiltPolicy::PreferPrebuilt, false, true, Some(&net),
                Some(origin_url.as_str()), None, &mut transport, Some(&mut chunk_store),
                &frame,
            ),
            "refresh must revalidate the remote envelope",
        );
        assert!(matches!(refreshed, LivePrebuiltDecision::RunVerifiedPrebuilt {
            source: PrebuiltSource::IxEdgeR2, ..
        }));
        assert!(fetching.get(), "refresh should signal network activity");
        assert_eq!(att_hits.load(Ordering::Relaxed), 2);

        // --- Scenario B: Live loopback HTTP BZST01 + `--peer` P2P swarm -> StreamExecDriver -> real OS launch! ---
        let mut swarm_spec_arg = FixedString::<160>::new();
        let _ = swarm_spec_arg.str("github:indexable-inc/live-swarm@").str(SAMPLE_SHA);
        let decision_b = must_ok(
            resolve_for_run(
                &cx,
                &|| {},
                Some(swarm_spec_arg.as_str()),
                None,
                None,
                None,
                PrebuiltPolicy::PreferPrebuilt,
                false,
                false,
                Some(&net),
                Some(origin_url.as_str()),
                None,
                &mut transport,
                Some(&mut chunk_store),
                &frame,
            ),
            "live loopback resolve_for_run (BZST01 + P2P) must succeed",
        );
        let LivePrebuiltDecision::RunVerifiedPrebuilt { source: src_b, artifact: art_b, plan: plan_b } = decision_b else {
            panic!("expected RunVerifiedPrebuilt for Scenario B");
        };
        assert!(src_b == PrebuiltSource::IxEdgeR2);

        let erased_p = blaze_own::Erased::new(&frame);
        let peers_vec = with alloc = erased_p.handle() {
            must_ok(collect_configured_peers(&[origin_url.as_str()], None), "parse loopback peer")
        };
        assert_eq!(peers_vec.len(), 1);
        assert!(peers_vec.as_slice()[0].is_lan);

        // Use a fresh store for Scenario B so chunks MUST stream over the live P2P loopback peer!
        let home_dir_b = root_path.join("home-swarm");
        std::fs::create_dir_all(&home_dir_b).expect("create home-swarm");
        let home_b_str = home_dir_b.to_str().expect("utf8 home-swarm");
        let home_b = must_ok(crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome(home_b_str))), "open home-swarm");
        let lent_b = must_ok(
            home_b.open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 778 }, heap.alloc()),
            "open store-swarm",
        );
        let mut chunk_store_b = LocalCasChunkStore::new(&lent_b);

        let (status_b, report_b) = must_ok(
            execute_verified_prebuilt(
                &cx,
                &fs,
                None,
                &host,
                &err,
                Some(home_b_str),
                &flags,
                &blaze_screen::Unwatched,
                &art_b,
                &plan_b,
                peers_vec.as_slice(),
                &mut transport,
                &mut chunk_store_b,
                &frame,
            ),
            "live execute_verified_prebuilt (BZST01 + P2P peer) must succeed",
        );
        assert!(status_b == Status::OK);
        assert_eq!(report_b.chunks_verified, emitted_swarm.chunk_count);
        assert_eq!(report_b.peer_count, 1);
        assert!(peer_chunk_hits.load(Ordering::Relaxed) >= 1, "P2P loopback peer must serve chunks");

        // --- Scenario C: Tampered attestation over live loopback HTTP MUST abort with SecurityRefusal! ---
        let mut tamper_spec_arg = FixedString::<160>::new();
        let _ = tamper_spec_arg.str("github:indexable-inc/live-tamper@").str(SAMPLE_SHA);
        let err_c = must_err(
            resolve_for_run(
                &cx,
                &|| {},
                Some(tamper_spec_arg.as_str()),
                None,
                None,
                None,
                PrebuiltPolicy::PreferPrebuilt,
                false,
                false,
                Some(&net),
                Some(origin_url.as_str()),
                None,
                &mut transport,
                Some(&mut chunk_store),
                &frame,
            ),
            "tampered loopback attestation MUST abort with SecurityRefusal",
        );
        match err_c {
            CliError::Prebuilt(msg) => {
                assert!(msg.as_str().contains("SECURITY REFUSAL"), "expected SECURITY REFUSAL");
            }
            other => {
                let _ = other;
                panic!("expected CliError::Prebuilt for tampered attestation");
            }
        }

        // Clean shutdown of loopback server & temp directories.
        stop.store(true, Ordering::Release);
        let mut wake_addr = FixedString::<64>::new();
        let _ = wake_addr.str("127.0.0.1:").int(port);
        let _ = TcpStream::connect(wake_addr.as_str());
        let _ = server_thread.join();
        drop(chunk_store);
        drop(lent);
        drop(chunk_store_b);
        drop(lent_b);
        let _ = std::fs::remove_dir_all(&root_path);
    }
}
