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

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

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
use blaze_fetch::stream_exec::FaultResolution;
use blaze_fetch::digest::Blake3;
use blaze_fetch::github::{RemoteRev, is_remote_spec, parse_remote_spec};
use blaze_fetch::p2p_swarm::{
    ChunkSource, PeerId, PeerStats, SwarmPeerScheduler, SwarmStartOutcome,
};
use blaze_fetch::peer::is_lan_ip;
use blaze_fetch::stream_exec::{
    BOOT_STREAM_MAGIC, BootStreamDecoder, BootStreamEvent, ByteRange, ChunkPriority, ChunkState,
    LaunchMode, MAX_IDENT_BYTES, MAX_MONOREPO_BINARIES, MAX_URL_BYTES,
    MonorepoIndex, PgoSlotWeight, PgoSpinePackSpec, PgoSpinePlanner, PgoStartupProfile, STREAM_CHUNK_SIZE, STREAM_MAGIC, SlotPayload, StreamAction,
    StreamBinaryKey, StreamBinaryRef, StreamExecError, VerifiedStreamHeader, encode_boot_stream,
    verify_stream_header,
};
use blaze_keyed::kind::ReservedTag;
use blaze_own::fixed::FixedString;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard};
use blaze_own::Alloc;
#[cfg(feature = "fetch")]
use blaze_own::SharedAlloc;
use blaze_own::cap::Vec as CapVec;
#[cfg(feature = "fetch")]
use blaze_remote::store_bundle::CoalescedSegmentRange;
use blaze_tool_rt::guarded::{Guarded, Scratch, guard};
use blaze_text::{Put, Show, Writes};
use bstd::Cx;
use bstd::clock::Clock;
use bstd::fs::{Content, Durable, Fs, FsError, FsKind, HomeError};
use bstd::mem::Frame;
use bstd::net::Net;
use bstd::path::{Path, PathError as BstdPathError};

#[cfg(feature = "fetch")]
pub mod range_race;

#[cfg(test)]
mod tests;

/// Returns `true` only for explicit loopback plain-HTTP overrides (`http://127.0.0.1...`,
/// `http://[::1]...`, `http://localhost...`) used in local E2E tests.
pub fn is_loopback_http(url: &str) -> bool {
    let Some(rest) = url.strip_prefix("http://") else {
        return false;
    };
    let authority = rest.split('/').next().unwrap_or("");
    let local = |host: &str| host == "127.0.0.1" || host == "[::1]" || host.eq_ignore_ascii_case("localhost");
    local(authority) || authority.rsplit_once(':').map_or(false, |(host, port)| {
        local(host) && port.bytes().all(|b| b.is_ascii_digit()) && port.parse::<u16>().is_ok()
    })
}

/// Maximum state-machine steps for [`PrebuiltRunResolver`] (`LocalCas -> IxEdgeR2 ->
/// GitHubRelease -> terminal`; Rule 18).
const MAX_RESOLVE_STEPS: usize = 8;

/// Host target triple used when probing attested prebuilt artifacts.
pub const fn host_target_triple() -> &'static str {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "aarch64-apple-darwin"
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        "x86_64-apple-darwin"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "aarch64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "x86_64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "windows", target_arch = "aarch64", target_env = "msvc")) {
        "aarch64-pc-windows-msvc"
    } else if cfg!(all(target_os = "windows", target_arch = "x86_64", target_env = "msvc")) {
        "x86_64-pc-windows-msvc"
    } else {
        "unknown-unknown-unknown"
    }
}

/// Environment variable overriding the prebuilt artifact origin (edge + releases) for custom
/// mirrors and loopback E2E tests.
pub const BLAZE_PREBUILT_ORIGIN_VAR: &str = "BLAZE_PREBUILT_ORIGIN";

/// Environment variable overriding the ix prebuilt edge registry URL (default `https://pkg.ix.dev`).
pub const BLAZE_IX_REGISTRY_URL_VAR: &str = "BLAZE_IX_REGISTRY_URL";

/// Wire magic for canonical `BZPA01` attested prebuilt envelopes (`manifest + attestation + mode + payload`).
pub const PREBUILT_ENVELOPE_MAGIC: [u8; 6] = *b"BZPA01";

/// Current `BZPA01` wire format version.
pub const PREBUILT_ENVELOPE_VERSION: u16 = 1;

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
pub enum PrebuiltStreamMode {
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
    #[cfg(feature = "fetch")]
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
pub struct PrebuiltEnvelopeHeader {
    pub manifest: AttestedBuildManifest,
    pub attestation: OidcSlsaAttestation,
    pub stream_mode: PrebuiltStreamMode,
    pub boot_stream_url: FixedString<MAX_URL_BYTES>,
    pub header_url: FixedString<MAX_URL_BYTES>,
    pub payload_url: FixedString<MAX_URL_BYTES>,
    pub monorepo_index_url: FixedString<MAX_URL_BYTES>,
}

/// Verified delivery plan handed from [`resolve_for_run`] to the CLI launcher.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedStreamPlan {
    pub stream_mode: PrebuiltStreamMode,
    pub boot_stream_url: FixedString<MAX_URL_BYTES>,
    pub header_url: FixedString<MAX_URL_BYTES>,
    pub payload_url: FixedString<MAX_URL_BYTES>,
    pub monorepo_index_url: FixedString<MAX_URL_BYTES>,
    pub cas_envelope_key: CasKey,
}

/// Live end-to-end prebuilt resolution decision returned by [`resolve_for_run`].
#[must_use = "LivePrebuiltDecision must be matched: RunVerifiedPrebuilt must stream and launch the attested binary"]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LivePrebuiltDecision {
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
pub struct StreamedPrebuiltReport {
    pub launch_mode: LaunchMode,
    pub chunks_verified: u32,
    pub bytes_downloaded: u64,
    pub bytes_from_local_store: u64,
    pub peer_count: u32,
    pub total_binary_bytes: u64,
}

/// Target coordinates extracted for a remote `blaze run` invocation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RunTargetKind {
    /// Local directory / workspace checkout (no remote prebuilt probe).
    LocalWorkspace,
    /// Remote GitHub repository with validated [`PrebuiltTargetSpec`].
    Remote(PrebuiltTargetSpec),
}

/// Error produced while preparing or resolving a prebuilt run target.
pub enum PrebuiltRunError {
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

/// Render the resolver refusal with actionable policy guidance.
pub fn prebuilt_error_text(err: &PrebuiltRunError) -> FixedString<256> {
    let mut msg = FixedString::<256>::new();
    if let PrebuiltRunError::Resolve(PrebuiltResolveError::UnattestedRefusal(w)) = err {
        let _ = msg.str("no attested prebuilt for `").str(w.bin.as_str()).str("`")
            .str("\nRemove `--require-attested` to build from source.");
    } else {
        let _ = msg.show(err);
    }
    msg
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
    if !ix_registry_url.starts_with("https://") && !is_loopback_http(ix_registry_url) {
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

#[cfg(feature = "fetch")]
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

pub fn copy_fixed_url(raw: &str) -> Result<FixedString<MAX_URL_BYTES>, StreamDriverError> {
    let mut out = FixedString::<MAX_URL_BYTES>::new();
    if out.try_push_str(raw).is_err() {
        return Err(StreamDriverError::InvalidPrebuiltEnvelope);
    }
    Ok(out)
}

/// Encodes a canonical `BZPA01` attested prebuilt envelope (`manifest + attestation + stream URLs
/// + attested payload bytes`).
#[cfg(feature = "fetch")]
pub fn encode_prebuilt_envelope<'a>(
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
pub fn resolve_for_run<D: Driver>(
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
) -> Result<LivePrebuiltDecision, PrebuiltRunError> {
    let effective_origin = origin_override
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let effective_registry = effective_origin.or_else(|| {
        ix_registry_override
            .map(str::trim)
            .filter(|s| !s.is_empty())
    });

    let target_kind = classify_run_target_with_origin(
        dir_arg,
        resolved_commit_sha,
        package_override,
        bin_override,
        host_target_triple(),
        effective_registry,
    )?;

    let RunTargetKind::Remote(spec) = target_kind else {
        return Ok(LivePrebuiltDecision::LocalWorkspace);
    };

    // An ix override does not override the GitHub release probe. Check each
    // final destination separately, including the default release URL.
    let allow_probe = |url: &str| {
        !offline && (is_loopback_http(url) || (!cx.is_simulated() && net.is_some()))
    };
    transport.offline = offline;

    resolve_spec_live(
        fetching,
        spec,
        policy,
        allow_probe,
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
    allow_probe: impl Fn(&str) -> bool,
    refresh: bool,
    origin_override: Option<&str>,
    transport: &mut T,
    mut chunk_store: Option<&mut LocalCasChunkStore<'_, D>>,
    frame: &Frame,
) -> Result<LivePrebuiltDecision, PrebuiltRunError> {
    let selection = envelope_cas_key(&spec, origin_override);
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();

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
                            Ok(url) if !allow_probe(url.as_str()) => {
                                resolver.on_fetch_outcome(source, FetchOutcome::NotFound)
                            }
                            Ok(url) => match {
                                fetching();
                                transport.fetch_bytes(
                                    url.as_str(),
                                    MAX_PREBUILT_ENVELOPE_BYTES,
                                    &mut wire,
                                    alloc,
                                )
                            } {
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
}

// ---------------------------------------------------------------------------
// Streaming Execution (`BZST01`), Monorepo Index (`BZMI01`), & P2P Swarming
// ---------------------------------------------------------------------------

/// Environment variable listing comma-separated P2P chunk swarm peer base URLs.
pub const BLAZE_PEERS_VAR: &str = "BLAZE_PEERS";

/// Magic bytes for canonical `monorepo-index.bzmi` wire files.
pub const MONOREPO_INDEX_MAGIC: [u8; 6] = *b"BZMI01";

/// Wire version of `monorepo-index.bzmi`.
pub const MONOREPO_INDEX_VERSION: u16 = 1;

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
pub enum StreamDriverError {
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

pub fn stream_error_text(err: &StreamDriverError) -> FixedString<256> {
    let mut msg = FixedString::<256>::new();
    let _ = msg.show(err);
    msg
}

#[inline]
pub fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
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
pub struct ConfiguredSwarmPeer {
    pub id: PeerId,
    pub is_lan: bool,
    pub endpoint: FixedString<MAX_URL_BYTES>,
    pub initial_stats: PeerStats,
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
pub fn collect_configured_peers<'a>(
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

/// A tilde cannot occur in a StreamBinaryKey identifier. The short form
/// identifies the package by its eponymous binary. Both bin and target may
/// contain hyphens, so they occupy separate path components.
fn bundle_name(key: &StreamBinaryKey, suffix: &str) -> Result<FixedString<320>, StreamDriverError> {
    let mut name = FixedString::<320>::new();
    if key.package != key.bin {
        let _ = name.str(key.package.as_str()).str("~");
    } else if key.bin.as_str() == "." {
        return Err(StreamDriverError::InvalidPeerUrl);
    }
    let _ = name.str(key.bin.as_str()).str("/").str(key.target.as_str()).str(suffix);
    if name.is_refused() {
        return Err(StreamDriverError::BundleIoFailed);
    }
    Ok(name)
}

/// Formats the boot stream URL when the package and binary share a name.
/// `<base_url>/v1/stream/<owner>/<repo>/<bin>/<target>.bzst01.boot`.
#[cfg(any(test, feature = "fetch"))]
pub fn format_boot_stream_url(
    base_url: &str,
    repo: &str,
    bin: &str,
    target: &str,
) -> Result<FixedString<MAX_URL_BYTES>, StreamDriverError> {
    format_package_boot_stream_url(base_url, repo, bin, bin, target)
}

/// Formats the same package-qualified boot path that the bundle writer publishes.
#[cfg(any(test, feature = "fetch"))]
pub fn format_package_boot_stream_url(
    base_url: &str,
    repo: &str,
    package: &str,
    bin: &str,
    target: &str,
) -> Result<FixedString<MAX_URL_BYTES>, StreamDriverError> {
    let base = base_url.trim().trim_end_matches('/');
    if base.is_empty() || repo.is_empty() || repo.contains("..") {
        return Err(StreamDriverError::InvalidPeerUrl);
    }
    let key = StreamBinaryKey::try_new(package, bin, target)
        .map_err(|_| StreamDriverError::InvalidPeerUrl)?;
    let name = bundle_name(&key, ".bzst01.boot")?;
    let mut out = FixedString::<MAX_URL_BYTES>::new();
    let _ = out
        .str(base)
        .str("/v1/stream/")
        .str(repo.trim_matches('/'))
        .str("/")
        .str(name.as_str());
    if out.is_refused() {
        return Err(StreamDriverError::InvalidPeerUrl);
    }
    Ok(out)
}

/// Sans-IO network transport boundary for `BZST01` headers, `Range`-GET payloads, and P2P chunks
/// (Rule 14).
pub trait StreamTransport {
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
pub struct HttpStreamTransport<'c> {
    clock: &'c Clock,
    pub offline: bool,
    pub alloc: Alloc<'static>,
    #[cfg(feature = "fetch")]
    shared: SharedAlloc<'static>,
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
    pub fn new(clock: &'c Clock, heap: &'static blaze_own::Heap) -> HttpStreamTransport<'c> {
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

    /// Deliver each concurrent BZEX01 range response with its original plan entry.
    #[cfg(feature = "fetch")]
    pub fn fetch_startup_ranges<A: Allocator + Copy, E: From<StreamDriverError>>(
        &mut self,
        url: &str,
        ranges: &[CoalescedSegmentRange<A>],
        mut receive: impl FnMut(&CoalescedSegmentRange<A>, &[u8]) -> Result<(), E>,
    ) -> Result<(), E> {
        use blaze_http::driver::Fetched;
        use blaze_http::{Method, Range, Request, mailbox};

        let shared = self.shared;
        let https_only = url.starts_with("https://");
        let handle = self.ensure_handle(https_only)?;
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
                    url: blaze_own::String::from_str_in(url, shared),
                    range: Some(Range { first: span.start_offset, last: Some(span.end_offset - 1) }),
                    headers: blaze_own::Vec::new_in(shared),
                    body: blaze_own::Vec::new_in(shared),
                    gzip: false,
                    most: span.byte_len(),
                    https_only,
                };
                let key = u64::try_from(index).map_err(|_| StreamDriverError::InvalidStoreBundle)?;
                handle.fetch(request, STREAM_HTTP_TIMEOUT, key, &tx);
                in_flight += 1;
            }
            if in_flight == 0 {
                return Ok(());
            }
            let wait = STREAM_HTTP_TIMEOUT.saturating_add(STREAM_HTTP_WAIT_SLACK);
            let (key, fetched) = mailbox::answer("BZEX01 startup ranges", &rx, wait)
                .map_err(|_| StreamDriverError::TransportTimedOut)?
                .ok_or(StreamDriverError::TransportFailed)?;
            let index = usize::try_from(key).map_err(|_| StreamDriverError::InvalidStoreBundle)?;
            let span = ranges.get(index).ok_or(StreamDriverError::InvalidStoreBundle)?;
            let body = match fetched {
                Fetched::Answered { status: 206, body, .. } => body,
                Fetched::Answered { status, .. } => return Err(E::from(StreamDriverError::HttpStatus { status })),
                Fetched::Failed(_) => return Err(E::from(StreamDriverError::TransportFailed)),
                Fetched::TimedOut => return Err(E::from(StreamDriverError::TransportTimedOut)),
            };
            receive(span, body.as_slice())?;
            in_flight -= 1;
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
pub trait StreamChunkStore {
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
pub struct LocalCasChunkStore<'l, D: Driver> {
    pub lent: &'l Lent<D, Alloc<'static>>,
    advertised_count: u64,
}

impl<'l, D: Driver> LocalCasChunkStore<'l, D> {
    #[inline]
    pub const fn new(lent: &'l Lent<D, Alloc<'static>>) -> LocalCasChunkStore<'l, D> {
        LocalCasChunkStore { lent, advertised_count: 0 }
    }

    #[inline]
    fn chunk_cas_key(digest: &[u8; 32]) -> CasKey {
        CasKey(blaze_ids::ContentId::of(STREAM_CHUNK_CAS_DOMAIN, digest))
    }

    /// Decode in the store mapping. Only absence is a cache miss.
    pub fn get_envelope(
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
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::ChunkStoreErrorTranslated => "chunk-store-error-translated: local CAS store error is translated to StreamDriverError::ChunkStoreFailed or a cache miss so the streaming machine fetches from origin",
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
pub struct StreamLaunchReady {
    pub launch_mode: LaunchMode,
    pub startup_bytes_downloaded: u64,
    pub local_store_bytes_reused: u64,
    pub remaining_background_chunks: u32,
}

/// Result of resolving one lazy-slot fault through [`StreamExecDriver`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LazyFaultOutcome {
    pub chunk_id: u32,
    pub already_mapped: bool,
    pub woken_slots: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<LazyFaultOutcome>() == 12);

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
pub struct StreamExecDriver<'id> {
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
    pub fn start_from_header<S: StreamChunkStore, A: Allocator>(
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
    pub fn scheduler(&self) -> &SwarmPeerScheduler<'id> {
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
    pub fn handle_lazy_slot_fault<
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
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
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
/// Feeds arbitrary HTTP/3 / TCP read slices from `GET /v1/stream/{owner}/{repo}/{bin}/{target}.bzst01.boot`
/// into [`BootStreamDecoder`], runs Rule-74 header + attestation verification once on arrival,
/// pipes verified chunks into [`StreamExecDriver`] + [`StreamChunkStore`], and signals
/// [`StreamLaunchReady`] the exact instant `StartupSpine` finishes while `HotCore` and `ColdTail`
/// continue streaming in the background.
#[blaze::linear]
pub struct BootStreamSession<'id> {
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
pub struct EmittedStreamBundle {
    pub chunk_count: u32,
    pub total_bytes: u64,
    pub startup_bytes: u64,
    pub header_digest: [u8; 32],
    pub merkle_root: [u8; 32],
    pub cap_manifest_digest: [u8; 32],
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
/// `BZST01` header, payload, boot stream and content-addressed chunks (`chunks/<hex>.blzchk`)
/// and updates/writes `monorepo-index.bzmi` inside `bundle_dir` (`blaze build --emit-stream-bundle`).
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and build metadata at command edge (rule 75)")]
pub fn emit_stream_bundle_to_dir(
    cx: &Cx,
    fs: &Fs,
    bundle_dir: &str,
    package: &str,
    bin: &str,
    target: &str,
    artifact_bytes: &[u8],
    pgo_weights_hint: &[PgoSlotWeight],
    frame: &Frame,
) -> Result<EmittedStreamBundle, StreamDriverError> {
    if artifact_bytes.is_empty() {
        return Err(StreamDriverError::BundleEmptyArtifact);
    }
    let out_dir = open_or_create_bundle_dir(cx, fs, bundle_dir)?;

    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    BrandedAlloc::scope(alloc, move |ba| -> Result<EmittedStreamBundle, StreamDriverError> {

        // Compute canonical remote-run `.blzcap` capability manifest digest (Rule 74).
        let cap_manifest_digest = blaze_cli_sandbox::cap_sandbox::with_cap_bundle(
            blaze_cli_sandbox::cap_sandbox::CapRunKind::RemoteRun,
            blaze_cli_sandbox::cap_sandbox::CapCliFlags::EMPTY,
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

        let key = StreamBinaryKey::try_new(package, bin, target).map_err(StreamDriverError::Stream)?;
        let hdr_name = bundle_name(&key, ".bzst01.hdr")?;
        let bin_name = bundle_name(&key, if package == bin { ".bzst01.bin" } else { ".bzst01.payload" })?;
        let boot_name = bundle_name(&key, ".bzst01.boot")?;

        let hdr_path =
            Path::new(hdr_name.as_str()).map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
        let bin_path =
            Path::new(bin_name.as_str()).map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
        let boot_path =
            Path::new(boot_name.as_str()).map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
        let binary_dir = hdr_path.parent_str().ok_or(StreamDriverError::BundleIoFailed)?;
        for directory in ["chunks", binary_dir] {
            let path = Path::new(directory)
                .map_err(|_: BstdPathError| StreamDriverError::BundleIoFailed)?;
            match out_dir.make_dir(cx, &path, Durable::No) {
                Ok(_) => {}
                Err(err) if err.kind == FsKind::Exists => {}
                Err(_) => return Err(StreamDriverError::BundleIoFailed),
            }
        }
        out_dir
            .publish(cx, &hdr_path, Content::bytes(bundle.header_bytes()), Durable::No)
            .map_err(|_: FsError| StreamDriverError::BundleIoFailed)?;
        out_dir
            .publish(cx, &bin_path, Content::bytes(bundle.payload_bytes()), Durable::No)
            .map_err(|_: FsError| StreamDriverError::BundleIoFailed)?;

        // Also emit single-flight `BZBT01` framed boot stream for 0-RTT HTTP/3.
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
        let previous = LinearGuard::new(raw_index, |m| m.free(ba));

        let mut header_url = FixedString::<MAX_URL_BYTES>::new();
        let _ = header_url.str("cas://").str(hdr_name.as_str());
        if header_url.is_refused() {
            return Err(StreamDriverError::BundleIoFailed);
        }
        let bin_ref = bundle
            .binary_ref(header_url.as_str())
            .map_err(StreamDriverError::Stream)?;
        let mut index = LinearGuard::new(MonorepoIndex::new(), |m| m.free(ba));
        for entry in previous.entries() {
            if entry.key != key {
                index.register(
                    entry.key.package.as_str(),
                    entry.key.bin.as_str(),
                    entry.key.target.as_str(),
                    entry.binary,
                    ba,
                ).map_err(StreamDriverError::Stream)?;
            }
        }
        index.register(package, bin, target, bin_ref, ba).map_err(StreamDriverError::Stream)?;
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

/// The CLI slices an executable into dense, zero-based slots, one per chunk.
/// PGO changes wire order only. Require a bijection before trusting this layout.
fn reconstruct_binary(
    header: &VerifiedStreamHeader<'_>,
    store: &impl StreamChunkStore,
    out: &mut CapVec<u8>,
    alloc: Alloc<'_>,
) -> Result<(), StreamDriverError> {
    let invalid = StreamDriverError::Stream(StreamExecError::InvalidHeader);
    let slots = header.slot_map();
    if slots.len() != header.chunks().len() || slots.is_empty() {
        return Err(invalid);
    }
    out.clear();
    for (ordinal, slot) in slots.iter().enumerate() {
        if usize::try_from(slot.slot_id) != Ok(ordinal)
            || header.slots_for_chunk(slot.chunk_id) != [slot.slot_id]
        {
            return Err(invalid);
        }
        let desc = header.chunk(slot.chunk_id).ok_or(invalid)?;
        let start = out.len();
        if !store.get_chunk(&desc.digest, out, alloc)?
            || out.len().checked_sub(start) != Some(usize::try_from(desc.byte_len).map_err(|_| invalid)?)
        {
            return Err(StreamDriverError::ChunkStoreFailed);
        }
    }
    if u64::try_from(out.len()) != Ok(header.total_bytes()) {
        return Err(invalid);
    }
    Ok(())
}

/// Streams, Merkle-verifies, and reassembles a verified prebuilt executable using
/// [`BootStreamSession`] (`BZBT01`), [`StreamExecDriver`] (`BZST01` + `--peer` P2P swarm),
/// or direct `LocalCas` verified bytes, persisting every verified chunk into `chunk_store`.
#[expect(clippy::too_many_arguments, reason = "explicit sans-IO transport, store, peers, and branded allocator")]
pub fn stream_and_verify_prebuilt_payload<'bytes, 'id, D: Driver, T: StreamTransport>(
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
            let header = drv.scheduler().machine().header();
            reconstruct_binary(header, chunk_store, out_binary, scratch)?;
            let launch_mode = launch_ready
                .map(|r| r.launch_mode)
                .unwrap_or_else(|| drv.initial_launch_mode());
            let bytes_downloaded = drv.scheduler().machine().bytes_downloaded();
            let bytes_from_local_store = drv.scheduler().machine().bytes_from_local_store();
            let chunks_verified = header.chunk_count();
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

            let header = driver.scheduler().machine().header();
            reconstruct_binary(header, chunk_store, out_binary, scratch)?;
            let chunks_verified = header.chunk_count();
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

pub fn run_bzst01_streaming_package<'id, T: StreamTransport, S: StreamChunkStore, A: Allocator>(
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
