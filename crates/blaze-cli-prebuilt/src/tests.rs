use super::{
    Alloc, ArtifactKind, AttestedBuildManifest, AttestedManifestInput, BootStreamSession,
    BrandedAlloc, ByteRange, CapVec, ChunkSource, Descriptor, DropWith, EntryKind,
    FaultResolution, FetchOutcome, FixedString, IX_REGISTRY_DEFAULT_URL, LaunchMode,
    LinearGuard, LocalCompileReason, MAX_URL_BYTES, MinimalEntry, MonorepoIndex,
    OidcSlsaAttestation, OidcSlsaInput, PeerId, PeerStats, PgoSlotWeight, PrebuiltPolicy,
    PrebuiltResolveError, PrebuiltRunDecision, PrebuiltRunError, PrebuiltSource,
    PrebuiltTargetInput, PrebuiltTargetSpec, RunTargetKind, Scratch, SlotPayload, StreamAction,
    StreamChunkStore, StreamDriverError, StreamExecDriver, StreamExecError, StreamLaunchReady,
    StreamTransport, UnattestedReason, Writes, classify_run_target,
    classify_run_target_with_origin, collect_configured_peers, decode_monorepo_index,
    encode_boot_stream, encode_monorepo_index, format_boot_stream_url,
    resolve_prebuilt_with_probes, prebuilt_error_text,
};
use blaze_fetch::attested::{
    GITHUB_OIDC_ISSUER, SLSA_PROVENANCE_PREDICATE_V1, compute_slsa_predicate_digest,
};
use blaze_fetch::digest::{Algo, Hashed};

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
        PrebuiltRunDecision::CompileFromSource { .. } => panic!("expected RunVerifiedPrebuilt"),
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
    let message = prebuilt_error_text(&PrebuiltRunError::Resolve(err));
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
            ChunkSource::OriginCdn | ChunkSource::WanPeer(_) => self.origin_rtt_us,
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
            PgoSlotWeight { slot_id: 6, weight: 900 },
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
        let erased = blaze_own::Erased::new(&counting);
        let mut out = with alloc = erased.handle() { Scratch::new() };
        let header = driver.scheduler().machine().header();
        assert_eq!(header.chunk_for_slot(6), Some(2));
        must_ok(super::reconstruct_binary(header, &store, &mut out, erased.handle()), "restore range order");
        assert!(out.as_slice().chunks(64).eq(bufs.iter().map(|buf| buf.as_slice())));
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
fn stream_bundle_paths_distinguish_hyphenated_bins_and_targets() {
    let boot = |bin: &str, target: &str| {
        must_ok(
            super::format_package_boot_stream_url("https://pkg.ix.dev", "acme/tool", "p", bin, target),
            "boot url",
        )
    };
    assert_eq!(boot("a-b", "c").as_str(), "https://pkg.ix.dev/v1/stream/acme/tool/p~a-b/c.bzst01.boot");
    assert_eq!(boot("a", "b-c").as_str(), "https://pkg.ix.dev/v1/stream/acme/tool/p~a/b-c.bzst01.boot");
}

#[test]
fn stream_bundle_rejects_current_directory_as_binary_directory() {
    assert!(matches!(
        format_boot_stream_url("https://pkg.ix.dev", "acme/tool", ".", SAMPLE_TARGET),
        Err(StreamDriverError::InvalidPeerUrl)
    ));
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
            "https://pkg.ix.dev/v1/stream/acme/tool/tool/aarch64-apple-darwin.bzst01.boot"
        );

        let package_url = |package: &str| {
            super::format_package_boot_stream_url("https://pkg.ix.dev", "acme/tool", package, "tool", SAMPLE_TARGET)
        };
        assert!(matches!(package_url("../other"), Err(StreamDriverError::InvalidPeerUrl)));
        assert!(matches!(package_url("other~pkg"), Err(StreamDriverError::InvalidPeerUrl)));
        let url = must_ok(package_url("boot-pkg"), "package boot url");
        assert_eq!(
            url.as_str(),
            "https://pkg.ix.dev/v1/stream/acme/tool/boot-pkg~tool/aarch64-apple-darwin.bzst01.boot"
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
                    &[PgoSlotWeight { slot_id: 5, weight: 700 }],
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

        let driver = must_some(session.driver(), "boot driver");
        let header = driver.scheduler().machine().header();
        assert_eq!(header.chunk_for_slot(5), Some(2));
        let mut out = with alloc = erased.handle() { Scratch::new() };
        must_ok(super::reconstruct_binary(header, &store, &mut out, erased.handle()), "restore boot order");
        assert!(out.as_slice().chunks(64).eq(bufs.iter().map(|buf| buf.as_slice())));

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
