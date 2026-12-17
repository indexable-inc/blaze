//! Attested minimal-build artifact verification and prebuilt resolver for `blaze run`.
//!
//! Enforces three invariants without ambient IO, clocks, threads, or global allocation
//! (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`):
//!
//! 1. **Minimal-build whitelist ([`MinimalBundleGuard`], rules 73 & 74):**
//!    A prebuilt artifact bundle may contain ONLY exact build output paths (`bin/<bin>` for
//!    [`ArtifactKind::StandaloneAot`], `records/<hex>.blzrec` for
//!    [`ArtifactKind::SignedJitRecords`], optional `profile.blzpgo`, `manifest.json`, and
//!    `SHA256SUMS`). Any source file (`.rs`, `.c`, `.toml`), secret/hidden path (`.env`, `.git`,
//!    `.ssh`, `id_*`), path traversal (`..`, absolute `/`), symlink escape, case-colliding
//!    duplicate, or oversized bundle is refused loudly before any byte is trusted.
//! 2. **GitHub Actions claim and digest checks ([`VerifiedPrebuiltArtifact`], rule 74):**
//!    Only [`verify_attested_artifact`] can construct a [`VerifiedPrebuiltArtifact`], after
//!    checking the GitHub Actions OIDC issuer (`https://token.actions.githubusercontent.com`),
//!    SLSA v1 predicate type, strict GitHub Actions `.github/workflows/<file>.yml|yaml@refs/...`
//!    workflow reference, `(repo, commit_sha, target_triple)` binding, minimal-bundle whitelist,
//!    exact constant-time BLAKE3 and SHA-256 payload digests, and the domain-separated SLSA
//!    predicate digest. BZPA01 carries no issuer signature or certificate chain.
//!    These checks depend on an authenticated source for the claims.
//! 3. **GitHub Actions–only prebuilt policy + loud tamper refusal ([`PrebuiltRunResolver`], rule 3):**
//!    Probes sources in deterministic order `LocalCas -> IxEdgeR2 -> GitHubRelease ->
//!    LocalJitCompile` under an explicit [`PrebuiltPolicy`]. NEVER executes an unattested
//!    prebuilt binary: when an unattested asset is encountered or no attested GitHub Actions
//!    release exists, records the reason in [`UnattestedWarning`] and
//!    compiles cleanly from source under [`PrebuiltPolicy::PreferPrebuilt`] (or refuses with
//!    [`PrebuiltResolveError::UnattestedRefusal`] under [`PrebuiltPolicy::RequireAttestedPrebuilt`]).
//!    A mismatch terminates immediately with
//!    [`PrebuiltResolveError::SecurityRefusal`].

#![blaze::sans_io]
#![forbid(unsafe_code)]

use blaze_own::{FixedString, Full};
use blaze_text::{Put, Show, Writes};

use crate::auth::fixed_truncate;
use crate::pkg_index::starts_with_ascii_ci;
use crate::digest::{self, Algo, Blake3, Hashed, ct_eq_32};

/// Exact GitHub Actions OIDC issuer required for keyless SLSA build provenance attestations.
pub const GITHUB_OIDC_ISSUER: &str = "https://token.actions.githubusercontent.com";

/// SLSA Provenance v1 predicate type URI emitted by `actions/attest-build-provenance@v2`.
pub const SLSA_PROVENANCE_PREDICATE_V1: &str = "https://slsa.dev/provenance/v1";

/// Default HTTPS base URL of the ix prebuilt artifact edge registry.
pub const IX_REGISTRY_DEFAULT_URL: &str = "https://pkg.ix.dev";

/// Maximum entries accepted inside one minimal prebuilt bundle manifest (rule 18).
pub const MAX_MINIMAL_ENTRIES: usize = 32;

/// Default maximum uncompressed or packed bundle size accepted (128 MiB, rule 18).
pub const MAX_BUNDLE_BYTES: u64 = 128 * 1024 * 1024;

/// Maximum UTF-8 byte length of a single bundle entry path (rule 18).
pub const MAX_ENTRY_PATH_BYTES: usize = 160;

/// Exact minimal-bundle path permitted for an optional attested `BLZPGO01` portable PGO profile.
pub const ATTESTED_PGO_PROFILE_PATH: &str = "profile.blzpgo";

/// Domain separation prefix for canonical SLSA predicate digests.
const SLSA_PREDICATE_DOMAIN: &[u8] = b"blaze-attested-slsa-v1\0";

/// Domain separation prefix for local CAS lookup keys.
const PREBUILT_CAS_DOMAIN: &[u8] = b"blaze-prebuilt-cas-v2\0";

/// Payload shape of a minimal build artifact attested by GitHub Actions.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ArtifactKind {
    /// Standalone native executable built with `blaze build --aot-experimental` (`bin/<bin>`).
    StandaloneAot,
    /// Signed JIT record bundle (`records/<hex>.blzrec`).
    SignedJitRecords,
}

impl ArtifactKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            ArtifactKind::StandaloneAot => "StandaloneAot",
            ArtifactKind::SignedJitRecords => "SignedJitRecords",
        }
    }
}

impl Show for ArtifactKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.as_str());
    }
}

impl blaze_text::DebugForm for ArtifactKind {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// File entry kind recorded in a minimal bundle manifest.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EntryKind {
    RegularFile,
    Executable,
    Symlink,
}

impl Show for EntryKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            EntryKind::RegularFile => out.str("RegularFile"),
            EntryKind::Executable => out.str("Executable"),
            EntryKind::Symlink => out.str("Symlink"),
        };
    }
}

/// One entry inside an [`AttestedBuildManifest`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MinimalEntry {
    pub path: FixedString<MAX_ENTRY_PATH_BYTES>,
    pub kind: EntryKind,
    pub size_bytes: u64,
    pub blake3: Blake3,
}

impl MinimalEntry {
    /// Empty sentinel entry used to initialize fixed-capacity manifest arrays.
    pub const EMPTY: MinimalEntry = MinimalEntry {
        path: FixedString::new(),
        kind: EntryKind::RegularFile,
        size_bytes: 0,
        blake3: Blake3([0; 32]),
    };

    /// Constructs a [`MinimalEntry`], failing loudly if `path` exceeds [`MAX_ENTRY_PATH_BYTES`].
    pub fn try_new(
        path: &str,
        kind: EntryKind,
        size_bytes: u64,
        blake3: Blake3,
    ) -> Result<MinimalEntry, MinimalBundleError> {
        let mut stored = FixedString::<MAX_ENTRY_PATH_BYTES>::new();
        if stored.try_push_str(path).is_err() {
            return Err(MinimalBundleError::PathTooLong {
                len: path.len(),
                max: MAX_ENTRY_PATH_BYTES,
            });
        }
        Ok(MinimalEntry { path: stored, kind, size_bytes, blake3 })
    }
}

/// Named arguments for constructing an [`AttestedBuildManifest`].
#[derive(Clone, Copy)]
pub struct AttestedManifestInput<'a> {
    pub repo: &'a str,
    pub commit_sha: &'a str,
    pub workflow_ref: &'a str,
    pub target_triple: &'a str,
    pub blaze_version: &'a str,
    pub package: &'a str,
    pub bin: &'a str,
    pub artifact_kind: ArtifactKind,
    pub bundle_blake3: Blake3,
    pub slsa_predicate_digest: [u8; 32],
}

/// Signed/attested metadata describing a minimal prebuilt artifact bundle.
///
/// Stored inline with fixed-capacity fields so it requires zero heap allocation and no stored
/// allocators (`#![no_std]`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AttestedBuildManifest {
    pub repo: FixedString<160>,
    pub commit_sha: FixedString<40>,
    pub workflow_ref: FixedString<256>,
    pub target_triple: FixedString<96>,
    pub blaze_version: FixedString<96>,
    pub package: FixedString<96>,
    pub bin: FixedString<96>,
    pub artifact_kind: ArtifactKind,
    pub entries: [MinimalEntry; MAX_MINIMAL_ENTRIES],
    pub entry_count: usize,
    pub bundle_blake3: Blake3,
    pub slsa_predicate_digest: [u8; 32],
}

impl AttestedBuildManifest {
    /// Builds a manifest from validated metadata fields and a slice of bundle entries.
    pub fn try_new(
        input: AttestedManifestInput<'_>,
        entries: &[MinimalEntry],
    ) -> Result<AttestedBuildManifest, ManifestBuildError> {
        if entries.len() > MAX_MINIMAL_ENTRIES {
            return Err(ManifestBuildError::TooManyEntries {
                count: entries.len(),
                max: MAX_MINIMAL_ENTRIES,
            });
        }
        let repo = copy_fixed::<160>(input.repo, ManifestField::Repo)?;
        let commit_sha = copy_fixed::<40>(input.commit_sha, ManifestField::CommitSha)?;
        let workflow_ref = copy_fixed::<256>(input.workflow_ref, ManifestField::WorkflowRef)?;
        let target_triple = copy_fixed::<96>(input.target_triple, ManifestField::TargetTriple)?;
        let blaze_version = copy_fixed::<96>(input.blaze_version, ManifestField::BlazeVersion)?;
        let package = copy_fixed::<96>(input.package, ManifestField::Package)?;
        let bin = copy_fixed::<96>(input.bin, ManifestField::Bin)?;

        let mut stored = [MinimalEntry::EMPTY; MAX_MINIMAL_ENTRIES];
        for (slot, entry) in stored.iter_mut().zip(entries) {
            *slot = *entry;
        }
        Ok(AttestedBuildManifest {
            repo,
            commit_sha,
            workflow_ref,
            target_triple,
            blaze_version,
            package,
            bin,
            artifact_kind: input.artifact_kind,
            entries: stored,
            entry_count: entries.len(),
            bundle_blake3: input.bundle_blake3,
            slsa_predicate_digest: input.slsa_predicate_digest,
        })
    }

    /// Returns the populated entries slice bounded by [`MAX_MINIMAL_ENTRIES`].
    pub fn entries(&self) -> &[MinimalEntry] {
        self.entries.get(..self.entry_count).unwrap_or(&self.entries)
    }
}

/// Which field overflowed its fixed bound while building an [`AttestedBuildManifest`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ManifestField {
    Repo,
    CommitSha,
    WorkflowRef,
    TargetTriple,
    BlazeVersion,
    Package,
    Bin,
    OidcIssuer,
    PredicateType,
    RegistryUrl,
}

impl Show for ManifestField {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            ManifestField::Repo => out.str("repo"),
            ManifestField::CommitSha => out.str("commit_sha"),
            ManifestField::WorkflowRef => out.str("workflow_ref"),
            ManifestField::TargetTriple => out.str("target_triple"),
            ManifestField::BlazeVersion => out.str("blaze_version"),
            ManifestField::Package => out.str("package"),
            ManifestField::Bin => out.str("bin"),
            ManifestField::OidcIssuer => out.str("oidc_issuer"),
            ManifestField::PredicateType => out.str("predicate_type"),
            ManifestField::RegistryUrl => out.str("ix_registry_url"),
        };
    }
}

/// Why constructing an [`AttestedBuildManifest`], [`OidcSlsaAttestation`], or
/// [`PrebuiltTargetSpec`] failed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ManifestBuildError {
    InvalidCoordinate { field: ManifestField },
    FieldTooLong { field: ManifestField, len: usize, max: usize },
    TooManyEntries { count: usize, max: usize },
}

impl Show for ManifestBuildError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            ManifestBuildError::InvalidCoordinate { field } => {
                out.str("invalid prebuilt coordinate `").show(&field).str("`");
            }
            ManifestBuildError::FieldTooLong { field, len, max } => {
                out.str("manifest field `")
                    .show(&field)
                    .str("` is ")
                    .int(len)
                    .str(" bytes, past the limit of ")
                    .int(max);
            }
            ManifestBuildError::TooManyEntries { count, max } => {
                out.str("bundle has ")
                    .int(count)
                    .str(" entries, past the limit of ")
                    .int(max);
            }
        }
    }
}

/// Parsed GitHub OIDC SLSA v1 build provenance attestation envelope.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct OidcSlsaAttestation {
    pub oidc_issuer: FixedString<128>,
    pub predicate_type: FixedString<96>,
    pub repo: FixedString<160>,
    pub commit_sha: FixedString<40>,
    pub workflow_ref: FixedString<256>,
    pub target_triple: FixedString<96>,
    pub subject_sha256: [u8; 32],
    pub subject_blake3: Blake3,
    pub slsa_predicate_digest: [u8; 32],
}

/// Named arguments for constructing an [`OidcSlsaAttestation`].
#[derive(Clone, Copy)]
pub struct OidcSlsaInput<'a> {
    pub oidc_issuer: &'a str,
    pub predicate_type: &'a str,
    pub repo: &'a str,
    pub commit_sha: &'a str,
    pub workflow_ref: &'a str,
    pub target_triple: &'a str,
    pub subject_sha256: [u8; 32],
    pub subject_blake3: Blake3,
    pub slsa_predicate_digest: [u8; 32],
}

impl OidcSlsaAttestation {
    /// Builds an [`OidcSlsaAttestation`], failing loudly if any string exceeds its fixed capacity.
    pub fn try_new(input: OidcSlsaInput<'_>) -> Result<OidcSlsaAttestation, ManifestBuildError> {
        Ok(OidcSlsaAttestation {
            oidc_issuer: copy_fixed::<128>(input.oidc_issuer, ManifestField::OidcIssuer)?,
            predicate_type: copy_fixed::<96>(input.predicate_type, ManifestField::PredicateType)?,
            repo: copy_fixed::<160>(input.repo, ManifestField::Repo)?,
            commit_sha: copy_fixed::<40>(input.commit_sha, ManifestField::CommitSha)?,
            workflow_ref: copy_fixed::<256>(input.workflow_ref, ManifestField::WorkflowRef)?,
            target_triple: copy_fixed::<96>(input.target_triple, ManifestField::TargetTriple)?,
            subject_sha256: input.subject_sha256,
            subject_blake3: input.subject_blake3,
            slsa_predicate_digest: input.slsa_predicate_digest,
        })
    }
}

/// Computes the canonical, length-prefixed, domain-separated BLAKE3 SLSA predicate digest binding
/// `(repo, commit_sha, workflow_ref, target_triple, artifact_kind, bundle_blake3)`.
pub fn compute_slsa_predicate_digest(
    repo: &str,
    commit_sha: &str,
    workflow_ref: &str,
    target_triple: &str,
    artifact_kind: ArtifactKind,
    bundle_blake3: &Blake3,
) -> [u8; 32] {
    let mut h = blaze_ids::b3::Hasher::new();
    h.update(SLSA_PREDICATE_DOMAIN);
    feed_len_prefixed(&mut h, repo.as_bytes());
    feed_len_prefixed(&mut h, commit_sha.as_bytes());
    feed_len_prefixed(&mut h, workflow_ref.as_bytes());
    feed_len_prefixed(&mut h, target_triple.as_bytes());
    feed_len_prefixed(&mut h, artifact_kind.as_str().as_bytes());
    h.update(&bundle_blake3.0);
    h.finalize()
}

fn feed_len_prefixed(hasher: &mut blaze_ids::b3::Hasher, bytes: &[u8]) {
    let len = u32::try_from(bytes.len()).unwrap_or(u32::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

/// Why [`MinimalBundleGuard::verify_entries`] refused a prebuilt artifact bundle.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MinimalBundleError {
    EmptyBundle,
    TooManyEntries { count: usize, max: usize },
    PathTooLong { len: usize, max: usize },
    InvalidBinName,
    PathTraversal { path: FixedString<MAX_ENTRY_PATH_BYTES> },
    SymlinkEscape { path: FixedString<MAX_ENTRY_PATH_BYTES> },
    SecretPath { path: FixedString<MAX_ENTRY_PATH_BYTES> },
    UnrelatedFile { path: FixedString<MAX_ENTRY_PATH_BYTES> },
    DuplicatePath { path: FixedString<MAX_ENTRY_PATH_BYTES> },
    MissingRequiredFile { expected: FixedString<MAX_ENTRY_PATH_BYTES> },
    OversizedBundle { total_bytes: u64, max_bytes: u64 },
}

impl Show for MinimalBundleError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            MinimalBundleError::EmptyBundle => {
                out.str("minimal bundle is empty (expected build output, manifest.json, and SHA256SUMS)");
            }
            MinimalBundleError::TooManyEntries { count, max } => {
                out.str("minimal bundle has ")
                    .int(count)
                    .str(" entries, past the limit of ")
                    .int(max);
            }
            MinimalBundleError::PathTooLong { len, max } => {
                out.str("bundle entry path is ")
                    .int(len)
                    .str(" bytes, past the limit of ")
                    .int(max);
            }
            MinimalBundleError::InvalidBinName => {
                out.str("manifest binary name is invalid (expected ASCII `[A-Za-z0-9._-]` without leading `.` or `..`)");
            }
            MinimalBundleError::PathTraversal { ref path } => {
                out.str("minimal bundle refused path traversal `")
                    .str(path.as_str())
                    .str("`");
            }
            MinimalBundleError::SymlinkEscape { ref path } => {
                out.str("minimal bundle refused symlink entry `")
                    .str(path.as_str())
                    .str("`");
            }
            MinimalBundleError::SecretPath { ref path } => {
                out.str("minimal bundle refused secret/hidden path `")
                    .str(path.as_str())
                    .str("`");
            }
            MinimalBundleError::UnrelatedFile { ref path } => {
                out.str("minimal bundle refused unrelated/source file `")
                    .str(path.as_str())
                    .str("` (only bin/<name>, records/<hex>.blzrec, optional profile.blzpgo, manifest.json, and SHA256SUMS are permitted)");
            }
            MinimalBundleError::DuplicatePath { ref path } => {
                out.str("minimal bundle refused duplicate/case-colliding path `")
                    .str(path.as_str())
                    .str("`");
            }
            MinimalBundleError::MissingRequiredFile { ref expected } => {
                out.str("minimal bundle missing required file `")
                    .str(expected.as_str())
                    .str("`");
            }
            MinimalBundleError::OversizedBundle { total_bytes, max_bytes } => {
                out.str("minimal bundle size ")
                    .int(total_bytes)
                    .str(" bytes exceeds maximum ")
                    .int(max_bytes)
                    .str(" bytes");
            }
        }
    }
}

impl blaze_text::DebugForm for MinimalBundleError {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Rule-74 proof returned ONLY by [`MinimalBundleGuard::verify_entries`], certifying that every
/// entry in the bundle belongs strictly to the minimal build output whitelist.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MinimalBundleProof {
    entry_count: usize,
    total_bytes: u64,
    payload_count: usize,
    has_pgo_profile: bool,
}

impl MinimalBundleProof {
    #[inline]
    pub const fn entry_count(&self) -> usize {
        self.entry_count
    }

    #[inline]
    pub const fn total_bytes(&self) -> u64 {
        self.total_bytes
    }

    #[inline]
    pub const fn payload_count(&self) -> usize {
        self.payload_count
    }

    #[inline]
    pub const fn has_pgo_profile(&self) -> bool {
        self.has_pgo_profile
    }
}

/// Strict whitelist guard enforcing "minimal build artifacts only — zero source, zero secrets,
/// zero traversal, zero symlinks, zero stray files" (rules 73 & 74).
pub struct MinimalBundleGuard;

impl MinimalBundleGuard {
    /// Verifies every entry in `entries` against the strict minimal-build whitelist for
    /// `(artifact_kind, bin_name)` under `max_bundle_bytes`.
    pub fn verify_entries(
        artifact_kind: ArtifactKind,
        bin_name: &str,
        entries: &[MinimalEntry],
        max_bundle_bytes: u64,
    ) -> Result<MinimalBundleProof, MinimalBundleError> {
        let max_bundle_bytes = max_bundle_bytes.min(MAX_BUNDLE_BYTES);
        if !is_safe_bin_name(bin_name) {
            return Err(MinimalBundleError::InvalidBinName);
        }
        if entries.is_empty() {
            return Err(MinimalBundleError::EmptyBundle);
        }
        if entries.len() > MAX_MINIMAL_ENTRIES {
            return Err(MinimalBundleError::TooManyEntries {
                count: entries.len(),
                max: MAX_MINIMAL_ENTRIES,
            });
        }

        let mut total_bytes = 0u64;
        let mut saw_manifest = false;
        let mut saw_sums = false;
        let mut has_pgo_profile = false;
        let mut payload_count = 0usize;

        for (idx, entry) in entries.iter().enumerate() {
            let path = entry.path.as_str();

            if entry.kind == EntryKind::Symlink {
                return Err(MinimalBundleError::SymlinkEscape { path: entry.path });
            }
            if entry.path.is_refused() || is_path_traversal(path) {
                return Err(MinimalBundleError::PathTraversal { path: entry.path });
            }
            if is_secret_or_hidden_path(path) {
                return Err(MinimalBundleError::SecretPath { path: entry.path });
            }

            // Refuse duplicate or case-colliding entries (APFS / macOS safety).
            if entries.iter().take(idx).any(|prev| prev.path.as_str().eq_ignore_ascii_case(path)) {
                return Err(MinimalBundleError::DuplicatePath { path: entry.path });
            }

            // Strict whitelist: ONLY `manifest.json`, `SHA256SUMS`, optional `profile.blzpgo`,
            // `bin/<bin_name>` (AOT), or `records/<hex>.blzrec` (JIT records).
            if path == "manifest.json" {
                if entry.kind != EntryKind::RegularFile {
                    return Err(MinimalBundleError::UnrelatedFile { path: entry.path });
                }
                saw_manifest = true;
            } else if path == "SHA256SUMS" {
                if entry.kind != EntryKind::RegularFile {
                    return Err(MinimalBundleError::UnrelatedFile { path: entry.path });
                }
                saw_sums = true;
            } else if path == ATTESTED_PGO_PROFILE_PATH {
                if entry.kind != EntryKind::RegularFile {
                    return Err(MinimalBundleError::UnrelatedFile { path: entry.path });
                }
                has_pgo_profile = true;
            } else {
                match artifact_kind {
                    ArtifactKind::StandaloneAot => {
                        if !is_exact_bin_path(path, bin_name) {
                            return Err(MinimalBundleError::UnrelatedFile { path: entry.path });
                        }
                        payload_count += 1;
                    }
                    ArtifactKind::SignedJitRecords => {
                        if entry.kind != EntryKind::RegularFile || !is_valid_record_path(path) {
                            return Err(MinimalBundleError::UnrelatedFile { path: entry.path });
                        }
                        payload_count += 1;
                    }
                }
            }

            match total_bytes.checked_add(entry.size_bytes) {
                Some(sum) => {
                    if sum > max_bundle_bytes {
                        return Err(MinimalBundleError::OversizedBundle {
                            total_bytes: sum,
                            max_bytes: max_bundle_bytes,
                        });
                    }
                    total_bytes = sum;
                }
                None => {
                    return Err(MinimalBundleError::OversizedBundle {
                        total_bytes: u64::MAX,
                        max_bytes: max_bundle_bytes,
                    });
                }
            }
        }

        if !saw_manifest {
            return Err(MinimalBundleError::MissingRequiredFile {
                expected: fixed_truncate::<MAX_ENTRY_PATH_BYTES>("manifest.json"),
            });
        }
        if !saw_sums {
            return Err(MinimalBundleError::MissingRequiredFile {
                expected: fixed_truncate::<MAX_ENTRY_PATH_BYTES>("SHA256SUMS"),
            });
        }
        if payload_count == 0 {
            let expected = match artifact_kind {
                ArtifactKind::StandaloneAot => {
                    let mut out = FixedString::<MAX_ENTRY_PATH_BYTES>::new();
                    push_trunc(&mut out, "bin/");
                    push_trunc(&mut out, bin_name);
                    out
                }
                ArtifactKind::SignedJitRecords => {
                    fixed_truncate::<MAX_ENTRY_PATH_BYTES>("records/<hex>.blzrec")
                }
            };
            return Err(MinimalBundleError::MissingRequiredFile { expected });
        }

        Ok(MinimalBundleProof {
            entry_count: entries.len(),
            total_bytes,
            payload_count,
            has_pgo_profile,
        })
    }
}

/// Planted-bug switches for DST oracle controls (rules 43 & 53). Always [`AttestationPlant::None`]
/// in production code paths.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AttestationPlant {
    None,
    /// Planted bug: skip BLAKE3 + SHA-256 payload digest verification.
    SkipPayloadDigestCheck,
    /// Planted bug: skip GitHub OIDC issuer verification.
    SkipOidcIssuerCheck,
    /// Planted bug: skip GitHub Actions `.github/workflows/` `workflow_ref` verification.
    SkipWorkflowRefCheck,
    /// Planted bug: skip minimal-bundle whitelist guard.
    SkipMinimalBundleGuard,
    /// Planted bug: allow [`PrebuiltRunResolver`] to fall back to `LocalJitCompile` on tamper.
    FallbackOnSecurityRefusal,
    /// Planted bug: allow [`PrebuiltRunResolver`] to accept an unattested prebuilt artifact.
    AcceptUnattestedPrebuilt,
}

/// Why [`verify_attested_artifact`] refused an artifact bundle.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AttestationError {
    InvalidPackage,
    PackageMismatch { expected: FixedString<96>, actual: FixedString<96> },
    BinaryMismatch { expected: FixedString<96>, actual: FixedString<96> },
    InvalidExpectedRepo,
    InvalidExpectedCommit,
    InvalidExpectedTarget,
    UntrustedOidcIssuer { actual: FixedString<128> },
    InvalidPredicateType { actual: FixedString<96> },
    RepoMismatch { expected: FixedString<160>, actual: FixedString<160> },
    CommitMismatch { expected: FixedString<40>, actual: FixedString<40> },
    TargetMismatch { expected: FixedString<96>, actual: FixedString<96> },
    InvalidGitHubWorkflowRef { actual: FixedString<256> },
    WorkflowRefMismatch,
    OversizedPayload { actual: u64, max: u64 },
    MinimalBundle(MinimalBundleError),
    Blake3DigestMismatch { expected: Blake3, actual: Blake3 },
    Sha256DigestMismatch { expected: [u8; 32], actual: [u8; 32] },
    PredicateDigestMismatch { expected: [u8; 32], actual: [u8; 32] },
}

impl Show for AttestationError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            AttestationError::InvalidPackage => {
                out.str("invalid prebuilt package name");
            }
            AttestationError::PackageMismatch { expected, actual } => {
                out.str("expected package ").str(expected.as_str()).str(", got ").str(actual.as_str());
            }
            AttestationError::BinaryMismatch { expected, actual } => {
                out.str("expected binary ").str(expected.as_str()).str(", got ").str(actual.as_str());
            }
            AttestationError::InvalidExpectedRepo => {
                out.str("expected repository must be a valid `<owner>/<repo>` identifier");
            }
            AttestationError::InvalidExpectedCommit => {
                out.str("expected commit must be a 40-character lowercase ASCII hex SHA");
            }
            AttestationError::InvalidExpectedTarget => {
                out.str("expected target triple must be a non-empty ASCII target triple");
            }
            AttestationError::UntrustedOidcIssuer { ref actual } => {
                out.str("untrusted OIDC issuer `")
                    .str(actual.as_str())
                    .str("` (expected `")
                    .str(GITHUB_OIDC_ISSUER)
                    .str("`)");
            }
            AttestationError::InvalidPredicateType { ref actual } => {
                out.str("invalid SLSA predicate type `")
                    .str(actual.as_str())
                    .str("` (expected `")
                    .str(SLSA_PROVENANCE_PREDICATE_V1)
                    .str("`)");
            }
            AttestationError::RepoMismatch { ref expected, ref actual } => {
                out.str("repository mismatch: expected `")
                    .str(expected.as_str())
                    .str("`, attested/manifest carried `")
                    .str(actual.as_str())
                    .str("`");
            }
            AttestationError::CommitMismatch { ref expected, ref actual } => {
                out.str("commit SHA mismatch: expected `")
                    .str(expected.as_str())
                    .str("`, attested/manifest carried `")
                    .str(actual.as_str())
                    .str("`");
            }
            AttestationError::TargetMismatch { ref expected, ref actual } => {
                out.str("target triple mismatch: expected `")
                    .str(expected.as_str())
                    .str("`, attested/manifest carried `")
                    .str(actual.as_str())
                    .str("`");
            }
            AttestationError::InvalidGitHubWorkflowRef { ref actual } => {
                out.str("invalid GitHub Actions workflow_ref `")
                    .str(actual.as_str())
                    .str("` (must match `<owner>/<repo>/.github/workflows/<file>.yml|yaml@refs/...`)");
            }
            AttestationError::WorkflowRefMismatch => {
                out.str("workflow_ref is empty or differs between manifest and OIDC SLSA attestation");
            }
            AttestationError::OversizedPayload { actual, max } => {
                out.str("attested payload is ")
                    .int(actual)
                    .str(" bytes, past the limit of ")
                    .int(max);
            }
            AttestationError::MinimalBundle(ref err) => {
                err.show(out);
            }
            AttestationError::Blake3DigestMismatch { expected, actual } => {
                out.str("BLAKE3 payload digest mismatch: expected ")
                    .str(expected.hex().as_str())
                    .str(", got ")
                    .str(actual.hex().as_str());
            }
            AttestationError::Sha256DigestMismatch { expected, actual } => {
                out.str("SHA-256 subject digest mismatch: expected ")
                    .str(digest::hex_inline::<64>(&expected).as_str())
                    .str(", got ")
                    .str(digest::hex_inline::<64>(&actual).as_str());
            }
            AttestationError::PredicateDigestMismatch { expected, actual } => {
                out.str("SLSA predicate digest mismatch: expected ")
                    .str(digest::hex_inline::<64>(&expected).as_str())
                    .str(", got ")
                    .str(digest::hex_inline::<64>(&actual).as_str());
            }
        }
    }
}

impl blaze_text::DebugForm for AttestationError {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Rule-74 proof type certifying that a prebuilt artifact passed OIDC SLSA provenance checks,
/// repository/commit/target binding, [`MinimalBundleGuard`], and exact cryptographic payload
/// digests before any byte may be mapped or executed.
///
/// All fields are private so ONLY [`verify_attested_artifact`] can produce a value of this type.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPrebuiltArtifact {
    repo: FixedString<160>,
    commit_sha: FixedString<40>,
    workflow_ref: FixedString<256>,
    target_triple: FixedString<96>,
    package: FixedString<96>,
    bin: FixedString<96>,
    artifact_kind: ArtifactKind,
    bundle_blake3: Blake3,
    bundle_sha256: [u8; 32],
    slsa_predicate_digest: [u8; 32],
    payload_len: u64,
    bundle_proof: MinimalBundleProof,
}

impl VerifiedPrebuiltArtifact {
    #[inline]
    pub fn repo(&self) -> &str {
        self.repo.as_str()
    }

    #[inline]
    pub fn commit_sha(&self) -> &str {
        self.commit_sha.as_str()
    }

    #[inline]
    pub fn workflow_ref(&self) -> &str {
        self.workflow_ref.as_str()
    }

    #[inline]
    pub fn target_triple(&self) -> &str {
        self.target_triple.as_str()
    }

    #[inline]
    pub fn package(&self) -> &str {
        self.package.as_str()
    }

    #[inline]
    pub fn bin(&self) -> &str {
        self.bin.as_str()
    }

    #[inline]
    pub const fn artifact_kind(&self) -> ArtifactKind {
        self.artifact_kind
    }

    #[inline]
    pub const fn bundle_blake3(&self) -> Blake3 {
        self.bundle_blake3
    }

    #[inline]
    pub const fn bundle_sha256(&self) -> [u8; 32] {
        self.bundle_sha256
    }

    #[inline]
    pub const fn slsa_predicate_digest(&self) -> [u8; 32] {
        self.slsa_predicate_digest
    }

    #[inline]
    pub const fn payload_len(&self) -> u64 {
        self.payload_len
    }

    #[inline]
    pub const fn bundle_proof(&self) -> MinimalBundleProof {
        self.bundle_proof
    }
}

/// Verifies an [`AttestedBuildManifest`], [`OidcSlsaAttestation`], and raw `payload_bytes` against
/// `(expected_repo, expected_commit, expected_target)` and returns the Rule-74 proof
/// [`VerifiedPrebuiltArtifact`].
///
/// Any mismatch, untrusted OIDC issuer, minimal-bundle violation, or 1-bit payload flip returns a
/// loud typed [`AttestationError`].
pub fn verify_attested_artifact(
    manifest: &AttestedBuildManifest,
    attestation: &OidcSlsaAttestation,
    payload_bytes: &[u8],
    expected_repo: &str,
    expected_commit: &str,
    expected_target: &str,
) -> Result<VerifiedPrebuiltArtifact, AttestationError> {
    verify_attested_artifact_inner(
        manifest,
        attestation,
        payload_bytes,
        expected_repo,
        expected_commit,
        expected_target,
        AttestationPlant::None,
    )
}

fn verify_attested_artifact_inner(
    manifest: &AttestedBuildManifest,
    attestation: &OidcSlsaAttestation,
    payload_bytes: &[u8],
    expected_repo: &str,
    expected_commit: &str,
    expected_target: &str,
    plant: AttestationPlant,
) -> Result<VerifiedPrebuiltArtifact, AttestationError> {
    if !is_safe_bin_name(manifest.package.as_str()) {
        return Err(AttestationError::InvalidPackage);
    }
    if !is_valid_repo_ident(expected_repo) {
        return Err(AttestationError::InvalidExpectedRepo);
    }
    if !is_valid_commit_sha(expected_commit) {
        return Err(AttestationError::InvalidExpectedCommit);
    }
    if !is_safe_target_triple(expected_target) {
        return Err(AttestationError::InvalidExpectedTarget);
    }

    if plant != AttestationPlant::SkipOidcIssuerCheck
        && attestation.oidc_issuer.as_str() != GITHUB_OIDC_ISSUER
    {
        return Err(AttestationError::UntrustedOidcIssuer { actual: attestation.oidc_issuer });
    }

    if attestation.predicate_type.as_str() != SLSA_PROVENANCE_PREDICATE_V1 {
        return Err(AttestationError::InvalidPredicateType { actual: attestation.predicate_type });
    }

    if attestation.repo.as_str() != expected_repo {
        return Err(AttestationError::RepoMismatch {
            expected: fixed_truncate::<160>(expected_repo),
            actual: attestation.repo,
        });
    }
    if manifest.repo.as_str() != expected_repo {
        return Err(AttestationError::RepoMismatch {
            expected: fixed_truncate::<160>(expected_repo),
            actual: manifest.repo,
        });
    }

    if attestation.commit_sha.as_str() != expected_commit {
        return Err(AttestationError::CommitMismatch {
            expected: fixed_truncate::<40>(expected_commit),
            actual: attestation.commit_sha,
        });
    }
    if manifest.commit_sha.as_str() != expected_commit {
        return Err(AttestationError::CommitMismatch {
            expected: fixed_truncate::<40>(expected_commit),
            actual: manifest.commit_sha,
        });
    }

    if attestation.target_triple.as_str() != expected_target {
        return Err(AttestationError::TargetMismatch {
            expected: fixed_truncate::<96>(expected_target),
            actual: attestation.target_triple,
        });
    }
    if manifest.target_triple.as_str() != expected_target {
        return Err(AttestationError::TargetMismatch {
            expected: fixed_truncate::<96>(expected_target),
            actual: manifest.target_triple,
        });
    }

    if manifest.workflow_ref.is_empty()
        || attestation.workflow_ref.is_empty()
        || manifest.workflow_ref.as_str() != attestation.workflow_ref.as_str()
    {
        return Err(AttestationError::WorkflowRefMismatch);
    }

    if plant != AttestationPlant::SkipWorkflowRefCheck
        && !is_valid_github_actions_workflow_ref(attestation.workflow_ref.as_str(), expected_repo)
    {
        return Err(AttestationError::InvalidGitHubWorkflowRef { actual: attestation.workflow_ref });
    }

    let payload_len = u64::try_from(payload_bytes.len()).unwrap_or(u64::MAX);
    if payload_len > MAX_BUNDLE_BYTES {
        return Err(AttestationError::OversizedPayload {
            actual: payload_len,
            max: MAX_BUNDLE_BYTES,
        });
    }

    let bundle_proof = if plant == AttestationPlant::SkipMinimalBundleGuard {
        MinimalBundleProof {
            entry_count: manifest.entries().len(),
            total_bytes: payload_len,
            payload_count: 1,
            has_pgo_profile: false,
        }
    } else {
        MinimalBundleGuard::verify_entries(
            manifest.artifact_kind,
            manifest.bin.as_str(),
            manifest.entries(),
            MAX_BUNDLE_BYTES,
        )
        .map_err(AttestationError::MinimalBundle)?
    };

    let hashed = Hashed::of(Algo::Sha256, payload_bytes);
    let actual_blake3 = hashed.blake3;
    let mut actual_sha256 = [0u8; 32];
    if hashed.digest.bytes().len() == 32 {
        actual_sha256.copy_from_slice(hashed.digest.bytes());
    }

    if plant != AttestationPlant::SkipPayloadDigestCheck {
        if !ct_eq_32(&actual_blake3.0, &manifest.bundle_blake3.0) {
            return Err(AttestationError::Blake3DigestMismatch {
                expected: manifest.bundle_blake3,
                actual: actual_blake3,
            });
        }
        if !ct_eq_32(&actual_blake3.0, &attestation.subject_blake3.0) {
            return Err(AttestationError::Blake3DigestMismatch {
                expected: attestation.subject_blake3,
                actual: actual_blake3,
            });
        }
        if !ct_eq_32(&actual_sha256, &attestation.subject_sha256) {
            return Err(AttestationError::Sha256DigestMismatch {
                expected: attestation.subject_sha256,
                actual: actual_sha256,
            });
        }
    }

    let digest_for_predicate = if plant == AttestationPlant::SkipPayloadDigestCheck {
        manifest.bundle_blake3
    } else {
        actual_blake3
    };
    let expected_predicate = compute_slsa_predicate_digest(
        expected_repo,
        expected_commit,
        manifest.workflow_ref.as_str(),
        expected_target,
        manifest.artifact_kind,
        &digest_for_predicate,
    );
    if !ct_eq_32(&manifest.slsa_predicate_digest, &expected_predicate) {
        return Err(AttestationError::PredicateDigestMismatch {
            expected: expected_predicate,
            actual: manifest.slsa_predicate_digest,
        });
    }
    if !ct_eq_32(&attestation.slsa_predicate_digest, &expected_predicate) {
        return Err(AttestationError::PredicateDigestMismatch {
            expected: expected_predicate,
            actual: attestation.slsa_predicate_digest,
        });
    }

    Ok(VerifiedPrebuiltArtifact {
        repo: manifest.repo,
        commit_sha: manifest.commit_sha,
        workflow_ref: manifest.workflow_ref,
        target_triple: manifest.target_triple,
        package: manifest.package,
        bin: manifest.bin,
        artifact_kind: manifest.artifact_kind,
        bundle_blake3: actual_blake3,
        bundle_sha256: actual_sha256,
        slsa_predicate_digest: expected_predicate,
        payload_len,
        bundle_proof,
    })
}

/// Explicit policy controlling prebuilt artifact resolution in `blaze run`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PrebuiltPolicy {
    /// Probe `LocalCas -> IxEdgeR2 -> GitHubRelease`; run immediately with zero warning if a valid
    /// GitHub Actions attested prebuilt is found. If only unattested assets exist or no attested
    /// GitHub Actions release is found, record [`UnattestedWarning`] and
    /// compile cleanly from source via Blaze JIT. Any tampered/forged attestation fails loudly
    /// with [`PrebuiltResolveError::SecurityRefusal`].
    PreferPrebuilt,
    /// Probe `LocalCas -> IxEdgeR2 -> GitHubRelease`; fail loudly with
    /// [`PrebuiltResolveError::UnattestedRefusal`] if no GitHub Actions attested prebuilt artifact
    /// is found (`--require-attested`, never compiles locally).
    RequireAttestedPrebuilt,
    /// Skip all prebuilt probes and rebuild cleanly from source via Blaze JIT without warning
    /// (`--from-source`).
    FromSource,
}

impl Show for PrebuiltPolicy {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PrebuiltPolicy::PreferPrebuilt => {
                out.str("PreferPrebuilt");
            }
            PrebuiltPolicy::RequireAttestedPrebuilt => {
                out.str("RequireAttestedPrebuilt");
            }
            PrebuiltPolicy::FromSource => {
                out.str("FromSource");
            }
        }
    }
}

blaze_text::debug_variants!(PrebuiltPolicy {
    PreferPrebuilt,
    RequireAttestedPrebuilt,
    FromSource,
});

/// Ordered lookup sources for [`PrebuiltRunResolver`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PrebuiltSource {
    LocalCas,
    IxEdgeR2,
    GitHubRelease,
}

impl PrebuiltSource {
    pub const fn as_str(self) -> &'static str {
        match self {
            PrebuiltSource::LocalCas => "local-cas",
            PrebuiltSource::IxEdgeR2 => "ix-edge-r2",
            PrebuiltSource::GitHubRelease => "github-release",
        }
    }

    const fn next(self) -> Option<PrebuiltSource> {
        match self {
            PrebuiltSource::LocalCas => Some(PrebuiltSource::IxEdgeR2),
            PrebuiltSource::IxEdgeR2 => Some(PrebuiltSource::GitHubRelease),
            PrebuiltSource::GitHubRelease => None,
        }
    }
}

impl Show for PrebuiltSource {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.as_str());
    }
}

impl blaze_text::DebugForm for PrebuiltSource {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Target coordinates requested by `blaze run` when probing for a prebuilt artifact.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PrebuiltTargetSpec {
    // Probe names can be repository aliases. Only explicit selectors constrain the result.
    require_package: bool,
    require_bin: bool,
    pub repo: FixedString<160>,
    pub commit_sha: FixedString<40>,
    pub target_triple: FixedString<96>,
    pub package: FixedString<96>,
    pub bin: FixedString<96>,
    pub ix_registry_url: FixedString<160>,
}

/// Named arguments for constructing a [`PrebuiltTargetSpec`].
#[derive(Clone, Copy)]
pub struct PrebuiltTargetInput<'a> {
    pub repo: &'a str,
    pub commit_sha: &'a str,
    pub target_triple: &'a str,
    pub package: &'a str,
    pub bin: &'a str,
    pub ix_registry_url: &'a str,
}

impl PrebuiltTargetSpec {
    /// Builds a validated [`PrebuiltTargetSpec`].
    pub fn try_new(input: PrebuiltTargetInput<'_>) -> Result<PrebuiltTargetSpec, ManifestBuildError> {
        let spec = PrebuiltTargetSpec {
            require_package: true,
            require_bin: true,
            repo: copy_fixed::<160>(input.repo, ManifestField::Repo)?,
            commit_sha: copy_fixed::<40>(input.commit_sha, ManifestField::CommitSha)?,
            target_triple: copy_fixed::<96>(input.target_triple, ManifestField::TargetTriple)?,
            package: copy_fixed::<96>(input.package, ManifestField::Package)?,
            bin: copy_fixed::<96>(input.bin, ManifestField::Bin)?,
            ix_registry_url: copy_fixed::<160>(input.ix_registry_url, ManifestField::RegistryUrl)?,
        };
        for (field, valid) in [
            (ManifestField::Repo, is_valid_repo_ident(input.repo)),
            (ManifestField::CommitSha, is_valid_commit_sha(input.commit_sha)),
            (ManifestField::TargetTriple, is_safe_target_triple(input.target_triple)),
            (ManifestField::Package, is_safe_bin_name(input.package)),
            (ManifestField::Bin, is_safe_bin_name(input.bin)),
        ] {
            if !valid {
                return Err(ManifestBuildError::InvalidCoordinate { field });
            }
        }
        // Bound the full URL including separators before any fixed-buffer writes.
        let suffix_len = "/v1/artifacts/".len() + 3 + "/bundle.tar.gz".len()
            + input.repo.len() + input.commit_sha.len() + input.target_triple.len() + input.bin.len();
        let base_len = input.ix_registry_url.trim_end_matches('/').len();
        if base_len + suffix_len > 512 {
            return Err(ManifestBuildError::FieldTooLong {
                field: ManifestField::RegistryUrl, len: base_len, max: 512 - suffix_len,
            });
        }
        Ok(spec)
    }

    /// For an omitted selector, the registry's default manifest supplies the actual name.
    pub fn for_run(mut self, package_requested: bool, bin_requested: bool) -> Self {
        self.require_package = package_requested;
        self.require_bin = bin_requested;
        self
    }

    fn check_selection(&self, artifact: VerifiedPrebuiltArtifact) -> Result<VerifiedPrebuiltArtifact, AttestationError> {
        if self.require_package && self.package != artifact.package {
            return Err(AttestationError::PackageMismatch { expected: self.package, actual: artifact.package });
        }
        if self.require_bin && self.bin != artifact.bin {
            return Err(AttestationError::BinaryMismatch { expected: self.bin, actual: artifact.bin });
        }
        Ok(artifact)
    }

    /// Bind both selectors and the release endpoint, which can differ at the same registry.
    pub fn local_cas_key(&self, release_origin: Option<&str>) -> Blake3 {
        let mut h = blaze_ids::b3::Hasher::new();
        h.update(PREBUILT_CAS_DOMAIN);
        h.update(&[u8::from(self.require_package), u8::from(self.require_bin)]);
        h.update(&[u8::from(release_origin.is_some())]);
        if let Some(origin) = release_origin {
            feed_len_prefixed(&mut h, origin.as_bytes());
        }
        feed_len_prefixed(&mut h, self.ix_registry_url.as_str().as_bytes());
        feed_len_prefixed(&mut h, self.repo.as_str().as_bytes());
        feed_len_prefixed(&mut h, self.commit_sha.as_str().as_bytes());
        feed_len_prefixed(&mut h, self.target_triple.as_str().as_bytes());
        feed_len_prefixed(&mut h, self.package.as_str().as_bytes());
        feed_len_prefixed(&mut h, self.bin.as_str().as_bytes());
        Blake3(h.finalize())
    }

    /// Builds the `pkg.ix.dev` R2 edge artifact URL for this target.
    pub fn ix_edge_bundle_url(&self) -> FixedString<512> {
        let base = self.ix_registry_url.as_str().trim_end_matches('/');
        let mut out = FixedString::<512>::new();
        push_trunc(&mut out, base);
        push_trunc(&mut out, "/v1/artifacts/");
        push_trunc(&mut out, self.repo.as_str());
        push_trunc(&mut out, "/");
        push_trunc(&mut out, self.commit_sha.as_str());
        push_trunc(&mut out, "/");
        push_trunc(&mut out, self.target_triple.as_str());
        push_trunc(&mut out, "/");
        push_trunc(&mut out, self.bin.as_str());
        push_trunc(&mut out, "/bundle.tar.gz");
        out
    }

    /// Builds the commit-pinned GitHub Release asset URL for this target.
    pub fn github_release_bundle_url(&self) -> FixedString<512> {
        let short_sha = self.commit_sha.as_str().get(..12).unwrap_or(self.commit_sha.as_str());
        let mut out = FixedString::<512>::new();
        push_trunc(&mut out, "https://github.com/");
        push_trunc(&mut out, self.repo.as_str());
        push_trunc(&mut out, "/releases/download/");
        push_trunc(&mut out, self.commit_sha.as_str());
        push_trunc(&mut out, "/");
        push_trunc(&mut out, self.bin.as_str());
        push_trunc(&mut out, "-");
        push_trunc(&mut out, self.target_triple.as_str());
        push_trunc(&mut out, "-");
        push_trunc(&mut out, short_sha);
        push_trunc(&mut out, ".tar.gz");
        out
    }
}

/// Non-404 transport failure returned by a probe driver.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ProbeTransportError {
    Io,
    Tls,
    Timeout,
    HttpStatus(u16),
}

impl Show for ProbeTransportError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            ProbeTransportError::Io => out.str("IO error"),
            ProbeTransportError::Tls => out.str("TLS handshake/certificate error"),
            ProbeTransportError::Timeout => out.str("request deadline exceeded"),
            ProbeTransportError::HttpStatus(code) => out.str("HTTP status ").int(code),
        };
    }
}

/// Why a prebuilt artifact was refused as unattested (never executed by `blaze run`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnattestedReason {
    /// A release asset or cached artifact existed without a GitHub OIDC SLSA v1 attestation bundle.
    MissingAttestationBundle,
    /// The artifact's provenance was not issued by GitHub Actions OIDC.
    NotFromGitHubActions,
    /// The artifact's workflow reference was not a valid `.github/workflows/<file>.yml|yaml@refs/...`.
    InvalidWorkflowRef,
    /// The release asset was uploaded manually outside a GitHub Actions workflow.
    ManualReleaseUpload,
    /// Neither the edge registry nor GitHub Releases had an attested GitHub Actions prebuilt for
    /// this commit and target.
    NoAttestedReleaseFound,
}

impl UnattestedReason {
    pub const fn summary(self) -> &'static str {
        match self {
            UnattestedReason::MissingAttestationBundle => {
                "prebuilt artifact has no GitHub OIDC SLSA v1 attestation bundle"
            }
            UnattestedReason::NotFromGitHubActions => {
                "prebuilt artifact provenance was not issued by GitHub Actions OIDC"
            }
            UnattestedReason::InvalidWorkflowRef => {
                "prebuilt artifact workflow_ref is not under `.github/workflows/`"
            }
            UnattestedReason::ManualReleaseUpload => {
                "release asset was uploaded manually rather than attested by GitHub Actions"
            }
            UnattestedReason::NoAttestedReleaseFound => {
                "no GitHub Actions attested prebuilt release was found for this commit and target"
            }
        }
    }
}

impl Show for UnattestedReason {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.summary());
    }
}

impl blaze_text::DebugForm for UnattestedReason {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Why the resolver skipped a prebuilt. The CLI reports a missing attestation only
/// when the caller explicitly requires one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnattestedWarning {
    pub source: PrebuiltSource,
    pub reason: UnattestedReason,
    pub package: FixedString<96>,
    pub bin: FixedString<96>,
    pub target: FixedString<96>,
}

impl UnattestedWarning {
    pub fn from_spec(
        spec: &PrebuiltTargetSpec,
        source: PrebuiltSource,
        reason: UnattestedReason,
    ) -> UnattestedWarning {
        UnattestedWarning {
            source,
            reason,
            package: spec.package,
            bin: spec.bin,
            target: spec.target_triple,
        }
    }
}

/// One line for logs and error chains: `<source>: <reason> (package `p`, bin `b`, target `t`)`.
impl Show for UnattestedWarning {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.show(&self.source)
            .str(": ")
            .show(&self.reason)
            .str(" (package `")
            .str(self.package.as_str())
            .str("`, bin `")
            .str(self.bin.as_str())
            .str("`, target `")
            .str(self.target.as_str())
            .str("`)");
    }
}

impl blaze_text::DebugForm for UnattestedWarning {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Answer delivered by the thin driver to [`PrebuiltRunResolver::on_fetch_outcome`].
#[derive(Clone, Copy)]
pub enum FetchOutcome<'a> {
    /// The probed source returned an attested bundle + manifest + OIDC SLSA v1 attestation.
    Attested {
        manifest: &'a AttestedBuildManifest,
        attestation: &'a OidcSlsaAttestation,
        payload_bytes: &'a [u8],
    },
    /// The probed source held an unattested or non-GitHub-Actions prebuilt artifact (never run).
    Unattested { reason: UnattestedReason },
    /// Clean cache miss / HTTP 404 from this source.
    NotFound,
    /// Non-404 transport error (timeout, TLS, HTTP 5xx, local IO error) — refused loudly.
    TransportError(ProbeTransportError),
}

/// Why [`PrebuiltRunResolver`] selected [`PrebuiltStep::UseLocalJitCompile`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LocalCompileReason {
    /// Caller explicitly requested `--from-source` (no warning emitted).
    PolicyFromSource,
    /// One or more sources held an unattested prebuilt artifact that `blaze run` refused to run.
    UnattestedPrebuiltRefused,
    /// All sources returned `NotFound` (no GitHub Actions attested release found).
    AllSourcesNotFound,
}

impl Show for LocalCompileReason {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            LocalCompileReason::PolicyFromSource => {
                out.str("policy set to FromSource (--from-source)");
            }
            LocalCompileReason::UnattestedPrebuiltRefused => {
                out.str("unattested prebuilt artifact refused; building safely from source");
            }
            LocalCompileReason::AllSourcesNotFound => {
                out.str("no attested GitHub Actions prebuilt found across LocalCas, IxEdgeR2, and GitHubRelease");
            }
        }
    }
}

/// Loud terminal failure from [`PrebuiltRunResolver`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PrebuiltResolveError {
    /// Tampered, forged, mismatched, or non-minimal artifact refused BEFORE execution.
    /// NEVER falls through to the next source and NEVER falls back to local compile (rule 3).
    SecurityRefusal { source: PrebuiltSource, error: AttestationError },
    /// `PrebuiltPolicy::RequireAttestedPrebuilt` (`--require-attested`) was set and no GitHub
    /// Actions attested prebuilt was available.
    UnattestedRefusal(UnattestedWarning),
    /// A source returned a non-404 transport/IO error (refused loudly, rule 3).
    TransportFailure { source: PrebuiltSource, error: ProbeTransportError },
    /// Driver delivered a fetch outcome for a source other than the currently awaited one, or
    /// after the resolver already reached a terminal state.
    ProtocolViolation,
}

impl Show for PrebuiltResolveError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PrebuiltResolveError::SecurityRefusal { source, ref error } => {
                out.str("SECURITY REFUSAL from ")
                    .show(&source)
                    .str(" (refusing local fallback): ")
                    .show(error);
            }
            PrebuiltResolveError::UnattestedRefusal(ref warning) => {
                out.str("no attested prebuilt, and --require-attested refuses to build from source: ")
                    .show(warning);
            }
            PrebuiltResolveError::TransportFailure { source, error } => {
                out.str("prebuilt probe failed on ")
                    .show(&source)
                    .str(": ")
                    .show(&error);
            }
            PrebuiltResolveError::ProtocolViolation => {
                out.str("resolver protocol violation: unexpected fetch outcome for state");
            }
        }
    }
}

impl blaze_text::DebugForm for PrebuiltResolveError {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Current decision / next effect of [`PrebuiltRunResolver`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PrebuiltStep {
    /// Driver must probe `source` and deliver [`FetchOutcome`] via `on_fetch_outcome`.
    NeedProbe(PrebuiltSource),
    /// Verified GitHub Actions attested prebuilt artifact ready for execution (Rule-74 proof).
    ReadyPrebuilt { source: PrebuiltSource, artifact: VerifiedPrebuiltArtifact },
    /// Compile safely from source via Blaze JIT, carrying an optional [`UnattestedWarning`] with
    /// GitHub Actions setup instructions (`None` when `--from-source` was requested explicitly).
    UseLocalJitCompile { reason: LocalCompileReason, warning: Option<UnattestedWarning> },
    /// Loud terminal refusal.
    Failed(PrebuiltResolveError),
}

impl Show for PrebuiltStep {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PrebuiltStep::NeedProbe(src) => {
                out.str("NeedProbe(").show(&src).str(")");
            }
            PrebuiltStep::ReadyPrebuilt { source, ref artifact } => {
                out.str("ReadyPrebuilt(")
                    .show(&source)
                    .str(", ")
                    .str(artifact.repo())
                    .str("@")
                    .str(artifact.commit_sha())
                    .str(")");
            }
            PrebuiltStep::UseLocalJitCompile { reason, warning: _ } => {
                out.str("UseLocalJitCompile(").show(&reason).str(")");
            }
            PrebuiltStep::Failed(ref err) => {
                out.str("Failed(").show(err).str(")");
            }
        }
    }
}

/// Sans-IO deterministic prebuilt artifact resolver for `blaze run`.
///
/// Lookup order: `LocalCas -> IxEdgeR2 -> GitHubRelease -> LocalJitCompile`.
#[derive(Clone, Copy)]
pub struct PrebuiltRunResolver {
    spec: PrebuiltTargetSpec,
    policy: PrebuiltPolicy,
    state: PrebuiltStep,
    unattested_warning: Option<UnattestedWarning>,
    plant: AttestationPlant,
}

impl PrebuiltRunResolver {
    /// Starts a new resolver for `spec` under `policy`.
    pub fn new(spec: PrebuiltTargetSpec, policy: PrebuiltPolicy) -> PrebuiltRunResolver {
        PrebuiltRunResolver::with_plant(spec, policy, AttestationPlant::None)
    }

    fn with_plant(
        spec: PrebuiltTargetSpec,
        policy: PrebuiltPolicy,
        plant: AttestationPlant,
    ) -> PrebuiltRunResolver {
        let initial = match policy {
            PrebuiltPolicy::FromSource => PrebuiltStep::UseLocalJitCompile {
                reason: LocalCompileReason::PolicyFromSource,
                warning: None,
            },
            PrebuiltPolicy::PreferPrebuilt | PrebuiltPolicy::RequireAttestedPrebuilt => {
                PrebuiltStep::NeedProbe(PrebuiltSource::LocalCas)
            }
        };
        PrebuiltRunResolver { spec, policy, state: initial, unattested_warning: None, plant }
    }

    /// Returns the target specification this resolver is probing.
    #[inline]
    pub const fn spec(&self) -> &PrebuiltTargetSpec {
        &self.spec
    }

    /// Returns the active [`PrebuiltPolicy`].
    #[inline]
    pub const fn policy(&self) -> PrebuiltPolicy {
        self.policy
    }

    /// Returns the current step (next probe to issue, or terminal decision).
    #[inline]
    pub const fn step(&self) -> PrebuiltStep {
        self.state
    }

    /// Feeds the driver's [`FetchOutcome`] for `source` and advances the state machine.
    pub fn on_fetch_outcome(
        &mut self,
        source: PrebuiltSource,
        outcome: FetchOutcome<'_>,
    ) -> PrebuiltStep {
        let PrebuiltStep::NeedProbe(expected_source) = self.state else {
            self.state = PrebuiltStep::Failed(PrebuiltResolveError::ProtocolViolation);
            return self.state;
        };
        if source != expected_source {
            self.state = PrebuiltStep::Failed(PrebuiltResolveError::ProtocolViolation);
            return self.state;
        }

        self.state = match outcome {
            FetchOutcome::Attested { manifest, attestation, payload_bytes } => {
                match verify_attested_artifact_inner(
                    manifest,
                    attestation,
                    payload_bytes,
                    self.spec.repo.as_str(),
                    self.spec.commit_sha.as_str(),
                    self.spec.target_triple.as_str(),
                    self.plant,
                ).and_then(|artifact| self.spec.check_selection(artifact)) {
                    Ok(artifact) => PrebuiltStep::ReadyPrebuilt { source, artifact },
                    Err(error) => {
                        if self.plant == AttestationPlant::FallbackOnSecurityRefusal
                            && self.policy == PrebuiltPolicy::PreferPrebuilt
                        {
                            // Planted-bug control ONLY: erroneously falls back on security failure.
                            PrebuiltStep::UseLocalJitCompile {
                                reason: LocalCompileReason::AllSourcesNotFound,
                                warning: None,
                            }
                        } else {
                            // Rule 3: NEVER silently fall back to next source or local compile!
                            PrebuiltStep::Failed(PrebuiltResolveError::SecurityRefusal {
                                source,
                                error,
                            })
                        }
                    }
                }
            }
            FetchOutcome::Unattested { reason } => {
                if self.plant == AttestationPlant::AcceptUnattestedPrebuilt {
                    // Planted-bug control ONLY: erroneously accepts an unattested prebuilt.
                    let fake_artifact = VerifiedPrebuiltArtifact {
                        repo: self.spec.repo,
                        commit_sha: self.spec.commit_sha,
                        workflow_ref: FixedString::new(),
                        target_triple: self.spec.target_triple,
                        package: self.spec.package,
                        bin: self.spec.bin,
                        artifact_kind: ArtifactKind::StandaloneAot,
                        bundle_blake3: Blake3([0; 32]),
                        bundle_sha256: [0; 32],
                        slsa_predicate_digest: [0; 32],
                        payload_len: 0,
                        bundle_proof: MinimalBundleProof {
                            entry_count: 0,
                            total_bytes: 0,
                            payload_count: 0,
                            has_pgo_profile: false,
                        },
                    };
                    PrebuiltStep::ReadyPrebuilt { source, artifact: fake_artifact }
                } else {
                    let warning = UnattestedWarning::from_spec(&self.spec, source, reason);
                    if self.unattested_warning.is_none() {
                        self.unattested_warning = Some(warning);
                    }
                    self.advance_after_unattested_or_miss(source)
                }
            }
            FetchOutcome::NotFound => self.advance_after_unattested_or_miss(source),
            FetchOutcome::TransportError(error) => {
                PrebuiltStep::Failed(PrebuiltResolveError::TransportFailure { source, error })
            }
        };

        self.state
    }

    fn advance_after_unattested_or_miss(&self, source: PrebuiltSource) -> PrebuiltStep {
        if let Some(next_source) = source.next() {
            return PrebuiltStep::NeedProbe(next_source);
        }
        let (reason, warning) = match self.unattested_warning {
            Some(recorded) => (LocalCompileReason::UnattestedPrebuiltRefused, recorded),
            None => (
                LocalCompileReason::AllSourcesNotFound,
                UnattestedWarning::from_spec(
                    &self.spec,
                    PrebuiltSource::GitHubRelease,
                    UnattestedReason::NoAttestedReleaseFound,
                ),
            ),
        };
        match self.policy {
            PrebuiltPolicy::PreferPrebuilt => {
                PrebuiltStep::UseLocalJitCompile { reason, warning: Some(warning) }
            }
            PrebuiltPolicy::RequireAttestedPrebuilt => {
                PrebuiltStep::Failed(PrebuiltResolveError::UnattestedRefusal(warning))
            }
            PrebuiltPolicy::FromSource => PrebuiltStep::UseLocalJitCompile {
                reason: LocalCompileReason::PolicyFromSource,
                warning: None,
            },
        }
    }
}

fn copy_fixed<const N: usize>(
    text: &str,
    field: ManifestField,
) -> Result<FixedString<N>, ManifestBuildError> {
    let mut out = FixedString::<N>::new();
    if out.try_push_str(text).is_err() {
        return Err(ManifestBuildError::FieldTooLong { field, len: text.len(), max: N });
    }
    Ok(out)
}

fn push_trunc<const N: usize>(out: &mut FixedString<N>, text: &str) {
    match out.try_push_str(text) {
        Ok(()) | Err(Full { value: _, cap: _ }) => {}
    }
}

fn is_safe_bin_name(name: &str) -> bool {
    if name.is_empty() || name.len() > 96 || name.starts_with('.') || name.ends_with('.') || name.contains("..") {
        return false;
    }
    name.bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_' || b == b'.')
}

fn is_safe_target_triple(triple: &str) -> bool {
    if triple.is_empty() || triple.len() > 96 || triple.starts_with('-') || triple.starts_with('.')
        || triple.ends_with('.') || triple.contains("..")
    {
        return false;
    }
    triple
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_' || b == b'.')
}

fn is_valid_commit_sha(commit: &str) -> bool {
    commit.len() == 40 && commit.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_valid_repo_ident(repo: &str) -> bool {
    let Some((owner, name)) = repo.split_once('/') else {
        return false;
    };
    if name.contains('/') {
        return false;
    }
    is_valid_repo_seg(owner) && is_valid_repo_seg(name)
}

/// Returns `true` iff `workflow_ref` strictly matches a GitHub Actions workflow path under
/// `<expected_repo>/.github/workflows/<file>.(yml|yaml)@refs/<ref>`.
pub fn is_valid_github_actions_workflow_ref(workflow_ref: &str, expected_repo: &str) -> bool {
    if !is_valid_repo_ident(expected_repo) {
        return false;
    }
    let Some(after_repo) = workflow_ref.strip_prefix(expected_repo) else {
        return false;
    };
    let Some(after_dir) = after_repo.strip_prefix("/.github/workflows/") else {
        return false;
    };
    let Some((file_name, git_ref)) = after_dir.split_once('@') else {
        return false;
    };
    if file_name.contains('/') || file_name.contains('\\') || file_name.contains("..") {
        return false;
    }
    let stem = if let Some(s) = file_name.strip_suffix(".yml") {
        s
    } else if let Some(s) = file_name.strip_suffix(".yaml") {
        s
    } else {
        return false;
    };
    if stem.is_empty()
        || stem.starts_with('.')
        || !stem
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'_' || b == b'-')
    {
        return false;
    }
    let Some(ref_tail) = git_ref.strip_prefix("refs/") else {
        return false;
    };
    if ref_tail.is_empty()
        || ref_tail.starts_with('/')
        || ref_tail.ends_with('/')
        || ref_tail.contains("//")
        || ref_tail.contains("..")
        || ref_tail.contains('\\')
        || ref_tail.contains("@{")
        || ref_tail.ends_with('.')
        || ref_tail.split('/').any(|part| part.starts_with('.') || part.ends_with(".lock"))
        || ref_tail.bytes().any(|b| b <= 0x20 || b == 0x7F || b"~^:?*[".contains(&b))
    {
        return false;
    }
    true
}

fn is_valid_repo_seg(seg: &str) -> bool {
    if seg.is_empty()
        || seg.len() > 78
        || seg == "."
        || seg == ".."
        || seg.starts_with('.')
        || seg.ends_with('.')
    {
        return false;
    }
    seg.bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'_' || b == b'-')
}

fn is_path_traversal(path: &str) -> bool {
    if path.is_empty()
        || path.starts_with('/')
        || path.ends_with('/')
        || path.contains('\\')
        || path.contains(':')
        || path.contains("//")
        || path.bytes().any(|b| b < 0x20 || b == 0x7F)
    {
        return true;
    }
    for seg in path.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return true;
        }
    }
    false
}

fn is_secret_or_hidden_path(path: &str) -> bool {
    for seg in path.split('/') {
        if seg.starts_with('.') {
            return true;
        }
        if starts_with_ascii_ci(seg, "id_")
            || starts_with_ascii_ci(seg, "credentials")
            || starts_with_ascii_ci(seg, "secret")
            || ends_with_ascii_ci(seg, ".pem")
            || ends_with_ascii_ci(seg, ".key")
            || ends_with_ascii_ci(seg, ".p12")
            || ends_with_ascii_ci(seg, ".pfx")
            || seg.eq_ignore_ascii_case("shadow")
            || seg.eq_ignore_ascii_case("authorized_keys")
        {
            return true;
        }
    }
    false
}

fn ends_with_ascii_ci(text: &str, suffix: &str) -> bool {
    let Some(start) = text.len().checked_sub(suffix.len()) else {
        return false;
    };
    text.get(start..).is_some_and(|tail| tail.eq_ignore_ascii_case(suffix))
}

fn is_exact_bin_path(path: &str, bin_name: &str) -> bool {
    let Some(rest) = path.strip_prefix("bin/") else {
        return false;
    };
    rest == bin_name
}

fn is_valid_record_path(path: &str) -> bool {
    let Some(rest) = path.strip_prefix("records/") else {
        return false;
    };
    let Some(stem) = rest.strip_suffix(".blzrec") else {
        return false;
    };
    if stem.len() < 16 || stem.len() > 64 {
        return false;
    }
    stem.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

#[cfg(test)]
mod tests {
    use blaze_sim::{Broke, Config, Tape};

    use super::*;

    const REPO: &str = "blaze-rs/demo-cli";
    const COMMIT: &str = "0123456789abcdef0123456789abcdef01234567";
    const TARGET: &str = "aarch64-apple-darwin";
    const WORKFLOW_REF: &str = "blaze-rs/demo-cli/.github/workflows/release.yaml@refs/tags/v0.1.0";
    const BLAZE_VER: &str = "blaze 0.1-dev";

    fn oracle(msg: &str) -> Broke {
        Broke::Oracle(msg.into())
    }

    fn must_ok<T, E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(_) => panic!("{msg}"),
        }
    }

    fn must_err<T, E>(res: Result<T, E>, msg: &str) -> E {
        match res {
            Ok(_) => panic!("{msg}"),
            Err(e) => e,
        }
    }

    fn entry(path: &str, kind: EntryKind, size_bytes: u64) -> MinimalEntry {
        must_ok(
            MinimalEntry::try_new(path, kind, size_bytes, Blake3::of(path.as_bytes())),
            "valid test entry path",
        )
    }

    fn make_valid_bundle(
        repo: &str,
        commit: &str,
        target: &str,
        bin: &str,
        kind: ArtifactKind,
        payload: &[u8],
    ) -> (AttestedBuildManifest, OidcSlsaAttestation) {
        let hashed = Hashed::of(Algo::Sha256, payload);
        let mut sha256 = [0u8; 32];
        sha256.copy_from_slice(hashed.digest.bytes());
        let bundle_blake3 = hashed.blake3;
        let slsa_predicate_digest =
            compute_slsa_predicate_digest(repo, commit, WORKFLOW_REF, target, kind, &bundle_blake3);

        let primary = match kind {
            ArtifactKind::StandaloneAot => {
                let mut p = FixedString::<MAX_ENTRY_PATH_BYTES>::new();
                push_trunc(&mut p, "bin/");
                push_trunc(&mut p, bin);
                entry(p.as_str(), EntryKind::Executable, u64::try_from(payload.len()).unwrap_or(1))
            }
            ArtifactKind::SignedJitRecords => {
                let mut p = FixedString::<MAX_ENTRY_PATH_BYTES>::new();
                push_trunc(&mut p, "records/");
                push_trunc(&mut p, bundle_blake3.hex().as_str());
                push_trunc(&mut p, ".blzrec");
                entry(p.as_str(), EntryKind::RegularFile, u64::try_from(payload.len()).unwrap_or(1))
            }
        };
        let entries = [
            primary,
            entry("manifest.json", EntryKind::RegularFile, 256),
            entry("SHA256SUMS", EntryKind::RegularFile, 128),
        ];
        let manifest = must_ok(
            AttestedBuildManifest::try_new(
                AttestedManifestInput {
                    repo,
                    commit_sha: commit,
                    workflow_ref: WORKFLOW_REF,
                    target_triple: target,
                    blaze_version: BLAZE_VER,
                    package: bin,
                    bin,
                    artifact_kind: kind,
                    bundle_blake3,
                    slsa_predicate_digest,
                },
                &entries,
            ),
            "valid manifest",
        );

        let attestation = must_ok(
            OidcSlsaAttestation::try_new(OidcSlsaInput {
                oidc_issuer: GITHUB_OIDC_ISSUER,
                predicate_type: SLSA_PROVENANCE_PREDICATE_V1,
                repo,
                commit_sha: commit,
                workflow_ref: WORKFLOW_REF,
                target_triple: target,
                subject_sha256: sha256,
                subject_blake3: bundle_blake3,
                slsa_predicate_digest,
            }),
            "valid attestation",
        );

        (manifest, attestation)
    }

    fn make_spec() -> PrebuiltTargetSpec {
        must_ok(
            PrebuiltTargetSpec::try_new(PrebuiltTargetInput {
                repo: REPO,
                commit_sha: COMMIT,
                target_triple: TARGET,
                package: "demo",
                bin: "demo",
                ix_registry_url: IX_REGISTRY_DEFAULT_URL,
            }),
            "valid target spec",
        )
    }

    #[test]
    fn attested_minimal_bundle_guard_accepts_aot_and_jit_records_and_rejects_bad_entries() {
        let aot_entries = [
            entry("bin/demo", EntryKind::Executable, 4096),
            entry("manifest.json", EntryKind::RegularFile, 256),
            entry("SHA256SUMS", EntryKind::RegularFile, 128),
        ];
        let aot_proof = must_ok(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::StandaloneAot,
                "demo",
                &aot_entries,
                MAX_BUNDLE_BYTES,
            ),
            "valid AOT minimal bundle must pass",
        );
        assert!(aot_proof.entry_count() == 3);
        assert!(aot_proof.payload_count() == 1);
        assert!(aot_proof.total_bytes() == 4096 + 256 + 128);
        assert!(!aot_proof.has_pgo_profile());

        let jit_entries = [
            entry(
                "records/0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef.blzrec",
                EntryKind::RegularFile,
                2048,
            ),
            entry(
                "records/fedcba9876543210fedcba9876543210.blzrec",
                EntryKind::RegularFile,
                1024,
            ),
            entry("manifest.json", EntryKind::RegularFile, 256),
            entry("SHA256SUMS", EntryKind::RegularFile, 128),
        ];
        let jit_proof = must_ok(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::SignedJitRecords,
                "demo",
                &jit_entries,
                MAX_BUNDLE_BYTES,
            ),
            "valid JIT-record minimal bundle must pass",
        );
        assert!(jit_proof.payload_count() == 2);

        // Source and stray files must be refused with UnrelatedFile.
        for bad_source in [
            "src/main.rs",
            "bin/demo.rs",
            "Cargo.toml",
            "Cargo.lock",
            "README.md",
            "csrc/helper.c",
            "bin/other-bin",
            "records/not-hex-xyz.blzrec",
        ] {
            let entries = [
                entry("bin/demo", EntryKind::Executable, 1024),
                entry("manifest.json", EntryKind::RegularFile, 128),
                entry("SHA256SUMS", EntryKind::RegularFile, 64),
                entry(bad_source, EntryKind::RegularFile, 32),
            ];
            let err = must_err(
                MinimalBundleGuard::verify_entries(
                    ArtifactKind::StandaloneAot,
                    "demo",
                    &entries,
                    MAX_BUNDLE_BYTES,
                ),
                "source or stray file must be refused",
            );
            assert!(matches!(err, MinimalBundleError::UnrelatedFile { .. }));
        }

        // Hidden and secret files must be refused with SecretPath.
        for bad_secret in [
            ".env",
            ".env.production",
            ".git/config",
            ".ssh/id_ed25519",
            "id_rsa",
            "bin/id_ed25519",
            "keys/signing.pem",
            "keys/private.key",
            "credentials.toml",
            "secrets.json",
            ".hidden",
        ] {
            let entries = [
                entry("bin/demo", EntryKind::Executable, 1024),
                entry("manifest.json", EntryKind::RegularFile, 128),
                entry("SHA256SUMS", EntryKind::RegularFile, 64),
                entry(bad_secret, EntryKind::RegularFile, 32),
            ];
            let err = must_err(
                MinimalBundleGuard::verify_entries(
                    ArtifactKind::StandaloneAot,
                    "demo",
                    &entries,
                    MAX_BUNDLE_BYTES,
                ),
                "secret or hidden path must be refused",
            );
            assert!(matches!(err, MinimalBundleError::SecretPath { .. }));
        }

        // Path traversal must be refused with PathTraversal.
        for bad_path in ["../escape", "/etc/passwd", "bin/../bin/demo", "bin//demo", "bin\\demo"] {
            let entries = [
                entry("bin/demo", EntryKind::Executable, 1024),
                entry("manifest.json", EntryKind::RegularFile, 128),
                entry("SHA256SUMS", EntryKind::RegularFile, 64),
                entry(bad_path, EntryKind::RegularFile, 32),
            ];
            let err = must_err(
                MinimalBundleGuard::verify_entries(
                    ArtifactKind::StandaloneAot,
                    "demo",
                    &entries,
                    MAX_BUNDLE_BYTES,
                ),
                "path traversal must be refused",
            );
            assert!(matches!(err, MinimalBundleError::PathTraversal { .. }));
        }

        // Symlinks must be refused with SymlinkEscape.
        let symlink_entries = [
            entry("bin/demo", EntryKind::Symlink, 32),
            entry("manifest.json", EntryKind::RegularFile, 128),
            entry("SHA256SUMS", EntryKind::RegularFile, 64),
        ];
        assert!(matches!(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::StandaloneAot,
                "demo",
                &symlink_entries,
                MAX_BUNDLE_BYTES,
            ),
            Err(MinimalBundleError::SymlinkEscape { .. })
        ));

        // Oversized bundles (and u64 overflow) must be refused immediately as soon as the running
        // sum crosses `max_bundle_bytes` (1000 + 100 = 1100 > 1024).
        let big_entries = [
            entry("bin/demo", EntryKind::Executable, 1000),
            entry("manifest.json", EntryKind::RegularFile, 100),
            entry("SHA256SUMS", EntryKind::RegularFile, 100),
        ];
        assert!(matches!(
            MinimalBundleGuard::verify_entries(ArtifactKind::StandaloneAot, "demo", &big_entries, 1024),
            Err(MinimalBundleError::OversizedBundle { total_bytes: 1100, max_bytes: 1024 })
        ));

        let overflow_entries = [
            entry("bin/demo", EntryKind::Executable, u64::MAX),
            entry("manifest.json", EntryKind::RegularFile, 1),
            entry("SHA256SUMS", EntryKind::RegularFile, 1),
        ];
        assert!(matches!(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::StandaloneAot,
                "demo",
                &overflow_entries,
                MAX_BUNDLE_BYTES,
            ),
            Err(MinimalBundleError::OversizedBundle { .. })
        ));
    }

    #[test]
    fn attested_minimal_bundle_guard_accepts_optional_profile_blzpgo_and_rejects_strays() {
        // AOT bundle with optional `profile.blzpgo` must be accepted and report has_pgo_profile().
        let aot_with_pgo = [
            entry("bin/demo", EntryKind::Executable, 4096),
            entry(ATTESTED_PGO_PROFILE_PATH, EntryKind::RegularFile, 512),
            entry("manifest.json", EntryKind::RegularFile, 256),
            entry("SHA256SUMS", EntryKind::RegularFile, 128),
        ];
        let aot_proof = must_ok(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::StandaloneAot,
                "demo",
                &aot_with_pgo,
                MAX_BUNDLE_BYTES,
            ),
            "AOT bundle with optional profile.blzpgo must pass",
        );
        assert!(aot_proof.entry_count() == 4);
        assert!(aot_proof.payload_count() == 1);
        assert!(aot_proof.total_bytes() == 4096 + 512 + 256 + 128);
        assert!(aot_proof.has_pgo_profile());

        // SignedJitRecords bundle with optional `profile.blzpgo` must also pass.
        let jit_with_pgo = [
            entry(
                "records/0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef.blzrec",
                EntryKind::RegularFile,
                2048,
            ),
            entry(ATTESTED_PGO_PROFILE_PATH, EntryKind::RegularFile, 768),
            entry("manifest.json", EntryKind::RegularFile, 256),
            entry("SHA256SUMS", EntryKind::RegularFile, 128),
        ];
        let jit_proof = must_ok(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::SignedJitRecords,
                "demo",
                &jit_with_pgo,
                MAX_BUNDLE_BYTES,
            ),
            "JIT-records bundle with optional profile.blzpgo must pass",
        );
        assert!(jit_proof.entry_count() == 4);
        assert!(jit_proof.payload_count() == 1);
        assert!(jit_proof.has_pgo_profile());

        // Full end-to-end attestation verification with optional `profile.blzpgo` passes cleanly.
        let payload = b"blaze-attested-aot-with-blzpgo-v1";
        let (mut manifest, attestation) =
            make_valid_bundle(REPO, COMMIT, TARGET, "demo", ArtifactKind::StandaloneAot, payload);
        manifest.entries[manifest.entry_count] =
            entry(ATTESTED_PGO_PROFILE_PATH, EntryKind::RegularFile, 512);
        manifest.entry_count += 1;
        let verified = must_ok(
            verify_attested_artifact(&manifest, &attestation, payload, REPO, COMMIT, TARGET),
            "attested artifact with optional profile.blzpgo must verify",
        );
        assert!(verified.bundle_proof().has_pgo_profile());

        // `profile.blzpgo` alone without `bin/<bin>` or `records/<hex>.blzrec` must be refused.
        let pgo_only = [
            entry(ATTESTED_PGO_PROFILE_PATH, EntryKind::RegularFile, 512),
            entry("manifest.json", EntryKind::RegularFile, 256),
            entry("SHA256SUMS", EntryKind::RegularFile, 128),
        ];
        assert!(matches!(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::StandaloneAot,
                "demo",
                &pgo_only,
                MAX_BUNDLE_BYTES,
            ),
            Err(MinimalBundleError::MissingRequiredFile { .. })
        ));

        // Executable or symlink `profile.blzpgo` must be refused.
        let exec_pgo = [
            entry("bin/demo", EntryKind::Executable, 4096),
            entry(ATTESTED_PGO_PROFILE_PATH, EntryKind::Executable, 512),
            entry("manifest.json", EntryKind::RegularFile, 256),
            entry("SHA256SUMS", EntryKind::RegularFile, 128),
        ];
        assert!(matches!(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::StandaloneAot,
                "demo",
                &exec_pgo,
                MAX_BUNDLE_BYTES,
            ),
            Err(MinimalBundleError::UnrelatedFile { .. })
        ));

        let sym_pgo = [
            entry("bin/demo", EntryKind::Executable, 4096),
            entry(ATTESTED_PGO_PROFILE_PATH, EntryKind::Symlink, 512),
            entry("manifest.json", EntryKind::RegularFile, 256),
            entry("SHA256SUMS", EntryKind::RegularFile, 128),
        ];
        assert!(matches!(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::StandaloneAot,
                "demo",
                &sym_pgo,
                MAX_BUNDLE_BYTES,
            ),
            Err(MinimalBundleError::SymlinkEscape { .. })
        ));

        // Duplicate or case-colliding `profile.blzpgo` must be refused.
        for dup in ["profile.blzpgo", "Profile.blzpgo"] {
            let dup_entries = [
                entry("bin/demo", EntryKind::Executable, 4096),
                entry(ATTESTED_PGO_PROFILE_PATH, EntryKind::RegularFile, 512),
                entry(dup, EntryKind::RegularFile, 512),
                entry("manifest.json", EntryKind::RegularFile, 256),
                entry("SHA256SUMS", EntryKind::RegularFile, 128),
            ];
            assert!(matches!(
                MinimalBundleGuard::verify_entries(
                    ArtifactKind::StandaloneAot,
                    "demo",
                    &dup_entries,
                    MAX_BUNDLE_BYTES,
                ),
                Err(MinimalBundleError::DuplicatePath { .. })
            ));
        }

        // Unrelated `.pgo`, nested `src/profile.blzpgo`, wrong-case `PROFILE.BLZPGO`, etc. must fail.
        for bad_pgo in [
            "foo.pgo",
            "other.blzpgo",
            "src/profile.blzpgo",
            "bin/profile.blzpgo",
            "records/profile.blzpgo",
            "PROFILE.BLZPGO",
            "profile.blzpgo.bak",
        ] {
            let entries = [
                entry("bin/demo", EntryKind::Executable, 1024),
                entry("manifest.json", EntryKind::RegularFile, 128),
                entry("SHA256SUMS", EntryKind::RegularFile, 64),
                entry(bad_pgo, EntryKind::RegularFile, 64),
            ];
            assert!(matches!(
                MinimalBundleGuard::verify_entries(
                    ArtifactKind::StandaloneAot,
                    "demo",
                    &entries,
                    MAX_BUNDLE_BYTES,
                ),
                Err(MinimalBundleError::UnrelatedFile { .. })
            ));
        }

        // Secrets & traversal remain strictly refused even alongside valid `profile.blzpgo`.
        for bad_secret in [".env", ".profile.blzpgo", ".git/config"] {
            let entries = [
                entry("bin/demo", EntryKind::Executable, 1024),
                entry(ATTESTED_PGO_PROFILE_PATH, EntryKind::RegularFile, 512),
                entry("manifest.json", EntryKind::RegularFile, 128),
                entry("SHA256SUMS", EntryKind::RegularFile, 64),
                entry(bad_secret, EntryKind::RegularFile, 32),
            ];
            assert!(matches!(
                MinimalBundleGuard::verify_entries(
                    ArtifactKind::StandaloneAot,
                    "demo",
                    &entries,
                    MAX_BUNDLE_BYTES,
                ),
                Err(MinimalBundleError::SecretPath { .. })
            ));
        }

        let traversal_pgo = [
            entry("bin/demo", EntryKind::Executable, 1024),
            entry("manifest.json", EntryKind::RegularFile, 128),
            entry("SHA256SUMS", EntryKind::RegularFile, 64),
            entry("../profile.blzpgo", EntryKind::RegularFile, 64),
        ];
        assert!(matches!(
            MinimalBundleGuard::verify_entries(
                ArtifactKind::StandaloneAot,
                "demo",
                &traversal_pgo,
                MAX_BUNDLE_BYTES,
            ),
            Err(MinimalBundleError::PathTraversal { .. })
        ));
    }

    #[test]
    fn attested_verify_accepts_valid_and_rejects_every_mismatch() {
        let payload = b"blaze-minimal-aot-binary-payload-v1";
        let (manifest, attestation) =
            make_valid_bundle(REPO, COMMIT, TARGET, "demo", ArtifactKind::StandaloneAot, payload);

        let verified = must_ok(
            verify_attested_artifact(&manifest, &attestation, payload, REPO, COMMIT, TARGET),
            "valid attested artifact must verify",
        );
        assert!(verified.repo() == REPO);
        assert!(verified.commit_sha() == COMMIT);
        assert!(verified.target_triple() == TARGET);
        assert!(verified.bundle_blake3() == Blake3::of(payload));

        // Wrong repo
        assert!(matches!(
            verify_attested_artifact(
                &manifest,
                &attestation,
                payload,
                "evil-org/demo-cli",
                COMMIT,
                TARGET,
            ),
            Err(AttestationError::RepoMismatch { .. })
        ));

        // Wrong commit
        let other_commit = "fedcba9876543210fedcba9876543210fedcba98";
        assert!(matches!(
            verify_attested_artifact(&manifest, &attestation, payload, REPO, other_commit, TARGET),
            Err(AttestationError::CommitMismatch { .. })
        ));

        // Wrong target
        assert!(matches!(
            verify_attested_artifact(
                &manifest,
                &attestation,
                payload,
                REPO,
                COMMIT,
                "x86_64-unknown-linux-gnu",
            ),
            Err(AttestationError::TargetMismatch { .. })
        ));

        // Wrong OIDC issuer
        let mut bad_issuer = attestation;
        bad_issuer.oidc_issuer = fixed_truncate::<128>("https://evil-oidc.example.com");
        assert!(matches!(
            verify_attested_artifact(&manifest, &bad_issuer, payload, REPO, COMMIT, TARGET),
            Err(AttestationError::UntrustedOidcIssuer { .. })
        ));

        // 1-bit payload flip
        let mut flipped = *payload;
        flipped[7] ^= 0x01;
        assert!(matches!(
            verify_attested_artifact(&manifest, &attestation, &flipped, REPO, COMMIT, TARGET),
            Err(AttestationError::Blake3DigestMismatch { .. })
        ));

        // Tampered SLSA predicate digest
        let mut bad_pred = attestation;
        bad_pred.slsa_predicate_digest[0] ^= 0x80;
        assert!(matches!(
            verify_attested_artifact(&manifest, &bad_pred, payload, REPO, COMMIT, TARGET),
            Err(AttestationError::PredicateDigestMismatch { .. })
        ));

        // Non-GitHub-Actions workflow_ref must be rejected loudly!
        for bad_wf in [
            "blaze-rs/demo-cli/scripts/release.sh@refs/tags/v0.1.0",
            "other-org/demo-cli/.github/workflows/release.yml@refs/tags/v0.1.0",
            "blaze-rs/demo-cli/.github/workflows/sub/release.yml@refs/tags/v0.1.0",
            "blaze-rs/demo-cli/.github/workflows/release.txt@refs/tags/v0.1.0",
            "blaze-rs/demo-cli/.github/workflows/release.yml@main",
            "blaze-rs/demo-cli/.github/workflows/release.yml@refs/",
            "blaze-rs/demo-cli/.github/workflows/release.yml@refs/heads/main.lock",
            "blaze-rs/demo-cli/.github/workflows/release.yml@refs/heads/main@{0}",
            "blaze-rs/demo-cli/.github/workflows/release.yml@refs/tags/*",
            "blaze-rs/demo-cli/.github/workflows/../evil.yml@refs/heads/main",
        ] {
            assert!(!is_valid_github_actions_workflow_ref(bad_wf, REPO));
            let mut m = manifest;
            let mut a = attestation;
            m.workflow_ref = fixed_truncate::<256>(bad_wf);
            a.workflow_ref = fixed_truncate::<256>(bad_wf);
            let pred = compute_slsa_predicate_digest(
                REPO,
                COMMIT,
                bad_wf,
                TARGET,
                ArtifactKind::StandaloneAot,
                &m.bundle_blake3,
            );
            m.slsa_predicate_digest = pred;
            a.slsa_predicate_digest = pred;
            assert!(matches!(
                verify_attested_artifact(&m, &a, payload, REPO, COMMIT, TARGET),
                Err(AttestationError::InvalidGitHubWorkflowRef { .. })
            ));
        }

        // Valid `.yml` and `.yaml` GitHub Actions workflow refs must pass.
        assert!(is_valid_github_actions_workflow_ref(
            "blaze-rs/demo-cli/.github/workflows/release.yml@refs/tags/v1.2.3",
            REPO,
        ));
        assert!(is_valid_github_actions_workflow_ref(
            "blaze-rs/demo-cli/.github/workflows/ci-publish.yaml@refs/heads/main",
            REPO,
        ));
    }

    #[test]
    fn explicit_selectors_are_checked_before_a_probe_can_succeed() {
        let payload = b"binary";
        let (mut manifest, attestation) =
            make_valid_bundle(REPO, COMMIT, TARGET, "rg", ArtifactKind::StandaloneAot, payload);
        manifest.package = must_ok(copy_fixed("ripgrep", ManifestField::Package), "package");
        let spec = make_spec();
        let probe = |target| {
            PrebuiltRunResolver::new(target, PrebuiltPolicy::PreferPrebuilt).on_fetch_outcome(
                PrebuiltSource::LocalCas,
                FetchOutcome::Attested { manifest: &manifest, attestation: &attestation, payload_bytes: payload },
            )
        };
        assert!(matches!(probe(spec.for_run(true, false)), PrebuiltStep::Failed(
            PrebuiltResolveError::SecurityRefusal { error: AttestationError::PackageMismatch { .. }, .. }
        )));
        assert!(matches!(probe(spec.for_run(false, true)), PrebuiltStep::Failed(
            PrebuiltResolveError::SecurityRefusal { error: AttestationError::BinaryMismatch { .. }, .. }
        )));
        let default = spec.for_run(false, false);
        assert!(default.local_cas_key(None) != spec.local_cas_key(None));
        assert!(spec.local_cas_key(None) != spec.local_cas_key(Some(spec.ix_registry_url.as_str())));
        assert!(matches!(probe(default), PrebuiltStep::ReadyPrebuilt { artifact, .. }
            if artifact.package() == "ripgrep" && artifact.bin() == "rg"));
    }

    #[test]
    fn attested_unattested_warning_shows_one_line_without_core_fmt() {
        let spec = make_spec();
        for reason in [
            UnattestedReason::MissingAttestationBundle,
            UnattestedReason::NotFromGitHubActions,
            UnattestedReason::InvalidWorkflowRef,
            UnattestedReason::ManualReleaseUpload,
            UnattestedReason::NoAttestedReleaseFound,
        ] {
            let warning =
                UnattestedWarning::from_spec(&spec, PrebuiltSource::GitHubRelease, reason);
            let mut buf = FixedString::<512>::new();
            let _ = buf.show(&warning);
            let text = buf.as_str();
            assert!(!buf.is_refused());
            assert!(!text.contains('\n'), "{text}");
            assert!(text.starts_with("github-release: "), "{text}");
            assert!(text.contains(reason.summary()));
            assert!(text.contains("package `demo`"));
            assert!(text.contains("target `aarch64-apple-darwin`"));
        }
    }

    #[test]
    fn attested_prebuilt_run_resolver_order_unattested_warnings_and_security_refusal() {
        let payload = b"verified-aot-payload-bytes";
        let (manifest, attestation) =
            make_valid_bundle(REPO, COMMIT, TARGET, "demo", ArtifactKind::StandaloneAot, payload);
        let spec = make_spec();

        assert!(
            spec.ix_edge_bundle_url().as_str()
                == "https://pkg.ix.dev/v1/artifacts/blaze-rs/demo-cli/0123456789abcdef0123456789abcdef01234567/aarch64-apple-darwin/demo/bundle.tar.gz"
        );
        assert!(
            spec.github_release_bundle_url().as_str()
                == "https://github.com/blaze-rs/demo-cli/releases/download/0123456789abcdef0123456789abcdef01234567/demo-aarch64-apple-darwin-0123456789ab.tar.gz"
        );

        // 1. LocalCas attested hit finishes immediately (zero warning).
        let mut r = PrebuiltRunResolver::new(spec, PrebuiltPolicy::PreferPrebuilt);
        assert!(r.step() == PrebuiltStep::NeedProbe(PrebuiltSource::LocalCas));
        let s = r.on_fetch_outcome(
            PrebuiltSource::LocalCas,
            FetchOutcome::Attested {
                manifest: &manifest,
                attestation: &attestation,
                payload_bytes: payload,
            },
        );
        assert!(matches!(s, PrebuiltStep::ReadyPrebuilt { source: PrebuiltSource::LocalCas, .. }));

        // 2. LocalCas 404 -> IxEdgeR2 attested hit.
        let mut r = PrebuiltRunResolver::new(spec, PrebuiltPolicy::PreferPrebuilt);
        assert!(
            r.on_fetch_outcome(PrebuiltSource::LocalCas, FetchOutcome::NotFound)
                == PrebuiltStep::NeedProbe(PrebuiltSource::IxEdgeR2)
        );
        let s = r.on_fetch_outcome(
            PrebuiltSource::IxEdgeR2,
            FetchOutcome::Attested {
                manifest: &manifest,
                attestation: &attestation,
                payload_bytes: payload,
            },
        );
        assert!(matches!(s, PrebuiltStep::ReadyPrebuilt { source: PrebuiltSource::IxEdgeR2, .. }));

        // 3. LocalCas 404 -> IxEdgeR2 unattested -> GitHubRelease attested hit STILL succeeds!
        let mut r = PrebuiltRunResolver::new(spec, PrebuiltPolicy::PreferPrebuilt);
        assert!(
            r.on_fetch_outcome(PrebuiltSource::LocalCas, FetchOutcome::NotFound)
                == PrebuiltStep::NeedProbe(PrebuiltSource::IxEdgeR2)
        );
        assert!(
            r.on_fetch_outcome(
                PrebuiltSource::IxEdgeR2,
                FetchOutcome::Unattested { reason: UnattestedReason::MissingAttestationBundle },
            ) == PrebuiltStep::NeedProbe(PrebuiltSource::GitHubRelease)
        );
        let s = r.on_fetch_outcome(
            PrebuiltSource::GitHubRelease,
            FetchOutcome::Attested {
                manifest: &manifest,
                attestation: &attestation,
                payload_bytes: payload,
            },
        );
        assert!(matches!(
            s,
            PrebuiltStep::ReadyPrebuilt { source: PrebuiltSource::GitHubRelease, .. }
        ));

        // 4. Clean 404 across all 3 sources -> LocalJitCompile WITH NoAttestedReleaseFound warning
        // under PreferPrebuilt.
        let mut r = PrebuiltRunResolver::new(spec, PrebuiltPolicy::PreferPrebuilt);
        let _ = r.on_fetch_outcome(PrebuiltSource::LocalCas, FetchOutcome::NotFound);
        let _ = r.on_fetch_outcome(PrebuiltSource::IxEdgeR2, FetchOutcome::NotFound);
        let s = r.on_fetch_outcome(PrebuiltSource::GitHubRelease, FetchOutcome::NotFound);
        assert!(matches!(
            s,
            PrebuiltStep::UseLocalJitCompile {
                reason: LocalCompileReason::AllSourcesNotFound,
                warning: Some(UnattestedWarning {
                    source: PrebuiltSource::GitHubRelease,
                    reason: UnattestedReason::NoAttestedReleaseFound,
                    ..
                }),
            }
        ));

        // 5. Unattested manual release upload under PreferPrebuilt -> NEVER ReadyPrebuilt; emits
        // UnattestedWarning + falls back safely to compiling from source.
        let mut r = PrebuiltRunResolver::new(spec, PrebuiltPolicy::PreferPrebuilt);
        let _ = r.on_fetch_outcome(PrebuiltSource::LocalCas, FetchOutcome::NotFound);
        let _ = r.on_fetch_outcome(PrebuiltSource::IxEdgeR2, FetchOutcome::NotFound);
        let s = r.on_fetch_outcome(
            PrebuiltSource::GitHubRelease,
            FetchOutcome::Unattested { reason: UnattestedReason::ManualReleaseUpload },
        );
        assert!(matches!(
            s,
            PrebuiltStep::UseLocalJitCompile {
                reason: LocalCompileReason::UnattestedPrebuiltRefused,
                warning: Some(UnattestedWarning {
                    source: PrebuiltSource::GitHubRelease,
                    reason: UnattestedReason::ManualReleaseUpload,
                    ..
                }),
            }
        ));

        // 6. Unattested release OR all-404 under RequireAttestedPrebuilt (`--require-attested`) ->
        // Failed(UnattestedRefusal(warning)).
        let mut r = PrebuiltRunResolver::new(spec, PrebuiltPolicy::RequireAttestedPrebuilt);
        let _ = r.on_fetch_outcome(PrebuiltSource::LocalCas, FetchOutcome::NotFound);
        let _ = r.on_fetch_outcome(PrebuiltSource::IxEdgeR2, FetchOutcome::NotFound);
        let s = r.on_fetch_outcome(
            PrebuiltSource::GitHubRelease,
            FetchOutcome::Unattested { reason: UnattestedReason::MissingAttestationBundle },
        );
        assert!(matches!(
            s,
            PrebuiltStep::Failed(PrebuiltResolveError::UnattestedRefusal(UnattestedWarning {
                source: PrebuiltSource::GitHubRelease,
                reason: UnattestedReason::MissingAttestationBundle,
                ..
            }))
        ));

        let mut r = PrebuiltRunResolver::new(spec, PrebuiltPolicy::RequireAttestedPrebuilt);
        let _ = r.on_fetch_outcome(PrebuiltSource::LocalCas, FetchOutcome::NotFound);
        let _ = r.on_fetch_outcome(PrebuiltSource::IxEdgeR2, FetchOutcome::NotFound);
        let s = r.on_fetch_outcome(PrebuiltSource::GitHubRelease, FetchOutcome::NotFound);
        assert!(matches!(
            s,
            PrebuiltStep::Failed(PrebuiltResolveError::UnattestedRefusal(UnattestedWarning {
                reason: UnattestedReason::NoAttestedReleaseFound,
                ..
            }))
        ));

        // 7. FromSource (`--from-source`) skips every probe immediately with ZERO warning.
        let r = PrebuiltRunResolver::new(spec, PrebuiltPolicy::FromSource);
        assert!(
            r.step()
                == PrebuiltStep::UseLocalJitCompile {
                    reason: LocalCompileReason::PolicyFromSource,
                    warning: None,
                }
        );

        // 8. Tampered artifact from IxEdgeR2 under PreferPrebuilt MUST fail loudly with
        // SecurityRefusal and NEVER probe GitHubRelease or fall back to LocalJitCompile!
        let mut tampered = *payload;
        tampered[0] ^= 0x01;
        let mut r = PrebuiltRunResolver::new(spec, PrebuiltPolicy::PreferPrebuilt);
        let _ = r.on_fetch_outcome(PrebuiltSource::LocalCas, FetchOutcome::NotFound);
        let s = r.on_fetch_outcome(
            PrebuiltSource::IxEdgeR2,
            FetchOutcome::Attested {
                manifest: &manifest,
                attestation: &attestation,
                payload_bytes: &tampered,
            },
        );
        assert!(matches!(
            s,
            PrebuiltStep::Failed(PrebuiltResolveError::SecurityRefusal {
                source: PrebuiltSource::IxEdgeR2,
                error: AttestationError::Blake3DigestMismatch { .. },
            })
        ));
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum ScenarioKind {
        Clean,
        Unattested,
        AllNotFound,
        FlipPayloadBit,
        TamperRepo,
        TamperCommit,
        TamperTarget,
        TamperOidcIssuer,
        TamperWorkflowRef,
        TamperPredicateDigest,
        InjectSourceFile,
        InjectSecretFile,
        InjectPathTraversal,
        InjectBadPgoFile,
    }

    const SCENARIO_KINDS: [ScenarioKind; 14] = [
        ScenarioKind::Clean,
        ScenarioKind::Unattested,
        ScenarioKind::AllNotFound,
        ScenarioKind::FlipPayloadBit,
        ScenarioKind::TamperRepo,
        ScenarioKind::TamperCommit,
        ScenarioKind::TamperTarget,
        ScenarioKind::TamperOidcIssuer,
        ScenarioKind::TamperWorkflowRef,
        ScenarioKind::TamperPredicateDigest,
        ScenarioKind::InjectSourceFile,
        ScenarioKind::InjectSecretFile,
        ScenarioKind::InjectPathTraversal,
        ScenarioKind::InjectBadPgoFile,
    ];

    const BAD_PGO_PATHS: [&str; 4] = [
        "foo.pgo",
        "src/profile.blzpgo",
        "other.blzpgo",
        "bin/profile.blzpgo",
    ];

    const UNATTESTED_REASONS: [UnattestedReason; 4] = [
        UnattestedReason::MissingAttestationBundle,
        UnattestedReason::NotFromGitHubActions,
        UnattestedReason::InvalidWorkflowRef,
        UnattestedReason::ManualReleaseUpload,
    ];

    const SOURCES: [PrebuiltSource; 3] = [
        PrebuiltSource::LocalCas,
        PrebuiltSource::IxEdgeR2,
        PrebuiltSource::GitHubRelease,
    ];

    const POLICIES: [PrebuiltPolicy; 2] = [
        PrebuiltPolicy::PreferPrebuilt,
        PrebuiltPolicy::RequireAttestedPrebuilt,
    ];

    fn check_warning_text(warning: &UnattestedWarning) -> Result<(), Broke> {
        let mut buf = FixedString::<512>::new();
        let _ = buf.show(warning);
        if buf.is_refused() {
            return Err(oracle("unattested warning overflowed 512-byte buffer"));
        }
        let text = buf.as_str();
        if text.contains('\n') || !text.contains(warning.reason.summary()) || !text.contains(warning.target.as_str()) {
            return Err(oracle("unattested warning line misses its reason or target"));
        }
        Ok(())
    }

    fn adversarial_tamper_case(tape: &Tape, plant: AttestationPlant) -> Result<(), Broke> {
        let payload_len = usize::try_from(tape.int_in(16..=128, "payload_len")).unwrap_or(16);
        let mut payload = [0u8; 128];
        let mut idx = 0usize;
        while idx < payload_len {
            let byte = u8::try_from(tape.below(256, "payload_byte")).unwrap_or(0);
            payload[idx] = byte;
            idx += 1;
        }

        let kind = if tape.coin("jit_records_kind") {
            ArtifactKind::SignedJitRecords
        } else {
            ArtifactKind::StandaloneAot
        };
        let Some(&scenario) = tape.pick(&SCENARIO_KINDS, "scenario") else {
            return Err(oracle("empty SCENARIO_KINDS"));
        };
        let Some(&source_to_hit) = tape.pick(&SOURCES, "source_to_hit") else {
            return Err(oracle("empty SOURCES"));
        };
        let Some(&policy) = tape.pick(&POLICIES, "policy") else {
            return Err(oracle("empty POLICIES"));
        };
        let Some(&unattested_reason) = tape.pick(&UNATTESTED_REASONS, "unattested_reason") else {
            return Err(oracle("empty UNATTESTED_REASONS"));
        };

        let include_pgo_profile = tape.coin("include_pgo_profile");
        let (mut manifest, mut attestation) =
            make_valid_bundle(REPO, COMMIT, TARGET, "demo", kind, &payload[..payload_len]);
        if include_pgo_profile {
            tape.reached("with_pgo_profile");
            manifest.entries[manifest.entry_count] =
                entry(ATTESTED_PGO_PROFILE_PATH, EntryKind::RegularFile, 256);
            manifest.entry_count += 1;
        } else {
            tape.reached("without_pgo_profile");
        }

        match scenario {
            ScenarioKind::Clean => {
                tape.reached("clean");
            }
            ScenarioKind::Unattested => {
                tape.reached("unattested");
            }
            ScenarioKind::AllNotFound => {
                tape.reached("all_not_found");
            }
            ScenarioKind::FlipPayloadBit => {
                tape.reached("flip_payload_bit");
                let byte_pos = usize::try_from(tape.below(
                    u64::try_from(payload_len).unwrap_or(1),
                    "flip_byte_pos",
                ))
                .unwrap_or(0);
                let bit_pos = u8::try_from(tape.below(8, "flip_bit_pos")).unwrap_or(0);
                payload[byte_pos] ^= 1u8 << bit_pos;
            }
            ScenarioKind::TamperRepo => {
                tape.reached("tamper_repo");
                attestation.repo = fixed_truncate::<160>("attacker/demo-cli");
            }
            ScenarioKind::TamperCommit => {
                tape.reached("tamper_commit");
                attestation.commit_sha =
                    fixed_truncate::<40>("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
            }
            ScenarioKind::TamperTarget => {
                tape.reached("tamper_target");
                manifest.target_triple = fixed_truncate::<96>("x86_64-unknown-linux-gnu");
            }
            ScenarioKind::TamperOidcIssuer => {
                tape.reached("tamper_oidc_issuer");
                attestation.oidc_issuer = fixed_truncate::<128>("https://spoofed-oidc.invalid");
            }
            ScenarioKind::TamperWorkflowRef => {
                tape.reached("tamper_workflow_ref");
                let bad_wf = "blaze-rs/demo-cli/scripts/manual-build.sh@refs/heads/main";
                manifest.workflow_ref = fixed_truncate::<256>(bad_wf);
                attestation.workflow_ref = fixed_truncate::<256>(bad_wf);
                let pred = compute_slsa_predicate_digest(
                    REPO,
                    COMMIT,
                    bad_wf,
                    TARGET,
                    kind,
                    &manifest.bundle_blake3,
                );
                manifest.slsa_predicate_digest = pred;
                attestation.slsa_predicate_digest = pred;
            }
            ScenarioKind::TamperPredicateDigest => {
                tape.reached("tamper_predicate_digest");
                let pos = usize::try_from(tape.below(32, "pred_byte")).unwrap_or(0);
                attestation.slsa_predicate_digest[pos] ^= 0x01;
            }
            ScenarioKind::InjectSourceFile => {
                tape.reached("inject_source_file");
                manifest.entries[manifest.entry_count] =
                    entry("src/lib.rs", EntryKind::RegularFile, 64);
                manifest.entry_count += 1;
            }
            ScenarioKind::InjectSecretFile => {
                tape.reached("inject_secret_file");
                manifest.entries[manifest.entry_count] =
                    entry(".env.local", EntryKind::RegularFile, 32);
                manifest.entry_count += 1;
            }
            ScenarioKind::InjectPathTraversal => {
                tape.reached("inject_path_traversal");
                manifest.entries[manifest.entry_count] =
                    entry("../outside", EntryKind::RegularFile, 16);
                manifest.entry_count += 1;
            }
            ScenarioKind::InjectBadPgoFile => {
                tape.reached("inject_bad_pgo_file");
                let Some(&bad_pgo) = tape.pick(&BAD_PGO_PATHS, "bad_pgo_path") else {
                    return Err(oracle("empty BAD_PGO_PATHS"));
                };
                manifest.entries[manifest.entry_count] =
                    entry(bad_pgo, EntryKind::RegularFile, 64);
                manifest.entry_count += 1;
            }
        }

        // Drive PrebuiltRunResolver through LocalCas -> IxEdgeR2 -> GitHubRelease.
        let spec = make_spec();
        let mut resolver = PrebuiltRunResolver::with_plant(spec, policy, plant);
        let mut step = resolver.step();
        let mut hops = 0usize;
        while let PrebuiltStep::NeedProbe(src) = step {
            hops += 1;
            if hops > 4 {
                return Err(oracle("resolver exceeded bounded probe steps"));
            }
            let outcome = match scenario {
                ScenarioKind::AllNotFound => FetchOutcome::NotFound,
                ScenarioKind::Unattested => {
                    if src == source_to_hit {
                        FetchOutcome::Unattested { reason: unattested_reason }
                    } else {
                        FetchOutcome::NotFound
                    }
                }
                ScenarioKind::Clean
                | ScenarioKind::FlipPayloadBit
                | ScenarioKind::TamperRepo
                | ScenarioKind::TamperCommit
                | ScenarioKind::TamperTarget
                | ScenarioKind::TamperOidcIssuer
                | ScenarioKind::TamperWorkflowRef
                | ScenarioKind::TamperPredicateDigest
                | ScenarioKind::InjectSourceFile
                | ScenarioKind::InjectSecretFile
                | ScenarioKind::InjectPathTraversal
                | ScenarioKind::InjectBadPgoFile => {
                    if src == source_to_hit {
                        FetchOutcome::Attested {
                            manifest: &manifest,
                            attestation: &attestation,
                            payload_bytes: &payload[..payload_len],
                        }
                    } else {
                        FetchOutcome::NotFound
                    }
                }
            };
            step = resolver.on_fetch_outcome(src, outcome);
        }

        match scenario {
            ScenarioKind::Clean => match step {
                PrebuiltStep::ReadyPrebuilt { source, artifact } => {
                    if source != source_to_hit {
                        return Err(oracle("clean artifact attributed to wrong source"));
                    }
                    if artifact.bundle_blake3() != Blake3::of(&payload[..payload_len]) {
                        return Err(oracle("verified artifact digest mismatch"));
                    }
                    if plant == AttestationPlant::None
                        && artifact.bundle_proof().has_pgo_profile() != include_pgo_profile
                    {
                        return Err(oracle("verified bundle_proof has_pgo_profile mismatch"));
                    }
                }
                PrebuiltStep::NeedProbe(_)
                | PrebuiltStep::UseLocalJitCompile { .. }
                | PrebuiltStep::Failed(_) => return Err(oracle("clean attested artifact was unexpectedly rejected")),
            },
            ScenarioKind::Unattested | ScenarioKind::AllNotFound => match (policy, step) {
                (
                    PrebuiltPolicy::PreferPrebuilt | PrebuiltPolicy::RequireAttestedPrebuilt | PrebuiltPolicy::FromSource,
                    PrebuiltStep::ReadyPrebuilt { .. },
                ) => {
                    return Err(oracle("unattested prebuilt artifact was executed as ReadyPrebuilt"));
                }
                (
                    PrebuiltPolicy::PreferPrebuilt,
                    PrebuiltStep::UseLocalJitCompile { warning: Some(ref w), .. },
                ) => {
                    check_warning_text(w)?;
                }
                (
                    PrebuiltPolicy::PreferPrebuilt,
                    PrebuiltStep::UseLocalJitCompile { warning: None, .. },
                ) => {
                    return Err(oracle("unattested/missing prebuilt omitted UnattestedWarning"));
                }
                (
                    PrebuiltPolicy::RequireAttestedPrebuilt,
                    PrebuiltStep::Failed(PrebuiltResolveError::UnattestedRefusal(ref w)),
                ) => {
                    check_warning_text(w)?;
                }
                (
                    PrebuiltPolicy::PreferPrebuilt | PrebuiltPolicy::RequireAttestedPrebuilt | PrebuiltPolicy::FromSource,
                    PrebuiltStep::NeedProbe(_),
                )
                | (
                    PrebuiltPolicy::RequireAttestedPrebuilt | PrebuiltPolicy::FromSource,
                    PrebuiltStep::UseLocalJitCompile { .. },
                )
                | (PrebuiltPolicy::PreferPrebuilt | PrebuiltPolicy::FromSource, PrebuiltStep::Failed(_))
                | (
                    PrebuiltPolicy::RequireAttestedPrebuilt,
                    PrebuiltStep::Failed(
                        PrebuiltResolveError::SecurityRefusal { .. }
                        | PrebuiltResolveError::TransportFailure { .. }
                        | PrebuiltResolveError::ProtocolViolation,
                    ),
                ) => {
                    return Err(oracle("unattested/missing prebuilt yielded unexpected resolver outcome"));
                }
            },
            ScenarioKind::FlipPayloadBit
            | ScenarioKind::TamperRepo
            | ScenarioKind::TamperCommit
            | ScenarioKind::TamperTarget
            | ScenarioKind::TamperOidcIssuer
            | ScenarioKind::TamperWorkflowRef
            | ScenarioKind::TamperPredicateDigest
            | ScenarioKind::InjectSourceFile
            | ScenarioKind::InjectSecretFile
            | ScenarioKind::InjectPathTraversal
            | ScenarioKind::InjectBadPgoFile => match step {
                PrebuiltStep::Failed(PrebuiltResolveError::SecurityRefusal { source, .. }) => {
                    if source != source_to_hit {
                        return Err(oracle("security refusal attributed to wrong source"));
                    }
                }
                PrebuiltStep::ReadyPrebuilt { .. } => {
                    return Err(oracle("tampered artifact was accepted as ReadyPrebuilt"));
                }
                PrebuiltStep::UseLocalJitCompile { .. } => {
                    return Err(oracle("tampered artifact silently fell back to LocalJitCompile"));
                }
                PrebuiltStep::Failed(_) | PrebuiltStep::NeedProbe(_) => {
                    return Err(oracle("tampered artifact did not yield SecurityRefusal"));
                }
            },
        }

        Ok(())
    }

    fn plant_from_tag(tag: &str) -> AttestationPlant {
        match tag {
            "none" => AttestationPlant::None,
            "skip-payload-digest" => AttestationPlant::SkipPayloadDigestCheck,
            "skip-oidc-issuer" => AttestationPlant::SkipOidcIssuerCheck,
            "skip-workflow-ref" => AttestationPlant::SkipWorkflowRefCheck,
            "skip-minimal-bundle-guard" => AttestationPlant::SkipMinimalBundleGuard,
            "fallback-on-security-refusal" => AttestationPlant::FallbackOnSecurityRefusal,
            "accept-unattested-prebuilt" => AttestationPlant::AcceptUnattestedPrebuilt,
            _ => panic!("unknown plant tag"),
        }
    }

    fn adversarial_tamper_tagged(tape: &Tape, tag: &'static str) -> Result<(), Broke> {
        adversarial_tamper_case(tape, plant_from_tag(tag))
    }

    /// 256-seed adversarial DST proving that:
    /// - Valid GitHub Actions attested minimal artifacts verify across all sources and policies.
    /// - Unattested or missing prebuilt artifacts are NEVER executed, always emit an
    ///   `UnattestedWarning` as resolver metadata under `PreferPrebuilt`, and
    ///   fail with `UnattestedRefusal` under `RequireAttestedPrebuilt`.
    /// - 1-bit payload flips, identity/issuer/workflow_ref/predicate tampering, and forbidden
    ///   bundle entries ALWAYS hard-fail with `SecurityRefusal` (never executing or falling back).
    #[test]
    fn attested_256_seed_adversarial_tamper_dst() {
        let cfg = Config::cases(256).must_reach(&[
            "clean",
            "unattested",
            "all_not_found",
            "flip_payload_bit",
            "tamper_repo",
            "tamper_commit",
            "tamper_target",
            "tamper_oidc_issuer",
            "tamper_workflow_ref",
            "tamper_predicate_digest",
            "inject_source_file",
            "inject_secret_file",
            "inject_path_traversal",
            "inject_bad_pgo_file",
            "with_pgo_profile",
            "without_pgo_profile",
        ]);
        blaze_sim::check(cfg, |tape| adversarial_tamper_case(tape, AttestationPlant::None));
    }

    #[test]
    fn attested_the_oracle_catches_skipped_payload_digest_check() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-payload-digest",
            "tampered artifact was accepted",
            adversarial_tamper_tagged,
        );
    }

    #[test]
    fn attested_the_oracle_catches_skipped_oidc_issuer_check() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-oidc-issuer",
            "tampered artifact was accepted",
            adversarial_tamper_tagged,
        );
    }

    #[test]
    fn attested_the_oracle_catches_skipped_workflow_ref_check() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-workflow-ref",
            "tampered artifact was accepted",
            adversarial_tamper_tagged,
        );
    }

    #[test]
    fn attested_the_oracle_catches_skipped_minimal_bundle_guard() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-minimal-bundle-guard",
            "tampered artifact was accepted",
            adversarial_tamper_tagged,
        );
    }

    #[test]
    fn attested_the_oracle_catches_fallback_on_security_refusal() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "fallback-on-security-refusal",
            "silently fell back to LocalJitCompile",
            adversarial_tamper_tagged,
        );
    }

    #[test]
    fn attested_the_oracle_catches_accepting_unattested_prebuilt() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "accept-unattested-prebuilt",
            "unattested prebuilt artifact was executed",
            adversarial_tamper_tagged,
        );
    }
}
