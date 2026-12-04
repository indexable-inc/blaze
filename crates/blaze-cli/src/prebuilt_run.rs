//! Attested minimal-prebuilt resolution driver for `blaze run`.
//!
//! Wires [`blaze_fetch::attested::PrebuiltRunResolver`] and
//! [`blaze_fetch::attested::write_unattested_warning`] into `blaze run`:
//!
//! - Local workspace runs (`blaze run --bin ...` inside a local Cargo workspace) bypass prebuilt
//!   probing and compile/run locally with zero warning.
//! - Remote GitHub runs (`github:owner/repo[@rev]` / `https://github.com/owner/repo...`) resolve
//!   under [`PrebuiltPolicy`]:
//!   - `--from-source` -> [`PrebuiltPolicy::FromSource`] (zero probes, zero warning, JIT compile).
//!   - `--require-attested` -> [`PrebuiltPolicy::RequireAttestedPrebuilt`] (exit non-zero unless a
//!     verified GitHub Actions OIDC SLSA v1 minimal prebuilt is available).
//!   - Default -> [`PrebuiltPolicy::PreferPrebuilt`] (accept ONLY verified GitHub Actions OIDC
//!     SLSA v1 minimal prebuilts; on unattested/missing, NEVER run an unattested binary, print
//!     `write_unattested_warning` with copy-paste workflow snippet, and compile safely from source).
//!   - Tampered/forged attestations ALWAYS abort immediately with
//!     [`PrebuiltResolveError::SecurityRefusal`] (zero fallback, Rule 3).
//!
//! Zero `core::fmt`, zero `as` casts, zero `stored_alloc_adts`, zero `unsafe`.

use blaze_fetch::attested::{
    FetchOutcome, IX_REGISTRY_DEFAULT_URL, LocalCompileReason, ManifestBuildError, PrebuiltPolicy,
    PrebuiltResolveError, PrebuiltRunResolver, PrebuiltSource, PrebuiltStep, PrebuiltTargetInput,
    PrebuiltTargetSpec, UnattestedWarning, VerifiedPrebuiltArtifact, write_unattested_warning,
};
use blaze_fetch::github::{RemoteRev, is_remote_spec, parse_remote_spec};
use blaze_own::fixed::FixedString;
use blaze_text::{Put, Show, Writes};
use bstd::Cx;
use bstd::out::Out;

use crate::CliError;

/// Maximum state-machine steps for [`PrebuiltRunResolver`] (`LocalCas -> IxEdgeR2 ->
/// GitHubRelease -> terminal`; Rule 18).
const MAX_RESOLVE_STEPS: usize = 8;

/// Maximum byte length of a formatted `PrebuiltRun` warning message rendered to stderr.
const MAX_WARNING_BYTES: usize = 2048;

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

/// Decision produced by prebuilt resolution for one `blaze run` invocation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PrebuiltRunDecision {
    /// Local Cargo workspace run: build and run locally with zero warning and zero prebuilt probe.
    LocalWorkspace,
    /// Verified GitHub Actions OIDC SLSA v1 minimal prebuilt artifact ready for execution.
    RunVerifiedPrebuilt { source: PrebuiltSource, artifact: VerifiedPrebuiltArtifact },
    /// Compile safely from source via Blaze JIT, with optional unattested warning.
    CompileFromSource { reason: LocalCompileReason, warning: Option<UnattestedWarning> },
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
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PrebuiltRunError {
    InvalidRemoteSpec,
    Manifest(ManifestBuildError),
    Resolve(PrebuiltResolveError),
}

impl Show for PrebuiltRunError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            PrebuiltRunError::InvalidRemoteSpec => {
                out.str("invalid remote repository specifier for prebuilt resolution");
            }
            PrebuiltRunError::Manifest(err) => {
                out.str("prebuilt target spec refused: ").show(err);
            }
            PrebuiltRunError::Resolve(err) => {
                out.show(err);
            }
        }
    }
}

/// Converts a [`PrebuiltRunError`] into [`CliError::Prebuilt`] via `blaze_text` (zero `core::fmt`).
pub(crate) fn to_cli_error(err: &PrebuiltRunError) -> CliError {
    let mut msg = FixedString::<256>::new();
    let _ = msg.show(err);
    CliError::Prebuilt(msg)
}

/// Extracts a validated 40-hex commit SHA from the trailing segment of a remote checkout path
/// (such as `<home>/.blaze/remote-checkouts/<40-hex>`).
pub(crate) fn extract_commit_sha_from_checkout_path(path: &str) -> Option<&str> {
    let trimmed = path.trim_end_matches('/');
    let leaf = trimmed.rsplit('/').next()?;
    if leaf.len() == 40 && leaf.bytes().all(|b| b.is_ascii_hexdigit()) {
        Some(leaf)
    } else {
        None
    }
}

/// Classifies a `blaze run` target (`dir_arg`) as either [`RunTargetKind::LocalWorkspace`] or
/// [`RunTargetKind::Remote`] with a validated [`PrebuiltTargetSpec`].
///
/// When `dir_arg` is a floating remote ref (e.g. `github:owner/repo` without `@<40-hex>`),
/// `resolved_commit_sha` supplies the 40-hex commit resolved by `remote_checkout`.
pub(crate) fn classify_run_target(
    dir_arg: Option<&str>,
    resolved_commit_sha: Option<&str>,
    package_override: Option<&str>,
    bin_override: Option<&str>,
    target_triple: &str,
) -> Result<RunTargetKind, PrebuiltRunError> {
    let Some(raw) = dir_arg else {
        return Ok(RunTargetKind::LocalWorkspace);
    };
    if !is_remote_spec(raw) {
        return Ok(RunTargetKind::LocalWorkspace);
    }
    let parsed = parse_remote_spec(raw).map_err(|_| PrebuiltRunError::InvalidRemoteSpec)?;
    let mut repo_buf = FixedString::<160>::new();
    let _ = repo_buf.str(parsed.owner).str("/").str(parsed.repo);

    let mut pinned_sha_buf = FixedString::<40>::new();
    let commit_sha: &str = match parsed.rev {
        RemoteRev::Commit(sha) => {
            let hex = sha.hex();
            let s = core::str::from_utf8(&hex).unwrap_or("");
            let _ = pinned_sha_buf.str(s);
            pinned_sha_buf.as_str()
        }
        RemoteRev::DefaultBranch | RemoteRev::Ref(_) => match resolved_commit_sha {
            Some(sha) => sha,
            // Caller has not resolved floating ref yet; wait until post-checkout resolution.
            None => return Ok(RunTargetKind::LocalWorkspace),
        },
    };

    let package = package_override.unwrap_or(parsed.repo);
    let bin = bin_override.or(package_override).unwrap_or(parsed.repo);
    let spec = PrebuiltTargetSpec::try_new(PrebuiltTargetInput {
        repo: repo_buf.as_str(),
        commit_sha,
        target_triple,
        package,
        bin,
        ix_registry_url: IX_REGISTRY_DEFAULT_URL,
    })
    .map_err(PrebuiltRunError::Manifest)?;
    Ok(RunTargetKind::Remote(spec))
}

/// Pure sans-IO driver loop over [`PrebuiltRunResolver`] (Rule 14, Rule 18).
///
/// Probes `LocalCas -> IxEdgeR2 -> GitHubRelease` using `probe` and stops as soon as the resolver
/// reaches a terminal decision (`ReadyPrebuilt`, `UseLocalJitCompile`, or `Failed`).
pub(crate) fn resolve_prebuilt_with_probes<F>(
    spec: PrebuiltTargetSpec,
    policy: PrebuiltPolicy,
    mut probe: F,
) -> Result<PrebuiltRunDecision, PrebuiltResolveError>
where
    F: FnMut(PrebuiltSource, &PrebuiltTargetSpec) -> FetchOutcome<'_>,
{
    let mut resolver = PrebuiltRunResolver::new(spec, policy);
    for _ in 0..MAX_RESOLVE_STEPS {
        match resolver.step() {
            PrebuiltStep::NeedProbe(source) => {
                let outcome = probe(source, resolver.spec());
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

/// Formats [`UnattestedWarning`] into a bounded inline [`FixedString`] via
/// [`write_unattested_warning`] (zero `core::fmt`, zero heap allocation).
pub(crate) fn format_unattested_warning(warning: &UnattestedWarning) -> FixedString<MAX_WARNING_BYTES> {
    let mut out = FixedString::<MAX_WARNING_BYTES>::new();
    write_unattested_warning(warning, &mut out);
    out
}

/// Evaluates attested prebuilt resolution for a `blaze run` command.
///
/// - Local workspace runs return `Ok(PrebuiltRunDecision::LocalWorkspace)` with zero warning.
/// - Remote runs drive [`PrebuiltRunResolver`] against `LocalCas -> IxEdgeR2 -> GitHubRelease`:
///   - Verified GitHub Actions SLSA v1 minimal prebuilt -> `Ok(RunVerifiedPrebuilt { .. })`.
///   - Missing / unattested under `PreferPrebuilt` -> prints [`write_unattested_warning`] to `err`
///     (unless `quiet`) and returns `Ok(CompileFromSource { .. })`.
///   - Missing / unattested under `--require-attested` -> prints refusal + workflow setup snippet
///     to `err` and returns `Err(CliError::Prebuilt(_))` (exits non-zero).
///   - Tampered / forged attestation -> prints `SECURITY REFUSAL` to `err` and returns
///     `Err(CliError::Prebuilt(_))` immediately (NEVER falls back to local compile).
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and CLI inputs at command edge (rule 75)")]
pub(crate) fn resolve_for_run(
    cx: &Cx,
    err: &Out,
    dir_arg: Option<&str>,
    resolved_commit_sha: Option<&str>,
    package_override: Option<&str>,
    bin_override: Option<&str>,
    policy: PrebuiltPolicy,
    quiet: bool,
) -> Result<PrebuiltRunDecision, CliError> {
    let target_kind = classify_run_target(
        dir_arg,
        resolved_commit_sha,
        package_override,
        bin_override,
        host_target_triple(),
    )
    .map_err(|e| to_cli_error(&e))?;

    let RunTargetKind::Remote(spec) = target_kind else {
        return Ok(PrebuiltRunDecision::LocalWorkspace);
    };

    // Probe sources in deterministic order (`LocalCas -> IxEdgeR2 -> GitHubRelease`).
    // Until remote edge/release HTTP prebuilt bundles are published and fetched over attested
    // transport, misses report `FetchOutcome::NotFound` so `PrebuiltRunResolver` enforces the
    // exact GitHub Actions-only policy (`UnattestedWarning` + safe JIT compile under
    // `PreferPrebuilt`, loud `UnattestedRefusal` under `--require-attested`, zero probes under
    // `--from-source`).
    let decision = resolve_prebuilt_with_probes(spec, policy, |_source, _target| FetchOutcome::NotFound);

    match decision {
        Ok(PrebuiltRunDecision::CompileFromSource { reason, warning }) => {
            if let Some(ref w) = warning
                && !quiet
            {
                let text = format_unattested_warning(w);
                err.write_all(cx, text.as_bytes()).map_err(CliError::Out)?;
            }
            Ok(PrebuiltRunDecision::CompileFromSource { reason, warning })
        }
        Ok(other) => Ok(other),
        Err(resolve_err) => {
            let mut full = FixedString::<MAX_WARNING_BYTES>::new();
            let _ = full.show(&resolve_err).str("\n");
            let _ = err.write_all(cx, full.as_bytes());
            Err(to_cli_error(&PrebuiltRunError::Resolve(resolve_err)))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_fetch::attested::{
        ArtifactKind, AttestedBuildManifest, AttestedManifestInput, EntryKind, GITHUB_OIDC_ISSUER,
        MinimalEntry, OidcSlsaAttestation, OidcSlsaInput, SLSA_PROVENANCE_PREDICATE_V1,
        UnattestedReason, compute_slsa_predicate_digest,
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
    fn remote_pinned_and_checkout_sha_extraction_produce_target_spec() {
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

        let checkout_path =
            "/Users/dev/.blaze/remote-checkouts/0123456789abcdef0123456789abcdef01234567";
        let extracted = extract_commit_sha_from_checkout_path(checkout_path);
        assert_eq!(extracted, Some(SAMPLE_SHA));
        assert_eq!(extract_commit_sha_from_checkout_path("/Users/dev/local-repo"), None);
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
    fn unattested_or_missing_warns_with_publish_snippet_and_compiles_from_source() {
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
        let Some(warning) = warning else {
            panic!("unattested warning must be emitted");
        };
        let rendered = format_unattested_warning(&warning);
        let text = rendered.as_str();
        assert!(text.contains("uses: indexable-inc/blaze/.github/actions/publish-artifact@main"));
        assert!(text.contains("--from-source"));
        assert!(text.contains("--require-attested"));
        assert!(text.contains("demo-cli"));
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
}
