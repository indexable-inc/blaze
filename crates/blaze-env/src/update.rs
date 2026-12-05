//! Deterministic sans-IO update planner with Rule-74 cryptographic verification proofs.
//!
//! No lockfile update can be minted until every candidate Blaze binary and package has passed
//! [`verify_artifact`] (computing BLAKE3 + SHA-256 over the raw bytes AND verifying non-zero
//! SLSA OIDC attestation + `.blzcap` capability manifest digests).

#![blaze::sans_io]

use blaze_own::{Arena, FrameString, FrameVec};
use blaze_text::Writes;

use crate::dsl::RepoEnv;
use crate::lock::{EnvLock, LockedPkg, VerifiedEnvLock};
use crate::types::{
    ArtifactBlake3, ArtifactSha256, CapManifestDigest, Digest32, EnvError, HostPlatform,
    LayerKind, SlsaAttestationDigest,
};

/// Unverified downloaded artifact candidate before Rule-74 verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CandidateArtifact<'a> {
    pub name: &'a str,
    pub exact_version: &'a str,
    pub target: HostPlatform,
    pub expected_blake3: ArtifactBlake3,
    pub expected_sha256: ArtifactSha256,
    pub slsa_attestation_digest: SlsaAttestationDigest,
    pub cap_manifest_digest: CapManifestDigest,
}

/// Named inputs to [`verify_artifact`] (Rule 83 options-struct discipline).
pub struct ArtifactVerifyInput<'a> {
    pub candidate: CandidateArtifact<'a>,
    pub raw_bytes: &'a [u8],
}

/// Rule-74 proof type: can ONLY be constructed by [`verify_artifact`] after actual BLAKE3 +
/// SHA-256 hashing of `raw_bytes` matches the expected digests and SLSA + `.blzcap` proofs are
/// non-zero.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedArtifact<'a> {
    locked: LockedPkg<'a>,
}

impl<'a> VerifiedArtifact<'a> {
    /// Returns the verified [`LockedPkg`] with its arena-lived content-addressed store path.
    #[inline]
    pub const fn as_locked(&self) -> LockedPkg<'a> {
        self.locked
    }
}

/// Verifies `input.raw_bytes` against expected BLAKE3 & SHA-256 and checks SLSA OIDC + `.blzcap`
/// proofs ONCE (Rule 74), returning a [`VerifiedArtifact`] proof whose `store_rel_path` is
/// content-addressed at `store/env/<16-hex-blake3>/bin`.
pub fn verify_artifact<'a>(
    input: &ArtifactVerifyInput<'a>,
    arena: Arena<'a>,
) -> Result<VerifiedArtifact<'a>, EnvError> {
    let c = input.candidate;
    if c.name.is_empty() || c.exact_version.is_empty() {
        return Err(EnvError::MalformedWireLine {
            line: 0,
            what: "candidate artifact name or exact_version is empty",
        });
    }
    if c.slsa_attestation_digest.is_zero() {
        return Err(EnvError::MissingAttestation { what: "SLSA OIDC provenance attestation" });
    }
    if c.cap_manifest_digest.is_zero() {
        return Err(EnvError::MissingAttestation { what: ".blzcap capability manifest" });
    }
    if c.expected_blake3.is_zero() || c.expected_sha256.is_zero() {
        return Err(EnvError::MissingAttestation { what: "expected BLAKE3/SHA-256 digest" });
    }

    let actual_b3 = Digest32::from_bytes(blaze_blake3::hash(input.raw_bytes));
    if actual_b3 != c.expected_blake3.0 {
        return Err(EnvError::DigestMismatch {
            what: "artifact BLAKE3",
            expected: c.expected_blake3.0,
            actual: actual_b3,
        });
    }

    let actual_sha = Digest32::from_bytes(blaze_sha256::digest(input.raw_bytes));
    if actual_sha != c.expected_sha256.0 {
        return Err(EnvError::DigestMismatch {
            what: "artifact SHA-256",
            expected: c.expected_sha256.0,
            actual: actual_sha,
        });
    }

    let mut hex_buf = [0u8; 64];
    let full_hex = actual_b3.encode_hex_into(&mut hex_buf);
    let short_hex = full_hex.get(..16).unwrap_or(full_hex);

    let mut store_rel_path = FrameString::new();
    {
        let mut s = store_rel_path.sink(&arena);
        s.str("store/env/").str(short_hex).str("/bin");
    }

    let locked = LockedPkg {
        name: c.name,
        exact_version: c.exact_version,
        target: c.target,
        blake3_digest: c.expected_blake3,
        sha256_digest: c.expected_sha256,
        slsa_attestation_digest: c.slsa_attestation_digest,
        cap_manifest_digest: c.cap_manifest_digest,
        store_rel_path: store_rel_path.into_str(),
    };

    Ok(VerifiedArtifact { locked })
}

/// Minimal package/toolchain update action computed by [`plan_env_update`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UpdateAction<'a> {
    Keep { name: &'a str, version: &'a str },
    Install { name: &'a str, version: &'a str, store_rel_path: &'a str },
    Upgrade { name: &'a str, from_version: &'a str, to_version: &'a str, store_rel_path: &'a str },
    Remove { name: &'a str, old_version: &'a str },
}

/// Output of [`plan_env_update`]: minimal ordered diff actions plus the newly sealed lockfile.
#[derive(PartialEq, Eq, Debug)]
pub struct UpdatePlan<'a> {
    pub actions: FrameVec<'a, UpdateAction<'a>>,
    pub next_lock: VerifiedEnvLock<'a>,
}

impl UpdatePlan<'_> {
    /// Returns `true` if any package or Blaze version is installed, upgraded, or removed.
    pub fn has_changes(&self) -> bool {
        self.actions
            .as_slice()
            .iter()
            .any(|a| !matches!(a, UpdateAction::Keep { .. }))
    }
}

/// Computes the exact minimal delta of packages + Blaze version from `current_lock` to `manifest`,
/// requiring Rule-74 [`VerifiedArtifact`] proofs before sealing the new [`VerifiedEnvLock`].
pub fn plan_env_update<'a>(
    layer: LayerKind,
    manifest: &RepoEnv<'a>,
    current_lock: Option<&VerifiedEnvLock<'a>>,
    verified_blaze: &VerifiedArtifact<'a>,
    verified_pkgs: &[VerifiedArtifact<'a>],
    arena: Arena<'a>,
) -> Result<UpdatePlan<'a>, EnvError> {
    let mut actions: FrameVec<'a, UpdateAction<'a>> = FrameVec::new();
    let new_blaze = verified_blaze.as_locked();

    // 1. Diff Blaze binary pin.
    match current_lock {
        Some(prev) => {
            let old = &prev.lock().blaze_pin;
            if old.exact_version == new_blaze.exact_version
                && old.blake3_digest == new_blaze.blake3_digest
            {
                actions
                    .try_push(
                        &arena,
                        UpdateAction::Keep { name: new_blaze.name, version: new_blaze.exact_version },
                    )
                    .map_err(|_| EnvError::AllocFailed)?;
            } else {
                actions
                    .try_push(
                        &arena,
                        UpdateAction::Upgrade {
                            name: new_blaze.name,
                            from_version: old.exact_version,
                            to_version: new_blaze.exact_version,
                            store_rel_path: new_blaze.store_rel_path,
                        },
                    )
                    .map_err(|_| EnvError::AllocFailed)?;
            }
        }
        None => {
            actions
                .try_push(
                    &arena,
                    UpdateAction::Install {
                        name: new_blaze.name,
                        version: new_blaze.exact_version,
                        store_rel_path: new_blaze.store_rel_path,
                    },
                )
                .map_err(|_| EnvError::AllocFailed)?;
        }
    }

    // 2. Match every declared package in `manifest` to a Rule-74 `VerifiedArtifact` proof.
    let mut next_pkgs: FrameVec<'a, LockedPkg<'a>> = FrameVec::new();
    for spec in manifest.packages.as_slice() {
        let Some(found) = verified_pkgs
            .iter()
            .find(|v| v.locked.name == spec.name && v.locked.target == spec.target)
        else {
            return Err(EnvError::MissingAttestation {
                what: "verified package artifact matching manifest entry",
            });
        };
        let locked = found.as_locked();
        next_pkgs.try_push(&arena, locked).map_err(|_| EnvError::AllocFailed)?;

        let prev_entry = current_lock.and_then(|c| {
            c.lock()
                .packages
                .as_slice()
                .iter()
                .find(|p| p.name == locked.name && p.target == locked.target)
        });
        let action = match prev_entry {
            Some(old)
                if old.exact_version == locked.exact_version
                    && old.blake3_digest == locked.blake3_digest =>
            {
                UpdateAction::Keep { name: locked.name, version: locked.exact_version }
            }
            Some(old) => UpdateAction::Upgrade {
                name: locked.name,
                from_version: old.exact_version,
                to_version: locked.exact_version,
                store_rel_path: locked.store_rel_path,
            },
            None => UpdateAction::Install {
                name: locked.name,
                version: locked.exact_version,
                store_rel_path: locked.store_rel_path,
            },
        };
        actions.try_push(&arena, action).map_err(|_| EnvError::AllocFailed)?;
    }

    // 3. Detect removed packages that were in `current_lock` but dropped from `manifest`.
    if let Some(prev) = current_lock {
        for old in prev.lock().packages.as_slice() {
            let still_present = next_pkgs
                .as_slice()
                .iter()
                .any(|p| p.name == old.name && p.target == old.target);
            if !still_present {
                actions
                    .try_push(
                        &arena,
                        UpdateAction::Remove { name: old.name, old_version: old.exact_version },
                    )
                    .map_err(|_| EnvError::AllocFailed)?;
            }
        }
    }

    // 4. Copy explicit deterministic env vars from manifest.
    let mut vars = FrameVec::new();
    for &var in manifest.vars.as_slice() {
        vars.try_push(&arena, var).map_err(|_| EnvError::AllocFailed)?;
    }

    let next_lock = VerifiedEnvLock::seal(
        EnvLock {
            layer,
            manifest_digest: manifest.manifest_digest(),
            blaze_pin: new_blaze,
            packages: next_pkgs,
            vars,
        },
        arena,
    )?;

    Ok(UpdatePlan { actions, next_lock })
}
