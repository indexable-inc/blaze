//! Deterministic sans-IO update planner with Rule-74 cryptographic verification proofs.
//!
//! No lockfile update can be minted until every candidate Blaze binary and package has passed
//! [`verify_artifact`] (computing BLAKE3 + SHA-256 over the raw bytes AND verifying non-zero
//! SLSA OIDC attestation + `.blzcap` capability manifest digests).

#![blaze::sans_io]

use blaze_own::{Arena, FixedString};
use blaze_text::Writes;

use crate::ArenaGuard;
use crate::dsl::RepoEnv;
use crate::lock::{EnvLock, LockedPkg, VerifiedEnvLock, MAX_LOCK_PACKAGES, MAX_LOCK_VARS};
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
/// content-addressed at `store/env/<64-hex-blake3>/bin`.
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

    let mut path = FixedString::<{ "store/env/".len() + 64 + "/bin".len() }>::new();
    path.str("store/env/").str(full_hex).str("/bin");
    let store_rel_path = arena.try_put_str(path.text().map_err(|overflow| EnvError::BoundsExceeded {
        what: "artifact store path",
        limit: overflow.capacity,
    })?)?;

    let locked = LockedPkg {
        name: c.name,
        exact_version: c.exact_version,
        target: c.target,
        blake3_digest: c.expected_blake3,
        sha256_digest: c.expected_sha256,
        slsa_attestation_digest: c.slsa_attestation_digest,
        cap_manifest_digest: c.cap_manifest_digest,
        store_rel_path,
    };

    locked.validate()?;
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
    pub actions: ArenaGuard<'a, UpdateAction<'a>>,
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
    let mut actions: ArenaGuard<'a, UpdateAction<'a>> = ArenaGuard::new();
    let new_blaze = verified_blaze.as_locked();
    if manifest.packages.len() > MAX_LOCK_PACKAGES || verified_pkgs.len() > MAX_LOCK_PACKAGES {
        return Err(EnvError::BoundsExceeded { what: "update packages", limit: MAX_LOCK_PACKAGES });
    }
    if manifest.vars.len() > MAX_LOCK_VARS {
        return Err(EnvError::BoundsExceeded { what: "update variables", limit: MAX_LOCK_VARS });
    }
    if let Some(prev) = current_lock {
        if prev.lock().layer != layer {
            return Err(EnvError::MalformedWireLine { line: 3, what: "update layer mismatch" });
        }
    }

    // 1. Diff Blaze binary pin.
    let pin_action = match current_lock {
        Some(prev) => {
            let old = &prev.lock().blaze_pin;
            if *old == new_blaze {
                UpdateAction::Keep { name: new_blaze.name, version: new_blaze.exact_version }
            } else {
                UpdateAction::Upgrade {
                    name: new_blaze.name,
                    from_version: old.exact_version,
                    to_version: new_blaze.exact_version,
                    store_rel_path: new_blaze.store_rel_path,
                }
            }
        }
        None => UpdateAction::Install {
            name: new_blaze.name,
            version: new_blaze.exact_version,
            store_rel_path: new_blaze.store_rel_path,
        },
    };
    with alloc = arena.alloc() { actions.append(pin_action) }?;

    // 2. Match every declared package in `manifest` to a Rule-74 `VerifiedArtifact` proof.
    let mut candidates = with alloc = arena.alloc() { ArenaGuard::try_from_slice(verified_pkgs) }?;
    candidates.as_mut_slice().sort_unstable_by(|a, b| {
        (a.locked.name, a.locked.target).cmp(&(b.locked.name, b.locked.target))
    });
    if candidates.as_slice().windows(2).any(|pair| {
        matches!(pair, [a, b] if a.locked.name == b.locked.name && a.locked.target == b.locked.target)
    }) {
        return Err(EnvError::MalformedWireLine { line: 0, what: "ambiguous verified package" });
    }
    let mut next_pkgs = ArenaGuard::new();
    for spec in manifest.packages.as_slice() {
        let Ok(index) = candidates.as_slice().binary_search_by(|v| {
            (v.locked.name, v.locked.target).cmp(&(spec.name, spec.target))
        }) else {
            return Err(EnvError::MissingAttestation {
                what: "verified package artifact matching manifest entry",
            });
        };
        let locked = candidates.as_slice().get(index).ok_or(EnvError::InvalidLedger {
            what: "verified package index out of range",
        })?.as_locked();
        with alloc = arena.alloc() { next_pkgs.append(locked) }?;

        let prev_entry = current_lock.and_then(|c| {
            let rows = c.lock().packages.as_slice();
            match rows.binary_search_by(|p| (p.name, p.target).cmp(&(locked.name, locked.target))) {
                Ok(i) => rows.get(i),
                Err(_) => None,
            }
        });
        let action = match prev_entry {
            Some(old) if *old == locked => {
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
        with alloc = arena.alloc() {
            actions.append(action)?;
        }
    }

    // 3. Bind the sealed rows to the exact manifest before using the sorted index.
    let vars = with alloc = arena.alloc() { ArenaGuard::try_from_slice(manifest.vars.as_slice()) }?;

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

    next_lock.validate_manifest(manifest)?;

    if let Some(prev) = current_lock {
        let rows = next_lock.lock().packages.as_slice();
        for old in prev.lock().packages.as_slice() {
            if rows.binary_search_by(|p| (p.name, p.target).cmp(&(old.name, old.target))).is_err() {
                with alloc = arena.alloc() {
                    actions.append(UpdateAction::Remove { name: old.name, old_version: old.exact_version })?;
                }
            }
        }
    }
    Ok(UpdatePlan { actions, next_lock })
}
