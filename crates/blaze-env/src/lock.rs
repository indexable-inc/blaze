//! Canonical `BLZENV01` lockfile codec, Rule-74 [`VerifiedEnvLock`] proof type, and strict
//! Git-repository lockfile enforcement (`validate_repo_env`, Rule 3: zero silent drift).

#![blaze::sans_io]

use blaze_own::{Arena, LinearGuard, cap::String};
use blaze_text::{Put, Writes};

use crate::{ArenaGuard, Encoded};
#[cfg(any(feature = "commands", test))]
use crate::dsl::{PkgSpec, RepoEnv};
#[cfg(any(feature = "commands", test))]
use crate::types::CapProfile;
use crate::types::{
    ArtifactBlake3, ArtifactSha256, CapManifestDigest, EnvError, HostPlatform, LayerKind,
    LockDigest, ManifestDigest, SlsaAttestationDigest,
};

/// Canonical magic header for `blaze.lock` / `~/.blaze/env.lock` / `~/.blaze/home.lock` / `system.lock`.
pub const LOCK_MAGIC: &str = "BLZENV01";
/// Current schema version of `BLZENV01`.
pub const LOCK_VERSION: u32 = 1;
/// Hard bound on package rows in one lockfile (Rule 18).
pub const MAX_LOCK_PACKAGES: usize = 4_096;
/// Hard bound on env var rows in one lockfile (Rule 18).
pub const MAX_LOCK_VARS: usize = 1_024;

/// Deterministic environment variable assignment (explicit only; zero ambient inheritance).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct EnvVar<'a> {
    pub key: &'a str,
    pub value: &'a str,
}

/// Shared by the wire codec and shell renderer. Reserve hook state, shell
/// evaluation controls, and loader search paths even for hand-built locks.
/// Apply only trusted configurations. Arbitrary tools can interpret their
/// own environment variables as commands.
pub fn is_valid_env_key(key: &str) -> bool {
    let Some(&first) = key.as_bytes().first() else { return false };
    (first.is_ascii_alphabetic() || first == b'_')
        && key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !key.starts_with("_blaze_")
        && !key.starts_with("BASH_")
        && !key.starts_with("DYLD_")
        && !key.starts_with("LD_")
        && !matches!(key,
            "PATH" | "path" | "fish_user_paths" | "fish_function_path" | "fish_complete_path"
            | "BLAZE_ENV_CACHE" | "_BLAZE_ENV_STATE" | "BLAZE_HOME" | "PROMPT_COMMAND"
            | "BASH_ENV" | "ENV" | "BASHOPTS" | "SHELLOPTS" | "PS0" | "PS1" | "PS2"
            | "PS3" | "PS4" | "PROMPT" | "PROMPT2" | "PROMPT3" | "PROMPT4"
            | "RPROMPT" | "RPROMPT2" | "RPS1" | "RPS2" | "PSVAR" | "psvar"
            | "SPROMPT" | "TIMEFMT" | "IFS" | "ZDOTDIR" | "CDPATH"
            | "FPATH" | "fpath" | "cdpath" | "GLOBIGNORE" | "BASH_XTRACEFD"
            | "HOME" | "PWD" | "OLDPWD" | "RANDOM" | "SRANDOM" | "SECONDS" | "LINENO"
            | "HISTSIZE" | "HISTFILE" | "HISTFILESIZE" | "MAILCHECK" | "TMOUT" | "OPTIND"
            | "COLUMNS" | "LINES" | "SHLVL" | "UID" | "EUID" | "PPID" | "BASHPID"
            | "prev_exit" | "_idx" | "chpwd_functions" | "precmd_functions" | "preexec_functions"
            | "periodic_functions" | "zshaddhistory_functions" | "zshexit_functions"
            | "zsh_directory_name_functions" | "SAVEHIST" | "TIMEOUT" | "KEYTIMEOUT"
            | "PERIOD" | "DIRSTACKSIZE" | "HISTCMD" | "GID" | "EGID"
        )
}

impl EnvVar<'_> {
    pub(crate) fn validate(&self) -> Result<(), EnvError> {
        if !is_valid_env_key(self.key) || self.value.contains('\0') {
            return Err(EnvError::MalformedWireLine {
                line: 0,
                what: "invalid or reserved environment key, or NUL in value",
            });
        }
        Ok(())
    }
}

pub(crate) fn is_safe_relative_path(path: &str) -> bool {
    !path.contains(['\\', ':'])
        && !path.chars().any(char::is_control)
        && path.split('/').all(|part| !matches!(part, "" | "." | ".."))
}

/// A single pinned, cryptographically verified binary/package entry in a `BLZENV01` lockfile.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LockedPkg<'a> {
    pub name: &'a str,
    pub exact_version: &'a str,
    pub target: HostPlatform,
    pub blake3_digest: ArtifactBlake3,
    pub sha256_digest: ArtifactSha256,
    pub slsa_attestation_digest: SlsaAttestationDigest,
    pub cap_manifest_digest: CapManifestDigest,
    pub store_rel_path: &'a str,
}

impl<'a> LockedPkg<'a> {
    /// Checks Rule-74 attestation/digest invariants for a locked entry (no all-zero hashes,
    /// non-empty canonical identifiers, relative store path with no `..` traversal).
    pub fn validate(&self) -> Result<(), EnvError> {
        if !is_safe_relative_path(self.name) || self.name.contains('|')
            || self.exact_version.is_empty() || self.exact_version.contains('|')
            || self.exact_version.chars().any(char::is_control)
        {
            return Err(EnvError::MalformedWireLine {
                line: 0,
                what: "empty or invalid package name or exact_version",
            });
        }
        if self.blake3_digest.is_zero() || self.sha256_digest.is_zero() {
            return Err(EnvError::MissingAttestation { what: "package BLAKE3/SHA-256 digest" });
        }
        if self.slsa_attestation_digest.is_zero() {
            return Err(EnvError::MissingAttestation { what: "SLSA OIDC attestation digest" });
        }
        if self.cap_manifest_digest.is_zero() {
            return Err(EnvError::MissingAttestation { what: ".blzcap capability manifest digest" });
        }
        // Older BLZENV01 writers used the first 16 digits. Accept only the
        // exact digest-derived directory in either layout, never a free path.
        let mut buf = [0u8; 64];
        let digest = self.blake3_digest.0.encode_hex_into(&mut buf);
        let directory = self.store_rel_path.strip_prefix("store/env/")
            .and_then(|rest| rest.strip_suffix("/bin"));
        if directory != Some(digest) && directory != digest.get(..16) {
            return Err(EnvError::MalformedWireLine {
                line: 0,
                what: "store_rel_path does not identify this artifact's store bin directory",
            });
        }
        Ok(())
    }
}

impl<'a> ArenaGuard<'a, LockedPkg<'a>> {
    /// Reserve the known package count before the host verifies individual artifacts.
    pub fn try_reserve_exact(&mut self, arena: &Arena<'a>, additional: usize) -> Result<(), EnvError> {
        with alloc = arena.alloc() {
            self.rows
                .try_reserve_exact(additional)
                .map_err(|_| EnvError::AllocFailed)
        }
    }

    /// Add a package from the host's artifact verification loop.
    pub fn try_push(&mut self, arena: &Arena<'a>, pkg: LockedPkg<'a>) -> Result<(), EnvError> {
        with alloc = arena.alloc() { self.append(pkg) }
    }
}

/// Canonical `BLZENV01` lockfile structure (zero stored allocators).
#[derive(PartialEq, Eq, Debug)]
pub struct EnvLock<'a> {
    pub layer: LayerKind,
    pub manifest_digest: ManifestDigest,
    pub blaze_pin: LockedPkg<'a>,
    pub packages: ArenaGuard<'a, LockedPkg<'a>>,
    pub vars: ArenaGuard<'a, EnvVar<'a>>,
}

impl<'a> EnvLock<'a> {
    /// Sorts packages and vars into deterministic canonical order (Rule 25).
    pub fn canonicalize(&mut self) {
        self.packages
            .as_mut_slice()
            .sort_unstable_by(|a, b| (a.name, a.target).cmp(&(b.name, b.target)));
        self.vars.as_mut_slice().sort_unstable_by(|a, b| a.key.cmp(b.key));
    }
}

/// Rule-74 proof type: can ONLY be minted by [`verify_and_decode_lock`] or
/// [`VerifiedEnvLock::seal`], guaranteeing:
/// 1. `BLZENV01` format and schema version are valid,
/// 2. Blaze pin and every package carry non-zero BLAKE3, SHA-256, SLSA OIDC, and `.blzcap` digests,
/// 3. Packages and env vars are strictly canonicalized,
/// 4. The trailing `lock_digest` matches the exact BLAKE3 of the canonical lockfile body.
#[derive(PartialEq, Eq, Debug)]
pub struct VerifiedEnvLock<'a> {
    lock: EnvLock<'a>,
    digest: LockDigest,
}

impl<'a> VerifiedEnvLock<'a> {
    #[cfg(any(feature = "commands", test))]
    pub(crate) fn validate_manifest(&self, manifest: &RepoEnv<'_>) -> Result<(), EnvError> {
        if self.lock.blaze_pin.cap_manifest_digest != CapProfile::Workspace.default_manifest_digest() {
            return Err(EnvError::MalformedWireLine { line: 5, what: "unexpected Blaze capability profile" });
        }
        self.validate_rows(manifest.blaze_version, manifest.packages.as_slice(), manifest.vars.as_slice())
    }

    #[cfg(any(feature = "commands", test))]
    pub(crate) fn validate_rows(
        &self,
        blaze_version: &str,
        packages: &[PkgSpec<'_>],
        vars: &[EnvVar<'_>],
    ) -> Result<(), EnvError> {
        if !blaze_version.is_empty() && blaze_version != self.lock.blaze_pin.exact_version {
            return Err(EnvError::MalformedWireLine { line: 5, what: "unexpected Blaze version" });
        }
        // The manifest may come from the public builder in insertion order.
        // The sealed rows are sorted and unique. Count each match only once.
        if self.lock.packages.len() != packages.len() || self.lock.vars.len() != vars.len() {
            return Err(EnvError::MalformedWireLine { line: 0, what: "manifest and lock row counts differ" });
        }
        let mut matched = [0u64; MAX_LOCK_PACKAGES / 64];
        for spec in packages {
            let rows = self.lock.packages.as_slice();
            let index = rows.binary_search_by(|pkg| {
                (pkg.name, pkg.target).cmp(&(spec.name, spec.target))
            }).map_err(|_| EnvError::MissingAttestation { what: "manifest package and target" })?;
            let bit = 1u64 << (index % 64);
            let word = matched.get_mut(index / 64).ok_or(EnvError::BoundsExceeded {
                what: "lockfile packages",
                limit: MAX_LOCK_PACKAGES,
            })?;
            let row = rows.get(index).ok_or(EnvError::MissingAttestation {
                what: "manifest package and target",
            })?;
            let digest = row.cap_manifest_digest;
            let profile_matches = match spec.cap_profile {
                // Sealing already rejected zero. Custom has no default digest.
                CapProfile::Custom => [
                    CapProfile::ReadOnly, CapProfile::Workspace, CapProfile::Net, CapProfile::Full,
                ].iter().all(|profile| digest != profile.default_manifest_digest()),
                CapProfile::ReadOnly | CapProfile::Workspace | CapProfile::Net | CapProfile::Full => {
                    digest == spec.cap_profile.default_manifest_digest()
                }
            };
            if *word & bit != 0 || row.exact_version != spec.version_req
                || !profile_matches
            {
                return Err(EnvError::MalformedWireLine {
                    line: 0,
                    what: "duplicate package or unexpected package version or capability profile",
                });
            }
            *word |= bit;
        }
        // Both builders upsert by key and the lock has unique keys.
        for var in vars {
            if self.lock.vars.as_slice().binary_search(var).is_err() {
                return Err(EnvError::MalformedWireLine { line: 0, what: "environment differs from manifest" });
            }
        }
        Ok(())
    }

    /// Validates, canonicalizes, and seals `lock` into a Rule-74 [`VerifiedEnvLock`] proof.
    pub fn seal(mut lock: EnvLock<'a>, arena: Arena<'a>) -> Result<VerifiedEnvLock<'a>, EnvError> {
        // Keep the CLI's arena argument. Streaming the body needs no scratch allocation.
        let _ = arena;
        if lock.packages.len() > MAX_LOCK_PACKAGES {
            return Err(EnvError::BoundsExceeded {
                what: "lockfile packages",
                limit: MAX_LOCK_PACKAGES,
            });
        }
        if lock.vars.len() > MAX_LOCK_VARS {
            return Err(EnvError::BoundsExceeded {
                what: "lockfile env vars",
                limit: MAX_LOCK_VARS,
            });
        }
        if lock.manifest_digest.is_zero() {
            return Err(EnvError::MalformedWireLine { line: 4, what: "zero manifest digest" });
        }
        lock.blaze_pin.validate()?;
        if lock.blaze_pin.name != "blaze" {
            return Err(EnvError::MalformedWireLine { line: 5, what: "invalid Blaze pin name" });
        }
        for pkg in lock.packages.as_slice() {
            pkg.validate()?;
        }
        for var in lock.vars.as_slice() {
            var.validate()?;
        }
        lock.canonicalize();
        if lock.packages.as_slice().windows(2).any(|pair| {
            matches!(pair, [a, b] if a.name == b.name && a.target == b.target)
        }) {
            return Err(EnvError::MalformedWireLine { line: 0, what: "duplicate package and target" });
        }
        if lock.vars.as_slice().windows(2).any(|pair| matches!(pair, [a, b] if a.key == b.key)) {
            return Err(EnvError::MalformedWireLine { line: 0, what: "duplicate environment key" });
        }
        let digest = compute_lock_body_digest(|out| write_lock_body(&lock, out));
        Ok(VerifiedEnvLock { lock, digest })
    }

    /// Borrowed canonical lockfile data.
    #[inline]
    pub fn lock(&self) -> &EnvLock<'a> {
        &self.lock
    }

    /// Verified integrity digest covering the entire canonical `BLZENV01` body.
    #[inline]
    pub const fn lock_digest(&self) -> LockDigest {
        self.digest
    }
}

struct Seal(blaze_blake3::Hasher);

impl Put for Seal {
    fn put_str(&mut self, text: &str) {
        self.0.update(text.as_bytes());
    }
}

/// Computes the domain-separated BLAKE3 integrity digest of a canonical `BLZENV01` body.
fn compute_lock_body_digest(write: impl FnOnce(&mut Seal)) -> LockDigest {
    let mut seal = Seal(blaze_blake3::Hasher::new_derive_key("blaze-env BLZENV01 seal v1"));
    write(&mut seal);
    LockDigest::from_bytes(seal.0.finalize())
}

// Both sealing and encoding use the same writer. Sealing never materializes a second body.
fn write_lock_body<P: Put + ?Sized>(lock: &EnvLock<'_>, out: &mut P) {
    out.str(LOCK_MAGIC).byte(b'\n');
    out.str("version=").int(LOCK_VERSION).byte(b'\n');
    out.str("layer=").show(&lock.layer).byte(b'\n');
    out.str("manifest=").show(&lock.manifest_digest).byte(b'\n');
    write_pkg_row(out, "blaze=", &lock.blaze_pin);
    for pkg in lock.packages.as_slice() {
        write_pkg_row(out, "pkg=", pkg);
    }
    for var in lock.vars.as_slice() {
        out.str("var=").str(var.key).byte(b'=');
        write_escaped_field(out, var.value);
        out.byte(b'\n');
    }
}

fn write_pkg_row<P: Put + ?Sized>(out: &mut P, prefix: &str, pkg: &LockedPkg<'_>) {
    out.str(prefix)
        .str(pkg.name)
        .byte(b'|')
        .str(pkg.exact_version)
        .byte(b'|')
        .show(&pkg.target)
        .byte(b'|')
        .show(&pkg.blake3_digest)
        .byte(b'|')
        .show(&pkg.sha256_digest)
        .byte(b'|')
        .show(&pkg.slsa_attestation_digest)
        .byte(b'|')
        .show(&pkg.cap_manifest_digest)
        .byte(b'|')
        .str(pkg.store_rel_path)
        .byte(b'\n');
}

fn write_escaped_field<P: Put + ?Sized>(out: &mut P, value: &str) {
    for ch in value.chars() {
        match ch {
            '\\' => {
                out.str("\\\\");
            }
            '\n' => {
                out.str("\\n");
            }
            '\r' => {
                out.str("\\r");
            }
            _ => {
                out.char(ch);
            }
        }
    }
}

fn unescape_field<'a>(raw: &'a str, line: u32, arena: Arena<'a>) -> Result<&'a str, EnvError> {
    if !raw.contains('\\') {
        return Ok(raw);
    }
    let mut out = LinearGuard::new(String::new(), String::drop_in_bump);
    let mut chars = raw.chars();
    while let Some(next) = chars.next() {
        let ch = if next == '\\' {
            let Some(esc) = chars.next() else {
                return Err(EnvError::MalformedWireLine { line, what: "trailing escape in var value" });
            };
            match esc {
                '\\' => '\\',
                'n' => '\n',
                'r' => '\r',
                _ => {
                    return Err(EnvError::MalformedWireLine {
                        line,
                        what: "unknown escape in var value",
                    });
                }
            }
        } else {
            next
        };
        with alloc = arena.alloc() { out.try_push(ch) }.map_err(|_| EnvError::AllocFailed)?;
    }
    arena.try_put_str(out.as_str()).map_err(|_| EnvError::AllocFailed)
}

/// Encodes a [`VerifiedEnvLock`] into canonical `BLZENV01` UTF-8 text with its trailing integrity seal.
pub fn encode_lock<'a>(verified: &VerifiedEnvLock<'_>, arena: Arena<'a>) -> Result<Encoded<'a>, EnvError> {
    Ok(Encoded(blaze_text::text_in_arena(&arena, |s| {
        write_lock_body(&verified.lock, &mut *s);
        s.str("lock_digest=").show(&verified.digest).byte(b'\n')
    })))
}

/// Parses and verifies a `BLZENV01` lockfile once (Rule 74), refusing tampered digests,
/// malformed lines, or unattested zero digests.
pub fn verify_and_decode_lock<'a>(
    text: &'a str,
    arena: Arena<'a>,
) -> Result<VerifiedEnvLock<'a>, EnvError> {
    // Split body before the trailing `lock_digest=<64-hex>\n` seal line.
    let Some((prefix, tail)) = text.rsplit_once("\nlock_digest=") else {
        // Check if magic is invalid first for the clearest diagnostic.
        if !text.starts_with(LOCK_MAGIC) {
            return Err(EnvError::InvalidLockMagic);
        }
        return Err(EnvError::MalformedWireLine { line: 0, what: "missing trailing `lock_digest=` seal" });
    };
    let body = text.get(..prefix.len() + 1).ok_or(EnvError::MalformedWireLine {
        line: 0,
        what: "missing trailing `lock_digest=` seal",
    })?;
    let seal_line = tail.strip_suffix('\n').unwrap_or(tail);
    let expected_digest = LockDigest::decode_hex(seal_line).ok_or(EnvError::MalformedWireLine {
        line: 0,
        what: "invalid 64-hex `lock_digest` seal",
    })?;

    let mut lines = body.lines().enumerate();
    let Some((_, first)) = lines.next() else {
        return Err(EnvError::InvalidLockMagic);
    };
    if first != LOCK_MAGIC {
        return Err(EnvError::InvalidLockMagic);
    }

    // Verify cryptographic seal over the entire body BEFORE trusting rows (Rule 74).
    let actual_digest = compute_lock_body_digest(|out| out.put_str(body));
    if actual_digest != expected_digest {
        return Err(EnvError::TamperedLockDigest {
            expected: expected_digest,
            actual: actual_digest,
        });
    }

    let mut version_seen = false;
    let mut layer: Option<LayerKind> = None;
    let mut manifest_digest: Option<ManifestDigest> = None;
    let mut blaze_pin: Option<LockedPkg<'a>> = None;
    let mut packages = ArenaGuard::new();
    let mut vars = ArenaGuard::new();

    for (idx, raw_line) in lines {
        let line_no = u32::try_from(idx.saturating_add(1)).unwrap_or(u32::MAX);
        if let Some(v) = raw_line.strip_prefix("version=") {
            let parsed = parse_u32_decimal(v).ok_or(EnvError::MalformedWireLine {
                line: line_no,
                what: "invalid lock version integer",
            })?;
            if parsed != LOCK_VERSION {
                return Err(EnvError::UnsupportedLockVersion { found: parsed });
            }
            version_seen = true;
        } else if let Some(l) = raw_line.strip_prefix("layer=") {
            layer = Some(LayerKind::parse(l).ok_or(EnvError::MalformedWireLine {
                line: line_no,
                what: "unknown layer (expected repo, home, or system)",
            })?);
        } else if let Some(m) = raw_line.strip_prefix("manifest=") {
            manifest_digest = Some(ManifestDigest::decode_hex(m).ok_or(
                EnvError::MalformedWireLine {
                    line: line_no,
                    what: "invalid 64-hex manifest digest",
                },
            )?);
        } else if let Some(row) = raw_line.strip_prefix("blaze=") {
            blaze_pin = Some(parse_pkg_row(row, line_no)?);
        } else if let Some(row) = raw_line.strip_prefix("pkg=") {
            if packages.len() >= MAX_LOCK_PACKAGES {
                return Err(EnvError::BoundsExceeded {
                    what: "lockfile packages",
                    limit: MAX_LOCK_PACKAGES,
                });
            }
            let pkg = parse_pkg_row(row, line_no)?;
            with alloc = arena.alloc() { packages.append(pkg) }?;
        } else if let Some(rest) = raw_line.strip_prefix("var=") {
            if vars.len() >= MAX_LOCK_VARS {
                return Err(EnvError::BoundsExceeded {
                    what: "lockfile env vars",
                    limit: MAX_LOCK_VARS,
                });
            }
            let Some((k, raw_v)) = rest.split_once('=') else {
                return Err(EnvError::MalformedWireLine {
                    line: line_no,
                    what: "expected `var=KEY=VALUE`",
                });
            };
            let v = unescape_field(raw_v, line_no, arena)?;
            with alloc = arena.alloc() { vars.append(EnvVar { key: k, value: v }) }?;
        } else {
            return Err(EnvError::MalformedWireLine {
                line: line_no,
                what: "unrecognized `BLZENV01` record key",
            });
        }
    }

    if !version_seen {
        return Err(EnvError::MalformedWireLine { line: 2, what: "missing `version=` header" });
    }
    let layer = layer.ok_or(EnvError::MalformedWireLine { line: 3, what: "missing `layer=` header" })?;
    let manifest_digest = manifest_digest.ok_or(EnvError::MalformedWireLine {
        line: 4,
        what: "missing `manifest=` digest",
    })?;
    let blaze_pin = blaze_pin.ok_or(EnvError::MalformedWireLine {
        line: 5,
        what: "missing `blaze=` pin",
    })?;

    // A seal over the input alone cannot certify the normalized structure:
    // duplicate headers, alias spellings, or reordered rows change its bytes.
    let lock = EnvLock { layer, manifest_digest, blaze_pin, packages, vars };
    let verified = VerifiedEnvLock::seal(lock, arena)?;
    if verified.lock_digest() != actual_digest {
        return Err(EnvError::MalformedWireLine { line: 0, what: "noncanonical lockfile body" });
    }
    Ok(verified)
}

fn parse_pkg_row<'a>(row: &'a str, line: u32) -> Result<LockedPkg<'a>, EnvError> {
    let mut parts = row.split('|');
    let name = parts
        .next()
        .ok_or(EnvError::MalformedWireLine { line, what: "missing package name" })?;
    let exact_version = parts
        .next()
        .ok_or(EnvError::MalformedWireLine { line, what: "missing exact_version" })?;
    let target_raw = parts
        .next()
        .ok_or(EnvError::MalformedWireLine { line, what: "missing target triple" })?;
    let b3_raw = parts
        .next()
        .ok_or(EnvError::MalformedWireLine { line, what: "missing blake3 digest" })?;
    let sha_raw = parts
        .next()
        .ok_or(EnvError::MalformedWireLine { line, what: "missing sha256 digest" })?;
    let slsa_raw = parts
        .next()
        .ok_or(EnvError::MalformedWireLine { line, what: "missing slsa attestation digest" })?;
    let cap_raw = parts
        .next()
        .ok_or(EnvError::MalformedWireLine { line, what: "missing cap manifest digest" })?;
    let store_rel_path = parts
        .next()
        .ok_or(EnvError::MalformedWireLine { line, what: "missing store_rel_path" })?;
    if parts.next().is_some() {
        return Err(EnvError::MalformedWireLine { line, what: "too many fields in package row" });
    }

    let target = HostPlatform::parse(target_raw).ok_or(EnvError::MalformedWireLine {
        line,
        what: "unknown target triple",
    })?;
    let blake3_digest = ArtifactBlake3::decode_hex(b3_raw).ok_or(EnvError::MalformedWireLine {
        line,
        what: "invalid 64-hex blake3 digest",
    })?;
    let sha256_digest = ArtifactSha256::decode_hex(sha_raw).ok_or(EnvError::MalformedWireLine {
        line,
        what: "invalid 64-hex sha256 digest",
    })?;
    let slsa_attestation_digest = SlsaAttestationDigest::decode_hex(slsa_raw).ok_or(
        EnvError::MalformedWireLine {
            line,
            what: "invalid 64-hex slsa attestation digest",
        },
    )?;
    let cap_manifest_digest = CapManifestDigest::decode_hex(cap_raw).ok_or(
        EnvError::MalformedWireLine {
            line,
            what: "invalid 64-hex cap manifest digest",
        },
    )?;

    Ok(LockedPkg {
        name,
        exact_version,
        target,
        blake3_digest,
        sha256_digest,
        slsa_attestation_digest,
        cap_manifest_digest,
        store_rel_path,
    })
}

fn parse_u32_decimal(raw: &str) -> Option<u32> {
    let mut val: u32 = 0;
    let mut saw = false;
    for &b in raw.as_bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        saw = true;
        val = val.checked_mul(10)?.checked_add(u32::from(b - b'0'))?;
    }
    if saw { Some(val) } else { None }
}

// ===========================================================================
// Strict Git Repository Lockfile Rule (Rule 3: Zero Silent Drift!)
// ===========================================================================

/// Explicit two-variant enum replacing a bare `bool` for Git repo classification (Rule 73).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RepoKind {
    /// Directory is inside a Git repository: `blaze.lock` is MANDATORY when `blaze.rs` exists.
    GitRepo,
    /// Directory is not inside a Git repository.
    NonGitDir,
}

/// Outcome of validating a repository's `blaze.rs` + `blaze.lock` pair.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RepoValidation<'r, 'a> {
    /// No `blaze.rs` present in this directory (fall back to global `~/.blaze/env.lock`).
    NoRepoEnv,
    /// Validated `blaze.rs` matches the sealed `blaze.lock` digest byte-for-byte.
    Locked(&'r VerifiedEnvLock<'a>),
    /// Non-Git local directory with `blaze.rs` and no lockfile yet.
    UnlockedLocal,
}

/// Enforces the STRICT GIT REPO RULE (Rule 3):
/// - Inside a Git repo with `blaze.rs`: **MUST** have `blaze.lock` AND
///   `lock.manifest_digest == blake3(manifest)`!
/// - Missing lockfile -> `Err(EnvError::MissingRepoLockfile)` naming `blaze env lock` / `blaze update`.
/// - Stale lockfile -> `Err(EnvError::StaleRepoLockfile { expected, found })` naming `blaze update`.
/// - Never silently resolves floating versions inside a Git repository!
#[cfg(any(feature = "commands", test))]
pub fn validate_repo_env<'r, 'a>(
    repo_kind: RepoKind,
    manifest: Option<&RepoEnv<'a>>,
    lock: Option<&'r VerifiedEnvLock<'a>>,
) -> Result<RepoValidation<'r, 'a>, EnvError> {
    let Some(manifest) = manifest else {
        return Ok(RepoValidation::NoRepoEnv);
    };
    let expected = manifest.manifest_digest();
    match (repo_kind, lock) {
        (RepoKind::GitRepo, None) => Err(EnvError::MissingRepoLockfile),
        (RepoKind::GitRepo | RepoKind::NonGitDir, Some(verified)) => {
            let found = verified.lock().manifest_digest;
            if found != expected {
                return Err(EnvError::StaleRepoLockfile { expected, found });
            }
            if verified.lock().layer != LayerKind::Repo {
                return Err(EnvError::MalformedWireLine { line: 3, what: "expected repository layer" });
            }
            verified.validate_manifest(manifest)?;
            Ok(RepoValidation::Locked(verified))
        }
        (RepoKind::NonGitDir, None) => Ok(RepoValidation::UnlockedLocal),
    }
}
