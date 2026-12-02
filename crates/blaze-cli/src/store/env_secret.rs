//! Per-install 32-byte secret persisted under `<BLAZE_HOME>/env-secret` with strict `0600`
//! permissions (issue #1623).
//!
//! Environment variable values hashed into local store keys/digests (e.g. test `ReadKind::EnvVar`
//! digests) are keyed via BLAKE3 `KEYED_HASH` mode using this per-install secret so an offline
//! attacker with access to the local store cannot confirm candidate secret env-var values against
//! stored digests. The secret is loaded once per command, NEVER logged (`Debug` redacts), and
//! NEVER uploaded to remote or shared caches.

use core::fmt;

use blaze_ids::{ContentId, Hasher};
use bstd::cx::Cx;
use bstd::fs::{Dir, EntryKind, FileMode, FsError, ReadWrite, Unsynced};
use bstd::mem::{Bytes, Frame};
use bstd::path::{Path, PathError};
use bstd::rng::Rng;

/// Exact byte length of `<BLAZE_HOME>/env-secret` (32 bytes = 256-bit BLAKE3 key).
pub const ENV_SECRET_LEN: usize = 32;

/// Per-install 256-bit BLAKE3 key for local environment-variable digests (issue #1623).
///
/// Wrapped as a newtype (rule 73) whose [`fmt::Debug`] always redacts its bytes so secret
/// material can never appear in logs, errors, or panic output.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct EnvSecret([u8; ENV_SECRET_LEN]);

impl fmt::Debug for EnvSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("EnvSecret(<redacted>)")
    }
}

impl EnvSecret {
    /// Constructs an [`EnvSecret`] from 32 secret key bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; ENV_SECRET_LEN]) -> EnvSecret {
        EnvSecret(bytes)
    }

    /// Raw 32-byte key material for BLAKE3 `KEYED_HASH` mode.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; ENV_SECRET_LEN] {
        &self.0
    }

    /// Computes a domain-separated, per-install keyed BLAKE3 digest for an optional environment
    /// variable value (`None` = unset, `Some(b"")` = empty, `Some(v)` = value).
    pub fn hash_env_opt(&self, domain: &'static str, value: Option<&[u8]>) -> [u8; 32] {
        let mut h = Hasher::new_keyed(&self.0, domain);
        h.opt_part(value);
        h.finish().0
    }

    /// Computes a domain-separated, per-install keyed [`ContentId`] for a present environment
    /// variable value.
    #[cfg_attr(not(test), allow(dead_code, reason = "shared keyed-env helper for local store keys"))]
    pub fn hash_env_bytes(&self, domain: &'static str, value: &[u8]) -> ContentId {
        ContentId::keyed_of(&self.0, domain, value)
    }
}

/// Why `<BLAZE_HOME>/env-secret` could not be loaded or created (rule 19: never quotes secret bytes).
#[derive(Debug)]
pub enum EnvSecretError {
    Path(PathError),
    Read(FsError),
    Write(FsError),
    Mode(FsError),
    NotAFile,
    BadLength { got: usize },
    OpenMode { mode: u32 },
}

impl fmt::Display for EnvSecretError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = blaze_paths::home::names::ENV_SECRET;
        match self {
            EnvSecretError::Path(err) => write!(f, "BLAZE_HOME/{name}: invalid path: {err}"),
            EnvSecretError::Read(err) => write!(f, "reading BLAZE_HOME/{name}: {err}"),
            EnvSecretError::Write(err) => write!(f, "writing BLAZE_HOME/{name}: {err}"),
            EnvSecretError::Mode(err) => write!(f, "setting 0600 permissions on BLAZE_HOME/{name}: {err}"),
            EnvSecretError::NotAFile => {
                write!(f, "BLAZE_HOME/{name} is not a regular file; remove it and run again")
            }
            EnvSecretError::BadLength { got } => write!(
                f,
                "BLAZE_HOME/{name} has {got} bytes (expected {ENV_SECRET_LEN}); remove the corrupt file and run again"
            ),
            EnvSecretError::OpenMode { mode } => write!(
                f,
                "BLAZE_HOME/{name} has permissions {mode:04o} (must be 0600, owner-only); fix with `chmod 0600` or remove it and run again"
            ),
        }
    }
}

impl core::error::Error for EnvSecretError {}

/// Loads `<BLAZE_HOME>/env-secret` if present (strictly verifying owner-only `0600` mode and
/// 32-byte length), or atomically generates and persists a new 32-byte `0600` secret using `rng`.
///
/// When creating a new secret, the temporary file is locked to mode `0600` BEFORE any secret bytes
/// are written so the key is never visible to group or others on disk.
pub fn load_or_create(cx: &Cx, home: &Dir<ReadWrite>, rng: &mut Rng, frame: &Frame) -> Result<EnvSecret, EnvSecretError> {
    let path = Path::new(blaze_paths::home::names::ENV_SECRET).map_err(EnvSecretError::Path)?;
    let looked = home.look(cx, &path).map_err(EnvSecretError::Read)?;
    match looked.look.kind {
        EntryKind::File => read_existing(cx, home, &path, looked.mode, frame),
        EntryKind::Gone => create_secret(cx, home, &path, rng, frame),
        EntryKind::Dir | EntryKind::Link | EntryKind::Other | EntryKind::Unknown => Err(EnvSecretError::NotAFile),
    }
}

fn read_existing(cx: &Cx, home: &Dir<ReadWrite>, path: &Path, raw_mode: u32, frame: &Frame) -> Result<EnvSecret, EnvSecretError> {
    let perm_bits = raw_mode & 0o7777;
    if raw_mode != 0 && (perm_bits & 0o077) != 0 {
        return Err(EnvSecretError::OpenMode { mode: perm_bits });
    }
    let mut bytes = Bytes::new_in(frame, "blaze env-secret read");
    home.read_all(cx, path, &mut bytes).map_err(EnvSecretError::Read)?;
    if bytes.as_slice().len() != ENV_SECRET_LEN {
        return Err(EnvSecretError::BadLength { got: bytes.as_slice().len() });
    }
    let mut arr = [0u8; ENV_SECRET_LEN];
    arr.copy_from_slice(bytes.as_slice());
    Ok(EnvSecret(arr))
}

fn create_secret(cx: &Cx, home: &Dir<ReadWrite>, path: &Path, rng: &mut Rng, frame: &Frame) -> Result<EnvSecret, EnvSecretError> {
    let mut secret = [0u8; ENV_SECRET_LEN];
    rng.fill(&mut secret);
    let nonce = rng.next_u64();
    let tmp_name = bstd::mem::format_in!(frame, ".env-secret.{nonce:016x}.tmp");
    let tmp_path = Path::new(tmp_name.as_str()).map_err(EnvSecretError::Path)?;

    // Create empty temp file, lock to 0600 BEFORE writing any secret bytes, then atomically rename.
    let file = home.create(cx, &tmp_path).map_err(EnvSecretError::Write)?;
    let mode_0600 = FileMode::new(0o600).expect("0600 is a valid file mode");
    if let Err(err) = home.set_mode_synced(cx, &tmp_path, mode_0600) {
        let _ = file.close_unsynced(Unsynced::No);
        let _ = home.remove_unsynced(cx, &tmp_path, Unsynced::No);
        return Err(EnvSecretError::Mode(err));
    }
    if let Err(err) = file.write_at_synced(cx, 0, &secret) {
        let _ = file.close_unsynced(Unsynced::No);
        let _ = home.remove_unsynced(cx, &tmp_path, Unsynced::No);
        return Err(EnvSecretError::Write(err));
    }
    if let Err(err) = file.close_synced(cx) {
        let _ = home.remove_unsynced(cx, &tmp_path, Unsynced::No);
        return Err(EnvSecretError::Write(err));
    }
    home.rename_replacing_synced(cx, &tmp_path, path).map_err(EnvSecretError::Write)?;
    Ok(EnvSecret(secret))
}

#[cfg(test)]
mod tests {
    use core::time::Duration;
    use std::sync::Arc;

    use bstd::io::{Io, Limits, NativeWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::path::Path;

    use super::*;

    fn native_home(tag: &str, seed: u64) -> (std::path::PathBuf, Io) {
        let base = std::env::temp_dir().join(std::format!("blaze-env-secret-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let start = base.join("proj");
        let home = base.join("home");
        std::fs::create_dir_all(&start).expect("start");
        std::fs::create_dir_all(&home).expect("home");
        let io = Io::native(NativeWorld {
            root: &start,
            threads: 1,
            env: bstd::env::Vars::given(Vec::new()),
            args: bstd::args::ArgList::given(Vec::new()),
            host_name: Arc::from(""),
            seed: Some(seed),
            above: 0,
            limits: Limits::USUAL,
        })
        .expect("native world");
        (base, io)
    }

    #[test]
    fn creates_strict_0600_secret_and_keys_env_hashes_per_install() {
        let (base_a, io_a) = native_home("install-a", 101);
        let (base_b, io_b) = native_home("install-b", 202);
        let cx_a = io_a.cx(Duration::from_secs(30), TASK_FRAME).expect("cx a");
        let cx_b = io_b.cx(Duration::from_secs(30), TASK_FRAME).expect("cx b");
        let fs_a = io_a.need_fs().expect("fs a");
        let fs_b = io_b.need_fs().expect("fs b");
        let mut rng_a = io_a.need_rng().expect("rng a");
        let mut rng_b = io_b.need_rng().expect("rng b");
        let frame = cx_a.frame();

        let home_a = fs_a
            .home(&cx_a, base_a.join("home").to_str().unwrap(), &Path::new(blaze_paths::ROOT).unwrap())
            .expect("home a");
        let home_b = fs_b
            .home(&cx_b, base_b.join("home").to_str().unwrap(), &Path::new(blaze_paths::ROOT).unwrap())
            .expect("home b");

        // First load creates `<BLAZE_HOME>/env-secret` with strict 0600 permissions.
        let secret_a1 = load_or_create(&cx_a, &home_a, &mut rng_a, &frame).expect("create secret a");
        let secret_path_a = base_a.join("home").join(blaze_paths::home::ENV_SECRET);
        let meta = std::fs::metadata(&secret_path_a).expect("secret file exists");
        assert_eq!(meta.len(), ENV_SECRET_LEN as u64);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            assert_eq!(meta.permissions().mode() & 0o777, 0o600, "env-secret must be strictly 0600");
        }

        // Reloading on the same install yields the exact same secret -> identical keyed digest.
        let secret_a2 = load_or_create(&cx_a, &home_a, &mut rng_a, &frame).expect("reload secret a");
        assert_eq!(secret_a1, secret_a2);
        const DOMAIN: &str = "blaze test env secret 1";
        assert_eq!(
            secret_a1.hash_env_opt(DOMAIN, Some(b"my-api-token")),
            secret_a2.hash_env_opt(DOMAIN, Some(b"my-api-token")),
        );

        // Different install secret + same env value -> different keyed digest.
        let secret_b = load_or_create(&cx_b, &home_b, &mut rng_b, &frame).expect("create secret b");
        assert_ne!(secret_a1, secret_b);
        assert_ne!(
            secret_a1.hash_env_opt(DOMAIN, Some(b"my-api-token")),
            secret_b.hash_env_opt(DOMAIN, Some(b"my-api-token")),
        );

        // Unset vs empty vs value are all distinct.
        let d_none = secret_a1.hash_env_opt(DOMAIN, None);
        let d_empty = secret_a1.hash_env_opt(DOMAIN, Some(b""));
        let d_val = secret_a1.hash_env_opt(DOMAIN, Some(b"1"));
        assert_ne!(d_none, d_empty);
        assert_ne!(d_empty, d_val);
        assert_ne!(d_none, d_val);

        // Debug redacts all secret bytes.
        let dbg = std::format!("{secret_a1:?}");
        assert_eq!(dbg, "EnvSecret(<redacted>)");

        // Widening permissions to 0644 is refused loudly.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(&secret_path_a, std::fs::Permissions::from_mode(0o644)).unwrap();
            let err = load_or_create(&cx_a, &home_a, &mut rng_a, &frame).unwrap_err();
            assert!(matches!(err, EnvSecretError::OpenMode { mode: 0o644 }), "got {err:?}");
            // Restore 0600 and test truncated file refusal.
            std::fs::set_permissions(&secret_path_a, std::fs::Permissions::from_mode(0o600)).unwrap();
            std::fs::write(&secret_path_a, [0u8; 16]).unwrap();
            let err = load_or_create(&cx_a, &home_a, &mut rng_a, &frame).unwrap_err();
            assert!(matches!(err, EnvSecretError::BadLength { got: 16 }), "got {err:?}");
        }

        drop(home_a);
        drop(home_b);
        let _ = std::fs::remove_dir_all(&base_a);
        let _ = std::fs::remove_dir_all(&base_b);
    }
}
