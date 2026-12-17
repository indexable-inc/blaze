//! Per-install 32-byte secret persisted under `<BLAZE_HOME>/env-secret` (issue #1623).
//!
//! Environment variable values hashed into local store keys/digests (e.g. test `ReadKind::EnvVar`
//! digests) are keyed via BLAKE3 `KEYED_HASH` mode using this per-install secret so an offline
//! attacker with access to the local store cannot confirm candidate secret env-var values against
//! stored digests. The secret is loaded once per command, NEVER logged (`Debug` redacts), and
//! NEVER uploaded to remote or shared caches.
//!
//! ## Platform security invariants
//! - **Unix (POSIX):** The temporary file is locked to strict owner-only `0600` permissions via
//!   `Dir::set_mode_synced` BEFORE any secret bytes are written, and every subsequent load refuses
//!   any file whose group or other permission bits (`0o077`) are set.
//! - **Windows (NTFS):** Windows has no POSIX `0600` mode bits (`iocp::files::set_mode` refuses
//!   `0o600` as unsupported, and `iocp::stamp::mode` synthesizes `0o644`/`0o444` strictly from
//!   `FILE_ATTRIBUTE_READONLY`). Privacy is enforced by the inherited NTFS DACL of the
//!   user-private `<BLAZE_HOME>` directory (defaulting to `%LOCALAPPDATA%\blaze` /
//!   `%USERPROFILE%\.blaze`, verified on open by `Fs::private_home` via `GetSecurityInfo` on
//!   `OWNER_SECURITY_INFORMATION | DACL_SECURITY_INFORMATION`).

use core::fmt;

use blaze_ids::Hasher;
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
}

/// Why `<BLAZE_HOME>/env-secret` could not be loaded or created (rule 19: never quotes secret bytes).
#[derive(Debug)]
pub enum EnvSecretError {
    Path(PathError),
    Lock(FsError),
    Unlock { error: FsError, prior: Option<Box<EnvSecretError>> },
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
            EnvSecretError::Lock(err) => write!(f, "locking BLAZE_HOME/{name}.lock: {err}"),
            EnvSecretError::Unlock { error, prior } => {
                if let Some(err) = prior {
                    write!(f, "{err}; ")?;
                }
                write!(f, "unlocking BLAZE_HOME/{name}.lock: {error}")
            }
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

/// Strict owner-only POSIX file mode (`0600`) for `<BLAZE_HOME>/env-secret` on Unix.
const MODE_0600: FileMode = match FileMode::new(0o600) {
    Ok(mode) => mode,
    Err(bstd::fs::ModeError { given: _ }) => loop {},
};

/// Why `env_secret.rs` drops a secondary error on purpose ([`bstd::error::ignored`]).
#[derive(Clone, Copy)]
enum Ignore {
    /// Best-effort close/unlink of the temporary secret file while already returning the primary
    /// `EnvSecretError` from mode-setting, writing, or syncing.
    CleanupAfterFailure,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::CleanupAfterFailure => {
                "cleanup-after-failure: env-secret creation already failed and is returning the primary error; temp-file close/remove cleanup is best-effort"
            }
        }
    }
}

/// Platform permission enforcement policy for `<BLAZE_HOME>/env-secret`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SecretModePolicy {
    /// Unix (POSIX): lock the temp file to `0600` BEFORE writing secret bytes and refuse any
    /// existing file with group/other bits (`0o077`) set.
    Posix0600,
    /// Windows (NTFS): skip POSIX `set_mode_synced(..., 0o600)` (refused by `iocp::files`) and
    /// accept Windows' synthesized `0o644`/`0o444` stamp mode bits on reload; confidentiality is
    /// enforced by the inherited NTFS DACL of user-private `<BLAZE_HOME>` (verified by
    /// `Fs::private_home`).
    WindowsInheritedDacl,
}

impl SecretModePolicy {
    #[inline]
    const fn for_host() -> Self {
        if cfg!(windows) {
            Self::WindowsInheritedDacl
        } else {
            Self::Posix0600
        }
    }
}

/// Loads `<BLAZE_HOME>/env-secret` if present (strictly verifying owner-only `0600` mode on Unix
/// and 32-byte length on all platforms), or atomically generates and persists a new 32-byte
/// secret using `rng`.
///
/// On Unix, the temporary file is locked to mode `0600` BEFORE any secret bytes are written so
/// the key is never visible to group or others on disk. On Windows, the secret is created
/// atomically inside the user-private `<BLAZE_HOME>` directory (verified via `Fs::private_home`'s
/// NTFS owner/DACL check) and inherits its parent directory's DACL without issuing POSIX `chmod`.
pub fn load_or_create(cx: &Cx, home: &Dir<ReadWrite>, rng: &mut Rng, frame: &Frame) -> Result<EnvSecret, EnvSecretError> {
    load_or_create_with_policy(cx, home, rng, frame, SecretModePolicy::for_host())
}

fn load_or_create_with_policy(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    rng: &mut Rng,
    frame: &Frame,
    policy: SecretModePolicy,
) -> Result<EnvSecret, EnvSecretError> {
    let path = Path::new(blaze_paths::home::names::ENV_SECRET).map_err(EnvSecretError::Path)?;
    let load = || {
        let looked = home.look(cx, &path).map_err(EnvSecretError::Read)?;
        match looked.look.kind {
            EntryKind::File => read_existing_with_policy(cx, home, &path, looked.mode, frame, policy).map(Some),
            EntryKind::Gone => Ok(None),
            EntryKind::Dir | EntryKind::Link | EntryKind::Other | EntryKind::Unknown => Err(EnvSecretError::NotAFile),
        }
    };
    if let Some(secret) = load()? {
        return Ok(secret);
    }
    // Lock a stable sibling across the rename. A competing creator may have won while we waited.
    let lock_path = Path::new("env-secret.lock").map_err(EnvSecretError::Path)?;
    let lock = home.lock_exclusive(cx, &lock_path).map_err(EnvSecretError::Lock)?;
    let result = load().and_then(|found| match found {
        Some(secret) => Ok(secret),
        None => create_secret_with_policy(cx, home, &path, rng, frame, policy),
    });
    match lock.unlock(cx) {
        Ok(()) => result,
        Err(error) => Err(EnvSecretError::Unlock { error, prior: result.err().map(Box::new) }),
    }
}

fn read_existing_with_policy(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    path: &Path,
    raw_mode: u32,
    frame: &Frame,
    policy: SecretModePolicy,
) -> Result<EnvSecret, EnvSecretError> {
    if policy == SecretModePolicy::Posix0600 {
        let perm_bits = raw_mode & 0o7777;
        if raw_mode != 0 && (perm_bits & 0o077) != 0 {
            return Err(EnvSecretError::OpenMode { mode: perm_bits });
        }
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

fn create_secret_with_policy(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    path: &Path,
    rng: &mut Rng,
    frame: &Frame,
    policy: SecretModePolicy,
) -> Result<EnvSecret, EnvSecretError> {
    let mut secret = [0u8; ENV_SECRET_LEN];
    rng.fill(&mut secret);
    let nonce = rng.next_u64();
    let tmp_name = blaze_own::text::format(frame, core::format_args!(".env-secret.{nonce:016x}.tmp"));
    let tmp_path = Path::new(tmp_name.as_str()).map_err(EnvSecretError::Path)?;

    // Create empty temp file; on Unix lock to 0600 BEFORE writing any secret bytes, then
    // atomically rename. On Windows the temp file inherits user-private `<BLAZE_HOME>`'s NTFS
    // DACL (verified by `Fs::private_home`) because `iocp::files::set_mode` refuses POSIX 0600.
    let file = home.create(cx, &tmp_path).map_err(EnvSecretError::Write)?;
    if policy == SecretModePolicy::Posix0600 {
        if let Err(err) = home.set_mode_synced(cx, &tmp_path, MODE_0600) {
            if let Err(cleanup) = file.close_unsynced(Unsynced::No) {
                bstd::error::ignored(cleanup, Ignore::CleanupAfterFailure);
            }
            if let Err(cleanup) = home.remove_unsynced(cx, &tmp_path, Unsynced::No) {
                bstd::error::ignored(cleanup, Ignore::CleanupAfterFailure);
            }
            return Err(EnvSecretError::Mode(err));
        }
    }
    if let Err(err) = file.write_at_synced(cx, 0, &secret) {
        if let Err(cleanup) = file.close_unsynced(Unsynced::No) {
            bstd::error::ignored(cleanup, Ignore::CleanupAfterFailure);
        }
        if let Err(cleanup) = home.remove_unsynced(cx, &tmp_path, Unsynced::No) {
            bstd::error::ignored(cleanup, Ignore::CleanupAfterFailure);
        }
        return Err(EnvSecretError::Write(err));
    }
    if let Err(err) = file.close_synced(cx) {
        if let Err(cleanup) = home.remove_unsynced(cx, &tmp_path, Unsynced::No) {
            bstd::error::ignored(cleanup, Ignore::CleanupAfterFailure);
        }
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

    use bstd::fs::{FileMode, Unsynced};
    #[cfg(unix)]
    use super::MODE_0600;
    use super::{ENV_SECRET_LEN, EnvSecretError, SecretModePolicy, load_or_create, load_or_create_with_policy};

    fn native_home(tag: &str, seed: u64) -> Result<(std::path::PathBuf, Io), String> {
        let base = std::env::temp_dir().join(std::format!("blaze-env-secret-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let start = base.join("proj");
        let home = base.join("home");
        std::fs::create_dir_all(&start).map_err(|e| std::format!("start: {e:?}"))?;
        std::fs::create_dir_all(&home).map_err(|e| std::format!("home: {e:?}"))?;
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
        .map_err(|e| std::format!("native world: {e:?}"))?;
        Ok((base, io))
    }

    #[test]
    fn creates_strict_0600_secret_and_keys_env_hashes_per_install() -> Result<(), String> {
        let (base_a, io_a) = native_home("install-a", 101)?;
        let (base_b, io_b) = native_home("install-b", 202)?;
        let cx_a = io_a.cx(Duration::from_secs(30), TASK_FRAME).map_err(|e| std::format!("cx a: {e:?}"))?;
        let cx_b = io_b.cx(Duration::from_secs(30), TASK_FRAME).map_err(|e| std::format!("cx b: {e:?}"))?;
        let fs_a = io_a.need_fs().map_err(|e| std::format!("fs a: {e:?}"))?;
        let fs_b = io_b.need_fs().map_err(|e| std::format!("fs b: {e:?}"))?;
        let mut rng_a = io_a.need_rng().map_err(|e| std::format!("rng a: {e:?}"))?;
        let mut rng_b = io_b.need_rng().map_err(|e| std::format!("rng b: {e:?}"))?;
        let frame = cx_a.frame();

        let root = Path::new(blaze_paths::ROOT).map_err(|e| std::format!("home root: {e:?}"))?;
        let home_a = fs_a
            .home(&cx_a, base_a.join("home").to_str().ok_or("non-UTF-8 home")?, &root)
            .map_err(|e| std::format!("home a: {e:?}"))?;
        let home_b = fs_b
            .home(&cx_b, base_b.join("home").to_str().ok_or("non-UTF-8 home")?, &root)
            .map_err(|e| std::format!("home b: {e:?}"))?;

        // First load creates `<BLAZE_HOME>/env-secret` with strict 0600 permissions.
        let secret_a1 = load_or_create(&cx_a, &home_a, &mut rng_a, &frame).map_err(|e| std::format!("create secret a: {e:?}"))?;
        let secret_path_a = base_a.join("home").join(blaze_paths::home::ENV_SECRET);
        let meta = std::fs::metadata(&secret_path_a).map_err(|e| std::format!("secret file exists: {e:?}"))?;
        assert_eq!(meta.len(), bstd::int::Cast::<usize, u64>::widen(ENV_SECRET_LEN));
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            assert_eq!(meta.permissions().mode() & 0o777, 0o600, "env-secret must be strictly 0600");
        }

        // Reloading on the same install yields the exact same secret -> identical keyed digest.
        let secret_a2 = load_or_create(&cx_a, &home_a, &mut rng_a, &frame).map_err(|e| std::format!("reload secret a: {e:?}"))?;
        assert_eq!(secret_a1, secret_a2);
        const DOMAIN: &str = "blaze test env secret 1";
        assert_eq!(
            secret_a1.hash_env_opt(DOMAIN, Some(b"my-api-token")),
            secret_a2.hash_env_opt(DOMAIN, Some(b"my-api-token")),
        );

        // Different install secret + same env value -> different keyed digest.
        let secret_b = load_or_create(&cx_b, &home_b, &mut rng_b, &frame).map_err(|e| std::format!("create secret b: {e:?}"))?;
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

        // Widening permissions to 0644 is refused loudly on Unix.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(&secret_path_a, std::fs::Permissions::from_mode(0o644)).map_err(|e| std::format!("{e:?}"))?;
            let err = load_or_create(&cx_a, &home_a, &mut rng_a, &frame).err().ok_or("invalid secret accepted")?;
            assert!(matches!(err, EnvSecretError::OpenMode { mode: 0o644 }), "got {err:?}");
            // Restore 0600 before testing truncated file refusal below.
            std::fs::set_permissions(&secret_path_a, std::fs::Permissions::from_mode(0o600)).map_err(|e| std::format!("{e:?}"))?;
        }
        // Truncated secret file is refused on every platform.
        let secret_rel = Path::new(blaze_paths::home::names::ENV_SECRET).map_err(|e| std::format!("env-secret path: {e:?}"))?;
        home_a
            .publish_synced(&cx_a, &secret_rel, bstd::fs::Content::bytes(&[0u8; 16]))
            .map_err(|e| std::format!("write truncated secret: {e:?}"))?;
        #[cfg(unix)]
        home_a
            .set_mode_synced(&cx_a, &secret_rel, MODE_0600)
            .map_err(|e| std::format!("restore 0600 on truncated secret: {e:?}"))?;
        let err = load_or_create(&cx_a, &home_a, &mut rng_a, &frame).err().ok_or("invalid secret accepted")?;
        assert!(matches!(err, EnvSecretError::BadLength { got: 16 }), "got {err:?}");

        drop(home_a);
        drop(home_b);
        let _ = std::fs::remove_dir_all(&base_a);
        let _ = std::fs::remove_dir_all(&base_b);
        Ok(())
    }

    #[test]
    fn windows_policy_skips_posix_chmod_and_accepts_synthesized_ntfs_modes() -> Result<(), String> {
        let io = Io::sim(77);
        let cx = io.cx(Duration::from_secs(30), TASK_FRAME).map_err(|e| std::format!("sim cx: {e:?}"))?;
        let fs = io.need_fs().map_err(|e| std::format!("sim fs: {e:?}"))?;
        let mut rng = io.need_rng().map_err(|e| std::format!("sim rng: {e:?}"))?;
        let frame = cx.frame();
        let home = fs.root();
        let secret_path = Path::new(blaze_paths::home::names::ENV_SECRET).map_err(|e| std::format!("env-secret path: {e:?}"))?;

        // Windows policy creates a 32-byte secret atomically WITHOUT issuing `set_mode_synced(..., 0o600)`.
        let created = load_or_create_with_policy(&cx, &home, &mut rng, &frame, SecretModePolicy::WindowsInheritedDacl)
            .map_err(|e| std::format!("windows policy creates env-secret: {e:?}"))?;
        let created_mode = home.look(&cx, &secret_path).map_err(|e| std::format!("look env-secret: {e:?}"))?.mode & 0o7777;
        assert_ne!(
            created_mode, 0o600,
            "Windows policy must not call set_mode_synced(..., 0o600), which iocp::files refuses"
        );

        // Windows `iocp::stamp::mode` always synthesizes 0o644 (writable) or 0o444 (read-only).
        // Windows policy reloads cleanly under both, while Posix0600 refuses 0o644 loudly.
        home.set_mode_synced(&cx, &secret_path, FileMode::FILE).map_err(|e| std::format!("set sim mode 0o644: {e:?}"))?;
        let reloaded_rw = load_or_create_with_policy(&cx, &home, &mut rng, &frame, SecretModePolicy::WindowsInheritedDacl)
            .map_err(|e| std::format!("windows policy reloads 0o644 synthesized stamp: {e:?}"))?;
        assert_eq!(created, reloaded_rw);

        let posix_err = load_or_create_with_policy(&cx, &home, &mut rng, &frame, SecretModePolicy::Posix0600)
            .err().ok_or("unix policy must still refuse 0o644")?;
        assert!(matches!(posix_err, EnvSecretError::OpenMode { mode: 0o644 }), "got {posix_err:?}");

        let mode_0444 = FileMode::new(0o444).map_err(|e| std::format!("0444 is valid mode: {e:?}"))?;
        home.set_mode_synced(&cx, &secret_path, mode_0444).map_err(|e| std::format!("set sim mode 0o444: {e:?}"))?;
        let reloaded_ro = load_or_create_with_policy(&cx, &home, &mut rng, &frame, SecretModePolicy::WindowsInheritedDacl)
            .map_err(|e| std::format!("windows policy reloads 0o444 read-only synthesized stamp: {e:?}"))?;
        assert_eq!(created, reloaded_ro);

        // Windows policy still enforces exact 32-byte length and rejects non-files.
        home.publish_synced(&cx, &secret_path, bstd::fs::Content::bytes(&[0x5Au8; 16])).map_err(|e| std::format!("write truncated: {e:?}"))?;
        let bad_len = load_or_create_with_policy(&cx, &home, &mut rng, &frame, SecretModePolicy::WindowsInheritedDacl)
            .err().ok_or("truncated secret must be refused")?;
        assert!(matches!(bad_len, EnvSecretError::BadLength { got: 16 }), "got {bad_len:?}");

        home.remove_unsynced(&cx, &secret_path, Unsynced::No).map_err(|e| std::format!("remove file: {e:?}"))?;
        home.make_dir_synced(&cx, &secret_path).map_err(|e| std::format!("make dir at env-secret: {e:?}"))?;
        let not_file = load_or_create_with_policy(&cx, &home, &mut rng, &frame, SecretModePolicy::WindowsInheritedDacl)
            .err().ok_or("directory at env-secret must be refused")?;
        assert!(matches!(not_file, EnvSecretError::NotAFile), "got {not_file:?}");
        Ok(())
    }

    #[test]
    fn host_policy_matches_target_os() {
        #[cfg(windows)]
        assert!(SecretModePolicy::for_host() == SecretModePolicy::WindowsInheritedDacl);
        #[cfg(not(windows))]
        assert!(SecretModePolicy::for_host() == SecretModePolicy::Posix0600);
    }
}
