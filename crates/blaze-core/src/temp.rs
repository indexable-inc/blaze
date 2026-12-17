//! The one place blaze makes a directory under the system's temporary directory (rule
//! `blaze::tmp_path`): [`TempDir`], a directory of its own that is
//! removed with all it holds when it drops, so a test's home or a probe's scratch never
//! outlives what made it. Nothing else names `/tmp`, `/private/tmp`, `/var/tmp` or calls
//! `std::env::temp_dir`: a home left there leaked, and a reboot wiped a round's notes kept
//! there.

use std::{
    env, io,
    path::{Path, PathBuf},
};

/// [`base_in`] and [`platform`]: the temporary directory from values its caller read.
mod given;

pub use given::base_in;
#[cfg(unix)]
pub use given::platform;

/// The system's temporary directory: `TMPDIR` where it is set and not empty, else the
/// platform's ([`platform`]: `/tmp` on Linux, the user's under `/var/folders` on macOS). Only
/// [`TempDir`] and what makes a temporary file next to it read it.
///
/// Ambient (rule 75): reads this process's environment from nowhere. The capability form is
/// [`base_in`] of the `TMPDIR` its caller read from its `Env`. Deleted by batch P5-temp once
/// its callers have moved.
#[allow(clippy::disallowed_methods, reason = "the ambient form's one read of TMPDIR, kept until batch P5-temp")]
pub fn base() -> PathBuf {
    #[cfg(unix)]
    {
        base_in(env::var_os("TMPDIR").as_deref().map(Path::new), &platform())
    }
    #[cfg(not(unix))]
    {
        env::temp_dir()
    }
}

/// A new directory under [`base`], removed with all it holds when this drops.
#[derive(Debug)]
pub struct TempDir {
    path: PathBuf,
}

impl TempDir {
    /// Exclusively create an empty directory with a process id, counter and random suffix.
    /// A collision leaves the existing entry untouched. The prefix must be a filename
    /// fragment without separators, NUL or `..`.
    pub fn new(prefix: &str) -> io::Result<TempDir> {
        TempDir::new_in(&base(), prefix, false)
    }

    /// A new directory as [`TempDir::new`] makes it, for one that will hold a Unix socket:
    /// under `/tmp` where that is a directory, else under [`base`]. A socket's whole path must
    /// fit in its address (104 bytes on macOS, 108 on Linux), which a long `TMPDIR` (macOS's
    /// `/var/folders/...`, a Nix shell's) leaves no room for. Reserve at least nine bytes
    /// on Unix for the separator, socket filename and terminating NUL.
    pub fn for_socket(prefix: &str) -> io::Result<TempDir> {
        let short = Path::new("/tmp");
        match short.is_dir() {
            true => TempDir::new_in(short, prefix, true),
            false => TempDir::new_in(&base(), prefix, true),
        }
    }

    /// [`TempDir::for_socket`] for a test: a failure to make it fails the test, naming the
    /// directory.
    pub fn for_test_socket(prefix: &str) -> TempDir {
        match TempDir::for_socket(prefix) {
            Ok(dir) => dir,
            Err(e) => std::panic::resume_unwind(Box::new_in(
                format!("a test's socket directory: {e}"),
                std::alloc::Global,
            )),
        }
    }

    fn new_in(base: &Path, prefix: &str, compact: bool) -> io::Result<TempDir> {
        Self::new_in_with_nonce(base, prefix, compact, || {
            #[cfg(any(target_os = "linux", target_os = "macos", windows))]
            {
                use std::sync::atomic::{AtomicU64, Ordering};

                #[expect(
                    blaze::process_static,
                    reason = "monotonic per-process temp-dir sequence counter mixed with OS CSPRNG"
                )]
                static MADE: AtomicU64 = AtomicU64::new(0);
                let mut bytes = [0; 8];
                blaze_sys::fill_os_random(&mut bytes)
                    .map_err(|e| named(base, "could not obtain random bytes", io::Error::other(e)))?;
                Ok((MADE.fetch_add(1, Ordering::Relaxed), u64::from_ne_bytes(bytes)))
            }
            #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
            {
                Err(io::Error::new(io::ErrorKind::Unsupported, "no OS random source for TempDir"))
            }
        })
    }

    fn new_in_with_nonce(
        base: &Path,
        prefix: &str,
        compact: bool,
        mut nonce: impl FnMut() -> io::Result<(u64, u64)>,
    ) -> io::Result<TempDir> {
        if prefix.contains(['/', '\\', '\0'])
            || prefix.contains("..")
            || (cfg!(windows) && prefix.contains(':'))
        {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid temporary directory prefix"));
        }
        if !base.is_dir() {
            std::fs::create_dir_all(base).map_err(|e| named(base, "could not be made", e))?;
        }
        for _ in 0..64 {
            let (n, random) = nonce()?;
            let path = if compact {
                let r = random & 0xffff_ffff;
                base.join(format!("{prefix}{n:x}-{r:08x}"))
            } else {
                base.join(format!("{prefix}{}-{n:x}-{random:016x}", std::process::id()))
            };
            #[cfg(unix)]
            if compact && path.as_os_str().len() >= 96 {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "socket directory path too long"));
            }
            #[cfg(unix)]
            let created = {
                use std::os::unix::fs::DirBuilderExt;
                std::fs::DirBuilder::new().mode(0o700).create(&path)
            };
            #[cfg(not(unix))]
            let created = std::fs::create_dir(&path);
            match created {
                Ok(()) => return Ok(TempDir { path }),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(named(&path, "could not be made", e)),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            format!("64 temporary directory names already occupied under {}", base.display()),
        ))
    }

    /// A new directory as [`TempDir::new`] makes it, for a test: a failure to make it fails
    /// the test, naming the directory.
    pub fn for_test(prefix: &str) -> TempDir {
        match TempDir::new(prefix) {
            Ok(dir) => dir,
            Err(e) => std::panic::resume_unwind(Box::new_in(
                format!("a test's directory: {e}"),
                std::alloc::Global,
            )),
        }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    /// `path` joined to the directory.
    pub fn join(&self, path: impl AsRef<Path>) -> PathBuf {
        self.path.join(path)
    }
}

impl AsRef<Path> for TempDir {
    fn as_ref(&self) -> &Path {
        &self.path
    }
}

impl AsRef<std::ffi::OsStr> for TempDir {
    fn as_ref(&self) -> &std::ffi::OsStr {
        self.path.as_os_str()
    }
}

/// The guard reads as the directory's path (`&*dir`, `dir.display()`), so it is passed where a
/// `&Path` is wanted and lives to the end of what made it.
impl core::ops::Deref for TempDir {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        use std::io::Write;

        match std::fs::remove_dir_all(&self.path) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                // Drop may already be unwinding. A failed diagnostic must not panic.
                let _ = writeln!(io::stderr().lock(), "blaze: {} could not be removed: {e}", self.path.display());
            }
        }
    }
}

fn named(path: &Path, what: &str, e: io::Error) -> io::Error {
    io::Error::new(e.kind(), format!("{} {what}: {e}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_collision_leaves_the_existing_directory_intact() {
        let root = TempDir::for_test("temp-collision-");
        let base = root.join("nested/base");
        let first = TempDir::new_in_with_nonce(&base, "dir-", false, || Ok((1, 1))).unwrap();
        let marker = first.join("marker");
        std::fs::write(&marker, b"keep").unwrap();
        let mut attempt = 0;
        let sibling = TempDir::new_in_with_nonce(&base, "dir-", false, || {
            attempt += 1;
            Ok((attempt, attempt))
        })
        .unwrap();
        assert_eq!(attempt, 2);
        assert_ne!(first.path(), sibling.path());
        assert_eq!(sibling.path().parent(), Some(base.as_path()));
        drop(sibling);
        let exhausted = TempDir::new_in_with_nonce(&base, "dir-", false, || Ok((1, 1))).unwrap_err();
        assert_eq!(exhausted.kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(std::fs::read(marker).unwrap(), b"keep");
    }

    #[test]
    fn a_failed_nonce_does_not_create_a_predictable_directory() {
        let root = TempDir::for_test("temp-nonce-");
        let err = TempDir::new_in_with_nonce(root.path(), "dir-", false, || Err(io::Error::other("rng")))
            .unwrap_err();
        assert_eq!(err.to_string(), "rng");
        assert_eq!(std::fs::read_dir(root.path()).unwrap().count(), 0);
    }

    #[test]
    fn invalid_prefixes_are_rejected_before_creating_the_base() {
        let root = TempDir::for_test("temp-prefix-");
        let base = root.join("missing");
        for prefix in ["a/b", "a\\b", "a..b", "a\0b"] {
            assert_eq!(TempDir::new_in(&base, prefix, false).unwrap_err().kind(), io::ErrorKind::InvalidInput);
        }
        assert!(!base.exists());
    }

    #[cfg(unix)]
    #[test]
    fn socket_names_are_compact_and_leave_room_for_a_filename() {
        let dir = TempDir::for_socket("sock-").unwrap();
        let name = dir.file_name().unwrap().to_str().unwrap();
        let (counter, random) = name.strip_prefix("sock-").unwrap().split_once('-').unwrap();
        assert!((1..=16).contains(&counter.len()));
        assert_eq!(random.len(), 8);
        assert!(counter.bytes().chain(random.bytes()).all(|b| b.is_ascii_hexdigit()));
        let err = TempDir::for_socket(&"x".repeat(96)).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    }

    #[cfg(unix)]
    #[test]
    fn a_directory_is_private_at_creation() {
        use std::os::unix::fs::PermissionsExt;

        let dir = TempDir::for_test("temp-private-");
        assert_eq!(dir.path().metadata().unwrap().permissions().mode() & 0o077, 0);
    }

    /// Invariant: a `TempDir` is a new empty directory of its own, and is gone, with what
    /// it held, once dropped.
    #[test]
    fn a_dir_is_fresh_and_gone_once_dropped() {
        let first = TempDir::for_test("blaze-core-temp-");
        let second = TempDir::for_test("blaze-core-temp-");
        assert_ne!(first.path(), second.path());
        assert!(first.path().is_dir());
        assert_eq!(std::fs::read_dir(first.path()).unwrap().count(), 0);
        std::fs::create_dir_all(first.join("a/b")).unwrap();
        std::fs::write(first.join("a/b/c"), b"x").unwrap();
        let path = first.path().to_path_buf();
        drop(first);
        assert!(!path.exists(), "{} outlived its TempDir", path.display());
        assert!(second.path().is_dir());
    }
}
