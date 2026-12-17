//! Shared process fixtures. Each integration crate declares `pub mod support;` so it can
//! use a subset of this API without suppressing dead-code diagnostics.

#[cfg(unix)]
use std::os::unix::fs::MetadataExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// Claim a new directory without deleting another invocation's files, even on PID reuse.
pub fn fresh_dir(parent: &Path, test: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    std::fs::create_dir_all(parent).unwrap_or_else(|error| panic!("making {}: {error}", parent.display()));
    loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let base = parent.join(format!("blaze-cli-{test}-{}-{id}", std::process::id()));
        match std::fs::create_dir(&base) {
            Ok(()) => return base,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(error) => panic!("making {}: {error}", base.display()),
        }
    }
}

/// The invoking user's Blaze root before the child gets its isolated environment.
fn owner_blaze_home() -> Option<PathBuf> {
    std::env::var_os(blaze_paths::env_vars::BLAZE_HOME)
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os(blaze_paths::env_vars::HOME)
                .filter(|value| !value.is_empty())
                .map(|home| PathBuf::from(home).join(blaze_paths::home::ROOT))
        })
}

/// A fresh folder for one test, holding `home/` (the `HOME` the
/// process is given) and whatever the test copies beside it. Nothing a test starts reads or
/// writes the real `~/.blaze` (2026-11-16: this test wrote a 24 MB pack into the owner's
/// `~/.blaze/shared` at every run, and failed on what other runs had left there). The
/// read-only toolchain shelf, when available, is linked into `<home>/.blaze/toolchain`.
pub fn fresh_home_guard(test: &str, with_shelf: bool) -> TempDir {
    let real = if with_shelf {
        owner_blaze_home().map(|root| root.join(blaze_paths::home::names::TOOLCHAIN)).filter(|shelf| shelf.is_dir())
    } else {
        None
    };
    let parent = std::env::temp_dir();
    #[cfg(unix)]
    let parent = if let Some(shelf) = &real {
        let source = shelf.metadata().unwrap_or_else(|error| panic!("stat {}: {error}", shelf.display()));
        let tmp = parent.metadata().unwrap_or_else(|error| panic!("stat {}: {error}", parent.display()));
        if source.dev() == tmp.dev() {
            parent
        } else {
            shelf.with_file_name("test-tmp")
        }
    } else {
        parent
    };
    let base = TempDir(fresh_dir(&parent, test));
    let home = base.path().join("home");
    std::fs::create_dir_all(&home).unwrap_or_else(|error| panic!("making {}: {error}", home.display()));
    if let Some(real) = real {
        let shelf = home.join(blaze_paths::home::TOOLCHAIN);
        // A work list of folders, not recursion: each folder made, its files linked.
        let mut folders = vec![(real, shelf)];
        while let Some((from, to)) = folders.pop() {
            std::fs::create_dir_all(&to).unwrap_or_else(|error| panic!("making {}: {error}", to.display()));
            for entry in std::fs::read_dir(&from).unwrap_or_else(|error| panic!("listing the shelf's {}: {error}", from.display())) {
                let entry = entry.unwrap_or_else(|error| panic!("listing {}: {error}", from.display()));
                let kind = entry.file_type().unwrap_or_else(|error| panic!("stat {}: {error}", entry.path().display()));
                let (path, at) = (entry.path(), to.join(entry.file_name()));
                if kind.is_dir() {
                    folders.push((path, at));
                    continue;
                }
                #[cfg(unix)]
                if kind.is_symlink() {
                    let target = std::fs::read_link(&path).unwrap_or_else(|error| panic!("reading link {}: {error}", path.display()));
                    std::os::unix::fs::symlink(&target, &at).unwrap_or_else(|error| panic!("linking {}: {error}", at.display()));
                    continue;
                }
                if let Err(error) = std::fs::hard_link(&path, &at) {
                    #[cfg(unix)]
                    if error.raw_os_error() != Some(i32::from(blaze_sys::Errno::XDev.raw())) {
                        panic!("hard-linking the shelf's {} at {}: {error}", path.display(), at.display());
                    }
                    std::fs::copy(&path, &at).unwrap_or_else(|copy_err| {
                        panic!("copying {} to {} after hard-link failure ({error}): {copy_err}", path.display(), at.display())
                    });
                }
            }
        }
    }
    base
}

#[must_use]
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        if self.0.as_os_str().is_empty() {
            return; // fresh_home transferred ownership to its caller.
        }
        if let Err(error) = std::fs::remove_dir_all(self.path()) {
            if std::thread::panicking() {
                eprintln!("removing {} during unwind: {error}", self.path().display());
            } else {
                panic!("removing {}: {error}", self.path().display());
            }
        }
    }
}

/// For callers that manage cleanup themselves or keep a failed checkout for inspection.
pub fn fresh_home(test: &str, with_shelf: bool) -> PathBuf {
    let mut guard = fresh_home_guard(test, with_shelf);
    std::mem::take(&mut guard.0)
}

#[track_caller]
pub fn assert_exited_code(code: Option<i32>, expected: i32, detail: &str) {
    assert_eq!(code, Some(expected), "{detail}");
}

#[track_caller]
pub fn assert_exited_ok(code: Option<i32>, detail: &str) {
    assert_exited_code(code, 0, detail);
}

#[track_caller]
pub fn assert_exited_nonzero(code: Option<i32>, detail: &str) {
    assert!(code.is_some_and(|value| value != 0), "expected a nonzero exit code, got {code:?}: {detail}");
}

/// A child can fill either pipe while the parent polls. Give each stream a file
/// and close the parent's write handles before waiting for the child.
/// Growth on either stream restarts the idle deadline. While metadata is
/// unavailable, allow ten idle intervals since the last observed growth.
#[track_caller]
pub fn run_with_deadline(mut command: Command, label: &str, deadline: Duration) -> Output {
    let logs = TempDir(fresh_dir(&std::env::temp_dir(), "output"));
    let stdout = logs.path().join("stdout");
    let stderr = logs.path().join("stderr");
    let create = |path: &Path| std::fs::File::create(path).unwrap_or_else(|error| panic!("{label}: creating {}: {error}", path.display()));
    command.stdin(Stdio::null()).stdout(create(&stdout)).stderr(create(&stderr));
    let mut child = command.spawn().unwrap_or_else(|error| panic!("{label}: spawning: {error}"));
    drop(command);
    let started = Instant::now();
    let mut last_growth = started;
    let (mut out_bytes, mut err_bytes) = (0, 0); // Both files were created empty.
    let mut missing = false;
    let mut poll_error = None;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) => poll_error = None,
            Err(error) => {
                if poll_error.is_none() {
                    eprintln!("{label}: polling child: {error}");
                }
                poll_error = Some(error);
            }
        }
        let mut incomplete = false;
        let mut grew = false;
        for (path, bytes) in [(&stdout, &mut out_bytes), (&stderr, &mut err_bytes)] {
            match path.metadata() {
                Ok(meta) => {
                    grew |= meta.len() > *bytes;
                    *bytes = meta.len();
                }
                Err(error) => {
                    if !missing {
                        eprintln!("{label}: reading metadata for {}: {error}", path.display());
                    }
                    incomplete = true;
                }
            }
        }
        missing = incomplete;
        if grew {
            last_growth = Instant::now();
        }
        let idle = last_growth.elapsed();
        let limit = if missing { deadline.saturating_mul(10) } else { deadline };
        if grew || idle < limit {
            std::thread::sleep(Duration::from_millis(5));
            continue;
        }
        let failure = format!(
            "no observed output growth for {idle:?} (limit {limit:?}, elapsed {:?}, \
             last stdout {out_bytes} bytes, stderr {err_bytes} bytes, metadata missing: {missing}, poll error: {poll_error:?})",
            started.elapsed()
        );
        // Even if the child exited between the poll and kill, it still needs reaping.
        let killed = child.kill();
        let reaped = child.wait();
        panic!("{label}: {failure}, kill: {killed:?}, wait: {reaped:?}");
    };
    let read = |path: &Path| std::fs::read(path).unwrap_or_else(|error| panic!("{label}: reading {}: {error}", path.display()));
    Output { status, stdout: read(&stdout), stderr: read(&stderr) }
}
