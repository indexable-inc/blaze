//! What blaze-cli's process tests share (tests/run_output.rs, tests/command_rungs.rs): the
//! scratch home a started `blaze` is given. One home for it, so no test makes a second.

#[cfg(unix)]
use std::os::unix::fs::MetadataExt as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Claim a new directory without deleting another invocation's files, even on PID reuse.
pub(super) fn fresh_dir(parent: &Path, test: &str) -> PathBuf {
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
pub(super) fn owner_blaze_home() -> Option<PathBuf> {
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
pub(super) fn fresh_home(test: &str, with_shelf: bool) -> PathBuf {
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
    let base = fresh_dir(&parent, test);
    let home = base.join("home");
    std::fs::create_dir_all(&home).expect("the temporary home");
    if let Some(real) = real {
        let shelf = home.join(blaze_paths::home::TOOLCHAIN);
        // A work list of folders, not recursion: each folder made, its files linked.
        let mut folders = vec![(real, shelf)];
        while let Some((from, to)) = folders.pop() {
            std::fs::create_dir_all(&to).unwrap_or_else(|error| panic!("making {}: {error}", to.display()));
            for entry in std::fs::read_dir(&from).unwrap_or_else(|error| panic!("listing the shelf's {}: {error}", from.display())) {
                let entry = entry.expect("a shelf entry");
                let kind = entry.file_type().expect("a shelf entry's kind");
                let (path, at) = (entry.path(), to.join(entry.file_name()));
                if kind.is_dir() {
                    folders.push((path, at));
                    continue;
                }
                #[cfg(unix)]
                if kind.is_symlink() {
                    let target = std::fs::read_link(&path).expect("a shelf link's target");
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
