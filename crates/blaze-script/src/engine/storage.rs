//! Daemon homes, store cloning, work directories and build paths.

use std::{
    path::{Path, PathBuf},
    sync::atomic::{AtomicU32, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use super::{Fault, failed, os_at, os_error_name, shown};

/// Where the daemon of one home keeps everything, by the daemon's own rule (storelib.Layout,
/// which states where each is decided).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Layout {
    pub home: PathBuf,
    pub socket: PathBuf,
    pub state: PathBuf,
    pub store: PathBuf,
    pub lock: PathBuf,
    pub log: PathBuf,
    pub profile: PathBuf,
    pub builds: PathBuf,
    pub sources: PathBuf,
}

/// The one place a script lays out a daemon's home.
pub fn layout(home: &Path) -> Layout {
    let state = home.to_owned();
    Layout {
        home: home.to_owned(),
        socket: home.join("v2.sock"),
        store: state.join(blaze_paths::home::names::STORE),
        lock: state.join("serve.lock"),
        log: state.join("serve.log"),
        profile: state.join("profile"),
        builds: home.join("build"),
        sources: home.join(blaze_paths::home::names::SOURCES),
        state,
    }
}

/// Where the daemon of `home` keeps its store, and reads no other.
pub fn store_of(home: &Path) -> PathBuf {
    layout(home).store
}

/// `shutil.copytree(source, target, symlinks=True)`: a link copied as a link.
fn copy_tree(source: &Path, target: &Path) -> std::io::Result<()> {
    let mut pending = vec![(source.to_owned(), target.to_owned())];
    while let Some((from, into)) = pending.pop() {
        std::fs::create_dir(&into)?;
        let mut entries: Vec<_> = std::fs::read_dir(&from)?.collect::<Result<_, _>>()?;
        entries.sort_by_key(std::fs::DirEntry::file_name);
        for entry in entries {
            let kind = entry.file_type()?;
            let to = into.join(entry.file_name());
            if kind.is_symlink() {
                let link = std::fs::read_link(entry.path())?;
                #[cfg(unix)]
                std::os::unix::fs::symlink(&link, &to)?;
                #[cfg(windows)]
                {
                    use std::os::windows::fs::{FileTypeExt, symlink_dir, symlink_file};
                    if kind.is_symlink_dir() {
                        symlink_dir(&link, &to)?;
                    } else {
                        symlink_file(&link, &to)?;
                    }
                }
            } else if kind.is_dir() {
                pending.push((entry.path(), to));
            } else if kind.is_file() {
                std::fs::copy(entry.path(), &to)?;
            } else {
                return Err(std::io::Error::other(format!("special file in store: {}", entry.path().display())));
            }
        }
    }
    Ok(())
}

/// The store of `home` made a copy of the store directory `source`, or with None emptied, before
/// the daemon of `home` starts. A `source` that is no directory is a `Failed` naming it.
pub fn seed_store(source: Option<&Path>, home: &Path) -> Result<(), Fault> {
    validate_home(home)?;
    let store = store_of(home);
    let Some(source) = source else { return remove_tree(&store) };
    let source = std::fs::canonicalize(source).map_err(os_at(source))?;
    if !source.is_dir() {
        return failed(format!("seeding the store of the home {}: no store directory {}", shown(home), shown(&source)));
    }
    make_dirs(home, true).map_err(os_at(home))?;
    let real_home = std::fs::canonicalize(home).map_err(os_at(home))?;
    let destination = store_of(&real_home);
    if source.starts_with(&destination) || destination.starts_with(&source) {
        return failed(format!("store source {} overlaps {}", shown(&source), shown(&destination)));
    }
    // Resolve an existing destination too, including filesystem case aliases.
    match std::fs::canonicalize(&store) {
        Ok(real) => {
            if source.starts_with(&real) || real.starts_with(&source) {
                return failed(format!("store source {} overlaps {}", shown(&source), shown(&real)));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(Fault::os(&e, &store)),
    }
    remove_tree(&store)?;
    copy_tree(&source, &store).map_err(os_at(&source))
}

/// `path` removed with all it holds. One that is not there is removed already; any other
/// error is said, never left to be found as a stale store or home by the next step.
pub(super) fn remove_tree(path: &Path) -> Result<(), Fault> {
    match std::fs::remove_dir_all(path) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => Err(Fault::os(&e, path)),
        Ok(()) | Err(_) => Ok(()),
    }
}

/// The file `path` removed; one that is not there is removed already, any other error is said.
pub(super) fn remove_file_if_there(path: &Path) -> std::io::Result<()> {
    match std::fs::remove_file(path) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => Err(e),
        Ok(()) | Err(_) => Ok(()),
    }
}

/// `Path.mkdir(parents=True, exist_ok=exist_ok, mode=0o700)`: the last directory with mode 0700.
pub(super) fn make_dirs(path: &Path, exist_ok: bool) -> std::io::Result<()> {
    if path.is_dir() {
        return if exist_ok { Ok(()) } else { Err(std::io::Error::from_raw_os_error(17)) };
    }
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)?;
        }
    }
    let mut builder = std::fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    match builder.create(path) {
        Err(_) if exist_ok && path.is_dir() => Ok(()),
        other => other,
    }
}

/// What blaze needs of the file system a daemon's home and build directories are on.
pub const CLONES: &str =
    "blaze places a build's outputs by cloning the store's files (FICLONE, clonefile), which this file system refuses";

static MADE: AtomicU32 = AtomicU32::new(0);

/// A name no other process or call here has: `<prefix><pid>-<n>-<nanos>`.
pub(crate) fn unique(prefix: &str) -> String {
    let n = MADE.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |it| it.subsec_nanos());
    format!("{prefix}{}-{n}-{nanos:x}", std::process::id())
}

/// `os.strerror(code)`: the system's words for an error number.
fn strerror(code: i32) -> String {
    let said = std::io::Error::from_raw_os_error(code).to_string();
    said.split(" (os error").next().unwrap_or(&said).to_owned()
}

#[cfg(target_os = "macos")]
fn clone_file(source: &Path, target: &Path) -> Result<(), String> {
    use std::{ffi::CString, os::unix::ffi::OsStrExt};
    // SAFETY: Darwin's clonefile takes two C paths and 32-bit flags and returns a C int.
    unsafe extern "C" {
        fn clonefile(src: *const std::ffi::c_char, dst: *const std::ffi::c_char, flags: u32) -> std::ffi::c_int;
    }
    let (Ok(src), Ok(dst)) = (CString::new(source.as_os_str().as_bytes()), CString::new(target.as_os_str().as_bytes()))
    else {
        return Err("clonefile: a path holds a NUL".to_owned());
    };
    // SAFETY: both are NUL-terminated paths that live across the call; flags 0.
    if unsafe { clonefile(src.as_ptr(), dst.as_ptr(), 0) } != 0 {
        let code = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
        return Err(format!("clonefile: {}", strerror(code)));
    }
    Ok(())
}

#[cfg(target_os = "linux")]
fn clone_file(source: &Path, target: &Path) -> Result<(), String> {
    use std::os::fd::AsRawFd;
    const FICLONE: std::ffi::c_ulong = 0x4004_9409;
    // SAFETY: Linux ioctl uses the C variadic ABI, with a descriptor and request before the argument.
    unsafe extern "C" {
        fn ioctl(fd: std::ffi::c_int, request: std::ffi::c_ulong, ...) -> std::ffi::c_int;
    }
    let (src, dst) = match (std::fs::File::open(source), std::fs::File::create_new(target)) {
        (Ok(src), Ok(dst)) => (src, dst),
        (Err(e), _) | (_, Err(e)) => return Err(format!("FICLONE: {}", strerror(e.raw_os_error().unwrap_or(0)))),
    };
    // SAFETY: both descriptors are open for the call; FICLONE takes the source's descriptor.
    if unsafe { ioctl(dst.as_raw_fd(), FICLONE, src.as_raw_fd()) } != 0 {
        let code = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
        return Err(format!("FICLONE: {}", strerror(code)));
    }
    Ok(())
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn clone_file(_: &Path, _: &Path) -> Result<(), String> {
    Err(format!("no probe of cloning on {}", std::env::consts::OS))
}

/// None when a file in `directory` (which is there) can be cloned beside itself, as blaze
/// clones a store's file into a build directory; else why not, as the system says it.
pub fn cannot_clone(directory: &Path) -> Result<Option<String>, std::io::Error> {
    // Own both names before touching either, even in a shared temporary directory.
    let probe = directory.join(unique(".clone-probe-"));
    make_dirs(&probe, false)?;
    let source = probe.join("source");
    let target = probe.join("target");
    let written = std::fs::File::create_new(&source)
        .and_then(|mut f| std::io::Write::write_all(&mut f, &vec![0u8; 64 << 10]));
    let result = written.map(|()| clone_file(&source, &target).err());
    std::fs::remove_dir_all(&probe)?;
    result
}

/// Where a work directory nobody named may go, best first: `/tmp`, then `blaze-harness` in the
/// user's cache directory (`XDG_CACHE_HOME`, else `.cache` in the user's home,
/// [`blaze_core::home::user`]). A user with neither has `/tmp` alone: no directory is guessed
/// (it was a literal `~` under the current directory).
#[expect(
    blaze::tmp_path,
    reason = "the real /tmp is the first base by policy: a work directory outlives this call (removed at exit only when \
              empty), so no TempDir guard fits, and its short path keeps a daemon home's socket within the socket path \
              limit that macOS's long TMPDIR can pass"
)]
pub fn work_bases() -> Vec<PathBuf> {
    let caches = std::env::var_os("XDG_CACHE_HOME")
        .filter(|it| !it.is_empty())
        .map(PathBuf::from)
        .or_else(|| blaze_core::home::user().ok().map(|home| home.join(".cache")));
    let mut bases = vec![PathBuf::from("/tmp")];
    bases.extend(caches.map(|caches| caches.join("blaze-harness")));
    bases
}

/// The directory a script keeps its checkouts and daemon homes in, its real path: `given`,
/// made if it is not there, or with none given a new `<prefix>...` in the first of
/// [`work_bases`] whose file system can do what blaze needs ([`CLONES`]). A directory chosen
/// here is removed at exit when the script left it empty.
pub fn work_dir(given: &str, prefix: &str) -> Result<PathBuf, Fault> {
    if !given.is_empty() {
        std::fs::create_dir_all(given).map_err(|e| Fault::os(&e, Path::new(given)))?;
        let path = std::fs::canonicalize(given).map_err(|e| Fault::os(&e, Path::new(given)))?;
        return match cannot_clone(&path) {
            Err(e) => Err(Fault::os(&e, &path)),
            Ok(None) => Ok(path),
            Ok(Some(why)) => failed(format!(
                "work: {} is on a file system blaze cannot build on ({why}): {CLONES}; name a directory on xfs or btrfs with reflink, or on APFS",
                shown(&path)
            )),
        };
    }
    if Path::new(&format!("{prefix}x")).components().count() != 1 || prefix.contains('/') {
        return failed("work prefix must be a single file name".to_owned());
    }
    let mut refused: Vec<String> = Vec::new();
    for base in work_bases() {
        let why = match std::fs::create_dir_all(&base).and_then(|()| cannot_clone(&base)) {
            Ok(why) => why,
            Err(e) => Some(format!("{}: {}", os_error_name(&e), crate::os_error(&e, &shown(&base)))),
        };
        match why {
            None => {
                let made = base.join(unique(prefix));
                make_dirs(&made, false).map_err(|e| Fault::os(&e, &made))?;
                let path = std::fs::canonicalize(&made).map_err(|e| Fault::os(&e, &made))?;
                crate::remove_at_exit_if_empty(&path);
                return Ok(path);
            }
            Some(why) => refused.push(format!("{} ({why})", shown(&base))),
        }
    }
    failed(format!(
        "no work directory: {CLONES} in each of {}; give `work`, a directory on xfs or btrfs with reflink, or on APFS",
        refused.join(", ")
    ))
}

/// Never clear a root, the current directory, or a link's target by mistake.
fn validate_home(home: &Path) -> Result<(), Fault> {
    let (Some(parent), Some(leaf)) = (home.parent(), home.file_name()) else {
        return failed(format!("expected a dedicated daemon home, got {}", shown(home)));
    };
    match std::fs::symlink_metadata(parent.join(leaf)) {
        Ok(meta) if meta.is_dir() => {
            let real = std::fs::canonicalize(home).map_err(os_at(home))?;
            let cwd = std::fs::canonicalize(".").map_err(os_at(Path::new(".")))?;
            if cwd.starts_with(&real) {
                return failed(format!("daemon home {} contains the working directory", shown(home)));
            }
            Ok(())
        }
        Ok(_) => failed(format!("expected a daemon home directory at {}", shown(home))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(Fault::os(&e, home)),
    }
}

/// The daemon is stopped first by the caller. Leave a retained store in place
/// throughout cleanup, even on an error or interruption.
pub fn empty_home(home: &Path, keep_store: bool) -> Result<(), Fault> {
    validate_home(home)?;
    if !keep_store {
        return remove_tree(home);
    }
    let store = store_of(home);
    match std::fs::symlink_metadata(&store) {
        Ok(meta) if meta.is_dir() => {}
        Ok(_) => return failed(format!("expected a store directory at {}", shown(&store))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return remove_tree(home),
        Err(e) => return Err(Fault::os(&e, &store)),
    }
    let real_store = std::fs::canonicalize(&store).map_err(os_at(&store))?;
    for entry in std::fs::read_dir(home).map_err(os_at(home))? {
        let path = entry.map_err(os_at(home))?.path();
        if std::fs::symlink_metadata(&path).map_err(os_at(&path))?.is_dir() {
            if std::fs::canonicalize(&path).map_err(os_at(&path))? != real_store {
                remove_tree(&path)?;
            }
        } else {
            remove_file_if_there(&path).map_err(os_at(&path))?;
        }
    }
    Ok(())
}

/// The front of the name of the default build directory of the workspace at `ws`, before its
/// id: the last part of its path, each character but ASCII letters, digits, `-`, `_` and `.` as
/// `_`, then `-` (blaze_manifest::home::build_dir); empty for a path with no last part.
pub fn build_dir_name(ws: &Path) -> String {
    let last = ws.file_name().map(|it| it.to_string_lossy().into_owned()).unwrap_or_default();
    let name: String = last
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.') { c } else { '_' })
        .collect();
    if name.is_empty() { name } else { format!("{name}-") }
}

fn is_build_id(text: &str) -> bool {
    blaze_hex::decode_lower_array::<16>(text.as_bytes()).is_ok()
}

/// The build directory the daemon of `home` gave the workspace at `ws` when no target directory
/// was named: found by its name's front; none or more than one is a `Failed` naming them.
pub fn default_build_dir(home: &Path, ws: &Path) -> Result<PathBuf, Fault> {
    let builds = layout(home).builds;
    let front = build_dir_name(ws);
    let mut found = Vec::new();
    match std::fs::read_dir(&builds) {
        Ok(entries) => {
            for entry in entries {
                let entry = entry.map_err(os_at(&builds))?;
                let file = entry.file_name();
                if let Some(id) = file.to_str().and_then(|name| name.strip_prefix(&front)) {
                    if is_build_id(id) && entry.file_type().map_err(os_at(&entry.path()))?.is_dir() {
                        found.push(entry.path());
                    }
                }
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(Fault::os(&e, &builds)),
    }
    found.sort();
    if found.len() != 1 {
        let names: Vec<String> =
            found.iter().map(|p| p.file_name().map(|it| it.to_string_lossy().into_owned()).unwrap_or_default()).collect();
        let listed = if names.is_empty() { "none".to_owned() } else { names.join(", ") };
        return failed(format!(
            "the build directory of {}: {} directories named `{front}<32 hex digits>` in {} ({listed}), not one; a build with no `CARGO_TARGET_DIR` makes one there (crates/blaze-manifest/src/home.rs, `build_dir`)",
            shown(ws),
            found.len(),
            shown(&builds)
        ));
    }
    Ok(found.remove(0))
}
