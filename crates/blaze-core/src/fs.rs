//! The blocking calls behind the effects, for [`crate::threads::Threads`]'s threads and for what
//! [`crate::uring::Uring`] does where it is submitted; and [`Mapped`], every crate's read-only
//! file mapping.

#[expect(unsafe_code, reason = "mmap and MapViewOfFile, and the byte view of what they map")]
mod mapped;

pub(crate) mod beneath;

pub(crate) use mapped::{map, map_extent, map_write};
pub use mapped::{Advice, MapOptions, Mapped, MappedWrite, granularity};

mod private;

pub(crate) use private::private;
pub use private::{check_dir_private, check_home_dir_private};
#[cfg(windows)]
pub use private::check_secret_file;

/// macOS's listing of a directory with its stamps, in one call per buffer of entries.
#[cfg(target_os = "macos")]
mod bulk;

#[cfg(target_os = "macos")]
pub(crate) use bulk::entries;
/// The file effects' calls on Linux, on blaze-sys: no `libc`, no `std::fs`.
#[cfg(target_os = "linux")]
pub(crate) mod linux;

#[cfg(unix)]
use std::{fs::File, io::Write as _};
use std::{
    fs::OpenOptions,
    io,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::UNIX_EPOCH,
};

use blaze_own::Share;
use crate::{FileName, Meta};
#[cfg(test)]
use crate::ok;
#[cfg(all(test, unix))]
use crate::some;
use crate::threads::inline::LentRead;
#[cfg(unix)]
use crate::{Names, Stamp};
#[cfg(any(target_os = "linux", target_os = "macos"))]
use blaze_sys::{Errno, Fd, posix::{io as sys_io, proc as sys_proc}};

static TEMPORARY: AtomicU64 = AtomicU64::new(0);

/// A name next to `path` no other write of this process or another uses.
#[cfg(any(unix, windows))]
pub(crate) fn temporary_next_to(path: &Path) -> PathBuf {
    // alloc: once per caller that keeps the name (a listen's socket).
    let mut temporary = PathBuf::new();
    temporary_into(path, &mut temporary);
    temporary
}

/// [`temporary_next_to`] into `into`, which is emptied first: a name made in a reused buffer.
fn temporary_into(path: &Path, into: &mut PathBuf) {
    use core::fmt::Write as _;
    let n = TEMPORARY.fetch_add(1, Ordering::Relaxed);
    into.as_mut_os_string().clear();
    if let Some(parent) = path.parent() {
        into.push(parent);
    }
    let name = path.file_name().map(|it| it.to_string_lossy()).unwrap_or_default();
    blaze_mem::scratch::with_string(|file| {
        _ = write!(file, ".{name}.{}-{n}.tmp", writer());
        into.push(&*file);
    });
}

/// What tells this process's temporary names from every other's: its id.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn writer() -> u32 {
    u32::from_ne_bytes(blaze_sys::posix::thread::getpid().to_ne_bytes())
}

/// Use the standard process id where blaze-sys lacks a native binding.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn writer() -> u32 {
    std::process::id()
}

/// `f` of a NUL-terminated copy of `path`, made in the thread's byte buffer.
#[cfg(unix)]
fn with_c_path<R>(path: &Path, f: impl FnOnce(&core::ffi::CStr) -> io::Result<R>) -> io::Result<R> {
    use std::os::unix::ffi::OsStrExt as _;
    blaze_mem::scratch::with_bytes(|bytes| {
        bytes.extend_from_slice(path.as_os_str().as_bytes());
        bytes.push(0);
        let path = core::ffi::CStr::from_bytes_with_nul(bytes)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;
        f(path)
    })
}

/// The [`FileName`] `{dir}/{name}`, or an error naming `path` where `name` is not UTF-8 or
/// makes no name. The name is joined in the thread's string buffer, so only the `FileName` is
/// made.
fn child_name(
    dir: &FileName,
    name: &std::ffi::OsStr,
    path: impl FnOnce() -> PathBuf,
) -> io::Result<FileName> {
    use core::fmt::Write as _;
    let file = blaze_mem::scratch::with_string(|joined| {
        let name = name.to_str()?;
        _ = write!(joined, "{dir}/{name}");
        FileName::new(joined)
    });
    match file {
        Some(file) => Ok(file),
        None => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            // alloc: an error path.
            format!("{}: a name that is not UTF-8", path().display()),
        )),
    }
}

/// The name of the entry `name` directly in the driver's root, as [`child_name`] names one in a
/// directory.
fn root_child(name: &std::ffi::OsStr, path: impl FnOnce() -> PathBuf) -> io::Result<FileName> {
    match name.to_str().and_then(FileName::new) {
        Some(file) => Ok(file),
        None => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            // alloc: an error path.
            format!("{}: a name that is not UTF-8", path().display()),
        )),
    }
}

/// The directories above `path` that are not there made, with no directory sync (for unsynced
/// operations such as `Truncate`, `WriteUnsynced`, `RenameUnsynced`, `Append`, `Link`, `Clone`,
/// `CopyData`, `MapWrite`, `Allocate`, locks, and Unix sockets).
pub(crate) fn make_parent_unsynced(path: &Path) -> io::Result<()> {
    match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => std::fs::create_dir_all(parent),
        Some(_) | None => Ok(()),
    }
}

/// The directories above `path` that are not there made durably, for durable operations
/// (`write_atomically` and durable `rename`): on macOS, creates all missing ancestors top-down
/// and issues one `F_FULLFSYNC` on the deepest created parent's parent at the end (since APFS
/// `F_FULLFSYNC` flushes the volume transaction); on other Unixes, syncs each created directory
/// into its parent. No sync where every directory is already there.
#[cfg(target_os = "macos")]
pub(crate) fn make_parent_synced(path: &Path) -> io::Result<()> {
    let Some(parent) = path.parent().filter(|it| !it.as_os_str().is_empty()) else {
        return Ok(());
    };
    let mut missing = 0;
    for dir in parent.ancestors().take_while(|it| !it.as_os_str().is_empty()) {
        match std::fs::symlink_metadata(dir) {
            Ok(_) => break,
            Err(error) if error.kind() == io::ErrorKind::NotFound => missing += 1,
            Err(error) => return Err(error),
        }
    }
    for depth in (0..missing).rev() {
        let dir = parent.ancestors().nth(depth)
            .ok_or_else(|| io::Error::other("missing directory ancestor"))?;
        match std::fs::create_dir(dir) {
            Ok(()) => {}
            // Made by another effect meanwhile: still synced below so this effect's durability
            // does not rest on the other's sync.
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    }
    if missing > 0 {
        sync_dir_of(parent)?;
    }
    Ok(())
}

/// [`make_parent_synced`] on Windows and non-macOS Unixes: each missing directory made from the top, and
/// its parent synced after it, so a name made in the last of them, once synced into it, is
/// reachable after a crash. One directory sync per directory made, none where all are there.
#[cfg(any(windows, all(unix, not(target_os = "macos"))))]
pub(crate) fn make_parent_synced(path: &Path) -> io::Result<()> {
    let Some(parent) = path.parent().filter(|it| !it.as_os_str().is_empty()) else {
        return Ok(());
    };
    // How many of `parent` and the directories above it are missing: up to the first there.
    let mut missing = 0;
    for dir in parent.ancestors().take_while(|it| !it.as_os_str().is_empty()) {
        match std::fs::symlink_metadata(dir) {
            Ok(_) => break,
            Err(error) if error.kind() == io::ErrorKind::NotFound => missing += 1,
            Err(error) => return Err(error),
        }
    }
    for depth in (0..missing).rev() {
        let dir = parent.ancestors().nth(depth)
            .ok_or_else(|| io::Error::other("missing directory ancestor"))?;
        match std::fs::create_dir(dir) {
            Ok(()) => {}
            // Made by another effect meanwhile: it is there, and its name is synced below
            // all the same, so this effect's promise does not rest on the other's sync.
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
        sync_dir_of(dir)?;
    }
    Ok(())
}

/// [`make_parent_synced`] where no directory can be synced.
#[cfg(not(any(unix, windows)))]
pub(crate) fn make_parent_synced(path: &Path) -> io::Result<()> {
    make_parent_unsynced(path)
}

/// What `make` makes at `path`, asked again once `path`'s directories are made (unsynced) where
/// it failed for want of one: they are looked up only when missing, not before every call.
pub(crate) fn making_parent_unsynced<T>(
    path: &Path,
    mut make: impl FnMut() -> io::Result<T>,
) -> io::Result<T> {
    match make() {
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            make_parent_unsynced(path)?;
            make()
        }
        other => other,
    }
}

/// What `make` makes at `path`, asked again once `path`'s directories are made durably where it
/// failed for want of one: they are looked up only when missing, not before every call.
#[cfg(unix)]
pub(crate) fn making_parent_synced<T>(
    path: &Path,
    mut make: impl FnMut() -> io::Result<T>,
) -> io::Result<T> {
    match make() {
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            make_parent_synced(path)?;
            make()
        }
        other => other,
    }
}

/// Whether `from`, a rename's source, is there: a rename's `ENOENT` is of a missing source or
/// of a missing directory of its target, and only the second makes directories (a rename of
/// nothing fails and makes nothing, as [`crate::Effect::Rename`] says).
#[cfg(unix)]
pub(crate) fn source_there(from: &Path) -> io::Result<bool> {
    match std::fs::symlink_metadata(from) {
        Ok(_) => Ok(true),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(error),
    }
}

/// The file at `path` cut (or grown with zeros) to `len` bytes: made, with its directories,
/// where it is missing. Opened by its name each time, never through a descriptor kept from an
/// earlier request: the name may be another file by now (a build directory removed and made
/// again by `blaze clean` and the next build).
pub(crate) fn truncate(path: &Path, len: u64) -> io::Result<()> {
    #[cfg(target_os = "linux")]
    let cut = linux::truncate(path, len);
    #[cfg(not(target_os = "linux"))]
    let cut = {
        let open = || OpenOptions::new().write(true).create(true).truncate(false).open(path);
        making_parent_unsynced(path, open).and_then(|file| file.set_len(len))
    };
    cut
        // alloc: an error path.
        .map_err(|error| {
            io::Error::new(
                error.kind(),
                format!("cutting {} to {len} bytes: {error}", path.display()),
            )
        })
}

/// Resize the file opened by name, leaving a missing file or parent missing.
pub(crate) fn truncate_existing(path: &Path, len: u64) -> io::Result<()> {
    #[cfg(target_os = "linux")]
    return linux::truncate_existing(path, len);
    #[cfg(not(target_os = "linux"))]
    return OpenOptions::new().write(true).open(path)?.set_len(len);
}

/// `bytes` as the whole of `path`: written to a temporary file next to it, synced, renamed over
/// it, and the directory synced, so the new name survives a crash. On macOS, orders the temp
/// file with `F_BARRIERFSYNC` before `RenamedPath::commit` issues a single `F_FULLFSYNC` on the
/// directory (avoiding double `F_FULLFSYNC`).
#[cfg(unix)]
pub(crate) fn write_atomically(path: &Path, bytes: &[u8]) -> io::Result<()> {
    blaze_mem::scratch::with_path(|temporary| {
        temporary_into(path, temporary);
        write_via_temporary(path, temporary, bytes).map(|_| ())
    })
}

/// Only a successful exclusive create gives this writer a temporary name to clean up.
/// In particular a collision can belong to a different writer or a prior process.
#[cfg(unix)]
fn write_via_temporary(path: &Path, temporary: &Path, bytes: &[u8]) -> io::Result<DurableCommit> {
    let file = making_parent_synced(path, || create_temporary(temporary))?;
    let mut staged = StagedFile { file, name: Temporary(temporary), target: path };
    staged.file.write_all(bytes)?;
    staged.sync()?.rename()?.commit()
}

#[cfg(unix)]
fn create_temporary(path: &Path) -> io::Result<File> {
    // Unix create_new uses O_CREAT | O_EXCL (no leaf symlink traversal)
    // and std opens the descriptor close-on-exec.
    OpenOptions::new().write(true).create_new(true).open(path)
}

#[cfg(unix)]
fn write_unsynced_via_temporary(path: &Path, temporary: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut file = making_parent_unsynced(path, || create_temporary(temporary))?;
    let name = Temporary(temporary);
    file.write_all(bytes)?;
    drop(file);
    name.publish(path)
}

/// Exclusive creation grants cleanup authority until publication. Requires
/// a stable parent and a temporary name private to the writer.
#[cfg(unix)]
struct Temporary<'a>(&'a Path);

#[cfg(unix)]
impl Drop for Temporary<'_> {
    fn drop(&mut self) {
        // Best effort on write, sync or rename failure, including unwind.
        _ = std::fs::remove_file(self.0);
    }
}

#[cfg(unix)]
impl Temporary<'_> {
    fn publish(self, target: &Path) -> io::Result<()> {
        std::fs::rename(self.0, target)?;
        // The old name is free for reuse even if directory sync fails.
        core::mem::forget(self);
        Ok(())
    }
}

#[cfg(unix)]
#[must_use]
struct StagedFile<'a> {
    file: File,
    name: Temporary<'a>,
    target: &'a Path,
}

#[cfg(unix)]
#[must_use]
struct SyncedFile<'a>(Temporary<'a>, &'a Path);

#[cfg(unix)]
#[must_use]
struct RenamedPath<'a>(&'a Path);

#[cfg(unix)]
#[must_use]
struct DurableCommit;

#[cfg(unix)]
impl<'a> StagedFile<'a> {
    fn sync(self) -> io::Result<SyncedFile<'a>> {
        // durable: order the complete file before namespace publication.
        #[cfg(target_os = "macos")]
        {
            use std::os::fd::AsRawFd as _;
            crate::raw::retry_intr(|| sys_io::barrier_fsync(Fd::new(self.file.as_raw_fd())))
                .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
        }
        #[cfg(not(target_os = "macos"))]
        crate::raw::retry_io(|| self.file.sync_all())?;
        drop(self.file);
        Ok(SyncedFile(self.name, self.target))
    }
}

#[cfg(unix)]
impl<'a> SyncedFile<'a> {
    fn rename(self) -> io::Result<RenamedPath<'a>> {
        self.0.publish(self.1)?;
        Ok(RenamedPath(self.1))
    }
}

#[cfg(unix)]
impl RenamedPath<'_> {
    fn commit(self) -> io::Result<DurableCommit> {
        sync_dir_of(self.0)?;
        Ok(DurableCommit)
    }
}

/// [`crate::Effect::WriteUnsynced`]: `bytes` as the whole of `path`, written to a temporary
/// file next to it and renamed over it, with no sync of the file or the directory. A reader
/// sees the old file or the new; a crash may leave either, or the new name over any part of
/// the bytes.
#[cfg(unix)]
pub fn write_unsynced(path: &Path, bytes: &[u8]) -> io::Result<()> {
    blaze_mem::scratch::with_path(|temporary| {
        temporary_into(path, temporary);
        write_unsynced_via_temporary(path, temporary, bytes)
    })
}

/// [`crate::Effect::RenameUnsynced`]: `from` renamed over `to`, neither directory synced;
/// `from` is left as it was when the rename fails.
#[cfg(unix)]
pub(crate) fn rename_unsynced(from: &Path, to: &Path) -> io::Result<()> {
    match std::fs::rename(from, to) {
        Err(error) if error.kind() == io::ErrorKind::NotFound && source_there(from)? => {
            make_parent_unsynced(to)?;
            std::fs::rename(from, to)
        }
        other => other,
    }
}

/// `from` renamed over `to`, made the new name durably; `from` is left as it was when the
/// rename fails.
#[cfg(unix)]
pub(crate) fn rename(from: &Path, to: &Path) -> io::Result<()> {
    match std::fs::rename(from, to) {
        Err(error) if error.kind() == io::ErrorKind::NotFound && source_there(from)? => {
            make_parent_synced(to)?;
            std::fs::rename(from, to)?;
        }
        other => other?,
    }
    #[cfg(target_os = "macos")]
    {
        if let (Some(was), Some(is)) = (from.parent(), to.parent()) {
            if was != is {
                use std::os::fd::AsRawFd as _;
                let dir = File::open(if was.as_os_str().is_empty() { Path::new(".") } else { was })?;
                crate::raw::retry_intr(|| sys_io::barrier_fsync(Fd::new(dir.as_raw_fd())))
                    .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
            }
        }
        sync_dir_of(to)
    }
    #[cfg(not(target_os = "macos"))]
    {
        sync_dir_of(to)?;
        match (from.parent(), to.parent()) {
            (Some(was), Some(is)) if was != is => sync_dir_of(from),
            (Some(_), Some(_)) | (None, _) | (Some(_), None) => Ok(()),
        }
    }
}

/// Initialize a prefix of the caller's spare capacity, stopping only at EOF or a full buffer.
fn read_spare_at(file: &std::fs::File, spare: &mut [core::mem::MaybeUninit<u8>], at: u64) -> io::Result<usize> {
    let mut filled = 0;
    while filled < spare.len() {
        let pos = at
            .checked_add(crate::wide_len(filled))
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "read offset overflow"))?;
        let dst = spare.get_mut(filled..).ok_or_else(|| io::Error::other("invalid read cursor"))?;
        let n = beneath::read_at_uninit(file, dst, pos)?;
        if n == 0 {
            break;
        }
        filled += n;
    }
    Ok(filled)
}

/// Up to `len` bytes of the already-opened `file` from `at`, fewer only at its end.
/// Reads directly into uninitialized spare capacity via `pread` (zero `memset(0)` on Unix).
pub(crate) fn read_file_at(file: &std::fs::File, at: u64, len: usize) -> io::Result<Vec<u8>> {
    // alloc: the read's payload (uninitialized until kernel `pread` fills it).
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(len).map_err(io::Error::other)?;
    let spare = bytes.spare_capacity_mut().get_mut(..len).ok_or_else(|| io::Error::other("short read buffer"))?;
    let filled = read_spare_at(file, spare, at)?;
    // SAFETY: each read initialized its returned prefix of the remaining spare capacity.
    #[expect(unsafe_code, reason = "pread initialized exactly `filled` bytes within reserved capacity `len`")]
    unsafe {
        bytes.set_len(filled);
    }
    Ok(bytes)
}

/// [`crate::Effect::Read`]: up to `len` bytes of the file at `path` from `at`, fewer only at
/// its end.
#[cfg(target_os = "linux")]
pub(crate) fn read(path: &Path, at: u64, len: usize) -> io::Result<Vec<u8>> {
    linux::read(path, at, len)
}

/// [`crate::Effect::Read`]: up to `len` bytes of the file at `path` from `at`, fewer only at
/// its end. Reads directly into uninitialized spare capacity via `pread` (zero `memset(0)`).
#[cfg(not(target_os = "linux"))]
pub(crate) fn read(path: &Path, at: u64, len: usize) -> io::Result<Vec<u8>> {
    let file = std::fs::File::open(path)?;
    read_file_at(&file, at, len)
}

/// The payload and its growth probe must both fit in the destination.
fn whole_read_len(stated: u64) -> Option<usize> {
    match usize::try_from(stated.checked_add(1)?) {
        Ok(asked) if isize::try_from(asked).is_ok() => Some(asked),
        Ok(_) | Err(_) => None,
    }
}

/// Read through the probe or an explicit EOF. A short positive read, including a
/// syscall capped exactly at the stated length, says nothing about the next byte.
fn read_stated<T>(
    stated: u64,
    room: &mut [T],
    mut read_at: impl FnMut(&mut [T], u64) -> io::Result<usize>,
) -> io::Result<LentRead> {
    let Some(into) = whole_read_len(stated).and_then(|asked| room.get_mut(..asked)) else {
        return Ok(LentRead::NoRoom { len: stated });
    };
    let mut filled = 0;
    while filled < into.len() {
        let count = (into.len() - filled).min(usize::try_from(i32::MAX).unwrap_or(usize::MAX));
        let dst = into.get_mut(filled..filled + count).ok_or_else(|| io::Error::other("short read buffer"))?;
        let n = read_at(dst, crate::wide_len(filled))?;
        if n == 0 {
            break;
        }
        if n > count {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "read exceeded destination"));
        }
        filled += n;
    }
    let read = crate::wide_len(filled);
    if read != stated {
        return Ok(LentRead::Moved { stated, read });
    }
    Ok(LentRead::Read { len: stated })
}

#[cfg(all(test, target_pointer_width = "64"))]
#[test]
fn whole_read_probes_after_the_syscall_limit() {
    // Unit elements exercise the actual chunk boundary without allocating payload bytes.
    let stated = ok(u64::try_from(i32::MAX));
    let mut room = [(); 1_usize << 31];
    for extra in [0_usize, 1] {
        let mut calls = 0;
        let outcome = ok(read_stated(stated, &mut room, |dst, at| {
            calls += 1;
            if calls == 1 {
                assert_eq!(at, 0);
                assert_eq!(crate::wide_len(dst.len()), stated);
                return Ok(dst.len());
            }
            assert_eq!(at, stated);
            assert_eq!(dst.len(), 1);
            Ok(extra)
        }));
        assert_eq!(calls, 2);
        let expected = if extra == 0 {
            LentRead::Read { len: stated }
        } else {
            LentRead::Moved { stated, read: stated + 1 }
        };
        assert_eq!(outcome, expected);
    }
}

#[cfg(test)]
#[test]
fn whole_read_probes_after_exact_and_short_chunks() {
    // Positive short reads can also land exactly on the stated size.
    for stated in [0_u64, 3, 4, 8] {
        for extra in [0_usize, 1] {
            let mut room = [0_u8; 10];
            let mut offset = 0;
            let mut probes = 0;
            let outcome = ok(read_stated(stated, &mut room, |dst, at| {
                assert_eq!(at, offset);
                assert_eq!(crate::wide_len(dst.len()), stated + 1 - at);
                if at == stated {
                    probes += 1;
                    dst[..extra].fill(2);
                    return Ok(extra);
                }
                let n = (stated - at).min(4);
                offset += n;
                let n = ok(usize::try_from(n));
                dst[..n].fill(1);
                Ok(n)
            }));
            assert_eq!(probes, 1);
            let expected = if extra == 0 {
                LentRead::Read { len: stated }
            } else {
                LentRead::Moved { stated, read: stated + 1 }
            };
            assert_eq!(outcome, expected);
        }
    }
}

#[cfg(test)]
#[test]
fn whole_read_requires_probe_room_and_propagates_probe_errors() {
    assert_eq!(whole_read_len(ok(u64::try_from(isize::MAX))), None);
    assert_eq!(whole_read_len(u64::MAX), None);
    let mut room = [0_u8; 5];
    for stated in [5, u64::MAX] {
        let outcome = ok(read_stated(stated, &mut room, |_, _| panic!("no probe room")));
        assert_eq!(outcome, LentRead::NoRoom { len: stated });
    }
    let shrank = ok(read_stated(4, &mut room, |_, at| Ok(if at == 0 { 2 } else { 0 })));
    assert_eq!(shrank, LentRead::Moved { stated: 4, read: 2 });
    let failed = read_stated(4, &mut room, |_, at| {
        if at == 0 {
            return Ok(4);
        }
        Err(io::Error::from(io::ErrorKind::PermissionDenied))
    });
    assert_eq!(failed.unwrap_err().kind(), io::ErrorKind::PermissionDenied);
}

/// [`crate::Effect::ReadAll`] into the asker's memory
/// ([`crate::threads::inline::Inline::read_all_lent`]): open, one `fstat` for the length, the
/// room asked of `room` for the length and ONE byte more, `pread` into it, close. No `Vec` is
/// made and nothing is copied after the kernel's copy into the room.
///
/// The byte past the stated length says the file grew between the `fstat` and the read; a
/// read that ends short of it says it shrank: either is [`LentRead::Moved`], never the bytes as
/// they happened to be. A missing file is an empty read, as `ReadAll`'s queued route answers it.
pub(crate) fn read_whole_into<'b>(
    path: &Path,
    room: impl FnOnce(u64) -> Option<&'b mut [u8]>,
) -> io::Result<crate::threads::inline::LentRead> {
    let file = match std::fs::File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(LentRead::Read { len: 0 }),
        Err(error) => return Err(error),
    };
    let stated = file.metadata()?.len();
    let Some(into) = room(stated) else { return Ok(LentRead::NoRoom { len: stated }) };
    read_stated(stated, into, |dst, at| {
        #[cfg(unix)]
        return crate::raw::retry_io(|| read_at(&file, dst, at));
        #[cfg(not(unix))]
        return read_at(&file, dst, at);
    })
}

/// [`crate::Effect::Append`]: `bytes` at the end of the file at `path`, made with its
/// directories where it is missing.
pub(crate) fn append(path: &Path, bytes: &[u8]) -> io::Result<()> {
    #[cfg(target_os = "linux")]
    return linux::append(path, bytes);
    #[cfg(not(target_os = "linux"))]
    {
        use std::io::Write as _;
        let open = || OpenOptions::new().create(true).append(true).open(path);
        making_parent_unsynced(path, open)?.write_all(bytes)
    }
}

/// [`crate::Effect::Sync`]: the file at `path`, made where it is missing, synced to the
/// device. Off Linux, `sync_all` is `F_FULLFSYNC` on Apple's systems, where `fsync` leaves
/// the bytes in the drive's cache. Opened read-only where it is there ([`to_sync`]).
pub(crate) fn sync(path: &Path) -> io::Result<()> {
    #[cfg(target_os = "linux")]
    return linux::sync(path);
    #[cfg(all(unix, not(target_os = "linux")))]
    {
        let file = to_sync(path)?;
        // durable: retry on the same open file even if the name is replaced.
        return crate::raw::retry_io(|| file.sync_all());
    }
    #[cfg(not(unix))]
    // durable: the effect is the sync its caller asked for.
    return to_sync(path)?.sync_all();
}

/// Sync the file currently named by `path`, propagating a missing name to the caller.
pub(crate) fn sync_existing(path: &Path) -> io::Result<()> {
    #[cfg(target_os = "linux")]
    return linux::sync_existing(path);
    #[cfg(all(unix, not(target_os = "linux")))]
    {
        let file = File::open(path)?;
        // durable: the caller requested a full sync.
        return crate::raw::retry_io(|| file.sync_all());
    }
    #[cfg(not(unix))]
    // durable: Windows and WASI need write access for the requested full sync.
    return OpenOptions::new().append(true).open(path)?.sync_all();
}

/// The file at `path` opened to be synced ([`sync`], [`barrier`]). On a Unix read-only where
/// it is there: `fsync`, `F_FULLFSYNC` and `F_BARRIERFSYNC` need no write access, and a file
/// sealed read-only (a placed output, mode 0444) refuses an open for writing with `EACCES`.
/// Made, opened to append as an append makes it, only where it is missing (the contract of a
/// sync and a barrier: "made where it is missing"). Linux's is `linux::to_sync`.
#[cfg(all(unix, not(target_os = "linux")))]
fn to_sync(path: &Path) -> io::Result<File> {
    match File::open(path) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            OpenOptions::new().append(true).create(true).open(path)
        }
        opened => opened,
    }
}

/// [`to_sync`] where the system is no Unix: opened to append, as Windows' `FlushFileBuffers`
/// needs a handle with write access (`GENERIC_WRITE`) and WASI's `fd_sync` a descriptor with
/// the right to sync, which a read-only open does not carry. On Windows a file sealed
/// read-only (its read-only attribute) refuses that open, so its sync fails, naming it: a
/// sealed file is synced there before it is sealed, or not at all. WASI seals nothing.
#[cfg(not(unix))]
fn to_sync(path: &Path) -> io::Result<std::fs::File> {
    OpenOptions::new().append(true).create(true).open(path)
}

/// [`crate::Effect::Barrier`] on Linux: `fdatasync`, the cheapest call there that orders a
/// file's bytes before later writes (it is durable too: Linux has no barrier without the
/// drive's flush).
#[cfg(target_os = "linux")]
pub(crate) fn barrier(path: &Path) -> io::Result<()> {
    linux::barrier(path)
}

/// [`crate::Effect::Barrier`] on Apple's systems: `fcntl(F_BARRIERFSYNC)` (85, in
/// `<sys/fcntl.h>`: "fsync + issue barrier to drive"), which writes the file out and orders
/// it before later writes with no flush of the drive's cache. `F_FULLFSYNC` waits for that
/// flush, tens of milliseconds a call on Apple's own drives; the barrier is the call their
/// file systems make for their own journals. A file system that has no barrier fails the
/// call, and the effect with it, naming the file: nothing else is tried in its place.
#[cfg(target_os = "macos")]
pub(crate) fn barrier(path: &Path) -> io::Result<()> {
    use std::os::fd::AsRawFd as _;
    let file = to_sync(path)?;
    crate::raw::retry_intr(|| sys_io::barrier_fsync(Fd::new(file.as_raw_fd())))
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))
}

/// [`crate::Effect::Barrier`] where the system has neither a barrier nor Linux's calls: the
/// file's data synced, which orders it (and is durable).
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn barrier(path: &Path) -> io::Result<()> {
    // durable: the effect is the ordering its caller asked for; this system's one call for it waits for the device.
    to_sync(path)?.sync_data()
}

/// [`crate::Effect::WriteBack`]: the data of the file at `path` that is only in memory written
/// to its device, waited for here (on a driver's thread; the effect's asker waits for
/// nothing). Opened to read, so a file sealed read-only is written back too. Nothing of the
/// file is made durable: no metadata is committed and no drive cache flushed.
#[cfg(target_os = "linux")]
pub(crate) fn write_back(path: &Path) -> io::Result<()> {
    linux::write_back(path)
}

/// [`crate::Effect::WriteBack`] on macOS: `fsync`, which writes the file's data out and leaves
/// it in the drive's cache (`F_FULLFSYNC` is the durable one, and is not asked for).
#[cfg(target_os = "macos")]
pub(crate) fn write_back(path: &Path) -> io::Result<()> {
    use std::os::fd::AsRawFd as _;
    let file = File::open(path)?;
    crate::raw::retry_intr(|| sys_io::fsync(Fd::new(file.as_raw_fd())))
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))
}

/// [`crate::Effect::WriteBack`] where the system has no write-back short of a sync (Windows,
/// WASI): the file's data synced. Opened to write, as a flush of a handle there needs.
#[cfg(not(unix))]
pub(crate) fn write_back(path: &Path) -> io::Result<()> {
    OpenOptions::new().write(true).open(path)?.sync_data()
}

/// [`crate::Effect::Prewarm`]: the parts of `like` the page cache holds asked to be read into
/// `file`'s cache, up to `most` bytes from the start; the bytes asked for. `like` is mapped to
/// be asked about (`mincore`), never read through the mapping, and each run of pages it holds
/// is handed to the system's read-ahead for `file` (`F_RDADVISE` on macOS,
/// `posix_fadvise(POSIX_FADV_WILLNEED)` on Linux), which returns once the read is begun.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[expect(unsafe_code, reason = "mmap, mincore and the read-ahead call, which std does not wrap")]
pub(crate) fn prewarm(like: &Path, file: &Path, most: u64) -> io::Result<u64> {
    use std::os::fd::AsRawFd as _;
    let file = File::open(file)?;
    // A `like` that is not there (the first file placed at a path) holds nothing in memory.
    let like = match File::open(like) {
        Ok(like) => like,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(0),
        Err(error) => return Err(error),
    };
    // What both hold: a range past either's end is no page of `like` to ask about or no byte
    // of `file` to read.
    let common = like.metadata()?.len().min(file.metadata()?.len());
    let Ok(len) = usize::try_from(common) else {
        return Err(io::Error::other("a file longer than this machine's address space"));
    };
    if len == 0 {
        return Ok(0);
    }
    let page = blaze_mem::page_size();
    // SAFETY: the kernel chooses the address, and nothing accesses the shared file through a reference.
    let at = unsafe {
        sys_io::mmap(None, len, sys_io::Prot::READ, sys_io::MapFlags::SHARED, Some(Fd::new(like.as_raw_fd())), 0)
    }
    .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
    // alloc: a byte a page of the file, once a prewarm (10 KiB for 158 MB of 16 KiB pages)
    let mut held = vec![0u8; crate::chunks_for(len, page)];
    // SAFETY: the whole mapping is live and `held` has one writable byte per page.
    let asked = unsafe { sys_io::mincore(at, len, &mut held) }
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())));
    // SAFETY: the mapping made above, whole, used by nothing after this.
    let unmapped = unsafe { sys_io::munmap(at, len) }
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())));
    asked.and(unmapped)?;
    // Each run of pages the cache holds, asked for in `file`, inside `like`'s data extents
    // only: a hole of `like` is a hole of its clone, which reads as zeros with no read of the
    // device, so a read-ahead of it only fills the cache with zero pages. Measured
    // 2026-11-12 on xfs (hello world's 158 MB dev executable): the first edit after a place
    // read ahead 158 MB, the whole file, of which 134 MB are its two 64 MiB reserves of
    // zeros, holes on the disk. Bounded: one turn a page of the data, and one an extent.
    let mut bytes = 0u64;
    data_extents(&like, common, |data, hole| {
        let data = usize::try_from(data).map_err(io::Error::other)?;
        let hole = usize::try_from(hole).map_err(io::Error::other)?;
        let (mut next, end) = (data / page, crate::chunks_for(hole, page).min(held.len()));
        let resident = |index: usize| {
            held.get(index).map(|byte| byte & 1 != 0).ok_or_else(|| io::Error::other("missing page status"))
        };
        while next < end && bytes < most {
            if !resident(next)? {
                next += 1;
                continue;
            }
            let first = next;
            while next < end && resident(next)? {
                next += 1;
            }
            let from = (first * page).max(data);
            let to = next.saturating_mul(page).min(hole);
            let run = crate::wide_len(to - from).min(most - bytes);
            read_advise_fd(&file, crate::wide_len(from), run)?;
            bytes += run;
        }
        Ok(())
    })?;
    Ok(bytes)
}

/// [`crate::Effect::Prewarm`] where no call that says which ranges of a file the cache holds
/// is used (Windows, WASI): nothing is asked for, and the completion says 0 bytes.
/// Both files are opened, so one that is not there fails as elsewhere.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn prewarm(like: &Path, file: &Path, most: u64) -> io::Result<u64> {
    let _ = (most, like);
    std::fs::File::open(file)?;
    Ok(0)
}

/// [`crate::Effect::SyncDir`]: the names in the directory at `path` made durable.
#[cfg(target_os = "linux")]
pub(crate) fn sync_dir(path: &Path) -> io::Result<()> {
    linux::sync_dir(path)
}

/// [`crate::Effect::SyncDir`]: the names in the directory at `path` made durable (`sync_all`
/// is `F_FULLFSYNC` on Apple's systems).
#[cfg(all(unix, not(target_os = "linux")))]
pub(crate) fn sync_dir(path: &Path) -> io::Result<()> {
    sync_existing(path)
}

/// [`crate::Effect::SyncDir`] on Windows. Backup semantics allows opening directories.
/// Check the type on the same handle we flush, since ordinary files can also open this way.
#[cfg(windows)]
pub(crate) fn sync_dir(path: &Path) -> io::Result<()> {
    use std::os::windows::fs::OpenOptionsExt as _;
    use blaze_sys::windows::{
        foundation::{ERROR_INVALID_FUNCTION, ERROR_INVALID_PARAMETER, ERROR_NOT_SUPPORTED, GENERIC_WRITE},
        fs::{FILE_FLAG_BACKUP_SEMANTICS, FILE_READ_ATTRIBUTES},
    };

    let dir = OpenOptions::new()
        .access_mode(GENERIC_WRITE | FILE_READ_ATTRIBUTES)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
        .open(path)?;
    if !dir.metadata()?.is_dir() {
        return Err(io::Error::from(io::ErrorKind::NotADirectory));
    }
    // durable: FlushFileBuffers needs write access, even to a directory.
    dir.sync_all().map_err(|error| {
        let kind = match error.raw_os_error().map(i32::cast_unsigned) {
            Some(ERROR_INVALID_FUNCTION | ERROR_INVALID_PARAMETER | ERROR_NOT_SUPPORTED) => io::ErrorKind::Unsupported,
            _ => error.kind(),
        };
        // alloc: an error path. Keep the system's reason when a filesystem refuses the flush.
        io::Error::new(kind, format!("FlushFileBuffers on directory {}: {error}", path.display()))
    })
}

/// `bytes` written at `at` of the file at `path`, which exists.
#[cfg(target_os = "linux")]
pub(crate) fn write_at(path: &Path, at: u64, bytes: &[u8]) -> io::Result<()> {
    linux::write_at(path, at, bytes)
}

/// `bytes` written at `at` of the file at `path`, which exists.
#[cfg(not(target_os = "linux"))]
pub(crate) fn write_at(path: &Path, at: u64, bytes: &[u8]) -> io::Result<()> {
    let file = OpenOptions::new().write(true).open(path)?;
    write_from(&file, bytes, at)
}

/// [`crate::Effect::Allocate`] on an already-opened writable descriptor: preallocates disk
/// blocks so the file is at least `len` bytes long (`F_PREALLOCATE` with `ALL | PERSIST` +
/// `ftruncate` on macOS). Never shrinks the file.
#[cfg(target_os = "macos")]
pub(crate) fn allocate_fd(file: &File, len: u64) -> io::Result<()> {
    use std::os::fd::AsRawFd as _;
    let cur_len = file.metadata()?.len();
    if len > cur_len {
        let add = len - cur_len;
        let Ok(length) = i64::try_from(add) else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "allocate length exceeds i64::MAX",
            ));
        };
        let mut store = sys_io::Fstore {
            flags: sys_io::AllocateFlags::ALL | sys_io::AllocateFlags::PERSIST,
            posmode: sys_io::PosMode::PHYSICAL_END,
            offset: 0,
            length,
            bytes_alloc: 0,
        };
        crate::raw::retry_intr(|| sys_io::preallocate(Fd::new(file.as_raw_fd()), &mut store))
            .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
        file.set_len(len)?;
    }
    Ok(())
}

/// [`crate::Effect::Allocate`] on an already-opened writable descriptor: preallocates disk
/// blocks so the file is at least `len` bytes long (`fallocate(0, 0, len)` on Linux).
/// Never shrinks the file.
#[cfg(target_os = "linux")]
pub(crate) fn allocate_fd(file: &File, len: u64) -> io::Result<()> {
    use std::os::fd::AsRawFd as _;
    if len == 0 {
        return Ok(());
    }
    crate::raw::retry_intr(|| sys_io::fallocate(Fd::new(file.as_raw_fd()), sys_io::FallocateFlags::NONE, 0, len))
        .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))
}

/// [`crate::Effect::Allocate`]: creates `path` (and missing parent dirs, unsynced) if needed
/// and preallocates disk space to `max(cur_len, len)`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn allocate(path: &Path, len: u64) -> io::Result<()> {
    let open = || OpenOptions::new().write(true).create(true).truncate(false).open(path);
    let file = making_parent_unsynced(path, open)?;
    allocate_fd(&file, len)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn allocate(path: &Path, _len: u64) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        // alloc: an error path.
        format!("{}: Effect::Allocate is not supported on this platform", path.display()),
    ))
}

/// [`crate::Effect::Discard`] on an already-opened writable descriptor: punches a hole of
/// `len` bytes at `offset` (`F_PUNCHHOLE` on macOS).
#[cfg(target_os = "macos")]
pub(crate) fn discard_fd(file: &File, offset: u64, len: u64) -> io::Result<()> {
    use std::os::fd::AsRawFd as _;
    if len == 0 {
        return Ok(());
    }
    crate::raw::retry_intr(|| sys_io::punch_hole(Fd::new(file.as_raw_fd()), offset, len))
        .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))
}

/// [`crate::Effect::Discard`] on an already-opened writable descriptor: punches a hole of
/// `len` bytes at `offset` (`fallocate(FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE)` on Linux).
#[cfg(target_os = "linux")]
pub(crate) fn discard_fd(file: &File, offset: u64, len: u64) -> io::Result<()> {
    use std::os::fd::AsRawFd as _;
    if len == 0 {
        return Ok(());
    }
    let flags = sys_io::FallocateFlags::PUNCH_HOLE | sys_io::FallocateFlags::KEEP_SIZE;
    crate::raw::retry_intr(|| sys_io::fallocate(Fd::new(file.as_raw_fd()), flags, offset, len))
        .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))
}

/// [`crate::Effect::Discard`]: punches a hole of `len` bytes starting at `offset` in `path`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn discard(path: &Path, offset: u64, len: u64) -> io::Result<()> {
    let file = OpenOptions::new().write(true).open(path)?;
    discard_fd(&file, offset, len)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn discard(path: &Path, _offset: u64, _len: u64) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        // alloc: an error path.
        format!("{}: Effect::Discard is not supported on this platform", path.display()),
    ))
}

/// [`crate::Effect::ReadAdvise`] on an already-opened descriptor: non-blocking kernel
/// read-ahead of `len` bytes starting at `offset` (`F_RDADVISE` on macOS).
#[cfg(target_os = "macos")]
pub(crate) fn read_advise_fd(file: &File, offset: u64, len: u64) -> io::Result<()> {
    use std::os::fd::AsRawFd as _;
    let fd = Fd::new(file.as_raw_fd());
    let mut done = 0u64;
    while done < len {
        let chunk = u32::try_from((len - done).min(1 << 30)).map_err(io::Error::other)?;
        let at = offset.checked_add(done).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "read_advise offset overflow")
        })?;
        crate::raw::retry_intr(|| sys_io::read_advise(fd, at, chunk))
            .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
        done += u64::from(chunk);
    }
    Ok(())
}

/// [`crate::Effect::ReadAdvise`] on an already-opened descriptor: non-blocking kernel
/// read-ahead of `len` bytes starting at `offset` (`fadvise64(WILLNEED)` on Linux).
#[cfg(target_os = "linux")]
pub(crate) fn read_advise_fd(file: &File, offset: u64, len: u64) -> io::Result<()> {
    use std::os::fd::AsRawFd as _;
    let Ok(at) = i64::try_from(offset) else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "read_advise offset exceeds i64::MAX",
        ));
    };
    let Ok(count) = i64::try_from(len) else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "read_advise length exceeds i64::MAX",
        ));
    };
    blaze_sys::linux::task::fadvise64(
        Fd::new(file.as_raw_fd()),
        at,
        count,
        blaze_sys::linux::task::FileAdvice::WillNeed,
    )
    .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))
}

/// [`crate::Effect::ReadAdvise`]: non-blocking kernel read-ahead of `len` bytes at `offset`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn read_advise(path: &Path, offset: u64, len: u64) -> io::Result<()> {
    let file = File::open(path)?;
    read_advise_fd(&file, offset, len)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn read_advise(path: &Path, _offset: u64, _len: u64) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        // alloc: an error path.
        format!("{}: Effect::ReadAdvise is not supported on this platform", path.display()),
    ))
}

/// [`crate::Effect::Swap`]: atomically exchanges `a` and `b` (`renameatx_np(RENAME_SWAP)` on
/// macOS, `renameat2(RENAME_EXCHANGE)` on Linux). Both names must exist.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn swap(a: &Path, b: &Path) -> io::Result<()> {
    use std::os::unix::ffi::OsStrExt as _;
    blaze_mem::scratch::with_bytes(|bytes| {
        bytes.extend_from_slice(a.as_os_str().as_bytes());
        bytes.push(0);
        let split = bytes.len();
        bytes.extend_from_slice(b.as_os_str().as_bytes());
        bytes.push(0);
        let (a_bytes, b_bytes) = bytes.split_at(split);
        let ca = core::ffi::CStr::from_bytes_with_nul(a_bytes)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;
        let cb = core::ffi::CStr::from_bytes_with_nul(b_bytes)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;
        sys_proc::rename_at_ex(
            sys_io::CWD,
            blaze_sys::Path::new(ca),
            sys_io::CWD,
            blaze_sys::Path::new(cb),
            sys_proc::RenameFlags::SWAP,
        )
        .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))
    })
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn swap(a: &Path, b: &Path) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        // alloc: an error path.
        format!(
            "swapping {} and {}: Effect::Swap is not supported on this platform",
            a.display(),
            b.display()
        ),
    ))
}

/// [`crate::Effect::WriteMany`] on an already-opened writable descriptor: gather-writes
/// `chunks` sequentially starting at `at` via `pwritev` (stack array up to 64 iovecs,
/// advancing offset and slice cursors on short writes). Returns total bytes written.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn write_many_fd(file: &File, at: u64, chunks: &[Vec<u8>]) -> io::Result<u64> {
    use std::os::fd::AsRawFd as _;
    const BATCH: usize = 64;
    let fd = Fd::new(file.as_raw_fd());
    let mut total: u64 = 0;
    let mut chunk_idx = 0usize;
    let mut chunk_off = 0usize;
    let mut interrupted = 0u32;
    while chunk_idx < chunks.len() {
        while chunks.get(chunk_idx).is_some_and(|chunk| chunk_off >= chunk.len()) {
            chunk_idx += 1;
            chunk_off = 0;
        }
        if chunk_idx >= chunks.len() {
            break;
        }
        let mut iov = [sys_io::IoSlice::new(&[]); BATCH];
        let mut count = 0usize;
        let mut off = chunk_off;
        let remaining = chunks.get(chunk_idx..).ok_or_else(|| io::Error::other("invalid chunk index"))?;
        for chunk in remaining {
            let slice = chunk.get(off..).ok_or_else(|| io::Error::other("invalid chunk offset"))?;
            off = 0;
            if !slice.is_empty() {
                let slot = iov.get_mut(count).ok_or_else(|| io::Error::other("full write batch"))?;
                *slot = sys_io::IoSlice::new(slice);
                count += 1;
                if count == BATCH {
                    break;
                }
            }
        }
        let pos = at.checked_add(total).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "write_many offset overflow")
        })?;
        let batch = iov.get(..count).ok_or_else(|| io::Error::other("invalid write batch"))?;
        match sys_io::pwritev(fd, batch, pos) {
            Ok(0) => return Err(io::Error::from(io::ErrorKind::WriteZero)),
            Ok(mut wrote) => {
                interrupted = 0;
                total += crate::wide_len(wrote);
                while wrote > 0 {
                    let rem = chunks.get(chunk_idx).and_then(|chunk| chunk.len().checked_sub(chunk_off))
                        .ok_or_else(|| io::Error::other("pwritev exceeded source"))?;
                    if wrote < rem {
                        chunk_off += wrote;
                        wrote = 0;
                    } else {
                        wrote -= rem;
                        chunk_idx += 1;
                        chunk_off = 0;
                    }
                }
            }
            Err(Errno::Intr) if interrupted < INTERRUPTS => {
                interrupted += 1;
            }
            Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
        }
    }
    Ok(total)
}

/// [`crate::Effect::WriteMany`]: gather-writes `chunks` sequentially at `at` of `path` (which
/// must exist), returning total bytes written.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn write_many(path: &Path, at: u64, chunks: &[Vec<u8>]) -> io::Result<u64> {
    let file = OpenOptions::new().write(true).open(path)?;
    write_many_fd(&file, at, chunks)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn write_many(path: &Path, _at: u64, _chunks: &[Vec<u8>]) -> io::Result<u64> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        // alloc: an error path.
        format!("{}: Effect::WriteMany is not supported on this platform", path.display()),
    ))
}

/// The file at `path`, which exists, opened for [`crate::Effect::ReadInto`] (`write` false) or
/// [`crate::Effect::WriteFrom`] at offsets: never for appending, which on Linux would put a
/// positional write at the end. With [`crate::Cache::Bypassed`], around the page cache: Linux
/// `O_DIRECT`, macOS `F_NOCACHE`, Windows `FILE_FLAG_NO_BUFFERING`; WASI has none, and fails.
pub(crate) fn open_positional(path: &Path, write: bool, cache: crate::Cache) -> io::Result<std::fs::File> {
    let mut options = OpenOptions::new();
    options.read(true).write(write);
    let bypass = cache == crate::Cache::Bypassed;
    #[cfg(target_os = "linux")]
    if bypass {
        use std::os::unix::fs::OpenOptionsExt as _;
        options.custom_flags(i32::from_ne_bytes(blaze_sys::linux::OpenFlags::DIRECT.bits().to_ne_bytes()));
    }
    #[cfg(windows)]
    if bypass {
        use std::os::windows::fs::OpenOptionsExt as _;
        /// `FILE_FLAG_NO_BUFFERING` (`winbase.h`): reads and writes of whole sectors, around
        /// the system's cache.
        const FILE_FLAG_NO_BUFFERING: u32 = 0x2000_0000;
        options.custom_flags(FILE_FLAG_NO_BUFFERING);
    }
    let file = options.open(path)?;
    // macOS opens no file around its cache; `F_NOCACHE` on the descriptor keeps its reads and
    // writes out of the unified buffer cache from then on.
    #[cfg(target_os = "macos")]
    if bypass {
        use std::os::fd::AsFd as _;
        crate::raw::no_cache(file.as_fd())?;
    }
    _ = bypass;
    Ok(file)
}

/// How many times one read or write at an offset is asked again after the system cut it short
/// with `EINTR` before it fails: a bound on the loop (rule bounded-progress), far past what a
/// signal storm makes of a regular file's read.
#[cfg(unix)]
pub(crate) use crate::raw::INTERRUPTS_MOST as INTERRUPTS;
#[cfg(not(unix))]
pub(crate) const INTERRUPTS: u32 = 64;

/// `into` filled from `at` of `file` (opened by [`open_positional`]): how many bytes were read,
/// fewer than `into` only at the end of the file. Around the page cache, a read that ends short
/// of a whole block is at the end, and none follows it (one at an unaligned offset is refused).
pub(crate) fn read_into(
    file: &std::fs::File,
    into: &mut [u8],
    at: u64,
    cache: crate::Cache,
) -> io::Result<usize> {
    if !crate::valid_positional_span(at, into.len()) {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    let (mut read, mut interrupted) = (0, 0);
    while read < into.len() {
        let dst = into.get_mut(read..).ok_or_else(|| io::Error::other("invalid read cursor"))?;
        match read_at(file, dst, at + crate::wide_len(read)) {
            Ok(0) => break,
            Ok(n) => {
                read += n;
                if cache == crate::Cache::Bypassed && crate::wide_len(read) % crate::DIRECT_ALIGN != 0 {
                    break;
                }
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted && interrupted < INTERRUPTS => {
                interrupted += 1;
            }
            Err(error) => return Err(error),
        }
    }
    Ok(read)
}

/// All of `from` written at `at` of `file` (opened by [`open_positional`] to write).
pub(crate) fn write_from(file: &std::fs::File, from: &[u8], at: u64) -> io::Result<()> {
    if !crate::valid_positional_span(at, from.len()) {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    let (mut done, mut interrupted) = (0, 0);
    while done < from.len() {
        let src = from.get(done..).ok_or_else(|| io::Error::other("invalid write cursor"))?;
        match write_at_once(file, src, at + crate::wide_len(done)) {
            Ok(0) => return Err(io::Error::from(io::ErrorKind::WriteZero)),
            Ok(n) => done += n,
            Err(error) if error.kind() == io::ErrorKind::Interrupted && interrupted < INTERRUPTS => {
                interrupted += 1;
            }
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

#[cfg(unix)]
fn read_at(file: &std::fs::File, buffer: &mut [u8], at: u64) -> io::Result<usize> {
    std::os::unix::fs::FileExt::read_at(file, buffer, at)
}

#[cfg(windows)]
fn read_at(file: &std::fs::File, buffer: &mut [u8], at: u64) -> io::Result<usize> {
    std::os::windows::fs::FileExt::seek_read(file, buffer, at)
}

#[cfg(unix)]
fn write_at_once(file: &std::fs::File, bytes: &[u8], at: u64) -> io::Result<usize> {
    std::os::unix::fs::FileExt::write_at(file, bytes, at)
}

#[cfg(windows)]
fn write_at_once(file: &std::fs::File, bytes: &[u8], at: u64) -> io::Result<usize> {
    std::os::windows::fs::FileExt::seek_write(file, bytes, at)
}

/// [`crate::Effect::Mode`]: `path`'s permission bits set to `mode`, through a symbolic link
/// (`chmod`).
#[cfg(unix)]
pub(crate) fn set_mode(path: &Path, mode: u32) -> io::Result<()> {
    use std::os::unix::fs::PermissionsExt as _;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode))
}

/// [`crate::Effect::Seal`]: `path` opened `O_NOFOLLOW` (a symbolic link fails with `ELOOP`;
/// `O_NONBLOCK` keeps a FIFO from blocking the open), refused unless a regular file, and its
/// bits set on the descriptor (`fchmod`). No `fchmodat` with a flag, which glibc 2.39 and
/// later make the `fchmodat2` call that older seccomp filters refuse with `EPERM`. An error
/// names `path`.
#[cfg(unix)]
pub(crate) fn seal(path: &Path, mode: u32) -> io::Result<()> {
    use std::os::unix::fs::{OpenOptionsExt as _, PermissionsExt as _};
    let flags = i32::from_ne_bytes(sys_io::OpenFlags::NO_FOLLOW.with(sys_io::OpenFlags::NONBLOCK).bits().to_ne_bytes());
    let loop_code = i32::from(Errno::Loop.raw());
    // alloc: an error path.
    let named = |error: io::Error| {
        io::Error::new(error.kind(), format!("{}: sealing it: {error}", path.display()))
    };
    let file = match OpenOptions::new()
        .read(true)
        .custom_flags(flags)
        .open(path)
    {
        Ok(file) => file,
        Err(error) if error.raw_os_error() == Some(loop_code) => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                // alloc: an error path.
                format!("{} {}", path.display(), crate::SEAL_THROUGH_A_LINK),
            ));
        }
        // A socket fails its open before any `fstat`: refused naming it, as one that opens.
        Err(error) => match error.raw_os_error().and_then(|code| no_file_after_open(path, code)) {
            Some(kind) => return Err(not_sealed(path, kind)),
            None => return Err(named(error)),
        },
    };
    let kind = file.metadata().map_err(named)?.file_type();
    if !kind.is_file() {
        return Err(not_sealed(path, kind_of(kind)));
    }
    file.set_permissions(std::fs::Permissions::from_mode(mode)).map_err(named)
}

#[cfg(unix)]
fn not_sealed(path: &Path, kind: &str) -> io::Error {
    // alloc: an error path.
    io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("{} ({kind}) {}", path.display(), crate::SEAL_OF_NO_FILE),
    )
}

/// The access and modification times of `path` (through a symbolic link) both `modified_ns`
/// since the epoch, for [`crate::Effect::Times`]: one `utimensat`, the path made in the
/// thread's byte buffer. An error names `path`.
#[cfg(unix)]
pub(crate) fn set_times(path: &Path, modified_ns: u64) -> io::Result<()> {
    use blaze_sys::posix::types::time_t;
    let Ok(seconds) = time_t::try_from(modified_ns / 1_000_000_000) else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            // alloc: an error path.
            format!(
                "{}: {modified_ns} ns since the epoch is past what this system's time_t holds",
                path.display()
            ),
        ));
    };
    let time = crate::raw::timespec(seconds, u32::try_from(modified_ns % 1_000_000_000).map_err(io::Error::other)?);
    with_c_path(path, |c| crate::raw::utimens(c, &[time, time]))
        // alloc: an error path.
        .map_err(|error| io::Error::new(error.kind(), format!("{}: {error}", path.display())))
}

#[cfg(windows)]
pub(crate) use crate::iocp::files::{
    clone, rename, rename_unsynced, seal, set_mode, set_times, write_atomically,
};
#[cfg(windows)]
pub use crate::iocp::files::write_unsynced;

#[cfg(unix)]
pub(crate) fn sync_dir_of(path: &Path) -> io::Result<()> {
    match path.parent() {
        // durable: the directory's sync of `Effect::Write` and `Effect::Rename`: the new name survives a crash
        #[cfg(unix)]
        Some(parent) if !parent.as_os_str().is_empty() => sync_dir(parent),
        Some(_) => sync_dir(Path::new(".")),
        None => Err(io::Error::new(io::ErrorKind::InvalidInput, "publication has no parent")),
    }
}

/// [`crate::Effect::Stat`], through a symbolic link, or with `follow` false
/// [`crate::Effect::Lstat`], of the link itself.
pub(crate) fn stat(path: &Path, follow: bool) -> io::Result<Option<Meta>> {
    let meta = match follow {
        true => std::fs::metadata(path),
        false => std::fs::symlink_metadata(path),
    };
    match meta {
        Ok(meta) => Ok(Some(meta_of(&meta))),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

/// Preserve the kernel's wrapping timestamp bits, including times before the epoch.
#[cfg(unix)]
fn stamp_ns(seconds: i64, nanos: i64) -> u64 {
    u64::from_ne_bytes(seconds.wrapping_mul(1_000_000_000).wrapping_add(nanos).to_ne_bytes())
}

fn meta_of(meta: &std::fs::Metadata) -> Meta {
    #[cfg(unix)]
    let (changed_ns, ino, dev) = {
        use std::os::unix::fs::MetadataExt as _;
        (stamp_ns(meta.ctime(), meta.ctime_nsec()), meta.ino(), meta.dev())
    };
    // Windows' file index and volume serial are not on std's stable `Metadata`, nor WASI's.
    #[cfg(not(unix))]
    let (changed_ns, ino, dev) = (0, 0, 0);
    Meta {
        len: meta.len(),
        dir: meta.is_dir(),
        modified_ns: meta
            .modified()
            .ok()
            .and_then(|it| it.duration_since(UNIX_EPOCH).ok())
            .map_or(0, |it| u64::try_from(it.as_nanos()).unwrap_or(u64::MAX)),
        changed_ns,
        ino,
        dev,
    }
}

/// The name of the entry `leaf` directly in `parent`, the root's or a directory's.
fn name_under(
    parent: &crate::DirName,
    leaf: &std::ffi::OsStr,
    path: impl FnOnce() -> PathBuf,
) -> io::Result<FileName> {
    match parent {
        crate::DirName::Named(dir) => child_name(dir, leaf, path),
        crate::DirName::Root => root_child(leaf, path),
    }
}

/// Every file and directory under `dir` (named `name` under the root, or the root itself),
/// sorted by name, each with its [`Meta`] from the listing's own call: on macOS one
/// `getattrlistbulk` per buffer of a directory's entries ([`bulk::listed`]), on the other
/// Unixes an `fstatat` of each entry relative to its open directory. Symbolic links are not
/// followed; an entry gone between the listing and its stat is left out.
pub(crate) fn list(dir: &Path, name: &crate::DirName) -> io::Result<Vec<(FileName, Meta)>> {
    // alloc: the listing's payload.
    let mut found: Vec<(FileName, Meta)> = Vec::new();
    // Each directory still to read, by its index in `found`; `None` for `dir` itself.
    let mut todo: Vec<Option<usize>> = Vec::with_capacity(16); // alloc: once per listing.
    todo.push(None);
    while let Some(at) = todo.pop() {
        let parent = match at {
            // clone: the directory's name, a refcount: `found` grows under it.
            Some(at) => {
                let (file, _) = found.get(at).ok_or_else(|| io::Error::other("missing directory"))?;
                crate::DirName::Named(file.share())
            }
            None => name.share(),
        };
        let first = found.len();
        blaze_mem::scratch::with_path(|path| {
            path.push(dir);
            if let (crate::DirName::Named(inner), Some(_)) = (&parent, at) {
                let relative = inner.as_str().get(name.start()..)
                    .ok_or_else(|| io::Error::other("invalid directory prefix"))?;
                path.push(relative);
            }
            listed(path, &parent, &mut found)
        })?;
        let added = found.get(first..).ok_or_else(|| io::Error::other("listing shrank"))?;
        for (index, (_, meta)) in (first..).zip(added) {
            if meta.dir {
                todo.push(Some(index));
            }
        }
    }
    found.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    Ok(found)
}

#[cfg(target_os = "macos")]
use bulk::listed;

/// The folders above `root`, at most `most`, nearest first ([`crate::Effect::Ancestors`]):
/// for each, the name in it of the folder on the way down, from the root's real path
/// (`realpath`, so a root reached through a link has the parents its `..` reaches). Read when
/// asked; a folder name that is not UTF-8 is refused, naming the root.
pub(crate) fn ancestors(root: &Path, most: u8) -> io::Result<crate::Ancestors> {
    // alloc: the root's real path, once per ask.
    let real = std::fs::canonicalize(root)
        .map_err(|error| io::Error::new(error.kind(), format!("{}: the start folder's path: {error}", root.display())))?;
    // alloc: the names, the answer's payload.
    let mut toward: Vec<std::sync::Arc<str>> = Vec::new();
    for part in real.components().rev() {
        let std::path::Component::Normal(name) = part else { continue };
        if toward.len() == usize::from(most) {
            break;
        }
        let Some(name) = name.to_str() else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{}: a folder above the start folder has a name that is not UTF-8", real.display()),
            ));
        };
        // alloc: one name of the answer.
        toward.push(std::sync::Arc::from(name));
    }
    Ok(crate::Ancestors::answered(toward, most))
}

/// `op` on `name`, above `root` ([`crate::Effect::Above`]): reads only.
pub(crate) fn above(root: &Path, op: crate::AboveOp, name: &crate::Above) -> io::Result<crate::Done> {
    let named = |error: io::Error| io::Error::new(error.kind(), format!("{name}: {error}"));
    blaze_mem::scratch::with_path(|path| {
        path.push(root);
        path.push(name.relative());
        match op {
            crate::AboveOp::Stat => stat(path, false).map(crate::Done::Stat).map_err(named),
            // alloc: the read's payload.
            crate::AboveOp::Read => std::fs::read(&*path).map(crate::Done::Read).map_err(named),
            crate::AboveOp::List => {
                // alloc: the listing's payload.
                let mut found = Vec::new();
                listed(path, &crate::DirName::Root, &mut found).map_err(named)?;
                found.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                Ok(crate::Done::Listed(found))
            }
        }
    })
}

/// What is directly in `dir` (named `parent`), each with its [`Meta`], appended to `out`:
/// one `fstatat` of each entry relative to the open directory, which gives the device too.
#[cfg(all(unix, not(target_os = "macos")))]
fn listed(dir: &Path, parent: &crate::DirName, out: &mut Vec<(FileName, Meta)>) -> io::Result<()> {
    use std::os::fd::AsFd as _;
    let fd = open_dir(dir)?;
    // alloc: once per directory, std's handle of it.
    let read = std::fs::read_dir(dir)
        .map_err(|error| io::Error::new(error.kind(), format!("{}: {error}", dir.display())))?;
    for entry in read {
        let entry = entry?;
        // alloc: std's copy of the entry's name.
        let leaf = entry.file_name();
        let stat = match with_c_path(Path::new(&leaf), |it| crate::raw::stat_at(fd.as_fd(), it)) {
            Ok(stat) => stat,
            // Removed since it was listed: not in the listing.
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            // alloc: an error path.
            Err(error) => return Err(io::Error::new(error.kind(), format!("{}: {error}", entry.path().display()))),
        };
        // alloc: the name, the listing's payload.
        let file = name_under(parent, &leaf, || entry.path())?;
        let stamp = stamp_of(&stat);
        out.push((file, Meta::of(&stamp, stamp.dev)));
    }
    Ok(())
}

/// What is directly in `dir` (named `parent`), each with its [`Meta`] as std's listing has it,
/// appended to `out`.
#[cfg(not(unix))]
fn listed(dir: &Path, parent: &crate::DirName, out: &mut Vec<(FileName, Meta)>) -> io::Result<()> {
    // alloc: once per directory, std's handle of it.
    let read = std::fs::read_dir(dir)
        .map_err(|error| io::Error::new(error.kind(), format!("{}: {error}", dir.display())))?;
    for entry in read {
        let entry = entry?;
        // Of the entry itself, not followed through a symlink.
        let meta = entry.metadata()?;
        // alloc: std's copy of the entry's name, and the name, the listing's payload.
        let file = name_under(parent, &entry.file_name(), || entry.path())?;
        out.push((file, meta_of(&meta)));
    }
    Ok(())
}

/// `path` gone, a file or symbolic link unlinked, an empty directory removed; one call for a
/// file, the directory looked up only once its unlink fails.
pub(crate) fn remove(path: &Path) -> io::Result<()> {
    let removed = match std::fs::remove_file(path) {
        Err(error) if error.kind() != io::ErrorKind::NotFound => {
            match std::fs::symlink_metadata(path) {
                Ok(meta) if meta.is_dir() => std::fs::remove_dir(path),
                Ok(_) | Err(_) => Err(error),
            }
        }
        other => other,
    };
    match removed {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        other => other,
    }
}

pub(crate) fn link(from: &Path, to: &Path) -> io::Result<()> {
    making_parent_unsynced(to, || std::fs::hard_link(from, to))
}

/// `to` made sharing `from`'s blocks, or an error that says the file system cannot.
#[cfg(unix)]
pub(crate) fn clone(from: &Path, to: &Path) -> io::Result<()> {
    making_parent_unsynced(to, || clone_file(from, to)).map_err(|error| match error.raw_os_error() {
        Some(code) if refuses_sharing(code) => io::Error::new(
            io::ErrorKind::Unsupported,
            // alloc: an error path.
            format!(
                "the file system of {} ({}) cannot share blocks with {} ({}): {error}; blaze \
                 does not copy instead",
                to.display(),
                volume_of(to.parent().unwrap_or(to)),
                from.display(),
                volume_of(from)
            ),
        ),
        Some(_) | None => error,
    })
}

/// [`crate::Effect::CopyData`]: `to` made new (it must not be there) with `from`'s length, and
/// each extent of `from` that holds data copied at its own offset: a hole of `from` stays a
/// hole of `to`, and the bytes copied, the completion's, are `from`'s data, not its length
/// (hello world's dev executable is 158 MB of which 134 MB are two 64 MiB reserves of
/// zeros: until 2026-11-12 a patched place on tmpfs and ext4 wrote them all as data,
/// 308,808 blocks a path, 164 to 330 ms). Linux: `lseek` with `SEEK_DATA` and `SEEK_HOLE`
/// for the extents and `copy_file_range` for each, through no memory of this process
/// (`blaze_sys`). macOS: the same `lseek`s, each extent read and written through one
/// buffer of [`COPY_BUFFER`] bytes (`pread`, `pwrite`); not `clonefile`, since a volume
/// that clones (APFS) is placed by [`crate::Effect::Clone`] and this is the route of one
/// that does not (HFS+, exFAT, a network volume), and not `fcopyfile`, whose sparse copy
/// says nothing of the bytes it copied. The source is opened as a clone's is: a symbolic
/// link refused ([`crate::CLONE_THROUGH_A_LINK`]), and what is no regular file
/// ([`crate::CLONE_OF_NO_FILE`]). A `to` left part made by a failure is removed; the
/// error names both files.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn copy_data(from: &Path, to: &Path) -> io::Result<u64> {
    making_parent_unsynced(to, || {
        let source = open_source(from)?;
        let len = source.metadata()?.len();
        let target = OpenOptions::new().write(true).create_new(true).open(to)?;
        // The length first, so what no extent writes is a hole of `to`.
        let copied = target.set_len(len).and_then(|()| {
            let mut bytes = 0u64;
            #[cfg(target_os = "macos")]
            let mut scratch: Vec<u8> = Vec::new();
            data_extents(&source, len, |data, hole| {
                #[cfg(target_os = "macos")]
                {
                    bytes += copy_extent(&source, &target, data, hole, &mut scratch)?;
                }
                #[cfg(target_os = "linux")]
                {
                    bytes += copy_extent(&source, &target, data, hole)?;
                }
                Ok(())
            })?;
            Ok(bytes)
        });
        copied.map_err(|error| {
            drop(target);
            _ = std::fs::remove_file(to);
            // alloc: an error path.
            io::Error::new(
                error.kind(),
                format!("copying the data of {} to {}: {error}", from.display(), to.display()),
            )
        })
    })
}

/// The most bytes [`copy_data`] holds of a file at once on macOS, where each extent goes
/// through this process: one buffer, whatever the file's length.
#[cfg(target_os = "macos")]
const COPY_BUFFER: usize = 1 << 20;

/// `each(data, hole)` of every extent of `file`'s first `len` bytes that holds data, in order:
/// `lseek` with `SEEK_DATA` from where the last ended, then `SEEK_HOLE` from there (the file's
/// end counts as a hole). A file system that keeps no record of holes says the whole file is
/// one extent of data, which is true of it. Bounded: each pass moves past one extent, or ends.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn data_extents(file: &File, len: u64, mut each: impl FnMut(u64, u64) -> io::Result<()>) -> io::Result<()> {
    let mut at = 0u64;
    while at < len {
        let Some(data) = seek_extent(file, at, true)? else { break };
        if data >= len {
            break;
        }
        let hole = seek_extent(file, data, false)?.unwrap_or(len).min(len);
        if hole <= data {
            // alloc: an error path.
            return Err(io::Error::other(format!(
                "the file's data at {data} ends at {hole}, before it begins: it changed while it was copied"
            )));
        }
        each(data, hole)?;
        at = hole;
    }
    Ok(())
}

/// Where `file`'s next data (`data`) or next hole begins at or after `at`; `None` where there
/// is none (`ENXIO`: `at` is at or past the end, or only a hole is left).
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn seek_extent(file: &File, at: u64, data: bool) -> io::Result<Option<u64>> {
    use sys_io::{Whence, lseek};
    use std::os::fd::AsRawFd as _;
    #[cfg(target_os = "macos")]
    if blaze_sys::posix::types::off_t::try_from(at).is_err() {
        return Err(io::Error::other("an offset past what the system's offsets hold"));
    }
    let whence = if data { Whence::Data } else { Whence::Hole };
    match lseek(blaze_sys::Fd::new(file.as_raw_fd()), at, whence) {
        Ok(found) => Ok(Some(found)),
        Err(blaze_sys::Errno::Nxio) => Ok(None),
        Err(errno) => Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
    }
}

/// The bytes of `from` from `data` to `hole` copied to `to` at the same offsets by the kernel
/// (`copy_file_range`, a short copy continued, an interruption made again up to
/// [`linux::INTERRUPTS_MOST`] times); the bytes copied. A copy that moves nothing before
/// `hole` is the source cut short while it was copied: the error.
#[cfg(target_os = "linux")]
fn copy_extent(from: &File, to: &File, data: u64, hole: u64) -> io::Result<u64> {
    use std::os::fd::AsRawFd as _;
    let (source, target) = (blaze_sys::Fd::new(from.as_raw_fd()), blaze_sys::Fd::new(to.as_raw_fd()));
    let (mut at, mut interrupted) = (data, 0);
    // Bounded: each pass copies at least one byte, is one of at most `INTERRUPTS_MOST`
    // interruptions in a row, or ends.
    while at < hole {
        match blaze_sys::linux::copy_file_range(source, at, target, at, hole - at) {
            Ok(0) => {
                // alloc: an error path.
                return Err(io::Error::other(format!(
                    "it ended at {at}, inside data that ran to {hole}: it was cut while it was copied"
                )));
            }
            Ok(copied) => (at, interrupted) = (at + crate::wide_len(copied), 0),
            Err(blaze_sys::Errno::Intr) if interrupted < linux::INTERRUPTS_MOST => interrupted += 1,
            Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
        }
    }
    Ok(hole - data)
}

/// The bytes of `from` from `data` to `hole` read and written to `to` at the same offsets
/// through one reused scratch buffer of at most [`COPY_BUFFER`] bytes (`pread`, `pwrite`);
/// the bytes copied.
#[cfg(target_os = "macos")]
fn copy_extent(
    from: &File,
    to: &File,
    data: u64,
    hole: u64,
    scratch: &mut Vec<u8>,
) -> io::Result<u64> {
    use std::os::unix::fs::FileExt as _;
    let need = usize::try_from(hole - data).unwrap_or(usize::MAX).min(COPY_BUFFER);
    if scratch.capacity() < need {
        scratch.clear();
        // alloc: grows at most once to `COPY_BUFFER` across all extents of one `copy_data`.
        scratch.reserve_exact(need);
    }
    let cap = scratch.capacity().min(COPY_BUFFER);
    let mut at = data;
    // Bounded: each pass copies at least one byte or ends.
    while at < hole {
        let want = usize::try_from(hole - at).unwrap_or(usize::MAX).min(cap);
        scratch.clear();
        let spare = scratch.spare_capacity_mut().get_mut(..want).ok_or_else(|| io::Error::other("short copy buffer"))?;
        let read = beneath::read_at_uninit(from, spare, at)?;
        if read == 0 {
            // alloc: an error path.
            return Err(io::Error::other(format!(
                "it ended at {at}, inside data that ran to {hole}: it was cut while it was copied"
            )));
        }
        // SAFETY: the read initialized the prefix of `spare` and the vector was cleared.
        #[expect(unsafe_code, reason = "read_at_uninit initialized exactly `read` bytes within reserved capacity")]
        unsafe {
            scratch.set_len(read);
        }
        to.write_all_at(scratch, at)?;
        at += crate::wide_len(read);
    }
    Ok(hole - data)
}

/// [`crate::Effect::CopyData`] where no call copies a file's data extents is used here
/// (Windows, the other Unixes): refused naming both files; nothing copies through memory
/// instead. Windows would take `FSCTL_QUERY_ALLOCATED_RANGES` and a copy of each range.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn copy_data(from: &Path, to: &Path) -> io::Result<u64> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        // alloc: an error path.
        format!(
            "copying the data of {} to {}: this system has no call blaze uses to copy a file's \
             data extents, and blaze does not copy it through memory instead",
            from.display(),
            to.display()
        ),
    ))
}

/// The volume that holds `path`, for an error: where it is mounted and its file system on
/// macOS; the file system's type and the device on Linux. Two different devices are what a
/// cross-volume clone (`EXDEV`) refuses.
#[cfg(unix)]
pub(crate) fn volume_of(path: &Path) -> String {
    use std::os::unix::fs::MetadataExt as _;
    use sys_proc::{major, minor};
    // alloc: an error path.
    let device = match std::fs::metadata(path) {
        Ok(meta) => {
            #[cfg(target_os = "linux")]
            let dev = meta.dev();
            #[cfg(not(target_os = "linux"))]
            let [a, b, c, d, ..] = meta.dev().to_le_bytes();
            #[cfg(not(target_os = "linux"))]
            let dev = i32::from_le_bytes([a, b, c, d]);
            format!("device {}:{}", major(dev), minor(dev))
        }
        Err(error) => format!("device unknown: {error}"),
    };
    match with_c_path(path, crate::raw::statfs) {
        Ok(stat) => format!("{}, {device}", file_system(&stat)),
        Err(error) => format!("statfs failed: {error}, {device}"),
    }
}

#[cfg(target_os = "macos")]
fn file_system(stat: &sys_proc::statfs) -> String {
    let text = |chars: &[blaze_sys::posix::types::c_char]| {
        let bytes: Vec<u8> = chars.iter().take_while(|&&c| c != 0).map(|&c| u8::from_ne_bytes(c.to_ne_bytes())).collect(); // alloc: an error path.
        String::from_utf8_lossy(&bytes).into_owned()
    };
    // alloc: an error path.
    format!("{} on {}", text(&stat.f_fstypename), text(&stat.f_mntonname))
}

#[cfg(target_os = "linux")]
fn file_system(stat: &sys_proc::statfs) -> String {
    // `f_type`'s magic numbers, of `linux/magic.h`.
    let magic = stat.kind & i64::from(u32::MAX);
    let name = match magic {
        0x9123_683e => "btrfs",
        0x5846_5342 => "xfs",
        0xca45_1a4e => "bcachefs",
        0xef53 => "ext2/3/4",
        0xf2f5_2010 => "f2fs",
        0x2fc1_2fc1 => "zfs",
        0x0102_1994 => "tmpfs",
        0x794c_7630 => "overlayfs",
        0x6573_5546 => "fuse or virtiofs",
        0x0102_1997 => "9p",
        0x6969 => "nfs",
        _ => "a file system",
    };
    // alloc: an error path.
    format!("{name} (magic {magic:#x})")
}

#[cfg(target_os = "linux")]
fn refuses_sharing(code: i32) -> bool {
    [Errno::OpNotSupp, Errno::XDev, Errno::Inval].iter().any(|errno| i32::from(errno.raw()) == code)
}

#[cfg(target_os = "macos")]
fn refuses_sharing(code: i32) -> bool {
    [Errno::NotSup, Errno::XDev].iter().any(|errno| i32::from(errno.raw()) == code)
}

/// The source of a clone opened, a symbolic link refused ([`crate::CLONE_THROUGH_A_LINK`]):
/// `O_NOFOLLOW` fails a link at the last name with `ELOOP`. `O_NONBLOCK` keeps a FIFO put
/// there from blocking the open; a regular file ignores it. Anything else that is no regular
/// file (a FIFO, a socket, a device) is refused naming it, never reported as a file system
/// that cannot share blocks.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn open_source(from: &Path) -> io::Result<File> {
    use std::os::unix::fs::OpenOptionsExt as _;
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(i32::from_ne_bytes(sys_io::OpenFlags::NO_FOLLOW.with(sys_io::OpenFlags::NONBLOCK).bits().to_ne_bytes()))
        .open(from)
        .map_err(|error| match error.raw_os_error() {
            // alloc: an error path.
            Some(code) if code == i32::from(Errno::Loop.raw()) => io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("{} {}", from.display(), crate::CLONE_THROUGH_A_LINK),
            ),
            Some(code) => match no_file_after_open(from, code) {
                // alloc: an error path.
                Some(kind) => io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("{} ({kind}) {}", from.display(), crate::CLONE_OF_NO_FILE),
                ),
                None => error,
            },
            None => error,
        })?;
    let kind = file
        .metadata()
        // alloc: an error path.
        .map_err(|error| {
            io::Error::new(error.kind(), format!("{}: reading what it is: {error}", from.display()))
        })?
        .file_type();
    match kind.is_file() {
        true => Ok(file),
        false => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            // alloc: an error path.
            format!("{} ({}) {}", from.display(), kind_of(kind), crate::CLONE_OF_NO_FILE),
        )),
    }
}

/// Where the open of a clone's source failed with `code`: what the name is, when that is no
/// regular file. A socket fails its open before any `fstat` (`ENXIO` on Linux, `EOPNOTSUPP` on
/// macOS), and so does a device with no driver behind it (`ENXIO`, `ENODEV`); the name is then
/// looked at without following a link, so it is refused with [`crate::CLONE_OF_NO_FILE`] and
/// written again, never reported as the open's error. `None` for any other code, or where the
/// name is gone or a regular file again.
#[cfg(unix)]
pub(crate) fn no_file_after_open(from: &Path, code: i32) -> Option<&'static str> {
    let inspect = [Errno::Nxio, Errno::NoDev, Errno::OpNotSupp].iter().any(|errno| i32::from(errno.raw()) == code);
    if !inspect {
        return None;
    }
    let kind = std::fs::symlink_metadata(from).ok()?.file_type();
    (!kind.is_file()).then(|| kind_of(kind))
}

/// What a file is from its `st_mode` type bits (`S_IFMT`), for an error (uring's clone, which
/// keeps only those bits).
#[cfg(target_os = "linux")]
pub(crate) fn kind_of_mode(mode: u32) -> &'static str {
    match mode & sys_proc::S_IFMT {
        sys_proc::S_IFREG => "a regular file",
        sys_proc::S_IFDIR => "a directory",
        sys_proc::S_IFLNK => "a symbolic link",
        sys_proc::S_IFIFO => "a FIFO",
        sys_proc::S_IFSOCK => "a socket",
        sys_proc::S_IFBLK | sys_proc::S_IFCHR => "a device",
        _ => "an unknown kind of file",
    }
}

/// What a file that is no regular file is, for an error.
#[cfg(unix)]
fn kind_of(kind: std::fs::FileType) -> &'static str {
    use std::os::unix::fs::FileTypeExt as _;
    match () {
        () if kind.is_dir() => "a directory",
        () if kind.is_symlink() => "a symbolic link",
        () if kind.is_fifo() => "a FIFO",
        () if kind.is_socket() => "a socket",
        () if kind.is_block_device() || kind.is_char_device() => "a device",
        () => "an unknown kind of file",
    }
}

#[cfg(target_os = "linux")]
fn clone_file(from: &Path, to: &Path) -> io::Result<()> {
    use std::os::fd::AsFd as _;
    let source = open_source(from)?;
    let target = OpenOptions::new().write(true).create_new(true).open(to)?;
    let Err(error) = crate::raw::ficlone(target.as_fd(), source.as_fd()) else {
        return Ok(());
    };
    drop(target);
    _ = std::fs::remove_file(to);
    Err(error)
}

/// The source is opened `O_NOFOLLOW` (a symbolic link refused, as on Linux) and cloned from
/// its descriptor (`fclonefileat`), so no link swapped in between is followed or cloned.
/// `fclonefileat` copies the source's mode, owner, flags and times onto the clone: a store's
/// placed copy is read-only (0o444) and as old as its first write, so the clone is given a new
/// file's mode (0o666 less the umask) and the time now, as Linux's `FICLONE` into a new file
/// and a `Write` leave it, each set on the name `to` without following a link there.
#[cfg(target_os = "macos")]
fn clone_file(from: &Path, to: &Path) -> io::Result<()> {
    use std::os::fd::AsFd as _;
    let source = open_source(from)?;
    with_c_path(to, |target| crate::raw::fclonefileat(source.as_fd(), target))?;
    drop(source);
    let made = created_mode()
        .and_then(|mode| with_c_path(to, |target| crate::raw::chmod_no_follow(target, mode)))
        .and_then(|()| with_c_path(to, crate::raw::touch));
    if let Err(error) = made {
        _ = std::fs::remove_file(to);
        // alloc: an error path.
        return Err(io::Error::new(
            error.kind(),
            format!("{}: giving the clone a new file's mode and time: {error}", to.display()),
        ));
    }
    Ok(())
}

/// The mode a file this process creates with 0o666 is given: 0o666 less the umask. Read once,
/// from a file made and removed in the temporary directory, as `umask(2)` can only be read by
/// setting it, which would race every other thread's creates.
#[cfg(target_os = "macos")]
fn created_mode() -> io::Result<u32> {
    use std::os::unix::fs::PermissionsExt as _;
    static MODE: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    if let Some(&mode) = MODE.get() {
        return Ok(mode);
    }
    let probe = temporary_next_to(&crate::temp::base().join("blaze-umask"));
    let made = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&probe)
        .and_then(|file| {
            let metadata = file.metadata();
            std::fs::remove_file(&probe)?;
            metadata
        });
    let mode = made
        .map_err(|error| {
            // alloc: an error path.
            io::Error::new(
                error.kind(),
                format!("reading the umask from {}: {error}", probe.display()),
            )
        })?
        .permissions()
        .mode()
        & 0o777;
    Ok(*MODE.get_or_init(|| mode))
}

/// The [`Stamp`] of a `stat` of a name, not followed through a symlink.
#[cfg(unix)]
pub(crate) fn stamp_of(stat: &sys_proc::stat) -> Stamp {
    Stamp {
        ino: stat.st_ino,
        size: u64::from_ne_bytes(stat.st_size.to_ne_bytes()),
        mtime_ns: stamp_ns(stat.st_mtime, stat.st_mtime_nsec),
        ctime_ns: stamp_ns(stat.st_ctime, stat.st_ctime_nsec),
        // As `meta_of` (std's `MetadataExt::dev`) and the listing's `Meta` widen it.
        #[cfg(target_os = "linux")]
        dev: stat.st_dev,
        #[cfg(not(target_os = "linux"))]
        dev: u64::from_ne_bytes(i64::from(stat.st_dev).to_ne_bytes()),
        #[cfg(target_os = "linux")]
        mode: stat.st_mode,
        #[cfg(not(target_os = "linux"))]
        mode: u32::from(stat.st_mode),
    }
}

/// The root's directory, opened once for a batch of `fstatat`s relative to it.
#[cfg(unix)]
fn open_dir(root: &Path) -> io::Result<std::os::fd::OwnedFd> {
    with_c_path(root, crate::raw::open_dir)
        // alloc: an error path.
        .map_err(|error| io::Error::new(error.kind(), format!("{}: {error}", root.display())))
}

/// One name's stamp, relative to the directory `dir`.
#[cfg(unix)]
pub(crate) fn stamp_at(dir: std::os::fd::BorrowedFd<'_>, name: &core::ffi::CStr) -> Stamp {
    match crate::raw::stat_at(dir, name) {
        Ok(stat) => stamp_of(&stat),
        Err(error) => match error.raw_os_error() {
            Some(code) if code == i32::from(Errno::NoEnt.raw()) || code == i32::from(Errno::NotDir.raw()) => Stamp::GONE,
            Some(_) | None => Stamp::UNKNOWN,
        },
    }
}

/// How many names one thread of a sweep stamps.
#[cfg(unix)]
const SWEEP_CHUNK: usize = 256;

/// How many threads stamp `names` names: one per [`SWEEP_CHUNK`] of them, at most one per core.
/// Measured by `examples/stat_cost.rs` on APFS (macOS arm64, warm, 870 names): one thread at a
/// chunk of 2,048 took a median 673 µs (0.77 µs a name); four at 256 take 544 µs (0.63 µs), the
/// spawns costing back much of the split, for about three times the CPU.
#[cfg(unix)]
fn sweepers(names: usize, cores: usize) -> usize {
    crate::chunks_for(names, SWEEP_CHUNK).clamp(1, cores.max(1))
}

/// Every name's stamp, in order: [`crate::Effect::Stamp`] where the system has no batched
/// stat, as `fstatat`s relative to the root on [`sweepers`] threads at once. Fails only when
/// the root cannot be opened.
#[cfg(unix)]
pub(crate) fn stamps(root: &Path, names: &Names) -> io::Result<Vec<Stamp>> {
    use std::os::fd::AsFd as _;
    let dir = open_dir(root)?;
    let dir = dir.as_fd();
    // alloc: the batch's payload.
    let mut out = vec![Stamp::GONE; names.len()];
    let threads =
        sweepers(names.len(), std::thread::available_parallelism().map_or(1, |it| it.get()));
    if threads == 1 {
        for (at, stamp) in out.iter_mut().enumerate() {
            *stamp = stamp_at(dir, names.c_str(at));
        }
        return Ok(out);
    }
    let each = crate::chunks_for(names.len(), threads);
    std::thread::scope(|scope| {
        for (n, stamps) in out.chunks_mut(each).enumerate() {
            scope.spawn(move || {
                for (at, stamp) in stamps.iter_mut().enumerate() {
                    *stamp = stamp_at(dir, names.c_str(n * each + at));
                }
            });
        }
    });
    Ok(out)
}

/// What is directly in `dir` (named `name` under the root), each with its stamp, sorted by
/// name; symbolic links are stamped themselves. macOS lists with `getattrlistbulk`
/// ([`bulk::entries`]).
#[cfg(all(unix, not(target_os = "macos")))]
pub(crate) fn entries(dir: &Path, name: &crate::DirName) -> io::Result<crate::Listing> {
    use std::os::{fd::AsFd as _, unix::ffi::OsStrExt as _};
    let fd = open_dir(dir)?;
    // clone: the listing's directory, a refcount.
    let mut found = crate::ListingBuilder::new(name.share());
    // alloc: once per listing, std's handle of the directory.
    let read = std::fs::read_dir(dir)
        .map_err(|error| io::Error::new(error.kind(), format!("{}: {error}", dir.display())));
    for entry in read? {
        let entry = entry?;
        // alloc: std's copy of the entry's name.
        let leaf = entry.file_name();
        let stamp = with_c_path(Path::new(&leaf), |leaf| Ok(stamp_at(fd.as_fd(), leaf)))?;
        found.push(leaf.as_bytes(), stamp)?;
    }
    Ok(found.finish()?)
}

/// Invariant: a sync and a barrier of a file sealed read-only (mode 0444, as the store
/// seals a placed output) succeed on the real file system through `driver`, which runs at
/// `root`, a directory of the test's own; a sync or a barrier of a missing file makes it, as
/// before; and a file a sync kept (`uring.rs`'s `Kept::read_only`) is appended to after it.
/// The control: the open the drivers made before, for writing, of the sealed file is refused
/// with permission denied, and so is an append to it through `driver` (an open for writing,
/// as a sync's was before). As root, whom the kernel lets write any file, both are granted, and asserted so.
/// For each driver's own test (`kqueue.rs`, `uring.rs`, `threads.rs` through either).
#[cfg(all(test, unix))]
pub(crate) fn assert_syncs_a_sealed_file(driver: &mut impl crate::Driver, root: &Path) {
    use crate::{Done, Effect, IoError, Tag};
    let name = |it: &str| some(FileName::new(it));
    let mut one = |effect: Effect| {
        let mut seen = Vec::new();
        if let Err(error) = crate::run_until_idle(&mut *driver, &mut vec![effect], |done, _| {
            seen.push(done.done)
        }) {
            panic!("the effect ends: {error:?}");
        }
        let [done] = &seen[..] else { panic!("{seen:?}") };
        done.clone()
    };
    ok(std::fs::create_dir_all(root.join("sealed")));
    let sealed = root.join("sealed/out");
    ok(std::fs::write(&sealed, b"placed"));
    ok(seal(&sealed, 0o444));
    let out = name("sealed/out");
    assert_eq!(one(Effect::Sync { file: out.clone(), tag: Tag(1) }), Done::Synced);
    assert_eq!(one(Effect::Barrier { file: out.clone(), tag: Tag(2) }), Done::Ordered);
    assert_eq!(one(Effect::Sync { file: out.clone(), tag: Tag(3) }), Done::Synced);

    let root_user = crate::raw::euid() == 0;
    let before = OpenOptions::new().append(true).create(true).open(&sealed);
    match root_user {
        false => assert_eq!(
            before.as_ref().map(|_| ()).map_err(io::Error::kind),
            Err(io::ErrorKind::PermissionDenied),
            "the control: the write-open a sync made before is refused"
        ),
        true => assert!(before.is_ok(), "root opens a read-only file for writing: {before:?}"),
    }
    drop(before);
    let append = one(Effect::Append { file: out.clone(), bytes: b"!".to_vec(), tag: Tag(4) });
    match root_user {
        false => assert!(
            matches!(&append, Done::Failed(IoError(why)) if why.contains("Permission denied")),
            "the control: an append to the sealed file is refused: {append:?}"
        ),
        true => assert_eq!(append, Done::Appended),
    }
    if !root_user {
        assert_eq!(ok(std::fs::read(&sealed)), b"placed");
    }

    // Missing: made, as a sync and a barrier always made it.
    assert_eq!(one(Effect::Sync { file: name("sealed/new"), tag: Tag(5) }), Done::Synced);
    assert_eq!(ok(std::fs::read(root.join("sealed/new"))), b"");
    assert_eq!(one(Effect::Barrier { file: name("sealed/barrier"), tag: Tag(6) }), Done::Ordered);
    assert!(root.join("sealed/barrier").is_file());

    // A writable file a sync opened first is appended to after it, through a descriptor that
    // can write.
    ok(std::fs::write(root.join("sealed/plain"), b"plain"));
    let plain = name("sealed/plain");
    assert_eq!(one(Effect::Sync { file: plain.clone(), tag: Tag(7) }), Done::Synced);
    let more = Effect::Append { file: plain.clone(), bytes: b" more".to_vec(), tag: Tag(8) };
    assert_eq!(one(more), Done::Appended);
    assert_eq!(one(Effect::Sync { file: plain, tag: Tag(9) }), Done::Synced);
    assert_eq!(ok(std::fs::read(root.join("sealed/plain"))), b"plain more");
    // Writable again, so the test's directory can be removed.
    ok(set_mode(&sealed, 0o644));
}

#[cfg(all(test, unix))]
mod tests {
    use super::{
        Names, OpenOptions, SWEEP_CHUNK, Stamp, barrier, io, link, making_parent_unsynced,
        open_dir, remove, rename, seal, set_mode, stamp_at, stamps, stat, sweepers, sync,
        sync_existing, truncate_existing, write_atomically, write_back, write_unsynced_via_temporary,
        write_via_temporary,
    };
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    use super::{open_source, prewarm};
    use crate::{ok, some};

    #[test]
    fn failed_exclusive_create_preserves_the_other_writers_file() {
        let root = dir("write-collision");
        let target = root.join("target");
        let temporary = root.join("temporary");
        ok(std::fs::write(&target, b"old"));
        ok(std::fs::write(&temporary, b"other"));
        for sync in [true, false] {
            let result = if sync {
                write_via_temporary(&target, &temporary, b"new").map(|_| ())
            } else {
                write_unsynced_via_temporary(&target, &temporary, b"new")
            };
            let error = result.unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::AlreadyExists);
            assert_eq!(ok(std::fs::read(&temporary)), b"other");
            assert_eq!(ok(std::fs::read(&target)), b"old");
        }
    }

    #[test]
    fn existing_operations_never_create_a_missing_name_or_parent() {
        let root = dir("existing-only");
        for path in [root.join("file"), root.join("missing/file")] {
            assert_eq!(truncate_existing(&path, 3).unwrap_err().kind(), io::ErrorKind::NotFound);
            assert_eq!(sync_existing(&path).unwrap_err().kind(), io::ErrorKind::NotFound);
        }
        assert!(ok(std::fs::read_dir(&root)).next().is_none());
    }

    /// The invariant ([`assert_syncs_a_sealed_file`]'s, on the file calls every driver but the
    /// ring's makes): [`sync`] and [`barrier`] of a file sealed read-only succeed, and of a
    /// missing one make it. The control: the write-open they made before is refused.
    #[test]
    fn a_sync_of_a_file_sealed_read_only_succeeds() {
        let root = dir("sync-sealed");
        let sealed = root.join("sealed");
        ok(std::fs::write(&sealed, b"placed"));
        ok(seal(&sealed, 0o444));
        ok(sync(&sealed));
        ok(sync_existing(&sealed));
        ok(barrier(&sealed));
        ok(write_back(&sealed));
        let before = OpenOptions::new().append(true).create(true).open(&sealed);
        match crate::raw::euid() {
            // Root, whom the kernel lets write any file.
            0 => assert!(before.is_ok(), "{before:?}"),
            _ => assert_eq!(
                before.map(|_| ()).map_err(|error| error.kind()),
                Err(io::ErrorKind::PermissionDenied),
                "the control: the write-open a sync made before is refused"
            ),
        }
        ok(sync(&root.join("made")));
        assert_eq!(ok(std::fs::read(root.join("made"))), b"");
        ok(barrier(&root.join("ordered")));
        assert!(root.join("ordered").is_file());
        ok(set_mode(&sealed, 0o644));
        ok(std::fs::remove_dir_all(root));
    }

    /// A new empty directory for the test `name`, removed when the guard drops.
    fn dir(name: &str) -> crate::temp::TempDir {
        crate::temp::TempDir::for_test(&format!("blaze-fs-{name}-"))
    }

    /// Pins C1 of review 4: a seal of a symbolic link is refused, naming the link, and the
    /// file it points to keeps its mode (the seal acts on the descriptor of the name itself,
    /// never through the link).
    #[test]
    fn a_seal_of_a_symbolic_link_is_refused_and_leaves_the_target_alone() {
        use std::os::unix::fs::PermissionsExt as _;
        let root = dir("seal-link");
        let target = root.join("target");
        ok(std::fs::write(&target, b"bytes"));
        ok(std::fs::set_permissions(&target, std::fs::Permissions::from_mode(0o644)));
        let link = root.join("link");
        ok(std::os::unix::fs::symlink(&target, &link));
        let refused = seal(&link, 0o444).unwrap_err().to_string();
        assert!(refused.contains(crate::SEAL_THROUGH_A_LINK), "{refused}");
        assert!(refused.contains(&*link.to_string_lossy()), "{refused}");
        assert_eq!(ok(std::fs::metadata(&target)).permissions().mode() & 0o777, 0o644);
        ok(seal(&target, 0o444));
        assert_eq!(ok(std::fs::metadata(&target)).permissions().mode() & 0o777, 0o444);
        ok(std::fs::remove_dir_all(root));
    }

    /// [`prewarm`] asks for what the cache holds of `like`, and no more than `most`: a file
    /// just written is held whole, so all of it is asked for in the other; a `most` under its
    /// length is all that is asked for; a file that holds nothing in memory to learn from (it
    /// is empty, or is not there) asks for nothing; and a file to read ahead in that is not
    /// there fails.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn a_prewarm_asks_for_what_the_cache_holds_up_to_its_most() {
        let root = dir("prewarm");
        let (like, file) = (root.join("like"), root.join("file"));
        let bytes: Vec<u8> = (0..251).cycle().take(1 << 20).collect();
        ok(std::fs::write(&like, &bytes));
        ok(std::fs::write(&file, &bytes));
        assert_eq!(ok(prewarm(&like, &file, u64::MAX)), crate::wide_len(bytes.len()));
        assert_eq!(ok(prewarm(&like, &file, 4096)), 4096);
        // What both hold: a shorter `file` is asked for no more than its length.
        ok(std::fs::write(&file, &bytes[..12345]));
        assert_eq!(ok(prewarm(&like, &file, u64::MAX)), 12345);
        ok(std::fs::write(&file, b""));
        assert_eq!(ok(prewarm(&like, &file, u64::MAX)), 0);
        // A `like` that is not there holds nothing; a `file` that is not there fails.
        assert_eq!(ok(prewarm(&root.join("none"), &file, u64::MAX)), 0);
        assert!(prewarm(&like, &root.join("none"), u64::MAX).is_err());
        ok(std::fs::remove_dir_all(root));
    }

    /// A seal of a FIFO is refused as no regular file, without blocking on its open
    /// (`O_NONBLOCK`): a test that hangs here is that fix undone.
    #[test]
    fn a_seal_of_a_fifo_is_refused_without_blocking() {
        let root = dir("seal-fifo");
        let fifo = root.join("fifo");
        // std's `mkfifo` is unstable, and this module makes no raw calls.
        assert!(ok(std::process::Command::new("mkfifo").arg(&fifo).status()).success());
        let refused = seal(&fifo, 0o444).unwrap_err().to_string();
        assert!(
            refused.contains(crate::SEAL_OF_NO_FILE) && refused.contains("a FIFO"),
            "{refused}"
        );
        ok(std::fs::remove_dir_all(root));
    }

    /// Pins C1 of review 5: a socket fails its open before any `fstat` (`ENXIO`, `EOPNOTSUPP`);
    /// a clone from it and a seal of it are still refused as no regular file, naming it, so the
    /// store writes the file again rather than failing the place with the open's error.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn a_socket_is_refused_as_no_regular_file_by_a_clone_and_a_seal() {
        let root = dir("socket");
        let socket = root.join("sock");
        let _listener = ok(std::os::unix::net::UnixListener::bind(&socket));
        let refused = open_source(&socket).unwrap_err().to_string();
        assert!(
            refused.contains(crate::CLONE_OF_NO_FILE) && refused.contains("a socket"),
            "{refused}"
        );
        let refused = seal(&socket, 0o444).unwrap_err().to_string();
        assert!(
            refused.contains(crate::SEAL_OF_NO_FILE) && refused.contains("a socket"),
            "{refused}"
        );
        ok(std::fs::remove_dir_all(root));
    }

    /// Pins C3 of review 4: a stat that does not follow ([`crate::Effect::Lstat`]) gives a
    /// symbolic link's own length; one that follows ([`crate::Effect::Stat`]) the target's.
    #[test]
    fn a_stat_not_followed_gives_the_link_its_own_length() {
        let root = dir("lstat");
        let target = root.join("target");
        ok(std::fs::write(&target, vec![7u8; 100_000]));
        let link = root.join("link");
        ok(std::os::unix::fs::symlink(&target, &link));
        let own = some(ok(stat(&link, false)));
        assert_eq!(own.len, crate::wide_len(target.as_os_str().len()), "the link's own length");
        assert!(!own.dir);
        assert_eq!(some(ok(stat(&link, true))).len, 100_000);
        ok(std::fs::remove_dir_all(root));
    }

    /// A write, rename or link whose directories are missing makes them and is done; one
    /// whose directory is there is done as asked. A rename of nothing fails and makes
    /// nothing, no directory of its target either (`Effect::Rename`; the conformance suite's
    /// `a_rename_of_nothing`, `conform/fs.rs`: before 2026-11-20 it made them and then failed).
    #[test]
    fn missing_directories_are_made_where_a_call_needs_them() {
        let root = dir("parents");
        ok(write_atomically(&root.join("a/b/whole"), b"whole"));
        assert_eq!(ok(std::fs::read(root.join("a/b/whole"))), b"whole");
        ok(write_atomically(&root.join("a/b/whole"), b"again"));
        assert_eq!(ok(std::fs::read(root.join("a/b/whole"))), b"again");
        ok(rename(&root.join("a/b/whole"), &root.join("c/d/moved")));
        assert_eq!(ok(std::fs::read(root.join("c/d/moved"))), b"again");
        ok(link(&root.join("c/d/moved"), &root.join("e/linked")));
        assert_eq!(ok(std::fs::read(root.join("e/linked"))), b"again");
        let missing = rename(&root.join("nothing"), &root.join("f/to")).unwrap_err();
        assert_eq!(missing.kind(), io::ErrorKind::NotFound);
        assert!(!root.join("f").exists(), "a rename of nothing made its target's directory");
        let appended = root.join("g/h");
        let opened = making_parent_unsynced(&appended, || {
            OpenOptions::new().create(true).append(true).open(&appended)
        });
        ok(std::io::Write::write_all(&mut ok(opened), b"line"));
        assert_eq!(ok(std::fs::read(root.join("g/h"))), b"line");
        let under_a_file = write_atomically(&root.join("e/linked/under"), b"x").unwrap_err();
        assert_eq!(under_a_file.raw_os_error(), Some(i32::from(blaze_sys::Errno::NotDir.raw())));
        ok(std::fs::remove_dir_all(root));
    }

    /// A remove unlinks a file or symbolic link, removes an empty directory, is done when
    /// nothing is there, and fails on a directory that is not empty, leaving it.
    #[test]
    fn a_remove_takes_files_links_and_empty_directories() {
        let root = dir("remove");
        ok(std::fs::write(root.join("file"), b"x"));
        ok(std::fs::create_dir(root.join("empty")));
        ok(std::fs::create_dir_all(root.join("full/in")));
        ok(std::os::unix::fs::symlink(root.join("full"), root.join("link")));
        for it in ["file", "empty", "link", "missing"] {
            ok(remove(&root.join(it)));
            assert!(std::fs::symlink_metadata(root.join(it)).is_err(), "{it}");
        }
        assert!(remove(&root.join("full")).is_err());
        assert!(root.join("full/in").is_dir());
        ok(std::fs::remove_dir_all(root));
    }

    /// A sweep takes a thread per [`SWEEP_CHUNK`] names, never more than the cores and never
    /// none; the chunks the threads take cover every name once.
    #[test]
    fn a_sweep_takes_a_thread_per_chunk_up_to_the_cores() {
        assert_eq!(sweepers(0, 16), 1);
        assert_eq!(sweepers(SWEEP_CHUNK, 16), 1);
        assert_eq!(sweepers(SWEEP_CHUNK + 1, 16), 2);
        assert_eq!(sweepers(50_000, 16), 16);
        assert_eq!(sweepers(50_000, 256), crate::chunks_for(50_000usize, SWEEP_CHUNK));
        assert_eq!(sweepers(50_000, 0), 1);
        for names in [1, SWEEP_CHUNK, SWEEP_CHUNK + 1, 50_000, 1 << 20] {
            for cores in [1, 3, 8, 16, 64, 256] {
                let threads = sweepers(names, cores);
                let each = crate::chunks_for(names, threads);
                assert!(threads <= cores.max(1) && (threads - 1) * each < names, "{names} {cores}");
            }
        }
    }

    /// A sweep over more names than one thread takes gives each name its own stamp, in order:
    /// the files are there, the rest gone.
    #[test]
    fn a_sweep_on_many_threads_keeps_each_stamp_in_its_place() {
        use std::os::fd::AsFd as _;
        let root = dir("sweep");
        let count = 3 * SWEEP_CHUNK + 5;
        let mut names = Names::default();
        for at in 0..count {
            let name = format!("f{at}");
            if at % 3 == 0 {
                ok(std::fs::write(root.join(&name), vec![b'x'; at % 7]));
            }
            assert!(names.push_str(&name));
        }
        let swept = ok(stamps(&root, &names));
        assert_eq!(swept.len(), count);
        let one = ok(open_dir(&root));
        for (at, stamp) in swept.iter().enumerate() {
            assert_eq!(*stamp, stamp_at(one.as_fd(), names.c_str(at)), "name {at}");
            match at % 3 {
                0 => assert_eq!(stamp.size, crate::wide_len(at % 7), "name {at}"),
                _ => assert_eq!(*stamp, Stamp::GONE, "name {at}"),
            }
        }
        ok(std::fs::remove_dir_all(root));
    }

    /// `write_atomically` (macOS `F_BARRIERFSYNC` + single `F_FULLFSYNC` in `RenamedPath::commit`)
    /// creates nested parent directories, writes exact bytes, atomically replaces existing
    /// contents, leaves no temporary files behind, and cross-directory `rename` succeeds.
    #[test]
    fn write_atomically_round_trips_and_replaces_existing_file() {
        let root = dir("atomic-roundtrip");
        let target = root.join("deep/nested/file.bin");
        let first = vec![0x42u8; 32 << 10];
        ok(write_atomically(&target, &first));
        assert_eq!(ok(std::fs::read(&target)), first);

        let second = b"replaced atomically".to_vec();
        ok(write_atomically(&target, &second));
        assert_eq!(ok(std::fs::read(&target)), second);

        // No leftover temp files next to `target`.
        let names: Vec<_> = ok(std::fs::read_dir(some(target.parent())))
            .map(|e| ok(e).file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(names, vec!["file.bin"]);

        // Cross-directory durable rename.
        let moved = root.join("other/place/moved.bin");
        ok(rename(&target, &moved));
        assert!(!target.exists());
        assert_eq!(ok(std::fs::read(&moved)), second);
        ok(std::fs::remove_dir_all(root));
    }
}
