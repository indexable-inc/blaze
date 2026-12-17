//! Kernel-enforced capability confinement (`openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)`
//! where the kernel has it and allows it, else an `openat` + `O_NOFOLLOW` component walk: one
//! [`BeneathRoute`] chosen once per process, never switched on a failure) and zero-memset uninitialized
//! `pread` directly into a caller's `blaze_own::Vec<u8, A>`.

use core::{alloc::Allocator, mem::MaybeUninit};
use std::{
    fs::File,
    io,
    path::Path,
};

#[cfg(unix)]
use blaze_own::Share as _;

#[cfg(unix)]
use blaze_sys::{
    Errno, Fd, Path as SysPath,
    posix::{io as sys_io, proc as sys_proc, types::off_t},
};
#[cfg(unix)]
use std::os::fd::{AsFd as _, AsRawFd as _, BorrowedFd, FromRawFd as _, OwnedFd, RawFd};

use crate::{FileName, threads::inline::LentRead};

#[cfg(unix)]
use crate::raw::INTERRUPTS_MOST;

/// A cached kernel directory descriptor (`O_RDONLY | O_DIRECTORY | O_CLOEXEC`) for a driver's
/// root directory. Kept once per [`crate::threads::inline::Inline`] so confined opens start
/// directly at `root_fd` instead of walking the absolute path prefix from `/` on every call.
pub(crate) struct RootDir {
    #[cfg(unix)]
    fd: Option<OwnedFd>,
}

impl RootDir {
    /// Opens `root` as a directory descriptor if it exists; `None` if it cannot be opened yet
    /// (for example a root created lazily later), in which case callers open `root` on demand.
    pub(crate) fn open(root: &Path) -> RootDir {
        #[cfg(unix)]
        {
            RootDir { fd: open_dir_fd(root).ok() }
        }
        #[cfg(not(unix))]
        {
            let _ = root;
            RootDir {}
        }
    }

    #[cfg(unix)]
    pub(crate) fn as_fd(&self) -> Option<BorrowedFd<'_>> {
        self.fd.as_ref().map(|f| f.as_fd())
    }
}

#[cfg(unix)]
fn open_dir_fd(path: &Path) -> io::Result<OwnedFd> {
    super::with_c_path(path, |cpath| {
        let flags = sys_io::OpenFlags::READ | sys_io::OpenFlags::DIRECTORY | sys_io::OpenFlags::CLOSE_ON_EXEC;
        let mut interrupted = 0;
        loop {
            match sys_io::open(SysPath::new(cpath), flags, 0) {
                Ok(fd) => {
                    #[expect(unsafe_code, reason = "transferring sole ownership of freshly opened directory fd from blaze-sys")]
                    // SAFETY: `sys_io::open` returned a freshly opened descriptor owned exclusively by `fd`.
                    return Ok(unsafe { OwnedFd::from_raw_fd(fd.into_raw()) });
                }
                Err(Errno::Intr) if interrupted < INTERRUPTS_MOST => {
                    interrupted += 1;
                }
                Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
            }
        }
    })
}

/// How an open beneath a driver's root ([`open_beneath_readonly`], [`open_beneath_dir`]) keeps
/// to the root on this system: chosen once per process ([`beneath_route`]) from a stated fact,
/// said once under a span, and never switched on a failure (rules 3 and 78). The chosen
/// route's failure is the error, naming the file ([`BeneathRefused`]).
#[cfg(unix)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BeneathRoute {
    /// `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` (Linux 5.6): the kernel resolves the
    /// whole path in one call.
    #[cfg(target_os = "linux")]
    Openat2,
    /// `openat(O_NOFOLLOW)` a component at a time from the root's descriptor, because of `why`.
    Walk { why: WalkWhy },
}

/// Why [`BeneathRoute::Walk`] is the route here: the fact it was chosen from.
#[cfg(unix)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WalkWhy {
    /// Not Linux: the system has no `openat2` (macOS).
    #[cfg(not(target_os = "linux"))]
    NotLinux,
    /// The kernel lacks `openat2`: its probe answered `ENOSYS` (a kernel before 5.6).
    #[cfg(target_os = "linux")]
    KernelLacksOpenat2,
    /// `openat2` is denied in this process: its probe answered `EPERM` or `EACCES` (a seccomp
    /// filter or a sysctl), whether or not the kernel has it. A different fact from
    /// [`WalkWhy::KernelLacksOpenat2`], said apart.
    #[cfg(target_os = "linux")]
    Openat2Denied,
}

#[cfg(unix)]
impl BeneathRoute {
    /// The route and why, as its span and its errors say it.
    const fn name(self) -> &'static str {
        match self {
            #[cfg(target_os = "linux")]
            BeneathRoute::Openat2 => "openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)",
            #[cfg(not(target_os = "linux"))]
            BeneathRoute::Walk { why: WalkWhy::NotLinux } => {
                "openat(O_NOFOLLOW) a component at a time (no openat2 on this system)"
            }
            #[cfg(target_os = "linux")]
            BeneathRoute::Walk { why: WalkWhy::KernelLacksOpenat2 } => {
                "openat(O_NOFOLLOW) a component at a time (the kernel lacks openat2: ENOSYS)"
            }
            #[cfg(target_os = "linux")]
            BeneathRoute::Walk { why: WalkWhy::Openat2Denied } => {
                "openat(O_NOFOLLOW) a component at a time (openat2 is denied here: EPERM/EACCES, a seccomp filter or a sysctl)"
            }
        }
    }
}

#[cfg(unix)]
impl core::fmt::Display for BeneathRoute {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.name())
    }
}

/// What the system says of `openat2`: the one input of [`choose_route`].
#[cfg(unix)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Openat2Fact {
    /// Not Linux.
    #[cfg(not(target_os = "linux"))]
    NotThisOs,
    /// Present and allowed (`KernelFacts`' probe: `EINVAL` for a too-short `how`).
    #[cfg(target_os = "linux")]
    Present,
    /// `ENOSYS`.
    #[cfg(target_os = "linux")]
    Absent,
    /// `EPERM` or `EACCES`.
    #[cfg(target_os = "linux")]
    Denied,
}

/// The route a system with `openat2` as `fact` says takes: `openat2` where it is there and
/// allowed, else the walk with the reason kept apart (absent is not denied).
#[cfg(unix)]
const fn choose_route(fact: Openat2Fact) -> BeneathRoute {
    match fact {
        #[cfg(not(target_os = "linux"))]
        Openat2Fact::NotThisOs => BeneathRoute::Walk { why: WalkWhy::NotLinux },
        #[cfg(target_os = "linux")]
        Openat2Fact::Present => BeneathRoute::Openat2,
        #[cfg(target_os = "linux")]
        Openat2Fact::Absent => BeneathRoute::Walk { why: WalkWhy::KernelLacksOpenat2 },
        #[cfg(target_os = "linux")]
        Openat2Fact::Denied => BeneathRoute::Walk { why: WalkWhy::Openat2Denied },
    }
}

/// Why the system's facts could not be had: blaze-sys's [`KernelFacts`] probe answered
/// something it should not (Linux); nothing elsewhere.
///
/// [`KernelFacts`]: blaze_sys::linux::probe::KernelFacts
#[cfg(target_os = "linux")]
type FactsError = blaze_sys::linux::probe::ProbeError;
#[cfg(all(unix, not(target_os = "linux")))]
type FactsError = core::convert::Infallible;

/// The system's `openat2` fact. On Linux, blaze-sys's one probe home, [`KernelFacts::probe`]
/// (`openat2(-1, NULL, NULL, 0)`: `EINVAL` present, `ENOSYS` absent, `EPERM`/`EACCES` denied).
///
/// The end state: the top-level process's `KernelFacts`, probed before its second thread, is
/// handed down to the driver and its [`crate::threads::inline::Inline`] (rule 75), and this
/// process-wide probe goes. Nothing makes one at the top yet; only `presence(Openat2)` is read
/// here, which the probe answers truly in a process with threads too.
///
/// [`KernelFacts::probe`]: blaze_sys::linux::probe::KernelFacts::probe
#[cfg(unix)]
fn openat2_fact() -> Result<Openat2Fact, FactsError> {
    #[cfg(target_os = "linux")]
    {
        use blaze_sys::linux::probe::{Fact, KernelFacts, Presence};
        let facts = KernelFacts::probe()?;
        Ok(match facts.presence(Fact::Openat2) {
            Presence::Present => Openat2Fact::Present,
            Presence::Absent => Openat2Fact::Absent,
            Presence::Denied => Openat2Fact::Denied,
        })
    }
    #[cfg(not(target_os = "linux"))]
    {
        Ok(Openat2Fact::NotThisOs)
    }
}

/// The route of this process, decided once.
#[cfg(unix)]
static ROUTE: std::sync::OnceLock<Result<BeneathRoute, FactsError>> = std::sync::OnceLock::new();

/// This process's [`BeneathRoute`]: decided the first time from [`openat2_fact`] and said once
/// under a span naming the route and why; the facts' probe failing is the error, every time.
#[cfg(unix)]
pub(crate) fn beneath_route() -> io::Result<BeneathRoute> {
    let mut decided_now = false;
    let decided = *ROUTE.get_or_init(|| {
        decided_now = true;
        openat2_fact().map(choose_route)
    });
    // alloc: an error path.
    let route = decided.map_err(io::Error::other)?;
    if decided_now && crate::lock::installed().is_some() {
        crate::lock::io_wait("opens beneath a root by", route.name(), || ());
    }
    Ok(route)
}

/// An open beneath the driver's root that its route refused: the route, the file, and the
/// kernel's answer (whose kind the `io::Error` carrying it keeps).
#[cfg(unix)]
#[derive(Debug)]
pub(crate) struct BeneathRefused {
    pub(crate) route: BeneathRoute,
    pub(crate) rel: FileName,
    pub(crate) error: io::Error,
}

#[cfg(unix)]
impl core::fmt::Display for BeneathRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "opening {} beneath the driver's root by {}: {}", self.rel, self.route, self.error)
    }
}

#[cfg(unix)]
impl core::error::Error for BeneathRefused {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// `error` of `route` opening `rel`, as an `io::Error` of the same kind naming them.
#[cfg(unix)]
fn refused(route: BeneathRoute, rel: &FileName, error: io::Error) -> io::Error {
    let kind = error.kind();
    // alloc: an error path.
    io::Error::new(kind, BeneathRefused { route, rel: rel.share(), error })
}

/// Opens `rel` beneath `root` strictly without following any symbolic link in any intermediate
/// directory or at the final leaf, by this process's [`BeneathRoute`]
/// (`openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)`, or `O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK`
/// component-by-component via `openat`).
#[cfg(unix)]
pub(crate) fn open_beneath_readonly(root_dir: &RootDir, root: &Path, rel: &FileName) -> io::Result<File> {
    let route = beneath_route()?;
    let owned_root;
    let base_fd: BorrowedFd<'_> = match root_dir.as_fd() {
        Some(fd) => fd,
        None => {
            owned_root = open_dir_fd(root)?;
            owned_root.as_fd()
        }
    };
    let opened = match route {
        #[cfg(target_os = "linux")]
        BeneathRoute::Openat2 => {
            use blaze_sys::linux::OpenFlags;
            openat2_beneath(base_fd, rel, OpenFlags::READ | OpenFlags::NONBLOCK).map(File::from)
        }
        BeneathRoute::Walk { .. } => walk_openat_nofollow(base_fd, rel),
    };
    opened.map_err(|error| refused(route, rel, error))
}

/// [`BeneathRoute::Openat2`]: `rel` opened beneath `base_fd` with `flags`, close-on-exec, in
/// one `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)`. Every answer but `EINTR` is the
/// error, `ENOSYS` and `EPERM` too: the route was chosen from the facts before the call.
#[cfg(target_os = "linux")]
fn openat2_beneath(
    base_fd: BorrowedFd<'_>,
    rel: &FileName,
    flags: blaze_sys::linux::OpenFlags,
) -> io::Result<OwnedFd> {
    use blaze_sys::{
        Errno,
        linux::{OpenFlags, OpenHow, Resolve},
    };
    let how = OpenHow::new(flags | OpenFlags::CLOSE_ON_EXEC, 0, Resolve::BENEATH | Resolve::NO_SYMLINKS);
    super::with_c_path(Path::new(rel.as_str()), |cpath| {
        let mut interrupted = 0;
        loop {
            let opened = blaze_sys::linux::openat2(
                blaze_sys::Fd::new(base_fd.as_raw_fd()),
                blaze_sys::Path::new(cpath),
                &how,
            );
            match opened {
                #[expect(unsafe_code, reason = "a freshly opened kernel file descriptor, handed from blaze-sys's owner")]
                // SAFETY: the call opened it for this caller alone; owned once from here.
                Ok(fd) => return Ok(unsafe { OwnedFd::from_raw_fd(fd.into_raw()) }),
                Err(Errno::Intr) if interrupted < INTERRUPTS_MOST => {
                    interrupted += 1;
                }
                Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
            }
        }
    })
}

#[cfg(unix)]
fn walk_openat_nofollow(base_fd: BorrowedFd<'_>, rel: &FileName) -> io::Result<File> {
    let raw_rel = rel.as_str();
    let mut parts = raw_rel.split('/').peekable();
    let mut owned_cur: Option<OwnedFd> = None;

    while let Some(part) = parts.next() {
        if part.is_empty() || part == "." || part == ".." {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid relative path component"));
        }
        let is_last = parts.peek().is_none();
        let dir_raw = match &owned_cur {
            Some(fd) => fd.as_raw_fd(),
            None => base_fd.as_raw_fd(),
        };
        let flags = if is_last {
            sys_io::OpenFlags::READ
                | sys_io::OpenFlags::NO_FOLLOW
                | sys_io::OpenFlags::CLOSE_ON_EXEC
                | sys_io::OpenFlags::NONBLOCK
        } else {
            sys_io::OpenFlags::READ
                | sys_io::OpenFlags::DIRECTORY
                | sys_io::OpenFlags::NO_FOLLOW
                | sys_io::OpenFlags::CLOSE_ON_EXEC
        };
        let next_fd = openat_one(dir_raw, part, flags)?;
        if is_last {
            return Ok(File::from(next_fd));
        }
        owned_cur = Some(next_fd);
    }
    Err(io::Error::new(io::ErrorKind::InvalidInput, "empty relative path"))
}

#[cfg(unix)]
fn openat_one(dir_fd: RawFd, component: &str, flags: sys_io::OpenFlags) -> io::Result<OwnedFd> {
    super::with_c_path(Path::new(component), |cpath| {
        let mut interrupted = 0;
        loop {
            match sys_io::openat(Fd::new(dir_fd), SysPath::new(cpath), flags, 0) {
                Ok(fd) => {
                    #[expect(unsafe_code, reason = "transferring sole ownership of freshly opened fd from blaze-sys")]
                    // SAFETY: `sys_io::openat` returned a freshly opened descriptor owned exclusively by `fd`.
                    return Ok(unsafe { OwnedFd::from_raw_fd(fd.into_raw()) });
                }
                Err(Errno::Intr) if interrupted < INTERRUPTS_MOST => {
                    interrupted += 1;
                }
                Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
            }
        }
    })
}

// A joined path can follow a reparse point. Confined operations require
// handle-relative traversal, including for directory enumeration and removal.
#[cfg(not(unix))]
fn confinement_unavailable() -> io::Error {
    io::Error::new(io::ErrorKind::Unsupported, "handle-relative filesystem confinement unavailable on this platform")
}

#[cfg(not(unix))]
pub(crate) fn open_beneath_readonly(_root_dir: &RootDir, _root: &Path, _rel: &FileName) -> io::Result<File> {
    Err(confinement_unavailable())
}

/// Positional read directly into an uninitialized slice (zero `memset(0)` on Unix via `pread`).
#[cfg(unix)]
pub(crate) fn read_at_uninit(file: &File, into: &mut [MaybeUninit<u8>], at: u64) -> io::Result<usize> {
    if into.is_empty() {
        return Ok(0);
    }
    let count = into.len().min(usize::try_from(i32::MAX).unwrap_or(usize::MAX));
    off_t::try_from(at)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "offset exceeds off_t"))?;
    let mut interrupted = 0;
    loop {
        let dst = into.get_mut(..count).ok_or_else(|| io::Error::other("short pread buffer"))?;
        match sys_io::pread_uninit(Fd::new(file.as_raw_fd()), dst, at) {
            Ok(n) if n <= count => return Ok(n),
            Ok(_) => return Err(io::Error::new(io::ErrorKind::InvalidData, "pread exceeded destination")),
            Err(Errno::Intr) if interrupted < INTERRUPTS_MOST => {
                interrupted += 1;
            }
            Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
        }
    }
}

#[cfg(not(unix))]
pub(crate) fn read_at_uninit(file: &File, into: &mut [MaybeUninit<u8>], at: u64) -> io::Result<usize> {
    for b in into.iter_mut() {
        b.write(0);
    }
    // SAFETY: every byte was initialized above and the slice keeps the exclusive borrow.
    #[expect(unsafe_code, reason = "all elements were initialized to 0 immediately above")]
    let slice = unsafe { core::slice::from_raw_parts_mut(into.as_mut_ptr().cast::<u8>(), into.len()) };
    super::read_at(file, slice, at)
}

/// Reads an already-opened regular `file` directly into `into`'s uninitialized spare capacity:
/// `fstat` for length, `try_reserve(len + 1)` (NO zero-fill!), `pread` directly into spare
/// capacity, and `set_len` once EOF confirms the full `stated` bytes. On `NoRoom`, `Moved`, or `Err`,
/// `into.len()` stays untouched.
pub(crate) fn read_open_into_vec<A: Allocator>(file: &File, into: &mut blaze_own::Vec<u8, A>) -> io::Result<LentRead> {
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "not a regular file"));
    }
    let stated = meta.len();
    let Some(asked) = super::whole_read_len(stated) else {
        return Ok(LentRead::NoRoom { len: stated });
    };
    if into.try_reserve(asked).is_err() {
        return Ok(LentRead::NoRoom { len: stated });
    }
    let start = into.len();
    let outcome = super::read_stated(stated, into.spare_capacity_mut(), |dst, at| {
        read_at_uninit(file, dst, at)
    })?;
    if matches!(outcome, LentRead::Read { .. }) {
        // SAFETY: try_reserve guaranteed start + asked fits. Read proves pread
        // initialized exactly the first asked - 1 spare bytes before EOF.
        #[expect(unsafe_code, reason = "publish only the initialized payload, excluding the probe")]
        unsafe {
            into.set_len(start + (asked - 1));
        }
    }
    Ok(outcome)
}

/// [`crate::Effect::ReadAll`] straight into `into`'s uninitialized spare capacity (zero
/// `memset(0)`, zero intermediate `Vec`, zero copy). A missing file reads as 0 bytes.
pub(crate) fn read_whole_into_vec<A: Allocator>(path: &Path, into: &mut blaze_own::Vec<u8, A>) -> io::Result<LentRead> {
    let file = match File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(LentRead::Read { len: 0 }),
        Err(error) => return Err(error),
    };
    read_open_into_vec(&file, into)
}

/// Kernel-confined read (whole file when `range` is `None`, or positional `[at..at+len]` when
/// `Some((at, len))`): opens `rel` strictly beneath `root_dir` via `openat`/`O_NOFOLLOW` (Linux:
/// `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)`) and reads straight into `into`'s
/// uninitialized spare capacity (zero `memset(0)`, zero intermediate copy).
pub(crate) fn read_confined_into_vec<A: Allocator>(
    root_dir: &RootDir,
    root: &Path,
    rel: &FileName,
    range: Option<(u64, usize)>,
    into: &mut blaze_own::Vec<u8, A>,
) -> io::Result<LentRead> {
    let file = match open_beneath_readonly(root_dir, root, rel) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(LentRead::NotFound),
        Err(error) => return Err(error),
    };
    let Some((at, len)) = range else {
        return read_open_into_vec(&file, into);
    };
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "not a regular file"));
    }
    if len == 0 {
        return Ok(LentRead::Read { len: 0 });
    }
    if into.try_reserve(len).is_err() {
        return Ok(LentRead::NoRoom { len: crate::wide_len(len) });
    }
    let start = into.len();
    let Some(spare) = into.spare_capacity_mut().get_mut(..len) else {
        return Ok(LentRead::NoRoom { len: crate::wide_len(len) });
    };
    let filled = super::read_spare_at(&file, spare, at)?;
    // SAFETY: each read initialized its returned prefix of the remaining reserved bytes.
    #[expect(unsafe_code, reason = "pread initialized exactly `filled` bytes at `start..start + filled` within reserved capacity")]
    unsafe {
        into.set_len(start + filled);
    }
    Ok(LentRead::Read { len: crate::wide_len(filled) })
}

/// Opens directory `rel` strictly beneath `root_dir` without following any symbolic link in any
/// component, by this process's [`BeneathRoute`] (`openat2(O_DIRECTORY | RESOLVE_BENEATH |
/// RESOLVE_NO_SYMLINKS)`, or component-by-component `openat(O_DIRECTORY | O_NOFOLLOW)`).
#[cfg(unix)]
fn open_beneath_dir(root_dir: &RootDir, root: &Path, rel: &FileName) -> io::Result<OwnedFd> {
    let route = beneath_route()?;
    let owned_root;
    let base_fd: BorrowedFd<'_> = match root_dir.as_fd() {
        Some(fd) => fd,
        None => {
            owned_root = open_dir_fd(root)?;
            owned_root.as_fd()
        }
    };
    let opened = match route {
        #[cfg(target_os = "linux")]
        BeneathRoute::Openat2 => {
            use blaze_sys::linux::OpenFlags;
            openat2_beneath(base_fd, rel, OpenFlags::READ | OpenFlags::DIRECTORY)
        }
        BeneathRoute::Walk { .. } => walk_dir_nofollow(base_fd, rel),
    };
    opened.map_err(|error| refused(route, rel, error))
}

/// [`BeneathRoute::Walk`] for a directory: each component `openat(O_DIRECTORY | O_NOFOLLOW)`.
#[cfg(unix)]
fn walk_dir_nofollow(base_fd: BorrowedFd<'_>, rel: &FileName) -> io::Result<OwnedFd> {
    let mut owned_cur: Option<OwnedFd> = None;
    let flags = sys_io::OpenFlags::READ
        | sys_io::OpenFlags::DIRECTORY
        | sys_io::OpenFlags::NO_FOLLOW
        | sys_io::OpenFlags::CLOSE_ON_EXEC;
    for part in rel.as_str().split('/') {
        if part.is_empty() || part == "." || part == ".." {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid relative directory component"));
        }
        let dir_raw = match &owned_cur {
            Some(fd) => fd.as_raw_fd(),
            None => base_fd.as_raw_fd(),
        };
        owned_cur = Some(openat_one(dir_raw, part, flags)?);
    }
    owned_cur.ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "empty relative directory"))
}

/// Walks every non-`.` / non-`..` entry of an open directory descriptor via `getdents64` on Linux.
#[cfg(target_os = "linux")]
fn for_each_entry(
    dir_fd: OwnedFd,
    mut visit: impl FnMut(BorrowedFd<'_>, &core::ffi::CStr) -> io::Result<()>,
) -> io::Result<()> {
    let borrowed = dir_fd.as_fd();
    let mut buf = [0u8; 16 << 10];
    let mut cbuf = [0u8; 256];
    let mut interrupted = 0;
    loop {
        let entries = match blaze_sys::linux::getdents64(Fd::new(borrowed.as_raw_fd()), &mut buf) {
            Ok(entries) => {
                interrupted = 0;
                entries
            }
            Err(Errno::Intr) if interrupted < INTERRUPTS_MOST => {
                interrupted += 1;
                continue;
            }
            Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
        };
        let mut any = false;
        for entry in entries {
            any = true;
            let bytes = entry.name;
            if bytes == b"." || bytes == b".." {
                continue;
            }
            let name = cbuf.get_mut(..=bytes.len()).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "directory entry name exceeds NAME_MAX")
            })?;
            let (nul, payload) = name.split_last_mut().ok_or_else(|| io::Error::other("missing NUL slot"))?;
            payload.copy_from_slice(bytes);
            *nul = 0;
            let cname = core::ffi::CStr::from_bytes_with_nul(name)
                .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
            visit(borrowed, cname)?;
        }
        if !any {
            return Ok(());
        }
    }
}

/// Walks every non-`.` / non-`..` entry of an open directory descriptor via `fdopendir` +
/// `readdir` on macOS.
#[cfg(target_os = "macos")]
fn for_each_entry(
    dir_fd: OwnedFd,
    mut visit: impl FnMut(BorrowedFd<'_>, &core::ffi::CStr) -> io::Result<()>,
) -> io::Result<()> {
    use blaze_sys::{macos::cold, posix::signal};
    use core::ffi::{c_char, c_void};
    use std::os::fd::IntoRawFd as _;

    /// `struct dirent` on 64-bit-inode macOS (`__DARWIN_STRUCT_DIRENTRY`, `<sys/dirent.h>`).
    #[repr(C)]
    struct MacDirent {
        d_ino: u64,
        d_seekoff: u64,
        d_reclen: u16,
        d_namlen: u16,
        d_type: u8,
        d_name: [c_char; 1024],
    }
    const _: () = assert!(size_of::<MacDirent>() == 1048);
    let layout = MaybeUninit::<MacDirent>::uninit();
    let base = layout.as_ptr();
    #[expect(unsafe_code, reason = "checking the Darwin dirent layout without reading it")]
    // SAFETY: both pointers are in the same allocation. No field is read or referenced.
    let offset = unsafe {
        core::ptr::addr_of!((*base).d_name).cast::<u8>().offset_from(base.cast::<u8>())
    };
    if offset != 21 {
        return Err(io::Error::other("unexpected Darwin dirent name offset"));
    }

    struct DirGuard(*mut c_void);
    impl Drop for DirGuard {
        fn drop(&mut self) {
            #[expect(unsafe_code, reason = "closing the DIR* opened by fdopendir")]
            // SAFETY: `self.0` is the live `DIR *` returned by `fdopendir`, closed once on drop.
            unsafe {
                cold::closedir(self.0);
            }
        }
    }
    let guard = crate::raw::retry_io(|| {
        #[expect(unsafe_code, reason = "fdopendir takes ownership only on success")]
        // SAFETY: the directory is open and exclusively owned throughout each failed attempt.
        let dir = unsafe { cold::fdopendir(dir_fd.as_raw_fd()) };
        if dir.is_null() {
            return Err(io::Error::last_os_error());
        }
        Ok(DirGuard(dir))
    })?;
    // The stream now owns the descriptor. Only closedir may close it.
    let _ = dir_fd.into_raw_fd();
    #[expect(unsafe_code, reason = "dirfd borrows the valid DIR* held by guard")]
    // SAFETY: `guard.0` is a live `DIR *` for the duration of this scope.
    let borrowed_raw = unsafe { cold::dirfd(guard.0) };
    if borrowed_raw < 0 {
        return Err(io::Error::last_os_error());
    }
    #[expect(unsafe_code, reason = "borrowed_raw is the valid fd owned by guard for the loop duration")]
    // SAFETY: `borrowed_raw` stays open until `guard` drops at the end of this function.
    let borrowed = unsafe { BorrowedFd::borrow_raw(borrowed_raw) };
    let mut interrupted = 0;
    loop {
        // Clear errno before readdir so we distinguish end-of-stream (errno == 0) from IO error.
        signal::set_errno(Errno::from_raw(0));
        #[expect(unsafe_code, reason = "readdir on our exclusively owned DIR*")]
        // SAFETY: `guard.0` is an exclusively owned live `DIR *`.
        let ent = unsafe { cold::readdir(guard.0) };
        if ent.is_null() {
            let code = signal::errno();
            if code == Errno::Intr && interrupted < INTERRUPTS_MOST {
                interrupted += 1;
                continue;
            }
            if code.raw() != 0 {
                return Err(io::Error::from_raw_os_error(i32::from(code.raw())));
            }
            return Ok(());
        }
        interrupted = 0;
        let ent = ent.cast::<MacDirent>();
        #[expect(unsafe_code, reason = "ent is non-null from readdir; d_name is NUL-terminated C string")]
        // SAFETY: `ent` is a valid non-null Darwin `struct dirent *` live until the next `readdir`
        // call, and `d_name` is guaranteed NUL-terminated within its 1024-byte array.
        let cname = unsafe { core::ffi::CStr::from_ptr((&raw const (*ent).d_name).cast()) };
        let bytes = cname.to_bytes();
        if bytes == b"." || bytes == b".." {
            continue;
        }
        visit(borrowed, cname)?;
    }
}

/// Kernel-confined directory listing: opens `rel` strictly beneath `root_dir` without following
/// any symbolic link (`openat2(O_DIRECTORY | RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` on Linux,
/// component `openat(O_DIRECTORY | O_NOFOLLOW)` on Unix) and reads entries straight from that
/// descriptor (`getattrlistbulk` on macOS, `getdents64` + `fstatat(AT_SYMLINK_NOFOLLOW)` on Linux)
/// with zero TOCTOU.
#[cfg(unix)]
pub(crate) fn entries_confined(
    root_dir: &RootDir,
    root: &Path,
    rel: &FileName,
    name: &crate::DirName,
) -> io::Result<crate::Listing> {
    let dir_fd = open_beneath_dir(root_dir, root, rel)?;
    const CONFINED_LISTING_MOST: usize = 65_536;
    let mut found = crate::ListingBuilder::new(name.share());
    let mut seen: usize = 0;
    #[cfg(target_os = "macos")]
    {
        use std::os::unix::ffi::OsStrExt as _;
        super::bulk::each_fd(dir_fd.as_fd(), Path::new(rel.as_str()), |leaf, stamp, _| {
            if seen >= CONFINED_LISTING_MOST {
                return Err(io::Error::other("confined directory listing exceeds entry limit"));
            }
            seen += 1;
            found.push(leaf.as_bytes(), stamp)?;
            Ok(())
        })?;
        // `dir_fd` drops cleanly here.
    }
    #[cfg(not(target_os = "macos"))]
    {
        for_each_entry(dir_fd, |borrowed, cname| {
            if seen >= CONFINED_LISTING_MOST {
                return Err(io::Error::other("confined directory listing exceeds entry limit"));
            }
            seen += 1;
            let stamp = super::stamp_at(borrowed, cname);
            found.push(cname.to_bytes(), stamp)?;
            Ok(())
        })?;
    }
    Ok(found.finish()?)
}

/// Streams directory entries over `rel` (or `root_dir` when `rel` is `None`) in O(1) memory without
/// materializing a bounded [`crate::Listing`], unlinking any regular-file `<key>.part-<tag>`
/// scratch entry for which `should_remove(name, tag)` returns `true`. Returns `Ok(0)` when the
/// directory does not exist yet.
#[cfg(unix)]
pub(crate) fn sweep_parts_confined(
    root_dir: &RootDir,
    root: &Path,
    rel: Option<&FileName>,
    mut should_remove: impl FnMut(&str, u64) -> bool,
) -> io::Result<u32> {
    let opened = match rel {
        Some(rel) => open_beneath_dir(root_dir, root, rel),
        // Reopen the pinned directory with its own cursor. A duplicate would
        // share an offset, and resolving the original path can change roots.
        None => match root_dir.as_fd() {
            Some(fd) => openat_one(
                fd.as_raw_fd(),
                ".",
                sys_io::OpenFlags::READ | sys_io::OpenFlags::DIRECTORY | sys_io::OpenFlags::CLOSE_ON_EXEC,
            ),
            None => open_dir_fd(root),
        },
    };
    let dir_fd = match opened {
        Ok(fd) => fd,
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(0),
        Err(err) => return Err(err),
    };
    let mut removed = 0u32;
    for_each_entry(dir_fd, |borrowed, cname| {
        let Ok(name) = cname.to_str() else {
            return Ok(());
        };
        let Some(tag) = crate::reserve::part_tag(name) else {
            return Ok(());
        };
        if !should_remove(name, tag) {
            return Ok(());
        }
        let dir = Fd::new(borrowed.as_raw_fd());
        let st = match sys_proc::stat_at(dir, SysPath::new(cname), sys_proc::AT_SYMLINK_NOFOLLOW) {
            Ok(st) => st,
            Err(Errno::NoEnt) => return Ok(()),
            Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
        };
        if (st.st_mode & sys_proc::S_IFMT) != sys_proc::S_IFREG {
            return Ok(());
        }
        match sys_proc::unlink_at(dir, SysPath::new(cname), sys_proc::Unlink::File) {
            Ok(()) => removed = removed.saturating_add(1),
            Err(Errno::NoEnt) => {}
            Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
        }
        Ok(())
    })?;
    Ok(removed)
}

#[cfg(not(unix))]
pub(crate) fn entries_confined(
    _root_dir: &RootDir,
    _root: &Path,
    _rel: &FileName,
    _name: &crate::DirName,
) -> io::Result<crate::Listing> {
    Err(confinement_unavailable())
}

#[cfg(not(unix))]
pub(crate) fn sweep_parts_confined(
    _root_dir: &RootDir,
    _root: &Path,
    _rel: Option<&FileName>,
    _should_remove: impl FnMut(&str, u64) -> bool,
) -> io::Result<u32> {
    Err(confinement_unavailable())
}

#[cfg(all(test, windows))]
#[test]
fn confined_operations_refuse_unprotected_path_lookup() {
    let root = crate::temp::TempDir::for_test("blaze-beneath-refusal-");
    let pinned = RootDir::open(root.path());
    let rel = FileName::new("sub").unwrap();
    let name = crate::DirName::Named(rel.clone());
    std::fs::create_dir(root.join("sub")).unwrap();
    let scratch = root.join("sub/key.part-7");
    std::fs::write(&scratch, b"keep").unwrap();
    let file = FileName::new("sub/key.part-7").unwrap();
    let read = open_beneath_readonly(&pinned, root.path(), &file);
    let list = entries_confined(&pinned, root.path(), &rel, &name);
    let sweep = sweep_parts_confined(&pinned, root.path(), Some(&rel), |_, _| true);
    assert!(matches!(read, Err(e) if e.kind() == io::ErrorKind::Unsupported));
    assert!(matches!(list, Err(e) if e.kind() == io::ErrorKind::Unsupported));
    assert!(matches!(sweep, Err(e) if e.kind() == io::ErrorKind::Unsupported));
    assert!(scratch.try_exists().unwrap());
}

#[cfg(all(test, unix))]
mod tests {
    use std::io;

    use crate::FileName;

    use super::{BeneathRoute, Openat2Fact, WalkWhy, beneath_route, choose_route, refused};

    /// The route is decided from the stated fact of `openat2`, never from a failed open:
    /// `openat2` where it is present and allowed, the walk where it is absent (`ENOSYS`) or
    /// denied (`EPERM`/`EACCES`), each said with its own reason; and the process's route is
    /// decided once. Fails with `choose_route` folding denied into absent (the old
    /// `ENOSYS | EPERM` match) or taking `openat2` for either.
    #[test]
    fn the_beneath_route_is_decided_from_the_openat2_fact() {
        #[cfg(target_os = "linux")]
        {
            assert_eq!(choose_route(Openat2Fact::Present), BeneathRoute::Openat2);
            let absent = choose_route(Openat2Fact::Absent);
            let denied = choose_route(Openat2Fact::Denied);
            assert_eq!(absent, BeneathRoute::Walk { why: WalkWhy::KernelLacksOpenat2 });
            assert_eq!(denied, BeneathRoute::Walk { why: WalkWhy::Openat2Denied });
            assert_ne!(absent.name(), denied.name());
            assert!(absent.name().contains("ENOSYS"), "{absent}");
            assert!(denied.name().contains("EPERM"), "{denied}");
        }
        #[cfg(not(target_os = "linux"))]
        assert_eq!(choose_route(Openat2Fact::NotThisOs), BeneathRoute::Walk { why: WalkWhy::NotLinux });
        let first = beneath_route().expect("the system's facts");
        assert_eq!(beneath_route().expect("the system's facts"), first);
    }

    /// The chosen route's refusal is the error, naming the file and the route and keeping the
    /// kernel's kind (a `NotFound` stays one: the readers make it `LentRead::NotFound`).
    #[test]
    fn a_refused_open_names_the_file_and_the_route() {
        let rel = FileName::new("dir/missing").expect("a file name");
        let route = beneath_route().expect("the system's facts");
        let error = refused(route, &rel, io::Error::from(io::ErrorKind::NotFound));
        assert_eq!(error.kind(), io::ErrorKind::NotFound);
        let said = error.to_string();
        assert!(said.contains("dir/missing"), "{said}");
        assert!(said.contains(route.name()), "{said}");
    }

    #[test]
    fn root_sweeps_keep_the_pinned_directory_and_start_at_the_first_entry() {
        let parent = crate::temp::TempDir::for_test("blaze-beneath-sweep-");
        let root = parent.join("root");
        let moved = parent.join("moved");
        std::fs::create_dir(&root).unwrap();
        let pinned = super::RootDir::open(&root);
        std::fs::rename(&root, &moved).unwrap();
        std::fs::create_dir(&root).unwrap();
        let scratch = "key.part-7";
        std::fs::write(root.join(scratch), b"replacement").unwrap();
        for _ in 0..2 {
            std::fs::write(moved.join(scratch), b"original").unwrap();
            let removed = super::sweep_parts_confined(&pinned, &root, None, |_, tag| tag == 7).unwrap();
            assert_eq!(removed, 1);
            assert!(!moved.join(scratch).try_exists().unwrap());
            assert!(root.join(scratch).try_exists().unwrap());
        }
    }

    /// `entries_confined` (using `getattrlistbulk` on macOS, `getdents64` + `fstatat` on Linux)
    /// matches `lstat` field-for-field across regular files, subdirectories, and symlinks,
    /// skips `.` and `..`, and returns entries sorted by name.
    #[test]
    fn entries_confined_matches_lstat_for_files_dirs_and_symlinks() {
        use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
        use crate::{DirName, Stamp};

        let root = crate::temp::TempDir::for_test("blaze-beneath-entries-");
        let sub = root.join("sub");
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::write(sub.join("alpha.txt"), b"hello world").unwrap();
        std::fs::write(sub.join("empty"), b"").unwrap();
        std::fs::write(sub.join("exec.sh"), b"#!/bin/sh\n").unwrap();
        std::fs::set_permissions(sub.join("exec.sh"), std::fs::Permissions::from_mode(0o755)).unwrap();
        std::fs::create_dir(sub.join("nested")).unwrap();
        std::fs::write(sub.join("nested/inner"), b"x").unwrap();
        std::os::unix::fs::symlink("alpha.txt", sub.join("link")).unwrap();
        std::os::unix::fs::symlink("does-not-exist", sub.join("dangling")).unwrap();

        let root_dir = super::RootDir::open(root.path());
        let rel = FileName::new("sub").unwrap();
        let dir_name = DirName::Named(rel.clone());
        let listing = super::entries_confined(&root_dir, root.path(), &rel, &dir_name).unwrap();

        let ns = crate::fs::stamp_ns;
        let mut expected: Vec<(FileName, Stamp)> = std::fs::read_dir(&sub)
            .unwrap()
            .map(|e| {
                let e = e.unwrap();
                let meta = std::fs::symlink_metadata(e.path()).unwrap();
                let file = FileName::new(&format!("sub/{}", e.file_name().to_str().unwrap())).unwrap();
                let stamp = Stamp {
                    ino: meta.ino(),
                    size: meta.size(),
                    mtime_ns: ns(meta.mtime(), meta.mtime_nsec()),
                    ctime_ns: ns(meta.ctime(), meta.ctime_nsec()),
                    dev: meta.dev(),
                    mode: meta.mode(),
                };
                (file, stamp)
            })
            .collect();
        expected.sort_unstable_by(|a, b| a.0.cmp(&b.0));

        assert_eq!(listing.len(), expected.len());
        for (i, (want_file, want_stamp)) in expected.iter().enumerate() {
            assert_eq!(listing.file(i), *want_file);
            assert_eq!(listing.stamp(i), *want_stamp, "stamp mismatch for {want_file}");
        }
        assert!(listing.find(".").is_none());
        assert!(listing.find("..").is_none());
        assert!(listing.stamp(listing.find("alpha.txt").unwrap()).is_file());
        assert!(listing.stamp(listing.find("nested").unwrap()).is_dir());
        assert!(listing.stamp(listing.find("link").unwrap()).is_link());
        assert!(listing.stamp(listing.find("dangling").unwrap()).is_link());
    }
}
