//! Pure sans-IO virtual filesystem & error types shared by [`crate::sandbox`],
//! [`crate::script_sandbox`], [`crate::script_probes`], and [`crate::spawn_route`].
//!
//! Replaces the plain data types previously imported from `blaze-wasi` with zero Wasmtime or
//! WASI runtime dependencies.

use core::fmt;

/// Why a sandboxed call was stopped by host policy (a path escape, a refused spawn, or a limit).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Stop(pub String);

impl fmt::Display for Stop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// The one preopened root directory's virtual descriptor (`/`).
pub const ROOT_FD: u32 = 3;

/// A POSIX/sandbox errno returned to callers on virtual filesystem errors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Errno(pub u16);

impl Errno {
    pub const ACCES: Errno = Errno(2);
    pub const BADF: Errno = Errno(8);
    pub const EXIST: Errno = Errno(20);
    pub const FAULT: Errno = Errno(21);
    pub const FBIG: Errno = Errno(22);
    pub const INTR: Errno = Errno(27);
    pub const INVAL: Errno = Errno(28);
    pub const IO: Errno = Errno(29);
    pub const ISDIR: Errno = Errno(31);
    pub const LOOP: Errno = Errno(32);
    pub const MFILE: Errno = Errno(33);
    pub const NAMETOOLONG: Errno = Errno(37);
    pub const NOENT: Errno = Errno(44);
    pub const NOMEM: Errno = Errno(48);
    pub const NOSPC: Errno = Errno(51);
    pub const NOTDIR: Errno = Errno(54);
    pub const NOTEMPTY: Errno = Errno(55);
    pub const NOTSUP: Errno = Errno(58);
    pub const OVERFLOW: Errno = Errno(61);
    pub const PERM: Errno = Errno(63);
    pub const PIPE: Errno = Errno(64);
    pub const RANGE: Errno = Errno(68);
    pub const ROFS: Errno = Errno(69);
    pub const SPIPE: Errno = Errno(70);
    pub const XDEV: Errno = Errno(75);
    pub const NOTCAPABLE: Errno = Errno(76);

    /// Its POSIX name (`ENOENT`, `EPERM`, ...).
    pub fn name(self) -> Option<&'static str> {
        Some(match self {
            Errno::ACCES => "EACCES",
            Errno::BADF => "EBADF",
            Errno::EXIST => "EEXIST",
            Errno::FAULT => "EFAULT",
            Errno::FBIG => "EFBIG",
            Errno::INTR => "EINTR",
            Errno::INVAL => "EINVAL",
            Errno::IO => "EIO",
            Errno::ISDIR => "EISDIR",
            Errno::LOOP => "ELOOP",
            Errno::MFILE => "EMFILE",
            Errno::NAMETOOLONG => "ENAMETOOLONG",
            Errno::NOENT => "ENOENT",
            Errno::NOMEM => "ENOMEM",
            Errno::NOSPC => "ENOSPC",
            Errno::NOTDIR => "ENOTDIR",
            Errno::NOTEMPTY => "ENOTEMPTY",
            Errno::NOTSUP => "ENOTSUP",
            Errno::OVERFLOW => "EOVERFLOW",
            Errno::PERM => "EPERM",
            Errno::PIPE => "EPIPE",
            Errno::RANGE => "ERANGE",
            Errno::ROFS => "EROFS",
            Errno::SPIPE => "ESPIPE",
            Errno::XDEV => "EXDEV",
            Errno::NOTCAPABLE => "ENOTCAPABLE",
            _ => return None,
        })
    }
}

/// Virtual file kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Filetype {
    Unknown = 0,
    BlockDevice = 1,
    CharacterDevice = 2,
    Directory = 3,
    RegularFile = 4,
    SymbolicLink = 7,
}

impl Filetype {
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Unknown => 0,
            Self::BlockDevice => 1,
            Self::CharacterDevice => 2,
            Self::Directory => 3,
            Self::RegularFile => 4,
            Self::SymbolicLink => 7,
        }
    }
}

/// Descriptor type and granted rights.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fdstat {
    pub filetype: Filetype,
    pub rights_base: u64,
    pub rights_inheriting: u64,
}

/// File metadata returned by the sandbox's virtual filesystem.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Filestat {
    pub dev: u64,
    pub ino: u64,
    pub filetype: Filetype,
    pub nlink: u64,
    pub size: u64,
    pub atim: u64,
    pub mtim: u64,
    pub ctim: u64,
}

/// One entry of a directory listing.
pub struct Dirent<'a> {
    pub ino: u64,
    pub filetype: Filetype,
    pub name: &'a [u8],
}

/// Open flags passed to [`System::open`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Open {
    pub dirflags: u32,
    pub oflags: u32,
    pub rights_base: u64,
    pub rights_inheriting: u64,
    pub fdflags: u32,
}

impl Open {
    /// Follow a symlink at the final path component.
    pub fn follow(&self) -> bool {
        self.dirflags & 1 != 0
    }

    /// Create file if absent (`O_CREAT`).
    pub fn create(&self) -> bool {
        self.oflags & 1 != 0
    }

    /// Require a directory (`O_DIRECTORY`).
    pub fn directory(&self) -> bool {
        self.oflags & 2 != 0
    }

    /// Exclusive create (`O_EXCL`).
    pub fn exclusive(&self) -> bool {
        self.oflags & 4 != 0
    }

    /// Truncate on open (`O_TRUNC`).
    pub fn truncate(&self) -> bool {
        self.oflags & 8 != 0
    }

    /// Request read capability (`fd_read`).
    pub fn read(&self) -> bool {
        self.rights_base & (1 << 1) != 0
    }

    /// Request write capability (`fd_write`).
    pub fn write(&self) -> bool {
        self.rights_base & (1 << 6) != 0
    }

    /// Append writes (`O_APPEND`).
    pub fn append(&self) -> bool {
        self.fdflags & 1 != 0
    }
}

/// What a virtual filesystem call answers: a value, an [`Errno`], or a policy [`Stop`].
pub type Answer<T> = Result<Result<T, Errno>, Stop>;

/// Sans-IO virtual filesystem & environment interface implemented by [`crate::sandbox::Sandbox`]
/// and [`crate::script_sandbox::ScriptSandbox`].
pub trait System {
    fn args(&mut self) -> Result<(&[u8], usize), Stop>;
    fn environ(&mut self) -> Result<(&[u8], usize), Stop>;
    fn clock_res(&mut self, id: u32) -> Answer<u64>;
    fn clock_time(&mut self, id: u32, fuel_left: Option<u64>) -> Answer<u64>;
    fn random(&mut self, into: &mut [u8]) -> Result<(), Stop>;
    fn write(&mut self, fd: u32, bytes: &[u8]) -> Answer<usize>;
    fn read(&mut self, fd: u32, into: &mut [u8]) -> Answer<usize>;
    fn fd_filetype(&mut self, fd: u32) -> Answer<Filetype>;
    fn fd_fdstat(&mut self, fd: u32) -> Answer<Fdstat> {
        Ok(self.fd_filetype(fd)?.map(|filetype| Fdstat {
            filetype,
            rights_base: u64::MAX,
            rights_inheriting: u64::MAX,
        }))
    }
    fn set_fd_flags(&mut self, fd: u32, flags: u32) -> Answer<()>;
    fn close(&mut self, fd: u32) -> Answer<()>;
    fn seek(&mut self, fd: u32, offset: i64, whence: u32) -> Answer<u64>;
    fn fd_stat(&mut self, fd: u32) -> Answer<Filestat>;
    fn open(&mut self, at: u32, path: &[u8], how: Open) -> Answer<u32>;
    fn path_stat(&mut self, at: u32, path: &[u8], follow: bool) -> Answer<Filestat>;
    fn readlink(&mut self, at: u32, path: &[u8]) -> Answer<Vec<u8>>;
    fn dir_entry(&mut self, fd: u32, cookie: u64) -> Answer<Option<Dirent<'_>>>;
    fn poll_oneoff(&mut self) -> Stop;
    fn exit(&mut self, code: u32) -> Stop;
}

pub(crate) fn filestat(filetype: Filetype, size: u64) -> Filestat {
    Filestat { dev: 0, ino: 0, filetype, nlink: 1, size, atim: 0, mtim: 0, ctim: 0 }
}

pub(crate) fn insert<T>(files: &mut Vec<Option<T>>, opened: T) -> Answer<u32> {
    let slot = files.iter().position(Option::is_none).unwrap_or(files.len());
    let Ok(index) = u32::try_from(slot) else { return Ok(Err(Errno::OVERFLOW)) };
    let Some(fd) = index.checked_add(ROOT_FD + 1) else { return Ok(Err(Errno::OVERFLOW)) };
    if let Some(empty) = files.get_mut(slot) {
        *empty = Some(opened);
    } else {
        if files.try_reserve(1).is_err() {
            return Ok(Err(Errno::NOMEM));
        }
        files.push(Some(opened));
    }
    Ok(Ok(fd))
}

pub(crate) fn slot_mut<T>(slots: &mut [Option<T>], fd: u32) -> Option<&mut Option<T>> {
    let Ok(at) = usize::try_from(fd.checked_sub(ROOT_FD + 1)?) else { return None };
    slots.get_mut(at)
}

pub(crate) fn opened<T>(slots: &mut [Option<T>], fd: u32) -> Option<&mut T> {
    slot_mut(slots, fd)?.as_mut()
}

pub(crate) fn read_bytes(bytes: &[u8], pos: &mut u64, into: &mut [u8]) -> Answer<usize> {
    let Ok(at) = usize::try_from(*pos) else { return Ok(Ok(0)) };
    let Some(rest) = bytes.get(at..) else { return Ok(Ok(0)) };
    let n = into.len().min(rest.len());
    let (Some(dst), Some(src)) = (into.get_mut(..n), rest.get(..n)) else { return Ok(Err(Errno::INVAL)) };
    dst.copy_from_slice(src);
    *pos += crate::wire_len(n);
    Ok(Ok(n))
}

pub(crate) fn seek(pos: &mut u64, size: u64, offset: i64, whence: u32) -> Answer<u64> {
    let base = match whence {
        0 => 0,
        1 => *pos,
        2 => size,
        _ => return Ok(Err(Errno::INVAL)),
    };
    let Ok(base) = i64::try_from(base) else { return Ok(Err(Errno::OVERFLOW)) };
    let Some(new) = base.checked_add(offset) else { return Ok(Err(Errno::INVAL)) };
    let Ok(new) = u64::try_from(new) else { return Ok(Err(Errno::INVAL)) };
    *pos = new;
    Ok(Ok(*pos))
}

/// Both sandboxes expose deterministic clocks and entropy and hide link targets.
/// Keep these policies local to their implementations of System.
macro_rules! sandbox_methods {
    ($slots:ident) => {
        fn clock_res(&mut self, _id: u32) -> Answer<u64> {
            Ok(Ok(1))
        }

        fn clock_time(&mut self, _id: u32, _fuel_left: Option<u64>) -> Answer<u64> {
            Ok(Ok(0))
        }

        fn random(&mut self, into: &mut [u8]) -> Result<(), Stop> {
            into.fill(0);
            Ok(())
        }

        fn fd_filetype(&mut self, fd: u32) -> Answer<Filetype> {
            Ok(self.fd_stat(fd)?.map(|stat| stat.filetype))
        }

        fn set_fd_flags(&mut self, _fd: u32, _flags: u32) -> Answer<()> {
            Ok(Ok(()))
        }

        fn close(&mut self, fd: u32) -> Answer<()> {
            let slot = $crate::vfs::slot_mut(&mut self.$slots, fd);
            Ok(slot.and_then(Option::take).map(|_| ()).ok_or(Errno::BADF))
        }

        fn readlink(&mut self, _at: u32, _path: &[u8]) -> Answer<Vec<u8>> {
            Ok(Err(Errno::INVAL))
        }
    };
}
pub(crate) use sandbox_methods;

/// NUL-terminated UTF-8 names accepted by the comptime directory protocol.
#[cfg(feature = "runtime")]
pub(crate) fn pack_dir_words(entries: &[(Vec<u8>, Filetype)]) -> Vec<u8> {
    let mut out = Vec::new();
    for (name, _) in entries {
        if let Ok(text) = core::str::from_utf8(name) {
            if !text.is_empty() && text != "." && text != ".." && !text.contains('/') && !text.contains('\0') {
                out.extend_from_slice(text.as_bytes());
                out.push(0);
            }
        }
    }
    out
}
