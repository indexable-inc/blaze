//! [`Errno`]: the kernel's error numbers as a typed enum, with each target's numbers as data.

/// The number of a target: Linux's (the same on aarch64 and x86-64) or macOS's.
#[cfg(not(target_os = "macos"))]
const fn pick(linux: u16, _macos: u16) -> u16 {
    linux
}

/// The number of a target: Linux's (the same on aarch64 and x86-64) or macOS's.
#[cfg(target_os = "macos")]
const fn pick(_linux: u16, macos: u16) -> u16 {
    macos
}

/// A system call's error. A number the table does not list is [`Errno::Unlisted`]
/// with the number, so no error is lost or renamed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Errno {
    /// `EPERM` — the operation is not permitted.
    Perm,
    /// `ENOENT` — no such file or directory.
    NoEnt,
    /// `ESRCH` — no such process.
    Srch,
    /// `EINTR` — a signal interrupted the call.
    Intr,
    /// `EIO` — the device failed.
    Io,
    /// `ENXIO` — no such device or address.
    Nxio,
    /// `E2BIG` — the argument list is too long.
    TooBig,
    /// `ENOEXEC` — not an executable.
    NoExec,
    /// `EBADF` — not an open descriptor, or not open for this.
    BadF,
    /// `ECHILD` — no such child.
    Child,
    /// `EAGAIN` — nothing now: try again.
    Again,
    /// `ENOMEM` — out of memory.
    NoMem,
    /// `EACCES` — permission denied.
    Acces,
    /// `EFAULT` — a bad address.
    Fault,
    /// `EBUSY` — busy.
    Busy,
    /// `EEXIST` — it exists already.
    Exist,
    /// `EXDEV` — across file systems, or out of a beneath-only resolution.
    XDev,
    /// `ENODEV` — no such device.
    NoDev,
    /// `ENOTDIR` — not a directory.
    NotDir,
    /// `EISDIR` — a directory.
    IsDir,
    /// `EINVAL` — an invalid argument.
    Inval,
    /// `ENFILE` — the system's file table is full.
    NFile,
    /// `EMFILE` — the process has too many descriptors open.
    MFile,
    /// `ENOTTY` — the descriptor does not take this ioctl.
    NoTty,
    /// `ETXTBSY` — the file is being executed.
    TxtBsy,
    /// `EFBIG` — the file would be too large.
    FBig,
    /// `ENOSPC` — no space left on the device.
    NoSpc,
    /// `ESPIPE` — the descriptor cannot seek.
    SPipe,
    /// `EROFS` — the file system is read-only.
    RoFs,
    /// `EMLINK` — too many links.
    MLink,
    /// `EPIPE` — the other end is closed.
    Pipe,
    /// `ERANGE` — the result does not fit.
    Range,
    /// `EDEADLK` — the lock would deadlock.
    Deadlk,
    /// `ENAMETOOLONG` — the name is too long.
    NameTooLong,
    /// `ENOLCK` — no locks left.
    NoLck,
    /// `ENOSYS` — the kernel has no such call, or a filter refused it.
    NoSys,
    /// `ENOTEMPTY` — the directory is not empty.
    NotEmpty,
    /// `ELOOP` — too many symbolic links, or one where none may be.
    Loop,
    /// `EOVERFLOW` — the value does not fit its field.
    Overflow,
    /// `ENOTSOCK` — not a socket.
    NotSock,
    /// `EMSGSIZE` — the message is too long.
    MsgSize,
    /// `EPROTONOSUPPORT` — the protocol is not supported.
    ProtoNoSupport,
    /// `EOPNOTSUPP` — the operation is not supported here.
    OpNotSupp,
    /// `EAFNOSUPPORT` — the address family is not supported.
    AfNoSupport,
    /// `EADDRINUSE` — the address is in use.
    AddrInUse,
    /// `EADDRNOTAVAIL` — the address is not available.
    AddrNotAvail,
    /// `ENETDOWN` — the network is down.
    NetDown,
    /// `ENETUNREACH` — the network is unreachable.
    NetUnreach,
    /// `ECONNABORTED` — the connection was aborted.
    ConnAborted,
    /// `ECONNRESET` — the peer reset the connection.
    ConnReset,
    /// `ENOBUFS` — no buffer space.
    NoBufs,
    /// `EISCONN` — the socket is connected already.
    IsConn,
    /// `ENOTCONN` — the socket is not connected.
    NotConn,
    /// `ETIMEDOUT` — the time ran out.
    TimedOut,
    /// `ECONNREFUSED` — the peer refused the connection.
    ConnRefused,
    /// `EHOSTUNREACH` — the host is unreachable.
    HostUnreach,
    /// `EALREADY` — the operation is under way already.
    Already,
    /// `EINPROGRESS` — the operation is now under way.
    InProgress,
    /// `ESTALE` — a stale file handle.
    Stale,
    /// `EDQUOT` — over the disk quota.
    DQuot,
    /// `ECANCELED` — the operation was cancelled.
    Canceled,
    /// `ENODATA` — no data: no such attribute.
    NoData,
    /// `EPROTO` — a protocol error.
    Proto,
    /// `ENOPROTOOPT` — the protocol has no such option.
    NoProtoOpt,
    /// `EHOSTDOWN` — the host is down.
    HostDown,
    /// `ENONET` — the machine is not on the network.
    NoNet,
    /// `ENOTSUP` — the operation is not supported.
    NotSup,
    /// A number this table does not list.
    Unlisted(u16),
}

impl Errno {
    /// Every listed error with its C name and its number on this target.
    pub const LISTED: &[(Errno, &str, u16)] = &[
        Self::Perm.listed(),
        Self::NoEnt.listed(),
        Self::Srch.listed(),
        Self::Intr.listed(),
        Self::Io.listed(),
        Self::Nxio.listed(),
        Self::TooBig.listed(),
        Self::NoExec.listed(),
        Self::BadF.listed(),
        Self::Child.listed(),
        Self::Again.listed(),
        Self::NoMem.listed(),
        Self::Acces.listed(),
        Self::Fault.listed(),
        Self::Busy.listed(),
        Self::Exist.listed(),
        Self::XDev.listed(),
        Self::NoDev.listed(),
        Self::NotDir.listed(),
        Self::IsDir.listed(),
        Self::Inval.listed(),
        Self::NFile.listed(),
        Self::MFile.listed(),
        Self::NoTty.listed(),
        Self::TxtBsy.listed(),
        Self::FBig.listed(),
        Self::NoSpc.listed(),
        Self::SPipe.listed(),
        Self::RoFs.listed(),
        Self::MLink.listed(),
        Self::Pipe.listed(),
        Self::Range.listed(),
        Self::Deadlk.listed(),
        Self::NameTooLong.listed(),
        Self::NoLck.listed(),
        Self::NoSys.listed(),
        Self::NotEmpty.listed(),
        Self::Loop.listed(),
        Self::Overflow.listed(),
        Self::NotSock.listed(),
        Self::MsgSize.listed(),
        Self::ProtoNoSupport.listed(),
        Self::OpNotSupp.listed(),
        Self::AfNoSupport.listed(),
        Self::AddrInUse.listed(),
        Self::AddrNotAvail.listed(),
        Self::NetDown.listed(),
        Self::NetUnreach.listed(),
        Self::ConnAborted.listed(),
        Self::ConnReset.listed(),
        Self::NoBufs.listed(),
        Self::IsConn.listed(),
        Self::NotConn.listed(),
        Self::TimedOut.listed(),
        Self::ConnRefused.listed(),
        Self::HostUnreach.listed(),
        Self::Already.listed(),
        Self::InProgress.listed(),
        Self::Stale.listed(),
        Self::DQuot.listed(),
        Self::Canceled.listed(),
        Self::NoData.listed(),
        Self::Proto.listed(),
        Self::NoProtoOpt.listed(),
        Self::HostDown.listed(),
        Self::NoNet.listed(),
        Self::NotSup.listed(),
    ];

    const fn listed(self) -> (Self, &'static str, u16) {
        let (number, name, _) = self.details();
        (self, name, number)
    }

    #[inline]
    #[blaze::noalloc]
    #[blaze::nopanic]
    const fn details(self) -> (u16, &'static str, &'static str) {
        match self {
            Self::Perm => (pick(1, 1), "EPERM", "the operation is not permitted"),
            Self::NoEnt => (pick(2, 2), "ENOENT", "no such file or directory"),
            Self::Srch => (pick(3, 3), "ESRCH", "no such process"),
            Self::Intr => (pick(4, 4), "EINTR", "a signal interrupted the call"),
            Self::Io => (pick(5, 5), "EIO", "the device failed"),
            Self::Nxio => (pick(6, 6), "ENXIO", "no such device or address"),
            Self::TooBig => (pick(7, 7), "E2BIG", "the argument list is too long"),
            Self::NoExec => (pick(8, 8), "ENOEXEC", "not an executable"),
            Self::BadF => (pick(9, 9), "EBADF", "not an open descriptor, or not open for this"),
            Self::Child => (pick(10, 10), "ECHILD", "no such child"),
            Self::Again => (pick(11, 35), "EAGAIN", "nothing now: try again"),
            Self::NoMem => (pick(12, 12), "ENOMEM", "out of memory"),
            Self::Acces => (pick(13, 13), "EACCES", "permission denied"),
            Self::Fault => (pick(14, 14), "EFAULT", "a bad address"),
            Self::Busy => (pick(16, 16), "EBUSY", "busy"),
            Self::Exist => (pick(17, 17), "EEXIST", "it exists already"),
            Self::XDev => (pick(18, 18), "EXDEV", "across file systems, or out of a beneath-only resolution"),
            Self::NoDev => (pick(19, 19), "ENODEV", "no such device"),
            Self::NotDir => (pick(20, 20), "ENOTDIR", "not a directory"),
            Self::IsDir => (pick(21, 21), "EISDIR", "a directory"),
            Self::Inval => (pick(22, 22), "EINVAL", "an invalid argument"),
            Self::NFile => (pick(23, 23), "ENFILE", "the system's file table is full"),
            Self::MFile => (pick(24, 24), "EMFILE", "the process has too many descriptors open"),
            Self::NoTty => (pick(25, 25), "ENOTTY", "the descriptor does not take this ioctl"),
            Self::TxtBsy => (pick(26, 26), "ETXTBSY", "the file is being executed"),
            Self::FBig => (pick(27, 27), "EFBIG", "the file would be too large"),
            Self::NoSpc => (pick(28, 28), "ENOSPC", "no space left on the device"),
            Self::SPipe => (pick(29, 29), "ESPIPE", "the descriptor cannot seek"),
            Self::RoFs => (pick(30, 30), "EROFS", "the file system is read-only"),
            Self::MLink => (pick(31, 31), "EMLINK", "too many links"),
            Self::Pipe => (pick(32, 32), "EPIPE", "the other end is closed"),
            Self::Range => (pick(34, 34), "ERANGE", "the result does not fit"),
            Self::Deadlk => (pick(35, 11), "EDEADLK", "the lock would deadlock"),
            Self::NameTooLong => (pick(36, 63), "ENAMETOOLONG", "the name is too long"),
            Self::NoLck => (pick(37, 77), "ENOLCK", "no locks left"),
            Self::NoSys => (pick(38, 78), "ENOSYS", "the kernel has no such call, or a filter refused it"),
            Self::NotEmpty => (pick(39, 66), "ENOTEMPTY", "the directory is not empty"),
            Self::Loop => (pick(40, 62), "ELOOP", "too many symbolic links, or one where none may be"),
            Self::Overflow => (pick(75, 84), "EOVERFLOW", "the value does not fit its field"),
            Self::NotSock => (pick(88, 38), "ENOTSOCK", "not a socket"),
            Self::MsgSize => (pick(90, 40), "EMSGSIZE", "the message is too long"),
            Self::ProtoNoSupport => (pick(93, 43), "EPROTONOSUPPORT", "the protocol is not supported"),
            Self::OpNotSupp => (pick(95, 102), "EOPNOTSUPP", "the operation is not supported here"),
            Self::AfNoSupport => (pick(97, 47), "EAFNOSUPPORT", "the address family is not supported"),
            Self::AddrInUse => (pick(98, 48), "EADDRINUSE", "the address is in use"),
            Self::AddrNotAvail => (pick(99, 49), "EADDRNOTAVAIL", "the address is not available"),
            Self::NetDown => (pick(100, 50), "ENETDOWN", "the network is down"),
            Self::NetUnreach => (pick(101, 51), "ENETUNREACH", "the network is unreachable"),
            Self::ConnAborted => (pick(103, 53), "ECONNABORTED", "the connection was aborted"),
            Self::ConnReset => (pick(104, 54), "ECONNRESET", "the peer reset the connection"),
            Self::NoBufs => (pick(105, 55), "ENOBUFS", "no buffer space"),
            Self::IsConn => (pick(106, 56), "EISCONN", "the socket is connected already"),
            Self::NotConn => (pick(107, 57), "ENOTCONN", "the socket is not connected"),
            Self::TimedOut => (pick(110, 60), "ETIMEDOUT", "the time ran out"),
            Self::ConnRefused => (pick(111, 61), "ECONNREFUSED", "the peer refused the connection"),
            Self::HostUnreach => (pick(113, 65), "EHOSTUNREACH", "the host is unreachable"),
            Self::Already => (pick(114, 37), "EALREADY", "the operation is under way already"),
            Self::InProgress => (pick(115, 36), "EINPROGRESS", "the operation is now under way"),
            Self::Stale => (pick(116, 70), "ESTALE", "a stale file handle"),
            Self::DQuot => (pick(122, 69), "EDQUOT", "over the disk quota"),
            Self::Canceled => (pick(125, 89), "ECANCELED", "the operation was cancelled"),
            // D180 (replaces libc::ENODATA, libc::EPROTO, libc::ENOPROTOOPT, libc::EHOSTDOWN,
            // libc::ENONET, libc::ENOTSUP). An error a target does not have is given a number above
            // 4095, which no call there returns (the kernel's errors are 1 to 4095): macOS has no
            // `ENONET`, and Linux's `ENOTSUP` is `EOPNOTSUPP`'s number, so on Linux a caller that meant
            // `ENOTSUP` matches [`Errno::OpNotSupp`].
            Self::NoData => (pick(61, 96), "ENODATA", "no data: no such attribute"),
            Self::Proto => (pick(71, 100), "EPROTO", "a protocol error"),
            Self::NoProtoOpt => (pick(92, 42), "ENOPROTOOPT", "the protocol has no such option"),
            Self::HostDown => (pick(112, 64), "EHOSTDOWN", "the host is down"),
            Self::NoNet => (pick(64, 65534), "ENONET", "the machine is not on the network"),
            Self::NotSup => (pick(65535, 45), "ENOTSUP", "the operation is not supported"),
            Self::Unlisted(code) => (code, "E?", "an error this table does not list"),
        }
    }

    /// The error's number on this target.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn raw(self) -> u16 {
        self.details().0
    }

    /// The error's C name, or `"E?"` for an unlisted number.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn name(self) -> &'static str {
        self.details().1
    }

    /// What the error says.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn what(self) -> &'static str {
        self.details().2
    }

    /// Decode a target number, preserving unknown numbers for a lossless round trip.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn from_raw(code: u16) -> Errno {
        let mut rest = Self::LISTED;
        while let [(error, _, number), tail @ ..] = rest {
            if code == *number {
                return *error;
            }
            rest = tail;
        }
        Self::Unlisted(code)
    }
}

impl core::fmt::Display for Errno {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} ({}): {}", self.name(), self.raw(), self.what())
    }
}

impl core::error::Error for Errno {}
