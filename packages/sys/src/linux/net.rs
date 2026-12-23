//! Sockets: what `Effect::Listen`, `Connect`, `Recv`, `Send` and `Hangup` use.
//!
//! Slice 1 sends and receives bytes only: no peer address is returned by [`accept4`] or
//! [`recvmsg`], and no control message (a passed descriptor, credentials) is carried. Each is
//! a field of [`MsgHdr`] left null, and gets its typed form when a driver needs it.

use core::mem::size_of;

use super::{
    fs::{OwnedFd, arg, owned},
    nr, raw,
};
use crate::{Errno, Fd};

/// An address family.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Family {
    /// `AF_UNIX`.
    Unix,
    /// `AF_INET`.
    V4,
    /// `AF_INET6`.
    V6,
}

impl Family {
    const fn raw(self) -> u16 {
        match self {
            Family::Unix => 1,
            Family::V4 => 2,
            Family::V6 => 10,
        }
    }
}

/// A socket's kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SockKind {
    /// `SOCK_STREAM`.
    Stream,
    /// `SOCK_DGRAM`.
    Datagram,
    /// `SOCK_SEQPACKET`.
    SeqPacket,
}

#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SockFlagsDomain {}

impl crate::flags::Domain for SockFlagsDomain {
    const NAME: &'static str = "SockFlags";
}

/// The flags a new socket's descriptor gets (`socket`, `accept4`).
/// replaces libc::SOCK_NONBLOCK (blaze_sys::linux::SockFlags::NONBLOCK in the typed calls; or `blaze_sys::posix::net::SOCK_STREAM | SockFlags::NONBLOCK.bits() as c_int` with posix::net::socket; Linux only)
pub type SockFlags = crate::flags::Flags<u32, SockFlagsDomain>;

impl SockFlags {
    /// `SOCK_NONBLOCK`.
    pub const NONBLOCK: Self = Self::from_bits(0o4000);
    /// `SOCK_CLOEXEC`.
    pub const CLOSE_ON_EXEC: Self = Self::from_bits(0o2000000);
}

/// `socket`: a new socket of `family` and `kind`, of the family's default protocol.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn socket(family: Family, kind: SockKind, flags: SockFlags) -> Result<OwnedFd, Errno> {
    let kind: u32 = match kind {
        SockKind::Stream => 1,
        SockKind::Datagram => 2,
        SockKind::SeqPacket => 5,
    };
    // SAFETY: the call takes numbers and no memory.
    owned(unsafe {
        raw::syscall3(nr::SOCKET, usize::from(family.raw()), raw::unsigned(kind | flags.bits()), 0)
    })
}

/// `struct sockaddr_un`: a path of up to 107 bytes and its NUL.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct UnixAddr {
    family: u16,
    path: [u8; 108],
}

/// `struct sockaddr_in`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C, align(4))]
pub struct V4Addr {
    family: u16,
    port_be: [u8; 2],
    ip: [u8; 4],
    zero: [u8; 8],
}

/// `struct sockaddr_in6`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct V6Addr {
    family: u16,
    port_be: [u8; 2],
    flow_be: [u8; 4],
    ip: [u8; 16],
    scope: u32,
}

/// A socket address, as `connect` and `bind` take it.
#[derive(Clone, Copy)]
pub enum SockAddr {
    /// A path in the file system.
    Unix(UnixAddr),
    /// An IPv4 address and port.
    V4(V4Addr),
    /// An IPv6 address and port.
    V6(V6Addr),
}

impl SockAddr {
    /// The Unix socket at `path`: [`Errno::NameTooLong`] over 107 bytes, [`Errno::Inval`]
    /// for an empty path or one holding a NUL.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn unix(path: &[u8]) -> Result<SockAddr, Errno> {
        if path.is_empty() {
            return Err(Errno::Inval);
        }
        let mut address = UnixAddr { family: Family::Unix.raw(), path: [0; 108] };
        // One byte is left for the NUL.
        let Some(room) = address.path.get_mut(..path.len()).filter(|_| path.len() < 108) else {
            return Err(Errno::NameTooLong);
        };
        // By index with `get`: `contains` and a slice's iterator both have a check that
        // aborts, which no nopanic function may reach. `room` is as long as `path`.
        let mut at = 0usize;
        while let (Some(&byte), Some(to)) = (path.get(at), room.get_mut(at)) {
            if byte == 0 {
                return Err(Errno::Inval);
            }
            *to = byte;
            // Below `path.len()`, so it cannot wrap; the wrapping form has no overflow check.
            at = at.wrapping_add(1);
        }
        Ok(SockAddr::Unix(address))
    }

    /// The IPv4 address `ip` and `port`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn v4(ip: [u8; 4], port: u16) -> SockAddr {
        SockAddr::V4(V4Addr { family: 2, port_be: port.to_be_bytes(), ip, zero: [0; 8] })
    }

    /// The IPv6 address `ip` and `port`, in the scope `scope` (an interface's index, for a
    /// link-local address; else 0).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn v6(ip: [u8; 16], port: u16, scope: u32) -> SockAddr {
        SockAddr::V6(V6Addr { family: 10, port_be: port.to_be_bytes(), flow_be: [0; 4], ip, scope })
    }

    /// The address's bytes and their length, as the kernel reads them.
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn raw(&self) -> (usize, usize) {
        match self {
            SockAddr::Unix(it) => (core::ptr::from_ref(it).expose_provenance(), size_of::<UnixAddr>()),
            SockAddr::V4(it) => (core::ptr::from_ref(it).expose_provenance(), size_of::<V4Addr>()),
            SockAddr::V6(it) => (core::ptr::from_ref(it).expose_provenance(), size_of::<V6Addr>()),
        }
    }
}

/// `connect`: the socket connected to `to`. On a non-blocking socket [`Errno::InProgress`]
/// says it is under way, and a poll for writing says when it ended.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn connect(socket: Fd, to: &SockAddr) -> Result<(), Errno> {
    let (address, len) = to.raw();
    // SAFETY: `address` is `len` live bytes of a socket address the kernel reads.
    raw::check(unsafe { raw::syscall3(nr::CONNECT, arg(socket), address, len) }).map(|_| ())
}

/// `bind`: the socket given the address `at`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn bind(socket: Fd, at: &SockAddr) -> Result<(), Errno> {
    let (address, len) = at.raw();
    // SAFETY: `at.raw()` pairs a live initialized sockaddr with its exact byte size.
    raw::check(unsafe { raw::syscall3(nr::BIND, arg(socket), address, len) }).map(|_| ())
}

/// `listen`: the socket takes connections, up to `backlog` waiting to be accepted.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn listen(socket: Fd, backlog: u32) -> Result<(), Errno> {
    // SAFETY: the call takes numbers and no memory.
    raw::check(unsafe { raw::syscall2(nr::LISTEN, arg(socket), raw::unsigned(backlog)) }).map(|_| ())
}

/// `accept4`: the next connection of a listening socket, its descriptor with `flags`. The
/// peer's address is not asked for. [`Errno::Again`] on a non-blocking socket with none.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn accept4(socket: Fd, flags: SockFlags) -> Result<OwnedFd, Errno> {
    // SAFETY: no address is asked for (both pointers null), so the kernel writes no memory.
    owned(unsafe { raw::syscall4(nr::ACCEPT4, arg(socket), 0, 0, raw::unsigned(flags.bits())) })
}

#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MsgFlagsDomain {}

impl crate::flags::Domain for MsgFlagsDomain {
    const NAME: &'static str = "MsgFlags";
}

/// `sendmsg`'s and `recvmsg`'s flags.
/// replaces libc::MSG_PEEK (blaze_sys::posix::net::MsgFlags::PEEK; both systems)
/// replaces libc::MSG_WAITALL (blaze_sys::posix::net::MsgFlags::WAIT_ALL; both systems)
/// replaces libc::MSG_DONTWAIT (blaze_sys::posix::net::MsgFlags::DONT_WAIT; both systems)
pub type MsgFlags = crate::flags::Flags<u32, MsgFlagsDomain>;

impl MsgFlags {
    /// `MSG_PEEK`.
    pub const PEEK: Self = Self::from_bits(0x02);
    /// `MSG_DONTWAIT`.
    pub const DONT_WAIT: Self = Self::from_bits(0x40);
    /// `MSG_WAITALL`.
    pub const WAIT_ALL: Self = Self::from_bits(0x100);
    /// `MSG_NOSIGNAL`: a send to a closed peer is [`Errno::Pipe`] and no `SIGPIPE`.
    pub const NO_SIGNAL: Self = Self::from_bits(0x4000);
    /// `MSG_CMSG_CLOEXEC`.
    pub const CMSG_CLOSE_ON_EXEC: Self = Self::from_bits(0x4000_0000);
}

// A borrowed send has no completion token to keep payloads alive past the syscall.
pub(super) const MSG_ZEROCOPY: u32 = 0x0400_0000;

include!("../iovec.rs");

#[cfg(test)]
mod uninit_tests {
    use crate::test_support::ok;
    use super::{IoSliceMut, MsgFlags, recvmsg};
    use core::mem::MaybeUninit;

    /// A receive into uninitialized room fills its start with the bytes sent, and the slice
    /// is the C `iovec` the libc crate has.
    #[test]
    fn a_receive_fills_uninitialized_room() {
        assert_eq!(size_of::<IoSliceMut<'_>>(), size_of::<libc::iovec>());
        let [a, b] = ok(super::super::sock::socketpair(1, 1, 0)); // AF_UNIX, SOCK_STREAM
        assert_eq!(super::sendmsg(a.fd(), &[], MsgFlags::from_bits(super::MSG_ZEROCOPY)), Err(crate::Errno::Inval));
        assert_eq!(crate::linux::write(a.fd(), b"blaze"), Ok(5));
        let mut room = [MaybeUninit::<u8>::uninit(); 16];
        assert_eq!(
            recvmsg(b.fd(), &mut [IoSliceMut::uninit(&mut room)], MsgFlags::from_bits(0x20)),
            Err(crate::Errno::Inval)
        );
        let got = ok(recvmsg(b.fd(), &mut [IoSliceMut::uninit(&mut room)], MsgFlags::NONE));
        assert_eq!(got, 5);
        // SAFETY: the receive initialized the first `got` bytes.
        let bytes: [u8; 5] = core::array::from_fn(|n| unsafe { room[n].assume_init() });
        assert_eq!(&bytes, b"blaze");
    }
}

/// `struct msghdr` on a 64-bit target (56 bytes).
#[repr(C)]
struct MsgHdr {
    name: usize,
    name_len: u32,
    name_pad: u32,
    iov: usize,
    iov_len: usize,
    control: usize,
    control_len: usize,
    flags: i32,
    flags_pad: u32,
}

const _: () = assert!(size_of::<MsgHdr>() == size_of::<crate::posix::net::msghdr>());

/// `sendmsg`: the bytes of `parts`, in order, sent on the socket: how many were sent, which
/// may be fewer than all (the caller continues). `Effect::Send`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sendmsg(socket: Fd, parts: &[IoSlice<'_>], flags: MsgFlags) -> Result<usize, Errno> {
    if flags.bits() & MSG_ZEROCOPY != 0 {
        return Err(Errno::Inval);
    }
    let message = MsgHdr {
        name: 0,
        name_len: 0,
        name_pad: 0,
        iov: parts.as_ptr().expose_provenance(),
        iov_len: parts.len(),
        control: 0,
        control_len: 0,
        flags: 0,
        flags_pad: 0,
    };
    // SAFETY: the initialized header points at parts.len() live iovecs of borrowed bytes.
    // No name/control pointers or deferred MSG_ZEROCOPY reads.
    raw::check(unsafe {
        raw::syscall3(nr::SENDMSG, arg(socket), core::ptr::addr_of!(message).expose_provenance(), raw::unsigned(flags.bits()))
    })
}

/// `recvmsg`: bytes received into `parts`, in order: how many, 0 once a stream's peer has
/// closed. `Effect::Recv`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn recvmsg(socket: Fd, parts: &mut [IoSliceMut<'_>], flags: MsgFlags) -> Result<usize, Errno> {
    // Input MSG_TRUNC may count discarded bytes, even an entire uncopied TCP read.
    if flags.bits() & u32::from_ne_bytes(crate::posix::net::MSG_TRUNC.to_ne_bytes()) != 0 {
        return Err(Errno::Inval);
    }
    let mut message = MsgHdr {
        name: 0,
        name_len: 0,
        name_pad: 0,
        iov: parts.as_mut_ptr().expose_provenance(),
        iov_len: parts.len(),
        control: 0,
        control_len: 0,
        flags: 0,
        flags_pad: 0,
    };
    // SAFETY: `message` is a live `msghdr` naming `parts.len()` live `iovec`s, each over
    // memory this call holds exclusively and the kernel writes at most its length of; no
    // name and no control (null); nothing is kept.
    raw::check(unsafe {
        raw::syscall3(nr::RECVMSG, arg(socket), core::ptr::addr_of_mut!(message).expose_provenance(), raw::unsigned(flags.bits()))
    })
}

/// Which directions a `shutdown` closes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shutdown {
    /// `SHUT_RD`.
    Read,
    /// `SHUT_WR`.
    Write,
    /// `SHUT_RDWR`.
    Both,
}

/// `shutdown`: the socket's `which` directions closed; the peer reads the end.
/// `Effect::Hangup`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn shutdown(socket: Fd, which: Shutdown) -> Result<(), Errno> {
    let how = match which {
        Shutdown::Read => 0,
        Shutdown::Write => 1,
        Shutdown::Both => 2,
    };
    // SAFETY: the call takes numbers and no memory.
    raw::check(unsafe { raw::syscall2(nr::SHUTDOWN, arg(socket), how) }).map(|_| ())
}

/// One typed socket option of [`setsockopt`]: its level and name are the variant, its value
/// the field. The ones blaze-core's sockets, the remote cache client and the test servers set.
/// replaces libc::IPV6_V6ONLY (with setsockopt: blaze_sys::linux::setsockopt(fd, SockOpt::V6Only(on)); Linux; on macOS no item yet)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SockOpt {
    /// `SOL_SOCKET`, `SO_REUSEADDR`.
    ReuseAddr(bool),
    /// `SOL_SOCKET`, `SO_REUSEPORT`.
    ReusePort(bool),
    /// `SOL_SOCKET`, `SO_KEEPALIVE`.
    KeepAlive(bool),
    /// `SOL_SOCKET`, `SO_PASSCRED`: a Unix socket's peer credentials with each message.
    PassCred(bool),
    /// `SOL_SOCKET`, `SO_RCVBUF`, in bytes (the kernel doubles it).
    RecvBuf(u32),
    /// `SOL_SOCKET`, `SO_SNDBUF`, in bytes (the kernel doubles it).
    SendBuf(u32),
    /// `SOL_SOCKET`, `SO_LINGER`: `Some(seconds)` makes a close wait that long for unsent
    /// data, `None` is the default.
    Linger(Option<u32>),
    /// `IPPROTO_TCP`, `TCP_NODELAY`.
    NoDelay(bool),
    /// `IPPROTO_TCP`, `TCP_KEEPIDLE`, in seconds.
    KeepIdle(u32),
    /// `IPPROTO_TCP`, `TCP_KEEPINTVL`, in seconds.
    KeepInterval(u32),
    /// `IPPROTO_TCP`, `TCP_KEEPCNT`.
    KeepCount(u32),
    /// `IPPROTO_IPV6`, `IPV6_V6ONLY`.
    V6Only(bool),
    /// `SOL_UDP`, `UDP_SEGMENT` (`103`): UDP GSO segment size in bytes (`0` disables).
    UdpSegment(u16),
    /// `SOL_UDP`, `UDP_GRO` (`104`): enable UDP Generic Receive Offload.
    UdpGro(bool),
}

/// `SOL_SOCKET`, `IPPROTO_TCP`, `SOL_UDP` and `IPPROTO_IPV6`.
const SOL_SOCKET: usize = 1;
const IPPROTO_TCP: usize = 6;
const SOL_UDP: usize = raw::signed(crate::linux_net_abi::SOL_UDP);
const IPPROTO_IPV6: usize = 41;

/// An `int` option's value of `on`.
#[blaze::noalloc]
#[blaze::nopanic]
const fn flag(on: bool) -> Result<[i32; 2], Errno> {
    Ok([if on { 1 } else { 0 }, 0])
}

/// An `int` option's value of `n`; [`Errno::Inval`] past `i32::MAX`, which no `int` holds.
#[blaze::noalloc]
#[blaze::nopanic]
fn count(n: u32) -> Result<[i32; 2], Errno> {
    Ok([i32::try_from(n).map_err(raw::invalid)?, 0])
}

impl SockOpt {
    /// The level, the name, the value as the kernel reads it (an `int`, or `struct linger`'s
    /// two) and its length.
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn raw(self) -> Result<(usize, usize, [i32; 2], usize), Errno> {
        const INT: usize = size_of::<i32>();
        const LINGER: usize = size_of::<[i32; 2]>();
        let (level, name, value, len) = match self {
            SockOpt::ReuseAddr(on) => (SOL_SOCKET, 2, flag(on), INT),
            SockOpt::ReusePort(on) => (SOL_SOCKET, 15, flag(on), INT),
            SockOpt::KeepAlive(on) => (SOL_SOCKET, 9, flag(on), INT),
            SockOpt::PassCred(on) => (SOL_SOCKET, 16, flag(on), INT),
            SockOpt::RecvBuf(bytes) => (SOL_SOCKET, 8, count(bytes), INT),
            SockOpt::SendBuf(bytes) => (SOL_SOCKET, 7, count(bytes), INT),
            SockOpt::Linger(None) => (SOL_SOCKET, 13, Ok([0, 0]), LINGER),
            SockOpt::Linger(Some(secs)) => match count(secs) {
                Ok([secs, _]) => (SOL_SOCKET, 13, Ok([1, secs]), LINGER),
                Err(errno) => (SOL_SOCKET, 13, Err(errno), LINGER),
            },
            SockOpt::NoDelay(on) => (IPPROTO_TCP, 1, flag(on), INT),
            SockOpt::KeepIdle(secs) => (IPPROTO_TCP, 4, count(secs), INT),
            SockOpt::KeepInterval(secs) => (IPPROTO_TCP, 5, count(secs), INT),
            SockOpt::KeepCount(n) => (IPPROTO_TCP, 6, count(n), INT),
            SockOpt::V6Only(on) => (IPPROTO_IPV6, 26, flag(on), INT),
            SockOpt::UdpSegment(seg) => (
                SOL_UDP,
                raw::signed(crate::linux_net_abi::UDP_SEGMENT),
                Ok([i32::from(seg), 0]),
                INT,
            ),
            SockOpt::UdpGro(on) => (
                SOL_UDP,
                raw::signed(crate::linux_net_abi::UDP_GRO),
                flag(on),
                INT,
            ),
        };
        match value {
            Ok(value) => Ok((level, name, value, len)),
            Err(errno) => Err(errno),
        }
    }
}

/// `setsockopt`: one typed option set on `socket`. [`Errno::Inval`] for a count past
/// `i32::MAX`, refused before the call; an option the socket's protocol lacks is the kernel's
/// refusal, as it gives it.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn setsockopt(socket: Fd, option: SockOpt) -> Result<(), Errno> {
    let (level, name, value, len) = option.raw()?;
    // SAFETY: `value` is live memory of at least `len` bytes (an `int`, or `struct linger`'s
    // two `int`s) the kernel reads and does not keep.
    raw::check(unsafe { raw::syscall5(nr::SETSOCKOPT, arg(socket), level, name, value.as_ptr().expose_provenance(), len) })
        .map(|_| ())
}
