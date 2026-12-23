//! Sockets through the C library's surface (D180): the `#[repr(C)]` address, message and
//! option types with the headers' field names, the constants per system, the `CMSG_*` macros
//! as functions, and typed calls (`Result<_, Errno>`) over both systems.
//!
//! On Linux every call is the kernel's, by raw system call, and no C-library symbol is named
//! (D180): [`socket`], [`bind`], [`connect`], [`listen`], [`send`] and [`recv`] go to
//! `crate::linux::{socket, bind, connect, listen, sendmsg, recvmsg}`, the rest
//! ([`socketpair`], [`getsockname`], the options, the whole-header [`sendmsg`] / [`recvmsg`],
//! [`sendmmsg`], [`recvmmsg`]) to `crate::linux::sock`. On macOS each call is libSystem's
//! (the raw declarations are in `c`, a macOS-only module), through `crate::macos::cold`
//! where that table has it.
//!
//! The seccomp filter's classic BPF opcodes and return actions are here too (Linux), beside
//! `crate::linux::{SockFilter, seccomp_filter}`, which are the replacements of `libc::sock_filter`,
//! `libc::sock_fprog` and the `prctl(PR_SET_SECCOMP)` / `seccomp(SECCOMP_SET_MODE_FILTER)` call.
//!
//! Every item says what it replaces (`/// replaces libc::<name>`), so a port greps for it.

#![expect(non_camel_case_types, non_snake_case, reason = "the C headers' names, so a port is by name")]

#[cfg(target_os = "macos")]
pub mod c;

use core::ffi::{c_char, c_int, c_uint};
use core::mem::{align_of, size_of};
use core::ptr;

use super::io::IoSliceMut;
#[cfg(target_os = "macos")]
use super::io::{counted, said};
#[cfg(target_os = "linux")]
use super::types::size_t;
use super::types::{pid_t, sa_family_t, socklen_t};
use crate::{Errno, Fd};

// ---------------------------------------------------------------------------------------------
// Addresses.
// ---------------------------------------------------------------------------------------------

/// `struct in_addr` (netinet/in.h): an IPv4 address, in network byte order.
/// replaces libc::in_addr
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct in_addr {
    /// `in_addr_t`, network byte order.
    pub s_addr: u32,
}

/// `struct in6_addr` (netinet/in.h): an IPv6 address; aligned to 4 as the headers' union of
/// `uint32_t`s makes it.
/// replaces libc::in6_addr
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C, align(4))]
pub struct in6_addr {
    /// The sixteen bytes, network order.
    pub s6_addr: [u8; 16],
}

/// `struct sockaddr` (sys/socket.h): the generic address every call's prototype takes; a
/// caller passes a [`sockaddr_storage`] or a family's own address cast to it.
/// replaces libc::sockaddr
#[derive(Clone, Copy)]
#[repr(C)]
pub struct sockaddr {
    /// macOS: the address's length.
    #[cfg(target_os = "macos")]
    pub sa_len: u8,
    /// `AF_*`.
    pub sa_family: sa_family_t,
    /// The family's bytes.
    pub sa_data: [c_char; 14],
}

/// `struct sockaddr_storage` (sys/socket.h): room for any family's address, aligned for each.
/// replaces libc::sockaddr_storage
#[derive(Clone, Copy)]
#[repr(C)]
pub struct sockaddr_storage {
    /// macOS: the address's length.
    #[cfg(target_os = "macos")]
    pub ss_len: u8,
    /// `AF_*`: which family's address this holds.
    pub ss_family: sa_family_t,
    #[cfg(target_os = "linux")]
    pad: [u8; 118],
    #[cfg(target_os = "macos")]
    pad1: [u8; 6],
    #[cfg(target_os = "linux")]
    align: u64,
    #[cfg(target_os = "macos")]
    align: i64,
    #[cfg(target_os = "macos")]
    pad2: [u8; 112],
}

impl sockaddr_storage {
    /// All zeros: no address (`AF_UNSPEC`), the room a call writes one into.
    #[cfg(target_os = "linux")]
    pub const ZERO: sockaddr_storage = sockaddr_storage { ss_family: 0, pad: [0; 118], align: 0 };
    /// All zeros: no address (`AF_UNSPEC`), the room a call writes one into.
    #[cfg(target_os = "macos")]
    pub const ZERO: sockaddr_storage =
        sockaddr_storage { ss_len: 0, ss_family: 0, pad1: [0; 6], align: 0, pad2: [0; 112] };
}

/// `struct sockaddr_in` (netinet/in.h): an IPv4 address and port.
/// replaces libc::sockaddr_in
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct sockaddr_in {
    /// macOS: the address's length (16).
    #[cfg(target_os = "macos")]
    pub sin_len: u8,
    /// `AF_INET`.
    pub sin_family: sa_family_t,
    /// `in_port_t`, network byte order.
    pub sin_port: u16,
    /// The address.
    pub sin_addr: in_addr,
    /// Zeros.
    #[cfg(target_os = "linux")]
    pub sin_zero: [u8; 8],
    /// Zeros.
    #[cfg(target_os = "macos")]
    pub sin_zero: [c_char; 8],
}

impl sockaddr_in {
    /// All zeros.
    pub const ZERO: sockaddr_in = sockaddr_in {
        #[cfg(target_os = "macos")]
        sin_len: 0,
        sin_family: 0,
        sin_port: 0,
        sin_addr: in_addr { s_addr: 0 },
        sin_zero: [0; 8],
    };
}

/// `struct sockaddr_in6` (netinet/in.h): an IPv6 address, port, flow label and scope.
/// replaces libc::sockaddr_in6
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct sockaddr_in6 {
    /// macOS: the address's length (28).
    #[cfg(target_os = "macos")]
    pub sin6_len: u8,
    /// `AF_INET6`.
    pub sin6_family: sa_family_t,
    /// `in_port_t`, network byte order.
    pub sin6_port: u16,
    /// The flow information, network byte order.
    pub sin6_flowinfo: u32,
    /// The address.
    pub sin6_addr: in6_addr,
    /// The scope: an interface's index for a link-local address.
    pub sin6_scope_id: u32,
}

impl sockaddr_in6 {
    /// All zeros.
    pub const ZERO: sockaddr_in6 = sockaddr_in6 {
        #[cfg(target_os = "macos")]
        sin6_len: 0,
        sin6_family: 0,
        sin6_port: 0,
        sin6_flowinfo: 0,
        sin6_addr: in6_addr { s6_addr: [0; 16] },
        sin6_scope_id: 0,
    };
}

/// `struct sockaddr_un` (sys/un.h): a path in the file system. 108 bytes of path on Linux,
/// 104 on macOS, a NUL included.
/// replaces libc::sockaddr_un
#[derive(Clone, Copy)]
#[repr(C)]
pub struct sockaddr_un {
    /// macOS: the address's length.
    #[cfg(target_os = "macos")]
    pub sun_len: u8,
    /// `AF_UNIX`.
    pub sun_family: sa_family_t,
    /// The path and its NUL.
    #[cfg(target_os = "linux")]
    pub sun_path: [c_char; 108],
    /// The path and its NUL.
    #[cfg(target_os = "macos")]
    pub sun_path: [c_char; 104],
}

impl sockaddr_un {
    /// All zeros.
    pub const ZERO: sockaddr_un = sockaddr_un {
        #[cfg(target_os = "macos")]
        sun_len: 0,
        sun_family: 0,
        #[cfg(target_os = "linux")]
        sun_path: [0; 108],
        #[cfg(target_os = "macos")]
        sun_path: [0; 104],
    };
}

/// `struct in_pktinfo` (netinet/in.h): `IP_PKTINFO`'s control message, the interface and
/// the address a datagram arrived at or leaves from.
/// replaces libc::in_pktinfo
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct in_pktinfo {
    /// The interface's index (`int` on Linux, `unsigned int` on macOS).
    #[cfg(target_os = "linux")]
    pub ipi_ifindex: c_int,
    /// The interface's index (`int` on Linux, `unsigned int` on macOS).
    #[cfg(target_os = "macos")]
    pub ipi_ifindex: c_uint,
    /// The local address the reply leaves from.
    pub ipi_spec_dst: in_addr,
    /// The header's destination address.
    pub ipi_addr: in_addr,
}

impl in_pktinfo {
    /// All zeros.
    pub const ZERO: in_pktinfo =
        in_pktinfo { ipi_ifindex: 0, ipi_spec_dst: in_addr { s_addr: 0 }, ipi_addr: in_addr { s_addr: 0 } };
}

/// `struct in6_pktinfo` (netinet/in.h; `netinet6/in6.h` on macOS): `IPV6_PKTINFO`'s
/// control message.
/// replaces libc::in6_pktinfo
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct in6_pktinfo {
    /// The address.
    pub ipi6_addr: in6_addr,
    /// The interface's index.
    pub ipi6_ifindex: c_uint,
}

impl in6_pktinfo {
    /// All zeros.
    pub const ZERO: in6_pktinfo = in6_pktinfo { ipi6_addr: in6_addr { s6_addr: [0; 16] }, ipi6_ifindex: 0 };
}

/// `struct linger` (sys/socket.h): `SO_LINGER`'s value (`SO_LINGER_SEC`'s on macOS).
/// replaces libc::linger
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct linger {
    /// Whether a close lingers.
    pub l_onoff: c_int,
    /// How long: seconds on Linux and for `SO_LINGER_SEC`; clock ticks for macOS's `SO_LINGER`.
    pub l_linger: c_int,
}

/// `struct ip_mreq` (netinet/in.h): `IP_ADD_MEMBERSHIP`'s value — an IPv4 multicast group and
/// the local interface address to join it on.
/// replaces libc::ip_mreq
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct ip_mreq {
    /// IPv4 multicast group address, network byte order.
    pub imr_multiaddr: in_addr,
    /// Local interface IPv4 address (`INADDR_ANY` = 0 for default), network byte order.
    pub imr_interface: in_addr,
}

// ---------------------------------------------------------------------------------------------
// Messages and control messages.
// ---------------------------------------------------------------------------------------------

/// `struct msghdr` (sys/socket.h): one message's address, parts and control messages. Its
/// lengths are `size_t` on Linux (glibc and musl alike on 64 bits) and `int` / `socklen_t` on
/// macOS.
/// replaces libc::msghdr
#[derive(Clone, Copy)]
#[repr(C)]
pub struct msghdr {
    /// The peer's address, or null.
    pub msg_name: *mut core::ffi::c_void,
    /// Its length.
    pub msg_namelen: socklen_t,
    /// The parts: `struct iovec`s, which are [`IoSliceMut`] (one layout for sending and
    /// receiving; the borrow is the caller's to keep live, as the `unsafe` calls say).
    pub msg_iov: *mut IoSliceMut<'static>,
    /// How many parts.
    #[cfg(target_os = "linux")]
    pub msg_iovlen: size_t,
    /// How many parts.
    #[cfg(target_os = "macos")]
    pub msg_iovlen: c_int,
    /// The control messages' buffer, or null.
    pub msg_control: *mut core::ffi::c_void,
    /// Its length.
    #[cfg(target_os = "linux")]
    pub msg_controllen: size_t,
    /// Its length.
    #[cfg(target_os = "macos")]
    pub msg_controllen: socklen_t,
    /// What the receive found (`MSG_TRUNC`, ...).
    pub msg_flags: c_int,
}

impl msghdr {
    /// No address, no part, no control message.
    pub const ZERO: msghdr = msghdr {
        msg_name: ptr::null_mut(),
        msg_namelen: 0,
        msg_iov: ptr::null_mut(),
        msg_iovlen: 0,
        msg_control: ptr::null_mut(),
        msg_controllen: 0,
        msg_flags: 0,
    };
}

/// `struct mmsghdr` (sys/socket.h, Linux): one message of `sendmmsg` or `recvmmsg` and the
/// bytes it moved.
/// replaces libc::mmsghdr
#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
#[repr(C)]
pub struct mmsghdr {
    /// The message.
    pub msg_hdr: msghdr,
    /// The bytes sent or received.
    pub msg_len: c_uint,
}

#[cfg(target_os = "linux")]
impl mmsghdr {
    /// An empty message.
    pub const ZERO: mmsghdr = mmsghdr { msg_hdr: msghdr::ZERO, msg_len: 0 };
}

/// `struct cmsghdr` (sys/socket.h): one control message's header; its data follows at
/// [`CMSG_DATA`].
/// replaces libc::cmsghdr
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct cmsghdr {
    /// The header's and the data's length, unpadded ([`CMSG_LEN`]).
    #[cfg(target_os = "linux")]
    pub cmsg_len: size_t,
    /// The header's and the data's length, unpadded ([`CMSG_LEN`]).
    #[cfg(target_os = "macos")]
    pub cmsg_len: socklen_t,
    /// The protocol's level (`IPPROTO_IP`, ...).
    pub cmsg_level: c_int,
    /// The message's kind (`IP_TOS`, ...).
    pub cmsg_type: c_int,
}

/// The alignment of a control message and its data: `size_t`'s on Linux (glibc's
/// `CMSG_ALIGN`), 4 on macOS (`__DARWIN_ALIGN32`).
#[cfg(target_os = "linux")]
const CMSG_ALIGNMENT: usize = size_of::<usize>();
#[cfg(target_os = "macos")]
const CMSG_ALIGNMENT: usize = 4;

/// Round up only when the aligned length is representable.
#[blaze::noalloc]
#[blaze::nopanic]
const fn cmsg_align(len: usize) -> Option<usize> {
    let mask = CMSG_ALIGNMENT - 1;
    match len.checked_add(mask) {
        Some(padded) => Some(padded & !mask),
        None => None,
    }
}

/// Both ABIs already pad the header to the control message alignment.
const CMSG_HEADER: usize = size_of::<cmsghdr>();
const _: () = assert!(CMSG_HEADER <= crate::u32_to_usize(c_uint::MAX) && CMSG_HEADER % CMSG_ALIGNMENT == 0);

#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
const fn control_bytes(len: size_t) -> usize { len }

#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
const fn control_bytes(len: socklen_t) -> usize { crate::u32_to_usize(len) }

// Callers bound the length to c_uint::MAX before extracting the low word.
#[blaze::noalloc]
#[blaze::nopanic]
const fn control_word(len: usize) -> c_uint {
    let [a, b, c, d, ..] = len.to_le_bytes();
    c_uint::from_le_bytes([a, b, c, d])
}

/// `CMSG_LEN(len)`: a control message's `cmsg_len` for `len` bytes of data.
/// replaces libc::CMSG_LEN
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn CMSG_LEN(len: c_uint) -> c_uint {
    control_word(CMSG_HEADER).saturating_add(len)
}

/// `CMSG_SPACE(len)`: the bytes of control buffer a message of `len` bytes of data takes,
/// padding included. As with `CMSG_LEN`, an unrepresentable size saturates at `c_uint::MAX`.
/// replaces libc::CMSG_SPACE
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn CMSG_SPACE(len: c_uint) -> c_uint {
    let Some(aligned) = cmsg_align(crate::u32_to_usize(len)) else {
        return c_uint::MAX;
    };
    match CMSG_HEADER.checked_add(aligned) {
        Some(space) if space <= crate::u32_to_usize(c_uint::MAX) => control_word(space),
        Some(_) | None => c_uint::MAX,
    }
}

/// `CMSG_FIRSTHDR(mhdr)`: the first control message of `mhdr`'s buffer, or null when the
/// buffer cannot hold a header. The pointer may be unaligned. Before reading a payload,
/// check both the header's declared length and the available control bytes.
/// replaces libc::CMSG_FIRSTHDR
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn CMSG_FIRSTHDR(mhdr: &msghdr) -> *mut cmsghdr {
    if control_bytes(mhdr.msg_controllen) >= size_of::<cmsghdr>() {
        mhdr.msg_control.cast()
    } else {
        ptr::null_mut()
    }
}

/// `CMSG_DATA(cmsg)`: where the control message's data starts. Address arithmetic only:
/// nothing is read.
/// replaces libc::CMSG_DATA
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn CMSG_DATA(cmsg: *const cmsghdr) -> *mut u8 {
    cmsg.cast::<u8>().wrapping_add(CMSG_HEADER).cast_mut()
}

/// `CMSG_NXTHDR(mhdr, cmsg)`: the control message after `cmsg` in `mhdr`'s buffer, or null
/// when there is none. As glibc's `__cmsg_nxthdr`, on both systems: null for a header whose
/// `cmsg_len` is below a header's (macOS's macro would step by 0 and never end), for a next
/// header that does not fit the buffer, and for one whose own length runs past it.
/// The next slot may still be zeroed when constructing a message. Its minimum length
/// is checked when advancing from it, after the caller has written the header.
/// replaces libc::CMSG_NXTHDR
///
/// # Safety
///
/// `msg_control` grants read access to `msg_controllen` live bytes. Supply null to
/// start or the address of a header in that buffer. The current and next length
/// fields must be initialized and stable. Zero the buffer before constructing a message.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the caller supplies readable length fields under the control buffer's provenance.
pub unsafe fn CMSG_NXTHDR(mhdr: &msghdr, cmsg: *const cmsghdr) -> *mut cmsghdr {
    if cmsg.is_null() {
        return CMSG_FIRSTHDR(mhdr);
    }
    let base = mhdr.msg_control.cast::<u8>();
    let Some(offset) = cmsg.addr().checked_sub(base.addr()) else {
        return ptr::null_mut();
    };
    let remaining = control_bytes(mhdr.msg_controllen).saturating_sub(offset);
    if base.is_null() || remaining < CMSG_HEADER {
        return ptr::null_mut();
    }
    let current = base.wrapping_add(offset).cast::<cmsghdr>();
    // SAFETY: a whole header fits above and its length is initialized by contract.
    let len = control_bytes(unsafe { ptr::addr_of!((*current).cmsg_len).read_unaligned() });
    if len < size_of::<cmsghdr>() {
        return ptr::null_mut();
    }
    let Some(step) = cmsg_align(len) else {
        return ptr::null_mut();
    };
    let available = remaining.saturating_sub(step);
    if available < CMSG_HEADER {
        return ptr::null_mut();
    }
    let next_header = current.cast::<u8>().wrapping_add(step).cast::<cmsghdr>();
    // SAFETY: the next header fits and its length is initialized even during construction.
    let next_len = control_bytes(unsafe { ptr::addr_of!((*next_header).cmsg_len).read_unaligned() });
    // A final control message need not include trailing alignment padding.
    if next_len <= available { next_header } else { ptr::null_mut() }
}

// ---------------------------------------------------------------------------------------------
// Constants: families, kinds, levels, options and flags, per system.
// ---------------------------------------------------------------------------------------------

/// `AF_UNIX` (sys/socket.h).
/// replaces libc::AF_UNIX
pub const AF_UNIX: c_int = 1;
/// `AF_INET` (sys/socket.h).
/// replaces libc::AF_INET
pub const AF_INET: c_int = 2;
/// `AF_INET6` (sys/socket.h).
/// replaces libc::AF_INET6
#[cfg(target_os = "linux")]
pub const AF_INET6: c_int = 10;
/// `AF_INET6` (sys/socket.h).
/// replaces libc::AF_INET6
#[cfg(target_os = "macos")]
pub const AF_INET6: c_int = 30;

/// `SOCK_STREAM` (sys/socket.h).
/// replaces libc::SOCK_STREAM
pub const SOCK_STREAM: c_int = 1;
/// `SOCK_DGRAM` (sys/socket.h).
/// replaces libc::SOCK_DGRAM
pub const SOCK_DGRAM: c_int = 2;
/// `SOCK_CLOEXEC` (bits/socket_type.h, Linux): or'd into a socket's kind.
/// replaces libc::SOCK_CLOEXEC
#[cfg(target_os = "linux")]
pub const SOCK_CLOEXEC: c_int = 0o2000000;
/// `SOCK_NONBLOCK` (bits/socket_type.h, Linux): or'd into a socket's kind; the same bit as
/// `O_NONBLOCK` on aarch64 and x86-64. macOS has none (`fionbio` after the call).
/// replaces libc::SOCK_NONBLOCK (blaze_sys::posix::net::SOCK_NONBLOCK, or linux::SockFlags::NONBLOCK in the typed calls; Linux only)
#[cfg(target_os = "linux")]
pub const SOCK_NONBLOCK: c_int = 0o4000;

/// `SOMAXCONN` (sys/socket.h): the largest backlog `listen` keeps.
/// replaces libc::SOMAXCONN
#[cfg(target_os = "linux")]
pub const SOMAXCONN: c_int = 4096;
/// `SOMAXCONN` (sys/socket.h): the largest backlog `listen` keeps.
/// replaces libc::SOMAXCONN
#[cfg(target_os = "macos")]
pub const SOMAXCONN: c_int = 128;

/// `SHUT_RDWR` (sys/socket.h): both directions; `crate::linux::Shutdown::Both` in the typed
/// call. Kept for an io_uring `shutdown`'s operand.
/// replaces libc::SHUT_RDWR
pub const SHUT_RDWR: c_int = 2;

/// `IPPROTO_IP` (netinet/in.h).
/// replaces libc::IPPROTO_IP
pub const IPPROTO_IP: c_int = 0;
/// `IPPROTO_TCP` (netinet/in.h).
/// replaces libc::IPPROTO_TCP
pub const IPPROTO_TCP: c_int = 6;
/// `IPPROTO_IPV6` (netinet/in.h).
/// replaces libc::IPPROTO_IPV6
pub const IPPROTO_IPV6: c_int = 41;
/// `SOL_UDP` (sys/socket.h, Linux): `IPPROTO_UDP` as an option level.
/// replaces libc::SOL_UDP
#[cfg(target_os = "linux")]
pub const SOL_UDP: c_int = 17;
/// `SOL_LOCAL` (sys/un.h, macOS): a Unix socket's own options.
/// replaces libc::SOL_LOCAL
#[cfg(target_os = "macos")]
pub const SOL_LOCAL: c_int = 0;
/// `LOCAL_PEERPID` (sys/un.h, macOS): the peer's process id, a `pid_t` ([`peer_pid`]).
/// replaces libc::LOCAL_PEERPID
#[cfg(target_os = "macos")]
pub const LOCAL_PEERPID: c_int = 0x002;

// SOL_SOCKET options from asm-generic/socket.h (Linux) and sys/socket.h (macOS).
/// `SOL_SOCKET`.
/// replaces libc::SOL_SOCKET
#[cfg(target_os = "linux")]
pub const SOL_SOCKET: c_int = 1;
/// `SOL_SOCKET`.
/// replaces libc::SOL_SOCKET
#[cfg(target_os = "macos")]
pub const SOL_SOCKET: c_int = 0xffff;
/// `SO_REUSEADDR`.
/// replaces libc::SO_REUSEADDR
#[cfg(target_os = "linux")]
pub const SO_REUSEADDR: c_int = 2;
/// `SO_REUSEADDR`.
/// replaces libc::SO_REUSEADDR
#[cfg(target_os = "macos")]
pub const SO_REUSEADDR: c_int = 0x0004;
/// `SO_TYPE`: the socket's kind (`SOCK_STREAM`, ...).
/// replaces libc::SO_TYPE
#[cfg(target_os = "linux")]
pub const SO_TYPE: c_int = 3;
/// `SO_TYPE`: the socket's kind (`SOCK_STREAM`, ...).
/// replaces libc::SO_TYPE
#[cfg(target_os = "macos")]
pub const SO_TYPE: c_int = 0x1008;
/// `SO_ERROR`: the pending error, cleared by the read ([`pending_error`]).
/// replaces libc::SO_ERROR
#[cfg(target_os = "linux")]
pub const SO_ERROR: c_int = 4;
/// `SO_ERROR`: the pending error, cleared by the read ([`pending_error`]).
/// replaces libc::SO_ERROR
#[cfg(target_os = "macos")]
pub const SO_ERROR: c_int = 0x1007;
/// `SO_BROADCAST`: permit sending broadcast datagrams on a datagram socket.
/// replaces libc::SO_BROADCAST
#[cfg(target_os = "linux")]
pub const SO_BROADCAST: c_int = 6;
/// `SO_BROADCAST`: permit sending broadcast datagrams on a datagram socket.
/// replaces libc::SO_BROADCAST
#[cfg(target_os = "macos")]
pub const SO_BROADCAST: c_int = 0x0020;
/// `SO_SNDBUF`.
/// replaces libc::SO_SNDBUF
#[cfg(target_os = "linux")]
pub const SO_SNDBUF: c_int = 7;
/// `SO_SNDBUF`.
/// replaces libc::SO_SNDBUF
#[cfg(target_os = "macos")]
pub const SO_SNDBUF: c_int = 0x1001;
/// `SO_RCVBUF`.
/// replaces libc::SO_RCVBUF
#[cfg(target_os = "linux")]
pub const SO_RCVBUF: c_int = 8;
/// `SO_RCVBUF`.
/// replaces libc::SO_RCVBUF
#[cfg(target_os = "macos")]
pub const SO_RCVBUF: c_int = 0x1002;
/// `SO_KEEPALIVE`.
/// replaces libc::SO_KEEPALIVE
#[cfg(target_os = "linux")]
pub const SO_KEEPALIVE: c_int = 9;
/// `SO_KEEPALIVE`.
/// replaces libc::SO_KEEPALIVE
#[cfg(target_os = "macos")]
pub const SO_KEEPALIVE: c_int = 0x0008;
/// `SO_LINGER`: a [`linger`] in seconds on Linux, in clock ticks on macOS (use
/// `SO_LINGER_SEC` there).
/// replaces libc::SO_LINGER
#[cfg(target_os = "linux")]
pub const SO_LINGER: c_int = 13;
/// `SO_LINGER`: a [`linger`] in seconds on Linux, in clock ticks on macOS (use
/// `SO_LINGER_SEC` there).
/// replaces libc::SO_LINGER
#[cfg(target_os = "macos")]
pub const SO_LINGER: c_int = 0x0080;
/// `SO_REUSEPORT`.
/// replaces libc::SO_REUSEPORT
#[cfg(target_os = "linux")]
pub const SO_REUSEPORT: c_int = 15;
/// `SO_REUSEPORT`.
/// replaces libc::SO_REUSEPORT
#[cfg(target_os = "macos")]
pub const SO_REUSEPORT: c_int = 0x0200;
/// `SO_ACCEPTCONN`: whether the socket listens.
/// replaces libc::SO_ACCEPTCONN
#[cfg(target_os = "linux")]
pub const SO_ACCEPTCONN: c_int = 30;
/// `SO_ACCEPTCONN`: whether the socket listens.
/// replaces libc::SO_ACCEPTCONN
#[cfg(target_os = "macos")]
pub const SO_ACCEPTCONN: c_int = 0x0002;
/// `SO_NOSIGPIPE` (macOS): a write to a closed peer is `EPIPE` and no `SIGPIPE`.
/// replaces libc::SO_NOSIGPIPE
#[cfg(target_os = "macos")]
pub const SO_NOSIGPIPE: c_int = 0x1022;
/// `SO_LINGER_SEC` (macOS): `SO_LINGER` in seconds.
/// replaces libc::SO_LINGER_SEC
#[cfg(target_os = "macos")]
pub const SO_LINGER_SEC: c_int = 0x1080;

/// `TCP_NODELAY` (netinet/tcp.h).
/// replaces libc::TCP_NODELAY
pub const TCP_NODELAY: c_int = 1;
/// `TCP_KEEPIDLE` (netinet/tcp.h, Linux): idle seconds before the first probe (macOS:
/// [`TCP_KEEPALIVE`]).
/// replaces libc::TCP_KEEPIDLE
#[cfg(target_os = "linux")]
pub const TCP_KEEPIDLE: c_int = 4;
/// `TCP_KEEPALIVE` (netinet/tcp.h, macOS): Linux's `TCP_KEEPIDLE`.
/// replaces libc::TCP_KEEPALIVE
#[cfg(target_os = "macos")]
pub const TCP_KEEPALIVE: c_int = 0x10;
/// Darwin netinet/tcp.h: explicit congestion notification, passed as a c_int.
#[cfg(target_os = "macos")]
const TCP_ENABLE_ECN: c_int = 0x104;
/// `TCP_KEEPINTVL` (netinet/tcp.h).
/// replaces libc::TCP_KEEPINTVL
#[cfg(target_os = "linux")]
pub const TCP_KEEPINTVL: c_int = 5;
/// `TCP_KEEPINTVL` (netinet/tcp.h).
/// replaces libc::TCP_KEEPINTVL
#[cfg(target_os = "macos")]
pub const TCP_KEEPINTVL: c_int = 0x101;
/// `TCP_KEEPCNT` (netinet/tcp.h).
/// replaces libc::TCP_KEEPCNT
#[cfg(target_os = "linux")]
pub const TCP_KEEPCNT: c_int = 6;
/// `TCP_KEEPCNT` (netinet/tcp.h).
/// replaces libc::TCP_KEEPCNT
#[cfg(target_os = "macos")]
pub const TCP_KEEPCNT: c_int = 0x102;
/// `TCP_QUICKACK` (netinet/tcp.h, Linux).
/// replaces libc::TCP_QUICKACK
#[cfg(target_os = "linux")]
pub const TCP_QUICKACK: c_int = 12;
/// `TCP_CONGESTION` (netinet/tcp.h, Linux): the congestion control's name, bytes.
/// replaces libc::TCP_CONGESTION
#[cfg(target_os = "linux")]
pub const TCP_CONGESTION: c_int = 13;
/// `TCP_FASTOPEN` (netinet/tcp.h).
/// replaces libc::TCP_FASTOPEN
#[cfg(target_os = "linux")]
pub const TCP_FASTOPEN: c_int = 23;
/// `TCP_FASTOPEN` (netinet/tcp.h).
/// replaces libc::TCP_FASTOPEN
#[cfg(target_os = "macos")]
pub const TCP_FASTOPEN: c_int = 0x105;
/// `TCP_NOTSENT_LOWAT` (netinet/tcp.h).
/// replaces libc::TCP_NOTSENT_LOWAT
#[cfg(target_os = "linux")]
pub const TCP_NOTSENT_LOWAT: c_int = 25;
/// `TCP_NOTSENT_LOWAT` (netinet/tcp.h, macOS 10.11; the `libc` crate lacks it, which is why
/// blaze-core declared `MACOS_TCP_NOTSENT_LOWAT`).
/// replaces blaze_core::sockopt::MACOS_TCP_NOTSENT_LOWAT
#[cfg(target_os = "macos")]
pub const TCP_NOTSENT_LOWAT: c_int = 0x201;
/// `TCP_FASTOPEN_CONNECT` (netinet/tcp.h, Linux 4.11).
/// replaces libc::TCP_FASTOPEN_CONNECT
#[cfg(target_os = "linux")]
pub const TCP_FASTOPEN_CONNECT: c_int = 30;

/// `IP_TOS` (netinet/in.h).
/// replaces libc::IP_TOS
#[cfg(target_os = "linux")]
pub const IP_TOS: c_int = 1;
/// `IP_TOS` (netinet/in.h).
/// replaces libc::IP_TOS
#[cfg(target_os = "macos")]
pub const IP_TOS: c_int = 3;
/// `IP_RECVDSTADDR` (netinet/in.h, macOS): a datagram's destination address as an
/// [`in_addr`] control message.
/// replaces libc::IP_RECVDSTADDR
#[cfg(target_os = "macos")]
pub const IP_RECVDSTADDR: c_int = 7;
/// `IP_PKTINFO` (netinet/in.h): an [`in_pktinfo`] control message.
/// replaces libc::IP_PKTINFO
#[cfg(target_os = "linux")]
pub const IP_PKTINFO: c_int = 8;
/// `IP_PKTINFO` (netinet/in.h): an [`in_pktinfo`] control message.
/// replaces libc::IP_PKTINFO
#[cfg(target_os = "macos")]
pub const IP_PKTINFO: c_int = 26;
/// `IP_MTU_DISCOVER` (bits/in.h, Linux): the path MTU discovery mode, an `IP_PMTUDISC_*`.
/// replaces libc::IP_MTU_DISCOVER
#[cfg(target_os = "linux")]
pub const IP_MTU_DISCOVER: c_int = 10;
/// `IP_RECVTOS` (netinet/in.h): each datagram's TOS byte as a control message.
/// replaces libc::IP_RECVTOS
#[cfg(target_os = "linux")]
pub const IP_RECVTOS: c_int = 13;
/// `IP_RECVTOS` (netinet/in.h): each datagram's TOS byte as a control message.
/// replaces libc::IP_RECVTOS
#[cfg(target_os = "macos")]
pub const IP_RECVTOS: c_int = 27;
/// `IP_DONTFRAG` (netinet/in.h, macOS): the don't-fragment bit.
/// replaces libc::IP_DONTFRAG
#[cfg(target_os = "macos")]
pub const IP_DONTFRAG: c_int = 28;
/// `IP_MULTICAST_TTL` (netinet/in.h): hop limit for outgoing IPv4 multicast datagrams.
/// replaces libc::IP_MULTICAST_TTL
#[cfg(target_os = "linux")]
pub const IP_MULTICAST_TTL: c_int = 33;
/// `IP_MULTICAST_TTL` (netinet/in.h): hop limit for outgoing IPv4 multicast datagrams.
/// replaces libc::IP_MULTICAST_TTL
#[cfg(target_os = "macos")]
pub const IP_MULTICAST_TTL: c_int = 10;
/// `IP_MULTICAST_LOOP` (netinet/in.h): whether outgoing IPv4 multicast datagrams loop back to local sockets.
/// replaces libc::IP_MULTICAST_LOOP
#[cfg(target_os = "linux")]
pub const IP_MULTICAST_LOOP: c_int = 34;
/// `IP_MULTICAST_LOOP` (netinet/in.h): whether outgoing IPv4 multicast datagrams loop back to local sockets.
/// replaces libc::IP_MULTICAST_LOOP
#[cfg(target_os = "macos")]
pub const IP_MULTICAST_LOOP: c_int = 11;
/// `IP_ADD_MEMBERSHIP` (netinet/in.h): join an IPv4 multicast group ([`ip_mreq`]).
/// replaces libc::IP_ADD_MEMBERSHIP
#[cfg(target_os = "linux")]
pub const IP_ADD_MEMBERSHIP: c_int = 35;
/// `IP_ADD_MEMBERSHIP` (netinet/in.h): join an IPv4 multicast group ([`ip_mreq`]).
/// replaces libc::IP_ADD_MEMBERSHIP
#[cfg(target_os = "macos")]
pub const IP_ADD_MEMBERSHIP: c_int = 12;

/// `IP_PMTUDISC_DONT` (bits/in.h, Linux).
/// replaces libc::IP_PMTUDISC_DONT
#[cfg(target_os = "linux")]
pub const IP_PMTUDISC_DONT: c_int = 0;
/// `IP_PMTUDISC_WANT` (bits/in.h, Linux).
/// replaces libc::IP_PMTUDISC_WANT
#[cfg(target_os = "linux")]
pub const IP_PMTUDISC_WANT: c_int = 1;
/// `IP_PMTUDISC_DO` (bits/in.h, Linux).
/// replaces libc::IP_PMTUDISC_DO
#[cfg(target_os = "linux")]
pub const IP_PMTUDISC_DO: c_int = 2;
/// `IP_PMTUDISC_PROBE` (bits/in.h, Linux).
/// replaces libc::IP_PMTUDISC_PROBE
#[cfg(target_os = "linux")]
pub const IP_PMTUDISC_PROBE: c_int = 3;
/// `IP_PMTUDISC_INTERFACE` (bits/in.h, Linux).
/// replaces libc::IP_PMTUDISC_INTERFACE
#[cfg(target_os = "linux")]
pub const IP_PMTUDISC_INTERFACE: c_int = 4;
/// `IP_PMTUDISC_OMIT` (bits/in.h, Linux).
/// replaces libc::IP_PMTUDISC_OMIT
#[cfg(target_os = "linux")]
pub const IP_PMTUDISC_OMIT: c_int = 5;

/// `IPV6_MTU_DISCOVER` (bits/in.h, Linux).
/// replaces libc::IPV6_MTU_DISCOVER
#[cfg(target_os = "linux")]
pub const IPV6_MTU_DISCOVER: c_int = 23;
/// `IPV6_PMTUDISC_PROBE` (bits/in.h, Linux).
/// replaces libc::IPV6_PMTUDISC_PROBE
#[cfg(target_os = "linux")]
pub const IPV6_PMTUDISC_PROBE: c_int = 3;
/// `IPV6_V6ONLY` (bits/in.h, netinet6/in6.h): an `int` option of `IPPROTO_IPV6`; an IPv6 socket that
/// takes no IPv4-mapped peers ([`setsockopt_int`]).
/// replaces libc::IPV6_V6ONLY (blaze_sys::posix::net::IPV6_V6ONLY with setsockopt_int; both systems, each its own number)
#[cfg(target_os = "linux")]
pub const IPV6_V6ONLY: c_int = 26;
/// `IPV6_V6ONLY` (bits/in.h, netinet6/in6.h): an `int` option of `IPPROTO_IPV6`; an IPv6 socket that
/// takes no IPv4-mapped peers ([`setsockopt_int`]).
/// replaces libc::IPV6_V6ONLY (blaze_sys::posix::net::IPV6_V6ONLY with setsockopt_int; both systems, each its own number)
#[cfg(target_os = "macos")]
pub const IPV6_V6ONLY: c_int = 27;
/// `IPV6_TCLASS` (netinet/in.h, netinet6/in6.h): the traffic class, IPv6's TOS byte.
/// replaces libc::IPV6_TCLASS
#[cfg(target_os = "linux")]
pub const IPV6_TCLASS: c_int = 67;
/// `IPV6_TCLASS` (netinet/in.h, netinet6/in6.h): the traffic class, IPv6's TOS byte.
/// replaces libc::IPV6_TCLASS
#[cfg(target_os = "macos")]
pub const IPV6_TCLASS: c_int = 36;
/// `IPV6_RECVTCLASS` (netinet/in.h, netinet6/in6.h).
/// replaces libc::IPV6_RECVTCLASS
#[cfg(target_os = "linux")]
pub const IPV6_RECVTCLASS: c_int = 66;
/// `IPV6_RECVTCLASS` (netinet/in.h, netinet6/in6.h).
/// replaces libc::IPV6_RECVTCLASS
#[cfg(target_os = "macos")]
pub const IPV6_RECVTCLASS: c_int = 35;
/// `IPV6_PKTINFO` (netinet/in.h, netinet6/in6.h): an [`in6_pktinfo`] control message.
/// replaces libc::IPV6_PKTINFO
#[cfg(target_os = "linux")]
pub const IPV6_PKTINFO: c_int = 50;
/// `IPV6_PKTINFO` (netinet/in.h, netinet6/in6.h): an [`in6_pktinfo`] control message.
/// replaces libc::IPV6_PKTINFO
#[cfg(target_os = "macos")]
pub const IPV6_PKTINFO: c_int = 46;
/// `IPV6_RECVPKTINFO` (netinet/in.h, netinet6/in6.h).
/// replaces libc::IPV6_RECVPKTINFO
#[cfg(target_os = "linux")]
pub const IPV6_RECVPKTINFO: c_int = 49;
/// `IPV6_RECVPKTINFO` (netinet/in.h, netinet6/in6.h).
/// replaces libc::IPV6_RECVPKTINFO
#[cfg(target_os = "macos")]
pub const IPV6_RECVPKTINFO: c_int = 61;
/// `IPV6_DONTFRAG` (netinet/in.h; netinet6/in6.h): the same number on both.
/// replaces libc::IPV6_DONTFRAG
pub const IPV6_DONTFRAG: c_int = 62;

/// `UDP_SEGMENT` (netinet/udp.h, Linux 4.18): GSO's segment size, a `u16` control message.
/// replaces libc::UDP_SEGMENT
#[cfg(target_os = "linux")]
pub const UDP_SEGMENT: c_int = 103;
/// `UDP_GRO` (netinet/udp.h, Linux 5.0): coalesced receives; the segment size as an `int`
/// control message.
/// replaces libc::UDP_GRO
#[cfg(target_os = "linux")]
pub const UDP_GRO: c_int = 104;

/// `MSG_TRUNC` (sys/socket.h): a datagram was longer than its room (in `msg_flags`).
/// replaces libc::MSG_TRUNC
#[cfg(target_os = "linux")]
pub const MSG_TRUNC: c_int = 0x20;
/// `MSG_TRUNC` (sys/socket.h): a datagram was longer than its room (in `msg_flags`).
/// replaces libc::MSG_TRUNC
#[cfg(target_os = "macos")]
pub const MSG_TRUNC: c_int = 0x10;
/// `MSG_NOSIGNAL` (sys/socket.h, macOS 10.14+): a send to a closed peer is `EPIPE` and no `SIGPIPE`.
/// `MsgFlags::NO_SIGNAL` in the typed calls.
/// replaces libc::MSG_NOSIGNAL
#[cfg(target_os = "linux")]
pub const MSG_NOSIGNAL: c_int = 0x4000;
/// `MSG_NOSIGNAL` (sys/socket.h, macOS 10.14+): a send to a closed peer is `EPIPE` and no `SIGPIPE`.
/// `MsgFlags::NO_SIGNAL` in the typed calls.
/// replaces libc::MSG_NOSIGNAL
#[cfg(target_os = "macos")]
pub const MSG_NOSIGNAL: c_int = 0x80000;
/// `MSG_CTRUNC` (sys/socket.h): the control messages were longer than their room (in
/// `msg_flags`).
/// replaces libc::MSG_CTRUNC
#[cfg(target_os = "linux")]
pub const MSG_CTRUNC: c_int = 0x8;
/// `MSG_CTRUNC` (sys/socket.h): the control messages were longer than their room (in
/// `msg_flags`).
/// replaces libc::MSG_CTRUNC
#[cfg(target_os = "macos")]
pub const MSG_CTRUNC: c_int = 0x20;
/// `MSG_CMSG_CLOEXEC` (sys/socket.h, Linux): descriptors received by `SCM_RIGHTS` are
/// close-on-exec. `MsgFlags::CMSG_CLOSE_ON_EXEC` in the typed calls.
/// replaces libc::MSG_CMSG_CLOEXEC
#[cfg(target_os = "linux")]
pub const MSG_CMSG_CLOEXEC: c_int = 0x4000_0000;
/// `SCM_RIGHTS` (sys/socket.h): a control message of descriptors (`int`s), at level
/// `SOL_SOCKET`.
/// replaces libc::SCM_RIGHTS
pub const SCM_RIGHTS: c_int = 0x01;
/// `SO_PEERCRED` (asm-generic/socket.h, Linux): a Unix socket's peer as a [`ucred`]
/// ([`peer_cred`]).
/// replaces libc::SO_PEERCRED
#[cfg(target_os = "linux")]
pub const SO_PEERCRED: c_int = 17;
/// `SO_RCVTIMEO` (asm-generic/socket.h: `SO_RCVTIMEO_OLD`, the 64-bit `time_t` one on both
/// 64-bit targets): a receive's timeout, a `struct timeval`.
/// replaces libc::SO_RCVTIMEO
#[cfg(target_os = "linux")]
pub const SO_RCVTIMEO: c_int = 20;
/// `SO_RCVTIMEO` (asm-generic/socket.h: `SO_RCVTIMEO_OLD`, the 64-bit `time_t` one on both
/// 64-bit targets): a receive's timeout, a `struct timeval`.
/// replaces libc::SO_RCVTIMEO
#[cfg(target_os = "macos")]
pub const SO_RCVTIMEO: c_int = 0x1006;
/// `SO_SNDTIMEO` (asm-generic/socket.h: `SO_SNDTIMEO_OLD`): a send's timeout, a
/// `struct timeval`.
/// replaces libc::SO_SNDTIMEO
#[cfg(target_os = "linux")]
pub const SO_SNDTIMEO: c_int = 21;
/// `SO_SNDTIMEO` (asm-generic/socket.h: `SO_SNDTIMEO_OLD`): a send's timeout, a
/// `struct timeval`.
/// replaces libc::SO_SNDTIMEO
#[cfg(target_os = "macos")]
pub const SO_SNDTIMEO: c_int = 0x1005;
/// `LOCAL_PEERTOKEN` (sys/un.h, macOS): the peer's audit token, eight `u32`s
/// ([`peer_token`]).
/// replaces libc::LOCAL_PEERTOKEN
#[cfg(target_os = "macos")]
pub const LOCAL_PEERTOKEN: c_int = 0x006;

/// `struct ucred` (sys/socket.h, Linux, `_GNU_SOURCE`): a Unix socket peer's process, user
/// and group.
/// replaces libc::ucred
#[cfg(target_os = "linux")]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct ucred {
    /// The process.
    pub pid: super::types::pid_t,
    /// Its user.
    pub uid: super::types::uid_t,
    /// Its group.
    pub gid: super::types::gid_t,
}

// sys/socket.h (bits/socket.h), Linux aarch64 and x86-64 alike.
#[cfg(target_os = "linux")]
const _: () = {
    assert!(size_of::<ucred>() == 12 && align_of::<ucred>() == 4);
    assert!(core::mem::offset_of!(ucred, uid) == 4);
    assert!(core::mem::offset_of!(ucred, gid) == 8);
};

/// `send`'s and `recv`'s flags: Linux's typed set.
#[cfg(target_os = "linux")]
pub use crate::linux::MsgFlags;

#[cfg(target_os = "macos")]
#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MsgFlagsDomain {}

#[cfg(target_os = "macos")]
impl crate::flags::Domain for MsgFlagsDomain {
    const NAME: &'static str = "MsgFlags";
}

#[cfg(target_os = "macos")]
/// `send`'s and `recv`'s flags (sys/socket.h, macOS).
pub type MsgFlags = crate::flags::Flags<u32, MsgFlagsDomain>;

#[cfg(target_os = "macos")]
impl MsgFlags {
    /// `MSG_PEEK`.
    pub const PEEK: Self = Self::from_bits(0x2);
    /// `MSG_WAITALL`.
    pub const WAIT_ALL: Self = Self::from_bits(0x40);
    /// `MSG_DONTWAIT`.
    pub const DONT_WAIT: Self = Self::from_bits(0x80);
    /// `MSG_NOSIGNAL`: a send to a closed peer is `EPIPE` and no `SIGPIPE`.
    pub const NO_SIGNAL: Self = Self::from_bits(0x80000);
}

// ---------------------------------------------------------------------------------------------
// Classic BPF and seccomp (Linux): the opcodes and actions a filter is written in. The
// instruction is `crate::linux::SockFilter` and the call `crate::linux::seccomp_filter`.
// ---------------------------------------------------------------------------------------------

/// `BPF_LD` (linux/bpf_common.h): the load class. A `u16`, the type of
/// `crate::linux::SockFilter::code`, where libc has `u32`.
/// replaces libc::BPF_LD
#[cfg(target_os = "linux")]
pub const BPF_LD: u16 = 0x00;
/// `BPF_JMP` (linux/bpf_common.h): the jump class.
/// replaces libc::BPF_JMP
#[cfg(target_os = "linux")]
pub const BPF_JMP: u16 = 0x05;
/// `BPF_RET` (linux/bpf_common.h): the return class.
/// replaces libc::BPF_RET
#[cfg(target_os = "linux")]
pub const BPF_RET: u16 = 0x06;
/// `BPF_W` (linux/bpf_common.h): a 32-bit word.
/// replaces libc::BPF_W
#[cfg(target_os = "linux")]
pub const BPF_W: u16 = 0x00;
/// `BPF_ABS` (linux/bpf_common.h): at an absolute offset (of `struct seccomp_data`).
/// replaces libc::BPF_ABS
#[cfg(target_os = "linux")]
pub const BPF_ABS: u16 = 0x20;
/// `BPF_JEQ` (linux/bpf_common.h): jump if equal.
/// replaces libc::BPF_JEQ
#[cfg(target_os = "linux")]
pub const BPF_JEQ: u16 = 0x10;
/// `BPF_K` (linux/bpf_common.h): the operand is the instruction's `k`.
/// replaces libc::BPF_K
#[cfg(target_os = "linux")]
pub const BPF_K: u16 = 0x00;
/// `SECCOMP_RET_ERRNO` (linux/seccomp.h): fail the call with the errno in the low 16 bits.
/// replaces libc::SECCOMP_RET_ERRNO
#[cfg(target_os = "linux")]
pub const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
/// `SECCOMP_RET_ALLOW` (linux/seccomp.h): make the call.
/// replaces libc::SECCOMP_RET_ALLOW
#[cfg(target_os = "linux")]
pub const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;

// ---------------------------------------------------------------------------------------------
// Layouts, checked at compile time.
// ---------------------------------------------------------------------------------------------

const SUN_PATH_OFFSET: usize = core::mem::offset_of!(sockaddr_un, sun_path);

// Linux, aarch64 and x86-64 alike (LP64): netinet/in.h, sys/socket.h, sys/un.h,
// bits/socket.h (glibc; musl's 64-bit layouts are the same sizes and offsets).
#[cfg(target_os = "linux")]
const _: () = {
    assert!(size_of::<in_addr>() == 4 && align_of::<in_addr>() == 4);
    assert!(size_of::<in6_addr>() == 16 && align_of::<in6_addr>() == 4);
    assert!(size_of::<sockaddr>() == 16 && align_of::<sockaddr>() == 2);
    assert!(size_of::<sockaddr_storage>() == 128 && align_of::<sockaddr_storage>() == 8);
    assert!(core::mem::offset_of!(sockaddr_storage, ss_family) == 0);
    assert!(size_of::<sockaddr_in>() == 16 && align_of::<sockaddr_in>() == 4);
    assert!(core::mem::offset_of!(sockaddr_in, sin_family) == 0);
    assert!(core::mem::offset_of!(sockaddr_in, sin_port) == 2);
    assert!(core::mem::offset_of!(sockaddr_in, sin_addr) == 4);
    assert!(size_of::<sockaddr_in6>() == 28 && align_of::<sockaddr_in6>() == 4);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_family) == 0);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_port) == 2);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_flowinfo) == 4);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_addr) == 8);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_scope_id) == 24);
    assert!(size_of::<sockaddr_un>() == 110 && align_of::<sockaddr_un>() == 2);
    assert!(SUN_PATH_OFFSET == 2);
    assert!(size_of::<in_pktinfo>() == 12 && align_of::<in_pktinfo>() == 4);
    assert!(core::mem::offset_of!(in_pktinfo, ipi_spec_dst) == 4);
    assert!(core::mem::offset_of!(in_pktinfo, ipi_addr) == 8);
    assert!(size_of::<in6_pktinfo>() == 20 && align_of::<in6_pktinfo>() == 4);
    assert!(core::mem::offset_of!(in6_pktinfo, ipi6_ifindex) == 16);
    assert!(size_of::<linger>() == 8 && align_of::<linger>() == 4);
    assert!(core::mem::offset_of!(linger, l_linger) == 4);
    assert!(size_of::<msghdr>() == 56 && align_of::<msghdr>() == 8);
    assert!(core::mem::offset_of!(msghdr, msg_namelen) == 8);
    assert!(core::mem::offset_of!(msghdr, msg_iov) == 16);
    assert!(core::mem::offset_of!(msghdr, msg_iovlen) == 24);
    assert!(core::mem::offset_of!(msghdr, msg_control) == 32);
    assert!(core::mem::offset_of!(msghdr, msg_controllen) == 40);
    assert!(core::mem::offset_of!(msghdr, msg_flags) == 48);
    assert!(size_of::<mmsghdr>() == 64 && align_of::<mmsghdr>() == 8);
    assert!(core::mem::offset_of!(mmsghdr, msg_len) == 56);
    assert!(size_of::<cmsghdr>() == 16 && align_of::<cmsghdr>() == 8);
    assert!(core::mem::offset_of!(cmsghdr, cmsg_level) == 8);
    assert!(core::mem::offset_of!(cmsghdr, cmsg_type) == 12);
    assert!(CMSG_HEADER == 16);
};

// macOS arm64: netinet/in.h, netinet6/in6.h, sys/socket.h, sys/un.h (the BSD layouts with a
// length byte before a one-byte family).
#[cfg(target_os = "macos")]
const _: () = {
    assert!(size_of::<in_addr>() == 4 && align_of::<in_addr>() == 4);
    assert!(size_of::<in6_addr>() == 16 && align_of::<in6_addr>() == 4);
    assert!(size_of::<sockaddr>() == 16 && align_of::<sockaddr>() == 1);
    assert!(size_of::<sockaddr_storage>() == 128 && align_of::<sockaddr_storage>() == 8);
    assert!(core::mem::offset_of!(sockaddr_storage, ss_len) == 0);
    assert!(core::mem::offset_of!(sockaddr_storage, ss_family) == 1);
    assert!(size_of::<sockaddr_in>() == 16 && align_of::<sockaddr_in>() == 4);
    assert!(core::mem::offset_of!(sockaddr_in, sin_family) == 1);
    assert!(core::mem::offset_of!(sockaddr_in, sin_port) == 2);
    assert!(core::mem::offset_of!(sockaddr_in, sin_addr) == 4);
    assert!(size_of::<sockaddr_in6>() == 28 && align_of::<sockaddr_in6>() == 4);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_family) == 1);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_port) == 2);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_flowinfo) == 4);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_addr) == 8);
    assert!(core::mem::offset_of!(sockaddr_in6, sin6_scope_id) == 24);
    assert!(size_of::<sockaddr_un>() == 106 && align_of::<sockaddr_un>() == 1);
    assert!(core::mem::offset_of!(sockaddr_un, sun_family) == 1);
    assert!(SUN_PATH_OFFSET == 2);
    assert!(size_of::<in_pktinfo>() == 12 && align_of::<in_pktinfo>() == 4);
    assert!(core::mem::offset_of!(in_pktinfo, ipi_spec_dst) == 4);
    assert!(core::mem::offset_of!(in_pktinfo, ipi_addr) == 8);
    assert!(size_of::<in6_pktinfo>() == 20 && align_of::<in6_pktinfo>() == 4);
    assert!(core::mem::offset_of!(in6_pktinfo, ipi6_ifindex) == 16);
    assert!(size_of::<linger>() == 8 && align_of::<linger>() == 4);
    assert!(core::mem::offset_of!(linger, l_linger) == 4);
    assert!(size_of::<msghdr>() == 48 && align_of::<msghdr>() == 8);
    assert!(core::mem::offset_of!(msghdr, msg_namelen) == 8);
    assert!(core::mem::offset_of!(msghdr, msg_iov) == 16);
    assert!(core::mem::offset_of!(msghdr, msg_iovlen) == 24);
    assert!(core::mem::offset_of!(msghdr, msg_control) == 32);
    assert!(core::mem::offset_of!(msghdr, msg_controllen) == 40);
    assert!(core::mem::offset_of!(msghdr, msg_flags) == 44);
    assert!(size_of::<cmsghdr>() == 12 && align_of::<cmsghdr>() == 4);
    assert!(core::mem::offset_of!(cmsghdr, cmsg_level) == 4);
    assert!(core::mem::offset_of!(cmsghdr, cmsg_type) == 8);
    assert!(CMSG_HEADER == 12);
};

// ---------------------------------------------------------------------------------------------
// Typed calls.
// ---------------------------------------------------------------------------------------------

/// `len` checked to fit a [`sockaddr_storage`]: [`Errno::Inval`] past it.
#[blaze::noalloc]
#[blaze::nopanic]
const fn within_storage(len: socklen_t) -> Result<socklen_t, Errno> {
    if crate::u32_to_usize(len) > size_of::<sockaddr_storage>() { Err(Errno::Inval) } else { Ok(len) }
}

/// `socket`: a new socket of `domain` (`AF_*`) and `kind` (`SOCK_*`, on Linux with
/// `SOCK_CLOEXEC` or `SOCK_NONBLOCK` or'd in), of `protocol` (0: the family's default). The
/// caller owns the descriptor and closes it. On Linux, `crate::linux::socket`: a protocol
/// other than 0 is [`Errno::ProtoNoSupport`], a family other than `AF_UNIX`, `AF_INET` and
/// `AF_INET6` [`Errno::AfNoSupport`], before any call.
/// replaces libc::socket
#[blaze::noalloc]
#[blaze::nopanic]
pub fn socket(domain: c_int, kind: c_int, protocol: c_int) -> Result<Fd, Errno> {
    #[cfg(target_os = "linux")]
    {
        use crate::linux::{Family, SockFlags, SockKind};
        /// `SOCK_TYPE_MASK` (linux/net.h).
        const TYPE_MASK: c_int = 0xf;
        if protocol != 0 {
            return Err(Errno::ProtoNoSupport);
        }
        let family = match domain {
            AF_UNIX => Family::Unix,
            AF_INET => Family::V4,
            AF_INET6 => Family::V6,
            _ => return Err(Errno::AfNoSupport),
        };
        let base = match kind & TYPE_MASK {
            SOCK_STREAM => SockKind::Stream,
            SOCK_DGRAM => SockKind::Datagram,
            5 => SockKind::SeqPacket,
            _ => return Err(Errno::Inval),
        };
        let flags = SockFlags::from_bits(u32::from_ne_bytes((kind & !TYPE_MASK).to_ne_bytes()));
        if !SockFlags::NONBLOCK.with(SockFlags::CLOSE_ON_EXEC).contains(flags) {
            return Err(Errno::Inval);
        }
        crate::linux::socket(family, base, flags).map(|owned| Fd::new(owned.into_raw()))
    }
    #[cfg(target_os = "macos")]
    {
        // SAFETY: the call takes numbers and no memory.
        said(unsafe { c::socket(domain, kind, protocol) }).map(Fd::new)
    }
}

/// `socketpair`: two connected sockets of `domain` and `kind`, of `protocol`; the caller owns
/// both and closes them. On Linux, `crate::linux::sock::socketpair`.
/// replaces libc::socketpair
#[blaze::noalloc]
#[blaze::nopanic]
pub fn socketpair(domain: c_int, kind: c_int, protocol: c_int) -> Result<[Fd; 2], Errno> {
    #[cfg(target_os = "linux")]
    {
        let [a, b] = crate::linux::sock::socketpair(domain, kind, protocol)?;
        Ok([Fd::new(a.into_raw()), Fd::new(b.into_raw())])
    }
    #[cfg(target_os = "macos")]
    {
        let mut ends: [c_int; 2] = [-1, -1];
        // SAFETY: `ends` is two live `int`s the call writes and does not keep.
        said(unsafe { c::socketpair(domain, kind, protocol, ends.as_mut_ptr()) })?;
        let [a, b] = ends;
        Ok([Fd::new(a), Fd::new(b)])
    }
}

/// The address in `at`'s first `len` bytes as Linux's typed [`crate::linux::SockAddr`]:
/// [`Errno::AfNoSupport`] for another family, [`Errno::Inval`] for a length too short for
/// its family, a flow label (the typed address has none), or a Unix path the typed address
/// refuses (empty, which an abstract name's leading NUL is).
#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
fn linux_addr(at: &sockaddr_storage, len: socklen_t) -> Result<crate::linux::SockAddr, Errno> {
    use crate::linux::SockAddr;
    let len = crate::u32_to_usize(within_storage(len)?);
    match c_int::from(at.ss_family) {
        AF_INET => {
            if len < size_of::<sockaddr_in>() {
                return Err(Errno::Inval);
            }
            // SAFETY: a `sockaddr_storage` is larger and more aligned than a `sockaddr_in`,
            // and every bit pattern of its plain integer fields is one.
            let v4 = unsafe { &*ptr::from_ref(at).cast::<sockaddr_in>() };
            Ok(SockAddr::v4(v4.sin_addr.s_addr.to_ne_bytes(), u16::from_be(v4.sin_port)))
        }
        AF_INET6 => {
            if len < size_of::<sockaddr_in6>() {
                return Err(Errno::Inval);
            }
            // SAFETY: storage has 128 initialized bytes aligned to 8. IPv6 needs
            // 28 aligned to 4 and consists entirely of integers and byte arrays.
            let v6 = unsafe { &*ptr::from_ref(at).cast::<sockaddr_in6>() };
            if v6.sin6_flowinfo != 0 {
                return Err(Errno::Inval);
            }
            Ok(SockAddr::v6(v6.sin6_addr.s6_addr, u16::from_be(v6.sin6_port), v6.sin6_scope_id))
        }
        AF_UNIX => {
            // The kernel rejects an oversized sockaddr_un even when its first
            // bytes contain a valid pathname. Do not normalize it into a bind.
            if len > size_of::<sockaddr_un>() {
                return Err(Errno::Inval);
            }
            // Linux's sun_path starts directly after ss_family, in storage's byte array.
            let given = len.saturating_sub(SUN_PATH_OFFSET);
            let mut path = [0u8; 108];
            // The path ends at its NUL or at the length given, whichever is first.
            let mut end = 0usize;
            while let (true, Some(&byte), Some(to)) = (end < given, at.pad.get(end), path.get_mut(end)) {
                if byte == 0 {
                    break;
                }
                *to = byte;
                // Below 108, so it cannot wrap; the wrapping form has no overflow check.
                end = end.wrapping_add(1);
            }
            match path.get(..end) {
                Some(path) => SockAddr::unix(path),
                None => Err(Errno::Inval),
            }
        }
        _ => Err(Errno::AfNoSupport),
    }
}

/// `bind`: the socket given the address in `at`'s first `len` bytes. [`Errno::Inval`] for a
/// `len` past a `sockaddr_storage`. On Linux, `crate::linux::bind` (see [`connect`] for what
/// it refuses).
/// replaces libc::bind
#[blaze::noalloc]
#[blaze::nopanic]
pub fn bind(socket: Fd, at: &sockaddr_storage, len: socklen_t) -> Result<(), Errno> {
    #[cfg(target_os = "linux")]
    {
        crate::linux::bind(socket, &linux_addr(at, len)?)
    }
    #[cfg(target_os = "macos")]
    {
        let len = within_storage(len)?;
        // SAFETY: `at` is a live `sockaddr_storage` of which the call reads `len` bytes, at
        // most all of it, and keeps nothing.
        said(unsafe { c::bind(socket.raw(), ptr::from_ref(at).cast(), len) }).map(|_| ())
    }
}

/// `connect`: the socket connected to the address in `at`'s first `len` bytes. On a
/// non-blocking socket [`Errno::InProgress`] says it is under way. On Linux,
/// `crate::linux::connect`: an address it has no typed form for (a family other than Unix,
/// IPv4 and IPv6, an abstract Unix name, an IPv6 flow label) is a refusal before the call.
/// replaces libc::connect
#[blaze::noalloc]
#[blaze::nopanic]
pub fn connect(socket: Fd, at: &sockaddr_storage, len: socklen_t) -> Result<(), Errno> {
    #[cfg(target_os = "linux")]
    {
        crate::linux::connect(socket, &linux_addr(at, len)?)
    }
    #[cfg(target_os = "macos")]
    {
        let len = within_storage(len)?;
        // SAFETY: the checked length fits the initialized storage borrowed until connect returns.
        said(unsafe { c::connect(socket.raw(), ptr::from_ref(at).cast(), len) }).map(|_| ())
    }
}

/// Encodes `path` into a `sockaddr_un` stored in `sockaddr_storage`. Refuses empty paths, NUL
/// bytes inside `path`, or paths that do not fit `sockaddr_un::sun_path`.
#[blaze::noalloc]
#[blaze::nopanic]
fn unix_sockaddr(path: &[u8]) -> Result<(sockaddr_storage, socklen_t), Errno> {
    if path.is_empty() {
        return Err(Errno::Inval);
    }
    let mut un = sockaddr_un::ZERO;
    if path.len() >= un.sun_path.len() {
        return Err(Errno::NameTooLong);
    }
    let mut i = 0usize;
    while let Some(&byte) = path.get(i) {
        if byte == 0 {
            return Err(Errno::Inval);
        }
        if let Some(slot) = un.sun_path.get_mut(i) {
            *slot = c_char::from_ne_bytes([byte]);
        }
        i = i.wrapping_add(1);
    }
    let Ok(family) = sa_family_t::try_from(AF_UNIX) else { return Err(Errno::AfNoSupport) };
    un.sun_family = family;
    let addr_len = SUN_PATH_OFFSET.wrapping_add(path.len()).wrapping_add(1);
    #[cfg(target_os = "macos")]
    {
        un.sun_len = match u8::try_from(addr_len) {
            Ok(len) => len,
            Err(_) => return Err(Errno::NameTooLong),
        };
    }
    let mut storage = sockaddr_storage::ZERO;
    // SAFETY: distinct locals, no padding in sockaddr_un, and the 128-byte destination
    // accepts all bit patterns. The byte copy requires alignment one.
    unsafe {
        ptr::copy_nonoverlapping(ptr::addr_of!(un).cast::<u8>(), ptr::addr_of_mut!(storage).cast::<u8>(), size_of::<sockaddr_un>());
    }
    let socklen = match socklen_t::try_from(addr_len) {
        Ok(len) => len,
        Err(_) => return Err(Errno::NameTooLong),
    };
    Ok((storage, socklen))
}

/// Opens an `AF_UNIX` `SOCK_STREAM` socket with `FD_CLOEXEC` and connects it to `path`.
///
/// Refuses empty paths, NUL bytes inside `path`, or paths that do not fit `sockaddr_un::sun_path`
/// with [`Errno::Inval`] / [`Errno::NameTooLong`] before any syscall. The returned [`super::io::OwnedFd`]
/// closes automatically on drop.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn connect_unix(path: &[u8]) -> Result<super::io::OwnedFd, Errno> {
    let (storage, socklen) = unix_sockaddr(path)?;
    #[cfg(target_os = "linux")]
    let raw = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0)?;
    #[cfg(target_os = "macos")]
    let raw = socket(AF_UNIX, SOCK_STREAM, 0)?;
    // SAFETY: `socket` just returned a newly owned open file descriptor.
    let owned = unsafe { super::io::OwnedFd::from_raw(raw.raw()) };
    #[cfg(target_os = "macos")]
    super::io::set_close_on_exec(owned.fd(), true)?;
    connect(owned.fd(), &storage, socklen)?;
    Ok(owned)
}

/// Opens a non-blocking, close-on-exec `AF_UNIX` `SOCK_STREAM` listener bound to `path`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn listen_unix(path: &[u8], backlog: c_int) -> Result<super::io::OwnedFd, Errno> {
    let (storage, socklen) = unix_sockaddr(path)?;
    // Closing a bound Unix socket does not remove its filesystem entry.
    if backlog < 0 {
        return Err(Errno::Inval);
    }
    #[cfg(target_os = "linux")]
    let raw = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0)?;
    #[cfg(target_os = "macos")]
    let raw = socket(AF_UNIX, SOCK_STREAM, 0)?;
    // SAFETY: `socket` just returned a newly owned open file descriptor.
    let owned = unsafe { super::io::OwnedFd::from_raw(raw.raw()) };
    #[cfg(target_os = "macos")]
    {
        super::io::set_close_on_exec(owned.fd(), true)?;
        super::io::set_nonblocking(owned.fd(), true)?;
    }
    bind(owned.fd(), &storage, socklen)?;
    listen(owned.fd(), backlog)?;
    Ok(owned)
}

/// Accepts one connection from a non-blocking `AF_UNIX` listener, returning a non-blocking,
/// close-on-exec [`super::io::OwnedFd`]. Returns [`Errno::Again`] when no connection is queued.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn accept_unix(listener: Fd) -> Result<super::io::OwnedFd, Errno> {
    #[cfg(target_os = "linux")]
    {
        use crate::linux::SockFlags;
        crate::linux::accept4(listener, SockFlags::NONBLOCK.with(SockFlags::CLOSE_ON_EXEC))
    }
    #[cfg(target_os = "macos")]
    {
        // SAFETY: passing null peer-address pointers tells `accept` not to fill a peer sockaddr.
        let fd = said(unsafe { c::accept(listener.raw(), ptr::null_mut(), ptr::null_mut()) })?;
        // SAFETY: `accept` just returned a newly owned open file descriptor.
        let owned = unsafe { super::io::OwnedFd::from_raw(fd) };
        super::io::set_close_on_exec(owned.fd(), true)?;
        super::io::set_nonblocking(owned.fd(), true)?;
        Ok(owned)
    }
}

/// `listen`: the socket takes connections, up to `backlog` waiting ([`SOMAXCONN`] at most).
/// [`Errno::Inval`] for a negative backlog.
/// replaces libc::listen
#[blaze::noalloc]
#[blaze::nopanic]
pub fn listen(socket: Fd, backlog: c_int) -> Result<(), Errno> {
    #[cfg(target_os = "linux")]
    {
        match u32::try_from(backlog) {
            Ok(backlog) => crate::linux::listen(socket, backlog),
            Err(_) => Err(Errno::Inval),
        }
    }
    #[cfg(target_os = "macos")]
    {
        if backlog < 0 {
            return Err(Errno::Inval);
        }
        // SAFETY: the call takes numbers and no memory.
        said(unsafe { c::listen(socket.raw(), backlog) }).map(|_| ())
    }
}

/// `getsockname`: the socket's own address and its length. On Linux,
/// `crate::linux::sock::getsockname`.
/// replaces libc::getsockname
#[blaze::noalloc]
#[blaze::nopanic]
pub fn getsockname(socket: Fd) -> Result<(sockaddr_storage, socklen_t), Errno> {
    let capacity = socklen_t::try_from(size_of::<sockaddr_storage>()).map_err(crate::overflow)?;
    #[cfg(target_os = "linux")]
    let (at, len) = crate::linux::sock::getsockname(socket)?;
    #[cfg(target_os = "macos")]
    let (at, len) = {
        let mut at = sockaddr_storage::ZERO;
        let mut len = capacity;
        // SAFETY: `at` is a live `sockaddr_storage` and `len` its size; the call writes at
        // most that many bytes and the length, and keeps nothing.
        said(unsafe { c::getsockname(socket.raw(), ptr::addr_of_mut!(at).cast(), ptr::addr_of_mut!(len)) })?;
        (at, len)
    };
    Ok((at, len.min(capacity)))
}

/// `send`: `bytes` sent on the socket: how many, which may be fewer than all. On Linux,
/// `crate::linux::sendmsg` of one part. Linux MSG_ZEROCOPY returns [`Errno::Inval`]
/// because the payload borrow ends when this call returns.
/// replaces libc::send
#[blaze::noalloc]
#[blaze::nopanic]
pub fn send(socket: Fd, bytes: &[u8], flags: MsgFlags) -> Result<usize, Errno> {
    #[cfg(target_os = "linux")]
    {
        // MSG_ZEROCOPY lets the kernel keep reading after this borrow ends.
        if flags.bits() & 0x0400_0000 != 0 {
            return Err(Errno::Inval);
        }
        crate::linux::sendmsg(socket, &[crate::linux::IoSlice::new(bytes)], flags)
    }
    #[cfg(target_os = "macos")]
    {
        let flags = c_int::from_ne_bytes(flags.bits().to_ne_bytes());
        // SAFETY: `bytes` is live for the call, which reads at most its length and keeps
        // nothing.
        counted(unsafe { c::send(socket.raw(), bytes.as_ptr().cast(), bytes.len(), flags) })
    }
}

/// `recv`: bytes received into `into`: how many, 0 once a stream's peer has closed. On
/// Linux, `crate::linux::recvmsg` into one part.
/// replaces libc::recv
#[blaze::noalloc]
#[blaze::nopanic]
pub fn recv(socket: Fd, into: &mut [u8], flags: MsgFlags) -> Result<usize, Errno> {
    #[cfg(target_os = "linux")]
    {
        crate::linux::recvmsg(socket, &mut [crate::linux::IoSliceMut::new(into)], flags)
    }
    #[cfg(target_os = "macos")]
    {
        let flags = c_int::from_ne_bytes(flags.bits().to_ne_bytes());
        // SAFETY: `into` is held exclusively for the call, which writes at most its length
        // and keeps nothing.
        counted(unsafe { c::recv(socket.raw(), into.as_mut_ptr().cast(), into.len(), flags) })
    }
}

/// Safe wrappers accept only options with an inline, byte-counted ABI. In particular,
/// Linux SO_GET_FILTER counts instructions, and SO_ATTACH_FILTER reads a nested pointer.
#[blaze::noalloc]
#[blaze::nopanic]
const fn byte_option(level: c_int, name: c_int) -> Result<(), Errno> {
    match (level, name) {
        (SOL_SOCKET, SO_REUSEADDR | SO_TYPE | SO_ERROR | SO_BROADCAST | SO_SNDBUF | SO_RCVBUF
            | SO_KEEPALIVE | SO_LINGER | SO_REUSEPORT | SO_ACCEPTCONN | SO_RCVTIMEO | SO_SNDTIMEO)
        | (IPPROTO_TCP, TCP_NODELAY | TCP_KEEPINTVL | TCP_KEEPCNT | TCP_FASTOPEN | TCP_NOTSENT_LOWAT)
        | (IPPROTO_IP, IP_TOS | IP_PKTINFO | IP_RECVTOS | IP_MULTICAST_TTL | IP_MULTICAST_LOOP | IP_ADD_MEMBERSHIP)
        | (IPPROTO_IPV6, IPV6_V6ONLY | IPV6_TCLASS | IPV6_RECVTCLASS | IPV6_PKTINFO | IPV6_RECVPKTINFO | IPV6_DONTFRAG) => Ok(()),
        #[cfg(target_os = "linux")]
        (SOL_SOCKET, SO_PEERCRED)
        | (IPPROTO_TCP, TCP_KEEPIDLE | TCP_QUICKACK | TCP_CONGESTION | TCP_FASTOPEN_CONNECT)
        | (IPPROTO_IP, IP_MTU_DISCOVER)
        | (IPPROTO_IPV6, IPV6_MTU_DISCOVER)
        | (SOL_UDP, UDP_SEGMENT | UDP_GRO) => Ok(()),
        #[cfg(target_os = "macos")]
        (SOL_SOCKET, SO_NOSIGPIPE | SO_LINGER_SEC)
        | (SOL_LOCAL, LOCAL_PEERPID | LOCAL_PEERTOKEN)
        | (IPPROTO_TCP, TCP_KEEPALIVE | TCP_ENABLE_ECN)
        | (IPPROTO_IP, IP_RECVDSTADDR | IP_DONTFRAG) => Ok(()),
        _ => Err(Errno::Inval),
    }
}

/// `setsockopt` of `len` bytes at `value`: on Linux `crate::linux::sock::setsockopt_raw`,
/// on macOS the C call.
///
/// # Safety
///
/// `value` is `len` initialized bytes and the option reads only those bytes synchronously.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: callers establish the option's read extent and lifetime.
unsafe fn set_raw(socket: Fd, level: c_int, name: c_int, value: *const u8, len: usize) -> Result<(), Errno> {
    #[cfg(target_os = "linux")]
    if len > crate::u32_to_usize(c_int::MAX.unsigned_abs()) {
        return Err(Errno::Inval);
    }
    let Ok(len) = socklen_t::try_from(len) else {
        return Err(Errno::Inval);
    };
    #[cfg(target_os = "linux")]
    {
        // SAFETY: the checked count preserves the caller's initialized, readable extent.
        unsafe { crate::linux::sock::setsockopt_raw(socket, level, name, value, len) }
    }
    #[cfg(target_os = "macos")]
    {
        // SAFETY: the caller guarantees a synchronous read of at most len initialized bytes.
        said(unsafe { c::setsockopt(socket.raw(), level, name, value.cast(), len) }).map(|_| ())
    }
}

/// `getsockopt` into `len` bytes at `into`: how many it wrote. On Linux
/// `crate::linux::sock::getsockopt_raw`, on macOS the C call.
///
/// # Safety
///
/// `into` is `len` exclusive writable bytes. The option accesses only these bytes
/// synchronously, and all bytes it reads have been initialized.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: callers establish the option's write extent, exclusivity and lifetime.
unsafe fn get_raw(socket: Fd, level: c_int, name: c_int, into: *mut u8, len: usize) -> Result<usize, Errno> {
    #[cfg(target_os = "linux")]
    if len > crate::u32_to_usize(c_int::MAX.unsigned_abs()) {
        return Err(Errno::Inval);
    }
    let Ok(mut got) = socklen_t::try_from(len) else {
        return Err(Errno::Inval);
    };
    #[cfg(target_os = "linux")]
    {
        // SAFETY: got is the checked byte count for the caller's exclusive buffer.
        got = unsafe { crate::linux::sock::getsockopt_raw(socket, level, name, into, got) }?;
    }
    #[cfg(target_os = "macos")]
    {
        // SAFETY: got is a separate writable count for the caller's exclusive output.
        // The option uses only this extent and retains neither pointer.
        said(unsafe { c::getsockopt(socket.raw(), level, name, into.cast(), ptr::addr_of_mut!(got)) })?;
    }
    let got = crate::u32_to_usize(got);
    if got > len { Err(Errno::Inval) } else { Ok(got) }
}

/// `setsockopt` of an `int` option. (On Linux the options blaze's TCP sockets set have the
/// typed `crate::linux::setsockopt`; this is the one for a level and name a table holds,
/// as blaze-core's `sockopt::knob`, on both systems.)
/// replaces libc::setsockopt
#[blaze::noalloc]
#[blaze::nopanic]
pub fn setsockopt_int(socket: Fd, level: c_int, name: c_int, value: c_int) -> Result<(), Errno> {
    setsockopt_bytes(socket, level, name, &value.to_ne_bytes())
}

/// `setsockopt` of a [`linger`] option (`SO_LINGER`, macOS's `SO_LINGER_SEC`).
/// replaces libc::setsockopt
#[blaze::noalloc]
#[blaze::nopanic]
pub fn setsockopt_linger(socket: Fd, level: c_int, name: c_int, value: linger) -> Result<(), Errno> {
    let [a, b, c, d] = value.l_onoff.to_ne_bytes();
    let [e, f, g, h] = value.l_linger.to_ne_bytes();
    setsockopt_bytes(socket, level, name, &[a, b, c, d, e, f, g, h])
}

/// `setsockopt` of an option whose value is bytes (`TCP_CONGESTION`'s name).
/// Returns [`Errno::Inval`] for options outside this module's byte-counted set.
/// replaces libc::setsockopt
#[blaze::noalloc]
#[blaze::nopanic]
pub fn setsockopt_bytes(socket: Fd, level: c_int, name: c_int, value: &[u8]) -> Result<(), Errno> {
    byte_option(level, name)?;
    // SAFETY: this inline option reads at most the initialized slice during the call.
    unsafe { set_raw(socket, level, name, value.as_ptr(), value.len()) }
}

/// `getsockopt` of an `int` option. [`Errno::Inval`] when the system wrote other than an
/// `int`'s bytes.
/// replaces libc::getsockopt
#[blaze::noalloc]
#[blaze::nopanic]
pub fn getsockopt_int(socket: Fd, level: c_int, name: c_int) -> Result<c_int, Errno> {
    let mut value = [0; size_of::<c_int>()];
    let got = getsockopt_bytes(socket, level, name, &mut value)?;
    if got != size_of::<c_int>() {
        return Err(Errno::Inval);
    }
    Ok(c_int::from_ne_bytes(value))
}

/// `getsockopt` of a [`linger`] option. [`Errno::Inval`] when the system wrote other than a
/// `struct linger`.
/// replaces libc::getsockopt
#[blaze::noalloc]
#[blaze::nopanic]
pub fn getsockopt_linger(socket: Fd, level: c_int, name: c_int) -> Result<linger, Errno> {
    let mut value = [0; size_of::<linger>()];
    let got = getsockopt_bytes(socket, level, name, &mut value)?;
    if got != size_of::<linger>() {
        return Err(Errno::Inval);
    }
    let [a, b, c, d, e, f, g, h] = value;
    Ok(linger { l_onoff: c_int::from_ne_bytes([a, b, c, d]), l_linger: c_int::from_ne_bytes([e, f, g, h]) })
}

/// `getsockopt` of an option whose value is bytes, into `into`: how many were written.
/// Returns [`Errno::Inval`] for options outside this module's byte-counted set.
/// replaces libc::getsockopt
#[blaze::noalloc]
#[blaze::nopanic]
pub fn getsockopt_bytes(socket: Fd, level: c_int, name: c_int, into: &mut [u8]) -> Result<usize, Errno> {
    byte_option(level, name)?;
    // SAFETY: this inline option receives exclusive access to the initialized slice for the call.
    unsafe { get_raw(socket, level, name, into.as_mut_ptr(), into.len()) }
}

/// `getsockopt(SOL_SOCKET, SO_ERROR)`: the socket's pending error, cleared by the read
/// (`None` when there was none). What a non-blocking `connect` ended in.
/// replaces libc::getsockopt (SO_ERROR)
#[blaze::noalloc]
#[blaze::nopanic]
pub fn pending_error(socket: Fd) -> Result<Option<Errno>, Errno> {
    match getsockopt_int(socket, SOL_SOCKET, SO_ERROR)? {
        0 => Ok(None),
        code => match u16::try_from(code) {
            Ok(code) => Ok(Some(Errno::from_raw(code))),
            Err(_) => Err(Errno::Inval),
        },
    }
}

/// Process id at connection time on a Unix socket. Linux can report zero when the
/// peer is outside the caller's PID namespace. Never use that value as a signal target.
/// replaces libc::getsockopt (LOCAL_PEERPID on macOS, SO_PEERCRED on Linux)
#[blaze::noalloc]
#[blaze::nopanic]
pub fn peer_pid(socket: Fd) -> Result<pid_t, Errno> {
    #[cfg(target_os = "linux")]
    return peer_cred(socket).map(|cred| cred.pid);
    #[cfg(target_os = "macos")]
    return getsockopt_int(socket, SOL_LOCAL, LOCAL_PEERPID).map(pid_t::from);
}

/// `setsockopt` of a value of the option's own C type (`struct timeval` for `SO_RCVTIMEO`
/// and `SO_SNDTIMEO`, ...).
/// replaces libc::setsockopt (an option of a struct type)
///
/// # Safety
///
/// `T` is the C type the option takes, `#[repr(C)]` and with no padding the system would
/// read uninitialised. The option reads at most these bytes synchronously, with
/// no indirect accesses or retained pointers.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the caller establishes the inline ABI and initialization of the representation.
pub unsafe fn setsockopt_value<T: Copy>(socket: Fd, level: c_int, name: c_int, value: &T) -> Result<(), Errno> {
    // SAFETY: the shared borrow covers the caller-certified readable representation.
    unsafe { set_raw(socket, level, name, ptr::from_ref(value).cast(), size_of::<T>()) }
}

/// `getsockopt` of a value of the option's own C type. [`Errno::Inval`] when the system
/// wrote other than a whole `T`.
/// replaces libc::getsockopt (an option of a struct type)
///
/// # Safety
///
/// `T` has the option's C layout and accepts every bit pattern, including partial
/// updates on error. The option accesses only this object synchronously, reading
/// no uninitialized padding, and takes a byte count.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the caller establishes the option's byte ABI and validity of partial writes.
pub unsafe fn getsockopt_value<T: Copy>(socket: Fd, level: c_int, name: c_int, into: &mut T) -> Result<(), Errno> {
    // SAFETY: the exclusive borrow covers the caller-certified output representation.
    let got = unsafe { get_raw(socket, level, name, ptr::from_mut(into).cast(), size_of::<T>()) }?;
    if got != size_of::<T>() {
        return Err(Errno::Inval);
    }
    Ok(())
}

/// `getsockopt(SOL_SOCKET, SO_PEERCRED)` (Linux): a connected Unix socket's peer, as it was
/// when it connected.
/// replaces libc::getsockopt (SO_PEERCRED)
#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn peer_cred(socket: Fd) -> Result<ucred, Errno> {
    let mut cred = ucred::default();
    // SAFETY: `SO_PEERCRED` gives a `struct ucred`: three plain integers, no padding.
    unsafe { getsockopt_value(socket, SOL_SOCKET, SO_PEERCRED, &mut cred) }?;
    Ok(cred)
}

/// Effective user and group of the peer on a connected Unix socket.
/// replaces libc::getpeereid on macOS and libc::getsockopt (SO_PEERCRED) on Linux
#[blaze::noalloc]
#[blaze::nopanic]
pub fn peer_ids(socket: Fd) -> Result<(super::types::uid_t, super::types::gid_t), Errno> {
    #[cfg(target_os = "linux")]
    return peer_cred(socket).map(|cred| (cred.uid, cred.gid));
    #[cfg(target_os = "macos")]
    {
        let (mut uid, mut gid) = (0, 0);
        // SAFETY: `uid` and `gid` are live and writable for the call, which keeps nothing.
        said(unsafe { c::getpeereid(socket.raw(), ptr::addr_of_mut!(uid), ptr::addr_of_mut!(gid)) })?;
        Ok((uid, gid))
    }
}

/// Returns `Ok(true)` if the connected Unix domain socket's peer has the same effective UID as
/// this process (`SO_PEERCRED` on Linux, `getpeereid` on macOS).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn peer_is_self_uid(socket: Fd) -> Result<bool, Errno> {
    let me = super::thread::geteuid();
    peer_ids(socket).map(|(uid, _)| uid == me)
}

/// `getsockopt(SOL_LOCAL, LOCAL_PEERTOKEN)` (macOS): a connected Unix socket's peer's audit
/// token (`audit_token_t`, eight `u32`s), as it was when it connected.
/// replaces libc::getsockopt (LOCAL_PEERTOKEN)
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn peer_token(socket: Fd) -> Result<[u32; 8], Errno> {
    let mut token = [0u32; 8];
    // SAFETY: `LOCAL_PEERTOKEN` gives an `audit_token_t`, `unsigned int val[8]`.
    unsafe { getsockopt_value(socket, SOL_LOCAL, LOCAL_PEERTOKEN, &mut token) }?;
    Ok(token)
}

/// `sendmsg` with the whole header: an address, parts and control messages (`SCM_RIGHTS`),
/// which Linux's typed `crate::linux::sendmsg` does not carry: the bytes sent.
/// replaces libc::sendmsg
///
/// # Safety
///
/// The name, iovec array, parts and control data are initialized, readable and stable
/// for their declared lengths during the call. With Linux MSG_ZEROCOPY, keep payloads
/// live and immutable until completion is reported.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the caller supplies the nested buffers and maintains their send lifetimes.
pub unsafe fn sendmsg(socket: Fd, message: &msghdr, flags: MsgFlags) -> Result<usize, Errno> {
    #[cfg(target_os = "linux")]
    {
        // SAFETY: the caller guarantees all input extents through completion.
        unsafe { crate::linux::sock::sendmsg_header(socket, message, flags) }
    }
    #[cfg(target_os = "macos")]
    {
        // SAFETY: Darwin reads the borrowed header and caller-backed buffers synchronously.
        counted(unsafe { c::sendmsg(socket.raw(), message, c_int::from_ne_bytes(flags.bits().to_ne_bytes())) })
    }
}

/// `recvmsg` with the whole header: the peer's address, parts and control messages, and
/// `msg_flags` (`MSG_TRUNC`, `MSG_CTRUNC`) written back: the bytes received, 0 once a
/// stream's peer has closed. MSG_TRUNC can report more bytes than were written.
/// Check returned lengths against capacities before reuse. The caller owns all received
/// SCM_RIGHTS descriptors, including those delivered alongside MSG_CTRUNC.
/// replaces libc::recvmsg
///
/// # Safety
///
/// The iovec array is initialized and readable. The name, parts and control buffers
/// are exclusively writable for their declared lengths and disjoint from each other,
/// the header and the iovec array for the duration of the call.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the caller supplies the nested array and disjoint writable output buffers.
pub unsafe fn recvmsg(socket: Fd, message: &mut msghdr, flags: MsgFlags) -> Result<usize, Errno> {
    #[cfg(target_os = "linux")]
    {
        // SAFETY: exclusive header and caller-validated output extents cover all kernel writes.
        unsafe { crate::linux::sock::recvmsg_header(socket, message, flags) }
    }
    #[cfg(target_os = "macos")]
    {
        // SAFETY: Darwin writes to the exclusive header and caller-validated disjoint buffers.
        counted(unsafe { c::recvmsg(socket.raw(), message, c_int::from_ne_bytes(flags.bits().to_ne_bytes())) })
    }
}

/// `sendmmsg` (Linux): the messages of `messages` sent, in order: how many were (at least
/// one), each one's `msg_len` set to its bytes. [`Errno::Inval`] for more than `c_uint`
/// holds. `crate::linux::sock::sendmmsg`.
/// replaces libc::sendmmsg
///
/// # Safety
///
/// Each header meets [`sendmsg`]'s requirements, including zero-copy lifetimes.
/// Its buffers are disjoint from the writable header array.
#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the caller maintains each header's readable inputs through completion.
pub unsafe fn sendmmsg(socket: Fd, messages: &mut [mmsghdr], flags: MsgFlags) -> Result<usize, Errno> {
    // SAFETY: the exclusive slice covers every length write and cannot alias the inputs.
    unsafe { crate::linux::sock::sendmmsg(socket, messages, flags) }
}

/// `recvmmsg` (Linux): datagrams received into `messages`, in order: how many, each one's
/// `msg_len` its bytes and its `msg_flags` what was found (`MSG_TRUNC`). With `timeout`,
/// the call returns after it once a first datagram came (`recvmmsg(2)`'s caveat: it is
/// checked only after each datagram). `crate::linux::sock::recvmmsg`.
/// replaces libc::recvmmsg
///
/// # Safety
///
/// Each header meets [`recvmsg`]'s requirements. Its outputs are also disjoint
/// from every other message, the header array and the optional timeout.
#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the caller supplies readable vectors and exclusive outputs across the batch.
pub unsafe fn recvmmsg(
    socket: Fd,
    messages: &mut [mmsghdr],
    flags: MsgFlags,
    timeout: Option<&mut crate::Timespec>,
) -> Result<usize, Errno> {
    // SAFETY: headers and timeout are exclusive and the caller guarantees disjoint buffers.
    unsafe { crate::linux::sock::recvmmsg(socket, messages, flags, timeout) }
}

/// The comparison with the `libc` crate's definitions: every type's size, alignment and
/// field offsets, every constant's value, the C declarations' signatures, and the typed
/// calls on real sockets. Deleted with the `libc` dev-dependency (D180).
#[cfg(test)]
mod tests {
    use core::ffi::c_int;
    use core::mem::offset_of;

    use super::{
        AF_INET, AF_INET6, AF_UNIX, CMSG_DATA, CMSG_FIRSTHDR, CMSG_HEADER, CMSG_LEN, CMSG_NXTHDR,
        CMSG_SPACE, Errno, IPPROTO_IP, IPPROTO_IPV6, IPPROTO_TCP, IPV6_DONTFRAG, IPV6_PKTINFO,
        IPV6_RECVPKTINFO, IPV6_RECVTCLASS, IPV6_TCLASS, IPV6_V6ONLY, IP_ADD_MEMBERSHIP,
        IP_MULTICAST_LOOP, IP_MULTICAST_TTL, IP_PKTINFO, IP_RECVTOS, IP_TOS, MSG_CTRUNC,
        MSG_NOSIGNAL, MSG_TRUNC, MsgFlags, SCM_RIGHTS, SHUT_RDWR, SOCK_DGRAM, SOCK_STREAM,
        SOL_SOCKET, SOMAXCONN, SO_ACCEPTCONN, SO_BROADCAST, SO_ERROR, SO_KEEPALIVE, SO_LINGER,
        SO_RCVBUF, SO_RCVTIMEO, SO_REUSEADDR, SO_REUSEPORT, SO_SNDBUF, SO_SNDTIMEO, SO_TYPE,
        TCP_FASTOPEN, TCP_KEEPCNT, TCP_KEEPINTVL, TCP_NODELAY, bind, cmsghdr, getsockname,
        getsockopt_int, in6_addr, in6_pktinfo, in_addr, in_pktinfo, ip_mreq, linger, listen_unix,
        msghdr, peer_ids, peer_is_self_uid, peer_pid, pending_error, ptr, recv, sa_family_t,
        send, setsockopt_int, size_of, sockaddr,
        sockaddr_in, sockaddr_in6, sockaddr_storage, sockaddr_un, socket, socketpair, socklen_t,
    };
    #[cfg(target_os = "linux")]
    use super::{
        BPF_ABS, BPF_JEQ, BPF_JMP, BPF_K, BPF_LD, BPF_RET, BPF_W, Fd, IPV6_MTU_DISCOVER,
        IPV6_PMTUDISC_PROBE, IP_MTU_DISCOVER, IP_PMTUDISC_DO, IP_PMTUDISC_DONT,
        IP_PMTUDISC_INTERFACE, IP_PMTUDISC_OMIT, IP_PMTUDISC_PROBE, IP_PMTUDISC_WANT,
        MSG_CMSG_CLOEXEC, SECCOMP_RET_ALLOW, SECCOMP_RET_ERRNO, SOCK_CLOEXEC, SOCK_NONBLOCK,
        SOL_UDP, SO_PEERCRED, TCP_CONGESTION, TCP_FASTOPEN_CONNECT, TCP_KEEPIDLE,
        TCP_NOTSENT_LOWAT, TCP_QUICKACK, UDP_GRO, UDP_SEGMENT, c_uint, linux_addr, mmsghdr,
        peer_cred, recvmmsg, recvmsg, sendmmsg, sendmsg, setsockopt_bytes, ucred, unix_sockaddr,
    };
    #[cfg(target_os = "macos")]
    use super::{
        IP_DONTFRAG, IP_RECVDSTADDR, LOCAL_PEERPID, LOCAL_PEERTOKEN, SOL_LOCAL, SO_LINGER_SEC,
        SO_NOSIGPIPE, TCP_KEEPALIVE, c, peer_token,
    };
    use crate::test_support::ok;
    use super::super::io::OwnedFd;
    use crate::posix::{abi_number, same_shape};

    fn test_pair(kind: c_int) -> [OwnedFd; 2] {
        let [a, b] = ok(socketpair(AF_UNIX, kind, 0));
        // SAFETY: socketpair transferred two distinct open descriptors to this test.
        unsafe { [OwnedFd::from_raw(a.raw()), OwnedFd::from_raw(b.raw())] }
    }

    #[test]
    fn invalid_backlog_is_rejected_before_binding_the_path() {
        // "." already exists, so an attempted bind would fail with an address error.
        assert!(matches!(listen_unix(b".", -1), Err(Errno::Inval)));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn unix_address_length_must_fit_its_family() {
        let (storage, _) = ok(unix_sockaddr(b"socket"));
        let full = ok(socklen_t::try_from(size_of::<sockaddr_un>()));
        assert!(linux_addr(&storage, full).is_ok());
        assert!(matches!(linux_addr(&storage, full + 1), Err(Errno::Inval)));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn safe_sockets_reject_non_byte_options_and_retained_buffers() {
        let invalid = Fd::new(-1);
        // Linux SO_GET_FILTER and SO_ATTACH_FILTER share number 26.
        assert_eq!(getsockopt_int(invalid, SOL_SOCKET, 26), Err(Errno::Inval));
        assert_eq!(setsockopt_bytes(invalid, SOL_SOCKET, 26, &[0; 16]), Err(Errno::Inval));
        assert_eq!(send(invalid, &[0], MsgFlags::from_bits(0x0400_0000)), Err(Errno::Inval));
    }

    #[test]
    fn layouts_are_libc_s() {
        same_shape::<in_addr, libc::in_addr>();
        assert_eq!(offset_of!(in_addr, s_addr), offset_of!(libc::in_addr, s_addr), "in_addr.s_addr");
        same_shape::<in6_addr, libc::in6_addr>();
        assert_eq!(offset_of!(in6_addr, s6_addr), offset_of!(libc::in6_addr, s6_addr), "in6_addr.s6_addr");
        same_shape::<sockaddr, libc::sockaddr>();
        assert_eq!(offset_of!(sockaddr, sa_family), offset_of!(libc::sockaddr, sa_family), "sockaddr.sa_family");
        assert_eq!(offset_of!(sockaddr, sa_data), offset_of!(libc::sockaddr, sa_data), "sockaddr.sa_data");
        same_shape::<sockaddr_storage, libc::sockaddr_storage>();
        assert_eq!(
            offset_of!(sockaddr_storage, ss_family),
            offset_of!(libc::sockaddr_storage, ss_family),
            "sockaddr_storage.ss_family",
        );
        same_shape::<sockaddr_in, libc::sockaddr_in>();
        assert_eq!(offset_of!(sockaddr_in, sin_family), offset_of!(libc::sockaddr_in, sin_family), "sockaddr_in.sin_family");
        assert_eq!(offset_of!(sockaddr_in, sin_port), offset_of!(libc::sockaddr_in, sin_port), "sockaddr_in.sin_port");
        assert_eq!(offset_of!(sockaddr_in, sin_addr), offset_of!(libc::sockaddr_in, sin_addr), "sockaddr_in.sin_addr");
        assert_eq!(offset_of!(sockaddr_in, sin_zero), offset_of!(libc::sockaddr_in, sin_zero), "sockaddr_in.sin_zero");
        same_shape::<sockaddr_in6, libc::sockaddr_in6>();
        assert_eq!(
            offset_of!(sockaddr_in6, sin6_family),
            offset_of!(libc::sockaddr_in6, sin6_family),
            "sockaddr_in6.sin6_family",
        );
        assert_eq!(offset_of!(sockaddr_in6, sin6_port), offset_of!(libc::sockaddr_in6, sin6_port), "sockaddr_in6.sin6_port");
        assert_eq!(
            offset_of!(sockaddr_in6, sin6_flowinfo),
            offset_of!(libc::sockaddr_in6, sin6_flowinfo),
            "sockaddr_in6.sin6_flowinfo",
        );
        assert_eq!(offset_of!(sockaddr_in6, sin6_addr), offset_of!(libc::sockaddr_in6, sin6_addr), "sockaddr_in6.sin6_addr");
        assert_eq!(
            offset_of!(sockaddr_in6, sin6_scope_id),
            offset_of!(libc::sockaddr_in6, sin6_scope_id),
            "sockaddr_in6.sin6_scope_id",
        );
        same_shape::<sockaddr_un, libc::sockaddr_un>();
        assert_eq!(offset_of!(sockaddr_un, sun_family), offset_of!(libc::sockaddr_un, sun_family), "sockaddr_un.sun_family");
        assert_eq!(offset_of!(sockaddr_un, sun_path), offset_of!(libc::sockaddr_un, sun_path), "sockaddr_un.sun_path");
        same_shape::<in_pktinfo, libc::in_pktinfo>();
        assert_eq!(offset_of!(in_pktinfo, ipi_ifindex), offset_of!(libc::in_pktinfo, ipi_ifindex), "in_pktinfo.ipi_ifindex");
        assert_eq!(
            offset_of!(in_pktinfo, ipi_spec_dst),
            offset_of!(libc::in_pktinfo, ipi_spec_dst),
            "in_pktinfo.ipi_spec_dst",
        );
        assert_eq!(offset_of!(in_pktinfo, ipi_addr), offset_of!(libc::in_pktinfo, ipi_addr), "in_pktinfo.ipi_addr");
        same_shape::<in6_pktinfo, libc::in6_pktinfo>();
        assert_eq!(offset_of!(in6_pktinfo, ipi6_addr), offset_of!(libc::in6_pktinfo, ipi6_addr), "in6_pktinfo.ipi6_addr");
        assert_eq!(
            offset_of!(in6_pktinfo, ipi6_ifindex),
            offset_of!(libc::in6_pktinfo, ipi6_ifindex),
            "in6_pktinfo.ipi6_ifindex",
        );
        same_shape::<linger, libc::linger>();
        assert_eq!(offset_of!(linger, l_onoff), offset_of!(libc::linger, l_onoff), "linger.l_onoff");
        assert_eq!(offset_of!(linger, l_linger), offset_of!(libc::linger, l_linger), "linger.l_linger");
        same_shape::<ip_mreq, libc::ip_mreq>();
        assert_eq!(offset_of!(ip_mreq, imr_multiaddr), offset_of!(libc::ip_mreq, imr_multiaddr), "ip_mreq.imr_multiaddr");
        assert_eq!(offset_of!(ip_mreq, imr_interface), offset_of!(libc::ip_mreq, imr_interface), "ip_mreq.imr_interface");
        same_shape::<msghdr, libc::msghdr>();
        assert_eq!(offset_of!(msghdr, msg_name), offset_of!(libc::msghdr, msg_name), "msghdr.msg_name");
        assert_eq!(offset_of!(msghdr, msg_namelen), offset_of!(libc::msghdr, msg_namelen), "msghdr.msg_namelen");
        assert_eq!(offset_of!(msghdr, msg_iov), offset_of!(libc::msghdr, msg_iov), "msghdr.msg_iov");
        assert_eq!(offset_of!(msghdr, msg_iovlen), offset_of!(libc::msghdr, msg_iovlen), "msghdr.msg_iovlen");
        assert_eq!(offset_of!(msghdr, msg_control), offset_of!(libc::msghdr, msg_control), "msghdr.msg_control");
        assert_eq!(offset_of!(msghdr, msg_controllen), offset_of!(libc::msghdr, msg_controllen), "msghdr.msg_controllen");
        assert_eq!(offset_of!(msghdr, msg_flags), offset_of!(libc::msghdr, msg_flags), "msghdr.msg_flags");
        same_shape::<cmsghdr, libc::cmsghdr>();
        assert_eq!(offset_of!(cmsghdr, cmsg_len), offset_of!(libc::cmsghdr, cmsg_len), "cmsghdr.cmsg_len");
        assert_eq!(offset_of!(cmsghdr, cmsg_level), offset_of!(libc::cmsghdr, cmsg_level), "cmsghdr.cmsg_level");
        assert_eq!(offset_of!(cmsghdr, cmsg_type), offset_of!(libc::cmsghdr, cmsg_type), "cmsghdr.cmsg_type");
        #[cfg(target_os = "linux")]
        {
            same_shape::<mmsghdr, libc::mmsghdr>();
            assert_eq!(offset_of!(mmsghdr, msg_hdr), offset_of!(libc::mmsghdr, msg_hdr), "mmsghdr.msg_hdr");
            assert_eq!(offset_of!(mmsghdr, msg_len), offset_of!(libc::mmsghdr, msg_len), "mmsghdr.msg_len");
        }
        #[cfg(target_os = "linux")]
        {
            same_shape::<ucred, libc::ucred>();
            assert_eq!(offset_of!(ucred, pid), offset_of!(libc::ucred, pid), "ucred.pid");
            assert_eq!(offset_of!(ucred, uid), offset_of!(libc::ucred, uid), "ucred.uid");
            assert_eq!(offset_of!(ucred, gid), offset_of!(libc::ucred, gid), "ucred.gid");
        }
        #[cfg(target_os = "macos")]
        {
            same_shape::<sockaddr, libc::sockaddr>();
            assert_eq!(offset_of!(sockaddr, sa_len), offset_of!(libc::sockaddr, sa_len), "sockaddr.sa_len");
            same_shape::<sockaddr_storage, libc::sockaddr_storage>();
            assert_eq!(
                offset_of!(sockaddr_storage, ss_len),
                offset_of!(libc::sockaddr_storage, ss_len),
                "sockaddr_storage.ss_len",
            );
            same_shape::<sockaddr_in, libc::sockaddr_in>();
            assert_eq!(offset_of!(sockaddr_in, sin_len), offset_of!(libc::sockaddr_in, sin_len), "sockaddr_in.sin_len");
            same_shape::<sockaddr_in6, libc::sockaddr_in6>();
            assert_eq!(
                offset_of!(sockaddr_in6, sin6_len),
                offset_of!(libc::sockaddr_in6, sin6_len),
                "sockaddr_in6.sin6_len",
            );
            same_shape::<sockaddr_un, libc::sockaddr_un>();
            assert_eq!(offset_of!(sockaddr_un, sun_len), offset_of!(libc::sockaddr_un, sun_len), "sockaddr_un.sun_len");
        }
    }

    #[test]
    fn constants_are_libc_s() {
        assert_eq!(i64::from(AF_UNIX), abi_number(libc::AF_UNIX), "AF_UNIX");
        assert_eq!(i64::from(AF_INET), abi_number(libc::AF_INET), "AF_INET");
        assert_eq!(i64::from(AF_INET6), abi_number(libc::AF_INET6), "AF_INET6");
        assert_eq!(i64::from(SOCK_STREAM), abi_number(libc::SOCK_STREAM), "SOCK_STREAM");
        assert_eq!(i64::from(SOCK_DGRAM), abi_number(libc::SOCK_DGRAM), "SOCK_DGRAM");
        assert_eq!(i64::from(SOMAXCONN), abi_number(libc::SOMAXCONN), "SOMAXCONN");
        assert_eq!(i64::from(SHUT_RDWR), abi_number(libc::SHUT_RDWR), "SHUT_RDWR");
        assert_eq!(i64::from(IPPROTO_IP), abi_number(libc::IPPROTO_IP), "IPPROTO_IP");
        assert_eq!(i64::from(IPPROTO_TCP), abi_number(libc::IPPROTO_TCP), "IPPROTO_TCP");
        assert_eq!(i64::from(IPPROTO_IPV6), abi_number(libc::IPPROTO_IPV6), "IPPROTO_IPV6");
        assert_eq!(i64::from(SOL_SOCKET), abi_number(libc::SOL_SOCKET), "SOL_SOCKET");
        assert_eq!(i64::from(SO_REUSEADDR), abi_number(libc::SO_REUSEADDR), "SO_REUSEADDR");
        assert_eq!(i64::from(SO_TYPE), abi_number(libc::SO_TYPE), "SO_TYPE");
        assert_eq!(i64::from(SO_ERROR), abi_number(libc::SO_ERROR), "SO_ERROR");
        assert_eq!(i64::from(SO_BROADCAST), abi_number(libc::SO_BROADCAST), "SO_BROADCAST");
        assert_eq!(i64::from(SO_SNDBUF), abi_number(libc::SO_SNDBUF), "SO_SNDBUF");
        assert_eq!(i64::from(SO_RCVBUF), abi_number(libc::SO_RCVBUF), "SO_RCVBUF");
        assert_eq!(i64::from(SO_KEEPALIVE), abi_number(libc::SO_KEEPALIVE), "SO_KEEPALIVE");
        assert_eq!(i64::from(SO_LINGER), abi_number(libc::SO_LINGER), "SO_LINGER");
        assert_eq!(i64::from(SO_REUSEPORT), abi_number(libc::SO_REUSEPORT), "SO_REUSEPORT");
        assert_eq!(i64::from(SO_ACCEPTCONN), abi_number(libc::SO_ACCEPTCONN), "SO_ACCEPTCONN");
        assert_eq!(i64::from(TCP_NODELAY), abi_number(libc::TCP_NODELAY), "TCP_NODELAY");
        assert_eq!(i64::from(TCP_KEEPINTVL), abi_number(libc::TCP_KEEPINTVL), "TCP_KEEPINTVL");
        assert_eq!(i64::from(TCP_KEEPCNT), abi_number(libc::TCP_KEEPCNT), "TCP_KEEPCNT");
        assert_eq!(i64::from(TCP_FASTOPEN), abi_number(libc::TCP_FASTOPEN), "TCP_FASTOPEN");
        assert_eq!(i64::from(IP_TOS), abi_number(libc::IP_TOS), "IP_TOS");
        assert_eq!(i64::from(IP_PKTINFO), abi_number(libc::IP_PKTINFO), "IP_PKTINFO");
        assert_eq!(i64::from(IP_RECVTOS), abi_number(libc::IP_RECVTOS), "IP_RECVTOS");
        assert_eq!(i64::from(IP_MULTICAST_TTL), abi_number(libc::IP_MULTICAST_TTL), "IP_MULTICAST_TTL");
        assert_eq!(i64::from(IP_MULTICAST_LOOP), abi_number(libc::IP_MULTICAST_LOOP), "IP_MULTICAST_LOOP");
        assert_eq!(i64::from(IP_ADD_MEMBERSHIP), abi_number(libc::IP_ADD_MEMBERSHIP), "IP_ADD_MEMBERSHIP");
        assert_eq!(i64::from(IPV6_TCLASS), abi_number(libc::IPV6_TCLASS), "IPV6_TCLASS");
        assert_eq!(i64::from(IPV6_RECVTCLASS), abi_number(libc::IPV6_RECVTCLASS), "IPV6_RECVTCLASS");
        assert_eq!(i64::from(IPV6_PKTINFO), abi_number(libc::IPV6_PKTINFO), "IPV6_PKTINFO");
        assert_eq!(i64::from(IPV6_RECVPKTINFO), abi_number(libc::IPV6_RECVPKTINFO), "IPV6_RECVPKTINFO");
        assert_eq!(i64::from(IPV6_DONTFRAG), abi_number(libc::IPV6_DONTFRAG), "IPV6_DONTFRAG");
        assert_eq!(i64::from(MSG_TRUNC), abi_number(libc::MSG_TRUNC), "MSG_TRUNC");
        assert_eq!(i64::from(MSG_NOSIGNAL), abi_number(libc::MSG_NOSIGNAL), "MSG_NOSIGNAL");
        assert_eq!(i64::from(MSG_CTRUNC), abi_number(libc::MSG_CTRUNC), "MSG_CTRUNC");
        assert_eq!(i64::from(SCM_RIGHTS), abi_number(libc::SCM_RIGHTS), "SCM_RIGHTS");
        assert_eq!(i64::from(SO_RCVTIMEO), abi_number(libc::SO_RCVTIMEO), "SO_RCVTIMEO");
        assert_eq!(i64::from(SO_SNDTIMEO), abi_number(libc::SO_SNDTIMEO), "SO_SNDTIMEO");
        // Lane D2's rows.
        assert_eq!(i64::from(IPV6_V6ONLY), abi_number(libc::IPV6_V6ONLY), "IPV6_V6ONLY");
        #[cfg(target_os = "linux")]
        {
            assert_eq!(i64::from(SOCK_NONBLOCK), abi_number(libc::SOCK_NONBLOCK), "SOCK_NONBLOCK");
            assert_eq!(i32::from_ne_bytes(crate::linux::SockFlags::NONBLOCK.bits().to_ne_bytes()), libc::SOCK_NONBLOCK);
        }
        #[cfg(target_os = "linux")]
        {
            assert_eq!(i64::from(MSG_CMSG_CLOEXEC), abi_number(libc::MSG_CMSG_CLOEXEC), "MSG_CMSG_CLOEXEC");
            assert_eq!(i64::from(SO_PEERCRED), abi_number(libc::SO_PEERCRED), "SO_PEERCRED");
            assert_eq!(i32::from_ne_bytes(MsgFlags::CMSG_CLOSE_ON_EXEC.bits().to_ne_bytes()), libc::MSG_CMSG_CLOEXEC);
        }
        #[cfg(target_os = "macos")]
        assert_eq!(i64::from(LOCAL_PEERTOKEN), abi_number(libc::LOCAL_PEERTOKEN), "LOCAL_PEERTOKEN");
        #[cfg(target_os = "linux")]
        {
            assert_eq!(i64::from(SOCK_CLOEXEC), abi_number(libc::SOCK_CLOEXEC), "SOCK_CLOEXEC");
            assert_eq!(i64::from(SOL_UDP), abi_number(libc::SOL_UDP), "SOL_UDP");
            assert_eq!(i64::from(TCP_KEEPIDLE), abi_number(libc::TCP_KEEPIDLE), "TCP_KEEPIDLE");
            assert_eq!(i64::from(TCP_QUICKACK), abi_number(libc::TCP_QUICKACK), "TCP_QUICKACK");
            assert_eq!(i64::from(TCP_CONGESTION), abi_number(libc::TCP_CONGESTION), "TCP_CONGESTION");
            assert_eq!(i64::from(TCP_NOTSENT_LOWAT), abi_number(libc::TCP_NOTSENT_LOWAT), "TCP_NOTSENT_LOWAT");
            assert_eq!(i64::from(TCP_FASTOPEN_CONNECT), abi_number(libc::TCP_FASTOPEN_CONNECT), "TCP_FASTOPEN_CONNECT");
            assert_eq!(i64::from(IP_MTU_DISCOVER), abi_number(libc::IP_MTU_DISCOVER), "IP_MTU_DISCOVER");
            assert_eq!(i64::from(IP_PMTUDISC_DONT), abi_number(libc::IP_PMTUDISC_DONT), "IP_PMTUDISC_DONT");
            assert_eq!(i64::from(IP_PMTUDISC_WANT), abi_number(libc::IP_PMTUDISC_WANT), "IP_PMTUDISC_WANT");
            assert_eq!(i64::from(IP_PMTUDISC_DO), abi_number(libc::IP_PMTUDISC_DO), "IP_PMTUDISC_DO");
            assert_eq!(i64::from(IP_PMTUDISC_PROBE), abi_number(libc::IP_PMTUDISC_PROBE), "IP_PMTUDISC_PROBE");
            assert_eq!(i64::from(IP_PMTUDISC_INTERFACE), abi_number(libc::IP_PMTUDISC_INTERFACE), "IP_PMTUDISC_INTERFACE");
            assert_eq!(i64::from(IP_PMTUDISC_OMIT), abi_number(libc::IP_PMTUDISC_OMIT), "IP_PMTUDISC_OMIT");
            assert_eq!(i64::from(IPV6_MTU_DISCOVER), abi_number(libc::IPV6_MTU_DISCOVER), "IPV6_MTU_DISCOVER");
            assert_eq!(i64::from(IPV6_PMTUDISC_PROBE), abi_number(libc::IPV6_PMTUDISC_PROBE), "IPV6_PMTUDISC_PROBE");
            assert_eq!(i64::from(UDP_SEGMENT), abi_number(libc::UDP_SEGMENT), "UDP_SEGMENT");
            assert_eq!(i64::from(UDP_GRO), abi_number(libc::UDP_GRO), "UDP_GRO");
            assert_eq!(i64::from(BPF_LD), abi_number(libc::BPF_LD), "BPF_LD");
            assert_eq!(i64::from(BPF_JMP), abi_number(libc::BPF_JMP), "BPF_JMP");
            assert_eq!(i64::from(BPF_RET), abi_number(libc::BPF_RET), "BPF_RET");
            assert_eq!(i64::from(BPF_W), abi_number(libc::BPF_W), "BPF_W");
            assert_eq!(i64::from(BPF_ABS), abi_number(libc::BPF_ABS), "BPF_ABS");
            assert_eq!(i64::from(BPF_JEQ), abi_number(libc::BPF_JEQ), "BPF_JEQ");
            assert_eq!(i64::from(BPF_K), abi_number(libc::BPF_K), "BPF_K");
            assert_eq!(i64::from(SECCOMP_RET_ERRNO), abi_number(libc::SECCOMP_RET_ERRNO), "SECCOMP_RET_ERRNO");
            assert_eq!(i64::from(SECCOMP_RET_ALLOW), abi_number(libc::SECCOMP_RET_ALLOW), "SECCOMP_RET_ALLOW");
        }
        #[cfg(target_os = "macos")]
        {
            assert_eq!(i64::from(SOL_LOCAL), abi_number(libc::SOL_LOCAL), "SOL_LOCAL");
            assert_eq!(i64::from(LOCAL_PEERPID), abi_number(libc::LOCAL_PEERPID), "LOCAL_PEERPID");
            assert_eq!(i64::from(SO_NOSIGPIPE), abi_number(libc::SO_NOSIGPIPE), "SO_NOSIGPIPE");
            assert_eq!(i64::from(SO_LINGER_SEC), abi_number(libc::SO_LINGER_SEC), "SO_LINGER_SEC");
            assert_eq!(i64::from(TCP_KEEPALIVE), abi_number(libc::TCP_KEEPALIVE), "TCP_KEEPALIVE");
            assert_eq!(i64::from(IP_RECVDSTADDR), abi_number(libc::IP_RECVDSTADDR), "IP_RECVDSTADDR");
            assert_eq!(i64::from(IP_DONTFRAG), abi_number(libc::IP_DONTFRAG), "IP_DONTFRAG");
        }
        // The typed flags are the constants' bits.
        assert_eq!(i32::from_ne_bytes(MsgFlags::NO_SIGNAL.bits().to_ne_bytes()), libc::MSG_NOSIGNAL);
        assert_eq!(i32::from_ne_bytes(MsgFlags::DONT_WAIT.bits().to_ne_bytes()), libc::MSG_DONTWAIT);
        assert_eq!(i32::from_ne_bytes(MsgFlags::PEEK.bits().to_ne_bytes()), libc::MSG_PEEK);
        assert_eq!(i32::from_ne_bytes(MsgFlags::WAIT_ALL.bits().to_ne_bytes()), libc::MSG_WAITALL);
    }

    /// macOS's C declarations (the module `c` exists on macOS only; Linux declares none).
    #[cfg(target_os = "macos")]
    #[test]
    fn declarations_have_libc_s_signatures() {
        let _: unsafe extern "C" fn(c_int, c_int, c_int, *mut c_int) -> c_int = c::socketpair;
        let _: unsafe extern "C" fn(c_int, c_int, c_int, *mut c_int) -> c_int = libc::socketpair;
        let _: unsafe extern "C" fn(c_int, *mut sockaddr, *mut socklen_t) -> c_int = c::getsockname;
        let _: unsafe extern "C" fn(c_int, *mut libc::sockaddr, *mut libc::socklen_t) -> c_int = libc::getsockname;
        let _: unsafe extern "C" fn(c_int, c_int, c_int, *mut core::ffi::c_void, *mut socklen_t) -> c_int =
            c::getsockopt;
        let _: unsafe extern "C" fn(c_int, c_int, c_int, *const core::ffi::c_void, socklen_t) -> c_int =
            c::setsockopt;
        let _: unsafe extern "C" fn(c_int, c_int, c_int) -> c_int = c::socket;
        let _: unsafe extern "C" fn(c_int, c_int, c_int) -> c_int = libc::socket;
        let _: unsafe extern "C" fn(c_int, c_int) -> c_int = c::listen;
        let _: unsafe extern "C" fn(c_int, c_int) -> c_int = libc::listen;
        let _: unsafe extern "C" fn(c_int, *const sockaddr, socklen_t) -> c_int = c::bind;
        let _: unsafe extern "C" fn(c_int, *const sockaddr, socklen_t) -> c_int = c::connect;
        let _: unsafe extern "C" fn(c_int, *const msghdr, c_int) -> isize = c::sendmsg;
        let _: unsafe extern "C" fn(c_int, *mut msghdr, c_int) -> isize = c::recvmsg;
    }

    /// Linux: two datagrams sent by one `sendmmsg` on a Unix datagram pair arrive by one
    /// `recvmmsg`, each with its length, and a descriptor sent by a whole-header `sendmsg`
    /// (`SCM_RIGHTS`) arrives by `recvmsg`; the kernel's calls, checked by libc's `fstat` of
    /// what arrived.
    #[cfg(target_os = "linux")]
    #[test]
    fn the_message_calls_round_trip() {
        use super::super::io::IoSliceMut;
        let pair = test_pair(SOCK_DGRAM | SOCK_CLOEXEC);
        let (a, b) = (pair[0].fd(), pair[1].fd());
        let (mut one, mut two) = (*b"one", *b"second");
        let mut parts = [IoSliceMut::new(&mut one), IoSliceMut::new(&mut two)];
        let mut out = [mmsghdr::ZERO; 2];
        for (message, part) in out.iter_mut().zip(parts.iter_mut()) {
            message.msg_hdr.msg_iov = ptr::from_mut(part).cast();
            message.msg_hdr.msg_iovlen = 1;
        }
        // SAFETY: each header names one live part for the call.
        assert_eq!(unsafe { sendmmsg(a, &mut out, MsgFlags::NONE) }, Ok(2));
        let (mut room_one, mut room_two) = ([0u8; 16], [0u8; 16]);
        let mut rooms = [IoSliceMut::new(&mut room_one), IoSliceMut::new(&mut room_two)];
        let mut into = [mmsghdr::ZERO; 2];
        for (message, room) in into.iter_mut().zip(rooms.iter_mut()) {
            message.msg_hdr.msg_iov = ptr::from_mut(room).cast();
            message.msg_hdr.msg_iovlen = 1;
        }
        // SAFETY: each header names one live room held for the call.
        assert_eq!(unsafe { recvmmsg(b, &mut into, MsgFlags::NONE, None) }, Ok(2));
        assert_eq!((into[0].msg_len, into[1].msg_len), (3, 6));
        assert_eq!((&room_one[..3], &room_two[..6]), (&b"one"[..], &b"second"[..]));

        // A descriptor (`a` itself) passed by `SCM_RIGHTS`.
        #[repr(C, align(8))]
        struct Control([u8; 64]);
        let mut control = Control([0; 64]);
        let mut byte = [7u8];
        let mut part = IoSliceMut::new(&mut byte);
        let mut message = msghdr::ZERO;
        message.msg_iov = ptr::from_mut(&mut part).cast();
        message.msg_iovlen = 1;
        message.msg_control = control.0.as_mut_ptr().cast();
        let int_size = ok(c_uint::try_from(size_of::<c_int>()));
        message.msg_controllen = crate::u32_to_usize(CMSG_SPACE(int_size));
        let header = CMSG_FIRSTHDR(&message);
        assert!(!header.is_null());
        // SAFETY: control is 8-aligned and CMSG_SPACE covers the header and its int.
        unsafe {
            (*header).cmsg_len = crate::u32_to_usize(CMSG_LEN(int_size));
            (*header).cmsg_level = SOL_SOCKET;
            (*header).cmsg_type = SCM_RIGHTS;
            CMSG_DATA(header).cast::<c_int>().write_unaligned(a.raw());
        }
        // SAFETY: the part and the control buffer are live for the call.
        assert_eq!(unsafe { sendmsg(a, &message, MsgFlags::NONE) }, Ok(1));
        let mut got_control = Control([0; 64]);
        let mut got_byte = [0u8];
        let mut got_part = IoSliceMut::new(&mut got_byte);
        let mut got = msghdr::ZERO;
        got.msg_iov = ptr::from_mut(&mut got_part).cast();
        got.msg_iovlen = 1;
        got.msg_control = got_control.0.as_mut_ptr().cast();
        got.msg_controllen = got_control.0.len();
        // SAFETY: the part and the control buffer are live and held for the call.
        assert_eq!(unsafe { recvmsg(b, &mut got, MsgFlags::CMSG_CLOSE_ON_EXEC) }, Ok(1));
        assert_eq!(got_byte, [7]);
        let header = CMSG_FIRSTHDR(&got);
        assert!(!header.is_null());
        assert_eq!(got.msg_flags & MSG_CTRUNC, 0);
        let expected = crate::u32_to_usize(CMSG_LEN(int_size));
        assert!(got.msg_controllen >= expected && got.msg_controllen <= got_control.0.len());
        // SAFETY: the 8-aligned initialized buffer covers the header and one int.
        // A complete SCM_RIGHTS payload transfers a fresh descriptor to this test.
        let passed = unsafe {
            assert_eq!(((*header).cmsg_level, (*header).cmsg_type), (SOL_SOCKET, SCM_RIGHTS));
            assert_eq!((*header).cmsg_len, expected);
            OwnedFd::from_raw(CMSG_DATA(header).cast::<c_int>().read_unaligned())
        };
        // SAFETY: an all-zero `stat` is one; `fstat` writes it for each descriptor.
        let (mut ours, mut theirs): (libc::stat, libc::stat) = unsafe { (core::mem::zeroed(), core::mem::zeroed()) };
        // SAFETY: both are open descriptors of this test and `stat`s live for the calls.
        unsafe {
            assert_eq!(libc::fstat(a.raw(), &mut ours), 0);
            assert_eq!(libc::fstat(passed.fd().raw(), &mut theirs), 0);
        }
        assert_eq!((ours.st_dev, ours.st_ino), (theirs.st_dev, theirs.st_ino), "the same socket arrived");
    }

    /// `CMSG_LEN` and `CMSG_SPACE` are libc's for every small length, and a walk of a buffer
    /// of three messages finds the headers libc's walk finds.
    #[test]
    fn cmsg_functions_are_libc_s() {
        for len in 0..64 {
            // SAFETY: libc's forms are `unsafe` only by declaration: arithmetic.
            let (libc_len, libc_space) = unsafe { (libc::CMSG_LEN(len), libc::CMSG_SPACE(len)) };
            assert_eq!(CMSG_LEN(len), libc_len, "CMSG_LEN({len})");
            assert_eq!(CMSG_SPACE(len), libc_space, "CMSG_SPACE({len})");
        }
        #[repr(C, align(8))]
        struct Buffer([u8; 256]);
        let mut buffer = Buffer([0; 256]);
        let data_lens = [4u32, 20, 1];
        let used: u32 = data_lens.iter().map(|&len| CMSG_SPACE(len)).sum();
        let mut ours = msghdr::ZERO;
        ours.msg_control = buffer.0.as_mut_ptr().cast();
        ours.msg_controllen = ok(used.try_into());
        // SAFETY: the buffer is 8-aligned and zeroed. Each step preserves target
        // alignment and the three CMSG_SPACE slots fit within 256 bytes.
        unsafe {
            let mut at = CMSG_FIRSTHDR(&ours);
            for &len in &data_lens {
                assert!(!at.is_null());
                (*at).cmsg_len = ok(CMSG_LEN(len).try_into());
                (*at).cmsg_level = IPPROTO_IP;
                (*at).cmsg_type = IP_TOS;
                at = CMSG_NXTHDR(&ours, at);
            }
            assert!(at.is_null(), "a fourth header past the buffer's used length");
        }
        // SAFETY: an all-zero `msghdr` is one; its control is set to the same buffer.
        let mut theirs: libc::msghdr = unsafe { core::mem::zeroed() };
        theirs.msg_control = ours.msg_control;
        theirs.msg_controllen = ok(used.try_into());
        // SAFETY: both walks share one pointer to the aligned, initialized headers above.
        unsafe {
            let (mut a, mut b) = (CMSG_FIRSTHDR(&ours), libc::CMSG_FIRSTHDR(&theirs));
            while !b.is_null() {
                assert_eq!(a.addr(), b.addr());
                assert_eq!(CMSG_DATA(a).addr(), libc::CMSG_DATA(b.cast()).addr());
                a = CMSG_NXTHDR(&ours, a);
                b = libc::CMSG_NXTHDR(&theirs, b);
            }
            assert!(a.is_null());
        }
    }

    #[test]
    fn cmsg_walk_handles_unaligned_control_and_rejects_overrun() {
        #[repr(align(8))]
        struct Buffer([u8; 65]);
        let mut buffer = Buffer([0; 65]);
        let mut message = msghdr::ZERO;
        message.msg_control = buffer.0[1..].as_mut_ptr().cast();
        message.msg_controllen = ok((2 * CMSG_HEADER).try_into());
        let first = CMSG_FIRSTHDR(&message);
        let second = first.wrapping_add(1);
        // SAFETY: two contiguous headers fit in the initialized bytes at offset one.
        unsafe {
            (&raw mut (*first).cmsg_len).write_unaligned(ok(CMSG_HEADER.try_into()));
            assert_eq!(CMSG_NXTHDR(&message, first), second);
            assert!(CMSG_NXTHDR(&message, second).is_null());
            (&raw mut (*second).cmsg_len).write_unaligned(ok(CMSG_HEADER.try_into()));
            assert_eq!(CMSG_NXTHDR(&message, first), second);
            (&raw mut (*second).cmsg_len).write_unaligned(ok((CMSG_HEADER + 1).try_into()));
            assert!(CMSG_NXTHDR(&message, first).is_null());
            message.msg_controllen = ok((2 * CMSG_HEADER + 1).try_into());
            assert_eq!(CMSG_NXTHDR(&message, first), second, "final payload without padding");
            (&raw mut (*first).cmsg_len).write_unaligned(!0);
            assert!(CMSG_NXTHDR(&message, first).is_null());
        }
    }

    /// A pair of stream sockets: its kind reads back, bytes sent arrive, and an `int`
    /// option set reads back.
    #[test]
    fn a_socket_pair_round_trips() {
        let pair = test_pair(SOCK_STREAM);
        let (a, b) = (pair[0].fd(), pair[1].fd());
        assert_eq!(getsockopt_int(a, SOL_SOCKET, SO_TYPE), Ok(SOCK_STREAM));
        assert_eq!(pending_error(a), Ok(None));
        assert_eq!(send(a, b"hello", MsgFlags::NO_SIGNAL), Ok(5));
        let mut into = [0u8; 8];
        assert_eq!(recv(b, &mut into, MsgFlags::NONE), Ok(5));
        assert_eq!(&into[..5], b"hello");
        ok(setsockopt_int(a, SOL_SOCKET, SO_SNDBUF, 65536));
        assert!(ok(getsockopt_int(a, SOL_SOCKET, SO_SNDBUF)) >= 65536);
        assert_eq!(peer_pid(b), Ok(i32::from_ne_bytes(std::process::id().to_ne_bytes())));
        // SAFETY: `geteuid` and `getegid` have no preconditions.
        assert_eq!(peer_ids(b), Ok(unsafe { (libc::geteuid(), libc::getegid()) }));
        assert_eq!(peer_is_self_uid(b), Ok(true));
        #[cfg(target_os = "macos")]
        assert!(peer_token(b).is_ok());
        #[cfg(target_os = "linux")]
        assert_eq!(peer_cred(b).map(|cred| u32::from_ne_bytes(cred.pid.to_ne_bytes())), Ok(std::process::id()));
    }

    /// A datagram socket bound to the loopback's port 0 reads back an address of its family
    /// on the loopback, with the port the system chose.
    #[test]
    fn a_bound_socket_names_its_address() {
        let socket = ok(socket(AF_INET, SOCK_DGRAM, 0));
        // SAFETY: socket returned a new open descriptor with no other owner.
        let _owner = unsafe { OwnedFd::from_raw(socket.raw()) };
        let mut at = sockaddr_storage::ZERO;
        {
            // SAFETY: exclusive initialized storage covers the aligned IPv4 prefix.
            // Both structs accept all byte patterns and have no implicit padding.
            let v4 = unsafe { &mut *ptr::from_mut(&mut at).cast::<sockaddr_in>() };
            #[cfg(target_os = "macos")]
            {
                v4.sin_len = ok(u8::try_from(size_of::<sockaddr_in>()));
            }
            v4.sin_family = ok(sa_family_t::try_from(AF_INET));
            v4.sin_addr = in_addr { s_addr: u32::from_ne_bytes([127, 0, 0, 1]) };
        }
        ok(bind(socket, &at, ok(socklen_t::try_from(size_of::<sockaddr_in>()))));
        let (named, len) = ok(getsockname(socket));
        assert_eq!(crate::u32_to_usize(len), size_of::<sockaddr_in>());
        assert_eq!(c_int::from(named.ss_family), AF_INET);
        // SAFETY: initialized storage covers the 16-byte, 4-aligned integer prefix.
        let v4 = unsafe { &*ptr::from_ref(&named).cast::<sockaddr_in>() };
        assert_eq!(v4.sin_addr.s_addr.to_ne_bytes(), [127, 0, 0, 1]);
        assert_ne!(v4.sin_port, 0);
        assert_eq!(bind(socket, &at, 129), Err(Errno::Inval), "a length past the storage");
    }
}
