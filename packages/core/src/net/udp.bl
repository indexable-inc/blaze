//! UDP's system calls for the host's datagram effects ([`crate::Effect::Bind`],
//! [`crate::Effect::SendTo`], [`crate::Effect::RecvFrom`]): a socket's options, and a batch
//! sent or received in one call.
//!
//! - Linux: `sendmmsg` of one message per run, a run of several datagrams cut by the kernel
//!   (`UDP_SEGMENT`); `recvmmsg` into the batch's slots, a slot filled by a coalesced run where
//!   the socket asked for `UDP_GRO`.
//! - macOS: `sendmsg_x` and `recvmsg_x`, which send or receive many datagrams in one call as
//!   `sendmmsg` and `recvmmsg` do. They are private (xnu's `bsd/sys/socket_private.h`, in
//!   libSystem since macOS 10.11 and what Network.framework's own UDP path is built on); the
//!   public calls move one datagram each, so a QUIC flight of 64 datagrams would be 64 calls.
//!   Their symbols are looked up by a test (`the_private_batch_calls_are_there`) so a system
//!   that drops them fails the gate, not a build. A run of several datagrams is sent as its
//!   datagrams, one message each, as macOS has no segmentation offload.
//!
//! Why unsafe: the message headers, their control messages and the addresses they point at
//! are the kernel's ABI, filled and read through raw pointers into buffers this module owns
//! for the length of the one call; a receive's bytes land in the batch's spare capacity and
//! are counted as initialized only up to what the kernel said it wrote.

#[cfg(target_os = "macos")]
use core::ffi::c_void;
use core::ffi::{c_int, c_uint};
use blaze_own::LenIdx as _;
use blaze_sys::{
    Fd,
    posix::{
        io::{IoSlice, IoSliceMut},
        net,
        types::{sa_family_t, socklen_t},
    },
};
use std::{
    io,
    mem::MaybeUninit,
    net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6, UdpSocket},
    os::fd::{AsRawFd as _, RawFd},
    ptr,
};

use crate::dgram::{BATCH_MOST, Batch, Ecn, Head, Options, Slots};

/// The bytes each message's control messages may take: a traffic class, a source address
/// (an `in6_pktinfo`, 20 bytes) and a segment size, each with its header, with room to spare.
/// Every message's own, zeroed per call.
const CONTROL: usize = 128;

#[repr(C, align(8))]
#[derive(Clone, Copy)]
struct Control([u8; CONTROL]);

impl Control {
    const ZERO: Control = Control([0; CONTROL]);
}

/// The messages one call sends or receives: [`BATCH_MOST`], as a batch's runs are.
const MESSAGES: usize = BATCH_MOST;

/// `at`, bound, nonblocking and close-on-exec, with each of `options` set. An option the
/// system refuses fails the bind, naming it.
pub(crate) fn bind(at: SocketAddr, options: Options) -> Result<UdpSocket, (&'static str, io::Error)> {
    // Made close-on-exec, its tuning set before the bind (reuse must be).
    let socket = crate::sockopt::bind_udp(at, &options)?;
    socket.set_nonblocking(true).map_err(|error| ("O_NONBLOCK", error))?;
    let fd = socket.as_raw_fd();
    let v6 = at.is_ipv6();
    if options.ecn {
        match v6 {
            false => set(fd, net::IPPROTO_IP, net::IP_RECVTOS, 1, "IP_RECVTOS")?,
            true => set(fd, net::IPPROTO_IPV6, net::IPV6_RECVTCLASS, 1, "IPV6_RECVTCLASS")?,
        }
    }
    if options.local_address {
        match v6 {
            #[cfg(target_os = "linux")]
            false => set(fd, net::IPPROTO_IP, net::IP_PKTINFO, 1, "IP_PKTINFO")?,
            #[cfg(target_os = "macos")]
            false => set(fd, net::IPPROTO_IP, net::IP_RECVDSTADDR, 1, "IP_RECVDSTADDR")?,
            true => set(fd, net::IPPROTO_IPV6, net::IPV6_RECVPKTINFO, 1, "IPV6_RECVPKTINFO")?,
        }
    }
    if options.dont_fragment {
        #[cfg(target_os = "linux")]
        match v6 {
            false => set(
                fd,
                net::IPPROTO_IP,
                net::IP_MTU_DISCOVER,
                net::IP_PMTUDISC_PROBE,
                "IP_MTU_DISCOVER",
            )?,
            true => set(
                fd,
                net::IPPROTO_IPV6,
                net::IPV6_MTU_DISCOVER,
                net::IPV6_PMTUDISC_PROBE,
                "IPV6_MTU_DISCOVER",
            )?,
        }
        #[cfg(target_os = "macos")]
        match v6 {
            false => set(fd, net::IPPROTO_IP, net::IP_DONTFRAG, 1, "IP_DONTFRAG")?,
            true => set(fd, net::IPPROTO_IPV6, net::IPV6_DONTFRAG, 1, "IPV6_DONTFRAG")?,
        }
    }
    // macOS has no receive offload: `coalesce` permits runs, and none come.
    #[cfg(target_os = "linux")]
    if options.coalesce {
        set(fd, net::SOL_UDP, net::UDP_GRO, 1, "UDP_GRO")?;
    }
    Ok(socket)
}

fn set(
    fd: RawFd,
    level: c_int,
    name: c_int,
    value: c_int,
    what: &'static str,
) -> Result<(), (&'static str, io::Error)> {
    net::setsockopt_int(Fd::new(fd), level, name, value)
        .map_err(|error| (what, io::Error::from_raw_os_error(i32::from(error.raw()))))
}

/// How far a send of a batch has got: the next datagram to send is at byte `offset` of run
/// `run`, which starts at byte `byte` of the batch's bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct At {
    pub(crate) run: usize,
    pub(crate) byte: usize,
    pub(crate) offset: usize,
}

impl At {
    pub(crate) fn done(&self, batch: &Batch) -> bool {
        self.run >= batch.heads.len()
    }
}

/// `peer` written as the system names it, for a socket of the family `v6` says: a v4 peer of a
/// v6 socket is its v4-mapped address.
fn write_addr(peer: SocketAddr, v6: bool, storage: &mut net::sockaddr_storage) -> io::Result<socklen_t> {
    let peer = match (peer, v6) {
        (SocketAddr::V4(it), true) => {
            SocketAddr::V6(SocketAddrV6::new(it.ip().to_ipv6_mapped(), it.port(), 0, 0))
        }
        (SocketAddr::V4(it), false) => SocketAddr::V4(it),
        (SocketAddr::V6(it), _) => SocketAddr::V6(it),
    };
    *storage = net::sockaddr_storage::ZERO;
    let len = match peer {
        SocketAddr::V4(address) => {
            // SAFETY: `sockaddr_storage` is large and aligned enough for any address.
            let in4 = unsafe { &mut *(&raw mut *storage).cast::<net::sockaddr_in>() };
            in4.sin_family = sa_family_t::try_from(net::AF_INET).map_err(io::Error::other)?;
            in4.sin_port = address.port().to_be();
            in4.sin_addr = net::in_addr { s_addr: u32::from_ne_bytes(address.ip().octets()) };
            size_of::<net::sockaddr_in>()
        }
        SocketAddr::V6(address) => {
            // SAFETY: as above.
            let in6 = unsafe { &mut *(&raw mut *storage).cast::<net::sockaddr_in6>() };
            in6.sin6_family = sa_family_t::try_from(net::AF_INET6).map_err(io::Error::other)?;
            in6.sin6_port = address.port().to_be();
            in6.sin6_flowinfo = address.flowinfo();
            in6.sin6_addr = net::in6_addr { s6_addr: address.ip().octets() };
            in6.sin6_scope_id = address.scope_id();
            size_of::<net::sockaddr_in6>()
        }
    };
    super::set_len(storage, len)
}

/// The address the system wrote, a v4-mapped one said as v4; `None` for a family that is
/// neither.
fn read_addr(storage: &net::sockaddr_storage) -> Option<SocketAddr> {
    match c_int::from(storage.ss_family) {
        net::AF_INET => {
            // SAFETY: the family says it is a `sockaddr_in`.
            let in4 = unsafe { &*(&raw const *storage).cast::<net::sockaddr_in>() };
            let ip = Ipv4Addr::from(in4.sin_addr.s_addr.to_ne_bytes());
            Some(SocketAddr::V4(SocketAddrV4::new(ip, u16::from_be(in4.sin_port))))
        }
        net::AF_INET6 => {
            // SAFETY: the family says it is a `sockaddr_in6`.
            let in6 = unsafe { &*(&raw const *storage).cast::<net::sockaddr_in6>() };
            let ip = Ipv6Addr::from(in6.sin6_addr.s6_addr);
            let port = u16::from_be(in6.sin6_port);
            Some(match ip.to_ipv4_mapped() {
                Some(v4) => SocketAddr::V4(SocketAddrV4::new(v4, port)),
                None => SocketAddr::V6(SocketAddrV6::new(
                    ip,
                    port,
                    in6.sin6_flowinfo,
                    in6.sin6_scope_id,
                )),
            })
        }
        _ => None,
    }
}

/// One control message to send.
enum Cmsg {
    Int { level: c_int, kind: c_int, value: c_int },
    #[cfg(target_os = "linux")]
    U16 { level: c_int, kind: c_int, value: u16 },
    #[cfg(target_os = "linux")]
    Pktinfo4(net::in_pktinfo),
    Pktinfo6(net::in6_pktinfo),
}

impl Cmsg {
    fn raw(&self) -> (c_int, c_int, *const u8, usize) {
        match self {
            Cmsg::Int { level, kind, value } => {
                (*level, *kind, (&raw const *value).cast(), size_of::<c_int>())
            }
            #[cfg(target_os = "linux")]
            Cmsg::U16 { level, kind, value } => {
                (*level, *kind, (&raw const *value).cast(), size_of::<u16>())
            }
            #[cfg(target_os = "linux")]
            Cmsg::Pktinfo4(info) => (
                net::IPPROTO_IP,
                net::IP_PKTINFO,
                (&raw const *info).cast(),
                size_of::<net::in_pktinfo>(),
            ),
            Cmsg::Pktinfo6(info) => (
                net::IPPROTO_IPV6,
                net::IPV6_PKTINFO,
                (&raw const *info).cast(),
                size_of::<net::in6_pktinfo>(),
            ),
        }
    }
}

/// The control messages a run's head asks for, at most three: its codepoint where it has
/// one, its source address where it names one, and (Linux) its segment size where it is cut.
fn cmsgs(head: &Head, peer_v4: bool, out: &mut [Option<Cmsg>; 3]) -> io::Result<()> {
    *out = [None, None, None];
    let [ecn, local, _segment] = out;
    if head.ecn != Ecn::NotEct {
        let value = c_int::from(head.ecn.bits());
        *ecn = Some(match peer_v4 {
            true => Cmsg::Int { level: net::IPPROTO_IP, kind: net::IP_TOS, value },
            false => Cmsg::Int { level: net::IPPROTO_IPV6, kind: net::IPV6_TCLASS, value },
        });
    }
    match head.local {
        #[cfg(target_os = "linux")]
        Some(IpAddr::V4(ip)) => {
            let mut info = net::in_pktinfo::ZERO;
            info.ipi_spec_dst = net::in_addr { s_addr: u32::from_ne_bytes(ip.octets()) };
            *local = Some(Cmsg::Pktinfo4(info));
        }
        // macOS sends from a v4 address by `IP_SENDSRCADDR`, which a socket bound at one
        // address does not need: the asker names its source only on a socket bound at the
        // unspecified address, refused on macOS by `send` before it gets here.
        #[cfg(not(target_os = "linux"))]
        Some(IpAddr::V4(_)) => {}
        Some(IpAddr::V6(ip)) => {
            let mut info = net::in6_pktinfo::ZERO;
            info.ipi6_addr = net::in6_addr { s6_addr: ip.octets() };
            *local = Some(Cmsg::Pktinfo6(info));
        }
        None => {}
    }
    #[cfg(target_os = "linux")]
    if head.segment < head.len {
        let value = u16::try_from(head.segment)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "UDP segment exceeds u16"))?;
        *_segment = Some(Cmsg::U16 { level: net::SOL_UDP, kind: net::UDP_SEGMENT, value });
    }
    Ok(())
}

/// `msg`'s control messages written into `control`: none leaves it without.
fn encode(msg: &mut net::msghdr, control: &mut Control, items: &[Option<Cmsg>; 3]) -> io::Result<()> {
    if items.iter().all(Option::is_none) {
        msg.msg_control = ptr::null_mut();
        msg.msg_controllen = 0;
        return Ok(());
    }
    *control = Control::ZERO;
    msg.msg_control = control.0.as_mut_ptr().cast();
    msg.msg_controllen = CONTROL.try_into().map_err(io::Error::other)?;
    let mut used = 0usize;
    // SAFETY: `msg` points at `control`, zeroed and `CONTROL` long, for the length of this
    // function; each header is written only where `CMSG_FIRSTHDR` or `CMSG_NXTHDR` said it
    // fits, and its data, at most an `in6_pktinfo`, fits its `CMSG_SPACE` within `CONTROL`.
    unsafe {
        let mut cmsg = net::CMSG_FIRSTHDR(msg);
        for item in items.iter().flatten() {
            let (level, kind, data, len) = item.raw();
            let count = c_uint::try_from(len).map_err(io::Error::other)?;
            let space = net::CMSG_SPACE(count).to_usize();
            if cmsg.is_null() || space > CONTROL - used {
                return Err(io::Error::other("UDP control messages exceed their buffer"));
            }
            (*cmsg).cmsg_level = level;
            (*cmsg).cmsg_type = kind;
            (*cmsg).cmsg_len = net::CMSG_LEN(count).try_into().map_err(io::Error::other)?;
            ptr::copy_nonoverlapping(data, net::CMSG_DATA(cmsg), len);
            used += space;
            cmsg = net::CMSG_NXTHDR(msg, cmsg);
        }
    }
    msg.msg_controllen = used.try_into().map_err(io::Error::other)?;
    Ok(())
}

/// What a received message's control messages said: its codepoint, the address it arrived at,
/// and (Linux) its run's segment size.
#[derive(Default)]
struct Said {
    ecn: Option<Ecn>,
    local: Option<IpAddr>,
    segment: Option<u32>,
}

/// Returns the complete payload bytes of `cmsg`, rejecting any control message truncated by
/// `msg.msg_controllen` (e.g. `MSG_CTRUNC`) or carrying a `cmsg_len` shorter than a header, so
/// truncated control messages can never trigger out-of-bounds reads or be misparsed as shorter
/// integer types.
///
/// # Safety
///
/// `msg.msg_control` is valid for `msg.msg_controllen` readable bytes, and `cmsg` points to a
/// `cmsghdr` inside that buffer.
unsafe fn cmsg_payload<'a>(msg: &'a net::msghdr, cmsg: *const net::cmsghdr) -> Option<&'a [u8]> {
    let ctrl_start = msg.msg_control.addr();
    let ctrl_end = ctrl_start.checked_add(msg.msg_controllen.to_usize())?;
    let data = net::CMSG_DATA(cmsg);
    let data_addr = data.addr();
    if data_addr < ctrl_start || data_addr > ctrl_end {
        return None;
    }
    let header_len = net::CMSG_LEN(0).to_usize();
    // SAFETY: caller guarantees `cmsg` is a valid `cmsghdr` inside `msg`'s control buffer.
    let cmsg_len = unsafe { (*cmsg).cmsg_len }.to_usize();
    let declared_len = cmsg_len.checked_sub(header_len)?;
    let avail = ctrl_end - data_addr;
    if declared_len > avail {
        return None;
    }
    // SAFETY: `data..data + declared_len` lies strictly inside `msg.msg_control..ctrl_end`.
    Some(unsafe { core::slice::from_raw_parts(data, declared_len) })
}

const C_INT_LEN: usize = size_of::<c_int>();

fn decode_byte_or_int(payload: &[u8]) -> Option<u8> {
    if payload.len() == 1 {
        payload.first().copied()
    } else {
        decode_int_as_u8(payload)
    }
}

fn decode_int(payload: &[u8]) -> Option<c_int> {
    let Ok(bytes) = payload.get(..C_INT_LEN)?.try_into() else { return None };
    Some(c_int::from_ne_bytes(bytes))
}

fn decode_int_as_u8(payload: &[u8]) -> Option<u8> {
    match u8::try_from(decode_int(payload)?) {
        Ok(byte) => Some(byte),
        Err(_) => None,
    }
}

fn decode(msg: &net::msghdr) -> Said {
    let mut said = Said::default();
    if msg.msg_control.is_null() || msg.msg_controllen.to_usize() < size_of::<net::cmsghdr>() {
        return said;
    }
    // SAFETY: the kernel wrote `msg_controllen` bytes of control messages into the buffer
    // `msg_control` points at, which this module owns; each header is read where
    // `CMSG_FIRSTHDR` or `CMSG_NXTHDR` found it within them, and every payload access goes
    // through `cmsg_payload` rejecting truncated messages before decoding.
    unsafe {
        let mut cmsg = net::CMSG_FIRSTHDR(msg);
        while !cmsg.is_null() {
            let (level, kind) = ((*cmsg).cmsg_level, (*cmsg).cmsg_type);
            if let Some(payload) = cmsg_payload(msg, cmsg) {
                match (level, kind) {
                    (net::IPPROTO_IP, net::IP_TOS) => {
                        if let Some(tos) = decode_byte_or_int(payload) {
                            said.ecn = Some(Ecn::of_tos(tos));
                        }
                    }
                    #[cfg(target_os = "macos")]
                    (net::IPPROTO_IP, net::IP_RECVTOS) => {
                        if let Some(tos) = decode_byte_or_int(payload) {
                            said.ecn = Some(Ecn::of_tos(tos));
                        }
                    }
                    (net::IPPROTO_IPV6, net::IPV6_TCLASS) => {
                        if let Some(tos) = decode_int_as_u8(payload) {
                            said.ecn = Some(Ecn::of_tos(tos));
                        }
                    }
                    #[cfg(target_os = "linux")]
                    (net::IPPROTO_IP, net::IP_PKTINFO) => {
                        if payload.len() >= size_of::<net::in_pktinfo>() {
                            let info = ptr::read_unaligned(payload.as_ptr().cast::<net::in_pktinfo>());
                            said.local = Some(IpAddr::V4(Ipv4Addr::from(info.ipi_addr.s_addr.to_ne_bytes())));
                        }
                    }
                    #[cfg(target_os = "macos")]
                    (net::IPPROTO_IP, net::IP_RECVDSTADDR) => {
                        if payload.len() >= size_of::<net::in_addr>() {
                            let addr = ptr::read_unaligned(payload.as_ptr().cast::<net::in_addr>());
                            said.local = Some(IpAddr::V4(Ipv4Addr::from(addr.s_addr.to_ne_bytes())));
                        }
                    }
                    (net::IPPROTO_IPV6, net::IPV6_PKTINFO) => {
                        if payload.len() >= size_of::<net::in6_pktinfo>() {
                            let info = ptr::read_unaligned(payload.as_ptr().cast::<net::in6_pktinfo>());
                            let ip = Ipv6Addr::from(info.ipi6_addr.s6_addr);
                            said.local = Some(match ip.to_ipv4_mapped() {
                                Some(v4) => IpAddr::V4(v4),
                                None => IpAddr::V6(ip),
                            });
                        }
                    }
                    #[cfg(target_os = "linux")]
                    (net::SOL_UDP, net::UDP_GRO) => {
                        if let Some(size) = decode_int(payload) {
                            said.segment = u32::try_from(size).ok();
                        }
                    }
                    _ => {}
                }
            }
            cmsg = net::CMSG_NXTHDR(msg, cmsg);
        }
    }
    said
}

/// The messages of one call: their headers, addresses and control messages. The call also
/// owns one iovec per header. All are on the stack and unmoved while the kernel uses them.
struct Messages {
    msgs: [net::msghdr; MESSAGES],
    names: [net::sockaddr_storage; MESSAGES],
    controls: [Control; MESSAGES],
    /// Where each message's datagrams end: the [`At`] after it.
    after: [At; MESSAGES],
    /// Of a receive: each message's length and flags, as the kernel said them.
    got: [(usize, c_int); MESSAGES],
    len: usize,
}

impl Messages {
    fn new() -> Messages {
        Messages {
            msgs: [net::msghdr::ZERO; MESSAGES],
            names: [net::sockaddr_storage::ZERO; MESSAGES],
            controls: [Control::ZERO; MESSAGES],
            after: [At::default(); MESSAGES],
            got: [(0, 0); MESSAGES],
            len: 0,
        }
    }

    /// The messages of `batch` from `at`, at most [`MESSAGES`]: one per run where `whole`
    /// (the kernel cuts it), else one per datagram.
    fn fill<'a>(
        &mut self,
        batch: &'a Batch,
        mut at: At,
        v6: bool,
        whole: bool,
        iovs: &mut [IoSlice<'a>; MESSAGES],
    ) -> io::Result<()> {
        self.len = 0;
        let invalid = || io::Error::new(io::ErrorKind::InvalidInput, "invalid UDP run or cursor");
        let mut items = [None, None, None];
        let slots = self.msgs.iter_mut().zip(&mut self.names).zip(&mut self.controls)
            .zip(iovs).zip(&mut self.after);
        for ((((msg, name), control), iov), after) in slots {
            if at.done(batch) {
                break;
            }
            let head = batch.heads.get(at.run).ok_or_else(invalid)?;
            let run_len = head.len.to_usize();
            let end = at.byte.checked_add(run_len).ok_or_else(invalid)?;
            let run = batch.bytes.get(at.byte..end).ok_or_else(invalid)?;
            let bytes = if whole {
                if at.offset != 0 {
                    return Err(invalid());
                }
                run
            } else {
                let rest = run.get(at.offset..).ok_or_else(invalid)?;
                rest.get(..rest.len().min(head.segment.to_usize())).ok_or_else(invalid)?
            };
            if bytes.is_empty() {
                return Err(invalid());
            }
            let namelen = write_addr(head.peer, v6, name)?;
            *iov = IoSlice::new(bytes);
            let mut one = *head;
            if !whole {
                one.len = u32::try_from(bytes.len()).map_err(|_| invalid())?;
                one.segment = one.len;
            }
            cmsgs(&one, head.peer.is_ipv4(), &mut items)?;
            *msg = net::msghdr::ZERO;
            msg.msg_name = (&raw mut *name).cast();
            msg.msg_namelen = namelen;
            // IoSlice is a C iovec. A send only reads the payload it borrows.
            msg.msg_iov = (&raw mut *iov).cast();
            msg.msg_iovlen = 1;
            encode(msg, control, &items)?;
            at.offset += bytes.len();
            if at.offset == run_len {
                at = At { run: at.run + 1, byte: end, offset: 0 };
            }
            *after = at;
            self.len += 1;
        }
        Ok(())
    }
}

/// One call's send of `batch` from `at` on `socket`: how far it got, at least one message
/// further; an error the system said for the first message (`WouldBlock` where the socket has
/// no room yet). `v6` is the socket's family.
pub(crate) fn send(socket: &UdpSocket, v6: bool, batch: &Batch, at: At) -> io::Result<At> {
    // On the stack (some 25 KiB): a host thread's or the driver's, either far larger.
    let mut messages = Messages::new();
    send_into(socket, v6, batch, at, &mut messages)
}

#[cfg(target_os = "linux")]
fn send_into(
    socket: &UdpSocket,
    v6: bool,
    batch: &Batch,
    at: At,
    messages: &mut Messages,
) -> io::Result<At> {
    let mut iovs = [IoSlice::new(&[]); MESSAGES];
    messages.fill(batch, at, v6, true, &mut iovs)?;
    let mut mmsgs = [net::mmsghdr::ZERO; MESSAGES];
    for (to, from) in mmsgs.iter_mut().zip(messages.msgs.iter().take(messages.len)) {
        // A copy of a header whose pointers point into `messages`.
        to.msg_hdr = *from;
    }
    loop {
        // SAFETY: each header points at live iovecs, batch bytes, addresses and control
        // buffers for its full length. All remain unmoved across the call.
        let sent = unsafe {
            blaze_sys::linux::sock::sendmmsg(
                Fd::new(socket.as_raw_fd()),
                mmsgs.get_mut(..messages.len).ok_or_else(|| io::Error::other("invalid UDP send count"))?,
                net::MsgFlags::NONE,
            )
        };
        let error = match sent {
            Ok(0) => return Err(io::Error::new(io::ErrorKind::WriteZero, "sendmmsg sent 0 datagrams")),
            Ok(n) if n <= messages.len => return messages.after
                .get(n - 1).copied()
                .ok_or_else(|| io::Error::other("missing UDP send cursor")),
            Ok(_) => return Err(io::Error::new(io::ErrorKind::InvalidData, "sendmmsg exceeded message count")),
            Err(error) => io::Error::from_raw_os_error(i32::from(error.raw())),
        };
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
}

/// xnu's `struct msghdr_x` (`bsd/sys/socket_private.h`): a `msghdr` and the bytes moved.
#[cfg(target_os = "macos")]
#[repr(C)]
#[derive(Clone, Copy)]
struct MsghdrX {
    msg_name: *mut c_void,
    msg_namelen: socklen_t,
    msg_iov: *mut blaze_sys::posix::io::IoSliceMut<'static>,
    msg_iovlen: c_int,
    msg_control: *mut c_void,
    msg_controllen: socklen_t,
    msg_flags: c_int,
    msg_datalen: usize,
}

// Private to libSystem (rule macos-private-apis): many datagrams in one call, where the public
// `sendmsg` and `recvmsg` move one. Declared in xnu's `bsd/sys/socket_private.h`; the symbols
// are checked by `tests::the_private_batch_calls_are_there`.
#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn sendmsg_x(s: c_int, msgp: *const MsghdrX, cnt: c_uint, flags: c_int) -> isize;
    fn recvmsg_x(s: c_int, msgp: *mut MsghdrX, cnt: c_uint, flags: c_int) -> isize;
}

#[cfg(target_os = "macos")]
fn to_x(msg: &net::msghdr) -> MsghdrX {
    MsghdrX {
        msg_name: msg.msg_name,
        msg_namelen: msg.msg_namelen,
        msg_iov: msg.msg_iov,
        msg_iovlen: msg.msg_iovlen,
        msg_control: msg.msg_control,
        msg_controllen: msg.msg_controllen,
        msg_flags: 0,
        msg_datalen: 0,
    }
}

#[cfg(target_os = "macos")]
fn send_into(
    socket: &UdpSocket,
    v6: bool,
    batch: &Batch,
    at: At,
    messages: &mut Messages,
) -> io::Result<At> {
    if !v6 && batch.heads.iter().skip(at.run).any(|it| matches!(it.local, Some(IpAddr::V4(_)))) {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "a v4 source address named per datagram: macOS's IP_SENDSRCADDR is not built",
        ));
    }
    let mut iovs = [IoSlice::new(&[]); MESSAGES];
    messages.fill(batch, at, v6, false, &mut iovs)?;
    let mut xs = [MsghdrX {
        msg_name: ptr::null_mut(),
        msg_namelen: 0,
        msg_iov: ptr::null_mut(),
        msg_iovlen: 0,
        msg_control: ptr::null_mut(),
        msg_controllen: 0,
        msg_flags: 0,
        msg_datalen: 0,
    }; MESSAGES];
    let count = c_uint::try_from(messages.len).map_err(io::Error::other)?;
    for (to, from) in xs.iter_mut().zip(messages.msgs.iter().take(messages.len)) {
        *to = to_x(from);
    }
    loop {
        // SAFETY: as Linux's `sendmmsg` above: `messages.len` headers into `messages` and the
        // batch, alive and unmoved across the call.
        let sent = unsafe { sendmsg_x(socket.as_raw_fd(), xs.as_ptr(), count, 0) };
        match sent {
            n if n > 0 => {
                let n = usize::try_from(n).map_err(io::Error::other)?;
                if n > messages.len {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "sendmsg_x exceeded message count"));
                }
                return messages.after.get(n - 1).copied()
                    .ok_or_else(|| io::Error::other("missing UDP send cursor"));
            }
            0 => return Err(io::Error::new(io::ErrorKind::WriteZero, "sendmsg_x sent 0 datagrams")),
            _ => {
                let error = io::Error::last_os_error();
                if error.kind() != io::ErrorKind::Interrupted {
                    return Err(error);
                }
            }
        }
    }
}

/// One call's receive into `batch` (cleared first) of at most `slots`: the runs there now, at
/// least one, or `WouldBlock` where none is. Each head says its peer, its codepoint where the
/// socket asked for them, the address it arrived at where it asked, and whether the slot cut
/// it short.
pub(crate) fn recv(socket: &UdpSocket, batch: &mut Batch, slots: Slots) -> io::Result<usize> {
    if let Some(why) = slots.refused(false) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, why));
    }
    let (most, size) = (usize::from(slots.most).min(MESSAGES), slots.size.to_usize());
    batch.clear();
    batch.bytes.reserve(most * size);
    batch.heads.reserve(most);
    let mut messages = Messages::new();
    let got = {
        let mut iovs = [const { MaybeUninit::<IoSliceMut<'_>>::uninit() }; MESSAGES];
        let spare = batch.bytes.spare_capacity_mut().get_mut(..most * size)
            .ok_or_else(|| io::Error::other("insufficient UDP receive capacity"))?;
        let buffers = messages.msgs.iter_mut().zip(&mut messages.names)
            .zip(&mut messages.controls).zip(&mut iovs);
        for ((((msg, name), control), slot), chunk) in buffers.zip(spare.chunks_exact_mut(size)) {
            let iov = slot.write(IoSliceMut::uninit(chunk));
            *msg = net::msghdr::ZERO;
            msg.msg_name = (&raw mut *name).cast();
            msg.msg_namelen = socklen_t::try_from(size_of::<net::sockaddr_storage>()).map_err(io::Error::other)?;
            msg.msg_iov = (&raw mut *iov).cast();
            msg.msg_iovlen = 1;
            msg.msg_control = control.0.as_mut_ptr().cast();
            msg.msg_controllen = CONTROL.try_into().map_err(io::Error::other)?;
        }
        // The headers contain raw pointers into names and controls. Keep those fields
        // outside the mutable borrows passed to the syscall adapter.
        recv_into(socket, &mut messages.msgs, &mut messages.got, most)?
    };
    if messages.msgs.iter().take(got).any(|msg| msg.msg_controllen.to_usize() > CONTROL) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "UDP control data exceeds its buffer"));
    }
    let base = batch.bytes.spare_capacity_mut().as_mut_ptr();
    // Each message's bytes moved down to follow the last's, so the batch's bytes are its runs
    // end to end; a move to a lower address, which `ptr::copy` makes whole however they
    // overlap.
    let mut end = 0usize;
    let received = messages.got.iter().zip(&messages.names).zip(&messages.msgs).take(got);
    for (n, ((&(len, flags), name), msg)) in received.enumerate() {
        let Some(peer) = read_addr(name) else { continue };
        let said = decode(msg);
        let len = len.min(size);
        // SAFETY: the kernel wrote `len` bytes at slot `n`; `end` is at most its start.
        unsafe {
            ptr::copy(base.add(n * size), base.add(end), len);
        }
        end += len;
        let len = u32::try_from(len).map_err(io::Error::other)?;
        batch.heads.push(Head {
            peer,
            local: said.local,
            ecn: said.ecn.unwrap_or(Ecn::NotEct),
            len,
            segment: said.segment.filter(|&it| it > 0 && it < len).unwrap_or(len),
            truncated: flags & net::MSG_TRUNC != 0,
        });
    }
    // SAFETY: the first `end` bytes were written by the kernel and moved down above.
    unsafe { batch.bytes.set_len(end) };
    Ok(batch.heads.len())
}

/// The kernel's receive into `messages`' first `most`: each message's length and flags.
#[cfg(target_os = "linux")]
fn recv_into(
    socket: &UdpSocket,
    msgs: &mut [net::msghdr; MESSAGES],
    received: &mut [(usize, c_int); MESSAGES],
    most: usize,
) -> io::Result<usize> {
    let mut mmsgs = [net::mmsghdr::ZERO; MESSAGES];
    for (to, from) in mmsgs.iter_mut().zip(msgs.iter().take(most)) {
        // A copy of a header whose pointers point into `messages` and the batch.
        to.msg_hdr = *from;
    }
    loop {
        // SAFETY: each header points to its exclusive live slot of the batch, iovec, address
        // and control buffer, each valid for its length and unmoved across the call.
        let got = unsafe {
            blaze_sys::linux::sock::recvmmsg(
                Fd::new(socket.as_raw_fd()),
                mmsgs.get_mut(..most).ok_or_else(|| io::Error::other("invalid UDP receive count"))?,
                net::MsgFlags::NONE,
                None,
            )
        };
        match got {
            Ok(n) if n > most => return Err(io::Error::new(io::ErrorKind::InvalidData, "recvmmsg exceeded message count")),
            Ok(n) => {
                for ((msg, result), mmsg) in msgs.iter_mut().zip(received.iter_mut()).zip(mmsgs.iter().take(n)) {
                    // The kernel's view of the header: its address and control lengths.
                    *msg = mmsg.msg_hdr;
                    *result = (mmsg.msg_len.to_usize(), mmsg.msg_hdr.msg_flags);
                }
                return Ok(n);
            }
            Err(blaze_sys::Errno::Intr) => continue,
            Err(error) => return Err(io::Error::from_raw_os_error(i32::from(error.raw()))),
        }
    }
}

#[cfg(target_os = "macos")]
fn recv_into(
    socket: &UdpSocket,
    msgs: &mut [net::msghdr; MESSAGES],
    received: &mut [(usize, c_int); MESSAGES],
    most: usize,
) -> io::Result<usize> {
    let mut xs = [MsghdrX {
        msg_name: ptr::null_mut(),
        msg_namelen: 0,
        msg_iov: ptr::null_mut(),
        msg_iovlen: 0,
        msg_control: ptr::null_mut(),
        msg_controllen: 0,
        msg_flags: 0,
        msg_datalen: 0,
    }; MESSAGES];
    let count = c_uint::try_from(most).map_err(io::Error::other)?;
    for (to, from) in xs.iter_mut().zip(msgs.iter().take(most)) {
        *to = to_x(from);
    }
    loop {
        // SAFETY: as Linux's `recvmmsg`. The kernel also writes lengths and flags
        // back into the exclusively borrowed headers.
        let got = unsafe { recvmsg_x(socket.as_raw_fd(), xs.as_mut_ptr(), count, 0) };
        match got {
            n if n >= 0 => {
                let n = usize::try_from(n).map_err(io::Error::other)?;
                if n > most {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "recvmsg_x exceeded message count"));
                }
                for ((msg, result), x) in msgs.iter_mut().zip(received.iter_mut()).zip(xs.iter().take(n)) {
                    msg.msg_namelen = x.msg_namelen;
                    msg.msg_controllen = x.msg_controllen;
                    msg.msg_flags = x.msg_flags;
                    *result = (x.msg_datalen, x.msg_flags);
                }
                return Ok(n);
            }
            _ => {
                let error = io::Error::last_os_error();
                if error.kind() != io::ErrorKind::Interrupted {
                    return Err(error);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{At, Batch, Control, Ecn, Fd, Options, Slots, SocketAddr, bind, c_int, c_uint, decode, io, net, recv, send};

    #[test]
    fn stream_and_datagram_sockets_are_close_on_exec() {
        use std::os::fd::AsRawFd as _;

        let tcp = crate::ok(crate::net::stream_socket(net::AF_INET));
        let udp = crate::ok(bind(crate::ok("127.0.0.1:0".parse()), Options::default()));
        for raw in [tcp.as_raw_fd(), udp.as_raw_fd()] {
            assert!(crate::ok(blaze_sys::posix::io::close_on_exec(Fd::new(raw))));
        }
    }

    /// The private calls this module makes on macOS are in libSystem (rule macos-private-apis):
    /// a system that drops them fails here, by name.
    #[cfg(target_os = "macos")]
    #[test]
    fn the_private_batch_calls_are_there() {
        use blaze_sys::posix::thread::{RTLD_DEFAULT, symbol};

        for name in [c"sendmsg_x", c"recvmsg_x"] {
            // SAFETY: RTLD_DEFAULT searches the process's own loaded images.
            let found = unsafe { symbol(RTLD_DEFAULT, name) };
            assert!(found.is_some(), "{name:?} is not in libSystem");
        }
    }

    /// A batch of runs sent on loopback arrives as its datagrams, each with its bytes, its
    /// codepoint and the address it arrived at.
    #[test]
    fn a_batch_crosses_loopback_with_its_codepoints_and_addresses() {
        let at: SocketAddr = crate::ok("127.0.0.1:0".parse());
        let options = Options { ecn: true, local_address: true, ..Options::default() };
        let (send_sock, recv_sock) = (crate::ok(bind(at, options)), crate::ok(bind(at, options)));
        let to = crate::ok(recv_sock.local_addr());
        let mut batch = Batch::new();
        for n in 0..8u8 {
            batch.push(to, Ecn::Ect0, &[n; 100]);
        }
        let mut at = At::default();
        while !at.done(&batch) {
            at = crate::ok(send(&send_sock, false, &batch, at));
        }
        let mut got = Batch::new();
        let mut seen = 0u8;
        for _ in 0..1000 {
            match recv(&recv_sock, &mut got, Slots { most: 8, size: 2048 }) {
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    std::thread::yield_now();
                    continue;
                }
                Err(error) => panic!("receiving on {to}: {error}"),
            }
            for (head, bytes) in got.each() {
                assert_eq!(bytes, [seen; 100]);
                assert_eq!(head.ecn, Ecn::Ect0, "the codepoint sent");
                assert_eq!(head.local, Some(to.ip()), "the address it arrived at");
                assert!(!head.truncated);
                seen += 1;
            }
            if seen == 8 {
                return;
            }
        }
        panic!("{seen} of 8 datagrams arrived");
    }

    /// Regression test: truncated or short control messages (e.g. `MSG_CTRUNC`) must be ignored
    /// cleanly without out-of-bounds reads, while valid 1-byte and int control messages decode.
    #[test]
    fn decode_ignores_truncated_cmsgs_and_parses_valid_ones() {
        let mut control = Control::ZERO;
        let mut msg = net::msghdr::ZERO;
        msg.msg_control = control.0.as_mut_ptr().cast();
        msg.msg_controllen = crate::ok(size_of::<net::cmsghdr>().try_into());
        // Zero-length IP_TOS payload: must not read past the header.
        // SAFETY: `control` is zeroed and aligned for `cmsghdr`, and `msg_controllen` covers the header.
        unsafe {
            let cmsg = net::CMSG_FIRSTHDR(&msg);
            assert!(!cmsg.is_null());
            (*cmsg).cmsg_level = net::IPPROTO_IP;
            (*cmsg).cmsg_type = net::IP_TOS;
            (*cmsg).cmsg_len = crate::ok(net::CMSG_LEN(0).try_into());
        }
        let said = decode(&msg);
        assert_eq!(said.ecn, None);
        assert_eq!(said.local, None);

        // Truncated IPV6_PKTINFO: claims full size in `cmsg_len`, but `msg_controllen` cuts it
        // short after 4 payload bytes (simulating `MSG_CTRUNC`).
        control = Control::ZERO;
        msg.msg_control = control.0.as_mut_ptr().cast();
        msg.msg_controllen = crate::ok(net::CMSG_LEN(4).try_into());
        // SAFETY: `control` is large enough for the header + 4 bytes; `decode` must clamp to `msg_controllen`.
        unsafe {
            let cmsg = net::CMSG_FIRSTHDR(&msg);
            assert!(!cmsg.is_null());
            (*cmsg).cmsg_level = net::IPPROTO_IPV6;
            (*cmsg).cmsg_type = net::IPV6_PKTINFO;
            (*cmsg).cmsg_len = crate::ok(net::CMSG_LEN(crate::ok(c_uint::try_from(size_of::<net::in6_pktinfo>()))).try_into());
        }
        let truncated = decode(&msg);
        assert_eq!(truncated.local, None);

        // Truncated 4-byte IPV6_TCLASS cut down to 1 available byte: must NOT be misread as valid ECN.
        control = Control::ZERO;
        msg.msg_control = control.0.as_mut_ptr().cast();
        msg.msg_controllen = crate::ok(net::CMSG_LEN(1).try_into());
        // SAFETY: `control` holds header + 1 byte; `cmsg_len` claims a full `c_int`.
        unsafe {
            let cmsg = net::CMSG_FIRSTHDR(&msg);
            assert!(!cmsg.is_null());
            (*cmsg).cmsg_level = net::IPPROTO_IPV6;
            (*cmsg).cmsg_type = net::IPV6_TCLASS;
            (*cmsg).cmsg_len = crate::ok(net::CMSG_LEN(crate::ok(c_uint::try_from(size_of::<c_int>()))).try_into());
            *net::CMSG_DATA(cmsg) = Ecn::Ect0.bits();
        }
        let truncated_tclass = decode(&msg);
        assert_eq!(truncated_tclass.ecn, None);

        // Valid 1-byte IP_TOS payload (`ECT(0)` = 0x02).
        control = Control::ZERO;
        msg.msg_control = control.0.as_mut_ptr().cast();
        msg.msg_controllen = crate::ok(net::CMSG_SPACE(1).try_into());
        // SAFETY: `control` holds `CMSG_SPACE(1)` bytes.
        unsafe {
            let cmsg = net::CMSG_FIRSTHDR(&msg);
            assert!(!cmsg.is_null());
            (*cmsg).cmsg_level = net::IPPROTO_IP;
            (*cmsg).cmsg_type = net::IP_TOS;
            (*cmsg).cmsg_len = crate::ok(net::CMSG_LEN(1).try_into());
            *net::CMSG_DATA(cmsg) = Ecn::Ect0.bits();
        }
        let valid = decode(&msg);
        assert_eq!(valid.ecn, Some(Ecn::Ect0));
    }
}
