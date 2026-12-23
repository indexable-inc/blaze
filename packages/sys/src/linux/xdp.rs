//! Linux `AF_XDP` zero-copy packet socket syscalls (`linux/if_xdp.h`).
//!
//! Typed raw Linux syscall wrappers over [`crate::linux_net_abi`]'s `AF_XDP` ABI types:
//! [`socket_xdp`], [`setsockopt_xdp`], [`getsockopt_xdp_mmap_offsets`], [`bind_xdp`],
//! [`mmap_xdp_ring`], and [`probe_af_xdp_supported`]. Zero libc, `#![no_std]`, zero heap
//! allocations, zero panics.

use core::mem::size_of;
use core::ptr::NonNull;

use super::{
    fs::{OwnedFd, arg, owned},
    mem::{MapFlags, Prot, mmap},
    net::SockFlags,
    nr, raw,
};
use crate::{Errno, Fd};

pub use crate::linux_net_abi::{
    AF_XDP, SOCK_RAW, SOL_XDP, SockaddrXdp, XDP_COPY, XDP_MMAP_OFFSETS, XDP_PGOFF_RX_RING,
    XDP_PGOFF_TX_RING, XDP_PKT_CONTD, XDP_RING_NEED_WAKEUP, XDP_RX_RING, XDP_SHARED_UMEM,
    XDP_STATISTICS, XDP_TX_METADATA, XDP_TX_RING, XDP_UMEM_COMPLETION_RING, XDP_UMEM_FILL_RING,
    XDP_UMEM_PGOFF_COMPLETION_RING, XDP_UMEM_PGOFF_FILL_RING, XDP_UMEM_REG,
    XDP_UMEM_TX_METADATA_LEN, XDP_UMEM_TX_SW_CSUM, XDP_UMEM_UNALIGNED_CHUNK_FLAG,
    XDP_USE_NEED_WAKEUP, XDP_USE_SG, XDP_ZEROCOPY, XDP_OPTIONS, XdpDesc, XdpMmapOffsets,
    XdpRingOffset, XdpUmemReg,
};

/// Typed `SOL_XDP` socket option passed to [`setsockopt_xdp`].
#[derive(Clone, Copy, Debug)]
pub enum XdpSockOpt<'a> {
    /// `XDP_RX_RING`: set the RX descriptor ring entry count (power of two).
    RxRing(u32),
    /// `XDP_TX_RING`: set the TX descriptor ring entry count (power of two).
    TxRing(u32),
    /// `XDP_UMEM_REG`: register a user-space UMEM slab ([`XdpUmemReg`]).
    UmemReg(&'a XdpUmemReg),
    /// `XDP_UMEM_FILL_RING`: set the UMEM Fill ring entry count (power of two).
    UmemFillRing(u32),
    /// `XDP_UMEM_COMPLETION_RING`: set the UMEM Completion ring entry count (power of two).
    UmemCompletionRing(u32),
}

/// `socket(AF_XDP, SOCK_RAW | flags, 0)`: opens a new Linux `AF_XDP` socket descriptor.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn socket_xdp(flags: SockFlags) -> Result<OwnedFd, Errno> {
    let sock_type = u32::try_from(SOCK_RAW).map_err(raw::invalid)? | flags.bits();
    // SAFETY: `socket` takes integer domain/type/protocol arguments and dereferences no user memory.
    owned(unsafe { raw::syscall3(nr::SOCKET, raw::signed(AF_XDP), raw::unsigned(sock_type), 0) })
}

/// `setsockopt(socket, SOL_XDP, ...)`: configures an `AF_XDP` socket option or registers UMEM.
///
/// # Safety
///
/// For [`XdpSockOpt::UmemReg`], `reg.addr..reg.addr + reg.len` must name a live, page-aligned
/// readable/writable mapping until all sharing sockets, mappings and outstanding DMA are
/// released. Access frames only while user-owned, initializing TX data before publication.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: callers retain UMEM and transfer frame ownership through the rings.
pub unsafe fn setsockopt_xdp(socket: Fd, opt: XdpSockOpt<'_>) -> Result<(), Errno> {
    let count_word: u32;
    let (name, ptr, len): (i32, usize, usize) = match opt {
        XdpSockOpt::RxRing(n) => {
            count_word = n;
            (XDP_RX_RING, core::ptr::addr_of!(count_word).expose_provenance(), size_of::<u32>())
        }
        XdpSockOpt::TxRing(n) => {
            count_word = n;
            (XDP_TX_RING, core::ptr::addr_of!(count_word).expose_provenance(), size_of::<u32>())
        }
        XdpSockOpt::UmemReg(reg) => {
            (XDP_UMEM_REG, core::ptr::from_ref(reg).expose_provenance(), size_of::<XdpUmemReg>())
        }
        XdpSockOpt::UmemFillRing(n) => {
            count_word = n;
            (XDP_UMEM_FILL_RING, core::ptr::addr_of!(count_word).expose_provenance(), size_of::<u32>())
        }
        XdpSockOpt::UmemCompletionRing(n) => {
            count_word = n;
            (
                XDP_UMEM_COMPLETION_RING,
                core::ptr::addr_of!(count_word).expose_provenance(),
                size_of::<u32>(),
            )
        }
    };
    // SAFETY: `ptr` names exactly `len` initialized bytes (u32 or padding-free XdpUmemReg) for the
    // duration of the syscall; for `UmemReg`, the caller guarantees the registered UMEM slab
    // remains live and synchronized through the last kernel or device access.
    raw::check(unsafe {
        raw::syscall5(nr::SETSOCKOPT, arg(socket), raw::signed(SOL_XDP), raw::signed(name), ptr, len)
    })
    .map(|_| ())
}

/// `getsockopt(socket, SOL_XDP, XDP_MMAP_OFFSETS, ...)`: reads the kernel's ring offsets for
/// `mmap`ing the RX, TX, Fill, and Completion rings.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn getsockopt_xdp_mmap_offsets(socket: Fd) -> Result<XdpMmapOffsets, Errno> {
    let mut offsets = XdpMmapOffsets::default();
    let mut len = u32::try_from(size_of::<XdpMmapOffsets>()).map_err(raw::overflow)?;
    // SAFETY: `offsets` is a live writable `XdpMmapOffsets` of `len` bytes and `len` is a live
    // writable `socklen_t` (`u32`); the kernel writes at most `len` bytes and retains neither pointer.
    raw::check(unsafe {
        raw::syscall5(
            nr::GETSOCKOPT,
            arg(socket),
            raw::signed(SOL_XDP),
            raw::signed(XDP_MMAP_OFFSETS),
            core::ptr::addr_of_mut!(offsets).expose_provenance(),
            core::ptr::addr_of_mut!(len).expose_provenance(),
        )
    })?;
    // The legacy layout omits each ring's flags word, shifting all later offsets.
    if raw::unsigned(len) != size_of::<XdpMmapOffsets>() {
        return Err(Errno::Inval);
    }
    Ok(offsets)
}

/// `bind(socket, sockaddr_xdp, sizeof(sockaddr_xdp))`: binds an `AF_XDP` socket to an interface
/// and hardware NIC queue.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn bind_xdp(socket: Fd, addr: &SockaddrXdp) -> Result<(), Errno> {
    // SAFETY: `addr` points to `size_of::<SockaddrXdp>()` live initialized bytes read by the kernel.
    raw::check(unsafe {
        raw::syscall3(
            nr::BIND,
            arg(socket),
            core::ptr::from_ref(addr).expose_provenance(),
            size_of::<SockaddrXdp>(),
        )
    })
    .map(|_| ())
}

/// `mmap`s an `AF_XDP` ring (`XDP_PGOFF_RX_RING`, `XDP_PGOFF_TX_RING`,
/// `XDP_UMEM_PGOFF_FILL_RING`, or `XDP_UMEM_PGOFF_COMPLETION_RING`) into the process's address
/// space with `PROT_READ | PROT_WRITE` and `MAP_SHARED | MAP_POPULATE`.
///
/// # Safety
///
/// `socket` must be a valid `AF_XDP` descriptor with the corresponding ring configured via
/// [`setsockopt_xdp`]. The returned mapping is shared with the kernel and must only be accessed
/// using the SPSC atomic producer/consumer protocol at offsets reported by
/// [`getsockopt_xdp_mmap_offsets`], and must be unmapped with `munmap` before releasing ownership.
/// Check every offset, alignment and descriptor extent against `len` before access. Never
/// borrow the whole ring exclusively while the kernel can access it.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the caller owns the configured ring's mapping, synchronization and teardown.
pub unsafe fn mmap_xdp_ring(socket: Fd, len: usize, pgoff: u64) -> Result<NonNull<u8>, Errno> {
    if len == 0 || len > usize::from_ne_bytes(isize::MAX.to_ne_bytes()) {
        return Err(Errno::Inval);
    }
    // SAFETY: `hint` is `None` so the kernel chooses a fresh non-overlapping mapping of `socket`
    // at ring offset `pgoff`; the caller upholds shared-ring atomic synchronization and `munmap`.
    unsafe {
        mmap(
            None,
            len,
            Prot::READ | Prot::WRITE,
            MapFlags::SHARED | MapFlags::POPULATE,
            Some(socket),
            pgoff,
        )
    }
}

/// Runtime kernel probe: returns `true` if `socket(AF_XDP, SOCK_RAW | SOCK_CLOEXEC, 0)` succeeds
/// (meaning `CONFIG_XDP_SOCKETS` is enabled and permitted for this process).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn probe_af_xdp_supported() -> bool {
    socket_xdp(SockFlags::CLOSE_ON_EXEC).is_ok()
}
