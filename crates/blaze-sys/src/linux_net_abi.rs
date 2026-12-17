//! Pure `#![no_std]` Linux fast-networking kernel ABI layouts, constants, and sysfs classifiers.
//!
//! Compiled on every host target (macOS, Linux, Windows) so `io_uring` zero-copy RX
//! (`linux/io_uring.h`, Linux 6.15+), `AF_XDP` (`linux/if_xdp.h`), UDP GSO/GRO (`linux/udp.h`),
//! and InfiniBand / `mlx5` / EFA sysfs device classification are shared by one canonical home
//! (Rule 30) and unit-tested on every host (Rule 14, Rule 99).
//!
//! Zero `unsafe`, zero heap allocation, zero panics.

use core::mem::{align_of, size_of};

// ============================================================================
// UDP GSO / GRO socket options (`linux/udp.h`) & `io_uring` zero-copy RX (`linux/io_uring.h`)
// ============================================================================

/// `SOL_UDP` (`IPPROTO_UDP = 17`): socket option level for UDP GSO/GRO.
pub const SOL_UDP: i32 = 17;

/// `UDP_SEGMENT` (`linux/udp.h`, Linux 4.18): UDP Generic Segmentation Offload segment size.
pub const UDP_SEGMENT: i32 = 103;

/// `UDP_GRO` (`linux/udp.h`, Linux 5.0): UDP Generic Receive Offload enable/segment size.
pub const UDP_GRO: i32 = 104;

/// `IORING_OP_RECVMSG` (`linux/io_uring.h`): receive a message on a socket.
pub const OP_RECVMSG: u8 = 10;

/// `IORING_RECV_MULTISHOT` (`linux/io_uring.h`, Linux 6.0): `sqe.ioprio` flag enabling multishot
/// receives on [`OP_RECVMSG`].
pub const IORING_RECV_MULTISHOT: u16 = 1 << 1;

/// `IORING_OP_RECVMSG` opcode (`10`) used for multishot `recvmsg` when paired with
/// `sqe.ioprio |= IORING_RECV_MULTISHOT` (`1 << 1`).
pub const OP_RECVMSG_MULTISHOT: u8 = OP_RECVMSG;

/// `IORING_OP_SEND_ZC` (`linux/io_uring.h`, Linux 6.0): zero-copy socket transmit.
pub const OP_SEND_ZC: u8 = 47;

/// `IORING_OP_SENDMSG_ZC` (`linux/io_uring.h`, Linux 6.1): zero-copy `sendmsg` transmit.
pub const OP_SENDMSG_ZC: u8 = 48;

/// `IORING_OP_RECV_ZC` (`linux/io_uring.h`, Linux 6.15+): hardware zero-copy receive into a
/// registered ZCRX interface queue (`IORING_REGISTER_ZCRX_IFQ`).
pub const IORING_OP_RECV_ZC: u8 = 58;

/// `IORING_REGISTER_ZCRX_IFQ` (`linux/io_uring.h`, Linux 6.15+): register a NIC RX queue and
/// refill ring for zero-copy receive (`IORING_OP_RECV_ZC`).
pub const IORING_REGISTER_ZCRX_IFQ: u32 = 32;

/// `IORING_ZCRX_AREA_DMABUF` (`linux/io_uring.h`, Linux 6.15+): [`ZcrxAreaReg::flags`] bit
/// indicating `dmabuf_fd` backs the zero-copy receive area (e.g., GPU / device DMA-BUF).
pub const IORING_ZCRX_AREA_DMABUF: u32 = 1 << 0;

/// `struct io_uring_zcrx_offsets` (`linux/io_uring.h`, 32 bytes): kernel-written byte offsets
/// into the mapped refill queue region returned by `IORING_REGISTER_ZCRX_IFQ`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct ZcrxOffsets {
    /// Byte offset of the refill queue head (`u32`).
    pub head: u32,
    /// Byte offset of the refill queue tail (`u32`).
    pub tail: u32,
    /// Byte offset of the refill queue entry array (`[ZcrxRqe]`).
    pub rqes: u32,
    /// Reserved; must be 0.
    pub resv2: u32,
    /// Reserved; must be 0.
    pub resv: [u64; 2],
}

/// `struct io_uring_zcrx_area_reg` (`linux/io_uring.h`, 48 bytes): user memory or DMA-BUF region
/// backing zero-copy receive buffers for `IORING_REGISTER_ZCRX_IFQ`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct ZcrxAreaReg {
    /// User-space virtual address of the buffer area (or `0` with [`IORING_ZCRX_AREA_DMABUF`]).
    pub addr: u64,
    /// Length of the buffer area in bytes (page-aligned).
    pub len: u64,
    /// Kernel-written token identifying this area when recycling buffers via [`ZcrxRqe`].
    pub rq_area_token: u64,
    /// Configuration flags (`0` for user memory, [`IORING_ZCRX_AREA_DMABUF`] for DMA-BUF).
    pub flags: u32,
    /// DMA-BUF file descriptor when [`IORING_ZCRX_AREA_DMABUF`] is set; otherwise `0`.
    pub dmabuf_fd: u32,
    /// Reserved; must be 0.
    pub resv2: [u64; 2],
}

/// `struct io_uring_zcrx_ifq_reg` (`linux/io_uring.h`, 96 bytes): registration descriptor passed
/// to `io_uring_register(ring, IORING_REGISTER_ZCRX_IFQ, &mut reg, 1)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct ZcrxIfqReg {
    /// Network interface index (`if_nametoindex`).
    pub if_idx: u32,
    /// Hardware NIC receive queue index to bind for zero-copy RX.
    pub if_rxq: u32,
    /// Number of entries in the refill ring (power of two).
    pub rq_entries: u32,
    /// Registration modifier flags (0).
    pub flags: u32,
    /// Pointer to a live [`ZcrxAreaReg`].
    pub area_ptr: u64,
    /// Pointer to a live `io_uring_region_desc` describing the refill ring mapping.
    pub region_ptr: u64,
    /// Refill ring offsets written back by the kernel on success.
    pub offsets: ZcrxOffsets,
    /// Zero-copy receive context identifier written back by the kernel on success.
    pub zcrx_id: u32,
    /// Reserved; must be 0.
    pub resv2: u32,
    /// Reserved; must be 0.
    pub resv: [u64; 3],
}

/// `struct io_uring_zcrx_rqe` (`linux/io_uring.h`, 16 bytes): refill queue entry recycling a
/// zero-copy receive buffer back to the NIC driver.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct ZcrxRqe {
    /// Encoded area token + buffer offset returned to the kernel.
    pub off: u64,
    /// Buffer length in bytes.
    pub len: u32,
    /// Reserved padding; must be 0.
    pub pad: u32,
}

/// `struct io_uring_zcrx_cqe` (`linux/io_uring.h`, 16 bytes): extra CQE payload locating a
/// zero-copy received packet inside the registered ZCRX area.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct ZcrxCqe {
    /// Byte offset of the received payload within the ZCRX area.
    pub off: u64,
    /// Reserved padding.
    pub pad: u64,
}

// ============================================================================
// Linux `AF_XDP` (`linux/if_xdp.h`)
// ============================================================================

/// `AF_XDP` (`linux/socket.h`): Express Data Path socket address family.
pub const AF_XDP: i32 = 44;

/// `SOL_XDP` (`linux/socket.h`): socket option level for `AF_XDP` sockets.
pub const SOL_XDP: i32 = 283;

/// `SOCK_RAW` (`linux/net.h`): socket type passed to `socket(AF_XDP, SOCK_RAW, 0)`.
pub const SOCK_RAW: i32 = 3;

/// `XDP_MMAP_OFFSETS` (`linux/if_xdp.h`): `getsockopt` retrieving [`XdpMmapOffsets`].
pub const XDP_MMAP_OFFSETS: i32 = 1;
/// `XDP_RX_RING` (`linux/if_xdp.h`): `setsockopt` configuring RX ring descriptor count (`u32`).
pub const XDP_RX_RING: i32 = 2;
/// `XDP_TX_RING` (`linux/if_xdp.h`): `setsockopt` configuring TX ring descriptor count (`u32`).
pub const XDP_TX_RING: i32 = 3;
/// `XDP_UMEM_REG` (`linux/if_xdp.h`): `setsockopt` registering [`XdpUmemReg`].
pub const XDP_UMEM_REG: i32 = 4;
/// `XDP_UMEM_FILL_RING` (`linux/if_xdp.h`): `setsockopt` configuring Fill ring count (`u32`).
pub const XDP_UMEM_FILL_RING: i32 = 5;
/// `XDP_UMEM_COMPLETION_RING` (`linux/if_xdp.h`): `setsockopt` configuring Completion ring count (`u32`).
pub const XDP_UMEM_COMPLETION_RING: i32 = 6;
/// `XDP_STATISTICS` (`linux/if_xdp.h`): `getsockopt` retrieving ring drop statistics.
pub const XDP_STATISTICS: i32 = 7;
/// `XDP_OPTIONS` (`linux/if_xdp.h`): `getsockopt` querying active socket flags (e.g. zero-copy).
pub const XDP_OPTIONS: i32 = 8;

/// `XDP_SHARED_UMEM` (`linux/if_xdp.h`): [`SockaddrXdp::sxdp_flags`] bit to share an existing UMEM.
pub const XDP_SHARED_UMEM: u16 = 1 << 0;
/// `XDP_COPY` (`linux/if_xdp.h`): [`SockaddrXdp::sxdp_flags`] bit forcing SKB copy mode.
pub const XDP_COPY: u16 = 1 << 1;
/// `XDP_ZEROCOPY` (`linux/if_xdp.h`): [`SockaddrXdp::sxdp_flags`] bit requiring NIC DMA zero-copy.
pub const XDP_ZEROCOPY: u16 = 1 << 2;
/// `XDP_USE_NEED_WAKEUP` (`linux/if_xdp.h`): [`SockaddrXdp::sxdp_flags`] bit enabling wakeup flag.
pub const XDP_USE_NEED_WAKEUP: u16 = 1 << 3;
/// `XDP_USE_SG` (`linux/if_xdp.h`): [`SockaddrXdp::sxdp_flags`] bit enabling multi-buffer SG frames.
pub const XDP_USE_SG: u16 = 1 << 4;

/// `XDP_UMEM_UNALIGNED_CHUNK_FLAG` (`linux/if_xdp.h`): allow unaligned chunk addresses inside UMEM.
pub const XDP_UMEM_UNALIGNED_CHUNK_FLAG: u32 = 1 << 0;
/// `XDP_UMEM_TX_SW_CSUM` (`linux/if_xdp.h`): request software checksum offload fallback on TX.
pub const XDP_UMEM_TX_SW_CSUM: u32 = 1 << 1;
/// `XDP_UMEM_TX_METADATA_LEN` (`linux/if_xdp.h`): enable per-frame `tx_metadata_len` area.
pub const XDP_UMEM_TX_METADATA_LEN: u32 = 1 << 2;

/// `XDP_RING_NEED_WAKEUP` (`linux/if_xdp.h`): shared ring flag indicating user space must kick
/// the kernel driver via `poll()` (RX/Fill) or `sendto()` (TX).
pub const XDP_RING_NEED_WAKEUP: u32 = 1 << 0;

/// `XDP_PKT_CONTD` (`linux/if_xdp.h`): [`XdpDesc::options`] bit marking a multi-buffer continuation.
pub const XDP_PKT_CONTD: u32 = 1 << 0;
/// `XDP_TX_METADATA` (`linux/if_xdp.h`): [`XdpDesc::options`] bit enabling TX offload metadata.
pub const XDP_TX_METADATA: u32 = 1 << 1;

/// `XDP_PGOFF_RX_RING` (`linux/if_xdp.h`): `mmap` offset for the RX ring.
pub const XDP_PGOFF_RX_RING: u64 = 0;
/// `XDP_PGOFF_TX_RING` (`linux/if_xdp.h`): `mmap` offset for the TX ring.
pub const XDP_PGOFF_TX_RING: u64 = 0x8000_0000;
/// `XDP_UMEM_PGOFF_FILL_RING` (`linux/if_xdp.h`): `mmap` offset for the UMEM Fill ring.
pub const XDP_UMEM_PGOFF_FILL_RING: u64 = 0x1_0000_0000;
/// `XDP_UMEM_PGOFF_COMPLETION_RING` (`linux/if_xdp.h`): `mmap` offset for the UMEM Completion ring.
pub const XDP_UMEM_PGOFF_COMPLETION_RING: u64 = 0x1_8000_0000;

/// `struct sockaddr_xdp` (`linux/if_xdp.h`, 16 bytes): binds an `AF_XDP` socket to a NIC
/// interface and hardware queue.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct SockaddrXdp {
    /// Address family (`AF_XDP` = 44).
    pub sxdp_family: u16,
    /// Bind flags (`XDP_ZEROCOPY`, `XDP_COPY`, `XDP_USE_NEED_WAKEUP`, `XDP_SHARED_UMEM`).
    pub sxdp_flags: u16,
    /// Kernel network interface index.
    pub sxdp_ifindex: u32,
    /// Hardware NIC RX/TX queue index.
    pub sxdp_queue_id: u32,
    /// Existing `AF_XDP` socket fd when `XDP_SHARED_UMEM` is set; otherwise `0`.
    pub sxdp_shared_umem_fd: u32,
}

/// `struct xdp_umem_reg` (`linux/if_xdp.h`, 32 bytes): registers a user-space UMEM packet slab
/// with `setsockopt(fd, SOL_XDP, XDP_UMEM_REG, ...)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct XdpUmemReg {
    /// Page-aligned base virtual address of the UMEM slab.
    pub addr: u64,
    /// Total length of the UMEM slab in bytes (`chunk_size * frame_count`).
    pub len: u64,
    /// Size of each UMEM frame chunk in bytes (typically `2048` or `4096`).
    pub chunk_size: u32,
    /// Reserved per-frame headroom in bytes before packet data.
    pub headroom: u32,
    /// UMEM flags (`XDP_UMEM_*`).
    pub flags: u32,
    /// Per-frame TX metadata bytes (Linux 6.8+; 0 when unused).
    pub tx_metadata_len: u32,
}

/// `struct xdp_ring_offset` (`linux/if_xdp.h`, 32 bytes): byte offsets within one mmap'd XDP ring.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct XdpRingOffset {
    /// Byte offset to the ring producer index (`AtomicU32`).
    pub producer: u64,
    /// Byte offset to the ring consumer index (`AtomicU32`).
    pub consumer: u64,
    /// Byte offset to the descriptor array (`[XdpDesc]` or `[u64]`).
    pub desc: u64,
    /// Byte offset to the ring flags word (`AtomicU32`, holding `XDP_RING_NEED_WAKEUP`).
    pub flags: u64,
}

/// `struct xdp_mmap_offsets` (`linux/if_xdp.h`, 128 bytes): offsets for all four AF_XDP rings
/// returned by `getsockopt(fd, SOL_XDP, XDP_MMAP_OFFSETS, ...)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct XdpMmapOffsets {
    /// Receive ring offsets.
    pub rx: XdpRingOffset,
    /// Transmit ring offsets.
    pub tx: XdpRingOffset,
    /// UMEM Fill ring offsets.
    pub fr: XdpRingOffset,
    /// UMEM Completion ring offsets.
    pub cr: XdpRingOffset,
}

/// `struct xdp_desc` (`linux/if_xdp.h`, 16 bytes): one packet descriptor in an `AF_XDP` RX or TX ring.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct XdpDesc {
    /// Byte offset of the packet frame inside the registered UMEM slab.
    pub addr: u64,
    /// Packet payload length in bytes.
    pub len: u32,
    /// Descriptor option flags (`XDP_PKT_CONTD`, `XDP_TX_METADATA`, or `0`).
    pub options: u32,
}

// ============================================================================
// RDMA (`ibverbs` / `uverbs` / `mlx5` BlueFlame / AWS EFA / Azure mlx5 SR-IOV)
// ============================================================================

/// Maximum inline WQE payload size written directly into a ConnectX `mlx5` BlueFlame register.
pub const MLX5_BF_MAX_INLINE_BYTES: usize = crate::u32_to_usize({
    let [lo, hi] = INLINE_BYTES.to_le_bytes();
    u32::from_le_bytes([lo, hi, 0, 0])
});
const INLINE_BYTES: u16 = 256;

/// Required cache-line alignment (bytes) for an `mlx5` BlueFlame MMIO doorbell register.
pub const MLX5_BF_ALIGNMENT: usize = 64;

/// PCI vendor ID for NVIDIA / Mellanox ConnectX HCAs.
pub const PCI_VENDOR_MELLANOX: u16 = 0x15b3;

/// PCI vendor ID for Amazon Web Services Elastic Fabric Adapter (EFA).
pub const PCI_VENDOR_AMAZON: u16 = 0x1d0f;

/// PCI vendor ID for Microsoft Azure / Hyper-V paravirtualized / MANA devices.
pub const PCI_VENDOR_MICROSOFT: u16 = 0x1414;

/// Hardware RDMA device family detected from `/sys/class/infiniband/` and PCI vendor metadata.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RdmaDeviceKind {
    /// Bare-metal NVIDIA / Mellanox ConnectX-5/6/7/8 (`mlx5_dv`, BlueFlame MMIO, 1-sided RDMA).
    MellanoxConnectX,
    /// AWS Elastic Fabric Adapter (`efa_0` / `0x1d0f`, Scalable Reliable Datagram SRD).
    AwsEfa,
    /// Microsoft Azure InfiniBand / RoCEv2 ConnectX SR-IOV VF (`mlx5_an*` / Hyper-V VMBus).
    AzureMlx5Sriov,
    /// Unrecognized InfiniBand / RDMA device present under `/sys/class/infiniband/`.
    Unknown,
}

/// Probed Linux RDMA device summary (fixed-size `#![no_std]`, zero heap allocation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RdmaDeviceCap {
    /// Classified hardware RDMA vendor/environment family.
    pub kind: RdmaDeviceKind,
    /// Whether `/dev/infiniband/uverbs*` character device nodes are reachable by this process.
    pub uverbs_present: bool,
    /// Valid prefix length of [`Self::name`].
    pub name_len: u8,
    /// Device directory name from `/sys/class/infiniband/<name>` (ASCII UTF-8).
    pub name: [u8; 32],
    /// Maximum inline WQE payload bytes supported without PCIe DMA read.
    pub inline_max_bytes: u16,
    /// Maximum scatter-gather entries per WQE.
    pub max_sge: u8,
    /// Whether `mlx5` BlueFlame write-combining MMIO doorbells are supported.
    pub blueflame: bool,
    /// Whether AWS EFA Scalable Reliable Datagram (unordered SRD) transport is supported.
    pub srd: bool,
}

impl RdmaDeviceCap {
    /// Returns the detected device name bytes (empty if unnamed).
    #[inline]
    #[must_use]
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn name_bytes(&self) -> &[u8] {
        let len = usize::from(self.name_len).min(self.name.len());
        match self.name.get(..len) {
            Some(slice) => slice,
            None => &[],
        }
    }

    /// Priority rank for selecting the highest-floor RDMA adapter when multiple devices exist.
    #[inline]
    #[must_use]
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn priority_rank(&self) -> u8 {
        match self.kind {
            RdmaDeviceKind::MellanoxConnectX => 3,
            RdmaDeviceKind::AwsEfa => 2,
            RdmaDeviceKind::AzureMlx5Sriov => 1,
            RdmaDeviceKind::Unknown => 0,
        }
    }
}

/// Builds default hardware capability metadata for a classified [`RdmaDeviceKind`].
#[inline]
#[must_use]
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn default_cap_for_kind(kind: RdmaDeviceKind, uverbs_present: bool) -> RdmaDeviceCap {
    let (inline_max_bytes, max_sge, blueflame, srd) = match kind {
        RdmaDeviceKind::MellanoxConnectX => (INLINE_BYTES, 16, true, false),
        RdmaDeviceKind::AwsEfa => (32, 2, false, true),
        RdmaDeviceKind::AzureMlx5Sriov => (INLINE_BYTES, 16, true, false),
        RdmaDeviceKind::Unknown => (64, 4, false, false),
    };
    RdmaDeviceCap {
        kind,
        uverbs_present,
        name_len: 0,
        name: [0; 32],
        inline_max_bytes,
        max_sge,
        blueflame,
        srd,
    }
}

/// Parses an ASCII hexadecimal `u16` (with optional `0x`/`0X` prefix and whitespace) such as
/// `/sys/class/infiniband/<dev>/device/vendor` (`"0x15b3\n"`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_hex_u16(bytes: &[u8]) -> Option<u16> {
    let mut start = 0usize;
    let mut end = bytes.len();
    while start < end {
        let Some(&b) = bytes.get(start) else { break };
        if b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' {
            start = start.wrapping_add(1);
        } else {
            break;
        }
    }
    while end > start {
        let Some(&b) = bytes.get(end.wrapping_sub(1)) else { break };
        if b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' || b == 0 {
            end = end.wrapping_sub(1);
        } else {
            break;
        }
    }
    let slice = bytes.get(start..end)?;
    let digits = match slice {
        [b'0', b'x' | b'X', rest @ ..] => rest,
        other => other,
    };
    if digits.is_empty() || digits.len() > 4 {
        return None;
    }
    let mut acc: u16 = 0;
    let mut i = 0usize;
    while i < digits.len() {
        let Some(&b) = digits.get(i) else { return None };
        let nibble: u16 = match b {
            b'0'..=b'9' => u16::from(b.wrapping_sub(b'0')),
            b'a'..=b'f' => u16::from(b.wrapping_sub(b'a').wrapping_add(10)),
            b'A'..=b'F' => u16::from(b.wrapping_sub(b'A').wrapping_add(10)),
            _ => return None,
        };
        acc = (acc << 4) | nibble;
        i = i.wrapping_add(1);
    }
    Some(acc)
}

#[blaze::noalloc]
#[blaze::nopanic]
fn starts_with_bytes(haystack: &[u8], prefix: &[u8]) -> bool {
    if haystack.len() < prefix.len() {
        return false;
    }
    let mut i = 0usize;
    while i < prefix.len() {
        if haystack.get(i) != prefix.get(i) {
            return false;
        }
        i = i.wrapping_add(1);
    }
    true
}

#[blaze::noalloc]
#[blaze::nopanic]
fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return false;
    }
    let limit = haystack.len().wrapping_sub(needle.len());
    let mut i = 0usize;
    while i <= limit {
        let mut j = 0usize;
        let mut matched = true;
        while j < needle.len() {
            if haystack.get(i.wrapping_add(j)) != needle.get(j) {
                matched = false;
                break;
            }
            j = j.wrapping_add(1);
        }
        if matched {
            return true;
        }
        i = i.wrapping_add(1);
    }
    false
}

/// Classifies a Linux `/sys/class/infiniband/<dev_name>` adapter into [`RdmaDeviceKind`] using
/// its sysfs name, `board_id`, `device/vendor` hex contents, and whether the host runs under
/// Azure Hyper-V VMBus SR-IOV.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn classify_infiniband_device(
    dev_name: &[u8],
    board_id: &[u8],
    vendor_hex: &[u8],
    is_azure_hyperv: bool,
) -> RdmaDeviceKind {
    let vendor = parse_hex_u16(vendor_hex);

    // 1. AWS Elastic Fabric Adapter (`efa_0`, `rdmap*` with PCI vendor 0x1d0f).
    if starts_with_bytes(dev_name, b"efa") || vendor == Some(PCI_VENDOR_AMAZON) {
        return RdmaDeviceKind::AwsEfa;
    }

    // 2. Azure Mellanox ConnectX SR-IOV VF (`mlx5_an*`, `mlx5_ib*` on Hyper-V VMBus, `mana_ib*`,
    //    or Microsoft-branded ConnectX board IDs).
    let is_mlx = starts_with_bytes(dev_name, b"mlx5")
        || starts_with_bytes(dev_name, b"mlx4")
        || vendor == Some(PCI_VENDOR_MELLANOX);
    if starts_with_bytes(dev_name, b"mlx5_an")
        || starts_with_bytes(dev_name, b"mana_ib")
        || vendor == Some(PCI_VENDOR_MICROSOFT)
        || (is_mlx
            && (is_azure_hyperv
                || contains_bytes(board_id, b"MSF")
                || contains_bytes(board_id, b"AZR")))
    {
        return RdmaDeviceKind::AzureMlx5Sriov;
    }

    // 3. Bare-metal NVIDIA / Mellanox ConnectX (`mlx5_0`, `mlx5_bond_0`, vendor `0x15b3`, `MT_`).
    if is_mlx || starts_with_bytes(board_id, b"MT_") {
        return RdmaDeviceKind::MellanoxConnectX;
    }

    RdmaDeviceKind::Unknown
}

// ============================================================================
// Compile-time Linux kernel ABI layout proofs (verified on every target)
// ============================================================================

const _: () = {
    // io_uring Linux 6.15+ ZCRX ABI
    assert!(size_of::<ZcrxOffsets>() == 32);
    assert!(align_of::<ZcrxOffsets>() == 8);
    assert!(core::mem::offset_of!(ZcrxOffsets, head) == 0);
    assert!(core::mem::offset_of!(ZcrxOffsets, tail) == 4);
    assert!(core::mem::offset_of!(ZcrxOffsets, rqes) == 8);
    assert!(core::mem::offset_of!(ZcrxOffsets, resv2) == 12);
    assert!(core::mem::offset_of!(ZcrxOffsets, resv) == 16);

    assert!(size_of::<ZcrxAreaReg>() == 48);
    assert!(align_of::<ZcrxAreaReg>() == 8);
    assert!(core::mem::offset_of!(ZcrxAreaReg, addr) == 0);
    assert!(core::mem::offset_of!(ZcrxAreaReg, len) == 8);
    assert!(core::mem::offset_of!(ZcrxAreaReg, rq_area_token) == 16);
    assert!(core::mem::offset_of!(ZcrxAreaReg, flags) == 24);
    assert!(core::mem::offset_of!(ZcrxAreaReg, dmabuf_fd) == 28);
    assert!(core::mem::offset_of!(ZcrxAreaReg, resv2) == 32);

    assert!(size_of::<ZcrxIfqReg>() == 96);
    assert!(align_of::<ZcrxIfqReg>() == 8);
    assert!(core::mem::offset_of!(ZcrxIfqReg, if_idx) == 0);
    assert!(core::mem::offset_of!(ZcrxIfqReg, if_rxq) == 4);
    assert!(core::mem::offset_of!(ZcrxIfqReg, rq_entries) == 8);
    assert!(core::mem::offset_of!(ZcrxIfqReg, flags) == 12);
    assert!(core::mem::offset_of!(ZcrxIfqReg, area_ptr) == 16);
    assert!(core::mem::offset_of!(ZcrxIfqReg, region_ptr) == 24);
    assert!(core::mem::offset_of!(ZcrxIfqReg, offsets) == 32);
    assert!(core::mem::offset_of!(ZcrxIfqReg, zcrx_id) == 64);
    assert!(core::mem::offset_of!(ZcrxIfqReg, resv2) == 68);
    assert!(core::mem::offset_of!(ZcrxIfqReg, resv) == 72);

    assert!(size_of::<ZcrxRqe>() == 16);
    assert!(align_of::<ZcrxRqe>() == 8);
    assert!(size_of::<ZcrxCqe>() == 16);
    assert!(align_of::<ZcrxCqe>() == 8);

    // AF_XDP ABI (`linux/if_xdp.h`)
    assert!(size_of::<SockaddrXdp>() == 16);
    assert!(align_of::<SockaddrXdp>() == 4);
    assert!(core::mem::offset_of!(SockaddrXdp, sxdp_family) == 0);
    assert!(core::mem::offset_of!(SockaddrXdp, sxdp_flags) == 2);
    assert!(core::mem::offset_of!(SockaddrXdp, sxdp_ifindex) == 4);
    assert!(core::mem::offset_of!(SockaddrXdp, sxdp_queue_id) == 8);
    assert!(core::mem::offset_of!(SockaddrXdp, sxdp_shared_umem_fd) == 12);

    assert!(size_of::<XdpUmemReg>() == 32);
    assert!(align_of::<XdpUmemReg>() == 8);
    assert!(core::mem::offset_of!(XdpUmemReg, addr) == 0);
    assert!(core::mem::offset_of!(XdpUmemReg, len) == 8);
    assert!(core::mem::offset_of!(XdpUmemReg, chunk_size) == 16);
    assert!(core::mem::offset_of!(XdpUmemReg, headroom) == 20);
    assert!(core::mem::offset_of!(XdpUmemReg, flags) == 24);
    assert!(core::mem::offset_of!(XdpUmemReg, tx_metadata_len) == 28);

    assert!(size_of::<XdpRingOffset>() == 32);
    assert!(align_of::<XdpRingOffset>() == 8);
    assert!(core::mem::offset_of!(XdpRingOffset, producer) == 0);
    assert!(core::mem::offset_of!(XdpRingOffset, consumer) == 8);
    assert!(core::mem::offset_of!(XdpRingOffset, desc) == 16);
    assert!(core::mem::offset_of!(XdpRingOffset, flags) == 24);

    assert!(size_of::<XdpMmapOffsets>() == 128);
    assert!(align_of::<XdpMmapOffsets>() == 8);
    assert!(core::mem::offset_of!(XdpMmapOffsets, rx) == 0);
    assert!(core::mem::offset_of!(XdpMmapOffsets, tx) == 32);
    assert!(core::mem::offset_of!(XdpMmapOffsets, fr) == 64);
    assert!(core::mem::offset_of!(XdpMmapOffsets, cr) == 96);

    assert!(size_of::<XdpDesc>() == 16);
    assert!(align_of::<XdpDesc>() == 8);
    assert!(core::mem::offset_of!(XdpDesc, addr) == 0);
    assert!(core::mem::offset_of!(XdpDesc, len) == 8);
    assert!(core::mem::offset_of!(XdpDesc, options) == 12);
};

#[cfg(test)]
mod tests {
    use super::{
        AF_XDP, IORING_OP_RECV_ZC, IORING_RECV_MULTISHOT, IORING_REGISTER_ZCRX_IFQ, OP_RECVMSG,
        OP_RECVMSG_MULTISHOT, OP_SENDMSG_ZC, OP_SEND_ZC, RdmaDeviceKind, SOL_UDP, SOL_XDP,
        SockaddrXdp, UDP_GRO, UDP_SEGMENT, XDP_COPY, XDP_MMAP_OFFSETS, XDP_RX_RING, XDP_TX_RING,
        XDP_UMEM_COMPLETION_RING, XDP_UMEM_FILL_RING, XDP_UMEM_REG, XDP_USE_NEED_WAKEUP,
        XDP_ZEROCOPY, XdpDesc, XdpMmapOffsets, XdpUmemReg, ZcrxAreaReg, ZcrxIfqReg,
        classify_infiniband_device, parse_hex_u16,
    };
    use core::mem::{align_of, size_of};

    #[test]
    fn abi_constants_match_linux_uapi() {
        assert_eq!(SOL_UDP, 17);
        assert_eq!(UDP_SEGMENT, 103);
        assert_eq!(UDP_GRO, 104);
        assert_eq!(OP_RECVMSG, 10);
        assert_eq!(IORING_RECV_MULTISHOT, 2);
        assert_eq!(OP_RECVMSG_MULTISHOT, 10);
        assert_eq!(OP_SEND_ZC, 47);
        assert_eq!(OP_SENDMSG_ZC, 48);
        assert_eq!(IORING_OP_RECV_ZC, 58);
        assert_eq!(IORING_REGISTER_ZCRX_IFQ, 32);

        assert_eq!(AF_XDP, 44);
        assert_eq!(SOL_XDP, 283);
        assert_eq!(XDP_MMAP_OFFSETS, 1);
        assert_eq!(XDP_RX_RING, 2);
        assert_eq!(XDP_TX_RING, 3);
        assert_eq!(XDP_UMEM_REG, 4);
        assert_eq!(XDP_UMEM_FILL_RING, 5);
        assert_eq!(XDP_UMEM_COMPLETION_RING, 6);
        assert_eq!(XDP_COPY, 2);
        assert_eq!(XDP_ZEROCOPY, 4);
        assert_eq!(XDP_USE_NEED_WAKEUP, 8);
    }

    #[test]
    fn abi_struct_sizes_and_alignments() {
        assert_eq!(size_of::<XdpDesc>(), 16);
        assert_eq!(align_of::<XdpDesc>(), 8);
        assert_eq!(size_of::<XdpUmemReg>(), 32);
        assert_eq!(align_of::<XdpUmemReg>(), 8);
        assert_eq!(size_of::<SockaddrXdp>(), 16);
        assert_eq!(align_of::<SockaddrXdp>(), 4);
        assert_eq!(size_of::<XdpMmapOffsets>(), 128);
        assert_eq!(align_of::<XdpMmapOffsets>(), 8);
        assert_eq!(size_of::<ZcrxAreaReg>(), 48);
        assert_eq!(align_of::<ZcrxAreaReg>(), 8);
        assert_eq!(size_of::<ZcrxIfqReg>(), 96);
        assert_eq!(align_of::<ZcrxIfqReg>(), 8);
    }

    #[test]
    fn parse_hex_u16_handles_sysfs_formats() {
        assert_eq!(parse_hex_u16(b"0x15b3\n"), Some(0x15b3));
        assert_eq!(parse_hex_u16(b"0X1D0F\r\n"), Some(0x1d0f));
        assert_eq!(parse_hex_u16(b"  1414 "), Some(0x1414));
        assert_eq!(parse_hex_u16(b""), None);
        assert_eq!(parse_hex_u16(b"0x12345"), None);
        assert_eq!(parse_hex_u16(b"0xzzzz"), None);
    }

    #[test]
    fn rdma_sysfs_classifier_identifies_all_silicon_families() {
        assert_eq!(
            classify_infiniband_device(b"mlx5_0", b"MT_0000000834\n", b"0x15b3\n", false),
            RdmaDeviceKind::MellanoxConnectX
        );
        assert_eq!(
            classify_infiniband_device(b"efa_0", b"", b"0x1d0f\n", false),
            RdmaDeviceKind::AwsEfa
        );
        assert_eq!(
            classify_infiniband_device(b"rdmap0s6", b"", b"0x1d0f\n", false),
            RdmaDeviceKind::AwsEfa
        );
        assert_eq!(
            classify_infiniband_device(b"mlx5_an0", b"MT_0000000436\n", b"0x15b3\n", false),
            RdmaDeviceKind::AzureMlx5Sriov
        );
        assert_eq!(
            classify_infiniband_device(b"mlx5_ib0", b"MSF000000001\n", b"0x15b3\n", true),
            RdmaDeviceKind::AzureMlx5Sriov
        );
        assert_eq!(
            classify_infiniband_device(b"irdma0", b"INTEL_E810\n", b"0x8086\n", false),
            RdmaDeviceKind::Unknown
        );
    }
}
