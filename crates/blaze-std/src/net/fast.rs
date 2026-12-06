//! Hardware-floor networking ladder (`bstd::net::fast`):
//!
//! ```text
//! BareMetalMlx5Dv  (ConnectX mlx5_dv + BlueFlame MMIO <= 256B + 1-sided RDMA)
//!   → AwsEfaSrd    (AWS Elastic Fabric Adapter unordered SRD)
//!   → AzureMlx5Sriov (Azure ConnectX SR-IOV VF)
//!   → AfXdpZeroCopy  (Linux AF_XDP UMEM + lock-free SPSC Fill/Comp/RX/TX rings)
//!   → IoUringZeroCopy (SEND_ZC / UDP_SEGMENT / UDP_GRO / SQPOLL / Linux 6.15+ ZCRX)
//!   → PosixUdp       (macOS / generic portable UDP floor)
//! ```
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocations, zero `core::fmt`.
//! All OS syscalls, `#[repr(C)]` kernel ABI layouts, and MMIO doorbell writes live exclusively
//! in `blaze-sys` (Rules 14, 30, 99). The ring state machines, GSO/GRO planners, RDMA escape
//! hatch, and Toeplitz RSS / Clos ECMP port steering solver are pure sans-IO functions.

#![forbid(unsafe_code)]

use blaze_sys::linux_net_abi::{
    AF_XDP, IORING_OP_RECV_ZC, IORING_RECV_MULTISHOT, IORING_ZCRX_AREA_DMABUF, MLX5_BF_ALIGNMENT,
    MLX5_BF_MAX_INLINE_BYTES, OP_RECVMSG, OP_RECVMSG_MULTISHOT, OP_SEND_ZC, RdmaDeviceCap,
    RdmaDeviceKind, SOL_UDP, SockaddrXdp, UDP_GRO, UDP_SEGMENT, XDP_COPY, XDP_RING_NEED_WAKEUP,
    XDP_UMEM_TX_METADATA_LEN, XDP_UMEM_UNALIGNED_CHUNK_FLAG, XDP_ZEROCOPY, XdpDesc, XdpUmemReg,
    ZcrxAreaReg, ZcrxIfqReg, ZcrxOffsets,
};
use blaze_text::{Put, Show, Writes};

use crate::hw::{
    HwError, MrRegion, NicCaps, NicKind, NumaNode, QpNum, RdmaDoorbellBatch, RdmaOp, RdmaReadArgs,
    RdmaSendArgs, RdmaSqBatch, RdmaWriteArgs, SignaledMode,
};

// ============================================================================
// Constants & Typed Errors
// ============================================================================

/// Standard 4 KiB page alignment required for UMEM and ZCRX memory slabs.
pub const PAGE_ALIGN_4K: u64 = 4096;

/// Linux kernel maximum datagrams coalesced into one `UDP_SEGMENT` (GSO) `sendmsg` call
/// (`UDP_MAX_SEGMENTS` in `include/linux/udp.h`).
pub const MAX_UDP_GSO_SEGMENTS: usize = 64;

/// Maximum IPv4 UDP payload bytes per single GSO segment (`65535 - 20 IP - 8 UDP - 40 opts`).
pub const MAX_UDP_GSO_SEGMENT_BYTES: u16 = 65_467;

/// Linux `IORING_OP_SENDMSG` fallback opcode when `IORING_OP_SEND_ZC` is disabled.
pub const OP_SENDMSG: u8 = 26;

/// `IORING_SETUP_SQPOLL` bit (`1 << 1`).
pub const SETUP_SQ_POLL: u32 = 1 << 1;
/// `IORING_SETUP_CQSIZE` bit (`1 << 3`).
pub const SETUP_CQ_SIZE: u32 = 1 << 3;
/// `IORING_SETUP_SUBMIT_ALL` bit (`1 << 7`).
pub const SETUP_SUBMIT_ALL: u32 = 1 << 7;
/// `IORING_SETUP_SINGLE_ISSUER` bit (`1 << 12`).
pub const SETUP_SINGLE_ISSUER: u32 = 1 << 12;
/// `IORING_SETUP_DEFER_TASKRUN` bit (`1 << 13`).
pub const SETUP_DEFER_TASKRUN: u32 = 1 << 13;

/// Measured `io_uring` zero-copy payload crossover threshold (VLDB '26 / HotOS '25):
/// below 1 KiB, plain `io_uring` + multishot recv + `DEFER_TASKRUN + NAPI` beats `SQPOLL`,
/// eliminates the 14–21% cross-chiplet IRQ migration tax, and avoids `SEND_ZC` / `zcrx`
/// notification and buffer-management overhead.
pub const IOURING_ZC_CROSSOVER_BYTES: usize = 1024;

/// Measured `io_uring` `zcrx` single-shot crossover threshold (VLDB '26 / ASPLOS '26):
/// at and above 13 KiB, `SEND_ZC` + registered buffers + `zcrx` single-shot achieves ~3.5× fewer
/// cycles/byte and sustains 400 Gbps on 16 cores.
pub const IOURING_ZCRX_SINGLESHOT_MIN_BYTES: usize = 13 * 1024;

/// Default `IORING_REGISTER_NAPI` busy-poll budget (microseconds) paired with `DEFER_TASKRUN`
/// to keep completion processing on the submitting core without cross-chiplet IRQ bounces.
pub const IOURING_DEFAULT_NAPI_BUSY_POLL_US: u32 = 50;

/// ConnectX `mlx5` BlueFlame all-MMIO inline payload threshold (bytes).
///
/// Payloads `<= 256` bytes (e.g. 32-byte BLAKE3 CAS digest lookups + headers) write straight
/// into the 64-byte write-combining BlueFlame MMIO register with zero PCIe DMA read (~800 ns saved).
pub const BLUEFLAME_INLINE_MAX_BYTES: u16 = MLX5_BF_MAX_INLINE_BYTES as u16;

/// Thread count above which shared `mlx5` UAR/doorbell spinlocks hit the SMART (ASPLOS '24)
/// 74% contention cliff; [`DoorbellAffinity::PerThread`] is mandatory beyond 32 threads.
pub const SMART_SHARED_DOORBELL_CLIFF_THREADS: u16 = 32;

/// Default SMART bounded in-flight WQE depth per Queue Pair to keep RNIC WQE caches resident.
pub const SMART_DEFAULT_MAX_INFLIGHT_WQES: u16 = 64;

/// Start of IANA dynamic / ephemeral UDP port range used for ECMP & RSS steering.
pub const EPHEMERAL_PORT_MIN: u16 = 49_152;
/// Number of ports in `49152..=65535`.
pub const EPHEMERAL_PORT_SPAN: u16 = 16_384;

/// Canonical 40-byte Microsoft NDIS / Intel / Mellanox hardware Toeplitz RSS hash key.
pub const DEFAULT_TOEPLITZ_RSS_KEY: [u8; 40] = [
    0x6d, 0x5a, 0x56, 0xda, 0x25, 0x5b, 0x0e, 0xc2, 0x41, 0x67, 0x25, 0x3d, 0x43, 0xa3, 0x8f,
    0xb0, 0xd0, 0xca, 0x2b, 0xcb, 0xae, 0x7b, 0x30, 0xb4, 0x77, 0xcb, 0x2d, 0xa3, 0x80, 0x30,
    0xf2, 0x0c, 0x6a, 0x42, 0xb7, 0x3b, 0xbe, 0xac, 0x01, 0xfa,
];

/// Typed errors returned by `bstd::net::fast` planners, ring state machines, and solvers.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum FastNetError {
    /// UMEM base address is null or not 4 KiB page-aligned.
    InvalidUmemBaseAddr { addr: u64 },
    /// UMEM chunk size must be `2048` or `4096` bytes.
    InvalidUmemChunkSize { chunk_size: u32 },
    /// UMEM frame count must be a power of two >= 2.
    InvalidUmemFrameCount { frame_count: u32 },
    /// `headroom + tx_metadata_len` leaves zero payload bytes in a UMEM chunk.
    InvalidUmemHeadroom { headroom: u32, tx_metadata_len: u32, chunk_size: u32 },
    /// Total UMEM slab byte size overflowed `u64`.
    UmemSizeOverflow,
    /// Ring capacity must be a power of two >= 2.
    InvalidRingCapacity { cap: usize },
    /// Target SPSC ring is full (backpressure).
    RingFull,
    /// Target SPSC ring is empty.
    RingEmpty,
    /// Frame offset does not name a valid UMEM chunk inside the registered slab.
    FrameOutOfRange { addr: u64 },
    /// Packet length is zero or exceeds the chunk payload capacity.
    PacketExceedsChunk { len: u32, max_payload: u32 },
    /// UDP GSO segment size is zero or exceeds [`MAX_UDP_GSO_SEGMENT_BYTES`].
    InvalidGsoSegmentSize { segment_size: u16 },
    /// UDP GSO payload splits into more than [`MAX_UDP_GSO_SEGMENTS`] (64) datagrams.
    GsoTooManySegments { segments: usize, max_segments: usize },
    /// Zero-length payload refused.
    ZeroLengthPayload,
    /// `io_uring` SQ/CQ size must be a power of two >= 2 (with `cq_entries >= sq_entries`).
    InvalidUringSize { sq_entries: u32, cq_entries: u32 },
    /// ZCRX area address/length/refill-entries violated Linux 6.15+ page/power-of-two contract.
    InvalidZcrxConfig,
    /// Hardware RDMA verbs escape hatch requested on a host without an RDMA adapter (Rule 3).
    RdmaUnavailable { tier: FastDatapathTier },
    /// NIC RX queue count must be >= 1.
    InvalidRssQueueCount { num_rx_queues: u16 },
    /// Requested `target_rx_queue >= num_rx_queues`.
    InvalidRssTargetQueue { target_rx_queue: u16, num_rx_queues: u16 },
    /// Bounded O(1) Toeplitz RSS port search did not find a matching ephemeral port.
    RssSolveExhausted,
    /// `AF_XDP` zero-copy requested without verified NIC hardware flow steering (ASPLOS '26, Rule 3).
    AfXdpFlowSteeringUnavailable { ifindex: u32 },
    /// `AF_XDP` SKB copy mode (`XDP_COPY` or missing `XDP_ZEROCOPY`) refused loudly (Rule 3).
    AfXdpCopyModeRefused,
    /// Invalid SMART `mlx5` policy parameters (zero threads, zero depth, or inline > 256 B).
    InvalidSmartPolicy { worker_threads: u16, max_inflight_wqes: u16 },
    /// Shared `mlx5` UAR doorbell refused above 32 threads (SMART ASPLOS '24 74% spinlock cliff).
    SharedDoorbellCliff { worker_threads: u16, max_shared_threads: u16 },
    /// Worker thread index out of range for the configured SMART doorbell table.
    InvalidWorkerThread { thread_id: u16, worker_threads: u16 },
    /// Staging additional WQEs would exceed the bounded SMART `max_inflight_wqes` depth.
    InflightWqeLimitExceeded { requested: u32, max_inflight: u16 },
}

impl Show for FastNetError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::InvalidUmemBaseAddr { addr } => {
                out.str("InvalidUmemBaseAddr(0x").hex(*addr).byte(b')');
            }
            Self::InvalidUmemChunkSize { chunk_size } => {
                out.str("InvalidUmemChunkSize(").int(*chunk_size).byte(b')');
            }
            Self::InvalidUmemFrameCount { frame_count } => {
                out.str("InvalidUmemFrameCount(").int(*frame_count).byte(b')');
            }
            Self::InvalidUmemHeadroom { headroom, tx_metadata_len, chunk_size } => {
                out.str("InvalidUmemHeadroom(headroom=")
                    .int(*headroom)
                    .str(", meta=")
                    .int(*tx_metadata_len)
                    .str(", chunk=")
                    .int(*chunk_size)
                    .byte(b')');
            }
            Self::UmemSizeOverflow => {
                out.str("UmemSizeOverflow");
            }
            Self::InvalidRingCapacity { cap } => {
                out.str("InvalidRingCapacity(").int(*cap).byte(b')');
            }
            Self::RingFull => {
                out.str("RingFull");
            }
            Self::RingEmpty => {
                out.str("RingEmpty");
            }
            Self::FrameOutOfRange { addr } => {
                out.str("FrameOutOfRange(0x").hex(*addr).byte(b')');
            }
            Self::PacketExceedsChunk { len, max_payload } => {
                out.str("PacketExceedsChunk(len=")
                    .int(*len)
                    .str(", max=")
                    .int(*max_payload)
                    .byte(b')');
            }
            Self::InvalidGsoSegmentSize { segment_size } => {
                out.str("InvalidGsoSegmentSize(").int(*segment_size).byte(b')');
            }
            Self::GsoTooManySegments { segments, max_segments } => {
                out.str("GsoTooManySegments(")
                    .int(*segments)
                    .str(" > ")
                    .int(*max_segments)
                    .byte(b')');
            }
            Self::ZeroLengthPayload => {
                out.str("ZeroLengthPayload");
            }
            Self::InvalidUringSize { sq_entries, cq_entries } => {
                out.str("InvalidUringSize(sq=")
                    .int(*sq_entries)
                    .str(", cq=")
                    .int(*cq_entries)
                    .byte(b')');
            }
            Self::InvalidZcrxConfig => {
                out.str("InvalidZcrxConfig");
            }
            Self::RdmaUnavailable { tier } => {
                out.str("RdmaUnavailable(tier=").show(tier).byte(b')');
            }
            Self::InvalidRssQueueCount { num_rx_queues } => {
                out.str("InvalidRssQueueCount(").int(*num_rx_queues).byte(b')');
            }
            Self::InvalidRssTargetQueue { target_rx_queue, num_rx_queues } => {
                out.str("InvalidRssTargetQueue(")
                    .int(*target_rx_queue)
                    .str(" >= ")
                    .int(*num_rx_queues)
                    .byte(b')');
            }
            Self::RssSolveExhausted => {
                out.str("RssSolveExhausted");
            }
            Self::AfXdpFlowSteeringUnavailable { ifindex } => {
                out.str("AfXdpFlowSteeringUnavailable(ifindex=").int(*ifindex).byte(b')');
            }
            Self::AfXdpCopyModeRefused => {
                out.str("AfXdpCopyModeRefused");
            }
            Self::InvalidSmartPolicy { worker_threads, max_inflight_wqes } => {
                out.str("InvalidSmartPolicy(threads=")
                    .int(*worker_threads)
                    .str(", max_inflight=")
                    .int(*max_inflight_wqes)
                    .byte(b')');
            }
            Self::SharedDoorbellCliff { worker_threads, max_shared_threads } => {
                out.str("SharedDoorbellCliff(threads=")
                    .int(*worker_threads)
                    .str(" > ")
                    .int(*max_shared_threads)
                    .byte(b')');
            }
            Self::InvalidWorkerThread { thread_id, worker_threads } => {
                out.str("InvalidWorkerThread(tid=")
                    .int(*thread_id)
                    .str(" >= ")
                    .int(*worker_threads)
                    .byte(b')');
            }
            Self::InflightWqeLimitExceeded { requested, max_inflight } => {
                out.str("InflightWqeLimitExceeded(req=")
                    .int(*requested)
                    .str(" > ")
                    .int(*max_inflight)
                    .byte(b')');
            }
        }
    }
}

// ============================================================================
// Part 1: Hardware-Floor Auto-Probe Ladder (`probe_fast_datapath`)
// ============================================================================

/// Selected silicon-floor networking tier in strict descending hardware preference order.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum FastDatapathTier {
    /// Bare-metal NVIDIA/Mellanox ConnectX `mlx5_dv` + BlueFlame MMIO + 1-sided RDMA.
    BareMetalMlx5Dv,
    /// AWS Elastic Fabric Adapter Scalable Reliable Datagram (SRD).
    AwsEfaSrd,
    /// Microsoft Azure ConnectX `mlx5` SR-IOV VF RDMA.
    AzureMlx5Sriov,
    /// Linux `AF_XDP` zero-copy UMEM ring datapath.
    AfXdpZeroCopy,
    /// Linux `io_uring` zero-copy / GSO / GRO / SQPOLL / Linux 6.15+ ZCRX UDP datapath.
    IoUringZeroCopy {
        send_zc: bool,
        udp_gso: bool,
        udp_gro: bool,
        sq_poll: bool,
        zc_rx: bool,
    },
    /// Portable POSIX UDP socket floor (macOS, fallback-free non-Linux host, or restricted container).
    PosixUdp,
}

impl Show for FastDatapathTier {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::BareMetalMlx5Dv => {
                out.str("BareMetalMlx5Dv");
            }
            Self::AwsEfaSrd => {
                out.str("AwsEfaSrd");
            }
            Self::AzureMlx5Sriov => {
                out.str("AzureMlx5Sriov");
            }
            Self::AfXdpZeroCopy => {
                out.str("AfXdpZeroCopy");
            }
            Self::IoUringZeroCopy { send_zc, udp_gso, udp_gro, sq_poll, zc_rx } => {
                out.str("IoUringZeroCopy(send_zc=")
                    .str(if *send_zc { "true" } else { "false" })
                    .str(", gso=")
                    .str(if *udp_gso { "true" } else { "false" })
                    .str(", gro=")
                    .str(if *udp_gro { "true" } else { "false" })
                    .str(", sqpoll=")
                    .str(if *sq_poll { "true" } else { "false" })
                    .str(", zc_rx=")
                    .str(if *zc_rx { "true" } else { "false" })
                    .byte(b')');
            }
            Self::PosixUdp => {
                out.str("PosixUdp");
            }
        }
    }
}

/// Hardware NIC flow-steering probe inputs inspected by [`HwFlowSteeringProof::verify`].
///
/// Per ASPLOS '26, public-cloud vNICs lacking hardware flow steering silently degrade `AF_XDP`
/// into SKB copy mode, incurring kernel-copy overhead while losing `io_uring` batching.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct HwFlowSteeringProbe {
    /// Kernel interface index (`if_nametoindex`, must be `>= 1`).
    pub ifindex: u32,
    /// Number of dedicated hardware RX queues on the NIC (must be `>= 1`).
    pub rx_queue_count: u16,
    /// `true` when the NIC supports hardware n-tuple / Flow Director rules (`ETHTOOL_SRXCLSRLINS`).
    pub ntuple_rules_supported: bool,
    /// `true` when the NIC exposes a writable RSS indirection table (`ETHTOOL_SRXFHINDIR`) so
    /// queue-pinned `AF_XDP` UMEM rings isolate steered flows without copying host traffic.
    pub rss_indir_writable: bool,
    /// `true` when the driver supports native `XDP_ZEROCOPY` DMA (never SKB `XDP_COPY`).
    pub native_xdp_zerocopy: bool,
    /// `true` when the interface is a virtualized public-cloud vNIC lacking HW flow steering.
    pub is_cloud_vnic_without_hw_steering: bool,
}

/// Verified hardware flow-steering proof required to admit [`FastDatapathTier::AfXdpZeroCopy`]
/// and construct a zero-copy [`AfXdpRingState`] (ASPLOS '26, Rule 3, Rule 74).
///
/// Fields are private so a proof can only be forged through [`HwFlowSteeringProof::verify`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct HwFlowSteeringProof {
    ifindex: u32,
    rx_queue_count: u16,
    ntuple_rules_supported: bool,
    rss_indir_writable: bool,
}

impl HwFlowSteeringProof {
    /// Verifies that the probed interface supports true NIC hardware flow steering and native
    /// `XDP_ZEROCOPY` DMA; refuses public-cloud vNICs or copy-mode-only drivers loudly (Rule 3).
    pub const fn verify(probe: HwFlowSteeringProbe) -> Result<Self, FastNetError> {
        if probe.ifindex == 0
            || probe.rx_queue_count == 0
            || probe.is_cloud_vnic_without_hw_steering
            || !probe.native_xdp_zerocopy
            || !(probe.ntuple_rules_supported || probe.rss_indir_writable)
        {
            return Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: probe.ifindex });
        }
        Ok(Self {
            ifindex: probe.ifindex,
            rx_queue_count: probe.rx_queue_count,
            ntuple_rules_supported: probe.ntuple_rules_supported,
            rss_indir_writable: probe.rss_indir_writable,
        })
    }

    /// Verified interface index.
    #[inline]
    #[must_use]
    pub const fn ifindex(&self) -> u32 {
        self.ifindex
    }

    /// Verified number of hardware RX queues.
    #[inline]
    #[must_use]
    pub const fn rx_queue_count(&self) -> u16 {
        self.rx_queue_count
    }

    /// Whether hardware n-tuple / Flow Director rules are verified supported.
    #[inline]
    #[must_use]
    pub const fn ntuple_rules_supported(&self) -> bool {
        self.ntuple_rules_supported
    }

    /// Whether writable RSS indirection tables are verified supported.
    #[inline]
    #[must_use]
    pub const fn rss_indir_writable(&self) -> bool {
        self.rss_indir_writable
    }
}

impl Show for HwFlowSteeringProof {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("HwFlowSteeringProof(ifindex=")
            .int(self.ifindex)
            .str(", rxq=")
            .int(self.rx_queue_count)
            .str(", ntuple=")
            .str(if self.ntuple_rules_supported { "true" } else { "false" })
            .str(", rss_indir=")
            .str(if self.rss_indir_writable { "true" } else { "false" })
            .byte(b')');
    }
}

/// Raw probe inputs fed into the pure sans-IO ladder selector [`FastDatapathCap::from_probe_inputs`].
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct ProbeInputs {
    /// Detected Linux RDMA adapter from `/sys/class/infiniband/` + `/dev/infiniband/uverbs*`.
    pub rdma_device: Option<RdmaDeviceCap>,
    /// Whether `socket(AF_XDP, SOCK_RAW, 0)` succeeded.
    pub af_xdp_supported: bool,
    /// Whether NIC hardware flow steering + native `XDP_ZEROCOPY` DMA was verified (ASPLOS '26).
    ///
    /// When `false` (e.g. public-cloud vNICs without HW flow steering), [`FastDatapathCap`]
    /// refuses silent `AF_XDP` copy-mode fallback and routes cleanly to `IoUringZeroCopy` or
    /// RDMA (`BareMetalMlx5Dv` / `AwsEfaSrd` / `AzureMlx5Sriov`).
    pub af_xdp_hw_flow_steering: bool,
    /// Whether `io_uring_setup` succeeded.
    pub io_uring_present: bool,
    /// Whether `IORING_OP_SEND_ZC` (`47`) is supported.
    pub io_uring_send_zc: bool,
    /// Whether `IORING_OP_RECV_ZC` (`57`, Linux 6.15+) is supported.
    pub io_uring_recv_zc: bool,
    /// Whether `IORING_OP_RECVMSG` multishot (`10` + `IORING_RECV_MULTISHOT`) is supported.
    pub io_uring_recvmsg_multishot: bool,
    /// Whether `IORING_SETUP_SQPOLL` succeeded.
    pub io_uring_sq_poll: bool,
    /// Whether `setsockopt(SOL_UDP, UDP_SEGMENT)` (`103`) succeeded.
    pub udp_gso: bool,
    /// Whether `setsockopt(SOL_UDP, UDP_GRO)` (`104`) succeeded.
    pub udp_gro: bool,
}

impl ProbeInputs {
    /// Deterministic baseline with no Linux kernel-bypass or io_uring capabilities (e.g. macOS).
    pub const NONE: Self = Self {
        rdma_device: None,
        af_xdp_supported: false,
        af_xdp_hw_flow_steering: false,
        io_uring_present: false,
        io_uring_send_zc: false,
        io_uring_recv_zc: false,
        io_uring_recvmsg_multishot: false,
        io_uring_sq_poll: false,
        udp_gso: false,
        udp_gro: false,
    };
}

/// Exact detected hardware-floor networking capabilities produced by [`probe_fast_datapath`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct FastDatapathCap {
    /// Highest-floor networking tier selected by the ladder.
    pub tier: FastDatapathTier,
    /// Detected RDMA hardware family, if any.
    pub rdma_kind: Option<RdmaDeviceKind>,
    /// Whether `/dev/infiniband/uverbs*` character devices are accessible.
    pub uverbs_present: bool,
    /// Whether `AF_XDP` sockets are supported by the kernel.
    pub af_xdp: bool,
    /// Whether NIC hardware flow steering + native `XDP_ZEROCOPY` DMA was verified (ASPLOS '26).
    pub af_xdp_hw_flow_steering: bool,
    /// Whether `io_uring` is available.
    pub io_uring: bool,
    /// Whether `IORING_OP_SEND_ZC` (`47`) is supported.
    pub send_zc: bool,
    /// Whether `UDP_SEGMENT` (`103`) GSO is supported.
    pub udp_gso: bool,
    /// Whether `UDP_GRO` (`104`) GRO is supported.
    pub udp_gro: bool,
    /// Whether `IORING_SETUP_SQPOLL` is permitted.
    pub sq_poll: bool,
    /// Whether Linux 6.15+ `IORING_OP_RECV_ZC` (`57`) / `IORING_REGISTER_ZCRX_IFQ` (`32`) is supported.
    pub zc_rx: bool,
    /// Whether `IORING_OP_RECVMSG` multishot is supported.
    pub recvmsg_multishot: bool,
    /// Maximum inline RDMA WQE payload bytes (`0` when no RDMA adapter).
    pub inline_max_bytes: u16,
    /// Maximum RDMA scatter-gather entries per WQE (`0` when no RDMA adapter).
    pub max_sge: u8,
}

impl FastDatapathCap {
    /// Pure sans-IO silicon-floor ladder evaluation:
    /// `BareMetalMlx5Dv` → `AwsEfaSrd` → `AzureMlx5Sriov` → `AfXdpZeroCopy` (strictly gated on
    /// verified HW flow steering) → `IoUringZeroCopy { send_zc, udp_gso, udp_gro, sq_poll, zc_rx }`
    /// → `PosixUdp`.
    #[inline]
    #[must_use]
    pub const fn from_probe_inputs(inputs: ProbeInputs) -> Self {
        let (rdma_kind, uverbs_present, inline_max_bytes, max_sge) = match inputs.rdma_device {
            Some(dev) => (Some(dev.kind), dev.uverbs_present, dev.inline_max_bytes, dev.max_sge),
            None => (None, false, 0, 0),
        };

        let tier = match inputs.rdma_device {
            Some(dev) if dev.uverbs_present => match dev.kind {
                RdmaDeviceKind::MellanoxConnectX => FastDatapathTier::BareMetalMlx5Dv,
                RdmaDeviceKind::AwsEfa => FastDatapathTier::AwsEfaSrd,
                RdmaDeviceKind::AzureMlx5Sriov => FastDatapathTier::AzureMlx5Sriov,
                RdmaDeviceKind::Unknown => Self::select_non_rdma_tier(&inputs),
            },
            _ => Self::select_non_rdma_tier(&inputs),
        };

        Self {
            tier,
            rdma_kind,
            uverbs_present,
            af_xdp: inputs.af_xdp_supported,
            af_xdp_hw_flow_steering: inputs.af_xdp_hw_flow_steering,
            io_uring: inputs.io_uring_present,
            send_zc: inputs.io_uring_send_zc,
            udp_gso: inputs.udp_gso,
            udp_gro: inputs.udp_gro,
            sq_poll: inputs.io_uring_sq_poll,
            zc_rx: inputs.io_uring_recv_zc,
            recvmsg_multishot: inputs.io_uring_recvmsg_multishot,
            inline_max_bytes,
            max_sge,
        }
    }

    const fn select_non_rdma_tier(inputs: &ProbeInputs) -> FastDatapathTier {
        // ASPLOS '26: admit `AfXdpZeroCopy` ONLY with verified hardware flow steering; refuse
        // silent copy-mode fallback on public-cloud vNICs and route cleanly to `IoUringZeroCopy`.
        if inputs.af_xdp_supported && inputs.af_xdp_hw_flow_steering {
            return FastDatapathTier::AfXdpZeroCopy;
        }
        if inputs.io_uring_present
            && (inputs.io_uring_send_zc
                || inputs.io_uring_recv_zc
                || inputs.io_uring_recvmsg_multishot
                || inputs.udp_gso
                || inputs.udp_gro
                || inputs.io_uring_sq_poll)
        {
            return FastDatapathTier::IoUringZeroCopy {
                send_zc: inputs.io_uring_send_zc,
                udp_gso: inputs.udp_gso,
                udp_gro: inputs.udp_gro,
                sq_poll: inputs.io_uring_sq_poll,
                zc_rx: inputs.io_uring_recv_zc,
            };
        }
        FastDatapathTier::PosixUdp
    }

    /// Attaches a verified [`HwFlowSteeringProof`] to this capability report, promoting a
    /// non-RDMA host with kernel `AF_XDP` support into [`FastDatapathTier::AfXdpZeroCopy`] while
    /// preserving any higher RDMA tier (`BareMetalMlx5Dv` / `AwsEfaSrd` / `AzureMlx5Sriov`).
    #[inline]
    pub const fn with_verified_af_xdp_steering(
        mut self,
        proof: HwFlowSteeringProof,
    ) -> Result<Self, FastNetError> {
        if !self.af_xdp {
            return Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: proof.ifindex() });
        }
        self.af_xdp_hw_flow_steering = true;
        if self.tier_rank() < 2 {
            self.tier = FastDatapathTier::AfXdpZeroCopy;
        }
        Ok(self)
    }

    /// Verifies that `AF_XDP` zero-copy with hardware flow steering is genuinely available on this
    /// host; fails loudly if kernel support or the [`HwFlowSteeringProof`] is missing (Rule 3).
    #[inline]
    pub const fn require_af_xdp_zerocopy(
        &self,
        proof: Option<HwFlowSteeringProof>,
    ) -> Result<HwFlowSteeringProof, FastNetError> {
        match proof {
            Some(p) if self.af_xdp && self.af_xdp_hw_flow_steering => Ok(p),
            Some(p) => Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: p.ifindex() }),
            None => Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: 0 }),
        }
    }

    /// Returns `true` when the probed floor provides true kernel-bypass DMA (`mlx5_dv`,
    /// `AwsEfaSrd`, `AzureMlx5Sriov`, or `AfXdpZeroCopy`).
    #[inline]
    #[must_use]
    pub const fn is_kernel_bypass(&self) -> bool {
        matches!(
            self.tier,
            FastDatapathTier::BareMetalMlx5Dv
                | FastDatapathTier::AwsEfaSrd
                | FastDatapathTier::AzureMlx5Sriov
                | FastDatapathTier::AfXdpZeroCopy
        )
    }

    /// Monotonic hardware-floor rank (`5` = `BareMetalMlx5Dv` .. `0` = `PosixUdp`).
    #[inline]
    #[must_use]
    pub const fn tier_rank(&self) -> u8 {
        match self.tier {
            FastDatapathTier::BareMetalMlx5Dv => 5,
            FastDatapathTier::AwsEfaSrd => 4,
            FastDatapathTier::AzureMlx5Sriov => 3,
            FastDatapathTier::AfXdpZeroCopy => 2,
            FastDatapathTier::IoUringZeroCopy { .. } => 1,
            FastDatapathTier::PosixUdp => 0,
        }
    }

    /// Projects this runtime fast-datapath capability report into `bstd::hw::NicCaps` so
    /// `NicCaps::plan_datapath` and `RdmaSqBatch::try_new` consume live hardware-probe facts.
    #[inline]
    #[must_use]
    pub const fn to_nic_caps(
        &self,
        link_gbps: u16,
        mtu: u16,
        queues: u16,
        numa_node: NumaNode,
    ) -> NicCaps {
        let kind = match self.tier {
            FastDatapathTier::BareMetalMlx5Dv | FastDatapathTier::AzureMlx5Sriov => {
                NicKind::MellanoxConnectX
            }
            FastDatapathTier::AwsEfaSrd => NicKind::AwsEna,
            FastDatapathTier::AfXdpZeroCopy => NicKind::IntelE810,
            FastDatapathTier::IoUringZeroCopy { .. } => NicKind::AwsEna,
            FastDatapathTier::PosixUdp => NicKind::GenericKernel,
        };
        let rdma_verbs = matches!(
            self.tier,
            FastDatapathTier::BareMetalMlx5Dv
                | FastDatapathTier::AwsEfaSrd
                | FastDatapathTier::AzureMlx5Sriov
        );
        NicCaps {
            kind,
            link_gbps,
            mtu,
            rx_queues: queues,
            tx_queues: queues,
            numa_node,
            rdma_verbs,
            rdma_inline_max: self.inline_max_bytes,
            rdma_max_sge: self.max_sge,
            gpudirect_rdma: matches!(self.tier, FastDatapathTier::BareMetalMlx5Dv),
            af_xdp_zerocopy: self.af_xdp && self.af_xdp_hw_flow_steering,
            io_uring_send_zc: self.send_zc,
            io_uring_pbuf_ring: self.io_uring && self.recvmsg_multishot,
            windows_rio: false,
            udp_gso_gro: self.udp_gso && self.udp_gro,
            rss_toeplitz: queues > 1,
        }
    }
}

impl Show for FastDatapathCap {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("FastDatapathCap(")
            .show(&self.tier)
            .str(", uverbs=")
            .str(if self.uverbs_present { "true" } else { "false" })
            .str(", af_xdp=")
            .str(if self.af_xdp { "true" } else { "false" })
            .str(", af_xdp_hw_steering=")
            .str(if self.af_xdp_hw_flow_steering { "true" } else { "false" })
            .str(", io_uring=")
            .str(if self.io_uring { "true" } else { "false" })
            .byte(b')');
    }
}

/// Probes the live host hardware networking ladder in exact silicon-floor order:
/// `BareMetalMlx5Dv` → `AwsEfaSrd` → `AzureMlx5Sriov` → `AfXdpZeroCopy` →
/// `IoUringZeroCopy { send_zc, udp_gso, udp_gro, sq_poll, zc_rx }` → `PosixUdp`.
///
/// On Linux (`aarch64` / `x86_64`), performs real zero-allocation sysfs + raw syscall probes
/// through `blaze-sys`. On macOS and other targets, returns a clean deterministic `PosixUdp`
/// capability report without fabricating unavailable Linux offloads (Rule 3).
#[must_use]
pub fn probe_fast_datapath() -> FastDatapathCap {
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        probe_fast_datapath_linux()
    }
    #[cfg(not(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))))]
    {
        FastDatapathCap::from_probe_inputs(ProbeInputs::NONE)
    }
}

/// Deterministic simulated probe for tests and simulated `Cx` environments.
#[inline]
#[must_use]
pub const fn probe_fast_datapath_simulated(inputs: ProbeInputs) -> FastDatapathCap {
    FastDatapathCap::from_probe_inputs(inputs)
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
fn probe_fast_datapath_linux() -> FastDatapathCap {
    use blaze_sys::linux::{
        Family, SetupFlags, SockFlags, SockKind, SockOpt, UringParams, io_uring_setup, probe, rdma,
        setsockopt, socket, xdp,
    };

    let rdma_device = rdma::probe_rdma_device();
    let af_xdp_supported = xdp::probe_af_xdp_supported();

    let (io_uring_present, io_uring_send_zc, io_uring_recv_zc, io_uring_recvmsg_multishot) =
        match probe::KernelFacts::probe() {
            Ok(facts) => {
                let ring = facts.ring();
                (
                    ring.present(),
                    ring.send_zc(),
                    ring.recv_zc(),
                    ring.recvmsg_multishot(),
                )
            }
            Err(_) => (false, false, false, false),
        };

    let io_uring_sq_poll = if io_uring_present {
        let mut params = UringParams {
            flags: SetupFlags::SQ_POLL.bits(),
            sq_thread_idle: 1,
            ..UringParams::default()
        };
        io_uring_setup(4, &mut params).is_ok()
    } else {
        false
    };

    let (udp_gso, udp_gro) = match socket(Family::V4, SockKind::Datagram, SockFlags::CLOSE_ON_EXEC)
    {
        Ok(fd) => {
            let gso = setsockopt(fd.fd(), SockOpt::UdpSegment(1200)).is_ok();
            let gro = setsockopt(fd.fd(), SockOpt::UdpGro(true)).is_ok();
            (gso, gro)
        }
        Err(_) => (false, false),
    };

    FastDatapathCap::from_probe_inputs(ProbeInputs {
        rdma_device,
        af_xdp_supported,
        // Per ASPLOS '26, hardware flow steering is per-NIC and must be explicitly verified
        // via `HwFlowSteeringProof::verify` + `FastDatapathCap::with_verified_af_xdp_steering`
        // so public-cloud vNICs never silently fall into SKB copy mode.
        af_xdp_hw_flow_steering: false,
        io_uring_present,
        io_uring_send_zc,
        io_uring_recv_zc,
        io_uring_recvmsg_multishot,
        io_uring_sq_poll,
        udp_gso,
        udp_gro,
    })
}

// ============================================================================
// Part 2: `AF_XDP` UMEM Slab & Pure Sans-IO Lock-Free SPSC Ring State Machine
// ============================================================================

/// Validated `AF_XDP` UMEM packet-buffer slab specification (Rule 74 verify-once).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct UmemSlabSpec {
    base_addr: u64,
    frame_count: u32,
    chunk_size: u32,
    headroom: u32,
    tx_metadata_len: u32,
    unaligned_chunks: bool,
}

impl UmemSlabSpec {
    /// Validates and constructs an [`UmemSlabSpec`] matching `linux/if_xdp.h` UMEM contracts.
    pub const fn try_new(
        base_addr: u64,
        frame_count: u32,
        chunk_size: u32,
        headroom: u32,
        tx_metadata_len: u32,
        unaligned_chunks: bool,
    ) -> Result<Self, FastNetError> {
        if base_addr == 0 || (base_addr & (PAGE_ALIGN_4K - 1)) != 0 {
            return Err(FastNetError::InvalidUmemBaseAddr { addr: base_addr });
        }
        if frame_count < 2 || !frame_count.is_power_of_two() {
            return Err(FastNetError::InvalidUmemFrameCount { frame_count });
        }
        if chunk_size != 2048 && chunk_size != 4096 {
            return Err(FastNetError::InvalidUmemChunkSize { chunk_size });
        }
        let Some(overhead) = headroom.checked_add(tx_metadata_len) else {
            return Err(FastNetError::InvalidUmemHeadroom {
                headroom,
                tx_metadata_len,
                chunk_size,
            });
        };
        if overhead >= chunk_size {
            return Err(FastNetError::InvalidUmemHeadroom {
                headroom,
                tx_metadata_len,
                chunk_size,
            });
        }
        if (frame_count as u64).checked_mul(chunk_size as u64).is_none() {
            return Err(FastNetError::UmemSizeOverflow);
        }
        Ok(Self {
            base_addr,
            frame_count,
            chunk_size,
            headroom,
            tx_metadata_len,
            unaligned_chunks,
        })
    }

    /// Base virtual address of the UMEM slab.
    #[inline]
    #[must_use]
    pub const fn base_addr(&self) -> u64 {
        self.base_addr
    }

    /// Number of frame chunks in the UMEM slab (power of two).
    #[inline]
    #[must_use]
    pub const fn frame_count(&self) -> u32 {
        self.frame_count
    }

    /// Byte size of each frame chunk (`2048` or `4096`).
    #[inline]
    #[must_use]
    pub const fn chunk_size(&self) -> u32 {
        self.chunk_size
    }

    /// Per-frame reserved headroom in bytes.
    #[inline]
    #[must_use]
    pub const fn headroom(&self) -> u32 {
        self.headroom
    }

    /// Maximum packet payload bytes that fit inside one frame chunk.
    #[inline]
    #[must_use]
    pub const fn max_payload_bytes(&self) -> u32 {
        self.chunk_size - self.headroom - self.tx_metadata_len
    }

    /// Total byte length of the UMEM mapping.
    #[inline]
    #[must_use]
    pub const fn total_bytes(&self) -> u64 {
        (self.frame_count as u64) * (self.chunk_size as u64)
    }

    /// Builds the exact Linux kernel `struct xdp_umem_reg` ([`XdpUmemReg`]) for
    /// `setsockopt(fd, SOL_XDP, XDP_UMEM_REG, ...)`.
    #[inline]
    #[must_use]
    pub const fn to_umem_reg(&self) -> XdpUmemReg {
        let mut flags = 0u32;
        if self.unaligned_chunks {
            flags |= XDP_UMEM_UNALIGNED_CHUNK_FLAG;
        }
        if self.tx_metadata_len > 0 {
            flags |= XDP_UMEM_TX_METADATA_LEN;
        }
        XdpUmemReg {
            addr: self.base_addr,
            len: self.total_bytes(),
            chunk_size: self.chunk_size,
            headroom: self.headroom,
            flags,
            tx_metadata_len: self.tx_metadata_len,
        }
    }

    /// Returns the UMEM-relative byte offset of `frame_idx`.
    #[inline]
    pub const fn frame_addr(&self, frame_idx: u32) -> Result<u64, FastNetError> {
        if frame_idx >= self.frame_count {
            return Err(FastNetError::FrameOutOfRange {
                addr: (frame_idx as u64).saturating_mul(self.chunk_size as u64),
            });
        }
        Ok((frame_idx as u64) * (self.chunk_size as u64))
    }

    /// Validates that `addr` is an exact chunk-start offset inside this UMEM and returns its
    /// `frame_idx`.
    #[inline]
    pub const fn frame_index_of(&self, addr: u64) -> Result<u32, FastNetError> {
        let chunk = self.chunk_size as u64;
        if addr >= self.total_bytes() || (!self.unaligned_chunks && (addr % chunk) != 0) {
            return Err(FastNetError::FrameOutOfRange { addr });
        }
        Ok((addr / chunk) as u32)
    }
}

/// Pure sans-IO lock-free SPSC ring cursor matching Linux `AF_XDP`'s wrapping `u32`
/// producer/consumer arithmetic and `XDP_RING_NEED_WAKEUP` flag.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct SpscRingCursor {
    producer: u32,
    consumer: u32,
    size: u32,
    mask: u32,
    flags: u32,
}

impl SpscRingCursor {
    /// Creates an empty SPSC ring cursor of `size` entries (power of two >= 2) starting at `start`.
    #[inline]
    pub const fn try_new(size: u32, start: u32) -> Result<Self, FastNetError> {
        if size < 2 || !size.is_power_of_two() {
            return Err(FastNetError::InvalidRingCapacity { cap: size as usize });
        }
        Ok(Self {
            producer: start,
            consumer: start,
            size,
            mask: size - 1,
            flags: 0,
        })
    }

    /// Number of occupied slots currently in the ring (wrap-safe across `u32::MAX`).
    #[inline]
    #[must_use]
    pub const fn len(&self) -> u32 {
        self.producer.wrapping_sub(self.consumer)
    }

    /// Number of free slots available for producing.
    #[inline]
    #[must_use]
    pub const fn free(&self) -> u32 {
        self.size.wrapping_sub(self.len())
    }

    /// Whether the ring is empty.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.producer == self.consumer
    }

    /// Whether the ring is full.
    #[inline]
    #[must_use]
    pub const fn is_full(&self) -> bool {
        self.len() == self.size
    }

    /// Raw producer index.
    #[inline]
    #[must_use]
    pub const fn producer(&self) -> u32 {
        self.producer
    }

    /// Raw consumer index.
    #[inline]
    #[must_use]
    pub const fn consumer(&self) -> u32 {
        self.consumer
    }

    /// Ring array index for a monotonic wrapping counter.
    #[inline]
    #[must_use]
    pub const fn slot(&self, counter: u32) -> usize {
        (counter & self.mask) as usize
    }

    /// Whether the kernel set `XDP_RING_NEED_WAKEUP` requiring a `poll()`/`sendto()` kick.
    #[inline]
    #[must_use]
    pub const fn need_wakeup(&self) -> bool {
        (self.flags & XDP_RING_NEED_WAKEUP) != 0
    }

    /// Updates the `XDP_RING_NEED_WAKEUP` bit on this ring's shared flags word.
    #[inline]
    pub const fn set_need_wakeup(&mut self, need: bool) {
        if need {
            self.flags |= XDP_RING_NEED_WAKEUP;
        } else {
            self.flags &= !XDP_RING_NEED_WAKEUP;
        }
    }

    /// Reserves `count` producer slots and returns the starting producer counter, or `None` if full.
    #[inline]
    pub const fn reserve_produce(&self, count: u32) -> Option<u32> {
        if count <= self.free() { Some(self.producer) } else { None }
    }

    /// Publishes `count` previously written slots.
    #[inline]
    pub const fn commit_produce(&mut self, count: u32) {
        self.producer = self.producer.wrapping_add(count);
    }

    /// Peeks up to `max` consumable slots, returning `(consumer_start, available)`.
    #[inline]
    #[must_use]
    pub const fn peek_consume(&self, max: u32) -> (u32, u32) {
        let avail = self.len();
        let take = if avail < max { avail } else { max };
        (self.consumer, take)
    }

    /// Releases `count` consumed slots back to the producer.
    #[inline]
    pub const fn release_consume(&mut self, count: u32) {
        self.consumer = self.consumer.wrapping_add(count);
    }
}

/// Pure `#![no_std]` sans-IO `AF_XDP` 4-ring state machine (Fill, Completion, RX, TX) over
/// `blaze_sys::linux_net_abi::XdpDesc` and [`UmemSlabSpec`].
///
/// Zero heap allocations; all four descriptor rings live inline in fixed arrays of power-of-two
/// capacity `RING_CAP`. Drives both live kernel-mapped ring arithmetic and deterministic
/// zero-copy frame-conservation simulation (Rule 43).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct AfXdpRingState<const RING_CAP: usize> {
    umem: UmemSlabSpec,
    ifindex: u32,
    queue_id: u32,
    bind_flags: u16,
    fill_cursor: SpscRingCursor,
    comp_cursor: SpscRingCursor,
    rx_cursor: SpscRingCursor,
    tx_cursor: SpscRingCursor,
    fill_addrs: [u64; RING_CAP],
    comp_addrs: [u64; RING_CAP],
    rx_descs: [XdpDesc; RING_CAP],
    tx_descs: [XdpDesc; RING_CAP],
}

impl<const RING_CAP: usize> AfXdpRingState<RING_CAP> {
    /// Creates an empty `AF_XDP` 4-ring state machine bound to `(ifindex, queue_id)`.
    pub const fn try_new(
        umem: UmemSlabSpec,
        ifindex: u32,
        queue_id: u32,
        bind_flags: u16,
    ) -> Result<Self, FastNetError> {
        Self::try_new_at_cursor(umem, ifindex, queue_id, bind_flags, 0)
    }

    /// Creates a verified zero-copy `AF_XDP` 4-ring state machine gated on an
    /// [`HwFlowSteeringProof`] (ASPLOS '26, Rule 3):
    /// - Refuses `XDP_COPY` or missing `XDP_ZEROCOPY` with [`FastNetError::AfXdpCopyModeRefused`].
    /// - Refuses `queue_id >= proof.rx_queue_count()`.
    pub const fn try_new_verified(
        umem: UmemSlabSpec,
        proof: HwFlowSteeringProof,
        queue_id: u32,
        bind_flags: u16,
    ) -> Result<Self, FastNetError> {
        if (bind_flags & XDP_COPY) != 0 || (bind_flags & XDP_ZEROCOPY) == 0 {
            return Err(FastNetError::AfXdpCopyModeRefused);
        }
        let max_q = proof.rx_queue_count();
        if queue_id >= (max_q as u32) {
            return Err(FastNetError::InvalidRssTargetQueue {
                target_rx_queue: queue_id as u16,
                num_rx_queues: max_q,
            });
        }
        Self::try_new(umem, proof.ifindex(), queue_id, bind_flags)
    }

    /// Creates an empty `AF_XDP` 4-ring state machine with all four SPSC ring cursors initialized
    /// to `initial_cursor` (enabling deterministic `u32::MAX` wrap-around testing).
    pub const fn try_new_at_cursor(
        umem: UmemSlabSpec,
        ifindex: u32,
        queue_id: u32,
        bind_flags: u16,
        initial_cursor: u32,
    ) -> Result<Self, FastNetError> {
        if RING_CAP < 2 || !RING_CAP.is_power_of_two() || RING_CAP > (u32::MAX as usize) {
            return Err(FastNetError::InvalidRingCapacity { cap: RING_CAP });
        }
        let size = RING_CAP as u32;
        let Ok(fill_cursor) = SpscRingCursor::try_new(size, initial_cursor) else {
            return Err(FastNetError::InvalidRingCapacity { cap: RING_CAP });
        };
        let Ok(comp_cursor) = SpscRingCursor::try_new(size, initial_cursor) else {
            return Err(FastNetError::InvalidRingCapacity { cap: RING_CAP });
        };
        let Ok(rx_cursor) = SpscRingCursor::try_new(size, initial_cursor) else {
            return Err(FastNetError::InvalidRingCapacity { cap: RING_CAP });
        };
        let Ok(tx_cursor) = SpscRingCursor::try_new(size, initial_cursor) else {
            return Err(FastNetError::InvalidRingCapacity { cap: RING_CAP });
        };
        Ok(Self {
            umem,
            ifindex,
            queue_id,
            bind_flags,
            fill_cursor,
            comp_cursor,
            rx_cursor,
            tx_cursor,
            fill_addrs: [0; RING_CAP],
            comp_addrs: [0; RING_CAP],
            rx_descs: [XdpDesc { addr: 0, len: 0, options: 0 }; RING_CAP],
            tx_descs: [XdpDesc { addr: 0, len: 0, options: 0 }; RING_CAP],
        })
    }

    /// Returns the `struct sockaddr_xdp` ready for `blaze_sys::linux::xdp::bind_xdp`.
    #[inline]
    #[must_use]
    pub const fn sockaddr(&self) -> SockaddrXdp {
        SockaddrXdp {
            sxdp_family: AF_XDP as u16,
            sxdp_flags: self.bind_flags,
            sxdp_ifindex: self.ifindex,
            sxdp_queue_id: self.queue_id,
            sxdp_shared_umem_fd: 0,
        }
    }

    /// Validated UMEM specification for this socket.
    #[inline]
    #[must_use]
    pub const fn umem(&self) -> &UmemSlabSpec {
        &self.umem
    }

    /// Current occupancy of Fill, RX, TX, and Completion rings.
    #[inline]
    #[must_use]
    pub const fn fill_len(&self) -> u32 {
        self.fill_cursor.len()
    }
    #[inline]
    #[must_use]
    pub const fn rx_len(&self) -> u32 {
        self.rx_cursor.len()
    }
    #[inline]
    #[must_use]
    pub const fn tx_len(&self) -> u32 {
        self.tx_cursor.len()
    }
    #[inline]
    #[must_use]
    pub const fn comp_len(&self) -> u32 {
        self.comp_cursor.len()
    }

    /// Whether the kernel requests a wakeup kick (`poll`) for the Fill/RX ring.
    #[inline]
    #[must_use]
    pub const fn fill_needs_wakeup(&self) -> bool {
        self.fill_cursor.need_wakeup()
    }

    /// Whether the kernel requests a wakeup kick (`sendto`) for the TX ring.
    #[inline]
    #[must_use]
    pub const fn tx_needs_wakeup(&self) -> bool {
        self.tx_cursor.need_wakeup()
    }

    /// Updates the `XDP_RING_NEED_WAKEUP` flag on the Fill ring.
    #[inline]
    pub const fn set_fill_need_wakeup(&mut self, need: bool) {
        self.fill_cursor.set_need_wakeup(need);
    }

    /// Updates the `XDP_RING_NEED_WAKEUP` flag on the TX ring.
    #[inline]
    pub const fn set_tx_need_wakeup(&mut self, need: bool) {
        self.tx_cursor.set_need_wakeup(need);
    }

    /// User → Kernel: posts one validated UMEM frame address to the Fill ring for NIC RX DMA.
    pub fn fill_push(&mut self, frame_addr: u64) -> Result<(), FastNetError> {
        let _ = self.umem.frame_index_of(frame_addr)?;
        let Some(idx) = self.fill_cursor.reserve_produce(1) else {
            return Err(FastNetError::RingFull);
        };
        let slot = self.fill_cursor.slot(idx);
        if let Some(cell) = self.fill_addrs.get_mut(slot) {
            *cell = frame_addr;
        }
        self.fill_cursor.commit_produce(1);
        Ok(())
    }

    /// Kernel → User: consumes one received [`XdpDesc`] from the RX ring.
    pub fn rx_pop(&mut self) -> Option<XdpDesc> {
        let (idx, avail) = self.rx_cursor.peek_consume(1);
        if avail == 0 {
            return None;
        }
        let slot = self.rx_cursor.slot(idx);
        let desc = self.rx_descs.get(slot).copied()?;
        self.rx_cursor.release_consume(1);
        Some(desc)
    }

    /// User → Kernel: submits one validated [`XdpDesc`] packet descriptor to the TX ring.
    pub fn tx_push(&mut self, desc: XdpDesc) -> Result<(), FastNetError> {
        let _ = self.umem.frame_index_of(desc.addr)?;
        let max_payload = self.umem.max_payload_bytes();
        if desc.len == 0 || desc.len > max_payload {
            return Err(FastNetError::PacketExceedsChunk { len: desc.len, max_payload });
        }
        let Some(idx) = self.tx_cursor.reserve_produce(1) else {
            return Err(FastNetError::RingFull);
        };
        let slot = self.tx_cursor.slot(idx);
        if let Some(cell) = self.tx_descs.get_mut(slot) {
            *cell = desc;
        }
        self.tx_cursor.commit_produce(1);
        Ok(())
    }

    /// Kernel → User: reclaims one completed TX UMEM frame address from the Completion ring.
    pub fn comp_pop(&mut self) -> Option<u64> {
        let (idx, avail) = self.comp_cursor.peek_consume(1);
        if avail == 0 {
            return None;
        }
        let slot = self.comp_cursor.slot(idx);
        let addr = self.comp_addrs.get(slot).copied()?;
        self.comp_cursor.release_consume(1);
        Some(addr)
    }

    /// NIC DMA RX transition: takes one free frame from the Fill ring and publishes an [`XdpDesc`]
    /// into the RX ring. Fails with `RingEmpty` if Fill is empty or `RingFull` if RX is full.
    pub fn nic_rx_deliver(
        &mut self,
        payload_len: u32,
        options: u32,
    ) -> Result<XdpDesc, FastNetError> {
        let max_payload = self.umem.max_payload_bytes();
        if payload_len == 0 || payload_len > max_payload {
            return Err(FastNetError::PacketExceedsChunk { len: payload_len, max_payload });
        }
        let (fill_idx, fill_avail) = self.fill_cursor.peek_consume(1);
        if fill_avail == 0 {
            self.fill_cursor.set_need_wakeup(true);
            return Err(FastNetError::RingEmpty);
        }
        let Some(rx_idx) = self.rx_cursor.reserve_produce(1) else {
            return Err(FastNetError::RingFull);
        };
        let fill_slot = self.fill_cursor.slot(fill_idx);
        let addr = self.fill_addrs.get(fill_slot).copied().unwrap_or(0);
        let desc = XdpDesc { addr, len: payload_len, options };
        let rx_slot = self.rx_cursor.slot(rx_idx);
        if let Some(cell) = self.rx_descs.get_mut(rx_slot) {
            *cell = desc;
        }
        self.fill_cursor.release_consume(1);
        self.rx_cursor.commit_produce(1);
        Ok(desc)
    }

    /// NIC DMA TX completion transition: drains one [`XdpDesc`] from the TX ring and returns its
    /// UMEM frame address to the Completion ring.
    pub fn nic_tx_complete(&mut self) -> Option<XdpDesc> {
        let (tx_idx, tx_avail) = self.tx_cursor.peek_consume(1);
        if tx_avail == 0 {
            self.tx_cursor.set_need_wakeup(true);
            return None;
        }
        let comp_idx = self.comp_cursor.reserve_produce(1)?;
        let tx_slot = self.tx_cursor.slot(tx_idx);
        let desc = self.tx_descs.get(tx_slot).copied()?;
        let comp_slot = self.comp_cursor.slot(comp_idx);
        if let Some(cell) = self.comp_addrs.get_mut(comp_slot) {
            *cell = desc.addr;
        }
        self.tx_cursor.release_consume(1);
        self.comp_cursor.commit_produce(1);
        Some(desc)
    }
}

// ============================================================================
// Part 3: `IoUringUdpConfig`, Linux 6.15+ ZCRX Spec & UDP GSO/GRO Batchers
// ============================================================================

/// Configuration for Linux 6.15+ `io_uring` zero-copy RX (`IORING_REGISTER_ZCRX_IFQ` +
/// `IORING_OP_RECV_ZC`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct ZcrxConfig {
    /// Network interface index (`if_nametoindex`).
    pub if_idx: u32,
    /// Dedicated NIC hardware RX queue index bound to this ring.
    pub if_rxq: u32,
    /// Power-of-two refill queue entries (`rq_entries`).
    pub rq_entries: u32,
    /// Page-aligned virtual address of the receive buffer area (`0` when `dmabuf_fd` is `Some`).
    pub area_addr: u64,
    /// Page-aligned byte length of the receive buffer area.
    pub area_len: u64,
    /// Optional DMA-BUF file descriptor for device / GPU-direct zero-copy RX.
    pub dmabuf_fd: Option<u32>,
}

impl ZcrxConfig {
    /// Validates alignment and power-of-two constraints required by `IORING_REGISTER_ZCRX_IFQ`.
    pub const fn validate(&self) -> Result<(), FastNetError> {
        if self.rq_entries < 2 || !self.rq_entries.is_power_of_two() {
            return Err(FastNetError::InvalidZcrxConfig);
        }
        if self.area_len == 0 || (self.area_len & (PAGE_ALIGN_4K - 1)) != 0 {
            return Err(FastNetError::InvalidZcrxConfig);
        }
        match self.dmabuf_fd {
            Some(_) => {
                if self.area_addr != 0 {
                    return Err(FastNetError::InvalidZcrxConfig);
                }
            }
            None => {
                if self.area_addr == 0 || (self.area_addr & (PAGE_ALIGN_4K - 1)) != 0 {
                    return Err(FastNetError::InvalidZcrxConfig);
                }
            }
        }
        Ok(())
    }

    /// Builds `struct io_uring_zcrx_area_reg` ([`ZcrxAreaReg`]).
    #[inline]
    #[must_use]
    pub const fn to_area_reg(&self) -> ZcrxAreaReg {
        let (flags, dmabuf_fd) = match self.dmabuf_fd {
            Some(fd) => (IORING_ZCRX_AREA_DMABUF, fd),
            None => (0, 0),
        };
        ZcrxAreaReg {
            addr: self.area_addr,
            len: self.area_len,
            rq_area_token: 0,
            flags,
            dmabuf_fd,
            resv2: [0; 2],
        }
    }

    /// Builds `struct io_uring_zcrx_ifq_reg` ([`ZcrxIfqReg`]) pointing to `area_ptr` and `region_ptr`.
    #[inline]
    #[must_use]
    pub const fn to_ifq_reg(&self, area_ptr: u64, region_ptr: u64) -> ZcrxIfqReg {
        ZcrxIfqReg {
            if_idx: self.if_idx,
            if_rxq: self.if_rxq,
            rq_entries: self.rq_entries,
            flags: 0,
            area_ptr,
            region_ptr,
            offsets: ZcrxOffsets { head: 0, tail: 0, rqes: 0, resv2: 0, resv: [0; 2] },
            zcrx_id: 0,
            resv2: 0,
            resv: [0; 3],
        }
    }
}

/// Typed `io_uring` UDP datapath configuration combining `SEND_ZC`, `UDP_SEGMENT` (GSO),
/// `UDP_GRO`, `SQPOLL`, multishot `recvmsg`, and Linux 6.15+ `ZCRX`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct IoUringUdpConfig {
    /// Submission queue ring entries (power of two >= 2).
    pub sq_entries: u32,
    /// Completion queue ring entries (power of two >= `sq_entries`).
    pub cq_entries: u32,
    /// Enable kernel submission-queue polling thread (`IORING_SETUP_SQPOLL`).
    pub sq_poll: bool,
    /// `sq_thread_idle` timeout in milliseconds when `sq_poll` is enabled.
    pub sq_thread_idle_ms: u32,
    /// Enable `IORING_OP_SEND_ZC` (`47`) zero-copy TX.
    pub send_zc: bool,
    /// Enable multishot `IORING_OP_RECVMSG` (`10` + `IORING_RECV_MULTISHOT`).
    pub recvmsg_multishot: bool,
    /// Default `UDP_SEGMENT` (`103`) GSO segment size in bytes (`0` disables GSO).
    pub udp_gso_segment_bytes: u16,
    /// Enable `UDP_GRO` (`104`) coalesced receive offload.
    pub udp_gro: bool,
    /// Optional Linux 6.15+ zero-copy RX interface queue configuration.
    pub zc_rx: Option<ZcrxConfig>,
}

impl IoUringUdpConfig {
    /// Builds a hardware-matched [`IoUringUdpConfig`] directly from a probed [`FastDatapathCap`].
    #[inline]
    #[must_use]
    pub const fn for_fast_cap(cap: &FastDatapathCap, zc_rx: Option<ZcrxConfig>) -> Self {
        Self {
            sq_entries: 256,
            cq_entries: 512,
            sq_poll: cap.sq_poll,
            sq_thread_idle_ms: if cap.sq_poll { 5 } else { 0 },
            send_zc: cap.send_zc,
            recvmsg_multishot: cap.recvmsg_multishot,
            udp_gso_segment_bytes: if cap.udp_gso { 1200 } else { 0 },
            udp_gro: cap.udp_gro,
            zc_rx: if cap.zc_rx { zc_rx } else { None },
        }
    }

    /// Validates all ring sizes, GSO segment bounds, and ZCRX invariants.
    pub const fn validate(&self) -> Result<(), FastNetError> {
        if self.sq_entries < 2
            || !self.sq_entries.is_power_of_two()
            || self.cq_entries < self.sq_entries
            || !self.cq_entries.is_power_of_two()
        {
            return Err(FastNetError::InvalidUringSize {
                sq_entries: self.sq_entries,
                cq_entries: self.cq_entries,
            });
        }
        if self.udp_gso_segment_bytes > MAX_UDP_GSO_SEGMENT_BYTES {
            return Err(FastNetError::InvalidGsoSegmentSize {
                segment_size: self.udp_gso_segment_bytes,
            });
        }
        if let Some(ref zc) = self.zc_rx {
            if let Err(e) = zc.validate() {
                return Err(e);
            }
        }
        Ok(())
    }

    /// Computes exact Linux `io_uring_params.flags` bits (`IORING_SETUP_*`).
    ///
    /// Note: Linux rejects `IORING_SETUP_SQPOLL | IORING_SETUP_DEFER_TASKRUN` together (`EINVAL`),
    /// so `DEFER_TASKRUN` is set only when `sq_poll == false`.
    #[inline]
    #[must_use]
    pub const fn setup_flags_bits(&self) -> u32 {
        let mut bits = SETUP_CQ_SIZE | SETUP_SUBMIT_ALL | SETUP_SINGLE_ISSUER;
        if self.sq_poll {
            bits |= SETUP_SQ_POLL;
        } else {
            bits |= SETUP_DEFER_TASKRUN;
        }
        bits
    }

    /// Selected TX submission opcode (`OP_SEND_ZC = 47` when `send_zc`, else `OP_SENDMSG = 26`).
    #[inline]
    #[must_use]
    pub const fn send_opcode(&self) -> u8 {
        if self.send_zc { OP_SEND_ZC } else { OP_SENDMSG }
    }

    /// Selected RX `(opcode, ioprio)` pair:
    /// - `(IORING_OP_RECV_ZC = 57, 0)` when `zc_rx.is_some()`
    /// - `(OP_RECVMSG_MULTISHOT = 10, IORING_RECV_MULTISHOT = 2)` when `recvmsg_multishot`
    /// - `(OP_RECVMSG = 10, 0)` otherwise
    #[inline]
    #[must_use]
    pub const fn recv_opcode_and_ioprio(&self) -> (u8, u16) {
        if self.zc_rx.is_some() {
            (IORING_OP_RECV_ZC, 0)
        } else if self.recvmsg_multishot {
            (OP_RECVMSG_MULTISHOT, IORING_RECV_MULTISHOT)
        } else {
            (OP_RECVMSG, 0)
        }
    }

    /// Builds [`ZcrxAreaReg`] when Linux 6.15+ ZCRX is configured.
    #[inline]
    #[must_use]
    pub const fn build_zcrx_area_reg(&self) -> Option<ZcrxAreaReg> {
        match &self.zc_rx {
            Some(zc) => Some(zc.to_area_reg()),
            None => None,
        }
    }

    /// Builds [`ZcrxIfqReg`] when Linux 6.15+ ZCRX is configured.
    #[inline]
    #[must_use]
    pub const fn build_zcrx_ifq_reg(&self, area_ptr: u64, region_ptr: u64) -> Option<ZcrxIfqReg> {
        match &self.zc_rx {
            Some(zc) => Some(zc.to_ifq_reg(area_ptr, region_ptr)),
            None => None,
        }
    }

    /// Plans a single `UDP_SEGMENT` GSO send batch for `total_payload_bytes`.
    #[inline]
    pub const fn plan_gso_batch(
        &self,
        total_payload_bytes: usize,
    ) -> Result<UdpGsoBatch, FastNetError> {
        UdpGsoBatch::plan(total_payload_bytes, self.udp_gso_segment_bytes)
    }

    /// Routes a payload of `payload_bytes` through the measured VLDB '26 / ASPLOS '26 / HotOS '25
    /// [`IoUringPathPolicy`] 1 KiB and 13 KiB crossovers using this configuration's offloads.
    #[inline]
    #[must_use]
    pub const fn route_payload(&self, payload_bytes: usize) -> IoUringPathPolicy {
        IoUringPathPolicy::select_for_offloads(
            payload_bytes,
            self.send_zc,
            self.zc_rx.is_some(),
            self.recvmsg_multishot,
        )
    }
}

/// Measured payload-size regime for [`IoUringPathPolicy`] (VLDB '26 + ASPLOS '26 + HotOS '25).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum IoUringPayloadTier {
    /// `< 1 KiB`: plain `io_uring` + multishot recv + `DEFER_TASKRUN + NAPI` (beats `SQPOLL`,
    /// eliminates 14–21% cross-chiplet IRQ tax, avoids `SEND_ZC` / `zcrx` buffer overhead).
    SmallCopyDeferNapi,
    /// `1 KiB .. 13 KiB`: `SEND_ZC` + registered buffers + `zcrx` multishot.
    MediumZeroCopyMultishot,
    /// `>= 13 KiB`: `SEND_ZC` + registered buffers + `zcrx` single-shot (~3.5× fewer cycles/byte,
    /// sustains 400 Gbps on 16 cores).
    LargeZeroCopySingleShot,
}

/// Selected `io_uring` TX submission strategy under [`IoUringPathPolicy`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum IoUringTxMode {
    /// Plain `IORING_OP_SENDMSG` (`26`): lowest latency below 1 KiB (no ZC notification CQE).
    PlainSendMsg,
    /// Zero-copy `IORING_OP_SEND_ZC` (`47`) backed by registered fixed buffers.
    SendZcRegistered,
}

/// Selected `io_uring` RX submission strategy under [`IoUringPathPolicy`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum IoUringRxMode {
    /// Multishot `IORING_OP_RECVMSG` (`10` + `IORING_RECV_MULTISHOT`) over provided buffer ring.
    MultishotRecvMsg,
    /// Linux 6.15+ `IORING_OP_RECV_ZC` (`57`) multishot (`1 KiB .. 13 KiB`).
    ZcrxMultishot,
    /// Linux 6.15+ `IORING_OP_RECV_ZC` (`57`) single-shot (`>= 13 KiB`, 3.5× fewer cycles/byte).
    ZcrxSingleShot,
    /// Single-shot `IORING_OP_RECVMSG` (`10`) when kernel lacks both `zcrx` and multishot.
    SingleShotRecvMsg,
}

/// Completion / taskrun polling strategy for [`IoUringPathPolicy`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum IoUringCompletionMode {
    /// `IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_SINGLE_ISSUER` paired with `IORING_REGISTER_NAPI`
    /// busy polling: beats `SQPOLL` and eliminates 14–21% cross-chiplet IRQ migration overhead.
    DeferTaskrunNapi { napi_busy_poll_us: u32 },
}

/// Measured 1 KiB / 13 KiB payload-crossover routing policy for Linux `io_uring`
/// (VLDB '26 + ASPLOS '26 + HotOS '25).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct IoUringPathPolicy {
    /// Selected payload-size regime (`< 1 KiB`, `1..13 KiB`, or `>= 13 KiB`).
    pub payload_tier: IoUringPayloadTier,
    /// Selected TX submission path (`PlainSendMsg` vs `SendZcRegistered`).
    pub tx_mode: IoUringTxMode,
    /// Selected RX submission path (`MultishotRecvMsg`, `ZcrxMultishot`, or `ZcrxSingleShot`).
    pub rx_mode: IoUringRxMode,
    /// Selected completion/NAPI mode (`DEFER_TASKRUN + NAPI`, never `SQPOLL`).
    pub completion_mode: IoUringCompletionMode,
    /// Whether pre-registered fixed buffers (`IORING_REGISTER_BUFFERS`) are used.
    pub use_registered_buffers: bool,
    /// Exact `io_uring_params.flags` bitmask (`DEFER_TASKRUN | SINGLE_ISSUER | SUBMIT_ALL | CQ_SIZE`).
    pub setup_flags: u32,
}

impl IoUringPathPolicy {
    /// Selects the optimal `io_uring` datapath policy for `payload_bytes` given probed host
    /// capabilities [`FastDatapathCap`].
    #[inline]
    #[must_use]
    pub const fn select(payload_bytes: usize, cap: &FastDatapathCap) -> Self {
        Self::select_for_offloads(payload_bytes, cap.send_zc, cap.zc_rx, cap.recvmsg_multishot)
    }

    /// Selects the optimal `io_uring` datapath policy directly from offload flags.
    #[inline]
    #[must_use]
    pub const fn select_for_offloads(
        payload_bytes: usize,
        send_zc: bool,
        zc_rx: bool,
        recvmsg_multishot: bool,
    ) -> Self {
        let setup_flags =
            SETUP_CQ_SIZE | SETUP_SUBMIT_ALL | SETUP_SINGLE_ISSUER | SETUP_DEFER_TASKRUN;
        let completion_mode = IoUringCompletionMode::DeferTaskrunNapi {
            napi_busy_poll_us: IOURING_DEFAULT_NAPI_BUSY_POLL_US,
        };

        if payload_bytes < IOURING_ZC_CROSSOVER_BYTES {
            // < 1 KiB: plain io_uring + multishot recv + DEFER_TASKRUN + NAPI.
            // Avoids SEND_ZC notification CQE & zcrx buffer overhead, beats SQPOLL.
            let rx_mode = if recvmsg_multishot {
                IoUringRxMode::MultishotRecvMsg
            } else {
                IoUringRxMode::SingleShotRecvMsg
            };
            Self {
                payload_tier: IoUringPayloadTier::SmallCopyDeferNapi,
                tx_mode: IoUringTxMode::PlainSendMsg,
                rx_mode,
                completion_mode,
                use_registered_buffers: false,
                setup_flags,
            }
        } else if payload_bytes < IOURING_ZCRX_SINGLESHOT_MIN_BYTES {
            // 1 KiB .. 13 KiB: SEND_ZC + registered buffers + zcrx multishot.
            let tx_mode =
                if send_zc { IoUringTxMode::SendZcRegistered } else { IoUringTxMode::PlainSendMsg };
            let rx_mode = if zc_rx {
                IoUringRxMode::ZcrxMultishot
            } else if recvmsg_multishot {
                IoUringRxMode::MultishotRecvMsg
            } else {
                IoUringRxMode::SingleShotRecvMsg
            };
            Self {
                payload_tier: IoUringPayloadTier::MediumZeroCopyMultishot,
                tx_mode,
                rx_mode,
                completion_mode,
                use_registered_buffers: send_zc || zc_rx,
                setup_flags,
            }
        } else {
            // >= 13 KiB: SEND_ZC + registered buffers + zcrx single-shot (3.5x fewer cycles/byte).
            let tx_mode =
                if send_zc { IoUringTxMode::SendZcRegistered } else { IoUringTxMode::PlainSendMsg };
            let rx_mode = if zc_rx {
                IoUringRxMode::ZcrxSingleShot
            } else if recvmsg_multishot {
                IoUringRxMode::MultishotRecvMsg
            } else {
                IoUringRxMode::SingleShotRecvMsg
            };
            Self {
                payload_tier: IoUringPayloadTier::LargeZeroCopySingleShot,
                tx_mode,
                rx_mode,
                completion_mode,
                use_registered_buffers: send_zc || zc_rx,
                setup_flags,
            }
        }
    }

    /// Exact TX `io_uring` submission opcode (`OP_SEND_ZC = 47` or `OP_SENDMSG = 26`).
    #[inline]
    #[must_use]
    pub const fn send_opcode(&self) -> u8 {
        match self.tx_mode {
            IoUringTxMode::PlainSendMsg => OP_SENDMSG,
            IoUringTxMode::SendZcRegistered => OP_SEND_ZC,
        }
    }

    /// Exact RX `(opcode, sqe.ioprio)` pair matching this policy's receive mode.
    #[inline]
    #[must_use]
    pub const fn recv_opcode_and_ioprio(&self) -> (u8, u16) {
        match self.rx_mode {
            IoUringRxMode::MultishotRecvMsg => (OP_RECVMSG_MULTISHOT, IORING_RECV_MULTISHOT),
            IoUringRxMode::ZcrxMultishot => (IORING_OP_RECV_ZC, IORING_RECV_MULTISHOT),
            IoUringRxMode::ZcrxSingleShot => (IORING_OP_RECV_ZC, 0),
            IoUringRxMode::SingleShotRecvMsg => (OP_RECVMSG, 0),
        }
    }

    /// Returns `true` when `IORING_SETUP_DEFER_TASKRUN` is enabled (always `true` for this policy).
    #[inline]
    #[must_use]
    pub const fn uses_defer_taskrun(&self) -> bool {
        (self.setup_flags & SETUP_DEFER_TASKRUN) != 0
    }

    /// Returns `true` when `IORING_SETUP_SQPOLL` is enabled (always `false`; `DEFER_TASKRUN + NAPI`
    /// strictly beats `SQPOLL` and avoids cross-chiplet IRQ bounces).
    #[inline]
    #[must_use]
    pub const fn uses_sq_poll(&self) -> bool {
        (self.setup_flags & SETUP_SQ_POLL) != 0
    }

    /// Returns the configured NAPI busy-poll budget in microseconds.
    #[inline]
    #[must_use]
    pub const fn napi_busy_poll_us(&self) -> u32 {
        match self.completion_mode {
            IoUringCompletionMode::DeferTaskrunNapi { napi_busy_poll_us } => napi_busy_poll_us,
        }
    }
}

impl Show for IoUringPathPolicy {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let tier_str = match self.payload_tier {
            IoUringPayloadTier::SmallCopyDeferNapi => "SmallCopyDeferNapi(<1KiB)",
            IoUringPayloadTier::MediumZeroCopyMultishot => "MediumZeroCopyMultishot(1..13KiB)",
            IoUringPayloadTier::LargeZeroCopySingleShot => "LargeZeroCopySingleShot(>=13KiB)",
        };
        out.str("IoUringPathPolicy(")
            .str(tier_str)
            .str(", send_op=")
            .int(self.send_opcode())
            .str(", reg_bufs=")
            .str(if self.use_registered_buffers { "true" } else { "false" })
            .str(", napi_us=")
            .int(self.napi_busy_poll_us())
            .byte(b')');
    }
}

/// Pure sans-IO `UDP_SEGMENT` (`103`) GSO batch plan for one `sendmsg` / `IORING_OP_SEND_ZC`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct UdpGsoBatch {
    /// Segment size in bytes attached via `SOL_UDP` / `UDP_SEGMENT` cmsg.
    pub segment_size: u16,
    /// Number of wire UDP datagrams emitted by the NIC/kernel from this single submission.
    pub datagram_count: u8,
    /// Byte length of the final datagram (`<= segment_size`).
    pub last_segment_bytes: u16,
    /// Total coalesced payload bytes across all segments.
    pub total_bytes: usize,
    /// Control-message level (`SOL_UDP = 17`).
    pub cmsg_level: i32,
    /// Control-message type (`UDP_SEGMENT = 103`).
    pub cmsg_type: i32,
    /// Whether `UDP_SEGMENT` cmsg is needed (`datagram_count > 1`).
    pub use_gso_cmsg: bool,
}

impl UdpGsoBatch {
    /// Plans a `UDP_SEGMENT` GSO batch enforcing Linux's 64-segment limit.
    pub const fn plan(
        total_payload_bytes: usize,
        segment_size: u16,
    ) -> Result<Self, FastNetError> {
        if total_payload_bytes == 0 {
            return Err(FastNetError::ZeroLengthPayload);
        }
        if segment_size == 0 || segment_size > MAX_UDP_GSO_SEGMENT_BYTES {
            return Err(FastNetError::InvalidGsoSegmentSize { segment_size });
        }
        let seg = segment_size as usize;
        let full = total_payload_bytes / seg;
        let rem = total_payload_bytes % seg;
        let count = if rem == 0 { full } else { full + 1 };
        if count > MAX_UDP_GSO_SEGMENTS {
            return Err(FastNetError::GsoTooManySegments {
                segments: count,
                max_segments: MAX_UDP_GSO_SEGMENTS,
            });
        }
        let last_segment_bytes = if rem == 0 { segment_size } else { rem as u16 };
        Ok(Self {
            segment_size,
            datagram_count: count as u8,
            last_segment_bytes,
            total_bytes: total_payload_bytes,
            cmsg_level: SOL_UDP,
            cmsg_type: UDP_SEGMENT,
            use_gso_cmsg: count > 1,
        })
    }
}

/// Zero-copy iterator splitting a `UDP_GRO` (`104`) coalesced receive buffer into individual
/// wire datagrams without heap allocation.
#[derive(Clone, Copy)]
pub struct UdpGroSliceIter<'a> {
    remaining: &'a [u8],
    gro_segment_bytes: usize,
}

impl<'a> UdpGroSliceIter<'a> {
    /// Socket option `(level, optname)` enabling `UDP_GRO` (`(SOL_UDP = 17, UDP_GRO = 104)`).
    pub const SOCKOPT: (i32, i32) = (SOL_UDP, UDP_GRO);

    /// Creates a zero-copy iterator over `coalesced` with `gro_segment_bytes` (`0` yields the
    /// whole buffer as one datagram).
    #[inline]
    #[must_use]
    pub const fn new(coalesced: &'a [u8], gro_segment_bytes: u16) -> Self {
        Self { remaining: coalesced, gro_segment_bytes: gro_segment_bytes as usize }
    }
}

impl<'a> Iterator for UdpGroSliceIter<'a> {
    type Item = &'a [u8];

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining.is_empty() {
            return None;
        }
        let step = if self.gro_segment_bytes == 0 || self.gro_segment_bytes >= self.remaining.len()
        {
            self.remaining.len()
        } else {
            self.gro_segment_bytes
        };
        let (head, tail) = self.remaining.split_at(step);
        self.remaining = tail;
        Some(head)
    }
}

// ============================================================================
// Part 4: `RdmaNativeEscape` (Bridging `bstd::hw` & `blaze_sys::linux::rdma`)
// ============================================================================

/// `mlx5` UAR / BlueFlame MMIO doorbell ownership policy (SMART, ASPLOS '24).
///
/// Sharing one `mlx5` UAR doorbell page across >32 cores hits a 74% host spinlock cliff.
/// [`DoorbellAffinity::PerThread`] assigns every worker thread its own lock-free BlueFlame
/// register / UAR doorbell slot.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum DoorbellAffinity {
    /// Dedicated lock-free per-thread UAR / BlueFlame MMIO doorbell (mandatory for `> 32` threads).
    PerThread,
    /// Shared UAR doorbell (permitted strictly up to `SMART_SHARED_DOORBELL_CLIFF_THREADS = 32`;
    /// refused above 32 threads to prevent the 74% spinlock cliff).
    SharedBounded,
}

impl Show for DoorbellAffinity {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::PerThread => {
                out.str("PerThread");
            }
            Self::SharedBounded => {
                out.str("SharedBounded");
            }
        }
    }
}

/// Per-WQE ConnectX `mlx5` transport classification under [`Mlx5SmartPolicy`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum Mlx5WqeTransport {
    /// All-MMIO BlueFlame inline write (`payload_bytes <= BLUEFLAME_INLINE_MAX_BYTES = 256`,
    /// zero PCIe DMA read, saving ~800 ns on CAS digest lookups).
    BlueFlameInlineMmio { payload_bytes: u16 },
    /// Registered [`MrRegion`] PCIe DMA transfer (`payload_bytes > blueflame_inline_max_bytes`).
    RegisteredDma { payload_bytes: u32 },
}

/// Dedicated per-thread `mlx5` UAR / BlueFlame MMIO doorbell assignment returned by
/// [`Mlx5SmartPolicy::doorbell_for_thread`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct ThreadDoorbellSlot {
    /// Worker thread index (`0..worker_threads`).
    pub thread_id: u16,
    /// Assigned UAR / BlueFlame doorbell index (distinct per thread under [`DoorbellAffinity::PerThread`]).
    pub uar_doorbell_id: u16,
    /// 64-byte aligned BlueFlame MMIO register byte offset.
    pub blueflame_reg_offset: u32,
    /// `true` when this thread owns its doorbell exclusively with zero spinlock contention.
    pub lock_free: bool,
}

/// SMART (ASPLOS '24) + BlueFlame MMIO submission policy for [`FastDatapathTier::BareMetalMlx5Dv`].
///
/// Combines:
/// 1. Per-thread doorbell assignment ([`DoorbellAffinity::PerThread`]) eliminating the >32-core
///    74% UAR spinlock contention cliff,
/// 2. Bounded in-flight WQE depth (`max_inflight_wqes`) preventing RNIC WQE-cache thrashing, and
/// 3. All-MMIO BlueFlame inline threshold (`BLUEFLAME_INLINE_MAX_BYTES = 256`) eliminating PCIe
///    DMA reads on small payloads (~800 ns saved on CAS digest lookups).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct Mlx5SmartPolicy {
    /// Doorbell affinity policy (forced lock-free per-thread beyond 32 cores).
    pub doorbell_affinity: DoorbellAffinity,
    /// Total worker threads provisioned (`>= 1`).
    pub worker_threads: u16,
    /// Maximum concurrent in-flight WQEs per Queue Pair (`>= 1`).
    pub max_inflight_wqes: u16,
    /// All-MMIO BlueFlame inline threshold (`1..=BLUEFLAME_INLINE_MAX_BYTES = 256`).
    pub blueflame_inline_max_bytes: u16,
}

impl Mlx5SmartPolicy {
    /// Canonical SMART + BlueFlame policy for [`FastDatapathTier::BareMetalMlx5Dv`]:
    /// lock-free [`DoorbellAffinity::PerThread`], bounded `max_inflight_wqes`, and
    /// `BLUEFLAME_INLINE_MAX_BYTES = 256`.
    pub const fn for_bare_metal_mlx5(
        worker_threads: u16,
        max_inflight_wqes: u16,
    ) -> Result<Self, FastNetError> {
        Self::try_new(
            DoorbellAffinity::PerThread,
            worker_threads,
            max_inflight_wqes,
            BLUEFLAME_INLINE_MAX_BYTES,
        )
    }

    /// Validates and constructs an [`Mlx5SmartPolicy`], loudly refusing shared doorbells above
    /// `SMART_SHARED_DOORBELL_CLIFF_THREADS` (32) or inline limits above `BLUEFLAME_INLINE_MAX_BYTES` (256).
    pub const fn try_new(
        doorbell_affinity: DoorbellAffinity,
        worker_threads: u16,
        max_inflight_wqes: u16,
        blueflame_inline_max_bytes: u16,
    ) -> Result<Self, FastNetError> {
        if worker_threads == 0
            || max_inflight_wqes == 0
            || blueflame_inline_max_bytes == 0
            || blueflame_inline_max_bytes > BLUEFLAME_INLINE_MAX_BYTES
        {
            return Err(FastNetError::InvalidSmartPolicy { worker_threads, max_inflight_wqes });
        }
        if matches!(doorbell_affinity, DoorbellAffinity::SharedBounded)
            && worker_threads > SMART_SHARED_DOORBELL_CLIFF_THREADS
        {
            return Err(FastNetError::SharedDoorbellCliff {
                worker_threads,
                max_shared_threads: SMART_SHARED_DOORBELL_CLIFF_THREADS,
            });
        }
        Ok(Self {
            doorbell_affinity,
            worker_threads,
            max_inflight_wqes,
            blueflame_inline_max_bytes,
        })
    }

    /// Resolves the UAR / BlueFlame MMIO doorbell slot for `thread_id`.
    ///
    /// Under [`DoorbellAffinity::PerThread`], every thread receives a unique 64-byte aligned
    /// lock-free BlueFlame doorbell slot (`uar_doorbell_id == thread_id`).
    pub const fn doorbell_for_thread(
        &self,
        thread_id: u16,
    ) -> Result<ThreadDoorbellSlot, FastNetError> {
        if thread_id >= self.worker_threads {
            return Err(FastNetError::InvalidWorkerThread {
                thread_id,
                worker_threads: self.worker_threads,
            });
        }
        match self.doorbell_affinity {
            DoorbellAffinity::PerThread => Ok(ThreadDoorbellSlot {
                thread_id,
                uar_doorbell_id: thread_id,
                blueflame_reg_offset: (thread_id as u32) * (MLX5_BF_ALIGNMENT as u32),
                lock_free: true,
            }),
            DoorbellAffinity::SharedBounded => Ok(ThreadDoorbellSlot {
                thread_id,
                uar_doorbell_id: 0,
                blueflame_reg_offset: 0,
                lock_free: self.worker_threads == 1,
            }),
        }
    }

    /// Classifies a send payload into all-MMIO [`Mlx5WqeTransport::BlueFlameInlineMmio`]
    /// (`<= blueflame_inline_max_bytes`, default `256` B) vs [`Mlx5WqeTransport::RegisteredDma`]
    /// (`> 256` B).
    pub const fn classify_wqe(&self, payload_bytes: u32) -> Result<Mlx5WqeTransport, FastNetError> {
        if payload_bytes == 0 {
            return Err(FastNetError::ZeroLengthPayload);
        }
        if payload_bytes <= (self.blueflame_inline_max_bytes as u32) {
            Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: payload_bytes as u16 })
        } else {
            Ok(Mlx5WqeTransport::RegisteredDma { payload_bytes })
        }
    }

    /// Enforces SMART bounded WQE in-flight depth before staging `add_wqes` new WQEs.
    pub const fn admit_inflight(
        &self,
        current_inflight: u16,
        add_wqes: u16,
    ) -> Result<u16, FastNetError> {
        let requested = (current_inflight as u32) + (add_wqes as u32);
        if requested > (self.max_inflight_wqes as u32) {
            return Err(FastNetError::InflightWqeLimitExceeded {
                requested,
                max_inflight: self.max_inflight_wqes,
            });
        }
        Ok(requested as u16)
    }
}

impl Show for Mlx5SmartPolicy {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("Mlx5SmartPolicy(affinity=")
            .show(&self.doorbell_affinity)
            .str(", threads=")
            .int(self.worker_threads)
            .str(", max_inflight=")
            .int(self.max_inflight_wqes)
            .str(", bf_inline_max=")
            .int(self.blueflame_inline_max_bytes)
            .byte(b')');
    }
}

/// Hardware RDMA submission transport mode selected by [`RdmaNativeEscape`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum RdmaTransportMode {
    /// ConnectX `mlx5` BlueFlame write-combining MMIO inline send (`<= 256` B, zero PCIe DMA read).
    Mlx5BlueFlame { max_inline_bytes: u16 },
    /// ConnectX `mlx5` one-sided `RDMA_READ` / `RDMA_WRITE` directly against remote `MrRegion`.
    Mlx5OneSidedRdmaRead,
    /// AWS EFA Scalable Reliable Datagram (unordered SRD multipathing across Clos fabric).
    AwsEfaSrd { max_sge: u8, unordered_srd: bool },
}

/// Sealed `mlx5` BlueFlame doorbell burst ready for `blaze_sys::linux::rdma::write_blueflame_doorbell`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BlueFlameSubmission {
    /// Hardware doorbell batch summary produced by `bstd::hw::RdmaSqBatch::seal_doorbell`.
    pub doorbell: RdmaDoorbellBatch,
    /// 64-byte cache-line-sized `mlx5` BlueFlame WQE control segment (little-endian words).
    pub wqe_ctrl_bytes: [u8; 64],
    /// `true` when every WQE in this doorbell batch fits inside `MLX5_BF_MAX_INLINE_BYTES` (256 B).
    pub all_inline: bool,
}

/// Typed native RDMA escape hatch bridging `bstd::hw::{MrRegion, RdmaSqBatch, RdmaDoorbellBatch}`
/// with `blaze_sys::linux::rdma` (`Mlx5BlueFlame` inline <= 256 B, 1-sided `RDMA_READ`, `AwsEfaSrd`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct RdmaNativeEscape {
    /// Classified RDMA adapter family from `blaze-sys`.
    pub kind: RdmaDeviceKind,
    /// Active hardware RDMA transport mode.
    pub transport: RdmaTransportMode,
    /// Bound Queue Pair number (`QpNum`).
    pub qp_num: QpNum,
    /// Whether `/dev/infiniband/uverbs*` was probed present on the host.
    pub uverbs_present: bool,
}

impl RdmaNativeEscape {
    /// Constructs an [`RdmaNativeEscape`] from a probed [`FastDatapathCap`].
    ///
    /// Fails loudly with [`FastNetError::RdmaUnavailable`] when the host lacks a supported RDMA
    /// adapter or accessible `uverbs` device (Rule 3: never silently fall back).
    pub const fn from_fast_cap(
        cap: &FastDatapathCap,
        qp_num: QpNum,
    ) -> Result<Self, FastNetError> {
        if !cap.uverbs_present {
            return Err(FastNetError::RdmaUnavailable { tier: cap.tier });
        }
        let (kind, transport) = match cap.tier {
            FastDatapathTier::BareMetalMlx5Dv => {
                let inline = if cap.inline_max_bytes > (MLX5_BF_MAX_INLINE_BYTES as u16) {
                    MLX5_BF_MAX_INLINE_BYTES as u16
                } else if cap.inline_max_bytes == 0 {
                    MLX5_BF_MAX_INLINE_BYTES as u16
                } else {
                    cap.inline_max_bytes
                };
                (
                    RdmaDeviceKind::MellanoxConnectX,
                    RdmaTransportMode::Mlx5BlueFlame { max_inline_bytes: inline },
                )
            }
            FastDatapathTier::AzureMlx5Sriov => {
                let inline = if cap.inline_max_bytes > (MLX5_BF_MAX_INLINE_BYTES as u16) {
                    MLX5_BF_MAX_INLINE_BYTES as u16
                } else if cap.inline_max_bytes == 0 {
                    MLX5_BF_MAX_INLINE_BYTES as u16
                } else {
                    cap.inline_max_bytes
                };
                (
                    RdmaDeviceKind::AzureMlx5Sriov,
                    RdmaTransportMode::Mlx5BlueFlame { max_inline_bytes: inline },
                )
            }
            FastDatapathTier::AwsEfaSrd => (
                RdmaDeviceKind::AwsEfa,
                RdmaTransportMode::AwsEfaSrd {
                    max_sge: if cap.max_sge == 0 { 2 } else { cap.max_sge },
                    unordered_srd: true,
                },
            ),
            FastDatapathTier::AfXdpZeroCopy
            | FastDatapathTier::IoUringZeroCopy { .. }
            | FastDatapathTier::PosixUdp => {
                return Err(FastNetError::RdmaUnavailable { tier: cap.tier });
            }
        };
        Ok(Self { kind, transport, qp_num, uverbs_present: true })
    }

    /// Selects explicit `Mlx5OneSidedRdmaRead` mode on an `mlx5` adapter.
    #[inline]
    #[must_use]
    pub const fn with_one_sided_read_mode(mut self) -> Self {
        if matches!(
            self.kind,
            RdmaDeviceKind::MellanoxConnectX | RdmaDeviceKind::AzureMlx5Sriov
        ) {
            self.transport = RdmaTransportMode::Mlx5OneSidedRdmaRead;
        }
        self
    }

    /// Maximum inline WQE payload bytes supported by this escape hatch (`<= 256` B for `mlx5`).
    #[inline]
    #[must_use]
    pub const fn inline_max_bytes(&self) -> u16 {
        match self.transport {
            RdmaTransportMode::Mlx5BlueFlame { max_inline_bytes } => max_inline_bytes,
            RdmaTransportMode::Mlx5OneSidedRdmaRead => MLX5_BF_MAX_INLINE_BYTES as u16,
            RdmaTransportMode::AwsEfaSrd { .. } => 32,
        }
    }

    /// Returns `true` when this transport delivers unordered multipathed EFA SRD packets.
    #[inline]
    #[must_use]
    pub const fn is_unordered_srd(&self) -> bool {
        matches!(self.transport, RdmaTransportMode::AwsEfaSrd { unordered_srd: true, .. })
    }

    /// Builds a validated SMART + BlueFlame MMIO submission policy ([`Mlx5SmartPolicy`]) for
    /// ConnectX `mlx5` adapters (`BareMetalMlx5Dv` / `AzureMlx5Sriov`), clamping the inline
    /// threshold to `min(self.inline_max_bytes(), BLUEFLAME_INLINE_MAX_BYTES)`.
    pub const fn smart_policy(
        &self,
        worker_threads: u16,
        max_inflight_wqes: u16,
    ) -> Result<Mlx5SmartPolicy, FastNetError> {
        if !matches!(
            self.kind,
            RdmaDeviceKind::MellanoxConnectX | RdmaDeviceKind::AzureMlx5Sriov
        ) {
            return Err(FastNetError::RdmaUnavailable { tier: FastDatapathTier::AwsEfaSrd });
        }
        let inline = self.inline_max_bytes();
        let clamped = if inline > BLUEFLAME_INLINE_MAX_BYTES {
            BLUEFLAME_INLINE_MAX_BYTES
        } else {
            inline
        };
        Mlx5SmartPolicy::try_new(
            DoorbellAffinity::PerThread,
            worker_threads,
            max_inflight_wqes,
            clamped,
        )
    }

    /// Classifies a send payload into BlueFlame all-MMIO inline (`<= 256` B) vs registered DMA
    /// (`> 256` B) according to this escape hatch's hardware inline threshold.
    #[inline]
    pub const fn classify_send_transport(
        &self,
        payload_bytes: u32,
    ) -> Result<Mlx5WqeTransport, FastNetError> {
        if payload_bytes == 0 {
            return Err(FastNetError::ZeroLengthPayload);
        }
        let max_inline = self.inline_max_bytes();
        let cap = if max_inline > BLUEFLAME_INLINE_MAX_BYTES {
            BLUEFLAME_INLINE_MAX_BYTES
        } else {
            max_inline
        };
        if payload_bytes <= (cap as u32) {
            Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: payload_bytes as u16 })
        } else {
            Ok(Mlx5WqeTransport::RegisteredDma { payload_bytes })
        }
    }

    /// Stages a send into `bstd::hw::RdmaSqBatch`, routing payloads `<= inline_max_bytes()` to
    /// `IBV_SEND_INLINE` (BlueFlame) and larger transfers to registered [`MrRegion`] DMA.
    pub fn stage_send<const CAP: usize>(
        &self,
        batch: &mut RdmaSqBatch<CAP>,
        mr: &MrRegion,
        args: RdmaSendArgs,
    ) -> Result<RdmaOp, HwError> {
        let mut writer = batch.writer();
        writer.push_send_auto(mr, args)
    }

    /// Stages a 1-sided `RDMA_READ` directly from a remote [`MrRegion`] into `batch`.
    pub fn stage_one_sided_read<const CAP: usize>(
        &self,
        batch: &mut RdmaSqBatch<CAP>,
        mr: &MrRegion,
        args: RdmaReadArgs,
    ) -> Result<(), HwError> {
        let mut writer = batch.writer();
        writer.push_rdma_read(mr, args)
    }

    /// Stages a 1-sided `RDMA_WRITE` directly into a remote [`MrRegion`] via `batch`.
    pub fn stage_one_sided_write<const CAP: usize>(
        &self,
        batch: &mut RdmaSqBatch<CAP>,
        mr: &MrRegion,
        args: RdmaWriteArgs,
    ) -> Result<(), HwError> {
        let mut writer = batch.writer();
        writer.push_rdma_write(mr, args)
    }

    /// Seals all staged WQEs in `batch` into one [`RdmaDoorbellBatch`] and encodes the 64-byte
    /// `mlx5` BlueFlame MMIO doorbell control segment.
    pub fn seal_blueflame_doorbell<const CAP: usize>(
        &self,
        batch: &mut RdmaSqBatch<CAP>,
        signaling: SignaledMode,
    ) -> Result<BlueFlameSubmission, HwError> {
        let doorbell = batch.seal_doorbell(signaling)?;
        let mut wqe_ctrl_bytes = [0u8; 64];

        // Encode 64-byte aligned mlx5 WQE control header words (little-endian):
        // [0..8]   qp_num (u32) | wqe_count (u16) | signaled_count (u16)
        // [8..16]  doorbell_seq (u64)
        // [16..24] total_bytes (u64)
        // [24..32] last_wr_id (u64)
        // [32..40] inline_wqe_count (u16) | dma_wqe_count (u16) | transport_tag (u32)
        let transport_tag: u32 = match self.transport {
            RdmaTransportMode::Mlx5BlueFlame { .. } => 1,
            RdmaTransportMode::Mlx5OneSidedRdmaRead => 2,
            RdmaTransportMode::AwsEfaSrd { .. } => 3,
        };
        let w0 = u64::from(doorbell.qp_num.as_u32())
            | (u64::from(doorbell.wqe_count) << 32)
            | (u64::from(doorbell.signaled_count) << 48);
        let w4 = u64::from(doorbell.inline_wqe_count)
            | (u64::from(doorbell.dma_wqe_count) << 16)
            | (u64::from(transport_tag) << 32);

        write_u64_le(&mut wqe_ctrl_bytes, 0, w0);
        write_u64_le(&mut wqe_ctrl_bytes, 8, doorbell.doorbell_seq);
        write_u64_le(&mut wqe_ctrl_bytes, 16, doorbell.total_bytes);
        write_u64_le(&mut wqe_ctrl_bytes, 24, doorbell.last_wr_id.as_u64());
        write_u64_le(&mut wqe_ctrl_bytes, 32, w4);

        Ok(BlueFlameSubmission {
            all_inline: doorbell.dma_wqe_count == 0 && doorbell.inline_wqe_count > 0,
            doorbell,
            wqe_ctrl_bytes,
        })
    }
}

#[inline]
fn write_u64_le(dst: &mut [u8; 64], offset: usize, val: u64) {
    let bytes = val.to_le_bytes();
    let mut i = 0usize;
    while i < 8 {
        if let Some(cell) = dst.get_mut(offset.wrapping_add(i)) {
            *cell = bytes[i];
        }
        i = i.wrapping_add(1);
    }
}

// ============================================================================
// Part 5: UDP `src_port` ECMP & NIC Hardware Toeplitz RSS Actor-Shard Steering
// ============================================================================

/// Computes the exact NIC silicon 32-bit Toeplitz RSS hash over an IPv4/UDP 4-tuple
/// `(src_ip, dst_ip, src_port, dst_port)` using a 40-byte Toeplitz key (e.g.
/// [`DEFAULT_TOEPLITZ_RSS_KEY`]).
///
/// Matches Microsoft NDIS 6.0, Intel `ixgbe`/`ice`, and NVIDIA/Mellanox `mlx5` hardware RSS
/// bit-for-bit.
#[must_use]
pub const fn toeplitz_rss_hash_v4(
    src_ip: [u8; 4],
    dst_ip: [u8; 4],
    src_port: u16,
    dst_port: u16,
    key: &[u8; 40],
) -> u32 {
    let sp = src_port.to_be_bytes();
    let dp = dst_port.to_be_bytes();
    let tuple: [u8; 12] = [
        src_ip[0], src_ip[1], src_ip[2], src_ip[3], dst_ip[0], dst_ip[1], dst_ip[2], dst_ip[3],
        sp[0], sp[1], dp[0], dp[1],
    ];

    let mut result: u32 = 0;
    let mut k: u32 = ((key[0] as u32) << 24)
        | ((key[1] as u32) << 16)
        | ((key[2] as u32) << 8)
        | (key[3] as u32);

    let mut byte_idx = 0usize;
    while byte_idx < 12 {
        let input_byte = tuple[byte_idx];
        let next_key_byte = key[byte_idx + 4];
        let mut bit = 0u32;
        while bit < 8 {
            if (input_byte & (0x80u8 >> bit)) != 0 {
                result ^= k;
            }
            let next_bit = ((next_key_byte >> (7 - bit)) & 1) as u32;
            k = (k << 1) | next_bit;
            bit += 1;
        }
        byte_idx += 1;
    }
    result
}

/// Deterministic Clos ECMP UDP source-port sprayer: maps `(base_port, stripe_idx, num_stripes)`
/// onto distinct ephemeral ports in `49152..=65535` so parallel flows spray evenly across Clos
/// spine L3 ECMP links without head-of-line elephant collisions.
#[inline]
#[must_use]
pub const fn ecmp_src_port(base_port: u16, stripe_idx: u16, num_stripes: u16) -> u16 {
    let stripes = if num_stripes == 0 { 1 } else { num_stripes };
    let lane = stripe_idx % stripes;
    // Coprime stride (257) spreads adjacent stripes widely across switch ECMP XOR/CRC hashes.
    let offset = base_port
        .wrapping_sub(EPHEMERAL_PORT_MIN)
        .wrapping_add(lane.wrapping_mul(257))
        & (EPHEMERAL_PORT_SPAN - 1);
    EPHEMERAL_PORT_MIN + offset
}

/// O(1) bounded Toeplitz RSS inverse solver: finds a UDP `src_port` in the ephemeral range
/// `49152..=65535` that steers packets straight into `target_rx_queue` (`0..num_rx_queues`) in
/// NIC hardware silicon (`toeplitz_rss_hash_v4(...) % num_rx_queues == target_rx_queue`), while
/// honoring `ecmp_stripe` so distinct stripes obtain distinct Clos ECMP source ports landing on
/// the exact same target NIC RX queue / actor shard!
///
/// Exploits GF(2) linearity of Toeplitz hashing: precomputes the base hash and the 16 column
/// vectors for `src_port`'s 16 bits once, then scans at most 4096 candidates using pure XORs.
pub const fn solve_rss_src_port_for_queue(
    src_ip: [u8; 4],
    dst_ip: [u8; 4],
    dst_port: u16,
    target_rx_queue: u16,
    num_rx_queues: u16,
    ecmp_stripe: u16,
    key: &[u8; 40],
) -> Result<u16, FastNetError> {
    if num_rx_queues == 0 {
        return Err(FastNetError::InvalidRssQueueCount { num_rx_queues });
    }
    if target_rx_queue >= num_rx_queues {
        return Err(FastNetError::InvalidRssTargetQueue { target_rx_queue, num_rx_queues });
    }

    // 1. Precompute base hash (with src_port == 0) AND the 16 GF(2) Toeplitz column vectors for
    //    the 16 bits of src_port (bytes 8 and 9 of the 12-byte 4-tuple).
    let dp = dst_port.to_be_bytes();
    let tuple: [u8; 12] = [
        src_ip[0], src_ip[1], src_ip[2], src_ip[3], dst_ip[0], dst_ip[1], dst_ip[2], dst_ip[3], 0,
        0, dp[0], dp[1],
    ];

    let mut base_hash: u32 = 0;
    let mut port_cols: [u32; 16] = [0; 16];
    let mut k: u32 = ((key[0] as u32) << 24)
        | ((key[1] as u32) << 16)
        | ((key[2] as u32) << 8)
        | (key[3] as u32);

    let mut byte_idx = 0usize;
    while byte_idx < 12 {
        let input_byte = tuple[byte_idx];
        let next_key_byte = key[byte_idx + 4];
        let mut bit = 0u32;
        while bit < 8 {
            if byte_idx == 8 {
                port_cols[bit as usize] = k;
            } else if byte_idx == 9 {
                port_cols[8 + (bit as usize)] = k;
            } else if (input_byte & (0x80u8 >> bit)) != 0 {
                base_hash ^= k;
            }
            let next_bit = ((next_key_byte >> (7 - bit)) & 1) as u32;
            k = (k << 1) | next_bit;
            bit += 1;
        }
        byte_idx += 1;
    }

    // 2. Deterministic stripe-offset bounded O(1) scan across ephemeral ports 49152..=65535.
    //    Each distinct `ecmp_stripe` starts at a disjoint stride so multiple stripes for the same
    //    `target_rx_queue` obtain distinct UDP source ports for Clos L3 ECMP path diversity.
    let q_mod = num_rx_queues as u32;
    let target = target_rx_queue as u32;
    let start_offset = (ecmp_stripe.wrapping_mul(257)) & (EPHEMERAL_PORT_SPAN - 1);

    // Maximum 4096 candidates guarantees O(1) bounded latency while covering >64x queue counts.
    let mut step = 0u16;
    while step < 4096 {
        let port = EPHEMERAL_PORT_MIN + (start_offset.wrapping_add(step) & (EPHEMERAL_PORT_SPAN - 1));
        let mut h = base_hash;
        let mut b = 0usize;
        while b < 16 {
            if ((port >> (15 - b)) & 1) != 0 {
                h ^= port_cols[b];
            }
            b += 1;
        }
        if (h % q_mod) == target {
            return Ok(port);
        }
        step += 1;
    }

    Err(FastNetError::RssSolveExhausted)
}

/// Maps `actor_shard` onto its pinned NIC `rx_queue = (actor_shard % num_rx_queues)` and solves
/// a UDP `src_port` that steers directly to that queue in NIC hardware silicon.
///
/// Returns `(solved_src_port, target_rx_queue)`.
#[inline]
pub const fn steer_actor_shard_port(
    src_ip: [u8; 4],
    dst_ip: [u8; 4],
    dst_port: u16,
    actor_shard: u32,
    num_rx_queues: u16,
    ecmp_stripe: u16,
    key: &[u8; 40],
) -> Result<(u16, u16), FastNetError> {
    if num_rx_queues == 0 {
        return Err(FastNetError::InvalidRssQueueCount { num_rx_queues });
    }
    let target_rx_queue = (actor_shard % (num_rx_queues as u32)) as u16;
    match solve_rss_src_port_for_queue(
        src_ip,
        dst_ip,
        dst_port,
        target_rx_queue,
        num_rx_queues,
        ecmp_stripe,
        key,
    ) {
        Ok(port) => Ok((port, target_rx_queue)),
        Err(e) => Err(e),
    }
}

// ============================================================================
// Unit Tests & Deterministic Simulation Tests (Rule 43, Rule 102)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_sys::linux_net_abi::{XDP_USE_NEED_WAKEUP, default_cap_for_kind};
    use crate::hw::{BypassPolicy, DmaAddr, MrKey, MrRegionSpec, NetWorkload, WrId};

    #[test]
    fn live_probe_fast_datapath_executes_on_host() {
        let cap = probe_fast_datapath();
        // Verify projection into `bstd::hw::NicCaps` and live datapath planning (Rule 102).
        let nic = cap.to_nic_caps(100, 1500, 8, NumaNode(0));
        let plan = nic.plan_datapath(NetWorkload::PacketDatagram, BypassPolicy::AllowKernelSocket);
        assert!(plan.is_ok(), "probed NicCaps must always produce a valid datapath plan");
        #[cfg(target_os = "macos")]
        {
            assert_eq!(cap.tier, FastDatapathTier::PosixUdp);
            assert!(!cap.is_kernel_bypass());
            assert_eq!(cap.tier_rank(), 0);
        }
    }

    #[test]
    fn ladder_probing_ranks_every_silicon_floor_tier_in_exact_order() {
        // 1. BareMetalMlx5Dv
        let mlx5 = probe_fast_datapath_simulated(ProbeInputs {
            rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::MellanoxConnectX, true)),
            af_xdp_supported: true,
            af_xdp_hw_flow_steering: true,
            io_uring_present: true,
            io_uring_send_zc: true,
            io_uring_recv_zc: true,
            io_uring_recvmsg_multishot: true,
            io_uring_sq_poll: true,
            udp_gso: true,
            udp_gro: true,
        });
        assert_eq!(mlx5.tier, FastDatapathTier::BareMetalMlx5Dv);
        assert!(mlx5.is_kernel_bypass());

        // 2. AwsEfaSrd
        let efa = probe_fast_datapath_simulated(ProbeInputs {
            rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::AwsEfa, true)),
            af_xdp_supported: true,
            af_xdp_hw_flow_steering: true,
            io_uring_present: true,
            io_uring_send_zc: true,
            ..ProbeInputs::NONE
        });
        assert_eq!(efa.tier, FastDatapathTier::AwsEfaSrd);
        assert!(efa.is_kernel_bypass());

        // 3. AzureMlx5Sriov
        let azure = probe_fast_datapath_simulated(ProbeInputs {
            rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::AzureMlx5Sriov, true)),
            af_xdp_supported: true,
            af_xdp_hw_flow_steering: true,
            ..ProbeInputs::NONE
        });
        assert_eq!(azure.tier, FastDatapathTier::AzureMlx5Sriov);
        assert!(azure.is_kernel_bypass());

        // 4. AfXdpZeroCopy (strictly requires verified HW flow steering; reached even when RDMA
        //    exists in sysfs without uverbs access)
        let xdp = probe_fast_datapath_simulated(ProbeInputs {
            rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::MellanoxConnectX, false)),
            af_xdp_supported: true,
            af_xdp_hw_flow_steering: true,
            io_uring_present: true,
            io_uring_send_zc: true,
            ..ProbeInputs::NONE
        });
        assert_eq!(xdp.tier, FastDatapathTier::AfXdpZeroCopy);
        assert!(xdp.is_kernel_bypass());

        // 5. IoUringZeroCopy
        let uring = probe_fast_datapath_simulated(ProbeInputs {
            io_uring_present: true,
            io_uring_send_zc: true,
            io_uring_recv_zc: true,
            io_uring_recvmsg_multishot: true,
            io_uring_sq_poll: true,
            udp_gso: true,
            udp_gro: true,
            ..ProbeInputs::NONE
        });
        assert_eq!(
            uring.tier,
            FastDatapathTier::IoUringZeroCopy {
                send_zc: true,
                udp_gso: true,
                udp_gro: true,
                sq_poll: true,
                zc_rx: true,
            }
        );
        assert!(!uring.is_kernel_bypass());

        // 6. PosixUdp
        let posix = probe_fast_datapath_simulated(ProbeInputs::NONE);
        assert_eq!(posix.tier, FastDatapathTier::PosixUdp);

        // Strict monotonic ordering across the entire 6-rung ladder.
        assert!(mlx5.tier_rank() > efa.tier_rank());
        assert!(efa.tier_rank() > azure.tier_rank());
        assert!(azure.tier_rank() > xdp.tier_rank());
        assert!(xdp.tier_rank() > uring.tier_rank());
        assert!(uring.tier_rank() > posix.tier_rank());
    }

    #[test]
    fn af_xdp_ring_wraparound_full_empty_and_need_wakeup() {
        let umem = UmemSlabSpec::try_new(0x1000_0000, 16, 4096, 256, 0, false).unwrap();
        let reg = umem.to_umem_reg();
        assert_eq!(reg.addr, 0x1000_0000);
        assert_eq!(reg.len, 16 * 4096);
        assert_eq!(reg.chunk_size, 4096);
        assert_eq!(reg.headroom, 256);

        // Start cursors 3 slots before `u32::MAX` to exercise exact 32-bit wrap-around!
        let mut ring = AfXdpRingState::<8>::try_new_at_cursor(
            umem,
            7,
            3,
            XDP_ZEROCOPY | XDP_USE_NEED_WAKEUP,
            u32::MAX - 2,
        )
        .unwrap();

        let sa = ring.sockaddr();
        assert_eq!(sa.sxdp_family, AF_XDP as u16);
        assert_eq!(sa.sxdp_ifindex, 7);
        assert_eq!(sa.sxdp_queue_id, 3);
        assert_eq!(sa.sxdp_flags, XDP_ZEROCOPY | XDP_USE_NEED_WAKEUP);

        // Empty Fill ring triggers `RingEmpty` + sets `XDP_RING_NEED_WAKEUP`.
        assert_eq!(ring.nic_rx_deliver(64, 0), Err(FastNetError::RingEmpty));
        assert!(ring.fill_needs_wakeup());
        ring.set_fill_need_wakeup(false);
        assert!(!ring.fill_needs_wakeup());

        // Fill all 8 slots across `u32::MAX -> 0 -> 5` wrap boundary.
        for i in 0..8u32 {
            ring.fill_push(umem.frame_addr(i).unwrap()).unwrap();
        }
        assert_eq!(ring.fill_len(), 8);
        assert_eq!(ring.fill_push(umem.frame_addr(8).unwrap()), Err(FastNetError::RingFull));

        // Deliver all 8 frames across wrap boundary and verify exact FIFO order.
        for i in 0..8u32 {
            let desc = ring.nic_rx_deliver(100 + i, 0).unwrap();
            assert_eq!(desc.addr, umem.frame_addr(i).unwrap());
            assert_eq!(desc.len, 100 + i);
        }
        assert_eq!(ring.fill_len(), 0);
        assert_eq!(ring.rx_len(), 8);

        for i in 0..8u32 {
            let rx = ring.rx_pop().unwrap();
            assert_eq!(rx.addr, umem.frame_addr(i).unwrap());
            ring.tx_push(rx).unwrap();
        }
        assert!(ring.rx_pop().is_none());
        assert_eq!(ring.tx_len(), 8);

        for i in 0..8u32 {
            let done = ring.nic_tx_complete().unwrap();
            assert_eq!(done.addr, umem.frame_addr(i).unwrap());
            let reclaimed = ring.comp_pop().unwrap();
            assert_eq!(reclaimed, umem.frame_addr(i).unwrap());
        }
        // Empty TX sets `tx_needs_wakeup`.
        assert!(ring.nic_tx_complete().is_none());
        assert!(ring.tx_needs_wakeup());
    }

    /// Rule 43 Deterministic Simulation Test (DST): 10,000 randomized Fill/RX/TX/Completion
    /// transitions starting near `u32::MAX` proving strict zero-copy UMEM frame conservation
    /// (zero leaked frames, zero duplicated frames, exact 1-owner-per-frame invariant at every step).
    #[test]
    fn dst_af_xdp_zero_copy_frame_conservation_10k_ops() {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        enum FrameOwner {
            UserFree,
            InFillRing,
            InRxRing,
            UserProcessing,
            InTxRing,
            InCompRing,
        }

        const FRAMES: usize = 32;
        const RING_CAP: usize = 16;

        let umem = UmemSlabSpec::try_new(0x2000_0000, FRAMES as u32, 2048, 128, 0, false).unwrap();
        let mut ring = AfXdpRingState::<RING_CAP>::try_new_at_cursor(
            umem,
            1,
            0,
            XDP_ZEROCOPY | XDP_USE_NEED_WAKEUP,
            u32::MAX - 7,
        )
        .unwrap();

        let mut owner = [FrameOwner::UserFree; FRAMES];
        // Track user-held queues in fixed ring buffers (zero heap).
        let mut free_stack = [0u32; FRAMES];
        let mut free_len = FRAMES;
        for i in 0..FRAMES {
            free_stack[i] = i as u32;
        }
        let mut proc_stack = [0u32; FRAMES];
        let mut proc_len = 0usize;

        // Deterministic xorshift64* PRNG (Rule 75: explicit seed, zero ambient RNG).
        let mut rng: u64 = 0x517c_c1b7_2722_0a95;
        let mut next_u64 = || -> u64 {
            rng ^= rng >> 12;
            rng ^= rng << 25;
            rng ^= rng >> 27;
            rng.wrapping_mul(0x2545_f491_4f6c_dd1d)
        };

        let mut total_rx = 0u64;
        let mut total_tx_comp = 0u64;

        for step in 0..10_000u32 {
            let op = (next_u64() % 6) as u8;
            match op {
                // 0: User pushes free frame to Fill ring
                0 => {
                    if free_len > 0 && ring.fill_len() < (RING_CAP as u32) {
                        let f = free_stack[free_len - 1];
                        let addr = umem.frame_addr(f).unwrap();
                        if ring.fill_push(addr).is_ok() {
                            free_len -= 1;
                            assert_eq!(owner[f as usize], FrameOwner::UserFree);
                            owner[f as usize] = FrameOwner::InFillRing;
                        }
                    }
                }
                // 1: NIC DMA delivers packet from Fill -> RX
                1 => {
                    let pkt_len = 64 + ((next_u64() % 1400) as u32);
                    if let Ok(desc) = ring.nic_rx_deliver(pkt_len, 0) {
                        let f = umem.frame_index_of(desc.addr).unwrap() as usize;
                        assert_eq!(owner[f], FrameOwner::InFillRing);
                        owner[f] = FrameOwner::InRxRing;
                    }
                }
                // 2: User pops RX descriptor into processing queue
                2 => {
                    if let Some(desc) = ring.rx_pop() {
                        let f = umem.frame_index_of(desc.addr).unwrap();
                        assert_eq!(owner[f as usize], FrameOwner::InRxRing);
                        owner[f as usize] = FrameOwner::UserProcessing;
                        proc_stack[proc_len] = f;
                        proc_len += 1;
                        total_rx += 1;
                    }
                }
                // 3: User transmits processed frame via TX ring
                3 => {
                    if proc_len > 0 && ring.tx_len() < (RING_CAP as u32) {
                        let f = proc_stack[proc_len - 1];
                        let desc = XdpDesc {
                            addr: umem.frame_addr(f).unwrap(),
                            len: 64 + ((next_u64() % 1200) as u32),
                            options: 0,
                        };
                        if ring.tx_push(desc).is_ok() {
                            proc_len -= 1;
                            assert_eq!(owner[f as usize], FrameOwner::UserProcessing);
                            owner[f as usize] = FrameOwner::InTxRing;
                        }
                    }
                }
                // 4: NIC DMA completes TX -> Completion ring
                4 => {
                    if let Some(desc) = ring.nic_tx_complete() {
                        let f = umem.frame_index_of(desc.addr).unwrap() as usize;
                        assert_eq!(owner[f], FrameOwner::InTxRing);
                        owner[f] = FrameOwner::InCompRing;
                    }
                }
                // 5: User reclaims Completion ring frame -> UserFree
                _ => {
                    if let Some(addr) = ring.comp_pop() {
                        let f = umem.frame_index_of(addr).unwrap();
                        assert_eq!(owner[f as usize], FrameOwner::InCompRing);
                        owner[f as usize] = FrameOwner::UserFree;
                        free_stack[free_len] = f;
                        free_len += 1;
                        total_tx_comp += 1;
                    }
                }
            }

            // Conservation oracle checked every single step:
            let mut c_free = 0usize;
            let mut c_fill = 0u32;
            let mut c_rx = 0u32;
            let mut c_proc = 0usize;
            let mut c_tx = 0u32;
            let mut c_comp = 0u32;
            for &st in &owner {
                match st {
                    FrameOwner::UserFree => c_free += 1,
                    FrameOwner::InFillRing => c_fill += 1,
                    FrameOwner::InRxRing => c_rx += 1,
                    FrameOwner::UserProcessing => c_proc += 1,
                    FrameOwner::InTxRing => c_tx += 1,
                    FrameOwner::InCompRing => c_comp += 1,
                }
            }
            assert_eq!(c_free, free_len, "step {step}: free count mismatch");
            assert_eq!(c_fill, ring.fill_len(), "step {step}: fill ring count mismatch");
            assert_eq!(c_rx, ring.rx_len(), "step {step}: rx ring count mismatch");
            assert_eq!(c_proc, proc_len, "step {step}: processing count mismatch");
            assert_eq!(c_tx, ring.tx_len(), "step {step}: tx ring count mismatch");
            assert_eq!(c_comp, ring.comp_len(), "step {step}: comp ring count mismatch");
            assert_eq!(
                c_free + c_proc + (c_fill + c_rx + c_tx + c_comp) as usize,
                FRAMES,
                "step {step}: frame conservation violated"
            );
        }

        // Assert causal progress: real RX and TX completion cycles occurred!
        assert!(total_rx > 200, "expected substantial RX cycles, got {total_rx}");
        assert!(total_tx_comp > 200, "expected substantial TX completions, got {total_tx_comp}");
    }

    #[test]
    fn io_uring_udp_config_zcrx_and_gso_gro_batching() {
        let cap = probe_fast_datapath_simulated(ProbeInputs {
            io_uring_present: true,
            io_uring_send_zc: true,
            io_uring_recv_zc: true,
            io_uring_recvmsg_multishot: true,
            io_uring_sq_poll: true,
            udp_gso: true,
            udp_gro: true,
            ..ProbeInputs::NONE
        });
        let zc = ZcrxConfig {
            if_idx: 2,
            if_rxq: 5,
            rq_entries: 1024,
            area_addr: 0x4000_0000,
            area_len: 16 * 1024 * 1024,
            dmabuf_fd: None,
        };
        let cfg = IoUringUdpConfig::for_fast_cap(&cap, Some(zc));
        assert!(cfg.validate().is_ok());
        // SQPOLL must NEVER be combined with DEFER_TASKRUN (Linux EINVAL contract).
        let flags = cfg.setup_flags_bits();
        assert_ne!(flags & SETUP_SQ_POLL, 0);
        assert_eq!(flags & SETUP_DEFER_TASKRUN, 0);
        assert_eq!(cfg.send_opcode(), OP_SEND_ZC);
        assert_eq!(cfg.recv_opcode_and_ioprio(), (IORING_OP_RECV_ZC, 0));

        let area = cfg.build_zcrx_area_reg().unwrap();
        assert_eq!(area.addr, 0x4000_0000);
        assert_eq!(area.len, 16 * 1024 * 1024);
        assert_eq!(area.flags, 0);

        let ifq = cfg.build_zcrx_ifq_reg(0x1000, 0x2000).unwrap();
        assert_eq!(ifq.if_idx, 2);
        assert_eq!(ifq.if_rxq, 5);
        assert_eq!(ifq.rq_entries, 1024);
        assert_eq!(ifq.area_ptr, 0x1000);
        assert_eq!(ifq.region_ptr, 0x2000);

        // UDP_SEGMENT GSO batching (3 full 1200 B segments + 1 trailing 500 B segment = 4).
        let batch = cfg.plan_gso_batch(4100).unwrap();
        assert_eq!(batch.datagram_count, 4);
        assert_eq!(batch.segment_size, 1200);
        assert_eq!(batch.last_segment_bytes, 500);
        assert_eq!(batch.cmsg_level, SOL_UDP);
        assert_eq!(batch.cmsg_type, UDP_SEGMENT);
        assert!(batch.use_gso_cmsg);

        // Exceeding 64 segments is refused cleanly.
        assert_eq!(
            cfg.plan_gso_batch(65 * 1200),
            Err(FastNetError::GsoTooManySegments { segments: 65, max_segments: 64 })
        );

        // UDP_GRO zero-copy coalesced slice iteration.
        let coalesced = [0xABu8; 4100];
        let mut iter = UdpGroSliceIter::new(&coalesced, 1200);
        assert_eq!(iter.next().unwrap().len(), 1200);
        assert_eq!(iter.next().unwrap().len(), 1200);
        assert_eq!(iter.next().unwrap().len(), 1200);
        assert_eq!(iter.next().unwrap().len(), 500);
        assert!(iter.next().is_none());
    }

    #[test]
    fn rdma_native_escape_bridges_bstd_hw_and_blueflame() {
        let cap = probe_fast_datapath_simulated(ProbeInputs {
            rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::MellanoxConnectX, true)),
            ..ProbeInputs::NONE
        });
        let Ok(escape) = RdmaNativeEscape::from_fast_cap(&cap, QpNum(42)) else {
            panic!("ConnectX cap must construct RdmaNativeEscape");
        };
        assert_eq!(escape.kind, RdmaDeviceKind::MellanoxConnectX);
        assert_eq!(escape.inline_max_bytes(), 256);
        assert!(!escape.is_unordered_srd());

        let nic = cap.to_nic_caps(400, 4200, 16, NumaNode(0));
        let Ok(mr) = MrRegion::try_new(MrRegionSpec {
            base_addr: DmaAddr(0x1000_0000),
            byte_len: 1024 * 1024,
            lkey: MrKey(0x1111),
            rkey: MrKey(0x2222),
            align_bytes: 64,
        }) else {
            panic!("valid MrRegionSpec must succeed");
        };

        let Ok(mut batch) = RdmaSqBatch::<16>::try_new(QpNum(42), &nic) else {
            panic!("ConnectX NicCaps must construct RdmaSqBatch");
        };
        let Ok(op1) = escape.stage_send(
            &mut batch,
            &mr,
            RdmaSendArgs { wr_id: WrId(1), local_offset: 0, byte_len: 128 },
        ) else {
            panic!("stage_send 128B must succeed");
        };
        assert!(op1 == RdmaOp::SendInline);

        let Ok(op2) = escape.stage_send(
            &mut batch,
            &mr,
            RdmaSendArgs { wr_id: WrId(2), local_offset: 256, byte_len: 256 },
        ) else {
            panic!("stage_send 256B must succeed");
        };
        assert!(op2 == RdmaOp::SendInline);

        let Ok(bf) = escape.seal_blueflame_doorbell(&mut batch, SignaledMode::LastInBatch) else {
            panic!("seal_blueflame_doorbell must succeed");
        };
        assert!(bf.all_inline);
        assert_eq!(bf.doorbell.wqe_count, 2);
        assert_eq!(bf.doorbell.inline_wqe_count, 2);
        assert_eq!(bf.doorbell.signaled_count, 1);
        assert_eq!(bf.doorbell.mmio_doorbell_writes, 1);
        assert_eq!(
            u32::from_le_bytes([
                bf.wqe_ctrl_bytes[0],
                bf.wqe_ctrl_bytes[1],
                bf.wqe_ctrl_bytes[2],
                bf.wqe_ctrl_bytes[3],
            ]),
            42
        );

        // One-sided RDMA_READ mode + AWS EFA SRD mode + refusal on non-RDMA host.
        let read_escape = escape.with_one_sided_read_mode();
        assert_eq!(read_escape.transport, RdmaTransportMode::Mlx5OneSidedRdmaRead);
        assert!(
            read_escape
                .stage_one_sided_read(
                    &mut batch,
                    &mr,
                    RdmaReadArgs {
                        wr_id: WrId(3),
                        local_offset: 4096,
                        byte_len: 4096,
                        remote_addr: DmaAddr(0x8000_0000),
                        rkey: MrKey(0x9999),
                        fence: crate::hw::RdmaFence::Unfenced,
                    },
                )
                .is_ok()
        );
        let Ok(read_bf) =
            read_escape.seal_blueflame_doorbell(&mut batch, SignaledMode::LastInBatch)
        else {
            panic!("seal_blueflame_doorbell for RDMA_READ must succeed");
        };
        assert!(!read_bf.all_inline);
        assert_eq!(read_bf.doorbell.dma_wqe_count, 1);

        let efa_cap = probe_fast_datapath_simulated(ProbeInputs {
            rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::AwsEfa, true)),
            ..ProbeInputs::NONE
        });
        let Ok(efa_escape) = RdmaNativeEscape::from_fast_cap(&efa_cap, QpNum(7)) else {
            panic!("AwsEfa cap must construct RdmaNativeEscape");
        };
        assert!(efa_escape.is_unordered_srd());

        let posix_cap = probe_fast_datapath_simulated(ProbeInputs::NONE);
        assert!(
            RdmaNativeEscape::from_fast_cap(&posix_cap, QpNum(1))
                == Err(FastNetError::RdmaUnavailable { tier: FastDatapathTier::PosixUdp })
        );
    }

    #[test]
    fn toeplitz_rss_matches_microsoft_ndis_reference_vectors() {
        // Official Microsoft NDIS 6.0 / Intel RSS IPv4 4-tuple verification vectors (40-byte key):
        assert_eq!(
            toeplitz_rss_hash_v4(
                [66, 9, 149, 187],
                [161, 142, 100, 80],
                2794,
                1766,
                &DEFAULT_TOEPLITZ_RSS_KEY,
            ),
            0x51cc_c178
        );
        assert_eq!(
            toeplitz_rss_hash_v4(
                [199, 92, 111, 2],
                [65, 69, 140, 83],
                14230,
                4739,
                &DEFAULT_TOEPLITZ_RSS_KEY,
            ),
            0xc626_b0ea
        );
        assert_eq!(
            toeplitz_rss_hash_v4(
                [24, 19, 198, 95],
                [12, 22, 207, 184],
                12898,
                38024,
                &DEFAULT_TOEPLITZ_RSS_KEY,
            ),
            0x5c2b_394a
        );
    }

    #[test]
    fn solve_rss_src_port_steers_exact_queue_across_1_to_64_queues_and_ecmp_stripes() {
        let src_ip = [10, 0, 1, 17];
        let dst_ip = [10, 0, 2, 42];
        let dst_port = 9000;

        // Prove exact hardware RSS queue steering across EVERY queue count 1..=64 and EVERY queue!
        for num_queues in 1u16..=64 {
            for target_q in 0..num_queues {
                let port = solve_rss_src_port_for_queue(
                    src_ip,
                    dst_ip,
                    dst_port,
                    target_q,
                    num_queues,
                    0,
                    &DEFAULT_TOEPLITZ_RSS_KEY,
                )
                .unwrap();
                assert!(port >= EPHEMERAL_PORT_MIN);
                let hash = toeplitz_rss_hash_v4(
                    src_ip,
                    dst_ip,
                    port,
                    dst_port,
                    &DEFAULT_TOEPLITZ_RSS_KEY,
                );
                assert_eq!(
                    (hash % u32::from(num_queues)) as u16,
                    target_q,
                    "queue steering mismatch for num_queues={num_queues}, target_q={target_q}"
                );
            }
        }

        // Prove 8 distinct Clos ECMP stripes produce 8 DISTINCT UDP src_ports ALL steering to
        // the exact same hardware NIC RX queue / actor shard!
        let mut stripe_ports = [0u16; 8];
        for stripe in 0..8u16 {
            let (port, q) = steer_actor_shard_port(
                src_ip,
                dst_ip,
                dst_port,
                19,
                16,
                stripe,
                &DEFAULT_TOEPLITZ_RSS_KEY,
            )
            .unwrap();
            assert_eq!(q, 3);
            let hash =
                toeplitz_rss_hash_v4(src_ip, dst_ip, port, dst_port, &DEFAULT_TOEPLITZ_RSS_KEY);
            assert_eq!((hash % 16) as u16, 3);
            stripe_ports[stripe as usize] = port;
        }
        for i in 0..8 {
            for j in (i + 1)..8 {
                assert_ne!(
                    stripe_ports[i], stripe_ports[j],
                    "ECMP stripes {i} and {j} must yield distinct UDP src_ports"
                );
            }
        }

        // Verify `ecmp_src_port` produces distinct ephemeral ports across stripes.
        let mut sprayed = [0u16; 16];
        for s in 0..16u16 {
            sprayed[s as usize] = ecmp_src_port(50_000, s, 16);
            assert!(sprayed[s as usize] >= EPHEMERAL_PORT_MIN);
        }
        for i in 0..16 {
            for j in (i + 1)..16 {
                assert_ne!(sprayed[i], sprayed[j]);
            }
        }
    }

    #[test]
    fn io_uring_path_policy_measured_1kib_and_13kib_crossovers() {
        let cap = probe_fast_datapath_simulated(ProbeInputs {
            io_uring_present: true,
            io_uring_send_zc: true,
            io_uring_recv_zc: true,
            io_uring_recvmsg_multishot: true,
            io_uring_sq_poll: true,
            udp_gso: true,
            udp_gro: true,
            ..ProbeInputs::NONE
        });
        let zc = ZcrxConfig {
            if_idx: 2,
            if_rxq: 0,
            rq_entries: 1024,
            area_addr: 0x4000_0000,
            area_len: 16 * 1024 * 1024,
            dmabuf_fd: None,
        };
        let cfg = IoUringUdpConfig::for_fast_cap(&cap, Some(zc));

        // 1. < 1 KiB (0, 64, 512, 1023 B): plain io_uring + multishot recv + DEFER_TASKRUN + NAPI
        //    (NO SQPOLL, NO SEND_ZC, NO zcrx, NO registered buffers).
        for payload in [0usize, 64, 512, IOURING_ZC_CROSSOVER_BYTES - 1] {
            let p = IoUringPathPolicy::select(payload, &cap);
            assert_eq!(p, cfg.route_payload(payload));
            assert_eq!(p.payload_tier, IoUringPayloadTier::SmallCopyDeferNapi);
            assert_eq!(p.tx_mode, IoUringTxMode::PlainSendMsg);
            assert_eq!(p.rx_mode, IoUringRxMode::MultishotRecvMsg);
            assert_eq!(p.send_opcode(), OP_SENDMSG);
            assert_eq!(p.recv_opcode_and_ioprio(), (OP_RECVMSG_MULTISHOT, IORING_RECV_MULTISHOT));
            assert!(!p.use_registered_buffers);
            assert!(p.uses_defer_taskrun());
            assert!(!p.uses_sq_poll());
            assert_eq!(p.napi_busy_poll_us(), IOURING_DEFAULT_NAPI_BUSY_POLL_US);
        }

        // 2. 1 KiB .. 13 KiB (1024, 4096, 13311 B): SEND_ZC + registered buffers + zcrx multishot.
        for payload in [
            IOURING_ZC_CROSSOVER_BYTES,
            4096,
            IOURING_ZCRX_SINGLESHOT_MIN_BYTES - 1,
        ] {
            let p = IoUringPathPolicy::select(payload, &cap);
            assert_eq!(p, cfg.route_payload(payload));
            assert_eq!(p.payload_tier, IoUringPayloadTier::MediumZeroCopyMultishot);
            assert_eq!(p.tx_mode, IoUringTxMode::SendZcRegistered);
            assert_eq!(p.rx_mode, IoUringRxMode::ZcrxMultishot);
            assert_eq!(p.send_opcode(), OP_SEND_ZC);
            assert_eq!(p.recv_opcode_and_ioprio(), (IORING_OP_RECV_ZC, IORING_RECV_MULTISHOT));
            assert!(p.use_registered_buffers);
            assert!(p.uses_defer_taskrun());
            assert!(!p.uses_sq_poll());
        }

        // 3. >= 13 KiB (13312, 32768, 65536 B): SEND_ZC + registered buffers + zcrx single-shot.
        for payload in [IOURING_ZCRX_SINGLESHOT_MIN_BYTES, 32 * 1024, 64 * 1024] {
            let p = IoUringPathPolicy::select(payload, &cap);
            assert_eq!(p, cfg.route_payload(payload));
            assert_eq!(p.payload_tier, IoUringPayloadTier::LargeZeroCopySingleShot);
            assert_eq!(p.tx_mode, IoUringTxMode::SendZcRegistered);
            assert_eq!(p.rx_mode, IoUringRxMode::ZcrxSingleShot);
            assert_eq!(p.send_opcode(), OP_SEND_ZC);
            assert_eq!(p.recv_opcode_and_ioprio(), (IORING_OP_RECV_ZC, 0));
            assert!(p.use_registered_buffers);
            assert!(p.uses_defer_taskrun());
            assert!(!p.uses_sq_poll());
        }
    }

    #[test]
    fn af_xdp_zerocopy_requires_verified_hw_flow_steering_and_refuses_cloud_vnic_copy_mode() {
        // 1. Public-cloud vNIC: kernel supports AF_XDP sockets, but NIC lacks HW flow steering.
        //    MUST refuse AfXdpZeroCopy (no silent copy-mode fallback!) and route cleanly to IoUringZeroCopy.
        let cloud_vnic = probe_fast_datapath_simulated(ProbeInputs {
            af_xdp_supported: true,
            af_xdp_hw_flow_steering: false,
            io_uring_present: true,
            io_uring_send_zc: true,
            io_uring_recv_zc: true,
            io_uring_recvmsg_multishot: true,
            udp_gso: true,
            udp_gro: true,
            ..ProbeInputs::NONE
        });
        assert_eq!(
            cloud_vnic.tier,
            FastDatapathTier::IoUringZeroCopy {
                send_zc: true,
                udp_gso: true,
                udp_gro: true,
                sq_poll: false,
                zc_rx: true,
            }
        );
        assert!(!cloud_vnic.is_kernel_bypass());
        assert!(!cloud_vnic.to_nic_caps(100, 1500, 8, NumaNode(0)).af_xdp_zerocopy);
        assert_eq!(
            cloud_vnic.require_af_xdp_zerocopy(None),
            Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: 0 })
        );

        // Cloud vNIC with AWS EFA routes straight to AwsEfaSrd even without AF_XDP HW steering.
        let cloud_efa = probe_fast_datapath_simulated(ProbeInputs {
            rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::AwsEfa, true)),
            af_xdp_supported: true,
            af_xdp_hw_flow_steering: false,
            io_uring_present: true,
            io_uring_send_zc: true,
            ..ProbeInputs::NONE
        });
        assert_eq!(cloud_efa.tier, FastDatapathTier::AwsEfaSrd);

        // 2. HwFlowSteeringProof refuses cloud vNICs, copy-only drivers, and unsteerable NICs.
        assert_eq!(
            HwFlowSteeringProof::verify(HwFlowSteeringProbe {
                ifindex: 4,
                rx_queue_count: 16,
                ntuple_rules_supported: true,
                rss_indir_writable: true,
                native_xdp_zerocopy: true,
                is_cloud_vnic_without_hw_steering: true,
            }),
            Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: 4 })
        );
        assert_eq!(
            HwFlowSteeringProof::verify(HwFlowSteeringProbe {
                ifindex: 4,
                rx_queue_count: 16,
                ntuple_rules_supported: false,
                rss_indir_writable: false,
                native_xdp_zerocopy: true,
                is_cloud_vnic_without_hw_steering: false,
            }),
            Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: 4 })
        );
        assert_eq!(
            HwFlowSteeringProof::verify(HwFlowSteeringProbe {
                ifindex: 4,
                rx_queue_count: 16,
                ntuple_rules_supported: true,
                rss_indir_writable: true,
                native_xdp_zerocopy: false,
                is_cloud_vnic_without_hw_steering: false,
            }),
            Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: 4 })
        );

        // 3. Verified bare-metal NIC with HW flow steering produces a proof, promotes capability
        //    to AfXdpZeroCopy, and constructs AfXdpRingState::try_new_verified while refusing XDP_COPY.
        let proof = HwFlowSteeringProof::verify(HwFlowSteeringProbe {
            ifindex: 7,
            rx_queue_count: 16,
            ntuple_rules_supported: true,
            rss_indir_writable: true,
            native_xdp_zerocopy: true,
            is_cloud_vnic_without_hw_steering: false,
        })
        .unwrap();
        let promoted = cloud_vnic.with_verified_af_xdp_steering(proof).unwrap();
        assert_eq!(promoted.tier, FastDatapathTier::AfXdpZeroCopy);
        assert!(promoted.to_nic_caps(100, 1500, 16, NumaNode(0)).af_xdp_zerocopy);
        assert_eq!(promoted.require_af_xdp_zerocopy(Some(proof)), Ok(proof));

        let umem = UmemSlabSpec::try_new(0x1000_0000, 16, 4096, 256, 0, false).unwrap();
        assert_eq!(
            AfXdpRingState::<8>::try_new_verified(umem, proof, 3, XDP_COPY),
            Err(FastNetError::AfXdpCopyModeRefused)
        );
        assert_eq!(
            AfXdpRingState::<8>::try_new_verified(umem, proof, 3, XDP_ZEROCOPY | XDP_COPY),
            Err(FastNetError::AfXdpCopyModeRefused)
        );
        assert_eq!(
            AfXdpRingState::<8>::try_new_verified(umem, proof, 3, XDP_USE_NEED_WAKEUP),
            Err(FastNetError::AfXdpCopyModeRefused)
        );
        assert_eq!(
            AfXdpRingState::<8>::try_new_verified(umem, proof, 16, XDP_ZEROCOPY),
            Err(FastNetError::InvalidRssTargetQueue { target_rx_queue: 16, num_rx_queues: 16 })
        );
        let verified_ring = AfXdpRingState::<8>::try_new_verified(
            umem,
            proof,
            3,
            XDP_ZEROCOPY | XDP_USE_NEED_WAKEUP,
        )
        .unwrap();
        assert_eq!(verified_ring.sockaddr().sxdp_ifindex, 7);
        assert_eq!(verified_ring.sockaddr().sxdp_queue_id, 3);
    }

    #[test]
    fn mlx5_smart_policy_per_thread_doorbells_over_32_cores_and_blueflame_256b_threshold() {
        let cap = probe_fast_datapath_simulated(ProbeInputs {
            rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::MellanoxConnectX, true)),
            ..ProbeInputs::NONE
        });
        let Ok(escape) = RdmaNativeEscape::from_fast_cap(&cap, QpNum(99)) else {
            panic!("ConnectX cap must construct RdmaNativeEscape");
        };

        // 1. SMART per-thread doorbell allocation for >32 cores (64 and 128 threads): every
        //    worker thread gets a unique, lock-free 64-byte aligned BlueFlame MMIO doorbell slot.
        let policy_64 = escape.smart_policy(64, SMART_DEFAULT_MAX_INFLIGHT_WQES).unwrap();
        assert_eq!(policy_64.doorbell_affinity, DoorbellAffinity::PerThread);
        assert_eq!(policy_64.worker_threads, 64);
        assert_eq!(policy_64.max_inflight_wqes, SMART_DEFAULT_MAX_INFLIGHT_WQES);
        assert_eq!(policy_64.blueflame_inline_max_bytes, BLUEFLAME_INLINE_MAX_BYTES);

        for tid in 0..64u16 {
            let slot = policy_64.doorbell_for_thread(tid).unwrap();
            assert_eq!(slot.thread_id, tid);
            assert_eq!(slot.uar_doorbell_id, tid);
            assert_eq!(slot.blueflame_reg_offset, u32::from(tid) * (MLX5_BF_ALIGNMENT as u32));
            assert_eq!(slot.blueflame_reg_offset % (MLX5_BF_ALIGNMENT as u32), 0);
            assert!(slot.lock_free);
        }
        assert_eq!(
            policy_64.doorbell_for_thread(64),
            Err(FastNetError::InvalidWorkerThread { thread_id: 64, worker_threads: 64 })
        );

        let policy_128 = Mlx5SmartPolicy::for_bare_metal_mlx5(128, 32).unwrap();
        assert_eq!(policy_128.doorbell_for_thread(127).unwrap().uar_doorbell_id, 127);

        // 2. Shared doorbell MUST be refused above 32 threads (SMART ASPLOS '24 74% cliff).
        assert_eq!(
            Mlx5SmartPolicy::try_new(
                DoorbellAffinity::SharedBounded,
                33,
                SMART_DEFAULT_MAX_INFLIGHT_WQES,
                BLUEFLAME_INLINE_MAX_BYTES,
            ),
            Err(FastNetError::SharedDoorbellCliff {
                worker_threads: 33,
                max_shared_threads: SMART_SHARED_DOORBELL_CLIFF_THREADS,
            })
        );
        assert!(
            Mlx5SmartPolicy::try_new(
                DoorbellAffinity::SharedBounded,
                32,
                SMART_DEFAULT_MAX_INFLIGHT_WQES,
                BLUEFLAME_INLINE_MAX_BYTES,
            )
            .is_ok()
        );

        // 3. Bounded WQE in-flight depth prevents RNIC WQE-cache thrashing.
        assert_eq!(policy_64.admit_inflight(48, 16), Ok(64));
        assert_eq!(
            policy_64.admit_inflight(48, 17),
            Err(FastNetError::InflightWqeLimitExceeded { requested: 65, max_inflight: 64 })
        );

        // 4. All-MMIO BlueFlame inline <= 256 B (CAS digest lookups) vs Registered DMA > 256 B.
        assert_eq!(BLUEFLAME_INLINE_MAX_BYTES, 256);
        assert_eq!(policy_64.classify_wqe(0), Err(FastNetError::ZeroLengthPayload));
        assert_eq!(
            policy_64.classify_wqe(32),
            Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: 32 })
        );
        assert_eq!(
            policy_64.classify_wqe(64),
            Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: 64 })
        );
        assert_eq!(
            policy_64.classify_wqe(256),
            Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: 256 })
        );
        assert_eq!(
            escape.classify_send_transport(256),
            Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: 256 })
        );
        assert_eq!(
            policy_64.classify_wqe(257),
            Ok(Mlx5WqeTransport::RegisteredDma { payload_bytes: 257 })
        );
        assert_eq!(
            escape.classify_send_transport(257),
            Ok(Mlx5WqeTransport::RegisteredDma { payload_bytes: 257 })
        );
        assert_eq!(
            policy_64.classify_wqe(4096),
            Ok(Mlx5WqeTransport::RegisteredDma { payload_bytes: 4096 })
        );
    }
}
