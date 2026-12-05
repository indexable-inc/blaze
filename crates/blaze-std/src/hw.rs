//! Hardware-floor capability probes, datapath planners, and zero-C-library RDMA / NVMe wire ring
//! batchers (`bstd::hw`).
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero heap allocations,
//! zero stored allocators, zero `core::fmt`, and zero `as` casts:
//!
//! 1. **Strong Newtypes & Explicit Policy Enums (Rule 73, Rule 83):**
//!    - [`NumaNode`], [`MrKey`], [`Lba`], [`QueueDepth`], [`CoreId`], [`QueueId`], [`QpNum`],
//!      [`NvmeNsId`], [`NvmeCid`], [`DmaAddr`], [`WrId`], and [`ActorIndex`] prevent parameter
//!      transposition at API boundaries.
//!    - [`BypassPolicy`], [`SignaledMode`], [`RdmaFence`], [`FuaMode`], and [`PhaseTag`] replace
//!      ambiguous `bool` flags so callers cannot silently fall off the hardware floor.
//! 2. **NIC & RDMA Verbs ([`NicKind`], [`NicCaps`], [`NetDatapath`], [`MrRegion`], [`RdmaWr`],
//!    [`RdmaDoorbellBatch`], [`RdmaSqBatch`], [`RdmaSqWriter`]):**
//!    - Models Mellanox ConnectX-5/6/7/8 InfiniBand & RoCEv2 (`ibverbs`), Intel E810 (`AF_XDP`),
//!      AWS ENA (`io_uring` `SEND_ZC` / `PBUF_RING`), Windows `RIO`, `virtio-net`, and Apple
//!      loopback.
//!    - [`NicCaps::plan_datapath`] strictly enforces [`BypassPolicy::RequireKernelBypass`] with
//!      [`HwError::KernelBypassUnavailable`] — never silently falling back to kernel sockets
//!      (Rule 3).
//!    - [`RdmaSqBatch`] + Rule-91 narrow push-only [`RdmaSqWriter`] automatically selects
//!      `IBV_SEND_INLINE` (`<= rdma_inline_max`, zero PCIe DMA read) vs registered [`MrKey`] DMA,
//!      amortizes `IBV_SEND_SIGNALED` under [`SignaledMode::LastInBatch`], and batches up to `CAP`
//!      WQEs behind **1 PCIe MMIO doorbell write**.
//! 3. **NVMe / Block Storage & Pure-Rust NVMe 64 B SQE / 16 B CQE Ring Batcher ([`BlockHwKind`],
//!    [`BlockHwCaps`], [`BlockDatapath`], [`NvmeOpcode`], [`NvmeSqe`], [`NvmeCqe`],
//!    [`NvmeSqBatch`], [`NvmeSqWriter`]):**
//!    - Validates Linux 7.0 `RWF_ATOMIC` untorn hardware atomic writes
//!      ([`BlockHwCaps::supports_untorn_atomic`], [`BlockHwCaps::validate_atomic_write`]) proving
//!      when `bstd::storage::CowBlockStore` receives hardware-untorn 4 KiB superblock commits.
//!    - 100% pure-Rust NVMe 2.0 wire descriptors (`size_of::<NvmeSqe>() == 64`,
//!      `size_of::<NvmeCqe>() == 16`) with zero `libspdk` / `liburing` / `libibverbs` FFI and
//!      Rule-91 narrow [`NvmeSqWriter`] single-doorbell batching.
//! 4. **CPU / SIMD / SFI, GPU, NUMA Locality & Canonical Profiles ([`CpuArch`], [`CpuCaps`],
//!    [`SimdTier`], [`GpuKind`], [`GpuCaps`], [`NumaPinPlan`], [`MachineCaps`]):**
//!    - Detects best SIMD tier (`Avx512` > `Sve2` > `Avx2` > `Neon` > `Scalar`) and AArch64 strict
//!      SFI (`arm_bti && arm_ssbs` for `SpectrePolicy` / `blaze-sfi-verify`).
//!    - [`MachineCaps::plan_actor_pin`] pins each actor worker core onto the exact same
//!      [`NumaNode`] as its NIC RX/TX queue and NVMe submission queue (zero cross-socket traffic).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::mem::size_of;

use blaze_int::Cast;
use blaze_text::{Put, Show, Writes};

pub use crate::net::fast::{
    AfXdpRingState, BlueFlameSubmission, DEFAULT_TOEPLITZ_RSS_KEY, FastDatapathCap,
    FastDatapathTier, FastNetError, IoUringUdpConfig, ProbeInputs, RdmaNativeEscape,
    RdmaTransportMode, SpscRingCursor, UdpGroSliceIter, UdpGsoBatch, UmemSlabSpec, ZcrxConfig,
    ecmp_src_port, probe_fast_datapath_simulated, solve_rss_src_port_for_queue,
    steer_actor_shard_port, toeplitz_rss_hash_v4,
};

// ============================================================================
// Part 1: Strong Newtypes, Policy Enums, and Typed Errors (Rule 3, 19, 73)
// ============================================================================

/// Standard 4 KiB hardware page size (bytes) used for NVMe PRP alignment and CoW superblocks.
pub const PAGE_BYTES_4K: u32 = 4096;

/// Standard 4 KiB hardware page size as `u64`.
pub const PAGE_BYTES_4K_U64: u64 = 4096;

/// Maximum logical blocks addressable in a single NVMe Read/Write command (`nlb` is 16-bit 0-based).
pub const NVME_MAX_BLOCKS_PER_CMD: u32 = 65_536;

/// `IBV_SEND_FENCE` work-request flag bit.
pub const IBV_SEND_FENCE: u32 = 1 << 0;
/// `IBV_SEND_SIGNALED` work-request flag bit.
pub const IBV_SEND_SIGNALED: u32 = 1 << 1;
/// `IBV_SEND_SOLICITED` work-request flag bit.
pub const IBV_SEND_SOLICITED: u32 = 1 << 2;
/// `IBV_SEND_INLINE` work-request flag bit (payload embedded in WQE, zero PCIe DMA read).
pub const IBV_SEND_INLINE: u32 = 1 << 3;

/// NVMe CDW12 Force Unit Access bit (`FUA`, bit 30).
pub const NVME_RW_FUA: u32 = 1 << 30;
/// NVMe CDW12 Limited Retry bit (`LR`, bit 31).
pub const NVME_RW_LR: u32 = 1 << 31;
/// NVMe Dataset Management CDW11 Attribute Deallocate bit (`AD`, bit 2 — TRIM).
pub const NVME_DSM_ATTR_DEALLOCATE: u32 = 1 << 2;

/// Zero-cost NUMA domain identifier (socket / memory controller locality domain).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NumaNode(pub u8);

impl NumaNode {
    /// Raw `u8` NUMA node index.
    #[inline]
    #[must_use]
    pub const fn as_u8(self) -> u8 {
        self.0
    }
}

impl Show for NumaNode {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("numa#").int(self.0);
    }
}

/// Registered RDMA Memory Region key (`lkey` or `rkey`; `0` is invalid).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MrKey(pub u32);

impl MrKey {
    /// Sentinel invalid memory region key.
    pub const INVALID: Self = Self(0);

    /// Validates that `raw` is non-zero before constructing an [`MrKey`].
    #[inline]
    pub const fn try_new(raw: u32) -> Result<Self, HwError> {
        if raw == 0 {
            Err(HwError::InvalidMrKey)
        } else {
            Ok(Self(raw))
        }
    }

    /// Raw 32-bit hardware memory key.
    #[inline]
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.0
    }

    /// Returns `true` if this key is non-zero.
    #[inline]
    #[must_use]
    pub const fn is_valid(self) -> bool {
        self.0 != 0
    }
}

impl Show for MrKey {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("mr#0x").hex(self.0);
    }
}

/// Hardware Logical Block Address (LBA).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lba(pub u64);

impl Lba {
    /// Raw 64-bit LBA.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }

    /// Checked addition of `blocks` to this LBA.
    #[inline]
    #[must_use]
    pub const fn checked_add(self, blocks: u64) -> Option<Self> {
        match self.0.checked_add(blocks) {
            Some(v) => Some(Self(v)),
            None => None,
        }
    }
}

impl Show for Lba {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("lba#").int(self.0);
    }
}

/// Hardware submission/completion queue depth (entry count).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QueueDepth(pub u16);

impl QueueDepth {
    /// Raw queue depth entry count.
    #[inline]
    #[must_use]
    pub const fn as_u16(self) -> u16 {
        self.0
    }
}

impl Show for QueueDepth {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("qd=").int(self.0);
    }
}

/// Physical CPU core identifier.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CoreId(pub u16);

impl CoreId {
    /// Raw physical core index.
    #[inline]
    #[must_use]
    pub const fn as_u16(self) -> u16 {
        self.0
    }
}

impl Show for CoreId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("core#").int(self.0);
    }
}

/// Hardware NIC queue or NVMe submission queue identifier.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QueueId(pub u16);

impl QueueId {
    /// Raw hardware queue index.
    #[inline]
    #[must_use]
    pub const fn as_u16(self) -> u16 {
        self.0
    }
}

impl Show for QueueId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("q#").int(self.0);
    }
}

/// RDMA Queue Pair number (`qp_num`).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QpNum(pub u32);

impl QpNum {
    /// Raw 32-bit Queue Pair number.
    #[inline]
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

impl Show for QpNum {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("qp#").int(self.0);
    }
}

/// NVMe Namespace Identifier (`nsid`; valid namespaces are 1-based).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NvmeNsId(pub u32);

impl NvmeNsId {
    /// Default primary NVMe namespace (`NSID = 1`).
    pub const PRIMARY: Self = Self(1);

    /// Validates that `raw` is non-zero before constructing an [`NvmeNsId`].
    #[inline]
    pub const fn try_new(raw: u32) -> Result<Self, HwError> {
        if raw == 0 {
            Err(HwError::InvalidNamespaceId)
        } else {
            Ok(Self(raw))
        }
    }

    /// Raw 32-bit namespace identifier.
    #[inline]
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

impl Show for NvmeNsId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("ns#").int(self.0);
    }
}

/// NVMe 16-bit Command Identifier (`cid`), echoed by hardware in [`NvmeCqe::cid`].
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NvmeCid(pub u16);

impl NvmeCid {
    /// Raw 16-bit command identifier.
    #[inline]
    #[must_use]
    pub const fn as_u16(self) -> u16 {
        self.0
    }
}

impl Show for NvmeCid {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("cid#").int(self.0);
    }
}

/// Physical or IOVA DMA address (used for RDMA MR addresses and NVMe PRP1/PRP2 pointers).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DmaAddr(pub u64);

impl DmaAddr {
    /// Null / unused DMA pointer (`0`).
    pub const NULL: Self = Self(0);

    /// Raw 64-bit DMA address.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }

    /// Returns `true` if this DMA address is zero.
    #[inline]
    #[must_use]
    pub const fn is_null(self) -> bool {
        self.0 == 0
    }

    /// Checked addition of `offset` bytes to this DMA address.
    #[inline]
    #[must_use]
    pub const fn checked_add(self, offset: u64) -> Option<Self> {
        match self.0.checked_add(offset) {
            Some(v) => Some(Self(v)),
            None => None,
        }
    }

    /// Returns `true` when `align` is a non-zero power of two and `self` is aligned to `align`.
    #[inline]
    #[must_use]
    pub const fn is_aligned_to(self, align: u64) -> bool {
        align != 0 && align.is_power_of_two() && (self.0 & (align - 1)) == 0
    }
}

impl Show for DmaAddr {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("0x").hex(self.0);
    }
}

/// RDMA Work Request identifier (`wr_id`).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WrId(pub u64);

impl WrId {
    /// Raw 64-bit work request id.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

impl Show for WrId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("wr#").int(self.0);
    }
}

/// Logical actor worker index for NUMA locality pinning.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ActorIndex(pub u32);

impl ActorIndex {
    /// Raw 32-bit actor index.
    #[inline]
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

impl Show for ActorIndex {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("actor#").int(self.0);
    }
}

/// Explicit kernel-bypass admission policy for [`NicCaps::plan_datapath`] (Rule 3, Rule 73).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum BypassPolicy {
    /// Strictly require true hardware kernel bypass (`RDMA verbs` or `AF_XDP` zero-copy).
    /// Fails loudly with [`HwError::KernelBypassUnavailable`] if absent — NEVER silently falls
    /// back to `io_uring`, Windows `RIO`, or `KernelCoalesced`.
    RequireKernelBypass,
    /// Prefer kernel bypass when available, otherwise select the fastest zero-copy or coalesced
    /// OS socket datapath.
    AllowKernelSocket,
}

impl Show for BypassPolicy {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::RequireKernelBypass => out.str("RequireKernelBypass"),
            Self::AllowKernelSocket => out.str("AllowKernelSocket"),
        };
    }
}

/// Explicit RDMA completion signaling policy (`IBV_SEND_SIGNALED`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum SignaledMode {
    /// Amortized signaling: only the final WQE in a doorbell batch sets `IBV_SEND_SIGNALED`
    /// (exactly 1 CQE per PCIe MMIO doorbell write).
    LastInBatch,
    /// Signal every WQE individually (for latency profiling or isolated completions).
    EveryWqe,
}

impl Show for SignaledMode {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::LastInBatch => out.str("LastInBatch"),
            Self::EveryWqe => out.str("EveryWqe"),
        };
    }
}

/// Explicit RDMA read-after-read/write fence policy (`IBV_SEND_FENCE`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum RdmaFence {
    /// Do not fence against prior RDMA Read operations.
    Unfenced,
    /// Wait for all prior RDMA Read operations on this QP to complete (`IBV_SEND_FENCE`).
    FencePriorReads,
}

impl Show for RdmaFence {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Unfenced => out.str("Unfenced"),
            Self::FencePriorReads => out.str("FencePriorReads"),
        };
    }
}

/// Explicit NVMe write durability policy (`NVME_RW_FUA`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum FuaMode {
    /// Force Unit Access (`NVME_RW_FUA = 1 << 30`): commit directly through volatile write cache
    /// to non-volatile media. Fails loudly with [`HwError::FuaUnsupported`] if the drive lacks FUA.
    ForceUnitAccess,
    /// Volatile write-back cache (requires explicit [`NvmeOpcode::Flush`] for durability).
    VolatileCache,
}

impl Show for FuaMode {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::ForceUnitAccess => out.str("ForceUnitAccess"),
            Self::VolatileCache => out.str("VolatileCache"),
        };
    }
}

/// NVMe Completion Queue phase polarity bit (flipped every time the CQ ring wraps).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum PhaseTag {
    /// Expected phase bit is `0`.
    Zero,
    /// Expected phase bit is `1`.
    One,
}

impl PhaseTag {
    /// Returns the flipped phase polarity for the next CQ ring wrap.
    #[inline]
    #[must_use]
    pub const fn flip(self) -> Self {
        match self {
            Self::Zero => Self::One,
            Self::One => Self::Zero,
        }
    }

    /// Encodes this phase tag as bit 0 of NVMe CQE DW3[31:16].
    #[inline]
    #[must_use]
    pub const fn bit(self) -> u16 {
        match self {
            Self::Zero => 0,
            Self::One => 1,
        }
    }

    /// Decodes bit 0 of NVMe CQE DW3[31:16].
    #[inline]
    #[must_use]
    pub const fn from_status_and_phase(status_and_phase: u16) -> Self {
        if (status_and_phase & 1) == 0 { Self::Zero } else { Self::One }
    }
}

impl Show for PhaseTag {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Zero => out.str("phase=0"),
            Self::One => out.str("phase=1"),
        };
    }
}

/// Typed hardware-floor errors (Rule 3 & Rule 19: always names the device, limit, or invariant).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum HwError {
    /// Caller requested [`BypassPolicy::RequireKernelBypass`] on a NIC without hardware bypass.
    KernelBypassUnavailable { nic: NicKind },
    /// Attempted to construct an RDMA SQ batch on a NIC with `rdma_verbs == false`.
    RdmaUnsupported { nic: NicKind },
    /// Fixed-capacity submission queue batch is full (Rule 18 bounded capacity).
    BatchFull { capacity: usize },
    /// Attempted to ring a hardware doorbell on an empty submission batch.
    EmptyBatch,
    /// Memory region key was zero (`MrKey::INVALID`).
    InvalidMrKey,
    /// DMA / `TenantMemorySlice` / PRP address was null or misaligned.
    UnalignedAddress { addr: DmaAddr, required_align: u64 },
    /// Memory region or transfer length was zero.
    ZeroLengthTransfer,
    /// Offset + length exceeded the registered [`MrRegion`] bounds.
    RegionOutOfBounds { offset: u64, byte_len: u32, region_len: u64 },
    /// Explicit `SendInline` payload exceeded `NicCaps::rdma_inline_max`.
    InlinePayloadTooLarge { byte_len: u32, max_inline: u16 },
    /// Scatter-gather entry count was zero or exceeded `NicCaps::rdma_max_sge`.
    SgeLimitExceeded { requested: u8, max_sge: u8 },
    /// NVMe namespace identifier was zero.
    InvalidNamespaceId,
    /// NVMe block size was zero or not a power of two.
    InvalidBlockSize { logical_block_bytes: u32 },
    /// NVMe Read/Write block count was zero or exceeded 65,536 blocks.
    InvalidBlockCount { block_count: u32, max_blocks: u32 },
    /// Multi-page NVMe transfer lacked a non-null 4 KiB-aligned `prp2` entry.
    MissingPrp2 { transfer_bytes: u64 },
    /// NVMe `FuaMode::ForceUnitAccess` requested on a block device with `fua == false`.
    FuaUnsupported { kind: BlockHwKind },
    /// NVMe Dataset Management TRIM requested on a block device with `discard_trim == false` or
    /// invalid range count (`0`).
    TrimUnsupported { kind: BlockHwKind, range_count: u8 },
    /// Requested `RWF_ATOMIC` untorn write violated `[min, max]`, power-of-2 size, or alignment.
    AtomicWriteUnsupported { byte_offset: u64, bytes: u32, min_unit: u32, max_unit: u32 },
    /// NVMe CQE phase tag did not match the ring's expected phase (not yet written by controller).
    CqePhaseMismatch { expected: PhaseTag, observed: PhaseTag, cid: NvmeCid },
    /// NVMe controller reported a non-zero CQE status code.
    NvmeCompletionError { cid: NvmeCid, status_code_type: u8, status_code: u8 },
    /// Machine topology had zero physical cores or zero NUMA nodes.
    InvalidTopology { physical_cores: u16, numa_nodes: u8 },
}

impl Show for HwError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::KernelBypassUnavailable { nic } => {
                out.str("kernel bypass required but unavailable on NIC ").show(nic);
            }
            Self::RdmaUnsupported { nic } => {
                out.str("RDMA verbs unsupported on NIC ").show(nic);
            }
            Self::BatchFull { capacity } => {
                out.str("hardware SQ batch full (capacity ").int(*capacity).byte(b')');
            }
            Self::EmptyBatch => {
                out.str("cannot ring hardware doorbell on empty SQ batch");
            }
            Self::InvalidMrKey => {
                out.str("invalid zero RDMA MrKey");
            }
            Self::UnalignedAddress { addr, required_align } => {
                out.str("DMA address ")
                    .show(addr)
                    .str(" does not meet required alignment ")
                    .int(*required_align);
            }
            Self::ZeroLengthTransfer => {
                out.str("zero-length hardware DMA transfer refused");
            }
            Self::RegionOutOfBounds { offset, byte_len, region_len } => {
                out.str("RDMA slice [")
                    .int(*offset)
                    .str(" + ")
                    .int(*byte_len)
                    .str("] exceeds MrRegion length ")
                    .int(*region_len);
            }
            Self::InlinePayloadTooLarge { byte_len, max_inline } => {
                out.str("RDMA inline payload ")
                    .int(*byte_len)
                    .str(" B exceeds HCA rdma_inline_max ")
                    .int(*max_inline)
                    .str(" B");
            }
            Self::SgeLimitExceeded { requested, max_sge } => {
                out.str("RDMA SGE count ")
                    .int(*requested)
                    .str(" invalid for HCA rdma_max_sge ")
                    .int(*max_sge);
            }
            Self::InvalidNamespaceId => {
                out.str("NVMe namespace id (nsid) must be non-zero");
            }
            Self::InvalidBlockSize { logical_block_bytes } => {
                out.str("NVMe logical_block_bytes ")
                    .int(*logical_block_bytes)
                    .str(" must be a non-zero power of two");
            }
            Self::InvalidBlockCount { block_count, max_blocks } => {
                out.str("NVMe block_count ")
                    .int(*block_count)
                    .str(" outside 1..=")
                    .int(*max_blocks);
            }
            Self::MissingPrp2 { transfer_bytes } => {
                out.str("NVMe transfer of ")
                    .int(*transfer_bytes)
                    .str(" B crosses 4 KiB page boundary and requires non-null 4 KiB-aligned prp2");
            }
            Self::FuaUnsupported { kind } => {
                out.str("NVMe ForceUnitAccess (FUA) unsupported on block device ").show(kind);
            }
            Self::TrimUnsupported { kind, range_count } => {
                out.str("NVMe DatasetMgmtTrim unsupported on ")
                    .show(kind)
                    .str(" (range_count=")
                    .int(*range_count)
                    .byte(b')');
            }
            Self::AtomicWriteUnsupported { byte_offset, bytes, min_unit, max_unit } => {
                out.str("RWF_ATOMIC write offset=")
                    .int(*byte_offset)
                    .str(" bytes=")
                    .int(*bytes)
                    .str(" unsupported (hardware range ")
                    .int(*min_unit)
                    .str("..=")
                    .int(*max_unit)
                    .byte(b')');
            }
            Self::CqePhaseMismatch { expected, observed, cid } => {
                out.str("NVMe CQE ")
                    .show(cid)
                    .str(" phase mismatch: expected ")
                    .show(expected)
                    .str(", observed ")
                    .show(observed);
            }
            Self::NvmeCompletionError { cid, status_code_type, status_code } => {
                out.str("NVMe completion error for ")
                    .show(cid)
                    .str(" (SCT=0x")
                    .hex(*status_code_type)
                    .str(", SC=0x")
                    .hex(*status_code)
                    .byte(b')');
            }
            Self::InvalidTopology { physical_cores, numa_nodes } => {
                out.str("invalid CPU topology (physical_cores=")
                    .int(*physical_cores)
                    .str(", numa_nodes=")
                    .int(*numa_nodes)
                    .byte(b')');
            }
        }
    }
}

// ============================================================================
// Part 2: NIC & RDMA Verbs (`NicKind`, `NicCaps`, `NetDatapath`, `RdmaSqBatch`)
// ============================================================================

/// Hardware Network Interface Controller family.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum NicKind {
    /// NVIDIA/Mellanox ConnectX-5/6/7/8 InfiniBand & RoCEv2 (`ibverbs` RDMA + GPUDirect).
    MellanoxConnectX,
    /// Intel Ethernet E810 (`AF_XDP` zero-copy + hardware DDP/RSS).
    IntelE810,
    /// AWS Elastic Network Adapter (`io_uring` `SEND_ZC`, `PBUF_RING`, UDP GSO/GRO).
    AwsEna,
    /// Paravirtualized `virtio-net` NIC.
    VirtioNet,
    /// Apple Silicon loopback / Thunderbolt / local fabric.
    AppleLoopback,
    /// Windows Registered I/O (`RIO`) capable NIC.
    WindowsRio,
    /// Generic kernel TCP/UDP socket NIC without bypass acceleration.
    GenericKernel,
}

impl Show for NicKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::MellanoxConnectX => out.str("MellanoxConnectX"),
            Self::IntelE810 => out.str("IntelE810"),
            Self::AwsEna => out.str("AwsEna"),
            Self::VirtioNet => out.str("VirtioNet"),
            Self::AppleLoopback => out.str("AppleLoopback"),
            Self::WindowsRio => out.str("WindowsRio"),
            Self::GenericKernel => out.str("GenericKernel"),
        };
    }
}

/// Network workload classification guiding datapath ring sizing and coalescing.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum NetWorkload {
    /// Latency-critical tiny cross-node actor RPC messages (exploits `IBV_SEND_INLINE`).
    ActorRpc,
    /// High-throughput cross-node `TenantMemorySlice` bulk RDMA Write/Read or TCP streaming.
    BulkTransfer,
    /// High-PPS packet / QUIC / UDP datagram fan-out (exploits `AF_XDP` or UDP GSO/GRO).
    PacketDatagram,
    /// Cross-node GPU collective / tensor transfer (enables GPUDirect RDMA when supported).
    GpuCollective,
}

impl Show for NetWorkload {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::ActorRpc => out.str("ActorRpc"),
            Self::BulkTransfer => out.str("BulkTransfer"),
            Self::PacketDatagram => out.str("PacketDatagram"),
            Self::GpuCollective => out.str("GpuCollective"),
        };
    }
}

/// Hardware NIC capabilities probed once at startup by a platform driver (sans-IO data).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NicCaps {
    /// NIC hardware family.
    pub kind: NicKind,
    /// Link speed in Gbps (e.g., `400` for ConnectX-7 NDR/400GbE).
    pub link_gbps: u16,
    /// Maximum Transmission Unit in bytes (e.g., `4200` RoCEv2, `9001` AWS jumbo, `1500` std).
    pub mtu: u16,
    /// Number of hardware RX queues available for RSS / per-core affinity.
    pub rx_queues: u16,
    /// Number of hardware TX queues available for lock-free per-core submission.
    pub tx_queues: u16,
    /// NUMA socket hosting this NIC's PCIe root complex.
    pub numa_node: NumaNode,
    /// Hardware RDMA verbs (`ibverbs` / RoCEv2 / InfiniBand) available.
    pub rdma_verbs: bool,
    /// Maximum inline payload copied directly into the WQE (e.g., `256..=512` B on ConnectX).
    pub rdma_inline_max: u16,
    /// Maximum scatter-gather entries per RDMA WQE.
    pub rdma_max_sge: u8,
    /// PCIe peer-to-peer GPUDirect RDMA supported by this NIC.
    pub gpudirect_rdma: bool,
    /// Linux `AF_XDP` zero-copy UMEM datapath supported.
    pub af_xdp_zerocopy: bool,
    /// Linux `io_uring` `IORING_OP_SEND_ZC` zero-copy transmit supported.
    pub io_uring_send_zc: bool,
    /// Linux `io_uring` provided buffer rings (`IORING_REGISTER_PBUF_RING`) supported.
    pub io_uring_pbuf_ring: bool,
    /// Windows Registered I/O (`RIO`) supported.
    pub windows_rio: bool,
    /// Hardware UDP Generic Segmentation Offload / Generic Receive Offload.
    pub udp_gso_gro: bool,
    /// Hardware Receive Side Scaling with Toeplitz hashing.
    pub rss_toeplitz: bool,
}

/// Selected hardware network datapath produced by [`NicCaps::plan_datapath`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum NetDatapath {
    /// Hardware RDMA Verbs queue pairs (ConnectX InfiniBand / RoCEv2).
    RdmaVerbs {
        inline_max: u16,
        max_sge: u8,
        sq_depth: QueueDepth,
        gpudirect: bool,
    },
    /// Linux `AF_XDP` zero-copy UMEM ring datapath.
    AfXdpZeroCopy {
        frame_bytes: u16,
        fill_ring_entries: QueueDepth,
    },
    /// Linux `io_uring` zero-copy send + provided buffer ring datapath.
    IoUringZeroCopy {
        pbuf_entries: QueueDepth,
        send_zc: bool,
        udp_gso: bool,
    },
    /// Windows Registered I/O (`RIO`) pre-registered completion/request queue datapath.
    WindowsRio {
        cq_entries: QueueDepth,
    },
    /// Standard OS kernel socket datapath with explicit buffer sizing and `TCP_NODELAY`.
    KernelCoalesced {
        tx_buf_bytes: u32,
        tcp_nodelay: bool,
    },
}

impl Show for NetDatapath {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::RdmaVerbs { inline_max, max_sge, sq_depth, gpudirect } => {
                out.str("RdmaVerbs(inline=")
                    .int(*inline_max)
                    .str("B, sge=")
                    .int(*max_sge)
                    .str(", ")
                    .show(sq_depth)
                    .str(", gpudirect=")
                    .str(if *gpudirect { "true" } else { "false" })
                    .byte(b')');
            }
            Self::AfXdpZeroCopy { frame_bytes, fill_ring_entries } => {
                out.str("AfXdpZeroCopy(frame=")
                    .int(*frame_bytes)
                    .str("B, ")
                    .show(fill_ring_entries)
                    .byte(b')');
            }
            Self::IoUringZeroCopy { pbuf_entries, send_zc, udp_gso } => {
                out.str("IoUringZeroCopy(")
                    .show(pbuf_entries)
                    .str(", send_zc=")
                    .str(if *send_zc { "true" } else { "false" })
                    .str(", udp_gso=")
                    .str(if *udp_gso { "true" } else { "false" })
                    .byte(b')');
            }
            Self::WindowsRio { cq_entries } => {
                out.str("WindowsRio(").show(cq_entries).byte(b')');
            }
            Self::KernelCoalesced { tx_buf_bytes, tcp_nodelay } => {
                out.str("KernelCoalesced(tx=")
                    .int(*tx_buf_bytes)
                    .str("B, nodelay=")
                    .str(if *tcp_nodelay { "true" } else { "false" })
                    .byte(b')');
            }
        }
    }
}

impl NicCaps {
    /// Projects a probed [`FastDatapathCap`] (from `bstd::net::fast::probe_fast_datapath`) into
    /// a [`NicCaps`] profile ready for [`NicCaps::plan_datapath`] and [`RdmaSqBatch::try_new`].
    #[inline]
    #[must_use]
    pub const fn from_fast_datapath(
        cap: &FastDatapathCap,
        link_gbps: u16,
        mtu: u16,
        queues: u16,
        numa_node: NumaNode,
    ) -> Self {
        cap.to_nic_caps(link_gbps, mtu, queues, numa_node)
    }

    /// Returns `true` when this NIC supports true hardware kernel bypass (`RDMA verbs` or
    /// `AF_XDP` zero-copy).
    #[inline]
    #[must_use]
    pub const fn has_kernel_bypass(&self) -> bool {
        self.rdma_verbs || self.af_xdp_zerocopy
    }

    /// Selects the highest-floor network datapath for `workload` under `bypass`.
    ///
    /// When `bypass == BypassPolicy::RequireKernelBypass`, refuses any non-bypass NIC with
    /// [`HwError::KernelBypassUnavailable`] instead of silently falling back (Rule 3).
    #[must_use = "datapath planning fails loudly when required kernel bypass is absent"]
    pub const fn plan_datapath(
        &self,
        workload: NetWorkload,
        bypass: BypassPolicy,
    ) -> Result<NetDatapath, HwError> {
        self.plan_datapath_inner(workload, bypass, self.gpudirect_rdma)
    }

    /// Like [`NicCaps::plan_datapath`], intersecting `gpudirect` with `gpu.gpudirect_rdma` so
    /// GPUDirect RDMA is enabled only when BOTH the NIC and GPU hardware support PCIe P2P RDMA.
    #[must_use = "datapath planning fails loudly when required kernel bypass is absent"]
    pub const fn plan_datapath_with_gpu(
        &self,
        gpu: &GpuCaps,
        workload: NetWorkload,
        bypass: BypassPolicy,
    ) -> Result<NetDatapath, HwError> {
        let gpudirect = self.gpudirect_rdma && gpu.is_present() && gpu.gpudirect_rdma;
        self.plan_datapath_inner(workload, bypass, gpudirect)
    }

    const fn plan_datapath_inner(
        &self,
        workload: NetWorkload,
        bypass: BypassPolicy,
        gpudirect: bool,
    ) -> Result<NetDatapath, HwError> {
        if self.rdma_verbs {
            let sq_depth = match workload {
                NetWorkload::ActorRpc => QueueDepth(512),
                NetWorkload::BulkTransfer | NetWorkload::GpuCollective => QueueDepth(1024),
                NetWorkload::PacketDatagram => QueueDepth(512),
            };
            return Ok(NetDatapath::RdmaVerbs {
                inline_max: self.rdma_inline_max,
                max_sge: self.rdma_max_sge,
                sq_depth,
                gpudirect,
            });
        }

        if self.af_xdp_zerocopy {
            let frame_bytes = if self.mtu > 2048 { 4096 } else { 2048 };
            let fill_ring_entries = match workload {
                NetWorkload::PacketDatagram | NetWorkload::BulkTransfer => QueueDepth(4096),
                NetWorkload::ActorRpc | NetWorkload::GpuCollective => QueueDepth(2048),
            };
            return Ok(NetDatapath::AfXdpZeroCopy { frame_bytes, fill_ring_entries });
        }

        // Rule 3 (`no-fallback`): never silently fall back to kernel sockets or io_uring when
        // the caller explicitly demanded hardware kernel bypass.
        if matches!(bypass, BypassPolicy::RequireKernelBypass) {
            return Err(HwError::KernelBypassUnavailable { nic: self.kind });
        }

        if self.io_uring_send_zc || self.io_uring_pbuf_ring {
            let pbuf_entries = match workload {
                NetWorkload::BulkTransfer | NetWorkload::PacketDatagram => QueueDepth(2048),
                NetWorkload::ActorRpc | NetWorkload::GpuCollective => QueueDepth(1024),
            };
            return Ok(NetDatapath::IoUringZeroCopy {
                pbuf_entries,
                send_zc: self.io_uring_send_zc,
                udp_gso: self.udp_gso_gro,
            });
        }

        if self.windows_rio {
            let cq_entries = match workload {
                NetWorkload::BulkTransfer => QueueDepth(2048),
                NetWorkload::ActorRpc | NetWorkload::PacketDatagram | NetWorkload::GpuCollective => {
                    QueueDepth(1024)
                }
            };
            return Ok(NetDatapath::WindowsRio { cq_entries });
        }

        let (tx_buf_bytes, tcp_nodelay) = match workload {
            NetWorkload::ActorRpc => (65_536, true),
            NetWorkload::BulkTransfer | NetWorkload::GpuCollective => (1_048_576, false),
            NetWorkload::PacketDatagram => (262_144, true),
        };
        Ok(NetDatapath::KernelCoalesced { tx_buf_bytes, tcp_nodelay })
    }
}

/// Verified RDMA Memory Region backing a registered `TenantMemorySlice` (Rule 74 verify-once).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct MrRegion {
    base_addr: DmaAddr,
    byte_len: u64,
    lkey: MrKey,
    rkey: MrKey,
    align_bytes: u32,
}

/// Named arguments for constructing a verified [`MrRegion`] (Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct MrRegionSpec {
    /// Base DMA/virtual address of the registered `TenantMemorySlice`.
    pub base_addr: DmaAddr,
    /// Total registered byte length (must be non-zero).
    pub byte_len: u64,
    /// Local hardware memory key (`lkey`, must be non-zero).
    pub lkey: MrKey,
    /// Remote hardware memory key (`rkey`, must be non-zero).
    pub rkey: MrKey,
    /// Required base alignment in bytes (power of two; default 64 B cache-line alignment).
    pub align_bytes: u32 = 64,
}

impl MrRegion {
    /// Validates and constructs a registered [`MrRegion`] once (Rule 74).
    pub const fn try_new(spec: MrRegionSpec) -> Result<Self, HwError> {
        if !spec.lkey.is_valid() || !spec.rkey.is_valid() {
            return Err(HwError::InvalidMrKey);
        }
        if spec.byte_len == 0 {
            return Err(HwError::ZeroLengthTransfer);
        }
        let align_u64 = Cast::<u32, u64>::widen(spec.align_bytes);
        if spec.base_addr.is_null() || !spec.base_addr.is_aligned_to(align_u64) {
            return Err(HwError::UnalignedAddress {
                addr: spec.base_addr,
                required_align: align_u64,
            });
        }
        if spec.base_addr.checked_add(spec.byte_len).is_none() {
            return Err(HwError::RegionOutOfBounds {
                offset: 0,
                byte_len: u32::MAX,
                region_len: spec.byte_len,
            });
        }
        Ok(Self {
            base_addr: spec.base_addr,
            byte_len: spec.byte_len,
            lkey: spec.lkey,
            rkey: spec.rkey,
            align_bytes: spec.align_bytes,
        })
    }

    /// Base DMA address of this region.
    #[inline]
    #[must_use]
    pub const fn base_addr(&self) -> DmaAddr {
        self.base_addr
    }

    /// Registered length in bytes.
    #[inline]
    #[must_use]
    pub const fn byte_len(&self) -> u64 {
        self.byte_len
    }

    /// Local memory key (`lkey`).
    #[inline]
    #[must_use]
    pub const fn lkey(&self) -> MrKey {
        self.lkey
    }

    /// Remote memory key (`rkey`).
    #[inline]
    #[must_use]
    pub const fn rkey(&self) -> MrKey {
        self.rkey
    }

    /// Required alignment in bytes.
    #[inline]
    #[must_use]
    pub const fn align_bytes(&self) -> u32 {
        self.align_bytes
    }

    /// Computes a bounds-checked DMA address for `[offset .. offset + byte_len]` inside this MR.
    pub const fn checked_slice_addr(&self, offset: u64, byte_len: u32) -> Result<DmaAddr, HwError> {
        if byte_len == 0 {
            return Err(HwError::ZeroLengthTransfer);
        }
        let len_u64 = Cast::<u32, u64>::widen(byte_len);
        let Some(end) = offset.checked_add(len_u64) else {
            return Err(HwError::RegionOutOfBounds { offset, byte_len, region_len: self.byte_len });
        };
        if end > self.byte_len {
            return Err(HwError::RegionOutOfBounds { offset, byte_len, region_len: self.byte_len });
        }
        match self.base_addr.checked_add(offset) {
            Some(addr) => Ok(addr),
            None => {
                Err(HwError::RegionOutOfBounds { offset, byte_len, region_len: self.byte_len })
            }
        }
    }
}

/// RDMA Work Request operation kind.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum RdmaOp {
    /// One-sided RDMA Write directly into a remote `TenantMemorySlice`.
    Write { remote_addr: DmaAddr, rkey: MrKey },
    /// One-sided RDMA Read directly from a remote `TenantMemorySlice`.
    Read { remote_addr: DmaAddr, rkey: MrKey },
    /// Two-sided inline send (`IBV_SEND_INLINE`: payload embedded in WQE, 0 PCIe DMA read).
    SendInline,
    /// Two-sided scatter-gather send referencing registered [`MrKey`] DMA buffers.
    SendSge { sge_count: u8 },
}

impl Show for RdmaOp {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Write { remote_addr, rkey } => {
                out.str("RdmaWrite(").show(remote_addr).str(", ").show(rkey).byte(b')');
            }
            Self::Read { remote_addr, rkey } => {
                out.str("RdmaRead(").show(remote_addr).str(", ").show(rkey).byte(b')');
            }
            Self::SendInline => {
                out.str("SendInline");
            }
            Self::SendSge { sge_count } => {
                out.str("SendSge(sge=").int(*sge_count).byte(b')');
            }
        }
    }
}

/// Pure sans-IO RDMA Send Queue Work Request (`WQE` descriptor).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct RdmaWr {
    /// Caller-supplied work request identifier echoed on completion.
    pub wr_id: WrId,
    /// RDMA operation (`Write`, `Read`, `SendInline`, or `SendSge`).
    pub op: RdmaOp,
    /// Local DMA address inside a registered [`MrRegion`] (or inline source pointer).
    pub local_addr: DmaAddr,
    /// Local hardware memory key (`lkey`).
    pub lkey: MrKey,
    /// Transfer length in bytes.
    pub byte_len: u32,
    /// `IBV_SEND_INLINE` — payload copied into WQE (zero PCIe DMA read from host RAM).
    pub inline_data: bool,
    /// `IBV_SEND_SIGNALED` — HCA generates a CQE upon completion of this WQE.
    pub signaled: bool,
    /// `IBV_SEND_FENCE` — serialize after prior RDMA Reads on this QP.
    pub fenced: bool,
}

impl RdmaWr {
    const EMPTY: Self = Self {
        wr_id: WrId(0),
        op: RdmaOp::SendInline,
        local_addr: DmaAddr::NULL,
        lkey: MrKey::INVALID,
        byte_len: 0,
        inline_data: false,
        signaled: false,
        fenced: false,
    };

    /// Encodes `IBV_SEND_*` hardware WQE control flags into a 32-bit bitmask.
    #[inline]
    #[must_use]
    pub const fn send_flags(&self) -> u32 {
        let mut flags = 0u32;
        if self.fenced {
            flags |= IBV_SEND_FENCE;
        }
        if self.signaled {
            flags |= IBV_SEND_SIGNALED;
        }
        if self.inline_data {
            flags |= IBV_SEND_INLINE;
        }
        flags
    }
}

/// Immutable hardware doorbell summary emitted by [`RdmaSqBatch::seal_doorbell`].
///
/// Represents up to `CAP` staged RDMA WQEs flushed to the HCA behind **1 single PCIe MMIO
/// BlueFlame/doorbell write**.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct RdmaDoorbellBatch {
    /// Target Queue Pair number.
    pub qp_num: QpNum,
    /// Monotonic doorbell sequence counter for this QP batcher.
    pub doorbell_seq: u64,
    /// Total number of WQEs committed in this doorbell ring.
    pub wqe_count: u16,
    /// Number of WQEs using `IBV_SEND_INLINE` (zero PCIe DMA read).
    pub inline_wqe_count: u16,
    /// Number of WQEs using host-memory DMA (`!inline_data`).
    pub dma_wqe_count: u16,
    /// Number of WQEs with `IBV_SEND_SIGNALED` set (`1` under [`SignaledMode::LastInBatch`]).
    pub signaled_count: u16,
    /// Total payload bytes across all WQEs in this doorbell batch.
    pub total_bytes: u64,
    /// Work request identifier of the final (signaled) WQE.
    pub last_wr_id: WrId,
    /// PCIe MMIO doorbell writes issued for the entire batch (always `1`).
    pub mmio_doorbell_writes: u8,
}

impl Show for RdmaDoorbellBatch {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("RdmaDoorbell(")
            .show(&self.qp_num)
            .str(", seq=")
            .int(self.doorbell_seq)
            .str(", wqes=")
            .int(self.wqe_count)
            .str(", inline=")
            .int(self.inline_wqe_count)
            .str(", dma=")
            .int(self.dma_wqe_count)
            .str(", signaled=")
            .int(self.signaled_count)
            .str(", mmio=")
            .int(self.mmio_doorbell_writes)
            .byte(b')');
    }
}

/// Named arguments for pushing a two-sided auto-inline/DMA send into [`RdmaSqWriter`] (Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct RdmaSendArgs {
    pub wr_id: WrId,
    pub local_offset: u64,
    pub byte_len: u32,
}

/// Named arguments for pushing a one-sided RDMA Write into [`RdmaSqWriter`] (Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct RdmaWriteArgs {
    pub wr_id: WrId,
    pub local_offset: u64,
    pub byte_len: u32,
    pub remote_addr: DmaAddr,
    pub rkey: MrKey,
    pub fence: RdmaFence = RdmaFence::Unfenced,
}

/// Named arguments for pushing a one-sided RDMA Read into [`RdmaSqWriter`] (Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct RdmaReadArgs {
    pub wr_id: WrId,
    pub local_offset: u64,
    pub byte_len: u32,
    pub remote_addr: DmaAddr,
    pub rkey: MrKey,
    pub fence: RdmaFence = RdmaFence::Unfenced,
}

/// Bounded, zero-allocation sans-IO RDMA Send Queue doorbell batcher (`CAP` WQEs inline).
///
/// Automatically routes tiny messages (`<= rdma_inline_max`) to `IBV_SEND_INLINE` (zero PCIe DMA
/// read), amortizes `IBV_SEND_SIGNALED` to the final WQE under [`SignaledMode::LastInBatch`], and
/// commits all staged WQEs behind 1 single PCIe MMIO doorbell write.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RdmaSqBatch<const CAP: usize> {
    wqes: [RdmaWr; CAP],
    len: usize,
    qp_num: QpNum,
    inline_max: u16,
    max_sge: u8,
    doorbell_seq: u64,
}

impl<const CAP: usize> RdmaSqBatch<CAP> {
    /// Creates an empty RDMA SQ batcher bound to `qp_num` and validated against `caps`.
    ///
    /// Fails loudly with [`HwError::RdmaUnsupported`] when `caps.rdma_verbs == false` (Rule 3).
    pub const fn try_new(qp_num: QpNum, caps: &NicCaps) -> Result<Self, HwError> {
        if !caps.rdma_verbs {
            return Err(HwError::RdmaUnsupported { nic: caps.kind });
        }
        Ok(Self {
            wqes: [RdmaWr::EMPTY; CAP],
            len: 0,
            qp_num,
            inline_max: caps.rdma_inline_max,
            max_sge: caps.rdma_max_sge,
            doorbell_seq: 0,
        })
    }

    /// Target Queue Pair number.
    #[inline]
    #[must_use]
    pub const fn qp_num(&self) -> QpNum {
        self.qp_num
    }

    /// Hardware inline WQE threshold in bytes (`caps.rdma_inline_max`).
    #[inline]
    #[must_use]
    pub const fn inline_max(&self) -> u16 {
        self.inline_max
    }

    /// Maximum SGEs per WQE (`caps.rdma_max_sge`).
    #[inline]
    #[must_use]
    pub const fn max_sge(&self) -> u8 {
        self.max_sge
    }

    /// Number of staged WQEs currently in the batch.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when no WQEs are staged.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Compile-time WQE capacity of this batch.
    #[inline]
    #[must_use]
    pub const fn capacity(&self) -> usize {
        CAP
    }

    /// Remaining free WQE slots.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> usize {
        CAP - self.len
    }

    /// Read-only view of staged WQEs in submission order.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[RdmaWr] {
        self.wqes.get(..self.len).unwrap_or(&[])
    }

    /// Resets the batch to empty for zero-alloc reuse after the driver writes the doorbell.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Returns a Rule-91 narrow push-only [`RdmaSqWriter`] borrowing this batch.
    #[inline]
    #[must_use]
    pub fn writer(&mut self) -> RdmaSqWriter<'_, CAP> {
        RdmaSqWriter { batch: self, pushed: 0 }
    }

    /// Finalizes `IBV_SEND_SIGNALED` bits according to `signaling` and produces a single
    /// [`RdmaDoorbellBatch`] descriptor representing 1 PCIe MMIO doorbell ring.
    ///
    /// Callers inspect [`Self::as_slice`] to hand finalized WQEs to the HCA driver and then call
    /// [`Self::clear`] for zero-alloc reuse.
    pub fn seal_doorbell(&mut self, signaling: SignaledMode) -> Result<RdmaDoorbellBatch, HwError> {
        if self.len == 0 {
            return Err(HwError::EmptyBatch);
        }

        let last_idx = self.len - 1;
        let mut inline_wqe_count = 0u16;
        let mut dma_wqe_count = 0u16;
        let mut signaled_count = 0u16;
        let mut total_bytes = 0u64;
        let mut last_wr_id = WrId(0);

        let mut i = 0usize;
        while i < self.len {
            if let Some(wqe) = self.wqes.get_mut(i) {
                let is_signaled = match signaling {
                    SignaledMode::LastInBatch => i == last_idx,
                    SignaledMode::EveryWqe => true,
                };
                wqe.signaled = is_signaled;
                if wqe.inline_data {
                    inline_wqe_count = inline_wqe_count.saturating_add(1);
                } else {
                    dma_wqe_count = dma_wqe_count.saturating_add(1);
                }
                if is_signaled {
                    signaled_count = signaled_count.saturating_add(1);
                }
                total_bytes = total_bytes.saturating_add(u64::from(wqe.byte_len));
                last_wr_id = wqe.wr_id;
            }
            i += 1;
        }

        self.doorbell_seq = self.doorbell_seq.wrapping_add(1);
        let wqe_count = Cast::<usize, u16>::saturate(self.len);
        Ok(RdmaDoorbellBatch {
            qp_num: self.qp_num,
            doorbell_seq: self.doorbell_seq,
            wqe_count,
            inline_wqe_count,
            dma_wqe_count,
            signaled_count,
            total_bytes,
            last_wr_id,
            mmio_doorbell_writes: 1,
        })
    }

    fn push_raw(&mut self, wqe: RdmaWr) -> Result<(), HwError> {
        let Some(dst) = self.wqes.get_mut(self.len) else {
            return Err(HwError::BatchFull { capacity: CAP });
        };
        *dst = wqe;
        self.len += 1;
        Ok(())
    }
}

/// Rule-91 narrow push-only view over an [`RdmaSqBatch`].
///
/// Producers can only append validated RDMA work requests and query `pushed()` / `remaining()`;
/// they cannot clear, truncate, ring the doorbell, or mutate previously staged WQEs.
pub struct RdmaSqWriter<'a, const CAP: usize> {
    batch: &'a mut RdmaSqBatch<CAP>,
    pushed: usize,
}

impl<const CAP: usize> RdmaSqWriter<'_, CAP> {
    /// Appends a two-sided send, automatically selecting [`RdmaOp::SendInline`] (`inline_data =
    /// true`, zero PCIe DMA read) when `args.byte_len <= caps.rdma_inline_max` and
    /// [`RdmaOp::SendSge`] (`sge_count: 1`, registered [`MrKey`] DMA) otherwise.
    pub fn push_send_auto(&mut self, mr: &MrRegion, args: RdmaSendArgs) -> Result<RdmaOp, HwError> {
        let local_addr = mr.checked_slice_addr(args.local_offset, args.byte_len)?;
        let use_inline = args.byte_len <= u32::from(self.batch.inline_max);
        let op = if use_inline {
            RdmaOp::SendInline
        } else {
            if self.batch.max_sge == 0 {
                return Err(HwError::SgeLimitExceeded { requested: 1, max_sge: 0 });
            }
            RdmaOp::SendSge { sge_count: 1 }
        };
        self.batch.push_raw(RdmaWr {
            wr_id: args.wr_id,
            op,
            local_addr,
            lkey: mr.lkey(),
            byte_len: args.byte_len,
            inline_data: use_inline,
            signaled: false,
            fenced: false,
        })?;
        self.pushed += 1;
        Ok(op)
    }

    /// Appends an explicit [`RdmaOp::SendInline`] WQE, failing loudly with
    /// [`HwError::InlinePayloadTooLarge`] if `args.byte_len > inline_max`.
    pub fn push_send_inline(&mut self, mr: &MrRegion, args: RdmaSendArgs) -> Result<(), HwError> {
        let local_addr = mr.checked_slice_addr(args.local_offset, args.byte_len)?;
        if args.byte_len > u32::from(self.batch.inline_max) {
            return Err(HwError::InlinePayloadTooLarge {
                byte_len: args.byte_len,
                max_inline: self.batch.inline_max,
            });
        }
        self.batch.push_raw(RdmaWr {
            wr_id: args.wr_id,
            op: RdmaOp::SendInline,
            local_addr,
            lkey: mr.lkey(),
            byte_len: args.byte_len,
            inline_data: true,
            signaled: false,
            fenced: false,
        })?;
        self.pushed += 1;
        Ok(())
    }

    /// Appends a scatter-gather [`RdmaOp::SendSge`] WQE validated against `rdma_max_sge`.
    pub fn push_send_sge(
        &mut self,
        mr: &MrRegion,
        args: RdmaSendArgs,
        sge_count: u8,
    ) -> Result<(), HwError> {
        let local_addr = mr.checked_slice_addr(args.local_offset, args.byte_len)?;
        if sge_count == 0 || sge_count > self.batch.max_sge {
            return Err(HwError::SgeLimitExceeded {
                requested: sge_count,
                max_sge: self.batch.max_sge,
            });
        }
        self.batch.push_raw(RdmaWr {
            wr_id: args.wr_id,
            op: RdmaOp::SendSge { sge_count },
            local_addr,
            lkey: mr.lkey(),
            byte_len: args.byte_len,
            inline_data: false,
            signaled: false,
            fenced: false,
        })?;
        self.pushed += 1;
        Ok(())
    }

    /// Appends a one-sided [`RdmaOp::Write`] directly into a remote `TenantMemorySlice`.
    ///
    /// Sets `inline_data = true` automatically when `args.byte_len <= rdma_inline_max`.
    pub fn push_rdma_write(&mut self, mr: &MrRegion, args: RdmaWriteArgs) -> Result<(), HwError> {
        if !args.rkey.is_valid() {
            return Err(HwError::InvalidMrKey);
        }
        if args.remote_addr.is_null() {
            return Err(HwError::UnalignedAddress { addr: args.remote_addr, required_align: 1 });
        }
        let local_addr = mr.checked_slice_addr(args.local_offset, args.byte_len)?;
        let use_inline = args.byte_len <= u32::from(self.batch.inline_max);
        self.batch.push_raw(RdmaWr {
            wr_id: args.wr_id,
            op: RdmaOp::Write { remote_addr: args.remote_addr, rkey: args.rkey },
            local_addr,
            lkey: mr.lkey(),
            byte_len: args.byte_len,
            inline_data: use_inline,
            signaled: false,
            fenced: matches!(args.fence, RdmaFence::FencePriorReads),
        })?;
        self.pushed += 1;
        Ok(())
    }

    /// Appends a one-sided [`RdmaOp::Read`] directly from a remote `TenantMemorySlice`.
    pub fn push_rdma_read(&mut self, mr: &MrRegion, args: RdmaReadArgs) -> Result<(), HwError> {
        if !args.rkey.is_valid() {
            return Err(HwError::InvalidMrKey);
        }
        if args.remote_addr.is_null() {
            return Err(HwError::UnalignedAddress { addr: args.remote_addr, required_align: 1 });
        }
        let local_addr = mr.checked_slice_addr(args.local_offset, args.byte_len)?;
        self.batch.push_raw(RdmaWr {
            wr_id: args.wr_id,
            op: RdmaOp::Read { remote_addr: args.remote_addr, rkey: args.rkey },
            local_addr,
            lkey: mr.lkey(),
            byte_len: args.byte_len,
            inline_data: false,
            signaled: false,
            fenced: matches!(args.fence, RdmaFence::FencePriorReads),
        })?;
        self.pushed += 1;
        Ok(())
    }

    /// Number of WQEs appended through this writer.
    #[inline]
    #[must_use]
    pub const fn pushed(&self) -> usize {
        self.pushed
    }

    /// Remaining free WQE slots in the underlying batch.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.batch.remaining()
    }
}

// ============================================================================
// Part 3: NVMe / Block Storage Hardware & Pure-Rust 64B SQE / 16B CQE Batcher
// ============================================================================

/// Hardware block storage controller kind.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum BlockHwKind {
    /// Direct NVMe character device passthrough (`/dev/ngXnY` via `IORING_OP_URING_CMD`).
    NvmePassthrough,
    /// Kernel NVMe block device (`/dev/nvmeXnYpZ` or Windows NVMe).
    NvmeBlock,
    /// Apple Silicon ANS2/ANS3 NVMe controller (`F_FULLFSYNC` / `F_BARRIERFSYNC`).
    AppleNvme,
    /// Paravirtualized `virtio-blk` device.
    VirtioBlk,
    /// Volatile in-memory RAM disk.
    RamDisk,
    /// Unidentified block device.
    Unknown,
}

impl Show for BlockHwKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NvmePassthrough => out.str("NvmePassthrough"),
            Self::NvmeBlock => out.str("NvmeBlock"),
            Self::AppleNvme => out.str("AppleNvme"),
            Self::VirtioBlk => out.str("VirtioBlk"),
            Self::RamDisk => out.str("RamDisk"),
            Self::Unknown => out.str("Unknown"),
        };
    }
}

/// Block I/O workload profile guiding submission/polling datapath selection.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum BlockWorkload {
    /// Latency-critical 4 KiB ping-pong CoW superblock commit (`bstd::storage::CowBlockStore`).
    CowSuperblockCommit,
    /// High-IOPS random 4 KiB database/actor page reads and writes.
    RandomPageIops,
    /// Large sequential snapshots, checkpoints, and compaction scans.
    SequentialStream,
}

impl Show for BlockWorkload {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::CowSuperblockCommit => out.str("CowSuperblockCommit"),
            Self::RandomPageIops => out.str("RandomPageIops"),
            Self::SequentialStream => out.str("SequentialStream"),
        };
    }
}

/// Hardware block storage capabilities probed once at startup.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct BlockHwCaps {
    /// Block hardware kind.
    pub kind: BlockHwKind,
    /// Logical block (sector) size in bytes (e.g., `4096` or `512`).
    pub logical_block_bytes: u32,
    /// Physical flash/media block size in bytes (e.g., `4096`).
    pub physical_block_bytes: u32,
    /// Minimum untorn hardware atomic write size (`statx.stx_atomic_write_unit_min`, `RWF_ATOMIC`).
    pub atomic_write_unit_min: u32,
    /// Maximum untorn hardware atomic write size (`statx.stx_atomic_write_unit_max`, `RWF_ATOMIC`).
    pub atomic_write_unit_max: u32,
    /// Hardware submission queue depth.
    pub queue_depth: QueueDepth,
    /// NUMA socket hosting this NVMe controller's PCIe root complex.
    pub numa_node: NumaNode,
    /// Linux `io_uring` `IORING_OP_URING_CMD` direct NVMe SQE passthrough available.
    pub uring_cmd_passthrough: bool,
    /// Linux `io_uring` `IORING_SETUP_IOPOLL` busy-polling completions available.
    pub io_uring_iopoll: bool,
    /// Hardware Force Unit Access (`NVME_RW_FUA`) supported.
    pub fua: bool,
    /// Hardware Dataset Management Deallocate / TRIM supported.
    pub discard_trim: bool,
    /// Zoned Namespaces (NVMe ZNS) supported.
    pub zns: bool,
}

/// Selected block storage datapath produced by [`BlockHwCaps::plan_datapath`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum BlockDatapath {
    /// Direct 64-byte NVMe SQE submission via `io_uring` `IORING_OP_URING_CMD` passthrough.
    NvmeUringCmdPassthrough {
        queue_depth: QueueDepth,
        iopoll: bool,
        fua: bool,
        untorn_atomic_4k: bool,
    },
    /// `io_uring` `O_DIRECT` + `IORING_SETUP_IOPOLL` completion polling.
    IoUringDirectIoPoll {
        queue_depth: QueueDepth,
        fua: bool,
        untorn_atomic_4k: bool,
    },
    /// `io_uring` `O_DIRECT` interrupt-driven async block IO.
    IoUringDirect {
        queue_depth: QueueDepth,
        fua: bool,
        untorn_atomic_4k: bool,
    },
    /// OS direct block IO (`pread`/`pwrite` with `F_NOCACHE`/`O_DIRECT` or Windows overlapped IO).
    DirectOsIo {
        queue_depth: QueueDepth,
        fua: bool,
        untorn_atomic_4k: bool,
    },
}

impl Show for BlockDatapath {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NvmeUringCmdPassthrough { queue_depth, iopoll, fua, untorn_atomic_4k } => {
                out.str("NvmeUringCmdPassthrough(")
                    .show(queue_depth)
                    .str(", iopoll=")
                    .str(if *iopoll { "true" } else { "false" })
                    .str(", fua=")
                    .str(if *fua { "true" } else { "false" })
                    .str(", atomic4k=")
                    .str(if *untorn_atomic_4k { "true" } else { "false" })
                    .byte(b')');
            }
            Self::IoUringDirectIoPoll { queue_depth, fua, untorn_atomic_4k } => {
                out.str("IoUringDirectIoPoll(")
                    .show(queue_depth)
                    .str(", fua=")
                    .str(if *fua { "true" } else { "false" })
                    .str(", atomic4k=")
                    .str(if *untorn_atomic_4k { "true" } else { "false" })
                    .byte(b')');
            }
            Self::IoUringDirect { queue_depth, fua, untorn_atomic_4k } => {
                out.str("IoUringDirect(")
                    .show(queue_depth)
                    .str(", fua=")
                    .str(if *fua { "true" } else { "false" })
                    .str(", atomic4k=")
                    .str(if *untorn_atomic_4k { "true" } else { "false" })
                    .byte(b')');
            }
            Self::DirectOsIo { queue_depth, fua, untorn_atomic_4k } => {
                out.str("DirectOsIo(")
                    .show(queue_depth)
                    .str(", fua=")
                    .str(if *fua { "true" } else { "false" })
                    .str(", atomic4k=")
                    .str(if *untorn_atomic_4k { "true" } else { "false" })
                    .byte(b')');
            }
        }
    }
}

impl BlockHwCaps {
    /// Returns `true` when `bytes` is guaranteed untorn by hardware `RWF_ATOMIC` (`AWUPF`/`AWUN`).
    ///
    /// Enforces all Linux 7.0 `RWF_ATOMIC` constraints:
    /// - `bytes` is non-zero and a power of two;
    /// - `logical_block_bytes` is a valid non-zero power of two and `bytes >= logical_block_bytes`;
    /// - `atomic_write_unit_min` and `atomic_write_unit_max` are valid powers of two with
    ///   `atomic_write_unit_min <= bytes <= atomic_write_unit_max`.
    #[inline]
    #[must_use]
    pub const fn supports_untorn_atomic(&self, bytes: u32) -> bool {
        if bytes == 0 || !bytes.is_power_of_two() {
            return false;
        }
        if self.logical_block_bytes == 0 || !self.logical_block_bytes.is_power_of_two() {
            return false;
        }
        if bytes < self.logical_block_bytes {
            return false;
        }
        if self.atomic_write_unit_min == 0 || !self.atomic_write_unit_min.is_power_of_two() {
            return false;
        }
        if self.atomic_write_unit_max == 0 || !self.atomic_write_unit_max.is_power_of_two() {
            return false;
        }
        if self.atomic_write_unit_max < self.atomic_write_unit_min {
            return false;
        }
        bytes >= self.atomic_write_unit_min && bytes <= self.atomic_write_unit_max
    }

    /// Validates an `RWF_ATOMIC` untorn write at `(byte_offset, bytes)` including natural
    /// power-of-two offset alignment (`byte_offset % bytes == 0`).
    ///
    /// Proves when `bstd::storage::CowBlockStore` receives hardware-untorn 4 KiB superblock commits.
    pub const fn validate_atomic_write(&self, byte_offset: u64, bytes: u32) -> Result<(), HwError> {
        if !self.supports_untorn_atomic(bytes) {
            return Err(HwError::AtomicWriteUnsupported {
                byte_offset,
                bytes,
                min_unit: self.atomic_write_unit_min,
                max_unit: self.atomic_write_unit_max,
            });
        }
        let align = Cast::<u32, u64>::widen(bytes);
        if (byte_offset & (align - 1)) != 0 {
            return Err(HwError::AtomicWriteUnsupported {
                byte_offset,
                bytes,
                min_unit: self.atomic_write_unit_min,
                max_unit: self.atomic_write_unit_max,
            });
        }
        Ok(())
    }

    /// Selects the highest-floor block datapath for `workload`.
    #[inline]
    #[must_use]
    pub const fn plan_datapath(&self, workload: BlockWorkload) -> BlockDatapath {
        let untorn_atomic_4k = self.supports_untorn_atomic(PAGE_BYTES_4K);
        if self.uring_cmd_passthrough {
            let iopoll =
                self.io_uring_iopoll && !matches!(workload, BlockWorkload::SequentialStream);
            return BlockDatapath::NvmeUringCmdPassthrough {
                queue_depth: self.queue_depth,
                iopoll,
                fua: self.fua,
                untorn_atomic_4k,
            };
        }
        if self.io_uring_iopoll {
            return match workload {
                BlockWorkload::CowSuperblockCommit | BlockWorkload::RandomPageIops => {
                    BlockDatapath::IoUringDirectIoPoll {
                        queue_depth: self.queue_depth,
                        fua: self.fua,
                        untorn_atomic_4k,
                    }
                }
                BlockWorkload::SequentialStream => BlockDatapath::IoUringDirect {
                    queue_depth: self.queue_depth,
                    fua: self.fua,
                    untorn_atomic_4k,
                },
            };
        }
        BlockDatapath::DirectOsIo {
            queue_depth: self.queue_depth,
            fua: self.fua,
            untorn_atomic_4k,
        }
    }
}

/// NVMe NVM Command Set opcodes (NVMe 2.0 Base & NVM Command Set Specification).
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum NvmeOpcode {
    /// Flush volatile write cache to non-volatile media (`0x00`).
    Flush = 0x00,
    /// Write logical blocks (`0x01`).
    Write = 0x01,
    /// Read logical blocks (`0x02`).
    Read = 0x02,
    /// Dataset Management — Deallocate / TRIM (`0x09`).
    DatasetMgmtTrim = 0x09,
}

impl NvmeOpcode {
    /// Wire opcode byte.
    #[inline]
    #[must_use]
    pub const fn to_u8(self) -> u8 {
        match self {
            Self::Flush => 0x00,
            Self::Write => 0x01,
            Self::Read => 0x02,
            Self::DatasetMgmtTrim => 0x09,
        }
    }

    /// Decodes a wire opcode byte into [`NvmeOpcode`].
    #[inline]
    #[must_use]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0x00 => Some(Self::Flush),
            0x01 => Some(Self::Write),
            0x02 => Some(Self::Read),
            0x09 => Some(Self::DatasetMgmtTrim),
            _ => None,
        }
    }
}

impl Show for NvmeOpcode {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Flush => out.str("NvmeFlush"),
            Self::Write => out.str("NvmeWrite"),
            Self::Read => out.str("NvmeRead"),
            Self::DatasetMgmtTrim => out.str("NvmeDatasetMgmtTrim"),
        };
    }
}

/// Pure-Rust NVMe 2.0 64-byte Submission Queue Entry (`SQE` — zero `libspdk`, zero `liburing`).
///
/// Matches the exact PCIe NVMe controller submission ring and Linux `IORING_OP_URING_CMD`
/// (`NVME_URING_CMD_IO`) 64-byte wire format.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NvmeSqe {
    /// CDW0[7:0]: NVMe NVM opcode (`0x00` Flush, `0x01` Write, `0x02` Read, `0x09` DSM/TRIM).
    pub opcode: u8,
    /// CDW0[15:8]: Fused operation (`bits 0..1`) + PRP/SGL data transfer (`bits 6..7`; `0` = PRP).
    pub flags: u8,
    /// CDW0[31:16]: 16-bit Command Identifier (`cid`, echoed in [`NvmeCqe::cid`]).
    pub cid: u16,
    /// CDW1: Namespace Identifier (`nsid`, 1-based).
    pub nsid: u32,
    /// CDW2: Command Dword 2 (reserved).
    pub cdw2: u32,
    /// CDW3: Command Dword 3 (reserved).
    pub cdw3: u32,
    /// CDW4..5: Metadata Pointer (`mptr`).
    pub mptr: u64,
    /// CDW6..7: Data Pointer PRP Entry 1 (`prp1`).
    pub prp1: u64,
    /// CDW8..9: Data Pointer PRP Entry 2 (`prp2`).
    pub prp2: u64,
    /// CDW10: Starting LBA low 32 bits (`slba_lo`), or DSM Number of Ranges (`nr`, 0-based).
    pub cdw10: u32,
    /// CDW11: Starting LBA high 32 bits (`slba_hi`), or DSM Attributes (`NVME_DSM_ATTR_DEALLOCATE`).
    pub cdw11: u32,
    /// CDW12: 0-based Number of Logical Blocks (`nlb` in bits `0..=15`) | `NVME_RW_FUA` (`1 << 30`).
    pub cdw12: u32,
    /// CDW13: Dataset Management hints / Directive Specific.
    pub cdw13: u32,
    /// CDW14: Expected Initial Logical Block Reference Tag.
    pub cdw14: u32,
    /// CDW15: Expected Logical Block Application Tag & Mask.
    pub cdw15: u32,
}

/// Pure-Rust NVMe 2.0 16-byte Completion Queue Entry (`CQE` — zero `libspdk`, zero `liburing`).
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NvmeCqe {
    /// DW0: Command-specific completion result.
    pub result: u32,
    /// DW1: Reserved (or high 32 bits of 64-bit result).
    pub rsvd: u32,
    /// DW2[15:0]: Submission Queue Head Pointer (`sq_head`).
    pub sq_head: u16,
    /// DW2[31:16]: Submission Queue Identifier (`sq_id`).
    pub sq_id: u16,
    /// DW3[15:0]: Command Identifier (`cid`, matching [`NvmeSqe::cid`]).
    pub cid: u16,
    /// DW3[31:16]: Phase Tag (`bit 0`) + Status Field (`bits 1..=15`).
    pub status_and_phase: u16,
}

// Compile-time hardware wire layout proofs (NVMe 2.0 Base Specification).
const _: () = assert!(size_of::<NvmeSqe>() == 64 && size_of::<NvmeCqe>() == 16);

impl NvmeSqe {
    /// Zeroed 64-byte SQE template.
    pub const ZERO: Self = Self {
        opcode: 0,
        flags: 0,
        cid: 0,
        nsid: 0,
        cdw2: 0,
        cdw3: 0,
        mptr: 0,
        prp1: 0,
        prp2: 0,
        cdw10: 0,
        cdw11: 0,
        cdw12: 0,
        cdw13: 0,
        cdw14: 0,
        cdw15: 0,
    };

    /// Decodes the NVMe opcode.
    #[inline]
    #[must_use]
    pub const fn parsed_opcode(&self) -> Option<NvmeOpcode> {
        NvmeOpcode::from_u8(self.opcode)
    }

    /// Reconstructs the 64-bit Starting LBA (`cdw10 | (cdw11 << 32)`).
    #[inline]
    #[must_use]
    pub const fn lba(&self) -> Lba {
        Lba(Cast::<u32, u64>::widen(self.cdw10) | (Cast::<u32, u64>::widen(self.cdw11) << 32))
    }

    /// Raw 0-based `nlb` field stored in `cdw12[15:0]`.
    #[inline]
    #[must_use]
    pub const fn nlb(&self) -> u16 {
        Cast::<u32, u16>::truncate(self.cdw12)
    }

    /// 1-based logical block count (`nlb + 1`).
    #[inline]
    #[must_use]
    pub const fn block_count(&self) -> u32 {
        Cast::<u16, u32>::widen(self.nlb()) + 1
    }

    /// Returns `true` when `NVME_RW_FUA` (`1 << 30`) is set in `cdw12`.
    #[inline]
    #[must_use]
    pub const fn is_fua(&self) -> bool {
        (self.cdw12 & NVME_RW_FUA) != 0
    }

    /// Encodes this 64-byte SQE into canonical little-endian wire bytes (zero `unsafe`).
    #[must_use]
    pub fn to_le_bytes(&self) -> [u8; 64] {
        let mut out = [0u8; 64];
        out[0] = self.opcode;
        out[1] = self.flags;
        write_le_u16(&mut out, 2, self.cid);
        write_le_u32(&mut out, 4, self.nsid);
        write_le_u32(&mut out, 8, self.cdw2);
        write_le_u32(&mut out, 12, self.cdw3);
        write_le_u64(&mut out, 16, self.mptr);
        write_le_u64(&mut out, 24, self.prp1);
        write_le_u64(&mut out, 32, self.prp2);
        write_le_u32(&mut out, 40, self.cdw10);
        write_le_u32(&mut out, 44, self.cdw11);
        write_le_u32(&mut out, 48, self.cdw12);
        write_le_u32(&mut out, 52, self.cdw13);
        write_le_u32(&mut out, 56, self.cdw14);
        write_le_u32(&mut out, 60, self.cdw15);
        out
    }

    /// Decodes a 64-byte SQE from canonical little-endian wire bytes (zero `unsafe`).
    #[must_use]
    pub const fn from_le_bytes(b: &[u8; 64]) -> Self {
        Self {
            opcode: b[0],
            flags: b[1],
            cid: read_le_u16_64(b, 2),
            nsid: read_le_u32_64(b, 4),
            cdw2: read_le_u32_64(b, 8),
            cdw3: read_le_u32_64(b, 12),
            mptr: read_le_u64_64(b, 16),
            prp1: read_le_u64_64(b, 24),
            prp2: read_le_u64_64(b, 32),
            cdw10: read_le_u32_64(b, 40),
            cdw11: read_le_u32_64(b, 44),
            cdw12: read_le_u32_64(b, 48),
            cdw13: read_le_u32_64(b, 52),
            cdw14: read_le_u32_64(b, 56),
            cdw15: read_le_u32_64(b, 60),
        }
    }
}

impl NvmeCqe {
    /// Zeroed 16-byte CQE template.
    pub const ZERO: Self =
        Self { result: 0, rsvd: 0, sq_head: 0, sq_id: 0, cid: 0, status_and_phase: 0 };

    /// Constructs a hardware-exact [`NvmeCqe`] from typed fields.
    #[inline]
    #[must_use]
    pub const fn new(
        cid: NvmeCid,
        sq_id: QueueId,
        sq_head: u16,
        phase: PhaseTag,
        status_code_type: u8,
        status_code: u8,
        result: u32,
    ) -> Self {
        let sct = Cast::<u8, u16>::widen(status_code_type & 0x07) << 9;
        let sc = Cast::<u8, u16>::widen(status_code) << 1;
        let status_and_phase = sct | sc | phase.bit();
        Self { result, rsvd: 0, sq_head, sq_id: sq_id.as_u16(), cid: cid.as_u16(), status_and_phase }
    }

    /// Decodes the completion queue [`PhaseTag`] (bit 0 of DW3[31:16]).
    #[inline]
    #[must_use]
    pub const fn phase(&self) -> PhaseTag {
        PhaseTag::from_status_and_phase(self.status_and_phase)
    }

    /// Decodes the 3-bit Status Code Type (`SCT`, bits 9..=11).
    #[inline]
    #[must_use]
    pub const fn status_code_type(&self) -> u8 {
        Cast::<u16, u8>::truncate((self.status_and_phase >> 9) & 0x07)
    }

    /// Decodes the 8-bit Status Code (`SC`, bits 1..=8).
    #[inline]
    #[must_use]
    pub const fn status_code(&self) -> u8 {
        Cast::<u16, u8>::truncate((self.status_and_phase >> 1) & 0xFF)
    }

    /// Returns `true` when the entire 15-bit status field (excluding phase bit) is zero (success).
    #[inline]
    #[must_use]
    pub const fn is_ok(&self) -> bool {
        (self.status_and_phase >> 1) == 0
    }

    /// Validates this CQE against `expected_phase` and controller status (Rule 3 loud failure).
    pub const fn verify(&self, expected_phase: PhaseTag) -> Result<u32, HwError> {
        let observed = self.phase();
        let cid = NvmeCid(self.cid);
        if observed.bit() != expected_phase.bit() {
            return Err(HwError::CqePhaseMismatch { expected: expected_phase, observed, cid });
        }
        if !self.is_ok() {
            return Err(HwError::NvmeCompletionError {
                cid,
                status_code_type: self.status_code_type(),
                status_code: self.status_code(),
            });
        }
        Ok(self.result)
    }

    /// Encodes this 16-byte CQE into canonical little-endian wire bytes (zero `unsafe`).
    #[must_use]
    pub fn to_le_bytes(&self) -> [u8; 16] {
        let mut out = [0u8; 16];
        write_le_u32_16(&mut out, 0, self.result);
        write_le_u32_16(&mut out, 4, self.rsvd);
        write_le_u16_16(&mut out, 8, self.sq_head);
        write_le_u16_16(&mut out, 10, self.sq_id);
        write_le_u16_16(&mut out, 12, self.cid);
        write_le_u16_16(&mut out, 14, self.status_and_phase);
        out
    }

    /// Decodes a 16-byte CQE from canonical little-endian wire bytes (zero `unsafe`).
    #[must_use]
    pub const fn from_le_bytes(b: &[u8; 16]) -> Self {
        Self {
            result: read_le_u32_16(b, 0),
            rsvd: read_le_u32_16(b, 4),
            sq_head: read_le_u16_16(b, 8),
            sq_id: read_le_u16_16(b, 10),
            cid: read_le_u16_16(b, 12),
            status_and_phase: read_le_u16_16(b, 14),
        }
    }
}

/// Immutable hardware doorbell summary emitted by [`NvmeSqBatch::seal_doorbell`].
///
/// Represents up to `CAP` 64-byte NVMe SQEs flushed behind **1 single PCIe MMIO SQ tail doorbell
/// write** (or 1 `io_uring` `URING_CMD` submit).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NvmeDoorbellBatch {
    pub sq_id: QueueId,
    pub nsid: NvmeNsId,
    pub doorbell_seq: u64,
    pub sqe_count: u16,
    pub new_sq_tail: u16,
    pub read_count: u16,
    pub write_count: u16,
    pub fua_write_count: u16,
    pub flush_count: u16,
    pub trim_count: u16,
    pub mmio_doorbell_writes: u8,
}

impl Show for NvmeDoorbellBatch {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("NvmeDoorbell(")
            .show(&self.sq_id)
            .str(", ")
            .show(&self.nsid)
            .str(", seq=")
            .int(self.doorbell_seq)
            .str(", sqes=")
            .int(self.sqe_count)
            .str(", tail=")
            .int(self.new_sq_tail)
            .str(", mmio=")
            .int(self.mmio_doorbell_writes)
            .byte(b')');
    }
}

/// Named arguments for staging an NVMe Read SQE into [`NvmeSqWriter`] (Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NvmeReadArgs {
    pub lba: Lba,
    pub block_count: u32,
    pub prp1: DmaAddr,
    pub prp2: DmaAddr = DmaAddr::NULL,
}

/// Named arguments for staging an NVMe Write SQE into [`NvmeSqWriter`] (Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NvmeWriteArgs {
    pub lba: Lba,
    pub block_count: u32,
    pub prp1: DmaAddr,
    pub prp2: DmaAddr = DmaAddr::NULL,
    pub fua: FuaMode,
}

/// Bounded, zero-allocation pure-Rust NVMe Submission Queue doorbell batcher (`CAP` 64-byte SQEs).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NvmeSqBatch<const CAP: usize> {
    sqes: [NvmeSqe; CAP],
    len: usize,
    sq_id: QueueId,
    nsid: NvmeNsId,
    ring_depth: u16,
    sq_tail: u16,
    next_cid: u16,
    doorbell_seq: u64,
    logical_block_bytes: u32,
    kind: BlockHwKind,
    supports_fua: bool,
    supports_trim: bool,
}

impl<const CAP: usize> NvmeSqBatch<CAP> {
    /// Creates an empty NVMe SQ batcher validated against `nsid` and `caps`.
    pub const fn try_new(
        sq_id: QueueId,
        nsid: NvmeNsId,
        caps: &BlockHwCaps,
    ) -> Result<Self, HwError> {
        if nsid.as_u32() == 0 {
            return Err(HwError::InvalidNamespaceId);
        }
        if caps.logical_block_bytes == 0 || !caps.logical_block_bytes.is_power_of_two() {
            return Err(HwError::InvalidBlockSize { logical_block_bytes: caps.logical_block_bytes });
        }
        let ring_depth = if caps.queue_depth.as_u16() == 0 { 64 } else { caps.queue_depth.as_u16() };
        Ok(Self {
            sqes: [NvmeSqe::ZERO; CAP],
            len: 0,
            sq_id,
            nsid,
            ring_depth,
            sq_tail: 0,
            next_cid: 1,
            doorbell_seq: 0,
            logical_block_bytes: caps.logical_block_bytes,
            kind: caps.kind,
            supports_fua: caps.fua,
            supports_trim: caps.discard_trim,
        })
    }

    /// Hardware Submission Queue ID.
    #[inline]
    #[must_use]
    pub const fn sq_id(&self) -> QueueId {
        self.sq_id
    }

    /// Target NVMe Namespace ID.
    #[inline]
    #[must_use]
    pub const fn nsid(&self) -> NvmeNsId {
        self.nsid
    }

    /// Number of staged 64-byte SQEs.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when no SQEs are staged.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Compile-time capacity of this batch.
    #[inline]
    #[must_use]
    pub const fn capacity(&self) -> usize {
        CAP
    }

    /// Remaining free SQE slots.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> usize {
        CAP - self.len
    }

    /// Current SQ tail doorbell pointer.
    #[inline]
    #[must_use]
    pub const fn sq_tail(&self) -> u16 {
        self.sq_tail
    }

    /// Read-only slice of staged 64-byte SQEs in submission order.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[NvmeSqe] {
        self.sqes.get(..self.len).unwrap_or(&[])
    }

    /// Resets the batch to empty for zero-alloc reuse after submitting the doorbell.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Returns a Rule-91 narrow push-only [`NvmeSqWriter`] borrowing this batch.
    #[inline]
    #[must_use]
    pub fn writer(&mut self) -> NvmeSqWriter<'_, CAP> {
        NvmeSqWriter { batch: self, pushed: 0 }
    }

    /// Seals all staged 64-byte SQEs behind **1 single PCIe MMIO SQ tail doorbell write** (or
    /// `io_uring` `URING_CMD` submission).
    pub fn seal_doorbell(&mut self) -> Result<NvmeDoorbellBatch, HwError> {
        if self.len == 0 {
            return Err(HwError::EmptyBatch);
        }

        let mut read_count = 0u16;
        let mut write_count = 0u16;
        let mut fua_write_count = 0u16;
        let mut flush_count = 0u16;
        let mut trim_count = 0u16;

        let mut i = 0usize;
        while i < self.len {
            if let Some(sqe) = self.sqes.get(i) {
                match sqe.parsed_opcode() {
                    Some(NvmeOpcode::Read) => read_count = read_count.saturating_add(1),
                    Some(NvmeOpcode::Write) => {
                        write_count = write_count.saturating_add(1);
                        if sqe.is_fua() {
                            fua_write_count = fua_write_count.saturating_add(1);
                        }
                    }
                    Some(NvmeOpcode::Flush) => flush_count = flush_count.saturating_add(1),
                    Some(NvmeOpcode::DatasetMgmtTrim) => trim_count = trim_count.saturating_add(1),
                    None => {}
                }
            }
            i += 1;
        }

        let sqe_count = Cast::<usize, u16>::saturate(self.len);
        let depth_u32 = u32::from(self.ring_depth);
        let next_tail_u32 = (u32::from(self.sq_tail) + u32::from(sqe_count)) % depth_u32;
        self.sq_tail = Cast::<u32, u16>::truncate(next_tail_u32);
        self.doorbell_seq = self.doorbell_seq.wrapping_add(1);

        Ok(NvmeDoorbellBatch {
            sq_id: self.sq_id,
            nsid: self.nsid,
            doorbell_seq: self.doorbell_seq,
            sqe_count,
            new_sq_tail: self.sq_tail,
            read_count,
            write_count,
            fua_write_count,
            flush_count,
            trim_count,
            mmio_doorbell_writes: 1,
        })
    }

    fn alloc_cid(&mut self) -> NvmeCid {
        let cid = NvmeCid(self.next_cid);
        self.next_cid = self.next_cid.wrapping_add(1);
        if self.next_cid == 0 {
            self.next_cid = 1;
        }
        cid
    }

    fn validate_prp(
        &self,
        block_count: u32,
        prp1: DmaAddr,
        prp2: DmaAddr,
    ) -> Result<u16, HwError> {
        if block_count == 0 || block_count > NVME_MAX_BLOCKS_PER_CMD {
            return Err(HwError::InvalidBlockCount {
                block_count,
                max_blocks: NVME_MAX_BLOCKS_PER_CMD,
            });
        }
        // NVMe PRP1 must be non-null and at least 4-byte (dword) aligned.
        if prp1.is_null() || !prp1.is_aligned_to(4) {
            return Err(HwError::UnalignedAddress { addr: prp1, required_align: 4 });
        }
        // Any non-null PRP2 must be 4 KiB page-aligned per NVMe Base Spec.
        if !prp2.is_null() && !prp2.is_aligned_to(PAGE_BYTES_4K_U64) {
            return Err(HwError::UnalignedAddress {
                addr: prp2,
                required_align: PAGE_BYTES_4K_U64,
            });
        }
        let transfer_bytes = u64::from(block_count) * u64::from(self.logical_block_bytes);
        let page_offset = prp1.as_u64() & (PAGE_BYTES_4K_U64 - 1);
        if page_offset + transfer_bytes > PAGE_BYTES_4K_U64 && prp2.is_null() {
            return Err(HwError::MissingPrp2 { transfer_bytes });
        }
        let nlb = Cast::<u32, u16>::truncate(block_count - 1);
        Ok(nlb)
    }

    fn push_raw(&mut self, sqe: NvmeSqe) -> Result<(), HwError> {
        let Some(dst) = self.sqes.get_mut(self.len) else {
            return Err(HwError::BatchFull { capacity: CAP });
        };
        *dst = sqe;
        self.len += 1;
        Ok(())
    }
}

/// Rule-91 narrow push-only view over an [`NvmeSqBatch`].
///
/// Producers can only stage validated 64-byte NVMe SQEs and observe `pushed()` / `remaining()`;
/// they cannot clear, truncate, ring the doorbell, or mutate previously staged commands.
pub struct NvmeSqWriter<'a, const CAP: usize> {
    batch: &'a mut NvmeSqBatch<CAP>,
    pushed: usize,
}

impl<const CAP: usize> NvmeSqWriter<'_, CAP> {
    /// Stages an [`NvmeOpcode::Read`] 64-byte SQE and returns its assigned [`NvmeCid`].
    pub fn push_read(&mut self, args: NvmeReadArgs) -> Result<NvmeCid, HwError> {
        if self.batch.remaining() == 0 {
            return Err(HwError::BatchFull { capacity: CAP });
        }
        let nlb = self.batch.validate_prp(args.block_count, args.prp1, args.prp2)?;
        let cid = self.batch.alloc_cid();
        let slba = args.lba.as_u64();
        let sqe = NvmeSqe {
            opcode: NvmeOpcode::Read.to_u8(),
            flags: 0,
            cid: cid.as_u16(),
            nsid: self.batch.nsid.as_u32(),
            cdw2: 0,
            cdw3: 0,
            mptr: 0,
            prp1: args.prp1.as_u64(),
            prp2: args.prp2.as_u64(),
            cdw10: Cast::<u64, u32>::truncate(slba),
            cdw11: Cast::<u64, u32>::truncate(slba >> 32),
            cdw12: u32::from(nlb),
            cdw13: 0,
            cdw14: 0,
            cdw15: 0,
        };
        self.batch.push_raw(sqe)?;
        self.pushed += 1;
        Ok(cid)
    }

    /// Stages an [`NvmeOpcode::Write`] 64-byte SQE and returns its assigned [`NvmeCid`].
    ///
    /// Fails loudly with [`HwError::FuaUnsupported`] if `args.fua == FuaMode::ForceUnitAccess` on
    /// a block device that does not advertise FUA (Rule 3).
    pub fn push_write(&mut self, args: NvmeWriteArgs) -> Result<NvmeCid, HwError> {
        if matches!(args.fua, FuaMode::ForceUnitAccess) && !self.batch.supports_fua {
            return Err(HwError::FuaUnsupported { kind: self.batch.kind });
        }
        if self.batch.remaining() == 0 {
            return Err(HwError::BatchFull { capacity: CAP });
        }
        let nlb = self.batch.validate_prp(args.block_count, args.prp1, args.prp2)?;
        let cid = self.batch.alloc_cid();
        let slba = args.lba.as_u64();
        let fua_bit = match args.fua {
            FuaMode::ForceUnitAccess => NVME_RW_FUA,
            FuaMode::VolatileCache => 0,
        };
        let sqe = NvmeSqe {
            opcode: NvmeOpcode::Write.to_u8(),
            flags: 0,
            cid: cid.as_u16(),
            nsid: self.batch.nsid.as_u32(),
            cdw2: 0,
            cdw3: 0,
            mptr: 0,
            prp1: args.prp1.as_u64(),
            prp2: args.prp2.as_u64(),
            cdw10: Cast::<u64, u32>::truncate(slba),
            cdw11: Cast::<u64, u32>::truncate(slba >> 32),
            cdw12: u32::from(nlb) | fua_bit,
            cdw13: 0,
            cdw14: 0,
            cdw15: 0,
        };
        self.batch.push_raw(sqe)?;
        self.pushed += 1;
        Ok(cid)
    }

    /// Stages an [`NvmeOpcode::Flush`] 64-byte SQE committing volatile cache to NVM media.
    pub fn push_flush(&mut self) -> Result<NvmeCid, HwError> {
        if self.batch.remaining() == 0 {
            return Err(HwError::BatchFull { capacity: CAP });
        }
        let cid = self.batch.alloc_cid();
        let sqe = NvmeSqe {
            opcode: NvmeOpcode::Flush.to_u8(),
            flags: 0,
            cid: cid.as_u16(),
            nsid: self.batch.nsid.as_u32(),
            ..NvmeSqe::ZERO
        };
        self.batch.push_raw(sqe)?;
        self.pushed += 1;
        Ok(cid)
    }

    /// Stages an [`NvmeOpcode::DatasetMgmtTrim`] (Deallocate / TRIM) 64-byte SQE referencing
    /// `range_count` (`1..=255`) 16-byte NVMe DSM range descriptors at `prp1`.
    pub fn push_trim(&mut self, prp1: DmaAddr, range_count: u8) -> Result<NvmeCid, HwError> {
        if !self.batch.supports_trim || range_count == 0 {
            return Err(HwError::TrimUnsupported { kind: self.batch.kind, range_count });
        }
        if prp1.is_null() || !prp1.is_aligned_to(4) {
            return Err(HwError::UnalignedAddress { addr: prp1, required_align: 4 });
        }
        if self.batch.remaining() == 0 {
            return Err(HwError::BatchFull { capacity: CAP });
        }
        let cid = self.batch.alloc_cid();
        let sqe = NvmeSqe {
            opcode: NvmeOpcode::DatasetMgmtTrim.to_u8(),
            flags: 0,
            cid: cid.as_u16(),
            nsid: self.batch.nsid.as_u32(),
            prp1: prp1.as_u64(),
            cdw10: u32::from(range_count - 1),
            cdw11: NVME_DSM_ATTR_DEALLOCATE,
            ..NvmeSqe::ZERO
        };
        self.batch.push_raw(sqe)?;
        self.pushed += 1;
        Ok(cid)
    }

    /// Number of SQEs appended through this writer.
    #[inline]
    #[must_use]
    pub const fn pushed(&self) -> usize {
        self.pushed
    }

    /// Remaining free SQE slots in the underlying batch.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.batch.remaining()
    }
}

// ============================================================================
// Part 4: CPU / SIMD / Security (BTI + SSBS) & GPU Hardware Capabilities
// ============================================================================

/// Target CPU instruction set architecture.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum CpuArch {
    /// 64-bit ARM (Apple Silicon M-series, AWS Graviton4 / Neoverse V2).
    Aarch64,
    /// 64-bit x86 (AMD EPYC, Intel Xeon, Windows x64).
    X86_64,
}

impl Show for CpuArch {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Aarch64 => out.str("aarch64"),
            Self::X86_64 => out.str("x86_64"),
        };
    }
}

/// Ranked SIMD hardware execution tier.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SimdTier {
    /// Scalar fallback (no vector registers).
    Scalar,
    /// 128-bit ARM NEON.
    Neon,
    /// 256-bit x86 AVX2.
    Avx2,
    /// Scalable ARM SVE2.
    Sve2,
    /// 512-bit x86 AVX-512.
    Avx512,
}

impl Show for SimdTier {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Scalar => out.str("Scalar"),
            Self::Neon => out.str("Neon"),
            Self::Avx2 => out.str("Avx2"),
            Self::Sve2 => out.str("Sve2"),
            Self::Avx512 => out.str("Avx512"),
        };
    }
}

/// CPU topology, cache hierarchy, SIMD, crypto, and hardware SFI/Spectre security capabilities.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct CpuCaps {
    /// Target ISA architecture.
    pub arch: CpuArch,
    /// Number of physical cores across all NUMA nodes.
    pub physical_cores: u16,
    /// L1/L2 coherency cache-line size in bytes (`128` on Apple Silicon, `64` on Neoverse/x86_64).
    pub cache_line_bytes: u16,
    /// Per-core L1 data cache size in bytes.
    pub l1d_bytes: u32,
    /// Per-core or per-cluster L2 cache size in bytes.
    pub l2_bytes: u32,
    /// Number of NUMA memory domains.
    pub numa_nodes: u8,
    /// ARM NEON (AdvSIMD) available.
    pub neon: bool,
    /// ARM SVE2 available.
    pub sve2: bool,
    /// ARM SME / Apple AMX matrix coprocessor available.
    pub sme_amx: bool,
    /// x86_64 AVX2 available.
    pub avx2: bool,
    /// x86_64 AVX-512 available.
    pub avx512: bool,
    /// ARMv8.1 Large System Extensions (`CASAL`/`LDADDAL`) atomics available.
    pub lse_atomics: bool,
    /// Hardware AES acceleration available.
    pub aes: bool,
    /// Hardware SHA-3 acceleration available.
    pub sha3: bool,
    /// Hardware CRC32C instructions available.
    pub crc32c: bool,
    /// ARMv8.5 Branch Target Identification (`BTI`) for strict SFI / `blaze-sfi-verify`.
    pub arm_bti: bool,
    /// ARMv8.5 Speculative Store Bypass Safe (`SSBS`) matching `SpectrePolicy`.
    pub arm_ssbs: bool,
}

impl CpuCaps {
    /// Returns the highest-throughput SIMD tier supported by this CPU.
    #[inline]
    #[must_use]
    pub const fn best_simd(&self) -> SimdTier {
        if self.avx512 {
            SimdTier::Avx512
        } else if self.sve2 {
            SimdTier::Sve2
        } else if self.avx2 {
            SimdTier::Avx2
        } else if self.neon {
            SimdTier::Neon
        } else {
            SimdTier::Scalar
        }
    }

    /// Returns `true` when this CPU supports hardware-enforced strict SFI (`arm_bti && arm_ssbs`
    /// on AArch64, matching `SpectrePolicy` & `blaze-sfi-verify`).
    #[inline]
    #[must_use]
    pub const fn supports_strict_sfi(&self) -> bool {
        matches!(self.arch, CpuArch::Aarch64) && self.arm_bti && self.arm_ssbs
    }

    /// Physical cores assigned to a single NUMA node (uniform partition).
    #[inline]
    #[must_use]
    pub const fn cores_per_numa_node(&self) -> u16 {
        if self.numa_nodes == 0 {
            0
        } else {
            self.physical_cores / Cast::<u8, u16>::widen(self.numa_nodes)
        }
    }
}

/// GPU hardware accelerator family.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum GpuKind {
    /// Apple Silicon unified-memory GPU (Metal / zero-copy CPU<->GPU `TenantMemorySlice`).
    AppleSiliconUnified,
    /// AMD Ryzen AI Max / Strix Halo unified-memory APU.
    AmdStrixHaloUnified,
    /// Discrete AMD Radeon Pro RDNA workstation GPU.
    AmdRadeonProRdna,
    /// Discrete AMD Instinct CDNA datacenter GPU (MI300X, GPUDirect RDMA).
    AmdInstinctCdna,
    /// Discrete NVIDIA CUDA datacenter/workstation GPU (GPUDirect RDMA on datacenter SKUs).
    NvidiaCuda,
    /// Intel Arc Xe GPU.
    IntelArc,
    /// No GPU present on this machine.
    None,
}

impl Show for GpuKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::AppleSiliconUnified => out.str("AppleSiliconUnified"),
            Self::AmdStrixHaloUnified => out.str("AmdStrixHaloUnified"),
            Self::AmdRadeonProRdna => out.str("AmdRadeonProRdna"),
            Self::AmdInstinctCdna => out.str("AmdInstinctCdna"),
            Self::NvidiaCuda => out.str("NvidiaCuda"),
            Self::IntelArc => out.str("IntelArc"),
            Self::None => out.str("None"),
        };
    }
}

/// GPU hardware capabilities probed once at startup.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct GpuCaps {
    /// GPU hardware kind.
    pub kind: GpuKind,
    /// Zero-copy CPU<->GPU coherent unified memory (`TenantMemorySlice` shared without PCIe copy).
    pub unified_memory: bool,
    /// PCIe peer-to-peer GPUDirect RDMA supported directly into GPU HBM/VRAM.
    pub gpudirect_rdma: bool,
    /// SPIR-V 1.6 shader binary execution supported.
    pub spirv_1_6: bool,
    /// Inline hardware ray-query (`RayQuery` / `Tlas`) supported.
    pub ray_query: bool,
    /// Hardware SIMD subgroup / warp / wavefront lane width (`32` Apple/NVIDIA, `64` AMD CDNA).
    pub subgroup_size: u16,
    /// Dedicated VRAM or unified GPU-addressable memory capacity in bytes.
    pub vram_bytes: u64,
}

impl GpuCaps {
    /// Returns `true` when a GPU device is present (`kind != GpuKind::None`).
    #[inline]
    #[must_use]
    pub const fn is_present(&self) -> bool {
        !matches!(self.kind, GpuKind::None)
    }

    /// Returns `true` when CPU and GPU can share a `TenantMemorySlice` with zero copy.
    #[inline]
    #[must_use]
    pub const fn supports_zero_copy_tenant_slice(&self) -> bool {
        self.is_present() && self.unified_memory
    }

    /// Returns `true` when BOTH this GPU and `nic` support GPUDirect RDMA over RDMA verbs.
    #[inline]
    #[must_use]
    pub const fn supports_gpudirect_with(&self, nic: &NicCaps) -> bool {
        self.is_present() && self.gpudirect_rdma && nic.rdma_verbs && nic.gpudirect_rdma
    }
}

// ============================================================================
// Part 5: NUMA Locality Planner & Canonical Machine Profiles (`MachineCaps`)
// ============================================================================

/// Zero-cross-socket NUMA affinity plan assigning one actor worker to a physical core, NIC RX/TX
/// queue pair, and NVMe submission queue on the same NUMA socket.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NumaPinPlan {
    /// Logical actor worker index.
    pub actor_index: ActorIndex,
    /// Selected NUMA socket for this actor worker.
    pub numa_node: NumaNode,
    /// Physical CPU core inside `numa_node`.
    pub cpu_core: CoreId,
    /// Dedicated/hashed NIC RX queue index.
    pub nic_rx_queue: QueueId,
    /// Dedicated/hashed NIC TX queue index.
    pub nic_tx_queue: QueueId,
    /// Dedicated/hashed NVMe/block submission queue index.
    pub block_sq_id: QueueId,
    /// `true` only if the NIC resides on a different NUMA socket than `numa_node`.
    pub cross_socket_nic: bool,
    /// `true` only if the NVMe/block controller resides on a different NUMA socket than `numa_node`.
    pub cross_socket_block: bool,
}

impl NumaPinPlan {
    /// Returns `true` when CPU core, NIC queues, and NVMe submission queue all share one NUMA node.
    #[inline]
    #[must_use]
    pub const fn is_zero_cross_socket(&self) -> bool {
        !self.cross_socket_nic && !self.cross_socket_block
    }
}

impl Show for NumaPinPlan {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("NumaPinPlan(")
            .show(&self.actor_index)
            .str(", ")
            .show(&self.numa_node)
            .str(", ")
            .show(&self.cpu_core)
            .str(", rx=")
            .show(&self.nic_rx_queue)
            .str(", tx=")
            .show(&self.nic_tx_queue)
            .str(", blk=")
            .show(&self.block_sq_id)
            .byte(b')');
    }
}

/// Complete hardware-floor capability profile of a single host machine.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct MachineCaps {
    /// CPU ISA, cache geometry, SIMD, and SFI/Spectre hardware features.
    pub cpu: CpuCaps,
    /// Primary NIC / RDMA hardware capabilities.
    pub nic: NicCaps,
    /// Primary NVMe / block storage hardware capabilities.
    pub block: BlockHwCaps,
    /// Primary GPU hardware capabilities.
    pub gpu: GpuCaps,
}

impl MachineCaps {
    /// Canonical Apple Silicon M4 Max workstation profile (16 cores, 128 B cache line, NEON +
    /// SME/AMX, BTI + SSBS strict SFI, Apple NVMe, 128 GiB unified-memory GPU).
    #[must_use]
    pub const fn apple_silicon_m4_max() -> Self {
        Self {
            cpu: CpuCaps {
                arch: CpuArch::Aarch64,
                physical_cores: 16,
                cache_line_bytes: 128,
                l1d_bytes: 131_072,
                l2_bytes: 16 * 1024 * 1024,
                numa_nodes: 1,
                neon: true,
                sve2: false,
                sme_amx: true,
                avx2: false,
                avx512: false,
                lse_atomics: true,
                aes: true,
                sha3: true,
                crc32c: true,
                arm_bti: true,
                arm_ssbs: true,
            },
            nic: NicCaps {
                kind: NicKind::AppleLoopback,
                link_gbps: 40,
                mtu: 16_384,
                rx_queues: 8,
                tx_queues: 8,
                numa_node: NumaNode(0),
                rdma_verbs: false,
                rdma_inline_max: 0,
                rdma_max_sge: 0,
                gpudirect_rdma: false,
                af_xdp_zerocopy: false,
                io_uring_send_zc: false,
                io_uring_pbuf_ring: false,
                windows_rio: false,
                udp_gso_gro: false,
                rss_toeplitz: false,
            },
            block: BlockHwCaps {
                kind: BlockHwKind::AppleNvme,
                logical_block_bytes: 4096,
                physical_block_bytes: 4096,
                atomic_write_unit_min: 4096,
                atomic_write_unit_max: 4096,
                queue_depth: QueueDepth(64),
                numa_node: NumaNode(0),
                uring_cmd_passthrough: false,
                io_uring_iopoll: false,
                fua: true,
                discard_trim: true,
                zns: false,
            },
            gpu: GpuCaps {
                kind: GpuKind::AppleSiliconUnified,
                unified_memory: true,
                gpudirect_rdma: false,
                spirv_1_6: true,
                ray_query: true,
                subgroup_size: 32,
                vram_bytes: 128 * 1024 * 1024 * 1024,
            },
        }
    }

    /// Canonical 128-core Linux bare-metal server profile: dual-socket x86_64 AVX-512, 400 GbE
    /// Mellanox ConnectX-7 (`ibverbs` RDMA + 512 B inline + GPUDirect RDMA), NVMe `URING_CMD`
    /// passthrough with 4..64 KiB `RWF_ATOMIC`, and AMD Instinct MI300X (192 GiB HBM3).
    #[must_use]
    pub const fn linux_128c_connectx7_nvme_mi300x() -> Self {
        Self {
            cpu: CpuCaps {
                arch: CpuArch::X86_64,
                physical_cores: 128,
                cache_line_bytes: 64,
                l1d_bytes: 32_768,
                l2_bytes: 1_048_576,
                numa_nodes: 2,
                neon: false,
                sve2: false,
                sme_amx: false,
                avx2: true,
                avx512: true,
                lse_atomics: false,
                aes: true,
                sha3: true,
                crc32c: true,
                arm_bti: false,
                arm_ssbs: false,
            },
            nic: NicCaps {
                kind: NicKind::MellanoxConnectX,
                link_gbps: 400,
                mtu: 4200,
                rx_queues: 64,
                tx_queues: 64,
                numa_node: NumaNode(0),
                rdma_verbs: true,
                rdma_inline_max: 512,
                rdma_max_sge: 16,
                gpudirect_rdma: true,
                af_xdp_zerocopy: true,
                io_uring_send_zc: true,
                io_uring_pbuf_ring: true,
                windows_rio: false,
                udp_gso_gro: true,
                rss_toeplitz: true,
            },
            block: BlockHwCaps {
                kind: BlockHwKind::NvmePassthrough,
                logical_block_bytes: 4096,
                physical_block_bytes: 4096,
                atomic_write_unit_min: 4096,
                atomic_write_unit_max: 65_536,
                queue_depth: QueueDepth(1024),
                numa_node: NumaNode(0),
                uring_cmd_passthrough: true,
                io_uring_iopoll: true,
                fua: true,
                discard_trim: true,
                zns: false,
            },
            gpu: GpuCaps {
                kind: GpuKind::AmdInstinctCdna,
                unified_memory: false,
                gpudirect_rdma: true,
                spirv_1_6: true,
                ray_query: false,
                subgroup_size: 64,
                vram_bytes: 192 * 1024 * 1024 * 1024,
            },
        }
    }

    /// Canonical AWS Graviton4 (Neoverse V2) cloud instance profile: 96 physical AArch64 cores,
    /// 64 B cache line, SVE2 + BTI + SSBS strict SFI, AWS ENA (`io_uring` `SEND_ZC` + `PBUF_RING`
    /// + UDP GSO), NVMe `io_uring` `IOPOLL` + `RWF_ATOMIC`, no GPU.
    #[must_use]
    pub const fn aws_graviton4_ena() -> Self {
        Self {
            cpu: CpuCaps {
                arch: CpuArch::Aarch64,
                physical_cores: 96,
                cache_line_bytes: 64,
                l1d_bytes: 65_536,
                l2_bytes: 2 * 1024 * 1024,
                numa_nodes: 2,
                neon: true,
                sve2: true,
                sme_amx: false,
                avx2: false,
                avx512: false,
                lse_atomics: true,
                aes: true,
                sha3: true,
                crc32c: true,
                arm_bti: true,
                arm_ssbs: true,
            },
            nic: NicCaps {
                kind: NicKind::AwsEna,
                link_gbps: 50,
                mtu: 9001,
                rx_queues: 32,
                tx_queues: 32,
                numa_node: NumaNode(0),
                rdma_verbs: false,
                rdma_inline_max: 0,
                rdma_max_sge: 0,
                gpudirect_rdma: false,
                af_xdp_zerocopy: false,
                io_uring_send_zc: true,
                io_uring_pbuf_ring: true,
                windows_rio: false,
                udp_gso_gro: true,
                rss_toeplitz: true,
            },
            block: BlockHwCaps {
                kind: BlockHwKind::NvmeBlock,
                logical_block_bytes: 4096,
                physical_block_bytes: 4096,
                atomic_write_unit_min: 4096,
                atomic_write_unit_max: 16_384,
                queue_depth: QueueDepth(256),
                numa_node: NumaNode(0),
                uring_cmd_passthrough: false,
                io_uring_iopoll: true,
                fua: true,
                discard_trim: true,
                zns: false,
            },
            gpu: GpuCaps {
                kind: GpuKind::None,
                unified_memory: false,
                gpudirect_rdma: false,
                spirv_1_6: false,
                ray_query: false,
                subgroup_size: 0,
                vram_bytes: 0,
            },
        }
    }

    /// Canonical Windows x64 workstation/server profile: 32 cores, AVX2, Windows `RIO`
    /// registered-memory NIC, NVMe block storage (`DirectOsIo`), discrete NVIDIA CUDA GPU.
    #[must_use]
    pub const fn windows_x64_rio_nvme() -> Self {
        Self {
            cpu: CpuCaps {
                arch: CpuArch::X86_64,
                physical_cores: 32,
                cache_line_bytes: 64,
                l1d_bytes: 32_768,
                l2_bytes: 1_048_576,
                numa_nodes: 1,
                neon: false,
                sve2: false,
                sme_amx: false,
                avx2: true,
                avx512: false,
                lse_atomics: false,
                aes: true,
                sha3: false,
                crc32c: true,
                arm_bti: false,
                arm_ssbs: false,
            },
            nic: NicCaps {
                kind: NicKind::WindowsRio,
                link_gbps: 25,
                mtu: 1500,
                rx_queues: 16,
                tx_queues: 16,
                numa_node: NumaNode(0),
                rdma_verbs: false,
                rdma_inline_max: 0,
                rdma_max_sge: 0,
                gpudirect_rdma: false,
                af_xdp_zerocopy: false,
                io_uring_send_zc: false,
                io_uring_pbuf_ring: false,
                windows_rio: true,
                udp_gso_gro: true,
                rss_toeplitz: true,
            },
            block: BlockHwCaps {
                kind: BlockHwKind::NvmeBlock,
                logical_block_bytes: 4096,
                physical_block_bytes: 4096,
                atomic_write_unit_min: 4096,
                atomic_write_unit_max: 4096,
                queue_depth: QueueDepth(128),
                numa_node: NumaNode(0),
                uring_cmd_passthrough: false,
                io_uring_iopoll: false,
                fua: true,
                discard_trim: true,
                zns: false,
            },
            gpu: GpuCaps {
                kind: GpuKind::NvidiaCuda,
                unified_memory: false,
                gpudirect_rdma: false,
                spirv_1_6: true,
                ray_query: true,
                subgroup_size: 32,
                vram_bytes: 24 * 1024 * 1024 * 1024,
            },
        }
    }

    /// Plans the network datapath for this machine, intersecting GPUDirect RDMA across both
    /// `self.nic` and `self.gpu`.
    #[inline]
    #[must_use = "datapath planning fails loudly when required kernel bypass is absent"]
    pub const fn plan_net_datapath(
        &self,
        workload: NetWorkload,
        bypass: BypassPolicy,
    ) -> Result<NetDatapath, HwError> {
        self.nic.plan_datapath_with_gpu(&self.gpu, workload, bypass)
    }

    /// Plans the block storage datapath for this machine.
    #[inline]
    #[must_use]
    pub const fn plan_block_datapath(&self, workload: BlockWorkload) -> BlockDatapath {
        self.block.plan_datapath(workload)
    }

    /// Pins an actor worker core to the exact same [`NumaNode`] as its NIC RX/TX queues and NVMe
    /// submission queue (0 cross-socket traffic whenever NIC & NVMe are colocated).
    ///
    /// Fails loudly with [`HwError::InvalidTopology`] if `physical_cores == 0` or `numa_nodes == 0`.
    pub const fn try_plan_actor_pin(&self, actor: ActorIndex) -> Result<NumaPinPlan, HwError> {
        if self.cpu.physical_cores == 0 || self.cpu.numa_nodes == 0 {
            return Err(HwError::InvalidTopology {
                physical_cores: self.cpu.physical_cores,
                numa_nodes: self.cpu.numa_nodes,
            });
        }
        Ok(self.plan_actor_pin(actor))
    }

    /// Pins an actor worker core to the exact same [`NumaNode`] as its NIC RX/TX queues and NVMe
    /// submission queue (0 cross-socket traffic whenever `nic.numa_node == block.numa_node`).
    #[must_use]
    pub const fn plan_actor_pin(&self, actor: ActorIndex) -> NumaPinPlan {
        let numa_count = if self.cpu.numa_nodes == 0 { 1 } else { self.cpu.numa_nodes };
        let preferred_node = self.nic.numa_node.as_u8();
        let node_u8 = if preferred_node < numa_count {
            preferred_node
        } else {
            preferred_node % numa_count
        };
        let numa_node = NumaNode(node_u8);

        let total_cores = self.cpu.physical_cores;
        let numa_count_u16 = Cast::<u8, u16>::widen(numa_count);
        let node_u16 = Cast::<u8, u16>::widen(node_u8);
        let base_per_node = total_cores / numa_count_u16;
        let remainder = total_cores % numa_count_u16;

        // Partition physical cores contiguously across NUMA nodes:
        // node `n` owns `base_per_node + (n < remainder ? 1 : 0)` cores starting at `node_start`.
        let extra_before = if node_u16 < remainder { node_u16 } else { remainder };
        let node_start = node_u16 * base_per_node + extra_before;
        let node_cores = base_per_node + if node_u16 < remainder { 1 } else { 0 };

        let actor_u32 = actor.as_u32();
        let cpu_core = if node_cores == 0 {
            CoreId(0)
        } else {
            let local_offset = actor_u32 % Cast::<u16, u32>::widen(node_cores);
            CoreId(node_start + Cast::<u32, u16>::truncate(local_offset))
        };

        let nic_rx_queue = if self.nic.rx_queues == 0 {
            QueueId(0)
        } else {
            QueueId(Cast::<u32, u16>::truncate(
                actor_u32 % Cast::<u16, u32>::widen(self.nic.rx_queues),
            ))
        };
        let nic_tx_queue = if self.nic.tx_queues == 0 {
            QueueId(0)
        } else {
            QueueId(Cast::<u32, u16>::truncate(
                actor_u32 % Cast::<u16, u32>::widen(self.nic.tx_queues),
            ))
        };
        let block_sq_id = if self.block.queue_depth.as_u16() == 0 {
            QueueId(0)
        } else {
            QueueId(Cast::<u32, u16>::truncate(
                actor_u32 % Cast::<u16, u32>::widen(self.block.queue_depth.as_u16()),
            ))
        };

        NumaPinPlan {
            actor_index: actor,
            numa_node,
            cpu_core,
            nic_rx_queue,
            nic_tx_queue,
            block_sq_id,
            cross_socket_nic: numa_node.as_u8() != self.nic.numa_node.as_u8(),
            cross_socket_block: numa_node.as_u8() != self.block.numa_node.as_u8(),
        }
    }
}

// ============================================================================
// Private Little-Endian Helpers (Zero `unsafe`, Zero `as` Casts)
// ============================================================================

#[inline]
fn write_le_u16(buf: &mut [u8; 64], off: usize, v: u16) {
    let b = v.to_le_bytes();
    buf[off] = b[0];
    buf[off + 1] = b[1];
}

#[inline]
fn write_le_u32(buf: &mut [u8; 64], off: usize, v: u32) {
    let b = v.to_le_bytes();
    buf[off] = b[0];
    buf[off + 1] = b[1];
    buf[off + 2] = b[2];
    buf[off + 3] = b[3];
}

#[inline]
fn write_le_u64(buf: &mut [u8; 64], off: usize, v: u64) {
    let b = v.to_le_bytes();
    buf[off] = b[0];
    buf[off + 1] = b[1];
    buf[off + 2] = b[2];
    buf[off + 3] = b[3];
    buf[off + 4] = b[4];
    buf[off + 5] = b[5];
    buf[off + 6] = b[6];
    buf[off + 7] = b[7];
}

#[inline]
const fn read_le_u16_64(b: &[u8; 64], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

#[inline]
const fn read_le_u32_64(b: &[u8; 64], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline]
const fn read_le_u64_64(b: &[u8; 64], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off],
        b[off + 1],
        b[off + 2],
        b[off + 3],
        b[off + 4],
        b[off + 5],
        b[off + 6],
        b[off + 7],
    ])
}

#[inline]
fn write_le_u16_16(buf: &mut [u8; 16], off: usize, v: u16) {
    let b = v.to_le_bytes();
    buf[off] = b[0];
    buf[off + 1] = b[1];
}

#[inline]
fn write_le_u32_16(buf: &mut [u8; 16], off: usize, v: u32) {
    let b = v.to_le_bytes();
    buf[off] = b[0];
    buf[off + 1] = b[1];
    buf[off + 2] = b[2];
    buf[off + 3] = b[3];
}

#[inline]
const fn read_le_u16_16(b: &[u8; 16], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

#[inline]
const fn read_le_u32_16(b: &[u8; 16], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

// ============================================================================
// Tests & 256-Seed Hardware-Floor DST (Rule 43, Rule 53)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::FixedString;

    /// Pure deterministic SplitMix64 PRNG (zero ambient randomness, Rule 75).
    struct DetRng {
        state: u64,
    }

    impl DetRng {
        const fn new(seed: u64) -> Self {
            Self { state: seed.wrapping_add(0x9E37_79B9_7F4A_7C15) }
        }

        fn next_u64(&mut self) -> u64 {
            self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }

        fn next_usize(&mut self, bound: usize) -> usize {
            if bound == 0 {
                return 0;
            }
            let bound_u64 = Cast::<usize, u64>::widen(bound);
            Cast::<u64, usize>::truncate(self.next_u64() % bound_u64)
        }

        fn next_u32(&mut self, bound: u32) -> u32 {
            if bound == 0 {
                return 0;
            }
            Cast::<u64, u32>::truncate(self.next_u64() % u64::from(bound))
        }
    }

    /// Zero-`core::fmt` test unwrap rendering [`HwError`] through [`Show`] into a stack buffer.
    #[track_caller]
    fn must_ok<T>(res: Result<T, HwError>, ctx: &str) -> T {
        match res {
            Ok(v) => v,
            Err(err) => {
                let mut buf = FixedString::<160>::new();
                err.show(&mut buf);
                panic!("{ctx}: {}", buf.as_str());
            }
        }
    }

    /// Reference oracle verifying every RDMA doorbell batch invariant (Rule 53).
    fn check_rdma_batch_oracle<const CAP: usize>(
        batch: &RdmaSqBatch<CAP>,
        doorbell: &RdmaDoorbellBatch,
        expected_mode: SignaledMode,
    ) -> Result<(), &'static str> {
        let wqes = batch.as_slice();
        if wqes.is_empty() {
            return Err("oracle: sealed doorbell batch must not be empty");
        }
        if doorbell.mmio_doorbell_writes != 1 {
            return Err("oracle: doorbell batch must issue exactly 1 PCIe MMIO write");
        }
        if usize::from(doorbell.wqe_count) != wqes.len() {
            return Err("oracle: doorbell wqe_count disagrees with staged slice length");
        }
        let inline_max_u32 = u32::from(batch.inline_max());
        let last_idx = wqes.len() - 1;
        let mut count_signaled = 0u16;
        let mut count_inline = 0u16;
        let mut count_dma = 0u16;
        let mut sum_bytes = 0u64;

        let mut i = 0usize;
        while i < wqes.len() {
            let wqe = &wqes[i];
            let want_sig = match expected_mode {
                SignaledMode::LastInBatch => i == last_idx,
                SignaledMode::EveryWqe => true,
            };
            if wqe.signaled != want_sig {
                return Err("oracle: WQE IBV_SEND_SIGNALED bit violated signaling policy");
            }
            if ((wqe.send_flags() & IBV_SEND_SIGNALED) != 0) != want_sig {
                return Err("oracle: WQE send_flags() disagrees with signaled bit");
            }
            match wqe.op {
                RdmaOp::SendInline => {
                    if !wqe.inline_data || wqe.byte_len > inline_max_u32 {
                        return Err("oracle: SendInline must have inline_data && len <= inline_max");
                    }
                }
                RdmaOp::SendSge { sge_count } => {
                    if wqe.inline_data || sge_count == 0 || sge_count > batch.max_sge() {
                        return Err("oracle: SendSge must be non-inline with valid sge_count");
                    }
                }
                RdmaOp::Write { .. } => {
                    let want_inline = wqe.byte_len <= inline_max_u32;
                    if wqe.inline_data != want_inline {
                        return Err("oracle: RdmaWrite inline_data threshold mismatch");
                    }
                }
                RdmaOp::Read { .. } => {
                    if wqe.inline_data {
                        return Err("oracle: RdmaRead must never set inline_data");
                    }
                }
            }
            if wqe.signaled {
                count_signaled += 1;
            }
            if wqe.inline_data {
                count_inline += 1;
            } else {
                count_dma += 1;
            }
            sum_bytes += u64::from(wqe.byte_len);
            i += 1;
        }

        if count_signaled != doorbell.signaled_count {
            return Err("oracle: signaled_count disagrees with WQE flags");
        }
        if matches!(expected_mode, SignaledMode::LastInBatch) && count_signaled != 1 {
            return Err("oracle: LastInBatch must amortize to exactly 1 signaled WQE");
        }
        if count_inline != doorbell.inline_wqe_count || count_dma != doorbell.dma_wqe_count {
            return Err("oracle: inline/dma WQE counts disagree with slice");
        }
        if sum_bytes != doorbell.total_bytes {
            return Err("oracle: total_bytes disagrees with WQE sum");
        }
        Ok(())
    }

    /// The invariant: across 256 deterministic seeds of random workloads, message sizes, block
    /// sizes, and hardware profiles:
    /// 1. ConnectX-7 selects `RdmaVerbs`, routes `<= rdma_inline_max` to `SendInline` and larger
    ///    messages to DMA, amortizes `IBV_SEND_SIGNALED` to 1 per doorbell batch, and sets
    ///    `gpudirect = true` iff both NIC & GPU support GPUDirect RDMA;
    /// 2. `BypassPolicy::RequireKernelBypass` never falls back on a non-bypass NIC (Rule 3);
    /// 3. `RWF_ATOMIC` strictly enforces `[min, max]`, power-of-2 length, and natural alignment;
    /// 4. `NumaPinPlan` matches `nic.numa_node == block.numa_node` with zero cross-socket traffic
    ///    when colocated and assigns a physical core inside that NUMA socket;
    /// 5. Pure-Rust 64 B `NvmeSqe` & 16 B `NvmeCqe` batching round-trips bit-for-bit behind 1 MMIO
    ///    doorbell write.
    #[test]
    fn hw_floor_256_seed_planner_and_rdma_batch_dst() {
        const WORKLOADS: [NetWorkload; 4] = [
            NetWorkload::ActorRpc,
            NetWorkload::BulkTransfer,
            NetWorkload::PacketDatagram,
            NetWorkload::GpuCollective,
        ];
        const BLK_WORKLOADS: [BlockWorkload; 3] = [
            BlockWorkload::CowSuperblockCommit,
            BlockWorkload::RandomPageIops,
            BlockWorkload::SequentialStream,
        ];

        let mut seen_inline_send = 0u64;
        let mut seen_dma_send = 0u64;
        let mut seen_rdma_write = 0u64;
        let mut seen_rdma_read = 0u64;
        let mut seen_gpudirect_on = 0u64;
        let mut seen_gpudirect_off = 0u64;
        let mut seen_bypass_rejected = 0u64;
        let mut seen_af_xdp = 0u64;
        let mut seen_atomic_ok = 0u64;
        let mut seen_atomic_rejected = 0u64;
        let mut seen_colocated_numa = 0u64;
        let mut seen_nvme_doorbells = 0u64;

        let mr = must_ok(
            MrRegion::try_new(MrRegionSpec {
                base_addr: DmaAddr(0x0000_7000_0000_0000),
                byte_len: 16 * 1024 * 1024,
                lkey: MrKey(0x1122_3344),
                rkey: MrKey(0x5566_7788),
                align_bytes: 4096,
            }),
            "valid test MrRegion",
        );

        let mut seed = 0u64;
        while seed < 256 {
            let mut rng = DetRng::new(seed);
            let net_wl = WORKLOADS[rng.next_usize(WORKLOADS.len())];
            let blk_wl = BLK_WORKLOADS[rng.next_usize(BLK_WORKLOADS.len())];

            // --- 1. Mellanox ConnectX-7 RDMA + GPUDirect + Doorbell Batching ---
            let mut cx7 = MachineCaps::linux_128c_connectx7_nvme_mi300x();
            // Randomly vary GPU GPUDirect capability on odd/even seeds to test both sides.
            let gpu_has_gpudirect = (rng.next_u64() & 1) == 0;
            cx7.gpu.gpudirect_rdma = gpu_has_gpudirect;
            if (rng.next_u64() & 3) == 0 {
                cx7.gpu.kind = GpuKind::None;
            }
            let expect_gpudirect = cx7.nic.gpudirect_rdma && cx7.gpu.is_present() && cx7.gpu.gpudirect_rdma;

            let dp = must_ok(
                cx7.plan_net_datapath(net_wl, BypassPolicy::RequireKernelBypass),
                "ConnectX-7 must satisfy RequireKernelBypass",
            );
            match dp {
                NetDatapath::RdmaVerbs { inline_max, max_sge, gpudirect, .. } => {
                    assert!(inline_max == cx7.nic.rdma_inline_max);
                    assert!(max_sge == cx7.nic.rdma_max_sge);
                    assert!(gpudirect == expect_gpudirect);
                    if gpudirect {
                        seen_gpudirect_on += 1;
                    } else {
                        seen_gpudirect_off += 1;
                    }
                }
                _ => panic!("ConnectX-7 must select NetDatapath::RdmaVerbs"),
            }

            let mut rdma_batch = must_ok(
                RdmaSqBatch::<16>::try_new(QpNum(100 + Cast::<u64, u32>::truncate(seed)), &cx7.nic),
                "ConnectX-7 supports RDMA batch",
            );
            let wqe_n = 1 + rng.next_usize(16);
            {
                let mut w = rdma_batch.writer();
                let mut k = 0usize;
                while k < wqe_n {
                    let wr_id = WrId(seed * 64 + Cast::<usize, u64>::widen(k));
                    let offset = u64::from(rng.next_u32(4096)) * 64;
                    // Draw small (<= inline_max) and large (> inline_max) payloads roughly equally.
                    let byte_len = if (rng.next_u64() & 1) == 0 {
                        1 + rng.next_u32(u32::from(cx7.nic.rdma_inline_max))
                    } else {
                        u32::from(cx7.nic.rdma_inline_max) + 1 + rng.next_u32(65_000)
                    };
                    match rng.next_u32(3) {
                        0 => {
                            let op = must_ok(
                                w.push_send_auto(&mr, RdmaSendArgs { wr_id, local_offset: offset, byte_len }),
                                "push_send_auto",
                            );
                            if byte_len <= u32::from(cx7.nic.rdma_inline_max) {
                                assert!(op == RdmaOp::SendInline);
                                seen_inline_send += 1;
                            } else {
                                assert!(op == RdmaOp::SendSge { sge_count: 1 });
                                seen_dma_send += 1;
                            }
                        }
                        1 => {
                            let fence = if (rng.next_u64() & 1) == 0 {
                                RdmaFence::Unfenced
                            } else {
                                RdmaFence::FencePriorReads
                            };
                            must_ok(
                                w.push_rdma_write(
                                    &mr,
                                    RdmaWriteArgs {
                                        wr_id,
                                        local_offset: offset,
                                        byte_len,
                                        remote_addr: DmaAddr(0x0000_8000_0000_0000 + offset),
                                        rkey: MrKey(0xDEAD_BEEF),
                                        fence,
                                    },
                                ),
                                "push_rdma_write",
                            );
                            seen_rdma_write += 1;
                        }
                        _ => {
                            must_ok(
                                w.push_rdma_read(
                                    &mr,
                                    RdmaReadArgs {
                                        wr_id,
                                        local_offset: offset,
                                        byte_len,
                                        remote_addr: DmaAddr(0x0000_9000_0000_0000 + offset),
                                        rkey: MrKey(0xCAFE_BABE),
                                        fence: RdmaFence::Unfenced,
                                    },
                                ),
                                "push_rdma_read",
                            );
                            seen_rdma_read += 1;
                        }
                    }
                    k += 1;
                }
                assert!(w.pushed() == wqe_n);
                assert!(w.remaining() == 16 - wqe_n);
            }
            let db = must_ok(
                rdma_batch.seal_doorbell(SignaledMode::LastInBatch),
                "seal RDMA doorbell",
            );
            assert!(
                check_rdma_batch_oracle(&rdma_batch, &db, SignaledMode::LastInBatch).is_ok(),
                "RDMA batch oracle failed"
            );
            rdma_batch.clear();
            assert!(rdma_batch.is_empty());

            // --- 2. Strict Rule-3 No Silent Fallback on Non-Bypass NICs ---
            let non_bypass_nic = match rng.next_u32(5) {
                0 => MachineCaps::apple_silicon_m4_max().nic,
                1 => MachineCaps::aws_graviton4_ena().nic,
                2 => MachineCaps::windows_x64_rio_nvme().nic,
                3 => NicCaps {
                    kind: NicKind::VirtioNet,
                    rdma_verbs: false,
                    af_xdp_zerocopy: false,
                    io_uring_send_zc: false,
                    io_uring_pbuf_ring: false,
                    windows_rio: false,
                    ..MachineCaps::aws_graviton4_ena().nic
                },
                _ => NicCaps {
                    kind: NicKind::GenericKernel,
                    rdma_verbs: false,
                    af_xdp_zerocopy: false,
                    io_uring_send_zc: false,
                    io_uring_pbuf_ring: false,
                    windows_rio: false,
                    ..MachineCaps::apple_silicon_m4_max().nic
                },
            };
            let bypass_res =
                non_bypass_nic.plan_datapath(net_wl, BypassPolicy::RequireKernelBypass);
            assert!(
                bypass_res == Err(HwError::KernelBypassUnavailable { nic: non_bypass_nic.kind }),
                "RequireKernelBypass MUST fail loudly on non-bypass NIC"
            );
            seen_bypass_rejected += 1;

            // Intel E810 with AF_XDP zero-copy MUST satisfy RequireKernelBypass.
            let e810 = NicCaps {
                kind: NicKind::IntelE810,
                link_gbps: 100,
                mtu: if (rng.next_u64() & 1) == 0 { 1500 } else { 9000 },
                rx_queues: 64,
                tx_queues: 64,
                numa_node: NumaNode(0),
                rdma_verbs: false,
                rdma_inline_max: 0,
                rdma_max_sge: 0,
                gpudirect_rdma: false,
                af_xdp_zerocopy: true,
                io_uring_send_zc: true,
                io_uring_pbuf_ring: true,
                windows_rio: false,
                udp_gso_gro: true,
                rss_toeplitz: true,
            };
            let e810_dp = must_ok(
                e810.plan_datapath(net_wl, BypassPolicy::RequireKernelBypass),
                "Intel E810 AF_XDP satisfies RequireKernelBypass",
            );
            assert!(matches!(e810_dp, NetDatapath::AfXdpZeroCopy { .. }));
            seen_af_xdp += 1;

            // --- 3. RWF_ATOMIC Untorn Hardware Atomic Write Validation ---
            let blk = match rng.next_u32(3) {
                0 => MachineCaps::linux_128c_connectx7_nvme_mi300x().block,
                1 => MachineCaps::aws_graviton4_ena().block,
                _ => MachineCaps::apple_silicon_m4_max().block,
            };
            let _planned_blk = blk.plan_datapath(blk_wl);
            // Always supports 4 KiB at 4 KiB-aligned offsets on all canonical profiles.
            assert!(blk.supports_untorn_atomic(4096));
            assert!(blk.validate_atomic_write(u64::from(rng.next_u32(1024)) * 4096, 4096).is_ok());

            let candidate_sizes: [u32; 9] = [0, 512, 2048, 3072, 4096, 6144, 8192, 65_536, 131_072];
            let sz = candidate_sizes[rng.next_usize(candidate_sizes.len())];
            let aligned_off = u64::from(rng.next_u32(64)) * u64::from(if sz == 0 { 1 } else { sz });
            let misalign = if (rng.next_u64() & 1) == 0 { 0u64 } else { 512u64 };
            let off = aligned_off + misalign;

            let expected_size_ok = sz != 0
                && sz.is_power_of_two()
                && sz >= blk.logical_block_bytes
                && sz >= blk.atomic_write_unit_min
                && sz <= blk.atomic_write_unit_max;
            assert!(blk.supports_untorn_atomic(sz) == expected_size_ok);
            let expected_full_ok = expected_size_ok && (off % u64::from(sz) == 0);
            let res_atomic = blk.validate_atomic_write(off, sz);
            assert!(res_atomic.is_ok() == expected_full_ok);
            if expected_full_ok {
                seen_atomic_ok += 1;
            } else {
                seen_atomic_rejected += 1;
            }

            // --- 4. NUMA Locality Planner (Colocated == 0 Cross-Socket Traffic) ---
            let numa_nodes = 1u8 + Cast::<u32, u8>::truncate(rng.next_u32(4)); // 1..=4 sockets
            let cores_per_socket = 4u16 + Cast::<u32, u16>::truncate(rng.next_u32(32));
            let colocated_node = NumaNode(Cast::<u32, u8>::truncate(rng.next_u32(u32::from(numa_nodes))));
            let mut numa_host = MachineCaps::linux_128c_connectx7_nvme_mi300x();
            numa_host.cpu.numa_nodes = numa_nodes;
            numa_host.cpu.physical_cores = cores_per_socket * u16::from(numa_nodes);
            numa_host.nic.numa_node = colocated_node;
            numa_host.block.numa_node = colocated_node;

            let actor = ActorIndex(rng.next_u32(256));
            let pin = must_ok(numa_host.try_plan_actor_pin(actor), "valid topology");
            assert!(pin.numa_node == colocated_node);
            assert!(pin.is_zero_cross_socket());
            let node_start = u16::from(colocated_node.as_u8()) * cores_per_socket;
            let node_end = node_start + cores_per_socket;
            assert!(pin.cpu_core.as_u16() >= node_start && pin.cpu_core.as_u16() < node_end);
            assert!(pin.nic_rx_queue.as_u16() < numa_host.nic.rx_queues);
            assert!(pin.nic_tx_queue.as_u16() < numa_host.nic.tx_queues);
            assert!(pin.block_sq_id.as_u16() < numa_host.block.queue_depth.as_u16());
            seen_colocated_numa += 1;

            // --- 5. Pure-Rust 64 B NVMe SQE & 16 B CQE Doorbell Batching ---
            let mut nvme_batch = must_ok(
                NvmeSqBatch::<8>::try_new(
                    QueueId(pin.block_sq_id.as_u16()),
                    NvmeNsId::PRIMARY,
                    &cx7.block,
                ),
                "valid NVMe SQ batch",
            );
            let cmd_n = 1 + rng.next_usize(8);
            let mut cids = [NvmeCid(0); 8];
            {
                let mut w = nvme_batch.writer();
                let mut j = 0usize;
                while j < cmd_n {
                    let lba = Lba(rng.next_u64() & 0x0000_FFFF_FFFF_FFFF);
                    let prp1 = DmaAddr(0x0001_0000_0000 + u64::from(rng.next_u32(1024)) * 4096);
                    let prp2 = DmaAddr(0x0002_0000_0000 + u64::from(rng.next_u32(1024)) * 4096);
                    let cid = match rng.next_u32(4) {
                        0 => must_ok(
                            w.push_read(NvmeReadArgs { lba, block_count: 1, prp1, .. }),
                            "nvme read",
                        ),
                        1 => {
                            let fua = if (rng.next_u64() & 1) == 0 {
                                FuaMode::ForceUnitAccess
                            } else {
                                FuaMode::VolatileCache
                            };
                            let block_count = 1 + rng.next_u32(4);
                            must_ok(
                                w.push_write(NvmeWriteArgs { lba, block_count, prp1, prp2, fua }),
                                "nvme write",
                            )
                        }
                        2 => must_ok(w.push_flush(), "nvme flush"),
                        _ => must_ok(
                            w.push_trim(prp1, 1 + Cast::<u32, u8>::truncate(rng.next_u32(8))),
                            "nvme trim",
                        ),
                    };
                    cids[j] = cid;
                    j += 1;
                }
                assert!(w.pushed() == cmd_n);
            }
            let nvme_db = must_ok(nvme_batch.seal_doorbell(), "seal NVMe doorbell");
            assert!(nvme_db.mmio_doorbell_writes == 1);
            assert!(usize::from(nvme_db.sqe_count) == cmd_n);
            let phase = if (seed & 1) == 0 { PhaseTag::One } else { PhaseTag::Zero };
            let mut j = 0usize;
            while j < cmd_n {
                let sqe = nvme_batch.as_slice()[j];
                let wire = sqe.to_le_bytes();
                let decoded = NvmeSqe::from_le_bytes(&wire);
                assert!(decoded == sqe, "64-byte NVMe SQE wire round-trip mismatch");
                assert!(decoded.cid == cids[j].as_u16());
                let cqe = NvmeCqe::new(
                    cids[j],
                    nvme_batch.sq_id(),
                    nvme_db.new_sq_tail,
                    phase,
                    0,
                    0,
                    0,
                );
                let cqe_wire = cqe.to_le_bytes();
                assert!(NvmeCqe::from_le_bytes(&cqe_wire) == cqe);
                assert!(cqe.verify(phase) == Ok(0));
                j += 1;
            }
            nvme_batch.clear();
            seen_nvme_doorbells += 1;

            seed += 1;
        }

        // Coverage assertions proving every single hardware branch actually executed across 256 seeds.
        assert!(seen_inline_send > 0);
        assert!(seen_dma_send > 0);
        assert!(seen_rdma_write > 0);
        assert!(seen_rdma_read > 0);
        assert!(seen_gpudirect_on > 0);
        assert!(seen_gpudirect_off > 0);
        assert!(seen_bypass_rejected == 256);
        assert!(seen_af_xdp == 256);
        assert!(seen_atomic_ok > 0);
        assert!(seen_atomic_rejected > 0);
        assert!(seen_colocated_numa == 256);
        assert!(seen_nvme_doorbells == 256);
    }

    #[test]
    fn nvme_sqe_64b_and_cqe_16b_wire_layout_and_batch_roundtrip() {
        assert!(size_of::<NvmeSqe>() == 64);
        assert!(size_of::<NvmeCqe>() == 16);

        let caps = MachineCaps::linux_128c_connectx7_nvme_mi300x().block;
        let mut batch = must_ok(
            NvmeSqBatch::<2>::try_new(QueueId(3), NvmeNsId::PRIMARY, &caps),
            "valid NVMe batch",
        );

        let lba = Lba(0x0000_0123_4567_89AB);
        let prp1 = DmaAddr(0x0000_0004_0000_1000);
        let prp2 = DmaAddr(0x0000_0004_0000_2000);

        let (cid_w, cid_f) = {
            let mut w = batch.writer();
            // Multi-page write (2 x 4 KiB = 8 KiB) without prp2 MUST fail loudly.
            assert!(
                w.push_write(NvmeWriteArgs {
                    lba,
                    block_count: 2,
                    prp1,
                    fua: FuaMode::ForceUnitAccess,
                    ..
                }) == Err(HwError::MissingPrp2 { transfer_bytes: 8192 })
            );
            let cid_w = must_ok(
                w.push_write(NvmeWriteArgs {
                    lba,
                    block_count: 2,
                    prp1,
                    prp2,
                    fua: FuaMode::ForceUnitAccess,
                }),
                "write with FUA + prp2",
            );
            let cid_f = must_ok(w.push_flush(), "flush");
            // Capacity 2 reached -> BatchFull.
            assert!(w.push_flush() == Err(HwError::BatchFull { capacity: 2 }));
            (cid_w, cid_f)
        };

        let db = must_ok(batch.seal_doorbell(), "seal");
        assert!(db.sqe_count == 2);
        assert!(db.write_count == 1);
        assert!(db.fua_write_count == 1);
        assert!(db.flush_count == 1);
        assert!(db.mmio_doorbell_writes == 1);
        assert!(db.new_sq_tail == 2);

        // Verify exact NVMe 2.0 byte offsets in 64-byte LE encoding.
        let sqe0 = batch.as_slice()[0];
        assert!(sqe0.parsed_opcode() == Some(NvmeOpcode::Write));
        assert!(sqe0.lba() == lba);
        assert!(sqe0.nlb() == 1);
        assert!(sqe0.block_count() == 2);
        assert!(sqe0.is_fua());
        let raw0 = sqe0.to_le_bytes();
        assert!(raw0[0] == 0x01); // Write opcode
        assert!(u16::from_le_bytes([raw0[2], raw0[3]]) == cid_w.as_u16());
        assert!(u32::from_le_bytes([raw0[4], raw0[5], raw0[6], raw0[7]]) == 1); // NSID = 1
        assert!(u64::from_le_bytes([
            raw0[24], raw0[25], raw0[26], raw0[27], raw0[28], raw0[29], raw0[30], raw0[31]
        ]) == prp1.as_u64());
        assert!(u64::from_le_bytes([
            raw0[32], raw0[33], raw0[34], raw0[35], raw0[36], raw0[37], raw0[38], raw0[39]
        ]) == prp2.as_u64());
        assert!(u32::from_le_bytes([raw0[40], raw0[41], raw0[42], raw0[43]]) == 0x4567_89AB);
        assert!(u32::from_le_bytes([raw0[44], raw0[45], raw0[46], raw0[47]]) == 0x0000_0123);
        assert!(
            u32::from_le_bytes([raw0[48], raw0[49], raw0[50], raw0[51]]) == (1u32 | NVME_RW_FUA)
        );
        assert!(NvmeSqe::from_le_bytes(&raw0) == sqe0);

        // Verify 16-byte CQE wire layout, phase mismatch, and controller error detection.
        let cqe_ok = NvmeCqe::new(cid_f, QueueId(3), 2, PhaseTag::One, 0, 0, 0xCAFE);
        let cqe_bytes = cqe_ok.to_le_bytes();
        assert!(NvmeCqe::from_le_bytes(&cqe_bytes) == cqe_ok);
        assert!(cqe_ok.verify(PhaseTag::One) == Ok(0xCAFE));
        assert!(
            cqe_ok.verify(PhaseTag::Zero)
                == Err(HwError::CqePhaseMismatch {
                    expected: PhaseTag::Zero,
                    observed: PhaseTag::One,
                    cid: cid_f,
                })
        );
        let cqe_err = NvmeCqe::new(cid_w, QueueId(3), 1, PhaseTag::One, 0x02, 0x81, 0);
        assert!(
            cqe_err.verify(PhaseTag::One)
                == Err(HwError::NvmeCompletionError {
                    cid: cid_w,
                    status_code_type: 0x02,
                    status_code: 0x81,
                })
        );

        // Device lacking FUA or TRIM refuses loudly (Rule 3).
        let no_fua_caps = BlockHwCaps { fua: false, discard_trim: false, ..caps };
        let mut strict_batch = must_ok(
            NvmeSqBatch::<4>::try_new(QueueId(0), NvmeNsId::PRIMARY, &no_fua_caps),
            "valid batch",
        );
        {
            let mut w = strict_batch.writer();
            assert!(
                w.push_write(NvmeWriteArgs {
                    lba: Lba(0),
                    block_count: 1,
                    prp1,
                    fua: FuaMode::ForceUnitAccess,
                    ..
                }) == Err(HwError::FuaUnsupported { kind: BlockHwKind::NvmePassthrough })
            );
            assert!(
                w.push_trim(prp1, 1)
                    == Err(HwError::TrimUnsupported {
                        kind: BlockHwKind::NvmePassthrough,
                        range_count: 1,
                    })
            );
        }
        assert!(strict_batch.seal_doorbell() == Err(HwError::EmptyBatch));
    }

    #[test]
    fn canonical_machine_profiles_and_cpu_simd_sfi_checks() {
        let m4 = MachineCaps::apple_silicon_m4_max();
        assert!(m4.cpu.arch == CpuArch::Aarch64);
        assert!(m4.cpu.cache_line_bytes == 128);
        assert!(m4.cpu.best_simd() == SimdTier::Neon);
        assert!(m4.cpu.sme_amx);
        assert!(m4.cpu.supports_strict_sfi());
        assert!(m4.gpu.supports_zero_copy_tenant_slice());
        assert!(matches!(
            m4.plan_net_datapath(NetWorkload::ActorRpc, BypassPolicy::AllowKernelSocket),
            Ok(NetDatapath::KernelCoalesced { tcp_nodelay: true, .. })
        ));
        assert!(matches!(
            m4.plan_block_datapath(BlockWorkload::CowSuperblockCommit),
            BlockDatapath::DirectOsIo { untorn_atomic_4k: true, .. }
        ));

        let cx7 = MachineCaps::linux_128c_connectx7_nvme_mi300x();
        assert!(cx7.cpu.best_simd() == SimdTier::Avx512);
        assert!(!cx7.cpu.supports_strict_sfi());
        assert!(cx7.gpu.supports_gpudirect_with(&cx7.nic));
        assert!(matches!(
            cx7.plan_net_datapath(NetWorkload::GpuCollective, BypassPolicy::RequireKernelBypass),
            Ok(NetDatapath::RdmaVerbs { gpudirect: true, inline_max: 512, .. })
        ));
        assert!(matches!(
            cx7.plan_block_datapath(BlockWorkload::CowSuperblockCommit),
            BlockDatapath::NvmeUringCmdPassthrough { iopoll: true, untorn_atomic_4k: true, .. }
        ));

        let g4 = MachineCaps::aws_graviton4_ena();
        assert!(g4.cpu.best_simd() == SimdTier::Sve2);
        assert!(g4.cpu.supports_strict_sfi());
        assert!(!g4.gpu.is_present());
        assert!(matches!(
            g4.plan_net_datapath(NetWorkload::PacketDatagram, BypassPolicy::AllowKernelSocket),
            Ok(NetDatapath::IoUringZeroCopy { send_zc: true, udp_gso: true, .. })
        ));
        assert!(matches!(
            g4.plan_block_datapath(BlockWorkload::RandomPageIops),
            BlockDatapath::IoUringDirectIoPoll { untorn_atomic_4k: true, .. }
        ));
        assert!(matches!(
            g4.plan_block_datapath(BlockWorkload::SequentialStream),
            BlockDatapath::IoUringDirect { untorn_atomic_4k: true, .. }
        ));

        let win = MachineCaps::windows_x64_rio_nvme();
        assert!(win.cpu.best_simd() == SimdTier::Avx2);
        assert!(matches!(
            win.plan_net_datapath(NetWorkload::BulkTransfer, BypassPolicy::AllowKernelSocket),
            Ok(NetDatapath::WindowsRio { .. })
        ));

        // Zero-alloc `Show` rendering via `FixedString` (zero `core::fmt`).
        let mut buf = FixedString::<128>::new();
        let err = HwError::KernelBypassUnavailable { nic: NicKind::GenericKernel };
        err.show(&mut buf);
        assert!(!buf.as_str().is_empty());
        assert!(buf.as_str() == "kernel bypass required but unavailable on NIC GenericKernel");
    }

    /// Planted-bug control (Rule 43 / Rule 53): proves the RDMA batch oracle catches
    /// unamortized signaling (`EveryWqe` passed where `LastInBatch` is required) and
    /// mismatched doorbell MMIO counts.
    #[test]
    fn the_oracle_catches_rdma_double_signal_and_mmio_split() {
        let cx7 = MachineCaps::linux_128c_connectx7_nvme_mi300x();
        let mr = must_ok(
            MrRegion::try_new(MrRegionSpec {
                base_addr: DmaAddr(0x0000_6000_0000_0000),
                byte_len: 1024 * 1024,
                lkey: MrKey(7),
                rkey: MrKey(9),
                ..
            }),
            "valid MR",
        );
        let mut batch = must_ok(RdmaSqBatch::<4>::try_new(QpNum(1), &cx7.nic), "RDMA batch");
        {
            let mut w = batch.writer();
            must_ok(
                w.push_send_auto(&mr, RdmaSendArgs { wr_id: WrId(1), local_offset: 0, byte_len: 64 }),
                "wqe 1",
            );
            must_ok(
                w.push_send_auto(&mr, RdmaSendArgs { wr_id: WrId(2), local_offset: 64, byte_len: 1024 }),
                "wqe 2",
            );
        }
        // Planted bug 1: signal every WQE instead of amortizing to LastInBatch.
        let bad_db = must_ok(batch.seal_doorbell(SignaledMode::EveryWqe), "seal");
        assert!(check_rdma_batch_oracle(&batch, &bad_db, SignaledMode::LastInBatch).is_err());

        // Valid amortized doorbell passes the oracle.
        let mut ok_db = must_ok(batch.seal_doorbell(SignaledMode::LastInBatch), "seal");
        assert!(check_rdma_batch_oracle(&batch, &ok_db, SignaledMode::LastInBatch).is_ok());

        // Planted bug 2: two MMIO doorbell writes instead of one.
        ok_db.mmio_doorbell_writes = 2;
        assert!(check_rdma_batch_oracle(&batch, &ok_db, SignaledMode::LastInBatch).is_err());
    }
}
