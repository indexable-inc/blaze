//! Compiler bridge packing a verified `.do` coroutine frame directly onto `TenantMemorySlice`
//! and deriving a canonical [`TenantCapabilityManifest`] directly from `fn main() using ...`.
//!
//! # Contiguous Opposite-End `TenantMemorySlice` Layout
//!
//! Matches `blaze-server`'s `TenantMemorySlice` header and register ABI bit-for-bit:
//!
//! ```text
//! [0 .. header_len)             SliceHeader (144 B, magic "BLZSLICE", version 2, 16 B aligned)
//! [state_offset .. state_end)   Hoisted `.do` coroutine frame (locals + SuspendPointId tag)
//! [heap_base .. heap_cursor)    Persistent 32-bit `RelPtr` tenant heap growing UP (16 B aligned)
//! [heap_cursor .. scratch_top)  Free unallocated middle gap (0 bytes transferred on migration)
//! [scratch_top .. slice_cap)    Per-turn scratch bump arena growing DOWN (O(1) reset)
//! ```
//!
//! - Pinned AArch64 base register `x26` holds `&slice[0]` (`2^k`-aligned, `slice_cap >= 4096`).
//! - Pinned AArch64 mask register `x25` holds `slice_mask = slice_cap - 1` for branchless
//!   Spectre-v1 offset clamping (`and rm, rn, x25`).
//! - Takes a Rule-74 [`DurableFrameProof`] by reference so unverified or pinned frames cannot
//!   be packed into a relocatable slice.
//!
//! # Zero-TOML Capability Manifest Derivation
//!
//! [`extract_manifest_from_using`] derives [`TenantCapabilityManifest`] directly from the entry
//! point's `fn main() using ...` capability list, loudly refusing duplicate capabilities,
//! port `0` on `TcpListen`, zero-sized `BlockVolume`, or forbidden ambient capabilities
//! (`Fs`, `RawThreads`, `RawClock`).

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::alloc::Allocator;
use core::convert::Infallible;

use blaze_ids::{
    ContentId, Domain,
    key::{Field as KeyField, KeyWriter},
};
use blaze_own::FixedVec;

use crate::{
    Ty,
    coroutine::{Saved, StateLayout},
    coroutine_machine::DurableFrameProof,
    tenant_cert::{SpectrePolicy, TenantCert},
};

/// Magic prefix of a `TenantMemorySlice` header (`"BLZSLICE"`), matching `blaze-server`.
pub const SLICE_MAGIC: [u8; 8] = *b"BLZSLICE";
/// Wire format version of `TenantMemorySlice` (`2`), matching `blaze-server`.
pub const SLICE_VERSION: u32 = 2;
/// Fixed header byte length of `TenantMemorySlice` (`144` bytes, 16-byte aligned), matching `blaze-server`.
pub const SLICE_HEADER_LEN: u32 = 144;
/// Minimum 4 KiB page size and alignment for `io_uring` `O_DIRECT` + `IORING_OP_WRITE_FIXED`.
pub const SLICE_PAGE_ALIGN: u32 = 4096;
/// Alignment of `heap_base` where the persistent 32-bit `RelPtr` heap starts growing UP.
pub const SLICE_HEAP_ALIGN: u32 = 16;
/// Default minimum byte headroom required between `heap_base` and `scratch_top` so a slice can
/// host both persistent heap allocations and per-turn scratch frames.
pub const MIN_HEAP_AND_SCRATCH_HEADROOM: u32 = 256;

/// Pinned AArch64 register carrying slice byte length (`x24`).
pub const PINNED_SLICE_LEN_REG: u8 = 24;
/// Pinned AArch64 register carrying power-of-two slice mask `slice_cap - 1` (`x25`).
pub const PINNED_SLICE_MASK_REG: u8 = 25;
/// Pinned AArch64 register carrying `2^k`-aligned `&slice[0]` base pointer (`x26`).
pub const PINNED_SLICE_BASE_REG: u8 = 26;
/// Pinned AArch64 register carrying the signed 64-bit tenant fuel counter (`x27`).
pub const PINNED_FUEL_REG: u8 = 27;

/// Schema version of [`TenantCapabilityManifest`].
pub const MANIFEST_VERSION: u32 = 1;

/// Bitmask flags inside [`TenantCapabilityManifest::capability_mask`].
pub const CAP_ALLOC: u32 = 1 << 0;
pub const CAP_ACTORS: u32 = 1 << 1;
pub const CAP_TCP_LISTEN: u32 = 1 << 2;
pub const CAP_TCP: u32 = 1 << 3;
pub const CAP_HTTP: u32 = 1 << 4;
pub const CAP_KV: u32 = 1 << 5;
pub const CAP_BLOCK_VOLUME: u32 = 1 << 6;
pub const CAP_GPU: u32 = 1 << 7;
pub const CAP_GPU_RAY_TRACING: u32 = 1 << 8;
/// Typed actor inbox capability (`using inbox: Inbox<M>`).
pub const CAP_INBOX: u32 = 1 << 9;
/// Deterministic virtual/coarse host timer capability (`using timer: Timer`).
pub const CAP_TIMER: u32 = 1 << 10;
/// Passive non-cancelling multi-input wait-set capability (`using wait: WaitSet`).
pub const CAP_WAIT_SET: u32 = 1 << 11;

/// Tool attribute name marking a structured zero-disconnect hot-reload loop safepoint.
pub const HOT_LOOP_ATTR_NAME: &str = "blaze::hot_loop";
/// Short (unqualified) attribute name for `#[blaze::hot_loop]` after the `blaze::` tool prefix.
pub const HOT_LOOP_ATTR_SHORT: &str = "hot_loop";
/// Maximum UTF-8 byte length of a persistent state field name in [`StateFieldDesc`].
pub const MAX_FIELD_NAME_LEN: usize = 64;
/// Bounded maximum number of persistent fields in one [`HotSafepointRecord`] (rule 18).
pub const MAX_SAFEPOINT_FIELDS: usize = 64;
/// Bounded maximum number of hot-reload safepoints in one [`HotSafepointTable`] (rule 18).
pub const MAX_HOT_SAFEPOINTS: usize = 32;
/// Schema version of [`HotSafepointTable`].
pub const SAFEPOINT_TABLE_VERSION: u32 = 1;
/// Schema version of [`HotSafepointRecord`]'s persistent state hash.
pub const SAFEPOINT_SCHEMA_VERSION: u32 = 1;

static SLICE_FRAME_LAYOUT_DOMAIN: Domain = Domain::new("blaze serverless slice frame layout v1");
static ENTRY_SYMBOL_DOMAIN: Domain = Domain::new("blaze serverless entry symbol v1");
static CAPABILITY_MANIFEST_DOMAIN: Domain = Domain::new("blaze serverless capability manifest v1");
static INBOX_MSG_TYPE_DOMAIN: Domain = Domain::new("blaze serverless inbox msg type v1");
static HOT_SAFEPOINT_SCHEMA_DOMAIN: Domain = Domain::new("blaze serverless hot safepoint schema v1");
static HOT_SAFEPOINT_ID_DOMAIN: Domain = Domain::new("blaze serverless hot safepoint id v1");
static HOT_SAFEPOINT_TABLE_DOMAIN: Domain = Domain::new("blaze serverless hot safepoint table v1");

/// Returns `true` iff `attr_name` names the `#[blaze::hot_loop]` safepoint attribute.
#[inline]
pub fn is_hot_loop_attr(attr_name: &str) -> bool {
    attr_name == HOT_LOOP_ATTR_NAME || attr_name == HOT_LOOP_ATTR_SHORT
}

/// Rounds `value` up to the next multiple of `align` (which must be a non-zero power of two),
/// returning `None` on `u32` overflow or non-power-of-two `align`.
#[inline]
pub const fn align_up_u32(value: u32, align: u32) -> Option<u32> {
    if !align.is_power_of_two() {
        return None;
    }
    let mask = align - 1;
    match value.checked_add(mask) {
        Some(added) => Some(added & !mask),
        None => None,
    }
}

/// Typed refusal returned by [`SliceFrameLayout::pack`] and
/// [`SliceFrameLayout::pack_with_min_headroom`] (rule 3 `no-fallback`, rule 19 `errors-name-the-thing`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum SliceLayoutError {
    /// Requested `slice_cap` is not a power of two (required for `x25 = slice_cap - 1` masking).
    NotPowerOfTwo { slice_cap: u32 },
    /// Requested `slice_cap` is smaller than one 4 KiB page (`SLICE_PAGE_ALIGN = 4096`).
    BelowPageSize { slice_cap: u32, min_page_size: u32 },
    /// Supplied [`DurableFrameProof`] does not match the supplied [`StateLayout`] (rule 74).
    ProofLayoutMismatch { proof_digest: ContentId, layout_digest: ContentId },
    /// Coroutine state log2 alignment exceeds what a 32-bit slice offset or `slice_cap` can represent.
    InvalidStateAlignment { align_log2: u8, slice_cap: u32 },
    /// Header + aligned coroutine state exceeds `slice_cap` (or overflows `u32`).
    StateExceedsSliceCapacity { state_offset: u32, state_size: u32, slice_cap: u32 },
    /// State fits inside `slice_cap`, but leaves fewer than `required` bytes between `heap_base`
    /// and `scratch_top` for persistent heap and per-turn scratch.
    InsufficientHeadroomForHeapAndScratch {
        heap_base: u32,
        scratch_top: u32,
        available: u32,
        required: u32,
    },
}

/// Exact byte layout packing a verified `.do` coroutine frame directly into a contiguous
/// opposite-end `TenantMemorySlice` (0 stored allocators, `Copy`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct SliceFrameLayout {
    /// Header start offset inside the slice (always `0`).
    pub header_offset: u32,
    /// Header length in bytes (`SLICE_HEADER_LEN = 144`, matching `blaze-server`).
    pub header_len: u32,
    /// Aligned byte offset of the hoisted `.do` coroutine state frame from `x26` (`&slice[0]`).
    pub state_offset: u32,
    /// Total byte size of the hoisted `.do` coroutine state frame (`StateLayout::size`).
    pub state_size: u32,
    /// Log2 alignment of the coroutine state frame (`StateLayout::align`).
    pub state_align_log2: u8,
    /// Exact byte offset of the coroutine state tag from `x26` (`state_offset + layout.tag_offset`).
    pub tag_slice_offset: u32,
    /// LIR scalar type of the coroutine state tag (`i8`, `i16`, or `i32`).
    pub tag_ty: Ty,
    /// Number of verified suspend points in the frame.
    pub suspend_points: u32,
    /// 16-byte aligned offset where the persistent 32-bit `RelPtr` heap begins growing UP.
    pub heap_base: u32,
    /// Offset where per-turn scratch begins growing DOWN (equals `slice_cap`).
    pub scratch_top: u32,
    /// Total power-of-two slice capacity (`2^k >= 4096`).
    pub slice_cap: u32,
    /// Exact power-of-two bitmask (`slice_cap - 1`) loaded into pinned AArch64 register `x25`.
    pub slice_mask: u32,
    /// Deterministic BLAKE3 digest covering header version, slice offsets/alignment,
    /// suspend point IDs, and every spilled field's offset, size, alignment, and LIR type (rule 21).
    pub frame_layout_digest: ContentId,
}

impl SliceFrameLayout {
    /// Packs a Rule-74 verified `.do` coroutine [`StateLayout`] into a `slice_cap`-byte
    /// `TenantMemorySlice`, enforcing power-of-two `>= 4096` capacity and at least
    /// [`MIN_HEAP_AND_SCRATCH_HEADROOM`] bytes of heap/scratch headroom.
    pub fn pack<A: Allocator>(
        proof: &DurableFrameProof,
        layout: &StateLayout<A>,
        slice_cap: u32,
    ) -> Result<Self, SliceLayoutError> {
        Self::pack_with_min_headroom(proof, layout, slice_cap, MIN_HEAP_AND_SCRATCH_HEADROOM)
    }

    /// [`Self::pack`] with an explicit minimum free headroom requirement between `heap_base` and
    /// `scratch_top`.
    pub fn pack_with_min_headroom<A: Allocator>(
        proof: &DurableFrameProof,
        layout: &StateLayout<A>,
        slice_cap: u32,
        min_headroom: u32,
    ) -> Result<Self, SliceLayoutError> {
        if !slice_cap.is_power_of_two() {
            return Err(SliceLayoutError::NotPowerOfTwo { slice_cap });
        }
        if slice_cap < SLICE_PAGE_ALIGN {
            return Err(SliceLayoutError::BelowPageSize {
                slice_cap,
                min_page_size: SLICE_PAGE_ALIGN,
            });
        }

        let layout_digest = layout.layout_digest();
        let Ok(points_len) = usize::try_from(layout.points) else {
            return Err(SliceLayoutError::ProofLayoutMismatch {
                proof_digest: proof.layout_digest(),
                layout_digest,
            });
        };
        if proof.layout_digest() != layout_digest
            || proof.state_bytes() != layout.size
            || proof.points() != layout.points
            || layout.suspend_point_ids.len() < points_len
        {
            return Err(SliceLayoutError::ProofLayoutMismatch {
                proof_digest: proof.layout_digest(),
                layout_digest,
            });
        }

        let Some(state_align_bytes) = 1u32.checked_shl(u32::from(layout.align)) else {
            return Err(SliceLayoutError::InvalidStateAlignment {
                align_log2: layout.align,
                slice_cap,
            });
        };
        if state_align_bytes > slice_cap {
            return Err(SliceLayoutError::InvalidStateAlignment {
                align_log2: layout.align,
                slice_cap,
            });
        }

        let Some(state_offset) = align_up_u32(SLICE_HEADER_LEN, state_align_bytes) else {
            return Err(SliceLayoutError::StateExceedsSliceCapacity {
                state_offset: SLICE_HEADER_LEN,
                state_size: layout.size,
                slice_cap,
            });
        };
        let Some(state_end) = state_offset.checked_add(layout.size) else {
            return Err(SliceLayoutError::StateExceedsSliceCapacity {
                state_offset,
                state_size: layout.size,
                slice_cap,
            });
        };
        if state_end > slice_cap {
            return Err(SliceLayoutError::StateExceedsSliceCapacity {
                state_offset,
                state_size: layout.size,
                slice_cap,
            });
        }
        let Some(heap_base) = align_up_u32(state_end, SLICE_HEAP_ALIGN) else {
            return Err(SliceLayoutError::StateExceedsSliceCapacity {
                state_offset,
                state_size: layout.size,
                slice_cap,
            });
        };
        if heap_base > slice_cap {
            return Err(SliceLayoutError::StateExceedsSliceCapacity {
                state_offset,
                state_size: layout.size,
                slice_cap,
            });
        }

        let scratch_top = slice_cap;
        let available = scratch_top - heap_base;
        if available < min_headroom {
            return Err(SliceLayoutError::InsufficientHeadroomForHeapAndScratch {
                heap_base,
                scratch_top,
                available,
                required: min_headroom,
            });
        }

        let Some(tag_slice_offset) = state_offset.checked_add(layout.tag_offset) else {
            return Err(SliceLayoutError::StateExceedsSliceCapacity {
                state_offset,
                state_size: layout.size,
                slice_cap,
            });
        };
        if tag_slice_offset > state_end {
            return Err(SliceLayoutError::StateExceedsSliceCapacity {
                state_offset,
                state_size: layout.size,
                slice_cap,
            });
        }

        let slice_mask = slice_cap - 1;
        let frame_layout_digest = compute_frame_layout_digest(
            state_offset,
            tag_slice_offset,
            heap_base,
            scratch_top,
            slice_cap,
            slice_mask,
            layout,
        );

        Ok(Self {
            header_offset: 0,
            header_len: SLICE_HEADER_LEN,
            state_offset,
            state_size: layout.size,
            state_align_log2: layout.align,
            tag_slice_offset,
            tag_ty: layout.tag_ty,
            suspend_points: layout.points,
            heap_base,
            scratch_top,
            slice_cap,
            slice_mask,
            frame_layout_digest,
        })
    }

    /// Alignment in bytes of the hoisted `.do` coroutine frame (`1 << state_align_log2`).
    #[inline]
    pub const fn state_align_bytes(&self) -> u32 {
        1u32 << self.state_align_log2
    }

    /// Exclusive byte offset where the hoisted `.do` coroutine state ends (`state_offset + state_size`).
    #[inline]
    pub const fn state_end(&self) -> u32 {
        self.state_offset + self.state_size
    }

    /// Initial free gap in bytes available for persistent heap + per-turn scratch (`scratch_top - heap_base`).
    #[inline]
    pub const fn initial_headroom(&self) -> u32 {
        self.scratch_top - self.heap_base
    }

    /// Translates a coroutine-state-relative field offset into its exact byte offset from `x26`,
    /// returning `None` if `field_state_offset` falls past `state_size`.
    #[inline]
    pub const fn field_slice_offset(&self, field_state_offset: u32) -> Option<u32> {
        if field_state_offset > self.state_size {
            return None;
        }
        self.state_offset.checked_add(field_state_offset)
    }

    /// Returns `true` iff this slice frame layout agrees with `cert`'s state size and suspend-point count.
    #[inline]
    pub const fn matches_cert(&self, cert: &TenantCert) -> bool {
        self.state_size == cert.state_bytes
            && self.state_size <= cert.max_state_bytes
            && self.suspend_points == cert.suspend_points
    }
}

/// Computes the canonical Rule-21 BLAKE3 digest over slice header metadata, exact slice offsets,
/// stamped suspend point IDs, and every spilled field's offset, size, alignment, and LIR type.
fn compute_frame_layout_digest<A: Allocator>(
    state_offset: u32,
    tag_slice_offset: u32,
    heap_base: u32,
    scratch_top: u32,
    slice_cap: u32,
    slice_mask: u32,
    layout: &StateLayout<A>,
) -> ContentId {
    let mut w = KeyWriter::new(&SLICE_FRAME_LAYOUT_DOMAIN);
    w.field(KeyField::new(0), SLICE_MAGIC.as_slice())
        .field(KeyField::new(1), &SLICE_VERSION)
        .field(KeyField::new(2), &SLICE_HEADER_LEN)
        .field(KeyField::new(3), &slice_cap)
        .field(KeyField::new(4), &slice_mask)
        .field(KeyField::new(5), &state_offset)
        .field(KeyField::new(6), &layout.size)
        .field(KeyField::new(7), &layout.align)
        .field(KeyField::new(8), &layout.tag_offset)
        .field(KeyField::new(9), &tag_slice_offset)
        .field(KeyField::new(10), &layout.tag_ty.0)
        .field(KeyField::new(11), &heap_base)
        .field(KeyField::new(12), &scratch_top)
        .field(KeyField::new(13), &layout.points);

    let sp_ids = if let Ok(points_len) = usize::try_from(layout.points) {
        layout
            .suspend_point_ids
            .get(..points_len)
            .unwrap_or(&layout.suspend_point_ids)
    } else {
        &layout.suspend_point_ids
    };
    let Ok(_) = w.field_with(KeyField::new(14), |pw| -> Result<(), Infallible> {
        pw.seq_with(sp_ids, |pw, sp| {
            pw.part(&sp.0);
            Ok(())
        })?;
        Ok(())
    });
    let Ok(_) = w.field_with(KeyField::new(15), |pw| -> Result<(), Infallible> {
        pw.seq_with(&layout.fields, |pw, field| {
            let kind: u8 = match field.what {
                Saved::Slot(_) => 0,
                Saved::Value(_) => 1,
            };
            pw.part(&(kind, field.offset, field.size, field.align, field.ty.0));
            Ok(())
        })?;
        Ok(())
    });
    w.finish()
}

/// One capability declared in a serverless tenant entry's `fn main() using ...` signature.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum UsingCapDecl {
    /// Explicit arena/slice allocator capability (`using alloc: Alloc<'_>`).
    Alloc,
    /// Typed actor runtime & supervision capability (`using actors: Actors`).
    Actors,
    /// Inbound TCP listener on an explicit non-zero port (`using tcp: TcpListen<25565>`).
    TcpListen { port: u16 },
    /// Outbound TCP client capability (`using tcp: Tcp`).
    Tcp,
    /// Managed HTTP ingress/egress capability (`using http: Http`).
    Http,
    /// Managed transactional KV capability (`using kv: Kv`).
    Kv,
    /// Managed durable block volume with a non-zero maximum block count (`using vol: BlockVolume<N>`).
    BlockVolume { max_blocks: u64 },
    /// Managed GPU compute/render capability (`using gpu: Gpu`).
    Gpu,
    /// Managed GPU hardware ray-tracing capability (`using rt: GpuRayTracing`).
    GpuRayTracing,
    /// Typed actor message inbox (`using inbox: Inbox<M>`), keyed by `M`'s canonical type digest.
    Inbox { msg_type_digest: ContentId },
    /// Deterministic virtual/coarse host timer (`using timer: Timer`; never a raw cycle counter).
    Timer,
    /// Passive non-cancelling multi-input wait-set (`using wait: WaitSet`; replaces destructive `select!`).
    WaitSet,
    /// Forbidden ambient host filesystem capability (`using fs: Fs`) — always refused loudly.
    Fs,
    /// Forbidden ambient OS threads / shared-memory concurrency (`using threads: RawThreads`) — always refused loudly.
    RawThreads,
    /// Forbidden ambient high-resolution wall/cycle clock (`using clock: RawClock`) — always refused loudly.
    RawClock,
}

impl UsingCapDecl {
    /// Builds [`UsingCapDecl::Inbox`] from a canonical message type path (e.g. `"WorldMsg"`).
    ///
    /// Passing an empty string produces a zero digest, which [`extract_manifest_from_using`]
    /// loudly rejects with [`ManifestError::EmptyInboxMessageType`].
    pub fn inbox(msg_type_name: &str) -> Self {
        if msg_type_name.is_empty() {
            return Self::Inbox {
                msg_type_digest: ContentId([0u8; 32]),
            };
        }
        Self::Inbox {
            msg_type_digest: inbox_msg_type_digest(msg_type_name),
        }
    }
}

/// Computes the deterministic BLAKE3 type digest for an `Inbox<M>` message type name.
pub fn inbox_msg_type_digest(msg_type_name: &str) -> ContentId {
    let mut w = KeyWriter::new(&INBOX_MSG_TYPE_DOMAIN);
    w.field(KeyField::new(0), msg_type_name);
    w.finish()
}

/// Canonical kind of an allowed serverless capability, reported on duplicate declarations.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum CapabilityKind {
    Alloc,
    Actors,
    TcpListen,
    Tcp,
    Http,
    Kv,
    BlockVolume,
    Gpu,
    GpuRayTracing,
    Inbox,
    Timer,
    WaitSet,
}

/// Ambient capability forbidden in multi-tenant serverless `fn main() using ...` declarations.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum ForbiddenAmbientCap {
    Fs,
    RawThreads,
    RawClock,
}

/// Typed refusal returned by [`extract_manifest_from_using`] (rule 3 `no-fallback`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum ManifestError {
    /// `entry_symbol` is empty.
    EmptyEntrySymbol,
    /// `entry_symbol` contains whitespace or non-graphic ASCII / non-ASCII bytes.
    InvalidEntrySymbol,
    /// The same capability kind was declared more than once in `fn main() using ...`.
    DuplicateCapability { kind: CapabilityKind },
    /// `TcpListen { port: 0 }` is forbidden — serverless ingress requires an explicit non-zero port.
    InvalidTcpListenPort { port: u16 },
    /// `BlockVolume { max_blocks: 0 }` is forbidden — block storage requires a positive block ceiling.
    ZeroBlockVolumeCapacity,
    /// `Inbox { msg_type_digest }` has an all-zero (missing) message type identity.
    EmptyInboxMessageType,
    /// A forbidden ambient host capability (`Fs`, `RawThreads`, or `RawClock`) was requested.
    ForbiddenAmbientCapability { cap: ForbiddenAmbientCap },
}

/// Canonical serverless capability manifest derived directly from `fn main() using ...`
/// with zero TOML duplication, zero stored allocators, and deterministic BLAKE3 digest.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TenantCapabilityManifest {
    /// Manifest format version (`MANIFEST_VERSION = 1`).
    pub version: u32,
    /// Deterministic BLAKE3 digest of the entry symbol (e.g. `"main"` or `"minecraft::main"`).
    pub entry_symbol_digest: ContentId,
    /// Canonical `CAP_*` capability bitmask ready for binding into `TenantCert`.
    pub capability_mask: u32,
    /// Non-zero TCP listen port when [`CAP_TCP_LISTEN`] is set.
    pub tcp_listen_port: Option<u16>,
    /// Non-zero maximum block count when [`CAP_BLOCK_VOLUME`] is set.
    pub block_volume_max_blocks: Option<u64>,
    /// Canonical BLAKE3 message type digest when [`CAP_INBOX`] (`Inbox<M>`) is set.
    pub inbox_msg_type_digest: Option<ContentId>,
    /// Opt-in 3-tier Spectre hardening policy bound into the manifest.
    pub spectre_policy: SpectrePolicy,
    /// Deterministic BLAKE3 digest covering version, entry symbol, capability bitmask,
    /// parameterized capability bounds, and Spectre policy (rule 21).
    pub manifest_digest: ContentId,
}

impl TenantCapabilityManifest {
    /// Returns `true` iff every bit in `bits` is present in [`Self::capability_mask`].
    #[inline]
    pub const fn has_caps(&self, bits: u32) -> bool {
        (self.capability_mask & bits) == bits
    }

    #[inline]
    pub const fn has_alloc(&self) -> bool {
        self.has_caps(CAP_ALLOC)
    }

    #[inline]
    pub const fn has_actors(&self) -> bool {
        self.has_caps(CAP_ACTORS)
    }

    #[inline]
    pub const fn has_tcp_listen(&self) -> bool {
        self.has_caps(CAP_TCP_LISTEN)
    }

    #[inline]
    pub const fn has_tcp(&self) -> bool {
        self.has_caps(CAP_TCP)
    }

    #[inline]
    pub const fn has_http(&self) -> bool {
        self.has_caps(CAP_HTTP)
    }

    #[inline]
    pub const fn has_kv(&self) -> bool {
        self.has_caps(CAP_KV)
    }

    #[inline]
    pub const fn has_block_volume(&self) -> bool {
        self.has_caps(CAP_BLOCK_VOLUME)
    }

    #[inline]
    pub const fn has_gpu(&self) -> bool {
        self.has_caps(CAP_GPU)
    }

    #[inline]
    pub const fn has_gpu_ray_tracing(&self) -> bool {
        self.has_caps(CAP_GPU_RAY_TRACING)
    }

    #[inline]
    pub const fn has_inbox(&self) -> bool {
        self.has_caps(CAP_INBOX)
    }

    #[inline]
    pub const fn has_timer(&self) -> bool {
        self.has_caps(CAP_TIMER)
    }

    #[inline]
    pub const fn has_wait_set(&self) -> bool {
        self.has_caps(CAP_WAIT_SET)
    }

    /// Number of distinct declared capabilities in this manifest.
    #[inline]
    pub const fn capability_count(&self) -> u32 {
        self.capability_mask.count_ones()
    }

    /// Returns `true` iff this manifest's Spectre policy agrees with `cert.spectre_policy`.
    #[inline]
    pub const fn matches_cert_spectre(&self, cert: &TenantCert) -> bool {
        matches!(
            (self.spectre_policy, cert.spectre_policy),
            (SpectrePolicy::Off, SpectrePolicy::Off)
                | (SpectrePolicy::Slh, SpectrePolicy::Slh)
                | (SpectrePolicy::Strict, SpectrePolicy::Strict)
        )
    }
}

/// Derives a canonical [`TenantCapabilityManifest`] directly from `fn main() using ...`
/// capability declarations (zero TOML duplication).
///
/// The resulting manifest and [`TenantCapabilityManifest::manifest_digest`] are independent of
/// declaration order in `decls`, while loudly refusing duplicate capabilities, `TcpListen { port: 0 }`,
/// `BlockVolume { max_blocks: 0 }`, empty `Inbox` message types, invalid entry symbols, or forbidden
/// ambient capabilities (`Fs`, `RawThreads`, `RawClock`).
pub fn extract_manifest_from_using(
    entry_symbol: &str,
    decls: &[UsingCapDecl],
    spectre: SpectrePolicy,
) -> Result<TenantCapabilityManifest, ManifestError> {
    if entry_symbol.is_empty() {
        return Err(ManifestError::EmptyEntrySymbol);
    }
    if !entry_symbol.bytes().all(|b| b.is_ascii_graphic()) {
        return Err(ManifestError::InvalidEntrySymbol);
    }

    let mut capability_mask: u32 = 0;
    let mut tcp_listen_port: Option<u16> = None;
    let mut block_volume_max_blocks: Option<u64> = None;
    let mut inbox_msg_type_digest: Option<ContentId> = None;

    for &decl in decls {
        let (bit, kind) = match decl {
            UsingCapDecl::Alloc => (CAP_ALLOC, CapabilityKind::Alloc),
            UsingCapDecl::Actors => (CAP_ACTORS, CapabilityKind::Actors),
            UsingCapDecl::TcpListen { port } => {
                if port == 0 {
                    return Err(ManifestError::InvalidTcpListenPort { port });
                }
                if (capability_mask & CAP_TCP_LISTEN) != 0 {
                    return Err(ManifestError::DuplicateCapability {
                        kind: CapabilityKind::TcpListen,
                    });
                }
                tcp_listen_port = Some(port);
                (CAP_TCP_LISTEN, CapabilityKind::TcpListen)
            }
            UsingCapDecl::Tcp => (CAP_TCP, CapabilityKind::Tcp),
            UsingCapDecl::Http => (CAP_HTTP, CapabilityKind::Http),
            UsingCapDecl::Kv => (CAP_KV, CapabilityKind::Kv),
            UsingCapDecl::BlockVolume { max_blocks } => {
                if max_blocks == 0 {
                    return Err(ManifestError::ZeroBlockVolumeCapacity);
                }
                if (capability_mask & CAP_BLOCK_VOLUME) != 0 {
                    return Err(ManifestError::DuplicateCapability {
                        kind: CapabilityKind::BlockVolume,
                    });
                }
                block_volume_max_blocks = Some(max_blocks);
                (CAP_BLOCK_VOLUME, CapabilityKind::BlockVolume)
            }
            UsingCapDecl::Gpu => (CAP_GPU, CapabilityKind::Gpu),
            UsingCapDecl::GpuRayTracing => (CAP_GPU_RAY_TRACING, CapabilityKind::GpuRayTracing),
            UsingCapDecl::Inbox { msg_type_digest } => {
                if msg_type_digest == ContentId([0u8; 32]) {
                    return Err(ManifestError::EmptyInboxMessageType);
                }
                if (capability_mask & CAP_INBOX) != 0 {
                    return Err(ManifestError::DuplicateCapability {
                        kind: CapabilityKind::Inbox,
                    });
                }
                inbox_msg_type_digest = Some(msg_type_digest);
                (CAP_INBOX, CapabilityKind::Inbox)
            }
            UsingCapDecl::Timer => (CAP_TIMER, CapabilityKind::Timer),
            UsingCapDecl::WaitSet => (CAP_WAIT_SET, CapabilityKind::WaitSet),
            UsingCapDecl::Fs => {
                return Err(ManifestError::ForbiddenAmbientCapability {
                    cap: ForbiddenAmbientCap::Fs,
                });
            }
            UsingCapDecl::RawThreads => {
                return Err(ManifestError::ForbiddenAmbientCapability {
                    cap: ForbiddenAmbientCap::RawThreads,
                });
            }
            UsingCapDecl::RawClock => {
                return Err(ManifestError::ForbiddenAmbientCapability {
                    cap: ForbiddenAmbientCap::RawClock,
                });
            }
        };

        if (capability_mask & bit) != 0 {
            return Err(ManifestError::DuplicateCapability { kind });
        }
        capability_mask |= bit;
    }

    let entry_symbol_digest = compute_entry_symbol_digest(entry_symbol);
    let manifest_digest = compute_manifest_digest(
        entry_symbol,
        entry_symbol_digest,
        capability_mask,
        tcp_listen_port,
        block_volume_max_blocks,
        inbox_msg_type_digest,
        spectre,
    );

    Ok(TenantCapabilityManifest {
        version: MANIFEST_VERSION,
        entry_symbol_digest,
        capability_mask,
        tcp_listen_port,
        block_volume_max_blocks,
        inbox_msg_type_digest,
        spectre_policy: spectre,
        manifest_digest,
    })
}

fn compute_entry_symbol_digest(entry_symbol: &str) -> ContentId {
    let mut w = KeyWriter::new(&ENTRY_SYMBOL_DOMAIN);
    w.field(KeyField::new(0), entry_symbol);
    w.finish()
}

fn compute_manifest_digest(
    entry_symbol: &str,
    entry_symbol_digest: ContentId,
    capability_mask: u32,
    tcp_listen_port: Option<u16>,
    block_volume_max_blocks: Option<u64>,
    inbox_msg_type_digest: Option<ContentId>,
    spectre_policy: SpectrePolicy,
) -> ContentId {
    let spectre_byte: u8 = match spectre_policy {
        SpectrePolicy::Off => 0,
        SpectrePolicy::Slh => 1,
        SpectrePolicy::Strict => 2,
    };
    let mut w = KeyWriter::new(&CAPABILITY_MANIFEST_DOMAIN);
    w.field(KeyField::new(0), &MANIFEST_VERSION)
        .field(KeyField::new(1), entry_symbol)
        .field(KeyField::new(2), &entry_symbol_digest)
        .field(KeyField::new(3), &capability_mask)
        .field(KeyField::new(4), &tcp_listen_port)
        .field(KeyField::new(5), &block_volume_max_blocks)
        .field(KeyField::new(6), &spectre_byte)
        .field(KeyField::new(7), &inbox_msg_type_digest);
    w.finish()
}

// ============================================================================
// Structured `#[blaze::hot_loop]` Safepoints & Compile-Time Soundness Proof
// ============================================================================

/// Distinguishes a structured loop-top hot-reload safepoint (`#[blaze::hot_loop]`) from an
/// arbitrary mid-function `.do` suspension step.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum SuspendKind {
    /// Loop-top hot-reload safepoint (`#[blaze::hot_loop]`): state is strictly relocatable
    /// persistent schema fields with zero host stack borrows, zero in-flight linear resources,
    /// and zero nested cancelling `select!` sub-futures.
    HotLoopTop,
    /// Ordinary mid-function `.do` suspension point (not a valid live hot-reload boundary).
    LinearStep,
}

/// Canonical schema type tag for a persistent field in a [`HotSafepointRecord`].
///
/// Tags `1..=5` match `blaze-server/crates/host-core/src/schema.rs::FieldType` bit-for-bit
/// so live V1 -> V2 `TenantMemorySlice` migrations map directly with zero glue.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum StateFieldTypeTag {
    U64,
    I64,
    U32,
    Bool,
    Bytes32,
    I32,
    U16,
    U8,
    F32,
    F64,
    /// Relocatable 32-bit slice-relative pointer (`RelPtr(u32)`) into persistent tenant heap.
    RelPtr,
    /// Fixed-size inline persistent byte array (`len > 0`).
    FixedBytes { len: u32 },
}

impl StateFieldTypeTag {
    /// Stable wire discriminant matching `blaze-server`'s `FieldType::tag` for `1..=5`.
    #[inline]
    pub const fn tag_id(self) -> u8 {
        match self {
            Self::U64 => 1,
            Self::I64 => 2,
            Self::U32 => 3,
            Self::Bool => 4,
            Self::Bytes32 => 5,
            Self::I32 => 6,
            Self::U16 => 7,
            Self::U8 => 8,
            Self::F32 => 9,
            Self::F64 => 10,
            Self::RelPtr => 11,
            Self::FixedBytes { .. } => 12,
        }
    }

    /// Exact byte size required for a field of this type.
    #[inline]
    pub const fn expected_size(self) -> u32 {
        match self {
            Self::U64 | Self::I64 | Self::F64 => 8,
            Self::U32 | Self::I32 | Self::F32 | Self::RelPtr => 4,
            Self::U16 => 2,
            Self::Bool | Self::U8 => 1,
            Self::Bytes32 => 32,
            Self::FixedBytes { len } => len,
        }
    }

    /// Minimum alignment in bytes required for a field of this type.
    #[inline]
    pub const fn min_align(self) -> u32 {
        match self {
            Self::U64 | Self::I64 | Self::F64 => 8,
            Self::U32 | Self::I32 | Self::F32 | Self::RelPtr => 4,
            Self::U16 => 2,
            Self::Bool | Self::U8 | Self::Bytes32 | Self::FixedBytes { .. } => 1,
        }
    }

    #[inline]
    const fn fixed_len_meta(self) -> u32 {
        match self {
            Self::FixedBytes { len } => len,
            _ => 0,
        }
    }
}

/// Inline bounded UTF-8 identifier for a persistent safepoint field name (0 heap allocations).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FieldName {
    bytes: [u8; MAX_FIELD_NAME_LEN],
    len: u8,
}

impl FieldName {
    /// Constructs a validated persistent field name (non-empty ASCII identifier `<= 64` bytes).
    pub fn new(name: &str) -> Result<Self, HotSafepointError> {
        let raw = name.as_bytes();
        if raw.is_empty() {
            return Err(HotSafepointError::EmptyFieldName);
        }
        if raw.len() > MAX_FIELD_NAME_LEN {
            return Err(HotSafepointError::FieldNameTooLong {
                actual: raw.len(),
                max: MAX_FIELD_NAME_LEN,
            });
        }
        if !raw
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
        {
            return Err(HotSafepointError::InvalidFieldName);
        }
        let Ok(len) = u8::try_from(raw.len()) else {
            return Err(HotSafepointError::FieldNameTooLong {
                actual: raw.len(),
                max: MAX_FIELD_NAME_LEN,
            });
        };
        let mut bytes = [0u8; MAX_FIELD_NAME_LEN];
        let Some(dst) = bytes.get_mut(..raw.len()) else {
            return Err(HotSafepointError::FieldNameTooLong {
                actual: raw.len(),
                max: MAX_FIELD_NAME_LEN,
            });
        };
        dst.copy_from_slice(raw);
        Ok(Self { bytes, len })
    }

    /// Returns this field name as a borrowed `&str`.
    #[inline]
    pub fn as_str(&self) -> &str {
        let n = usize::from(self.len);
        let Some(slice) = self.bytes.get(..n) else {
            return "";
        };
        if let Ok(s) = core::str::from_utf8(slice) {
            s
        } else {
            ""
        }
    }
}

/// Persistent state field descriptor emitted inside [`HotSafepointRecord::fields`] so
/// `blaze-server`'s `StateSchema` V1 -> V2 migrator can relocate live `TenantMemorySlice` state
/// automatically across zero-disconnect hot-reloads.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct StateFieldDesc {
    pub name: FieldName,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
    pub type_tag: StateFieldTypeTag,
}

/// Classification of one value live across a `#[blaze::hot_loop]` iteration boundary.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum SafepointLiveKind {
    /// Clean persistent relocatable state field (scalar, `RelPtr`, or fixed persistent bytes).
    PersistentField(StateFieldDesc),
    /// Forbidden raw pointer or borrowed reference into ephemeral host stack/frame memory.
    HostStackRef { local_id: u32 },
    /// Forbidden unconsumed linear kernel/IO resource (e.g. an in-flight `io_uring` leased buffer).
    InFlightLinearResource { resource_id: u32 },
    /// Forbidden nested destructive `select!` sub-future (multi-input waiting must use `Inbox<M>`
    /// or passive non-cancelling `WaitSet`).
    NestedCancellingSelect { branch_count: u16 },
}

/// Candidate loop-top safepoint lowered from `#[blaze::hot_loop]` prior to soundness verification.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HotLoopSafepoint<'a> {
    /// Item-relative function symbol (e.g. `"world_shard::run"` — never a machine path).
    pub fn_symbol: &'a str,
    /// Zero-based loop ordinal inside `fn_symbol`.
    pub loop_ordinal: u32,
    /// Kind of suspension point; [`verify_hot_safepoint_sound`] requires [`SuspendKind::HotLoopTop`].
    pub suspend_kind: SuspendKind,
    /// Total persistent state byte size across iterations.
    pub state_bytes: u32,
    /// Alignment in bytes of the persistent state (power of two).
    pub state_align: u32,
    /// Every value live across the loop iteration boundary.
    pub live_across: &'a [SafepointLiveKind],
}

/// Typed refusal returned by [`verify_hot_safepoint_sound`] and [`build_hot_safepoint_table`]
/// (rule 3 `no-fallback`, rule 73 type/compiler check before prose).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum HotSafepointError {
    /// Function symbol is empty.
    EmptyFunctionSymbol,
    /// Function symbol contains whitespace or non-graphic ASCII / non-ASCII bytes.
    InvalidFunctionSymbol,
    /// Safepoint is a mid-function [`SuspendKind::LinearStep`] instead of [`SuspendKind::HotLoopTop`].
    NotHotLoopTop { loop_ordinal: u32 },
    /// `state_align` is zero or not a power of two.
    InvalidStateAlignment { state_align: u32 },
    /// `state_bytes` is not a multiple of `state_align`.
    UnalignedStateSize { state_bytes: u32, state_align: u32 },
    /// Persistent field name is empty.
    EmptyFieldName,
    /// Persistent field name exceeds [`MAX_FIELD_NAME_LEN`].
    FieldNameTooLong { actual: usize, max: usize },
    /// Persistent field name contains non-identifier characters.
    InvalidFieldName,
    /// Duplicate persistent field name inside the same safepoint.
    DuplicateFieldName { name: FieldName },
    /// Field size/alignment disagrees with its [`StateFieldTypeTag`] or is unaligned.
    InvalidFieldLayout { name: FieldName, offset: u32, size: u32, align: u32 },
    /// Field `[offset .. offset + size)` extends past `state_bytes`.
    FieldOutOfBounds { name: FieldName, offset: u32, size: u32, state_bytes: u32 },
    /// Two persistent fields overlap in byte range inside the safepoint state.
    OverlappingFields { first: FieldName, second: FieldName },
    /// Safepoint exceeds the bounded field cap [`MAX_SAFEPOINT_FIELDS`].
    TooManyFields { max: usize },
    /// Live-across-iteration frame carries a raw pointer or host stack borrow.
    HostStackRefAcrossSafepoint { local_id: u32 },
    /// Live-across-iteration frame carries an unconsumed linear kernel/IO resource (e.g. `io_uring` buffer).
    InFlightLinearResourceAcrossSafepoint { resource_id: u32 },
    /// Live-across-iteration frame carries a nested destructive `select!` sub-future.
    NestedCancellingSelectAcrossSafepoint { branch_count: u16 },
    /// Compiled artifact exceeds the bounded safepoint table cap [`MAX_HOT_SAFEPOINTS`].
    TooManySafepoints { max: usize },
    /// Two verified safepoints in the same table collided on the same `safepoint_id`.
    DuplicateSafepointId { safepoint_id: u32 },
}

/// Deterministic compiled metadata record for one verified `#[blaze::hot_loop]` safepoint
/// (0 stored allocators).
#[derive(Clone, PartialEq, Eq)]
pub struct HotSafepointRecord {
    /// Stable content-derived 32-bit safepoint identifier.
    pub safepoint_id: u32,
    /// BLAKE3 schema digest over ordered persistent field names, types, offsets, sizes, and alignments.
    pub state_schema_hash: [u8; 32],
    /// Total persistent state size in bytes.
    pub state_bytes: u32,
    /// Persistent state alignment in bytes.
    pub state_align: u32,
    /// Ordered persistent state field descriptors for automatic V1 -> V2 `TenantMemorySlice` migration.
    pub fields: FixedVec<StateFieldDesc, MAX_SAFEPOINT_FIELDS>,
}

impl HotSafepointRecord {
    /// Looks up a persistent field descriptor by exact name.
    pub fn field_by_name(&self, name: &str) -> Option<&StateFieldDesc> {
        self.fields.iter().find(|f| f.name.as_str() == name)
    }
}

/// Rule-74 proof token certifying that a `#[blaze::hot_loop]` safepoint is sound for
/// zero-disconnect live hot-reload.
///
/// Only constructible via [`verify_hot_safepoint_sound`] and consumed by
/// [`build_hot_safepoint_table`].
#[derive(Clone, PartialEq, Eq)]
pub struct VerifiedHotSafepoint {
    record: HotSafepointRecord,
}

impl VerifiedHotSafepoint {
    /// Borrows the verified safepoint record.
    #[inline]
    pub fn record(&self) -> &HotSafepointRecord {
        &self.record
    }

    /// Consumes the proof token, returning its deterministic [`HotSafepointRecord`].
    #[inline]
    pub fn into_record(self) -> HotSafepointRecord {
        self.record
    }

    #[inline]
    pub const fn safepoint_id(&self) -> u32 {
        self.record.safepoint_id
    }

    #[inline]
    pub const fn state_schema_hash(&self) -> [u8; 32] {
        self.record.state_schema_hash
    }

    #[inline]
    pub const fn state_bytes(&self) -> u32 {
        self.record.state_bytes
    }

    #[inline]
    pub const fn state_align(&self) -> u32 {
        self.record.state_align
    }

    #[inline]
    pub fn fields(&self) -> &[StateFieldDesc] {
        self.record.fields.as_slice()
    }
}

/// Deterministic artifact table of verified `#[blaze::hot_loop]` safepoints emitted alongside
/// [`TenantCapabilityManifest`] (0 stored allocators).
#[derive(Clone, PartialEq, Eq)]
pub struct HotSafepointTable {
    /// Wire/schema version (`SAFEPOINT_TABLE_VERSION = 1`).
    pub version: u32,
    /// Safepoint records sorted deterministically by `safepoint_id`.
    pub records: FixedVec<HotSafepointRecord, MAX_HOT_SAFEPOINTS>,
    /// Deterministic BLAKE3 digest over the full sorted safepoint table (rule 21).
    pub table_digest: ContentId,
}

impl HotSafepointTable {
    /// Looks up a safepoint record by `safepoint_id` in O(log N).
    pub fn find(&self, safepoint_id: u32) -> Option<&HotSafepointRecord> {
        let idx = self
            .records
            .as_slice()
            .binary_search_by_key(&safepoint_id, |r| r.safepoint_id)
            .ok()?;
        self.records.as_slice().get(idx)
    }
}

/// Structural diff summary comparing a V1 and V2 [`HotSafepointRecord`] for live migration checks.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct SchemaMigrationSummary {
    /// Matching `(name, type_tag)` fields kept at the exact same offset.
    pub preserved_in_place: u32,
    /// Matching `(name, type_tag)` fields moved to a different offset in V2.
    pub reordered_fields: u32,
    /// New fields present only in V2 (initialized from explicit defaults).
    pub added_fields: u32,
    /// Old fields removed in V2.
    pub removed_fields: u32,
    /// Fields sharing a name whose `type_tag` or `size` changed incompatibly (must refuse hot-reload!).
    pub incompatible_fields: u32,
}

impl SchemaMigrationSummary {
    /// Returns `true` iff every overlapping field is type-compatible and V1 -> V2 can migrate cleanly.
    #[inline]
    pub const fn is_compatible(&self) -> bool {
        self.incompatible_fields == 0
    }
}

/// Compares a V1 and V2 [`HotSafepointRecord`] to classify preserved, reordered, added, removed,
/// and type-incompatible fields for `blaze-server`'s zero-UB `StateSchema` migrator.
pub fn diff_safepoint_schemas(
    v1: &HotSafepointRecord,
    v2: &HotSafepointRecord,
) -> SchemaMigrationSummary {
    let mut preserved_in_place: u32 = 0;
    let mut reordered_fields: u32 = 0;
    let mut added_fields: u32 = 0;
    let mut incompatible_fields: u32 = 0;

    for f2 in v2.fields.iter() {
        match v1.field_by_name(f2.name.as_str()) {
            Some(f1) => {
                if f1.type_tag == f2.type_tag && f1.size == f2.size {
                    if f1.offset == f2.offset {
                        preserved_in_place = preserved_in_place.saturating_add(1);
                    } else {
                        reordered_fields = reordered_fields.saturating_add(1);
                    }
                } else {
                    incompatible_fields = incompatible_fields.saturating_add(1);
                }
            }
            None => {
                added_fields = added_fields.saturating_add(1);
            }
        }
    }

    let mut removed_fields: u32 = 0;
    for f1 in v1.fields.iter() {
        if v2.field_by_name(f1.name.as_str()).is_none() {
            removed_fields = removed_fields.saturating_add(1);
        }
    }

    SchemaMigrationSummary {
        preserved_in_place,
        reordered_fields,
        added_fields,
        removed_fields,
        incompatible_fields,
    }
}

/// Compile-time soundness proof for a `#[blaze::hot_loop]` hot-reload safepoint (rule 73 & rule 74).
///
/// Loudly refuses any safepoint that:
/// - is not a [`SuspendKind::HotLoopTop`],
/// - carries a raw pointer or host stack borrow (`SafepointLiveKind::HostStackRef`),
/// - carries an unconsumed linear kernel/IO resource (`SafepointLiveKind::InFlightLinearResource`),
/// - carries a nested destructive `select!` sub-future (`SafepointLiveKind::NestedCancellingSelect`),
/// - or has invalid, duplicate, out-of-bounds, or overlapping persistent state fields.
pub fn verify_hot_safepoint_sound(
    safepoint: &HotLoopSafepoint<'_>,
) -> Result<VerifiedHotSafepoint, HotSafepointError> {
    if safepoint.fn_symbol.is_empty() {
        return Err(HotSafepointError::EmptyFunctionSymbol);
    }
    if !safepoint.fn_symbol.bytes().all(|b| b.is_ascii_graphic()) {
        return Err(HotSafepointError::InvalidFunctionSymbol);
    }
    if safepoint.suspend_kind != SuspendKind::HotLoopTop {
        return Err(HotSafepointError::NotHotLoopTop {
            loop_ordinal: safepoint.loop_ordinal,
        });
    }
    if !safepoint.state_align.is_power_of_two() {
        return Err(HotSafepointError::InvalidStateAlignment {
            state_align: safepoint.state_align,
        });
    }
    if safepoint.state_bytes % safepoint.state_align != 0 {
        return Err(HotSafepointError::UnalignedStateSize {
            state_bytes: safepoint.state_bytes,
            state_align: safepoint.state_align,
        });
    }

    let mut fields: FixedVec<StateFieldDesc, MAX_SAFEPOINT_FIELDS> = FixedVec::new();
    for &live in safepoint.live_across {
        match live {
            SafepointLiveKind::HostStackRef { local_id } => {
                return Err(HotSafepointError::HostStackRefAcrossSafepoint { local_id });
            }
            SafepointLiveKind::InFlightLinearResource { resource_id } => {
                return Err(HotSafepointError::InFlightLinearResourceAcrossSafepoint {
                    resource_id,
                });
            }
            SafepointLiveKind::NestedCancellingSelect { branch_count } => {
                return Err(HotSafepointError::NestedCancellingSelectAcrossSafepoint {
                    branch_count,
                });
            }
            SafepointLiveKind::PersistentField(field) => {
                if field.name.len == 0 {
                    return Err(HotSafepointError::EmptyFieldName);
                }
                let expected_size = field.type_tag.expected_size();
                let min_align = field.type_tag.min_align();
                if expected_size == 0
                    || field.size != expected_size
                    || !field.align.is_power_of_two()
                    || field.align < min_align
                    || field.align > safepoint.state_align
                    || field.offset % field.align != 0
                {
                    return Err(HotSafepointError::InvalidFieldLayout {
                        name: field.name,
                        offset: field.offset,
                        size: field.size,
                        align: field.align,
                    });
                }
                let Some(end) = field.offset.checked_add(field.size) else {
                    return Err(HotSafepointError::FieldOutOfBounds {
                        name: field.name,
                        offset: field.offset,
                        size: field.size,
                        state_bytes: safepoint.state_bytes,
                    });
                };
                if end > safepoint.state_bytes {
                    return Err(HotSafepointError::FieldOutOfBounds {
                        name: field.name,
                        offset: field.offset,
                        size: field.size,
                        state_bytes: safepoint.state_bytes,
                    });
                }
                if fields.iter().any(|existing| existing.name == field.name) {
                    return Err(HotSafepointError::DuplicateFieldName { name: field.name });
                }
                if fields.push(field).is_err() {
                    return Err(HotSafepointError::TooManyFields {
                        max: MAX_SAFEPOINT_FIELDS,
                    });
                }
            }
        }
    }

    fields.sort_unstable_by(|a, b| {
        a.offset
            .cmp(&b.offset)
            .then_with(|| a.name.as_str().cmp(b.name.as_str()))
    });

    for pair in fields.as_slice().windows(2) {
        let first = pair[0];
        let second = pair[1];
        if first.offset.saturating_add(first.size) > second.offset {
            return Err(HotSafepointError::OverlappingFields {
                first: first.name,
                second: second.name,
            });
        }
    }

    let state_schema_hash = compute_hot_safepoint_schema_hash(
        safepoint.state_bytes,
        safepoint.state_align,
        fields.as_slice(),
    );
    let safepoint_id = compute_hot_safepoint_id(
        safepoint.fn_symbol,
        safepoint.loop_ordinal,
        &state_schema_hash,
    );

    Ok(VerifiedHotSafepoint {
        record: HotSafepointRecord {
            safepoint_id,
            state_schema_hash,
            state_bytes: safepoint.state_bytes,
            state_align: safepoint.state_align,
            fields,
        },
    })
}

/// Consumes verified [`VerifiedHotSafepoint`] proof tokens (rule 74) and builds a canonical,
/// deterministically ordered [`HotSafepointTable`] for artifact metadata emission.
pub fn build_hot_safepoint_table(
    verified: impl IntoIterator<Item = VerifiedHotSafepoint>,
) -> Result<HotSafepointTable, HotSafepointError> {
    let mut records: FixedVec<HotSafepointRecord, MAX_HOT_SAFEPOINTS> = FixedVec::new();
    for sp in verified {
        let rec = sp.into_record();
        if records.push(rec).is_err() {
            return Err(HotSafepointError::TooManySafepoints {
                max: MAX_HOT_SAFEPOINTS,
            });
        }
    }

    records.sort_unstable_by_key(|r| r.safepoint_id);
    for pair in records.as_slice().windows(2) {
        if pair[0].safepoint_id == pair[1].safepoint_id {
            return Err(HotSafepointError::DuplicateSafepointId {
                safepoint_id: pair[0].safepoint_id,
            });
        }
    }

    let table_digest = compute_hot_safepoint_table_digest(records.as_slice());
    Ok(HotSafepointTable {
        version: SAFEPOINT_TABLE_VERSION,
        records,
        table_digest,
    })
}

fn compute_hot_safepoint_schema_hash(
    state_bytes: u32,
    state_align: u32,
    fields: &[StateFieldDesc],
) -> [u8; 32] {
    let mut w = KeyWriter::new(&HOT_SAFEPOINT_SCHEMA_DOMAIN);
    w.field(KeyField::new(0), &SAFEPOINT_SCHEMA_VERSION)
        .field(KeyField::new(1), &state_bytes)
        .field(KeyField::new(2), &state_align);
    let Ok(_) = w.field_with(KeyField::new(3), |pw| -> Result<(), Infallible> {
        pw.seq_with(fields, |pw, field| {
            pw.part(&(
                field.name.as_str(),
                field.offset,
                field.size,
                field.align,
                field.type_tag.tag_id(),
                field.type_tag.fixed_len_meta(),
            ));
            Ok(())
        })?;
        Ok(())
    });
    w.finish().0
}

fn compute_hot_safepoint_id(
    fn_symbol: &str,
    loop_ordinal: u32,
    state_schema_hash: &[u8; 32],
) -> u32 {
    let mut w = KeyWriter::new(&HOT_SAFEPOINT_ID_DOMAIN);
    w.field(KeyField::new(0), fn_symbol)
        .field(KeyField::new(1), &loop_ordinal)
        .field(KeyField::new(2), state_schema_hash.as_slice());
    let digest = w.finish();
    u32::from_le_bytes([digest.0[0], digest.0[1], digest.0[2], digest.0[3]])
}

fn compute_hot_safepoint_table_digest(records: &[HotSafepointRecord]) -> ContentId {
    let mut w = KeyWriter::new(&HOT_SAFEPOINT_TABLE_DOMAIN);
    w.field(KeyField::new(0), &SAFEPOINT_TABLE_VERSION);
    let Ok(_) = w.field_with(KeyField::new(1), |pw| -> Result<(), Infallible> {
        pw.seq_with(records, |pw, rec| {
            pw.part(&(
                rec.safepoint_id,
                rec.state_schema_hash.as_slice(),
                rec.state_bytes,
                rec.state_align,
            ));
            Ok(())
        })?;
        Ok(())
    });
    w.finish()
}

#[cfg(test)]
mod tests {
    use core::fmt;

    use blaze_ids::ContentId;
    use blaze_own::Alloc;

    use super::*;
    use crate::{
        Block, BlockKind, Builder, Flags, Full, Func, Op, Ty,
        builder::{MemAttrs, Param, Variadic},
        coroutine_machine::{
            MachineBudget, MachinePlant, MachineShape, check_durable_frame, split_machine_bounded,
        },
        func::Conv,
    };

    impl fmt::Debug for SliceLayoutError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                Self::NotPowerOfTwo { slice_cap } => {
                    write!(f, "NotPowerOfTwo {{ slice_cap: {slice_cap} }}")
                }
                Self::BelowPageSize { slice_cap, min_page_size } => {
                    write!(f, "BelowPageSize {{ slice_cap: {slice_cap}, min_page_size: {min_page_size} }}")
                }
                Self::ProofLayoutMismatch { proof_digest, layout_digest } => write!(
                    f,
                    "ProofLayoutMismatch {{ proof_digest: {proof_digest:?}, layout_digest: {layout_digest:?} }}"
                ),
                Self::InvalidStateAlignment { align_log2, slice_cap } => write!(
                    f,
                    "InvalidStateAlignment {{ align_log2: {align_log2}, slice_cap: {slice_cap} }}"
                ),
                Self::StateExceedsSliceCapacity { state_offset, state_size, slice_cap } => write!(
                    f,
                    "StateExceedsSliceCapacity {{ state_offset: {state_offset}, state_size: {state_size}, slice_cap: {slice_cap} }}"
                ),
                Self::InsufficientHeadroomForHeapAndScratch {
                    heap_base,
                    scratch_top,
                    available,
                    required,
                } => write!(
                    f,
                    "InsufficientHeadroomForHeapAndScratch {{ heap_base: {heap_base}, scratch_top: {scratch_top}, available: {available}, required: {required} }}"
                ),
            }
        }
    }

    impl fmt::Debug for SliceFrameLayout {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("SliceFrameLayout")
                .field("header_offset", &self.header_offset)
                .field("header_len", &self.header_len)
                .field("state_offset", &self.state_offset)
                .field("state_size", &self.state_size)
                .field("state_align_log2", &self.state_align_log2)
                .field("tag_slice_offset", &self.tag_slice_offset)
                .field("tag_ty", &self.tag_ty)
                .field("suspend_points", &self.suspend_points)
                .field("heap_base", &self.heap_base)
                .field("scratch_top", &self.scratch_top)
                .field("slice_cap", &self.slice_cap)
                .field("slice_mask", &self.slice_mask)
                .field("frame_layout_digest", &self.frame_layout_digest)
                .finish()
        }
    }

    impl fmt::Debug for CapabilityKind {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            let name = match *self {
                Self::Alloc => "Alloc",
                Self::Actors => "Actors",
                Self::TcpListen => "TcpListen",
                Self::Tcp => "Tcp",
                Self::Http => "Http",
                Self::Kv => "Kv",
                Self::BlockVolume => "BlockVolume",
                Self::Gpu => "Gpu",
                Self::GpuRayTracing => "GpuRayTracing",
                Self::Inbox => "Inbox",
                Self::Timer => "Timer",
                Self::WaitSet => "WaitSet",
            };
            f.write_str(name)
        }
    }

    impl fmt::Debug for ForbiddenAmbientCap {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            let name = match *self {
                Self::Fs => "Fs",
                Self::RawThreads => "RawThreads",
                Self::RawClock => "RawClock",
            };
            f.write_str(name)
        }
    }

    impl fmt::Debug for ManifestError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                Self::EmptyEntrySymbol => f.write_str("EmptyEntrySymbol"),
                Self::InvalidEntrySymbol => f.write_str("InvalidEntrySymbol"),
                Self::DuplicateCapability { kind } => {
                    write!(f, "DuplicateCapability {{ kind: {kind:?} }}")
                }
                Self::InvalidTcpListenPort { port } => {
                    write!(f, "InvalidTcpListenPort {{ port: {port} }}")
                }
                Self::ZeroBlockVolumeCapacity => f.write_str("ZeroBlockVolumeCapacity"),
                Self::EmptyInboxMessageType => f.write_str("EmptyInboxMessageType"),
                Self::ForbiddenAmbientCapability { cap } => {
                    write!(f, "ForbiddenAmbientCapability {{ cap: {cap:?} }}")
                }
            }
        }
    }

    impl fmt::Debug for TenantCapabilityManifest {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("TenantCapabilityManifest")
                .field("version", &self.version)
                .field("entry_symbol_digest", &self.entry_symbol_digest)
                .field("capability_mask", &self.capability_mask)
                .field("tcp_listen_port", &self.tcp_listen_port)
                .field("block_volume_max_blocks", &self.block_volume_max_blocks)
                .field("inbox_msg_type_digest", &self.inbox_msg_type_digest)
                .field("spectre_policy", &self.spectre_policy)
                .field("manifest_digest", &self.manifest_digest)
                .finish()
        }
    }

    impl fmt::Debug for FieldName {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{:?}", self.as_str())
        }
    }

    impl fmt::Debug for StateFieldTypeTag {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                Self::U64 => f.write_str("U64"),
                Self::I64 => f.write_str("I64"),
                Self::U32 => f.write_str("U32"),
                Self::Bool => f.write_str("Bool"),
                Self::Bytes32 => f.write_str("Bytes32"),
                Self::I32 => f.write_str("I32"),
                Self::U16 => f.write_str("U16"),
                Self::U8 => f.write_str("U8"),
                Self::F32 => f.write_str("F32"),
                Self::F64 => f.write_str("F64"),
                Self::RelPtr => f.write_str("RelPtr"),
                Self::FixedBytes { len } => write!(f, "FixedBytes {{ len: {len} }}"),
            }
        }
    }

    impl fmt::Debug for StateFieldDesc {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("StateFieldDesc")
                .field("name", &self.name)
                .field("offset", &self.offset)
                .field("size", &self.size)
                .field("align", &self.align)
                .field("type_tag", &self.type_tag)
                .finish()
        }
    }

    impl fmt::Debug for HotSafepointError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                Self::EmptyFunctionSymbol => f.write_str("EmptyFunctionSymbol"),
                Self::InvalidFunctionSymbol => f.write_str("InvalidFunctionSymbol"),
                Self::NotHotLoopTop { loop_ordinal } => {
                    write!(f, "NotHotLoopTop {{ loop_ordinal: {loop_ordinal} }}")
                }
                Self::InvalidStateAlignment { state_align } => {
                    write!(f, "InvalidStateAlignment {{ state_align: {state_align} }}")
                }
                Self::UnalignedStateSize { state_bytes, state_align } => write!(
                    f,
                    "UnalignedStateSize {{ state_bytes: {state_bytes}, state_align: {state_align} }}"
                ),
                Self::EmptyFieldName => f.write_str("EmptyFieldName"),
                Self::FieldNameTooLong { actual, max } => {
                    write!(f, "FieldNameTooLong {{ actual: {actual}, max: {max} }}")
                }
                Self::InvalidFieldName => f.write_str("InvalidFieldName"),
                Self::DuplicateFieldName { name } => {
                    write!(f, "DuplicateFieldName {{ name: {name:?} }}")
                }
                Self::InvalidFieldLayout { name, offset, size, align } => write!(
                    f,
                    "InvalidFieldLayout {{ name: {name:?}, offset: {offset}, size: {size}, align: {align} }}"
                ),
                Self::FieldOutOfBounds { name, offset, size, state_bytes } => write!(
                    f,
                    "FieldOutOfBounds {{ name: {name:?}, offset: {offset}, size: {size}, state_bytes: {state_bytes} }}"
                ),
                Self::OverlappingFields { first, second } => {
                    write!(f, "OverlappingFields {{ first: {first:?}, second: {second:?} }}")
                }
                Self::TooManyFields { max } => write!(f, "TooManyFields {{ max: {max} }}"),
                Self::HostStackRefAcrossSafepoint { local_id } => {
                    write!(f, "HostStackRefAcrossSafepoint {{ local_id: {local_id} }}")
                }
                Self::InFlightLinearResourceAcrossSafepoint { resource_id } => write!(
                    f,
                    "InFlightLinearResourceAcrossSafepoint {{ resource_id: {resource_id} }}"
                ),
                Self::NestedCancellingSelectAcrossSafepoint { branch_count } => write!(
                    f,
                    "NestedCancellingSelectAcrossSafepoint {{ branch_count: {branch_count} }}"
                ),
                Self::TooManySafepoints { max } => write!(f, "TooManySafepoints {{ max: {max} }}"),
                Self::DuplicateSafepointId { safepoint_id } => {
                    write!(f, "DuplicateSafepointId {{ safepoint_id: {safepoint_id} }}")
                }
            }
        }
    }

    impl fmt::Debug for HotSafepointRecord {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("HotSafepointRecord")
                .field("safepoint_id", &self.safepoint_id)
                .field("state_schema_hash", &self.state_schema_hash)
                .field("state_bytes", &self.state_bytes)
                .field("state_align", &self.state_align)
                .field("fields", &self.fields.as_slice())
                .finish()
        }
    }

    impl fmt::Debug for VerifiedHotSafepoint {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_tuple("VerifiedHotSafepoint")
                .field(&self.record)
                .finish()
        }
    }

    impl fmt::Debug for HotSafepointTable {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("HotSafepointTable")
                .field("version", &self.version)
                .field("records", &self.records.as_slice())
                .field("table_digest", &self.table_digest)
                .finish()
        }
    }

    impl fmt::Debug for SchemaMigrationSummary {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("SchemaMigrationSummary")
                .field("preserved_in_place", &self.preserved_in_place)
                .field("reordered_fields", &self.reordered_fields)
                .field("added_fields", &self.added_fields)
                .field("removed_fields", &self.removed_fields)
                .field("incompatible_fields", &self.incompatible_fields)
                .finish()
        }
    }

    /// Builds a valid two-suspend `.do` coroutine body with hoisted `i64` locals (`world_tick`,
    /// `shard_mask`) live across suspends and zero pinned stack slots.
    fn build_durable_do_body<'a>(
        prefix_size: u32,
        prefix_align: u8,
        alloc: Alloc<'a>,
    ) -> (Func<Alloc<'a>>, MachineShape) {
        let mut b = Builder::<Alloc<'a>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let [entry, resume0, resume1, cancel0, cancel1, unresumed] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
        let world_seed = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
        let world_tick = b.binary(Op::Add, Flags::NONE, world_seed, cx);
        let pending0 = b.iconst(Ty::I64, 0);
        b.suspend(0, resume0, cancel0, &[pending0, pending0]);

        b.begin(resume0);
        let shard_mask = b.binary(Op::Add, Flags::NONE, world_tick, cx);
        let pending1 = b.iconst(Ty::I64, 0);
        b.suspend(1, resume1, cancel1, &[pending1, pending1]);

        b.begin(resume1);
        let total = b.binary(Op::Add, Flags::NONE, shard_mask, world_tick);
        let ready = b.iconst(Ty::I64, 1);
        b.ret(&[ready, total]);

        b.begin(cancel0);
        b.cancelled();

        b.begin(cancel1);
        b.cancelled();

        b.begin(unresumed);
        b.cancelled();

        let func = b
            .finish_checked()
            .unwrap_or_else(|e| panic!("durable .do body must be valid LIR: {e}"));
        let shape = MachineShape {
            state_param: 0,
            prefix_size,
            prefix_align,
            unresumed: Block(5),
            grace_max_steps: 2,
        };
        (func, shape)
    }

    #[test]
    fn pack_split_machine_bounded_frame_into_64kib_tenant_memory_slice() {
        let alloc = blaze_own::testing::heap().alloc();
        let (func, shape) = build_durable_do_body(16, 3, alloc);
        let mut split = split_machine_bounded(
            func.view(),
            shape,
            MachineBudget::max_bytes(4096),
            MachinePlant::None,
            alloc,
        )
        .expect("bounded .do machine lowers cleanly");

        let fn_identity = ContentId::of("test fn identity", b"minecraft_server::main");
        split.layout.stamp_suspend_point_ids(fn_identity);
        let proof = check_durable_frame(&split.layout).expect("durable frame proof succeeds");

        let slice_cap = 65_536u32; // 64 KiB (power of two, 4 KiB-aligned)
        let packed = SliceFrameLayout::pack(&proof, &split.layout, slice_cap)
            .expect("64 KiB TenantMemorySlice frame layout packs cleanly");

        assert_eq!(packed.header_offset, 0);
        assert_eq!(packed.header_len, SLICE_HEADER_LEN);
        assert_eq!(packed.header_len, 144);
        assert_eq!(packed.slice_cap, 65_536);
        assert_eq!(packed.slice_cap % SLICE_PAGE_ALIGN, 0);
        assert!(packed.slice_cap.is_power_of_two());
        assert_eq!(packed.slice_mask, 0xFFFF);
        assert_eq!(packed.scratch_top, 65_536);

        let expected_state_offset =
            align_up_u32(SLICE_HEADER_LEN, 1u32 << split.layout.align).unwrap();
        let expected_heap_base =
            align_up_u32(expected_state_offset + split.layout.size, SLICE_HEAP_ALIGN).unwrap();
        assert_eq!(packed.state_offset, expected_state_offset);
        assert_eq!(packed.state_offset % packed.state_align_bytes(), 0);
        assert_eq!(packed.state_size, split.layout.size);
        assert_eq!(packed.tag_slice_offset, expected_state_offset + split.layout.tag_offset);
        assert_eq!(packed.heap_base, expected_heap_base);
        assert_eq!(packed.heap_base % SLICE_HEAP_ALIGN, 0);
        assert!(packed.heap_base >= packed.state_end());
        assert!(packed.initial_headroom() >= MIN_HEAP_AND_SCRATCH_HEADROOM);
        assert_eq!(packed.suspend_points, 2);

        // Deterministic Rule-21 digest: re-packing identical inputs yields byte-identical digest,
        // while changing fn_identity (and thus suspend point IDs) changes frame_layout_digest.
        let packed_again = SliceFrameLayout::pack(&proof, &split.layout, slice_cap)
            .expect("second pack is deterministic");
        assert_eq!(packed, packed_again);
        assert_eq!(packed.frame_layout_digest, packed_again.frame_layout_digest);

        let other_fn_identity = ContentId::of("test fn identity", b"other_server::main");
        let mut other_layout = split.layout.clone();
        other_layout.stamp_suspend_point_ids(other_fn_identity);
        let other_proof = check_durable_frame(&other_layout).expect("other durable proof");
        let other_packed = SliceFrameLayout::pack(&other_proof, &other_layout, slice_cap)
            .expect("other pack succeeds");
        assert_ne!(packed.frame_layout_digest, other_packed.frame_layout_digest);

        // Rule-74 check: pairing a proof with an unstamped copy or a different layout is refused loudly.
        let mut unstamped_layout = split.layout.clone();
        unstamped_layout.suspend_point_ids.clear();
        assert_eq!(
            SliceFrameLayout::pack(&proof, &unstamped_layout, slice_cap),
            Err(SliceLayoutError::ProofLayoutMismatch {
                proof_digest: proof.layout_digest(),
                layout_digest: unstamped_layout.layout_digest(),
            })
        );

        let (aligned32_func, aligned32_shape) = build_durable_do_body(32, 5, alloc);
        let mut aligned32_split = split_machine_bounded(
            aligned32_func.view(),
            aligned32_shape,
            MachineBudget::max_bytes(4096),
            MachinePlant::None,
            alloc,
        )
        .expect("32-byte-aligned machine lowers");
        aligned32_split.layout.stamp_suspend_point_ids(fn_identity);
        let aligned32_proof =
            check_durable_frame(&aligned32_split.layout).expect("32-byte-aligned durable proof");
        let aligned32_packed =
            SliceFrameLayout::pack(&aligned32_proof, &aligned32_split.layout, slice_cap)
                .expect("32-byte-aligned frame packs cleanly");
        assert_eq!(aligned32_packed.state_align_bytes(), 32);
        assert_eq!(aligned32_packed.state_offset, 160); // align_up(144, 32) == 160
        assert_eq!(aligned32_packed.heap_base % SLICE_HEAP_ALIGN, 0);

        assert_eq!(
            SliceFrameLayout::pack(&aligned32_proof, &split.layout, slice_cap),
            Err(SliceLayoutError::ProofLayoutMismatch {
                proof_digest: aligned32_proof.layout_digest(),
                layout_digest: split.layout.layout_digest(),
            })
        );
    }

    #[test]
    fn reject_non_power_of_two_sub_page_oversized_and_low_headroom_slices() {
        let alloc = blaze_own::testing::heap().alloc();
        let (func, shape) = build_durable_do_body(16, 3, alloc);
        let mut split = split_machine_bounded(
            func.view(),
            shape,
            MachineBudget::UNBOUNDED,
            MachinePlant::None,
            alloc,
        )
        .expect("machine lowers");
        split
            .layout
            .stamp_suspend_point_ids(ContentId::of("test", b"reject_cases"));
        let proof = check_durable_frame(&split.layout).expect("durable proof");

        // 1. Non-power-of-two slice cap (`10000`) -> refused loudly.
        assert_eq!(
            SliceFrameLayout::pack(&proof, &split.layout, 10_000),
            Err(SliceLayoutError::NotPowerOfTwo { slice_cap: 10_000 })
        );

        // 2. Sub-page power-of-two slice cap (`2048`) -> refused loudly.
        assert_eq!(
            SliceFrameLayout::pack(&proof, &split.layout, 2048),
            Err(SliceLayoutError::BelowPageSize {
                slice_cap: 2048,
                min_page_size: SLICE_PAGE_ALIGN,
            })
        );

        // 3. Oversized coroutine state (> 4096 B slice) -> refused loudly.
        let (huge_func, huge_shape) = build_durable_do_body(4096, 3, alloc);
        let mut huge_split = split_machine_bounded(
            huge_func.view(),
            huge_shape,
            MachineBudget::UNBOUNDED,
            MachinePlant::None,
            alloc,
        )
        .expect("oversized machine lowers");
        huge_split
            .layout
            .stamp_suspend_point_ids(ContentId::of("test", b"oversized"));
        let huge_proof = check_durable_frame(&huge_split.layout).expect("oversized proof");
        assert_eq!(
            SliceFrameLayout::pack(&huge_proof, &huge_split.layout, 4096),
            Err(SliceLayoutError::StateExceedsSliceCapacity {
                state_offset: SLICE_HEADER_LEN,
                state_size: huge_split.layout.size,
                slice_cap: 4096,
            })
        );

        // 4. State fits inside 4096 B slice, but leaves < MIN_HEAP_AND_SCRATCH_HEADROOM (256 B)
        //    between heap_base and scratch_top -> refused loudly!
        let (tight_func, tight_shape) = build_durable_do_body(3800, 3, alloc);
        let mut tight_split = split_machine_bounded(
            tight_func.view(),
            tight_shape,
            MachineBudget::UNBOUNDED,
            MachinePlant::None,
            alloc,
        )
        .expect("tight machine lowers");
        tight_split
            .layout
            .stamp_suspend_point_ids(ContentId::of("test", b"tight"));
        let tight_proof = check_durable_frame(&tight_split.layout).expect("tight proof");
        let tight_err = SliceFrameLayout::pack(&tight_proof, &tight_split.layout, 4096)
            .expect_err("insufficient heap+scratch headroom must fail loudly");
        assert!(
            matches!(
                tight_err,
                SliceLayoutError::InsufficientHeadroomForHeapAndScratch {
                    scratch_top: 4096,
                    required: MIN_HEAP_AND_SCRATCH_HEADROOM,
                    ..
                }
            ),
            "expected InsufficientHeadroomForHeapAndScratch, got {tight_err:?}"
        );
    }

    #[test]
    fn extract_manifest_from_using_and_reject_invalid_declarations() {
        // `fn main() using tcp: TcpListen<25565>, actors: Actors`
        let decls = [UsingCapDecl::TcpListen { port: 25565 }, UsingCapDecl::Actors];
        let manifest =
            extract_manifest_from_using("minecraft_server::main", &decls, SpectrePolicy::Slh)
                .expect("valid fn main() using manifest succeeds");

        assert_eq!(manifest.version, MANIFEST_VERSION);
        assert_eq!(manifest.capability_mask, CAP_TCP_LISTEN | CAP_ACTORS);
        assert_eq!(manifest.tcp_listen_port, Some(25565));
        assert_eq!(manifest.block_volume_max_blocks, None);
        assert_eq!(manifest.spectre_policy, SpectrePolicy::Slh);
        assert!(manifest.has_tcp_listen());
        assert!(manifest.has_actors());
        assert!(!manifest.has_http());
        assert_eq!(manifest.capability_count(), 2);

        // Order-independent deterministic BLAKE3 digest: reversing `using` decls yields identical manifest!
        let reversed = [UsingCapDecl::Actors, UsingCapDecl::TcpListen { port: 25565 }];
        let manifest_rev =
            extract_manifest_from_using("minecraft_server::main", &reversed, SpectrePolicy::Slh)
                .expect("reversed decls produce identical canonical manifest");
        assert_eq!(manifest, manifest_rev);
        assert_eq!(manifest.manifest_digest, manifest_rev.manifest_digest);

        // Changing port or SpectrePolicy or entry_symbol must change manifest_digest.
        let other_port = extract_manifest_from_using(
            "minecraft_server::main",
            &[UsingCapDecl::TcpListen { port: 25566 }, UsingCapDecl::Actors],
            SpectrePolicy::Slh,
        )
        .expect("different port succeeds");
        assert_ne!(manifest.manifest_digest, other_port.manifest_digest);

        let strict_manifest =
            extract_manifest_from_using("minecraft_server::main", &decls, SpectrePolicy::Strict)
                .expect("strict spectre manifest succeeds");
        assert_ne!(manifest.manifest_digest, strict_manifest.manifest_digest);

        // Reject duplicate capabilities loudly.
        assert_eq!(
            extract_manifest_from_using(
                "main",
                &[UsingCapDecl::Actors, UsingCapDecl::Actors],
                SpectrePolicy::Slh,
            ),
            Err(ManifestError::DuplicateCapability {
                kind: CapabilityKind::Actors,
            })
        );
        assert_eq!(
            extract_manifest_from_using(
                "main",
                &[
                    UsingCapDecl::TcpListen { port: 25565 },
                    UsingCapDecl::TcpListen { port: 8080 },
                ],
                SpectrePolicy::Slh,
            ),
            Err(ManifestError::DuplicateCapability {
                kind: CapabilityKind::TcpListen,
            })
        );

        // Reject port 0 on TcpListen loudly.
        assert_eq!(
            extract_manifest_from_using(
                "main",
                &[UsingCapDecl::TcpListen { port: 0 }],
                SpectrePolicy::Slh,
            ),
            Err(ManifestError::InvalidTcpListenPort { port: 0 })
        );

        // Reject zero-capacity BlockVolume loudly.
        assert_eq!(
            extract_manifest_from_using(
                "main",
                &[UsingCapDecl::BlockVolume { max_blocks: 0 }],
                SpectrePolicy::Slh,
            ),
            Err(ManifestError::ZeroBlockVolumeCapacity)
        );

        // Reject forbidden ambient capabilities (`Fs`, `RawThreads`, `RawClock`) loudly!
        assert_eq!(
            extract_manifest_from_using("main", &[UsingCapDecl::Fs], SpectrePolicy::Slh),
            Err(ManifestError::ForbiddenAmbientCapability {
                cap: ForbiddenAmbientCap::Fs,
            })
        );
        assert_eq!(
            extract_manifest_from_using("main", &[UsingCapDecl::RawThreads], SpectrePolicy::Slh),
            Err(ManifestError::ForbiddenAmbientCapability {
                cap: ForbiddenAmbientCap::RawThreads,
            })
        );
        assert_eq!(
            extract_manifest_from_using("main", &[UsingCapDecl::RawClock], SpectrePolicy::Slh),
            Err(ManifestError::ForbiddenAmbientCapability {
                cap: ForbiddenAmbientCap::RawClock,
            })
        );

        // Reject empty or invalid entry symbols loudly.
        assert_eq!(
            extract_manifest_from_using("", &decls, SpectrePolicy::Slh),
            Err(ManifestError::EmptyEntrySymbol)
        );
        assert_eq!(
            extract_manifest_from_using("bad entry", &decls, SpectrePolicy::Slh),
            Err(ManifestError::InvalidEntrySymbol)
        );

        // Full capability set covers all 12 allowed serverless capabilities cleanly.
        let all_decls = [
            UsingCapDecl::Alloc,
            UsingCapDecl::Actors,
            UsingCapDecl::TcpListen { port: 25565 },
            UsingCapDecl::Tcp,
            UsingCapDecl::Http,
            UsingCapDecl::Kv,
            UsingCapDecl::BlockVolume { max_blocks: 4096 },
            UsingCapDecl::Gpu,
            UsingCapDecl::GpuRayTracing,
            UsingCapDecl::inbox("WorldMsg"),
            UsingCapDecl::Timer,
            UsingCapDecl::WaitSet,
        ];
        let full =
            extract_manifest_from_using("full_app::main", &all_decls, SpectrePolicy::Strict)
                .expect("all 12 serverless capabilities extract cleanly");
        assert_eq!(full.capability_count(), 12);
        assert!(full.has_alloc());
        assert!(full.has_actors());
        assert!(full.has_tcp_listen());
        assert!(full.has_tcp());
        assert!(full.has_http());
        assert!(full.has_kv());
        assert!(full.has_block_volume());
        assert!(full.has_gpu());
        assert!(full.has_gpu_ray_tracing());
        assert!(full.has_inbox());
        assert!(full.has_timer());
        assert!(full.has_wait_set());
        assert_eq!(full.tcp_listen_port, Some(25565));
        assert_eq!(full.block_volume_max_blocks, Some(4096));
        assert_eq!(full.inbox_msg_type_digest, Some(inbox_msg_type_digest("WorldMsg")));
    }

    #[test]
    fn extract_manifest_for_three_primitive_actor_model() {
        // `fn main() using (tcp: TcpListen<25565>, actors: Actors, inbox: Inbox<WorldMsg>, timer: Timer)`
        let decls = [
            UsingCapDecl::TcpListen { port: 25565 },
            UsingCapDecl::Actors,
            UsingCapDecl::inbox("WorldMsg"),
            UsingCapDecl::Timer,
        ];
        let manifest =
            extract_manifest_from_using("world_shard::main", &decls, SpectrePolicy::Slh)
                .expect("3-primitive actor manifest extracts cleanly");

        assert_eq!(
            manifest.capability_mask,
            CAP_TCP_LISTEN | CAP_ACTORS | CAP_INBOX | CAP_TIMER
        );
        assert_eq!(manifest.tcp_listen_port, Some(25565));
        assert_eq!(
            manifest.inbox_msg_type_digest,
            Some(inbox_msg_type_digest("WorldMsg"))
        );
        assert!(manifest.has_tcp_listen());
        assert!(manifest.has_actors());
        assert!(manifest.has_inbox());
        assert!(manifest.has_timer());
        assert!(!manifest.has_wait_set());
        assert_eq!(manifest.capability_count(), 4);

        // Permuting declaration order yields the exact same manifest and digest.
        let permuted = [
            UsingCapDecl::Timer,
            UsingCapDecl::inbox("WorldMsg"),
            UsingCapDecl::Actors,
            UsingCapDecl::TcpListen { port: 25565 },
        ];
        let manifest_perm =
            extract_manifest_from_using("world_shard::main", &permuted, SpectrePolicy::Slh)
                .expect("permuted manifest extracts cleanly");
        assert_eq!(manifest, manifest_perm);
        assert_eq!(manifest.manifest_digest, manifest_perm.manifest_digest);

        // Changing Inbox<M> message type changes manifest_digest deterministically.
        let other_msg = extract_manifest_from_using(
            "world_shard::main",
            &[
                UsingCapDecl::TcpListen { port: 25565 },
                UsingCapDecl::Actors,
                UsingCapDecl::inbox("ChunkMsg"),
                UsingCapDecl::Timer,
            ],
            SpectrePolicy::Slh,
        )
        .expect("different inbox message type extracts cleanly");
        assert_ne!(manifest.manifest_digest, other_msg.manifest_digest);

        // WaitSet + BlockVolume + Gpu also combine cleanly.
        let waitset_manifest = extract_manifest_from_using(
            "world_shard::worker",
            &[
                UsingCapDecl::WaitSet,
                UsingCapDecl::Tcp,
                UsingCapDecl::BlockVolume { max_blocks: 8192 },
                UsingCapDecl::Gpu,
            ],
            SpectrePolicy::Strict,
        )
        .expect("WaitSet + Tcp + BlockVolume + Gpu manifest succeeds");
        assert!(waitset_manifest.has_wait_set());
        assert!(waitset_manifest.has_tcp());
        assert!(waitset_manifest.has_block_volume());
        assert!(waitset_manifest.has_gpu());
        assert_eq!(waitset_manifest.block_volume_max_blocks, Some(8192));

        // Reject empty Inbox message type, duplicate Timer/WaitSet/Inbox, and forbidden RawClock.
        assert_eq!(
            extract_manifest_from_using("main", &[UsingCapDecl::inbox("")], SpectrePolicy::Slh),
            Err(ManifestError::EmptyInboxMessageType)
        );
        assert_eq!(
            extract_manifest_from_using(
                "main",
                &[UsingCapDecl::Timer, UsingCapDecl::Timer],
                SpectrePolicy::Slh,
            ),
            Err(ManifestError::DuplicateCapability {
                kind: CapabilityKind::Timer,
            })
        );
        assert_eq!(
            extract_manifest_from_using(
                "main",
                &[UsingCapDecl::WaitSet, UsingCapDecl::WaitSet],
                SpectrePolicy::Slh,
            ),
            Err(ManifestError::DuplicateCapability {
                kind: CapabilityKind::WaitSet,
            })
        );
        assert_eq!(
            extract_manifest_from_using(
                "main",
                &[UsingCapDecl::inbox("A"), UsingCapDecl::inbox("B")],
                SpectrePolicy::Slh,
            ),
            Err(ManifestError::DuplicateCapability {
                kind: CapabilityKind::Inbox,
            })
        );
        assert_eq!(
            extract_manifest_from_using(
                "main",
                &[UsingCapDecl::Timer, UsingCapDecl::RawClock],
                SpectrePolicy::Slh,
            ),
            Err(ManifestError::ForbiddenAmbientCapability {
                cap: ForbiddenAmbientCap::RawClock,
            })
        );
    }

    fn field_desc(name: &str, offset: u32, type_tag: StateFieldTypeTag) -> StateFieldDesc {
        StateFieldDesc {
            name: FieldName::new(name).expect("valid test field name"),
            offset,
            size: type_tag.expected_size(),
            align: type_tag.min_align(),
            type_tag,
        }
    }

    #[test]
    fn verified_hot_safepoint_for_world_shard_and_v1_to_v2_schema_diff() {
        assert!(is_hot_loop_attr(HOT_LOOP_ATTR_NAME));
        assert!(is_hot_loop_attr("hot_loop"));
        assert!(!is_hot_loop_attr("blaze::pure"));

        // V1 persistent `WorldShard` state across `#[blaze::hot_loop]`:
        //   0..8:   tick_counter: u64
        //   8..12:  schema_version: u32
        //   12..16: chunks_root: RelPtr (32-bit offset into persistent TenantMemorySlice heap!)
        //   16..48: world_seed: [u8; 32]
        //   48..52: active_players: u32
        //   total aligned to 8: 56 bytes
        let v1_live = [
            SafepointLiveKind::PersistentField(field_desc("world_seed", 16, StateFieldTypeTag::Bytes32)),
            SafepointLiveKind::PersistentField(field_desc("tick_counter", 0, StateFieldTypeTag::U64)),
            SafepointLiveKind::PersistentField(field_desc("chunks_root", 12, StateFieldTypeTag::RelPtr)),
            SafepointLiveKind::PersistentField(field_desc("schema_version", 8, StateFieldTypeTag::U32)),
            SafepointLiveKind::PersistentField(field_desc("active_players", 48, StateFieldTypeTag::U32)),
        ];
        let v1_sp = HotLoopSafepoint {
            fn_symbol: "world_shard::run_actor",
            loop_ordinal: 0,
            suspend_kind: SuspendKind::HotLoopTop,
            state_bytes: 56,
            state_align: 8,
            live_across: &v1_live,
        };

        let verified_v1 = verify_hot_safepoint_sound(&v1_sp)
            .expect("clean persistent WorldShard safepoint passes soundness proof");
        let verified_v1_again = verify_hot_safepoint_sound(&v1_sp)
            .expect("second verification is byte-for-byte deterministic");

        assert_eq!(verified_v1.safepoint_id(), verified_v1_again.safepoint_id());
        assert_eq!(verified_v1.state_schema_hash(), verified_v1_again.state_schema_hash());
        assert_eq!(verified_v1.state_bytes(), 56);
        assert_eq!(verified_v1.state_align(), 8);
        assert_eq!(verified_v1.fields().len(), 5);

        // Fields must be sorted canonically by offset regardless of input order.
        assert_eq!(verified_v1.fields()[0].name.as_str(), "tick_counter");
        assert_eq!(verified_v1.fields()[0].offset, 0);
        assert_eq!(verified_v1.fields()[1].name.as_str(), "schema_version");
        assert_eq!(verified_v1.fields()[1].offset, 8);
        assert_eq!(verified_v1.fields()[2].name.as_str(), "chunks_root");
        assert_eq!(verified_v1.fields()[2].offset, 12);
        assert_eq!(verified_v1.fields()[3].name.as_str(), "world_seed");
        assert_eq!(verified_v1.fields()[3].offset, 16);
        assert_eq!(verified_v1.fields()[4].name.as_str(), "active_players");
        assert_eq!(verified_v1.fields()[4].offset, 48);

        // Tags 1..=5 match blaze-server/crates/host-core/src/schema.rs bit-for-bit.
        assert_eq!(StateFieldTypeTag::U64.tag_id(), 1);
        assert_eq!(StateFieldTypeTag::I64.tag_id(), 2);
        assert_eq!(StateFieldTypeTag::U32.tag_id(), 3);
        assert_eq!(StateFieldTypeTag::Bool.tag_id(), 4);
        assert_eq!(StateFieldTypeTag::Bytes32.tag_id(), 5);

        // V2 schema evolution: keeps `tick_counter` in place (offset 0), reorders `chunks_root`
        // (12 -> 8) & `world_seed` (16 -> 24), drops `active_players`, adds `weather_ticks: u64` (offset 16).
        let v2_live = [
            SafepointLiveKind::PersistentField(field_desc("tick_counter", 0, StateFieldTypeTag::U64)),
            SafepointLiveKind::PersistentField(field_desc("chunks_root", 8, StateFieldTypeTag::RelPtr)),
            SafepointLiveKind::PersistentField(field_desc("schema_version", 12, StateFieldTypeTag::U32)),
            SafepointLiveKind::PersistentField(field_desc("weather_ticks", 16, StateFieldTypeTag::U64)),
            SafepointLiveKind::PersistentField(field_desc("world_seed", 24, StateFieldTypeTag::Bytes32)),
        ];
        let v2_sp = HotLoopSafepoint {
            fn_symbol: "world_shard::run_actor",
            loop_ordinal: 0,
            suspend_kind: SuspendKind::HotLoopTop,
            state_bytes: 56,
            state_align: 8,
            live_across: &v2_live,
        };
        let verified_v2 = verify_hot_safepoint_sound(&v2_sp)
            .expect("V2 WorldShard safepoint passes soundness proof");
        assert_ne!(verified_v1.state_schema_hash(), verified_v2.state_schema_hash());

        let diff = diff_safepoint_schemas(verified_v1.record(), verified_v2.record());
        assert!(diff.is_compatible());
        assert_eq!(diff.preserved_in_place, 1); // tick_counter @ 0
        assert_eq!(diff.reordered_fields, 3); // chunks_root, schema_version, world_seed
        assert_eq!(diff.added_fields, 1); // weather_ticks
        assert_eq!(diff.removed_fields, 1); // active_players
        assert_eq!(diff.incompatible_fields, 0);

        // Incompatible V3 where `tick_counter` changes from u64 to Bytes32 is flagged loudly!
        let v3_bad_live = [
            SafepointLiveKind::PersistentField(field_desc("tick_counter", 0, StateFieldTypeTag::Bytes32)),
        ];
        let v3_bad = verify_hot_safepoint_sound(&HotLoopSafepoint {
            fn_symbol: "world_shard::run_actor",
            loop_ordinal: 0,
            suspend_kind: SuspendKind::HotLoopTop,
            state_bytes: 32,
            state_align: 8,
            live_across: &v3_bad_live,
        })
        .expect("standalone V3 layout is valid");
        let bad_diff = diff_safepoint_schemas(verified_v2.record(), v3_bad.record());
        assert!(!bad_diff.is_compatible());
        assert_eq!(bad_diff.incompatible_fields, 1);

        // Rule-74 proof consumption: build_hot_safepoint_table consumes VerifiedHotSafepoints and
        // produces a canonical order-independent table + digest.
        let v1_id = verified_v1.safepoint_id();
        let v2_id = verified_v2.safepoint_id();
        let table_ab = build_hot_safepoint_table([verified_v1.clone(), verified_v2.clone()])
            .expect("table builds from verified safepoints");
        let table_ba = build_hot_safepoint_table([verified_v2, verified_v1])
            .expect("reversed order builds identical canonical table");
        assert_eq!(table_ab, table_ba);
        assert_eq!(table_ab.table_digest, table_ba.table_digest);
        assert_eq!(table_ab.records.len(), 2);
        assert!(table_ab.find(v1_id).is_some());
        assert!(table_ab.find(v2_id).is_some());

        // Duplicate safepoint_id in one table is refused loudly.
        assert_eq!(
            build_hot_safepoint_table([verified_v1_again.clone(), verified_v1_again]),
            Err(HotSafepointError::DuplicateSafepointId { safepoint_id: v1_id })
        );
    }

    #[test]
    fn verify_hot_safepoint_sound_rejects_unsafe_live_kinds_and_invalid_layouts() {
        let ok_field = SafepointLiveKind::PersistentField(field_desc(
            "tick_counter",
            0,
            StateFieldTypeTag::U64,
        ));

        // 1. Rejects HostStackRef across `#[blaze::hot_loop]` safepoint.
        let live_host_ref = [ok_field, SafepointLiveKind::HostStackRef { local_id: 7 }];
        assert_eq!(
            verify_hot_safepoint_sound(&HotLoopSafepoint {
                fn_symbol: "world_shard::run",
                loop_ordinal: 0,
                suspend_kind: SuspendKind::HotLoopTop,
                state_bytes: 8,
                state_align: 8,
                live_across: &live_host_ref,
            }),
            Err(HotSafepointError::HostStackRefAcrossSafepoint { local_id: 7 })
        );

        // 2. Rejects unconsumed InFlightLinearResource (e.g., leased io_uring buffer).
        let live_linear = [
            ok_field,
            SafepointLiveKind::InFlightLinearResource { resource_id: 42 },
        ];
        assert_eq!(
            verify_hot_safepoint_sound(&HotLoopSafepoint {
                fn_symbol: "world_shard::run",
                loop_ordinal: 0,
                suspend_kind: SuspendKind::HotLoopTop,
                state_bytes: 8,
                state_align: 8,
                live_across: &live_linear,
            }),
            Err(HotSafepointError::InFlightLinearResourceAcrossSafepoint { resource_id: 42 })
        );

        // 3. Rejects NestedCancellingSelect (must use Inbox<M> or passive WaitSet!).
        let live_select = [
            ok_field,
            SafepointLiveKind::NestedCancellingSelect { branch_count: 3 },
        ];
        assert_eq!(
            verify_hot_safepoint_sound(&HotLoopSafepoint {
                fn_symbol: "world_shard::run",
                loop_ordinal: 0,
                suspend_kind: SuspendKind::HotLoopTop,
                state_bytes: 8,
                state_align: 8,
                live_across: &live_select,
            }),
            Err(HotSafepointError::NestedCancellingSelectAcrossSafepoint { branch_count: 3 })
        );

        // 4. Rejects arbitrary mid-function SuspendKind::LinearStep as a hot-reload safepoint.
        assert_eq!(
            verify_hot_safepoint_sound(&HotLoopSafepoint {
                fn_symbol: "world_shard::run",
                loop_ordinal: 2,
                suspend_kind: SuspendKind::LinearStep,
                state_bytes: 8,
                state_align: 8,
                live_across: &[ok_field],
            }),
            Err(HotSafepointError::NotHotLoopTop { loop_ordinal: 2 })
        );

        // 5. Rejects overlapping persistent fields loudly.
        let overlapping = [
            SafepointLiveKind::PersistentField(field_desc("a", 0, StateFieldTypeTag::U64)),
            SafepointLiveKind::PersistentField(field_desc("b", 4, StateFieldTypeTag::U32)),
        ];
        assert_eq!(
            verify_hot_safepoint_sound(&HotLoopSafepoint {
                fn_symbol: "world_shard::run",
                loop_ordinal: 0,
                suspend_kind: SuspendKind::HotLoopTop,
                state_bytes: 8,
                state_align: 8,
                live_across: &overlapping,
            }),
            Err(HotSafepointError::OverlappingFields {
                first: FieldName::new("a").unwrap(),
                second: FieldName::new("b").unwrap(),
            })
        );

        // 6. Rejects duplicate persistent field names loudly.
        let duplicate_names = [
            SafepointLiveKind::PersistentField(field_desc("tick", 0, StateFieldTypeTag::U64)),
            SafepointLiveKind::PersistentField(field_desc("tick", 8, StateFieldTypeTag::U64)),
        ];
        assert_eq!(
            verify_hot_safepoint_sound(&HotLoopSafepoint {
                fn_symbol: "world_shard::run",
                loop_ordinal: 0,
                suspend_kind: SuspendKind::HotLoopTop,
                state_bytes: 16,
                state_align: 8,
                live_across: &duplicate_names,
            }),
            Err(HotSafepointError::DuplicateFieldName {
                name: FieldName::new("tick").unwrap(),
            })
        );
    }
}
