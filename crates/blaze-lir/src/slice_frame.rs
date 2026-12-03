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

static SLICE_FRAME_LAYOUT_DOMAIN: Domain = Domain::new("blaze serverless slice frame layout v1");
static ENTRY_SYMBOL_DOMAIN: Domain = Domain::new("blaze serverless entry symbol v1");
static CAPABILITY_MANIFEST_DOMAIN: Domain = Domain::new("blaze serverless capability manifest v1");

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
        let points_len = usize::try_from(layout.points).unwrap_or(usize::MAX);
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

    let points_len = usize::try_from(layout.points).unwrap_or(0);
    let sp_ids = layout
        .suspend_point_ids
        .get(..points_len)
        .unwrap_or(&layout.suspend_point_ids);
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
    /// Forbidden ambient host filesystem capability (`using fs: Fs`) — always refused loudly.
    Fs,
    /// Forbidden ambient OS threads / shared-memory concurrency (`using threads: RawThreads`) — always refused loudly.
    RawThreads,
    /// Forbidden ambient high-resolution wall/cycle clock (`using clock: RawClock`) — always refused loudly.
    RawClock,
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
/// `BlockVolume { max_blocks: 0 }`, invalid entry symbols, or forbidden ambient capabilities
/// (`Fs`, `RawThreads`, `RawClock`).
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
        spectre,
    );

    Ok(TenantCapabilityManifest {
        version: MANIFEST_VERSION,
        entry_symbol_digest,
        capability_mask,
        tcp_listen_port,
        block_volume_max_blocks,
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
        .field(KeyField::new(6), &spectre_byte);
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
                .field("spectre_policy", &self.spectre_policy)
                .field("manifest_digest", &self.manifest_digest)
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

        // Full capability set covers all 9 allowed serverless capabilities cleanly.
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
        ];
        let full =
            extract_manifest_from_using("full_app::main", &all_decls, SpectrePolicy::Strict)
                .expect("all 9 serverless capabilities extract cleanly");
        assert_eq!(full.capability_count(), 9);
        assert!(full.has_alloc());
        assert!(full.has_actors());
        assert!(full.has_tcp_listen());
        assert!(full.has_tcp());
        assert!(full.has_http());
        assert!(full.has_kv());
        assert!(full.has_block_volume());
        assert!(full.has_gpu());
        assert!(full.has_gpu_ray_tracing());
        assert_eq!(full.tcp_listen_port, Some(25565));
        assert_eq!(full.block_volume_max_blocks, Some(4096));
    }
}
