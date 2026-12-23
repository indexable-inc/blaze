//! `BZWC01`: Blaze's ONE unified structured wire codec for SoA `ZIR`/`AIR` columns, `CodeRecord`
//! machine code, and zero-copy `blaze-format` (`BLAZEV2\0`) store records.
//!
//! Exploits exact Blaze payload structure before entropy coding so both wire ratio and decode
//! throughput beat generic byte-stream compressors (e.g., monolithic Zstd):
//! - [`PayloadKind::MonotonicU32`] / [`PayloadKind::MonotonicU64`] (spans, offsets, line tables):
//!   FastLanes-style 128-element block delta + bit-packing (`min_delta` + minimal `bit_width`,
//!   zero pointer chasing, zero heap scratch during decode).
//! - [`PayloadKind::SymbolIds`] (`DefId`, `TypeId`, `ItemKey` refs): sorted unique dictionary
//!   (itself FastLanes delta-packed) + dense `ceil(log2(dict_len))`-bit code indices.
//! - [`PayloadKind::Aarch64Code`] (`CodeRecord` ARM64 machine code): reversible AArch64 BCJ
//!   normalization for PC-relative `B`/`BL` (26-bit signed word offset) and `ADRP` (21-bit signed
//!   4 KiB page offset) + 4-byte instruction-lane transpose into 4 homogeneous byte planes +
//!   4-way interleaved rANS / LZ+rANS.
//! - [`PayloadKind::X86_64Code`] (`CodeRecord` x86-64 machine code): reversible `E8`/`E9`
//!   `CALL`/`JMP` relative-target BCJ normalization + 4-way interleaved rANS / LZ+rANS.
//! - [`PayloadKind::Tags`] / [`PayloadKind::RawBytes`] (IR opcodes, strings, homogeneous records):
//!   4-way interleaved 12-bit rANS (Jarek Duda's ANS) and compact LZ77+rANS, with automatic
//!   uncompressed [`Method::Raw`] passthrough on incompressible payloads so worst-case expansion
//!   is bounded strictly by the fixed 56-byte header.
//!
//! # Security & Verify-Once (Rule 74)
//!
//! Every `BZWC01` frame carries its exact declared `uncompressed_len` (`u64`) and a 32-byte BLAKE3
//! digest covering `(payload_kind, uncompressed_len, raw_bytes)`. [`decode_payload`] and
//! [`decode_record`] enforce the caller's `max_decoded_bytes` bound BEFORE allocating any output
//! or scratch buffers and verify the BLAKE3 integrity digest ONCE on decode; on any failure,
//! output buffers are cleared so unverified bytes are never returned.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![blaze::wire_codec_impl]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_format_core::derive_record::usize_to_u64;
use blaze_ids::{ContentId, Hasher};
use blaze_own::blaze_int::{Int, idx};
use blaze_own::{Alloc, AllocFailure, Erased, Vec, cap, swap_linear};

use crate::{AlignedIn, FormatError, Record, open};

/// Unified wire codec magic (`BZWC01`).
pub const MAGIC: [u8; 6] = *b"BZWC01";
/// Unified wire codec format version.
pub const VERSION: u16 = 1;
/// Fixed header size in bytes:
/// `[0..6] magic`, `[6..8] version`, `[8] payload_kind`, `[9] method`, `[10] flags`,
/// `[11] reserved`, `[12..16] reserved2`, `[16..24] uncompressed_len`, `[24..56] blake3_digest`.
pub const HEADER_LEN: usize = 56;
/// Domain separation tag for the 32-byte BLAKE3 integrity digest.
pub const DIGEST_DOMAIN: &str = "blaze-format wire_codec BZWC01 v1";

/// Transform flag: body carries 4-byte instruction-lane transposed + AArch64 BCJ-normalized code.
pub const FLAG_AARCH64_BCJ_TRANSPOSE: u8 = 1 << 0;
/// Transform flag: body carries x86-64 `E8`/`E9` BCJ-normalized code.
pub const FLAG_X86_64_BCJ: u8 = 1 << 1;
/// Transform flag: [`Method::FastLanesDelta`] encodes 64-bit elements (`u64`) rather than `u32`.
pub const FLAG_MONOTONIC_U64: u8 = 1 << 2;
/// Mask of all defined flag bits.
const FLAGS_KNOWN: u8 = FLAG_AARCH64_BCJ_TRANSPOSE | FLAG_X86_64_BCJ | FLAG_MONOTONIC_U64;

/// FastLanes block width (elements per delta + bit-pack block).
const FASTLANES_BLOCK: usize = 128;
/// Maximum dictionary entries for [`Method::DictBitPack`] (`ceil(log2(65536)) = 16` bits).
const DICT_MAX_LEN: usize = 65_536;

// Canonical 4-way interleaved 12-bit rANS parameters.
const RANS_SCALE: u32 = 12;
const RANS_TOTAL: u32 = 1 << RANS_SCALE;
const RANS_LOWER: u32 = 1 << 15;
const RANS_UPPER: u32 = RANS_LOWER << 16;
const RANS_LANES: usize = 4;

// Compact LZ77 parameters for `Method::LzRans4`.
const LZ_HASH_BITS: u32 = 12;
const LZ_HASH_SIZE: usize = 1 << LZ_HASH_BITS;
const LZ_MIN_MATCH: usize = 4;
const LZ_MAX_OFFSET: usize = 65_535;
const LZ_SUBSTREAM_COUNT: usize = 5;
const LZ_SUBSTREAM_HDR_BYTES: usize = 9; // raw_len: u32 + wire_len: u32 + is_rans: u8

/// Schema-level payload family guiding pre-entropy transforms.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum PayloadKind {
    /// Monotonic or low-delta little-endian `u32` columns (spans, offsets, line tables).
    MonotonicU32 = 0,
    /// Monotonic or low-delta little-endian `u64` columns (file offsets, wide spans).
    MonotonicU64 = 1,
    /// Repeated dense `u32` symbol/entity IDs (`DefId`, `TypeId`, `ItemKey` refs).
    SymbolIds = 2,
    /// AArch64 (`CodeRecord`) machine code (fixed 32-bit instructions).
    Aarch64Code = 3,
    /// x86-64 (`CodeRecord`) machine code (`E8`/`E9` relative `CALL`/`JMP` normalization).
    X86_64Code = 4,
    /// Compact IR tags, opcodes, or homogeneous enum tag streams.
    Tags = 5,
    /// General structured records, strings, or arbitrary byte blobs.
    RawBytes = 6,
}

impl PayloadKind {
    pub const fn to_byte(self) -> u8 {
        match self {
            Self::MonotonicU32 => 0,
            Self::MonotonicU64 => 1,
            Self::SymbolIds => 2,
            Self::Aarch64Code => 3,
            Self::X86_64Code => 4,
            Self::Tags => 5,
            Self::RawBytes => 6,
        }
    }

    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::MonotonicU32),
            1 => Some(Self::MonotonicU64),
            2 => Some(Self::SymbolIds),
            3 => Some(Self::Aarch64Code),
            4 => Some(Self::X86_64Code),
            5 => Some(Self::Tags),
            6 => Some(Self::RawBytes),
            _ => None,
        }
    }
}

/// Concrete encoding method chosen for a `BZWC01` frame body.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum Method {
    /// Uncompressed passthrough (incompressible or tiny payload).
    Raw = 0,
    /// FastLanes 128-element block delta + bit-packing (`u32`, or `u64` with [`FLAG_MONOTONIC_U64`]).
    FastLanesDelta = 1,
    /// Sorted delta-packed `u32` dictionary + dense `ceil(log2(dict_len))`-bit code indices.
    DictBitPack = 2,
    /// 4-way interleaved 12-bit rANS (optionally after BCJ/transpose indicated by `flags`).
    Rans4 = 3,
    /// Compact LZ77 (4-stream split) + 4-way interleaved 12-bit rANS (optionally after BCJ/transpose).
    LzRans4 = 4,
}

impl Method {
    pub const fn to_byte(self) -> u8 {
        match self {
            Self::Raw => 0,
            Self::FastLanesDelta => 1,
            Self::DictBitPack => 2,
            Self::Rans4 => 3,
            Self::LzRans4 => 4,
        }
    }

    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Raw),
            1 => Some(Self::FastLanesDelta),
            2 => Some(Self::DictBitPack),
            3 => Some(Self::Rans4),
            4 => Some(Self::LzRans4),
            _ => None,
        }
    }
}

/// Parsed `BZWC01` frame header (56 bytes, validated without allocating).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WireHeader {
    pub kind: PayloadKind,
    pub method: Method,
    pub flags: u8,
    pub uncompressed_len: u64,
    pub digest: ContentId,
}

/// Summary returned by [`encode_payload`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EncodedMeta {
    pub kind: PayloadKind,
    pub method: Method,
    pub flags: u8,
    pub raw_len: usize,
    pub wire_len: usize,
    pub digest: ContentId,
}

/// Typed failure encoding or decoding a `BZWC01` wire frame.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum WireCodecError {
    /// Input bytes did not start with `BZWC01`.
    BadMagic { found: [u8; 6] },
    /// Frame format version is not supported by this blaze.
    UnsupportedVersion { found: u16, wanted: u16 },
    /// Declared uncompressed length (or sub-field length) exceeded caller limit BEFORE allocation.
    TooLarge { what: &'static str, len: u64, most: u64 },
    /// Frame framing, bit-packing, dictionary, LZ77 stream, or rANS state failed validation.
    Malformed { what: &'static str, at: u64 },
    /// Decoded payload failed the 32-byte BLAKE3 integrity check.
    DigestMismatch { claimed: ContentId, computed: ContentId },
    /// Decoded bytes failed `blaze-format` `Record` validation (`decode_typed_record`).
    Format(FormatError),
    /// Allocator refused an allocation.
    Alloc(AllocFailure),
}

blaze_own::enum_from!(WireCodecError { Format(FormatError), Alloc(AllocFailure) });

impl fmt::Display for WireCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadMagic { found } => write!(f, "BZWC01 wire codec: expected magic `BZWC01`, found {found:?}"),
            Self::UnsupportedVersion { found, wanted } => {
                write!(f, "BZWC01 wire codec: unsupported version {found}, expected {wanted}")
            }
            Self::TooLarge { what, len, most } => {
                write!(f, "BZWC01 wire codec: {what} is {len} bytes, exceeds limit {most}")
            }
            Self::Malformed { what, at } => write!(f, "BZWC01 wire codec malformed at byte {at}: {what}"),
            Self::DigestMismatch { claimed, computed } => {
                write!(f, "BZWC01 wire codec BLAKE3 digest mismatch: claimed {claimed}, computed {computed}")
            }
            Self::Format(err) => write!(f, "BZWC01 wire codec record format invalid: {err}"),
            Self::Alloc(err) => write!(f, "BZWC01 wire codec allocation failed: {err}"),
        }
    }
}

impl core::error::Error for WireCodecError {}

/// Compute the canonical 32-byte BLAKE3 integrity digest of a payload under [`DIGEST_DOMAIN`].
///
/// Binds `kind`, exact byte length, and every payload byte so tampering with either the payload
/// kind or any payload byte is detected in a single BLAKE3 pass.
pub fn payload_digest(kind: PayloadKind, raw: &[u8]) -> ContentId {
    let mut hasher = Hasher::new(DIGEST_DOMAIN);
    let len = usize_to_u64(raw.len());
    hasher.update(&[kind.to_byte()]).update(&len.to_le_bytes()).update(raw);
    hasher.finish()
}

fn digest_eq(left: &ContentId, right: &ContentId) -> bool {
    left.0.iter().zip(&right.0).fold(0u8, |diff, (a, b)| diff | (a ^ b)) == 0
}

impl WireHeader {
    fn verify_digest(&self, raw: &[u8]) -> Result<(), WireCodecError> {
        let computed = payload_digest(self.kind, raw);
        if !digest_eq(&computed, &self.digest) {
            return Err(WireCodecError::DigestMismatch { claimed: self.digest, computed });
        }
        Ok(())
    }

    fn decoded_len(&self, limit: u64) -> Result<usize, WireCodecError> {
        let most = limit.min(usize_to_u64(isize::MAX.cast_unsigned()));
        let error = WireCodecError::TooLarge {
            what: "declared uncompressed payload",
            len: self.uncompressed_len,
            most,
        };
        match usize::try_from(self.uncompressed_len) {
            Ok(len) if self.uncompressed_len <= most => Ok(len),
            Ok(_) | Err(_) => Err(error),
        }
    }
}

/// Encode the length beyond what the token holds inline. Keep the full run
/// length for diagnostics, including when only the excess goes on the wire.
fn wire_len32(what: &'static str, len: usize, inline: usize) -> Result<u32, WireCodecError> {
    let Ok(value) = u32::try_from(len.saturating_sub(inline)) else {
        return Err(WireCodecError::TooLarge {
            what,
            len: usize_to_u64(len),
            most: usize_to_u64(inline) + u64::from(u32::MAX),
        });
    };
    Ok(value)
}

/// Binds the checked magic, version, method and flags to their original frame.
/// The decoded size limit and payload digest are separate obligations.
#[derive(Clone, Copy, Debug)]
struct VerifiedWireHeader<'a> {
    header: WireHeader,
    wire: &'a [u8],
}

impl<'a> VerifiedWireHeader<'a> {
    fn parse(wire: &'a [u8]) -> Result<Self, WireCodecError> {
        Ok(Self { header: inspect_header(wire)?, wire })
    }

    fn body(&self) -> &'a [u8] {
        &self.wire[HEADER_LEN..]
    }
}

/// A borrowed code envelope. Only raw frames expose verified bytes without decoding.
#[derive(Clone, Copy, Debug)]
pub struct CheckedCodeFrame<'a> {
    frame: VerifiedWireHeader<'a>,
}

/// Inspect code framing without allocation. Nonempty entropy streams still require
/// decoding to validate stream termination and the digest of the decoded bytes.
pub fn inspect_code_frame(wire: &[u8]) -> Result<CheckedCodeFrame<'_>, WireCodecError> {
    let frame = VerifiedWireHeader::parse(wire)?;
    let header = frame.header;
    match header.kind {
        PayloadKind::Aarch64Code | PayloadKind::X86_64Code => {}
        PayloadKind::MonotonicU32 | PayloadKind::MonotonicU64 | PayloadKind::SymbolIds
        | PayloadKind::Tags | PayloadKind::RawBytes => {
            return Err(WireCodecError::Malformed { what: "expected a code payload", at: 8 });
        }
    }
    let body = frame.body();
    match header.method {
        Method::Raw => {
            if u64::try_from(body.len()) != Ok(header.uncompressed_len) {
                return Err(WireCodecError::Malformed {
                    what: "Raw body length disagrees with uncompressed_len",
                    at: usize_to_u64(HEADER_LEN),
                });
            }
            header.verify_digest(body)?;
        }
        Method::Rans4 | Method::LzRans4 => {
            if header.uncompressed_len == 0 {
                if header.method == Method::LzRans4 || !body.is_empty() {
                    return Err(WireCodecError::Malformed { what: "invalid empty code stream", at: 16 });
                }
                header.verify_digest(body)?;
            } else if body.is_empty() {
                return Err(WireCodecError::Malformed { what: "missing code stream", at: usize_to_u64(HEADER_LEN) });
            } else if digest_eq(&header.digest, &ContentId([0; 32])) {
                return Err(WireCodecError::Malformed { what: "missing code digest", at: 24 });
            }
        }
        Method::FastLanesDelta | Method::DictBitPack => {
            return Err(WireCodecError::Malformed { what: "invalid code method", at: 9 });
        }
    }
    Ok(CheckedCodeFrame { frame })
}

impl<'a> CheckedCodeFrame<'a> {
    pub fn header(&self) -> WireHeader {
        self.frame.header
    }

    pub fn wire(&self) -> &'a [u8] {
        self.frame.wire
    }

    /// Encoded bytes, including any transforms applied before compression.
    pub fn body(&self) -> &'a [u8] {
        self.frame.body()
    }

    pub fn is_compressed(&self) -> bool {
        self.header().method != Method::Raw
    }

    pub fn verified_raw_payload(&self) -> Option<&'a [u8]> {
        (!self.is_compressed()).then_some(self.body())
    }

    /// Decode and verify within the supplied limit. Errors leave `out` empty.
    pub fn decode_into(
        &self,
        max_decoded_bytes: u64,
        out: &mut cap::Vec<u8>,
    ) -> Result<WireHeader, WireCodecError> using alloc: Alloc<'_> {
        out.clear();
        // Inspection verified the digest for raw and empty streams.
        if self.is_compressed() && self.header().uncompressed_len != 0 {
            return decode_frame(self.frame, max_decoded_bytes, out, DecodePlant::None);
        }
        self.header().decoded_len(max_decoded_bytes)?;
        out.try_extend_from_slice(self.body())?;
        Ok(self.header())
    }
}

/// Inspect and validate a `BZWC01` header without allocating.
pub fn inspect_header(wire: &[u8]) -> Result<WireHeader, WireCodecError> {
    if wire.len() < HEADER_LEN {
        return Err(WireCodecError::Malformed {
            what: "wire frame shorter than 56-byte BZWC01 header",
            at: usize_to_u64(wire.len()),
        });
    }
    let found_magic: [u8; 6] = [wire[0], wire[1], wire[2], wire[3], wire[4], wire[5]];
    if found_magic != MAGIC {
        return Err(WireCodecError::BadMagic { found: found_magic });
    }
    let version = u16::from_le_bytes([wire[6], wire[7]]);
    if version != VERSION {
        return Err(WireCodecError::UnsupportedVersion { found: version, wanted: VERSION });
    }
    let kind = PayloadKind::from_byte(wire[8])
        .ok_or(WireCodecError::Malformed { what: "unknown payload kind", at: 8 })?;
    let method = Method::from_byte(wire[9])
        .ok_or(WireCodecError::Malformed { what: "unknown codec method", at: 9 })?;
    let flags = wire[10];
    if (flags & !FLAGS_KNOWN) != 0 {
        return Err(WireCodecError::Malformed { what: "unknown transform flag bits set", at: 10 });
    }
    if wire[11] != 0 {
        return Err(WireCodecError::Malformed { what: "non-zero reserved header byte", at: 11 });
    }
    if u32::from_le_bytes([wire[12], wire[13], wire[14], wire[15]]) != 0 {
        return Err(WireCodecError::Malformed { what: "non-zero reserved header word", at: 12 });
    }
    validate_method_flags(kind, method, flags)?;
    let uncompressed_len = u64::from_le_bytes([
        wire[16], wire[17], wire[18], wire[19], wire[20], wire[21], wire[22], wire[23],
    ]);
    let mut digest = [0u8; 32];
    digest.copy_from_slice(&wire[24..56]);
    Ok(WireHeader { kind, method, flags, uncompressed_len, digest: ContentId(digest) })
}

fn validate_method_flags(kind: PayloadKind, method: Method, flags: u8) -> Result<(), WireCodecError> {
    match method {
        Method::Raw => {
            if flags != 0 {
                return Err(WireCodecError::Malformed { what: "Raw method forbids transform flags", at: 10 });
            }
        }
        Method::FastLanesDelta => {
            let allowed = match kind {
                PayloadKind::MonotonicU32 => 0,
                PayloadKind::MonotonicU64 => FLAG_MONOTONIC_U64,
                PayloadKind::SymbolIds
                | PayloadKind::Aarch64Code
                | PayloadKind::X86_64Code
                | PayloadKind::Tags
                | PayloadKind::RawBytes => {
                    return Err(WireCodecError::Malformed {
                        what: "FastLanesDelta method is only valid for MonotonicU32/MonotonicU64",
                        at: 9,
                    });
                }
            };
            if flags != allowed {
                return Err(WireCodecError::Malformed { what: "invalid FastLanesDelta flags", at: 10 });
            }
        }
        Method::DictBitPack => {
            if kind != PayloadKind::SymbolIds || flags != 0 {
                return Err(WireCodecError::Malformed {
                    what: "DictBitPack method is only valid for SymbolIds with zero flags",
                    at: 9,
                });
            }
        }
        Method::Rans4 | Method::LzRans4 => {
            if (flags & FLAG_MONOTONIC_U64) != 0 {
                return Err(WireCodecError::Malformed { what: "FLAG_MONOTONIC_U64 invalid on entropy method", at: 10 });
            }
            if (flags & FLAG_AARCH64_BCJ_TRANSPOSE) != 0 && (flags & FLAG_X86_64_BCJ) != 0 {
                return Err(WireCodecError::Malformed { what: "conflicting BCJ transform flags", at: 10 });
            }
            if (flags & FLAG_AARCH64_BCJ_TRANSPOSE) != 0 && kind != PayloadKind::Aarch64Code {
                return Err(WireCodecError::Malformed { what: "AArch64 BCJ flag requires Aarch64Code kind", at: 10 });
            }
            if (flags & FLAG_X86_64_BCJ) != 0 && kind != PayloadKind::X86_64Code {
                return Err(WireCodecError::Malformed { what: "x86-64 BCJ flag requires X86_64Code kind", at: 10 });
            }
        }
    }
    Ok(())
}

// Write directly into the caller's storage, including the existing blaze-remote
// buffers. Those grow with their own allocator, which may differ from scratch.
trait FrameOutput: core::ops::DerefMut<Target = [u8]> {
    fn clear(&mut self);
    fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_>;
    fn try_extend_from_slice(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> using alloc: Alloc<'_>;
    fn try_resize_zeroed(&mut self, len: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_>;
}

impl<A: Allocator> FrameOutput for Vec<u8, A> {
    fn clear(&mut self) {
        Vec::clear(self);
    }

    fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        Vec::try_reserve(self, additional)
    }

    fn try_extend_from_slice(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        Vec::try_extend_from_slice(self, bytes)
    }

    fn try_resize_zeroed(&mut self, len: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        self.try_reserve(len.saturating_sub(self.len()))?;
        self.resize(len, 0);
        Ok(())
    }
}

impl FrameOutput for cap::Vec<u8> {
    fn clear(&mut self) {
        cap::Vec::clear(self);
    }

    fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        cap::Vec::try_reserve(self, additional)
    }

    fn try_extend_from_slice(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        cap::Vec::try_extend_from_slice(self, bytes)
    }

    fn try_resize_zeroed(&mut self, len: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        self.try_resize(len, 0)
    }
}

/// Encode `raw` with schema-aware transforms and entropy coding into a self-verifying `BZWC01`
/// wire frame in `out` (cleared first).
///
/// Always deterministic (Rule 25). Automatically selects [`Method::Raw`] whenever structured
/// coding would not shrink `raw`, bounding worst-case expansion to [`HEADER_LEN`] (56 bytes).
pub fn encode_payload<A: Allocator + Copy>(
    kind: PayloadKind,
    raw: &[u8],
    out: &mut Vec<u8, A>,
    alloc: A,
) -> Result<EncodedMeta, WireCodecError> {
    let erased = Erased::new(alloc);
    with alloc = erased.handle() { encode_frame(kind, raw, out) }
}

fn encode_frame(
    kind: PayloadKind,
    raw: &[u8],
    out: &mut impl FrameOutput,
) -> Result<EncodedMeta, WireCodecError> using alloc: Alloc<'_> {
    out.clear();
    let digest = payload_digest(kind, raw);
    let raw_len_u64 = usize_to_u64(raw.len());

    // Track the best candidate body that strictly beats raw length.
    let mut best_method = Method::Raw;
    let mut best_flags: u8 = 0;
    let mut best_body = cap::Vec::new();
    let mut cand = cap::Vec::new();

    let consider = |method: Method, flags: u8, body: &mut cap::Vec<u8>, best_method: &mut Method,
                    best_flags: &mut u8, best_body: &mut cap::Vec<u8>| {
        let best_len = if *best_method == Method::Raw { raw.len() } else { best_body.len() };
        if body.len() < best_len {
            *best_method = method;
            *best_flags = flags;
            swap_linear(best_body, body);
        }
        body.clear();
    };

    if !raw.is_empty() {
        match kind {
            PayloadKind::MonotonicU32 => {
                encode_fastlanes_u32(raw, &mut cand)?;
                consider(Method::FastLanesDelta, 0, &mut cand, &mut best_method, &mut best_flags, &mut best_body);
            }
            PayloadKind::MonotonicU64 => {
                encode_fastlanes_u64(raw, &mut cand)?;
                consider(
                    Method::FastLanesDelta,
                    FLAG_MONOTONIC_U64,
                    &mut cand,
                    &mut best_method,
                    &mut best_flags,
                    &mut best_body,
                );
            }
            PayloadKind::SymbolIds => {
                let encoded = encode_dict_bitpack(raw, &mut cand)?;
                if encoded {
                    consider(Method::DictBitPack, 0, &mut cand, &mut best_method, &mut best_flags, &mut best_body);
                }
                rans4_encode_into(raw, &mut cand)?;
                consider(Method::Rans4, 0, &mut cand, &mut best_method, &mut best_flags, &mut best_body);
                lz_rans4_encode(raw, &mut cand)?;
                consider(Method::LzRans4, 0, &mut cand, &mut best_method, &mut best_flags, &mut best_body);
            }
            PayloadKind::Aarch64Code => {
                let mut transformed = cap::Vec::try_from_elem(0u8, raw.len())?;
                transform_aarch64_forward(raw, transformed.as_mut_slice());
                rans4_encode_into(transformed.as_slice(), &mut cand)?;
                consider(
                    Method::Rans4,
                    FLAG_AARCH64_BCJ_TRANSPOSE,
                    &mut cand,
                    &mut best_method,
                    &mut best_flags,
                    &mut best_body,
                );
                lz_rans4_encode(transformed.as_slice(), &mut cand)?;
                consider(
                    Method::LzRans4,
                    FLAG_AARCH64_BCJ_TRANSPOSE,
                    &mut cand,
                    &mut best_method,
                    &mut best_flags,
                    &mut best_body,
                );
            }
            PayloadKind::X86_64Code => {
                let mut transformed = cap::Vec::try_from_slice(raw)?;
                transform_x86_64_forward(transformed.as_mut_slice());
                rans4_encode_into(transformed.as_slice(), &mut cand)?;
                consider(
                    Method::Rans4,
                    FLAG_X86_64_BCJ,
                    &mut cand,
                    &mut best_method,
                    &mut best_flags,
                    &mut best_body,
                );
                lz_rans4_encode(transformed.as_slice(), &mut cand)?;
                consider(
                    Method::LzRans4,
                    FLAG_X86_64_BCJ,
                    &mut cand,
                    &mut best_method,
                    &mut best_flags,
                    &mut best_body,
                );
            }
            PayloadKind::Tags | PayloadKind::RawBytes => {
                rans4_encode_into(raw, &mut cand)?;
                consider(Method::Rans4, 0, &mut cand, &mut best_method, &mut best_flags, &mut best_body);
                lz_rans4_encode(raw, &mut cand)?;
                consider(Method::LzRans4, 0, &mut cand, &mut best_method, &mut best_flags, &mut best_body);
            }
        }
    }

    let body_slice = if best_method == Method::Raw { raw } else { best_body.as_slice() };
    let wire_len = HEADER_LEN.checked_add(body_slice.len()).ok_or(WireCodecError::TooLarge {
        what: "encoded wire frame length",
        len: u64::MAX,
        most: usize_to_u64(usize::MAX),
    })?;

    let mut hdr = [0u8; HEADER_LEN];
    hdr[0..6].copy_from_slice(&MAGIC);
    hdr[6..8].copy_from_slice(&VERSION.to_le_bytes());
    hdr[8] = kind.to_byte();
    hdr[9] = best_method.to_byte();
    hdr[10] = best_flags;
    hdr[16..24].copy_from_slice(&raw_len_u64.to_le_bytes());
    hdr[24..56].copy_from_slice(&digest.0);

    out.try_reserve(wire_len)?;
    out.try_extend_from_slice(&hdr)?;
    out.try_extend_from_slice(body_slice)?;

    Ok(EncodedMeta {
        kind,
        method: best_method,
        flags: best_flags,
        raw_len: raw.len(),
        wire_len: out.len(),
        digest,
    })
}

/// Decode a `BZWC01` wire frame into `out`, enforcing `max_decoded_bytes` BEFORE allocating
/// and verifying the 32-byte BLAKE3 integrity digest ONCE.
///
/// On error, `out` is cleared so callers never observe partial or unverified bytes.
pub fn decode_payload<A: Allocator + Copy>(
    wire: &[u8],
    max_decoded_bytes: u64,
    out: &mut Vec<u8, A>,
    alloc: A,
) -> Result<WireHeader, WireCodecError> {
    let erased = Erased::new(alloc);
    with alloc = erased.handle() { decode_payload_inner(wire, max_decoded_bytes, out, DecodePlant::None) }
}

/// Unpack a `BZWC01` wire frame straight into 16-byte-aligned, mmap-ready `blaze-format`
/// (`BLAZEV2\0`) store bytes, verifying the BLAKE3 digest ONCE and enforcing
/// `max_decoded_bytes` BEFORE allocating.
pub fn decode_record<A: Allocator + Copy>(
    wire: &[u8],
    max_decoded_bytes: u64,
    alloc: A,
) -> Result<(WireHeader, AlignedIn<A>), WireCodecError> {
    // AlignedIn rounds the copy up to whole blocks. The padded layout must fit too.
    let max_aligned = (isize::MAX.cast_unsigned() / crate::ALIGN) * crate::ALIGN;
    let erased = Erased::new(alloc);
    let backing = alloc;
    with alloc = erased.handle() {
        let mut raw = cap::Vec::new();
        let limit = max_decoded_bytes.min(usize_to_u64(max_aligned));
        let header = decode_payload_inner(wire, limit, &mut raw, DecodePlant::None)?;
        let aligned = AlignedIn::try_copy_from(raw.as_slice(), backing)?;
        Ok((header, aligned))
    }
}

/// Unpack a `BZWC01` wire frame into aligned `blaze-format` bytes AND verify it opens cleanly as
/// record type `R` (verifying both BLAKE3 integrity and `BLAZEV2\0` schema + bounds).
pub fn decode_typed_record<R: Record, A: Allocator + Copy>(
    wire: &[u8],
    max_decoded_bytes: u64,
    alloc: A,
) -> Result<(WireHeader, AlignedIn<A>), WireCodecError> {
    let (header, aligned) = decode_record(wire, max_decoded_bytes, alloc)?;
    let _ = open::<R>(&aligned)?;
    Ok((header, aligned))
}

/// Test-only planted-bug selector (zero runtime cost in non-test builds).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DecodePlant {
    None,
    #[cfg(test)]
    SkipBcjInverse,
    #[cfg(test)]
    SkipDigestVerify,
}

fn decode_entropy(
    method: Method,
    body: &[u8],
    len: usize,
    out: &mut impl FrameOutput,
) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    if method == Method::Rans4 {
        rans4_decode_into(body, len, out)
    } else {
        // Grow only as validated tokens produce bytes.
        lz_rans4_decode(body, len, out)
    }
}

fn decode_payload_inner(
    wire: &[u8],
    max_decoded_bytes: u64,
    out: &mut impl FrameOutput,
    plant: DecodePlant,
) -> Result<WireHeader, WireCodecError> using alloc: Alloc<'_> {
    out.clear();
    decode_frame(VerifiedWireHeader::parse(wire)?, max_decoded_bytes, out, plant)
}

fn decode_frame(
    frame: VerifiedWireHeader<'_>,
    max_decoded_bytes: u64,
    out: &mut impl FrameOutput,
    plant: DecodePlant,
) -> Result<WireHeader, WireCodecError> using alloc: Alloc<'_> {
    let header = frame.header;
    let expected_len = header.decoded_len(max_decoded_bytes)?;
    let body = frame.body();
    let mut stage = cap::Vec::new();

    let result: Result<(), WireCodecError> = (|| {
        match header.method {
            Method::Raw => {
                if body.len() != expected_len {
                    return Err(WireCodecError::Malformed {
                        what: "Raw body length disagrees with uncompressed_len",
                        at: usize_to_u64(HEADER_LEN),
                    });
                }
                out.try_reserve(expected_len)?;
                out.try_extend_from_slice(body)?;
            }
            Method::FastLanesDelta => {
                // Every block needs at least its base word, even with zero-width deltas.
                let word = if header.flags & FLAG_MONOTONIC_U64 != 0 { 8 } else { 4 };
                let blocks = (expected_len / word).div_ceil(FASTLANES_BLOCK);
                if body.len() < blocks * word + expected_len % word {
                    return Err(WireCodecError::Malformed { what: "missing FastLanes block bases", at: 0 });
                }
                out.try_reserve(expected_len)?;
                if (header.flags & FLAG_MONOTONIC_U64) != 0 {
                    decode_fastlanes_u64(body, expected_len, out)?;
                } else {
                    decode_fastlanes_u32(body, expected_len, out)?;
                }
            }
            Method::DictBitPack => {
                decode_dict_bitpack(body, expected_len, out)?;
            }
            Method::Rans4 | Method::LzRans4 => {
                let needs_post = (header.flags & (FLAG_AARCH64_BCJ_TRANSPOSE | FLAG_X86_64_BCJ)) != 0;
                if !needs_post {
                    decode_entropy(header.method, body, expected_len, out)?;
                } else {
                    decode_entropy(header.method, body, expected_len, &mut stage)?;
                    out.try_reserve(expected_len)?;
                    if (header.flags & FLAG_AARCH64_BCJ_TRANSPOSE) != 0 {
                        transform_aarch64_inverse(stage.as_slice(), out, plant)?;
                    } else {
                        transform_x86_64_inverse(stage.as_slice(), out, plant)?;
                    }
                }
            }
        }
        if out.len() != expected_len {
            return Err(WireCodecError::Malformed {
                what: "decoded length disagrees with header uncompressed_len",
                at: 16,
            });
        }
        #[cfg(test)]
        let skip_digest = plant == DecodePlant::SkipDigestVerify;
        #[cfg(not(test))]
        let skip_digest = false;

        if !skip_digest {
            header.verify_digest(out)?;
        }
        Ok(())
    })();

    if let Err(err) = result {
        out.clear();
        return Err(err);
    }
    Ok(header)
}

// ============================================================================
// Bit-packing primitives (exact handling for bit_width in 0..=64)
// ============================================================================

fn packed_byte_len(count: usize, bit_width: u8) -> Option<usize> {
    let total_bits = count.checked_mul(usize::from(bit_width))?;
    total_bits.checked_add(7).map(|b| b / 8)
}

fn pack_bits_u64(values: &[u64], bit_width: u8, out: &mut cap::Vec<u8>) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    if bit_width == 0 || values.is_empty() {
        return Ok(());
    }
    if bit_width == 64 {
        out.try_reserve(values.len().saturating_mul(8))?;
        for &v in values {
            out.try_extend_from_slice(&v.to_le_bytes())?;
        }
        return Ok(());
    }
    if bit_width == 32 {
        out.try_reserve(values.len().saturating_mul(4))?;
        for &v in values {
            out.try_extend_from_slice(&v.truncate_to::<u32>().to_le_bytes())?;
        }
        return Ok(());
    }
    // 1 <= bit_width <= 63: `u128` accumulator invariant `bits <= 63` => `bits + bw <= 126 < 128`.
    let bw = u32::from(bit_width);
    let bytes_needed = packed_byte_len(values.len(), bit_width).ok_or(WireCodecError::Malformed {
        what: "bit-packed length overflow",
        at: 0,
    })?;
    out.try_reserve(bytes_needed)?;
    let mut acc: u128 = 0;
    let mut bits: u32 = 0;
    for &v in values {
        acc |= u128::from(v) << bits;
        bits += bw;
        while bits >= 64 {
            out.try_extend_from_slice(&acc.truncate_to::<u64>().to_le_bytes())?;
            acc >>= 64;
            bits -= 64;
        }
    }
    while bits >= 8 {
        out.try_push(acc.to_le_bytes()[0]).map_err(|r| r.why)?;
        acc >>= 8;
        bits -= 8;
    }
    if bits > 0 {
        out.try_push(acc.to_le_bytes()[0]).map_err(|r| r.why)?;
    }
    Ok(())
}

fn unpack_bits_u64(packed: &[u8], bit_width: u8, out_vals: &mut [u64]) -> Result<(), WireCodecError> {
    let expected = packed_byte_len(out_vals.len(), bit_width).ok_or(WireCodecError::Malformed {
        what: "bit-packed byte length overflow",
        at: 0,
    })?;
    if packed.len() != expected {
        return Err(WireCodecError::Malformed { what: "bit-packed slice length mismatch", at: 0 });
    }
    if bit_width == 0 {
        out_vals.fill(0);
        return Ok(());
    }
    if bit_width == 64 {
        for (dst, chunk) in out_vals.iter_mut().zip(packed.chunks_exact(8)) {
            *dst = u64::from_le_bytes([
                chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
            ]);
        }
        return Ok(());
    }
    if bit_width == 32 {
        for (dst, chunk) in out_vals.iter_mut().zip(packed.chunks_exact(4)) {
            *dst = u64::from(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        }
        return Ok(());
    }
    if bit_width > 64 {
        return Err(WireCodecError::Malformed { what: "bit_width exceeds 64", at: 0 });
    }
    let bw = u32::from(bit_width);
    let mask: u64 = (1u64 << bw) - 1;
    let mut acc: u128 = 0;
    let mut bits: u32 = 0;
    let mut pos: usize = 0;
    for dst in out_vals.iter_mut() {
        while bits < bw {
            if pos + 8 <= packed.len() && bits <= 64 {
                let word = u64::from_le_bytes([
                    packed[pos],
                    packed[pos + 1],
                    packed[pos + 2],
                    packed[pos + 3],
                    packed[pos + 4],
                    packed[pos + 5],
                    packed[pos + 6],
                    packed[pos + 7],
                ]);
                acc |= u128::from(word) << bits;
                bits += 64;
                pos += 8;
            } else if pos < packed.len() {
                acc |= u128::from(packed[pos]) << bits;
                bits += 8;
                pos += 1;
            } else {
                return Err(WireCodecError::Malformed { what: "truncated bit-packed block", at: 0 });
            }
        }
        *dst = acc.truncate_to::<u64>() & mask;
        acc >>= bw;
        bits -= bw;
    }
    if pos != packed.len() || acc != 0 {
        return Err(WireCodecError::Malformed {
            what: "non-zero padding or trailing bytes in bit-packed block",
            at: 0,
        });
    }
    Ok(())
}

// ============================================================================
// Transform 1: FastLanes-style 128-element block delta + bit-packing
// ============================================================================

fn choose_min_delta_u32(deltas: &[u32]) -> (u32, u8) {
    let mut min_u = u32::MAX;
    let mut max_u = 0u32;
    let mut min_s = i32::MAX;
    let mut max_s = i32::MIN;
    for &d in deltas {
        if d < min_u {
            min_u = d;
        }
        if d > max_u {
            max_u = d;
        }
        let s = d.cast_signed();
        if s < min_s {
            min_s = s;
        }
        if s > max_s {
            max_s = s;
        }
    }
    let span_u = max_u.wrapping_sub(min_u);
    let span_s = max_s.cast_unsigned().wrapping_sub(min_s.cast_unsigned());
    let (min_delta, span) = if span_s < span_u { (min_s.cast_unsigned(), span_s) } else { (min_u, span_u) };
    let bit_width = (u32::BITS - span.leading_zeros()).to_le_bytes()[0];
    (min_delta, bit_width)
}

fn choose_min_delta_u64(deltas: &[u64]) -> (u64, u8) {
    let mut min_u = u64::MAX;
    let mut max_u = 0u64;
    let mut min_s = i64::MAX;
    let mut max_s = i64::MIN;
    for &d in deltas {
        if d < min_u {
            min_u = d;
        }
        if d > max_u {
            max_u = d;
        }
        let s = d.cast_signed();
        if s < min_s {
            min_s = s;
        }
        if s > max_s {
            max_s = s;
        }
    }
    let span_u = max_u.wrapping_sub(min_u);
    let span_s = max_s.cast_unsigned().wrapping_sub(min_s.cast_unsigned());
    let (min_delta, span) = if span_s < span_u { (min_s.cast_unsigned(), span_s) } else { (min_u, span_u) };
    let bit_width = (u64::BITS - span.leading_zeros()).to_le_bytes()[0];
    (min_delta, bit_width)
}

fn encode_fastlanes_u32(raw: &[u8], out: &mut cap::Vec<u8>) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    let elem_count = raw.len() / 4;
    let tail_start = elem_count * 4;
    let mut vals = [0u32; FASTLANES_BLOCK];
    let mut deltas = [0u32; FASTLANES_BLOCK - 1];
    let mut adj = [0u64; FASTLANES_BLOCK - 1];

    let mut idx = 0usize;
    while idx < elem_count {
        let n = (elem_count - idx).min(FASTLANES_BLOCK);
        for k in 0..n {
            let off = (idx + k) * 4;
            vals[k] = u32::from_le_bytes([raw[off], raw[off + 1], raw[off + 2], raw[off + 3]]);
        }
        let base = vals[0];
        out.try_extend_from_slice(&base.to_le_bytes())?;
        let m = n - 1;
        if m > 0 {
            for k in 0..m {
                deltas[k] = vals[k + 1].wrapping_sub(vals[k]);
            }
            let (min_delta, bit_width) = choose_min_delta_u32(&deltas[..m]);
            out.try_extend_from_slice(&min_delta.to_le_bytes())?;
            out.try_push(bit_width).map_err(|r| r.why)?;
            for k in 0..m {
                adj[k] = u64::from(deltas[k].wrapping_sub(min_delta));
            }
            pack_bits_u64(&adj[..m], bit_width, out)?;
        }
        idx += n;
    }
    out.try_extend_from_slice(&raw[tail_start..])?;
    Ok(())
}

fn decode_fastlanes_u32(
    body: &[u8],
    expected_bytes: usize,
    out: &mut impl FrameOutput,
) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    let elem_count = expected_bytes / 4;
    let tail_len = expected_bytes % 4;
    let mut adj = [0u64; FASTLANES_BLOCK - 1];
    let mut pos = 0usize;
    let mut idx = 0usize;

    while idx < elem_count {
        let n = (elem_count - idx).min(FASTLANES_BLOCK);
        let base_slice = body
            .get(pos..pos.saturating_add(4))
            .ok_or(WireCodecError::Malformed { what: "truncated FastLanes u32 block base", at: usize_to_u64(pos) })?;
        let mut prev = u32::from_le_bytes([base_slice[0], base_slice[1], base_slice[2], base_slice[3]]);
        pos += 4;
        out.try_extend_from_slice(&prev.to_le_bytes())?;

        let m = n - 1;
        if m > 0 {
            let md_slice = body.get(pos..pos.saturating_add(4)).ok_or(WireCodecError::Malformed {
                what: "truncated FastLanes u32 min_delta",
                at: usize_to_u64(pos),
            })?;
            let min_delta = u32::from_le_bytes([md_slice[0], md_slice[1], md_slice[2], md_slice[3]]);
            pos += 4;
            let bit_width = *body.get(pos).ok_or(WireCodecError::Malformed {
                what: "truncated FastLanes u32 bit_width",
                at: usize_to_u64(pos),
            })?;
            pos += 1;
            if bit_width > 32 {
                return Err(WireCodecError::Malformed {
                    what: "FastLanes u32 bit_width exceeds 32",
                    at: usize_to_u64(pos - 1),
                });
            }
            let packed_len = packed_byte_len(m, bit_width).ok_or(WireCodecError::Malformed {
                what: "FastLanes u32 packed length overflow",
                at: usize_to_u64(pos),
            })?;
            let end = pos.checked_add(packed_len).ok_or(WireCodecError::Malformed {
                what: "FastLanes u32 packed end overflow",
                at: usize_to_u64(pos),
            })?;
            let packed = body.get(pos..end).ok_or(WireCodecError::Malformed {
                what: "truncated FastLanes u32 packed deltas",
                at: usize_to_u64(pos),
            })?;
            pos = end;
            unpack_bits_u64(packed, bit_width, &mut adj[..m])?;
            for &delta_adj in &adj[..m] {
                let d = min_delta.wrapping_add(delta_adj.truncate_to::<u32>());
                prev = prev.wrapping_add(d);
                out.try_extend_from_slice(&prev.to_le_bytes())?;
            }
        }
        idx += n;
    }

    let tail_end = pos.checked_add(tail_len).ok_or(WireCodecError::Malformed {
        what: "FastLanes u32 tail end overflow",
        at: usize_to_u64(pos),
    })?;
    if tail_end != body.len() {
        return Err(WireCodecError::Malformed {
            what: "FastLanes u32 body length mismatch (truncated or trailing bytes)",
            at: usize_to_u64(pos),
        });
    }
    out.try_extend_from_slice(&body[pos..tail_end])?;
    Ok(())
}

fn encode_fastlanes_u64(raw: &[u8], out: &mut cap::Vec<u8>) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    let elem_count = raw.len() / 8;
    let tail_start = elem_count * 8;
    let mut vals = [0u64; FASTLANES_BLOCK];
    let mut deltas = [0u64; FASTLANES_BLOCK - 1];
    let mut adj = [0u64; FASTLANES_BLOCK - 1];

    let mut idx = 0usize;
    while idx < elem_count {
        let n = (elem_count - idx).min(FASTLANES_BLOCK);
        for k in 0..n {
            let off = (idx + k) * 8;
            vals[k] = u64::from_le_bytes([
                raw[off],
                raw[off + 1],
                raw[off + 2],
                raw[off + 3],
                raw[off + 4],
                raw[off + 5],
                raw[off + 6],
                raw[off + 7],
            ]);
        }
        let base = vals[0];
        out.try_extend_from_slice(&base.to_le_bytes())?;
        let m = n - 1;
        if m > 0 {
            for k in 0..m {
                deltas[k] = vals[k + 1].wrapping_sub(vals[k]);
            }
            let (min_delta, bit_width) = choose_min_delta_u64(&deltas[..m]);
            out.try_extend_from_slice(&min_delta.to_le_bytes())?;
            out.try_push(bit_width).map_err(|r| r.why)?;
            for k in 0..m {
                adj[k] = deltas[k].wrapping_sub(min_delta);
            }
            pack_bits_u64(&adj[..m], bit_width, out)?;
        }
        idx += n;
    }
    out.try_extend_from_slice(&raw[tail_start..])?;
    Ok(())
}

fn decode_fastlanes_u64(
    body: &[u8],
    expected_bytes: usize,
    out: &mut impl FrameOutput,
) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    let elem_count = expected_bytes / 8;
    let tail_len = expected_bytes % 8;
    let mut adj = [0u64; FASTLANES_BLOCK - 1];
    let mut pos = 0usize;
    let mut idx = 0usize;

    while idx < elem_count {
        let n = (elem_count - idx).min(FASTLANES_BLOCK);
        let base_slice = body
            .get(pos..pos.saturating_add(8))
            .ok_or(WireCodecError::Malformed { what: "truncated FastLanes u64 block base", at: usize_to_u64(pos) })?;
        let mut prev = u64::from_le_bytes([
            base_slice[0],
            base_slice[1],
            base_slice[2],
            base_slice[3],
            base_slice[4],
            base_slice[5],
            base_slice[6],
            base_slice[7],
        ]);
        pos += 8;
        out.try_extend_from_slice(&prev.to_le_bytes())?;

        let m = n - 1;
        if m > 0 {
            let md_slice = body.get(pos..pos.saturating_add(8)).ok_or(WireCodecError::Malformed {
                what: "truncated FastLanes u64 min_delta",
                at: usize_to_u64(pos),
            })?;
            let min_delta = u64::from_le_bytes([
                md_slice[0],
                md_slice[1],
                md_slice[2],
                md_slice[3],
                md_slice[4],
                md_slice[5],
                md_slice[6],
                md_slice[7],
            ]);
            pos += 8;
            let bit_width = *body.get(pos).ok_or(WireCodecError::Malformed {
                what: "truncated FastLanes u64 bit_width",
                at: usize_to_u64(pos),
            })?;
            pos += 1;
            if bit_width > 64 {
                return Err(WireCodecError::Malformed {
                    what: "FastLanes u64 bit_width exceeds 64",
                    at: usize_to_u64(pos - 1),
                });
            }
            let packed_len = packed_byte_len(m, bit_width).ok_or(WireCodecError::Malformed {
                what: "FastLanes u64 packed length overflow",
                at: usize_to_u64(pos),
            })?;
            let end = pos.checked_add(packed_len).ok_or(WireCodecError::Malformed {
                what: "FastLanes u64 packed end overflow",
                at: usize_to_u64(pos),
            })?;
            let packed = body.get(pos..end).ok_or(WireCodecError::Malformed {
                what: "truncated FastLanes u64 packed deltas",
                at: usize_to_u64(pos),
            })?;
            pos = end;
            unpack_bits_u64(packed, bit_width, &mut adj[..m])?;
            for &delta_adj in &adj[..m] {
                let d = min_delta.wrapping_add(delta_adj);
                prev = prev.wrapping_add(d);
                out.try_extend_from_slice(&prev.to_le_bytes())?;
            }
        }
        idx += n;
    }

    let tail_end = pos.checked_add(tail_len).ok_or(WireCodecError::Malformed {
        what: "FastLanes u64 tail end overflow",
        at: usize_to_u64(pos),
    })?;
    if tail_end != body.len() {
        return Err(WireCodecError::Malformed {
            what: "FastLanes u64 body length mismatch (truncated or trailing bytes)",
            at: usize_to_u64(pos),
        });
    }
    out.try_extend_from_slice(&body[pos..tail_end])?;
    Ok(())
}

// ============================================================================
// Transform 2: Dictionary + Dense Bit-Packing (`SymbolIds`)
// ============================================================================

fn dict_bit_width(dict_len: usize) -> u8 {
    if dict_len <= 1 {
        0
    } else {
        (usize::BITS - (dict_len - 1).leading_zeros()).to_le_bytes()[0]
    }
}

/// Returns `Ok(true)` if a dictionary encoding was written to `out`, `Ok(false)` if not worthwhile.
fn encode_dict_bitpack(
    raw: &[u8],
    out: &mut cap::Vec<u8>,
) -> Result<bool, WireCodecError> using alloc: Alloc<'_> {
    let elem_count = raw.len() / 4;
    if elem_count == 0 {
        return Ok(false);
    }
    let tail_start = elem_count * 4;

    let mut dict = cap::Vec::<u32>::try_with_capacity(elem_count)?;
    for chunk in raw[..tail_start].chunks_exact(4) {
        dict.try_push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]])).map_err(|r| r.why)?;
    }
    dict.as_mut_slice().sort_unstable();
    dict.dedup();
    let dict_len = dict.len();
    if dict_len == 0 || dict_len > DICT_MAX_LEN {
        return Ok(false);
    }

    // Encode the strictly ascending dictionary itself with FastLanes u32 delta+bit-packing.
    let mut dict_raw = cap::Vec::<u8>::try_with_capacity(dict_len.saturating_mul(4))?;
    for &sym in dict.as_slice() {
        dict_raw.try_extend_from_slice(&sym.to_le_bytes())?;
    }
    let mut dict_wire = cap::Vec::new();
    encode_fastlanes_u32(dict_raw.as_slice(), &mut dict_wire)?;

    let bit_width = dict_bit_width(dict_len);
    let dict_len_u32 = wire_len32("dictionary length", dict_len, 0)?;
    let dict_wire_len_u32 = wire_len32("encoded dictionary byte length", dict_wire.len(), 0)?;

    out.try_extend_from_slice(&dict_len_u32.to_le_bytes())?;
    out.try_extend_from_slice(&dict_wire_len_u32.to_le_bytes())?;
    out.try_extend_from_slice(dict_wire.as_slice())?;
    out.try_push(bit_width).map_err(|r| r.why)?;

    if bit_width > 0 {
        let mut indices = cap::Vec::<u64>::try_with_capacity(elem_count)?;
        for (index, chunk) in raw[..tail_start].chunks_exact(4).enumerate() {
            let id = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let Ok(code) = dict.as_slice().binary_search(&id) else {
                return Err(WireCodecError::Malformed {
                    what: "symbol missing from generated dictionary",
                    at: usize_to_u64(index * 4),
                });
            };
            indices.try_push(usize_to_u64(code)).map_err(|r| r.why)?;
        }
        pack_bits_u64(indices.as_slice(), bit_width, out)?;
    }

    out.try_extend_from_slice(&raw[tail_start..])?;
    Ok(true)
}

fn decode_dict_bitpack(
    body: &[u8],
    expected_bytes: usize,
    out: &mut impl FrameOutput,
) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    let elem_count = expected_bytes / 4;
    let tail_len = expected_bytes % 4;
    if elem_count == 0 {
        return Err(WireCodecError::Malformed { what: "DictBitPack requires at least one u32 element", at: 0 });
    }
    if body.len() < 9 {
        return Err(WireCodecError::Malformed { what: "DictBitPack header truncated", at: 0 });
    }
    let dict_len = idx(u32::from_le_bytes([body[0], body[1], body[2], body[3]]));
    let dict_wire_len = idx(u32::from_le_bytes([body[4], body[5], body[6], body[7]]));
    if dict_len == 0 || dict_len > DICT_MAX_LEN || dict_len > elem_count {
        return Err(WireCodecError::Malformed { what: "DictBitPack dictionary length out of range", at: 0 });
    }
    let dict_wire_end = 8usize.checked_add(dict_wire_len).ok_or(WireCodecError::Malformed {
        what: "DictBitPack dictionary end overflow",
        at: 4,
    })?;
    let dict_wire = body.get(8..dict_wire_end).ok_or(WireCodecError::Malformed {
        what: "DictBitPack dictionary bytes truncated",
        at: 8,
    })?;
    let bit_width = *body.get(dict_wire_end).ok_or(WireCodecError::Malformed {
        what: "DictBitPack missing bit_width",
        at: usize_to_u64(dict_wire_end),
    })?;
    if bit_width != dict_bit_width(dict_len) {
        return Err(WireCodecError::Malformed {
            what: "DictBitPack bit_width disagrees with dict_len",
            at: usize_to_u64(dict_wire_end),
        });
    }

    let packed_start = dict_wire_end + 1;
    let packed_len = packed_byte_len(elem_count, bit_width).ok_or(WireCodecError::Malformed {
        what: "DictBitPack packed index length overflow",
        at: usize_to_u64(packed_start),
    })?;
    let packed_end = packed_start.checked_add(packed_len).ok_or(WireCodecError::Malformed {
        what: "DictBitPack packed index end overflow",
        at: usize_to_u64(packed_start),
    })?;
    let tail_end = packed_end.checked_add(tail_len).ok_or(WireCodecError::Malformed {
        what: "DictBitPack tail end overflow",
        at: usize_to_u64(packed_end),
    })?;
    if tail_end != body.len() {
        return Err(WireCodecError::Malformed {
            what: "DictBitPack body length disagrees with header",
            at: usize_to_u64(packed_start),
        });
    }

    // Decode the dictionary bytes and validate strict ascending order.
    let dict_bytes_len = dict_len.checked_mul(4).ok_or(WireCodecError::Malformed {
        what: "DictBitPack dictionary byte size overflow",
        at: 0,
    })?;
    let mut dict_bytes = cap::Vec::try_with_capacity(dict_bytes_len)?;
    decode_fastlanes_u32(dict_wire, dict_bytes_len, &mut dict_bytes)?;
    // The decoded length is exactly dict_len * 4. Reuse the little-endian words directly.
    let dict = dict_bytes.as_slice().as_chunks::<4>().0;
    let mut prev: Option<u32> = None;
    for &chunk in dict {
        let sym = u32::from_le_bytes(chunk);
        if prev.is_some_and(|p| p >= sym) {
            return Err(WireCodecError::Malformed {
                what: "DictBitPack dictionary is not strictly ascending",
                at: 8,
            });
        }
        prev = Some(sym);
    }

    out.try_reserve(expected_bytes)?;
    if bit_width == 0 {
        let sole = dict[0];
        for _ in 0..elem_count {
            out.try_extend_from_slice(&sole)?;
        }
    } else {
        // Stream-unpack dense indices directly into `out` in O(1) extra scratch memory.
        let packed = &body[packed_start..packed_end];
        let bw = u32::from(bit_width);
        let mask = (1u128 << bw) - 1; // 1 <= bit_width <= 16
        let mut acc: u128 = 0;
        let mut bits: u32 = 0;
        let mut pos: usize = 0;
        for _ in 0..elem_count {
            while bits < bw {
                if pos + 8 <= packed.len() && bits <= 64 {
                    let word = u64::from_le_bytes([
                        packed[pos],
                        packed[pos + 1],
                        packed[pos + 2],
                        packed[pos + 3],
                        packed[pos + 4],
                        packed[pos + 5],
                        packed[pos + 6],
                        packed[pos + 7],
                    ]);
                    acc |= u128::from(word) << bits;
                    bits += 64;
                    pos += 8;
                } else if pos < packed.len() {
                    acc |= u128::from(packed[pos]) << bits;
                    bits += 8;
                    pos += 1;
                } else {
                    return Err(WireCodecError::Malformed {
                        what: "truncated DictBitPack packed indices",
                        at: usize_to_u64(packed_start),
                    });
                }
            }
            let code = (acc & mask).truncate_to::<usize>();
            acc >>= bw;
            bits -= bw;
            let sym = dict.get(code).ok_or(WireCodecError::Malformed {
                what: "DictBitPack code index exceeds dict_len",
                at: usize_to_u64(packed_start),
            })?;
            out.try_extend_from_slice(sym)?;
        }
        if pos != packed.len() || acc != 0 {
            return Err(WireCodecError::Malformed {
                what: "non-zero padding or trailing bytes in DictBitPack indices",
                at: usize_to_u64(packed_start),
            });
        }
    }

    out.try_extend_from_slice(&body[packed_end..tail_end])?;
    Ok(())
}

// ============================================================================
// Transform 3: AArch64 BCJ (`B`/`BL`/`ADRP`) + 4-byte instruction-lane transpose
// ============================================================================

#[inline]
fn aarch64_bcj_forward_word(insn: u32, word_idx: u32) -> u32 {
    // Unconditional branch immediate: `B` (`0x1400_0000`) and `BL` (`0x9400_0000`).
    if (insn & 0x7C00_0000) == 0x1400_0000 {
        let imm26 = insn & 0x03FF_FFFF;
        let abs_word = imm26.wrapping_add(word_idx) & 0x03FF_FFFF;
        return (insn & 0xFC00_0000) | abs_word;
    }
    // PC-relative 4 KiB page address: `ADRP` (`op = 1`, `bits[28..24] == 0b10000`).
    if (insn & 0x9F00_0000) == 0x9000_0000 {
        let immlo = (insn >> 29) & 0x3;
        let immhi = (insn >> 5) & 0x7_FFFF;
        let imm21 = (immhi << 2) | immlo;
        let pc_page = word_idx >> 10; // `(word_idx * 4) >> 12`
        let abs_page = imm21.wrapping_add(pc_page) & 0x1F_FFFF;
        let new_immlo = abs_page & 0x3;
        let new_immhi = (abs_page >> 2) & 0x7_FFFF;
        return (insn & 0x9F00_001F) | (new_immlo << 29) | (new_immhi << 5);
    }
    insn
}

#[inline]
fn aarch64_bcj_inverse_word(insn: u32, word_idx: u32) -> u32 {
    if (insn & 0x7C00_0000) == 0x1400_0000 {
        let abs_word = insn & 0x03FF_FFFF;
        let rel_word = abs_word.wrapping_sub(word_idx) & 0x03FF_FFFF;
        return (insn & 0xFC00_0000) | rel_word;
    }
    if (insn & 0x9F00_0000) == 0x9000_0000 {
        let immlo = (insn >> 29) & 0x3;
        let immhi = (insn >> 5) & 0x7_FFFF;
        let abs_page = (immhi << 2) | immlo;
        let pc_page = word_idx >> 10;
        let rel_page = abs_page.wrapping_sub(pc_page) & 0x1F_FFFF;
        let new_immlo = rel_page & 0x3;
        let new_immhi = (rel_page >> 2) & 0x7_FFFF;
        return (insn & 0x9F00_001F) | (new_immlo << 29) | (new_immhi << 5);
    }
    insn
}

/// Apply AArch64 BCJ normalization + 4-byte instruction-lane transpose into `dst`.
fn transform_aarch64_forward(raw: &[u8], dst: &mut [u8]) {
    let words = raw.len() / 4;
    let tail_start = words * 4;
    let p1 = words;
    let p2 = words * 2;
    let p3 = words * 3;
    for i in 0..words {
        let off = i * 4;
        let insn = u32::from_le_bytes([raw[off], raw[off + 1], raw[off + 2], raw[off + 3]]);
        let norm = aarch64_bcj_forward_word(insn, i.truncate_to::<u32>()).to_le_bytes();
        dst[i] = norm[0];
        dst[p1 + i] = norm[1];
        dst[p2 + i] = norm[2];
        dst[p3 + i] = norm[3];
    }
    dst[tail_start..].copy_from_slice(&raw[tail_start..]);
}

/// Reverse 4-byte instruction-lane transpose + AArch64 BCJ normalization into `out`.
fn transform_aarch64_inverse(
    transposed: &[u8],
    out: &mut impl FrameOutput,
    plant: DecodePlant,
) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    #[cfg(test)]
    let skip_bcj = plant == DecodePlant::SkipBcjInverse;
    #[cfg(not(test))]
    let skip_bcj = {
        let _ = plant;
        false
    };

    let words = transposed.len() / 4;
    let tail_start = words * 4;
    let p1 = words;
    let p2 = words * 2;
    let p3 = words * 3;
    for i in 0..words {
        let word = u32::from_le_bytes([
            transposed[i],
            transposed[p1 + i],
            transposed[p2 + i],
            transposed[p3 + i],
        ]);
        let restored = if skip_bcj { word } else { aarch64_bcj_inverse_word(word, i.truncate_to::<u32>()) };
        out.try_extend_from_slice(&restored.to_le_bytes())?;
    }
    out.try_extend_from_slice(&transposed[tail_start..])?;
    Ok(())
}

// ============================================================================
// Transform 4: Reversible x86-64 `E8`/`E9` CALL/JMP BCJ normalization
// ============================================================================

fn transform_x86_64_forward(buf: &mut [u8]) {
    let mut pos = 0usize;
    while pos + 5 <= buf.len() {
        if buf[pos] == 0xE8 || buf[pos] == 0xE9 {
            let rel = u32::from_le_bytes([buf[pos + 1], buf[pos + 2], buf[pos + 3], buf[pos + 4]]);
            let abs = rel.wrapping_add((pos + 5).truncate_to::<u32>());
            buf[pos + 1..pos + 5].copy_from_slice(&abs.to_le_bytes());
            pos += 5;
        } else {
            pos += 1;
        }
    }
}

fn transform_x86_64_inverse(
    encoded: &[u8],
    out: &mut impl FrameOutput,
    plant: DecodePlant,
) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    #[cfg(test)]
    let skip_bcj = plant == DecodePlant::SkipBcjInverse;
    #[cfg(not(test))]
    let skip_bcj = {
        let _ = plant;
        false
    };

    out.try_extend_from_slice(encoded)?;
    if skip_bcj {
        return Ok(());
    }
    let buf = &mut **out;
    let mut pos = 0usize;
    while pos + 5 <= buf.len() {
        if buf[pos] == 0xE8 || buf[pos] == 0xE9 {
            let abs = u32::from_le_bytes([buf[pos + 1], buf[pos + 2], buf[pos + 3], buf[pos + 4]]);
            let rel = abs.wrapping_sub((pos + 5).truncate_to::<u32>());
            buf[pos + 1..pos + 5].copy_from_slice(&rel.to_le_bytes());
            pos += 5;
        } else {
            pos += 1;
        }
    }
    Ok(())
}

// ============================================================================
// Transform 5a: Canonical 4-way interleaved 12-bit rANS (Jarek Duda's ANS)
// ============================================================================

fn rans_frequencies(input: &[u8]) -> [u32; 256] {
    let mut counts = [0u64; 256];
    for &byte in input {
        counts[usize::from(byte)] += 1;
    }
    let present = counts.iter().filter(|&&c| c != 0).count().widen_to::<u128>();
    let budget = u128::from(RANS_TOTAL) - present;
    let total_len = input.len().widen_to::<u128>();
    let mut prefix = 0u128;
    let mut previous = 0u32;
    counts.map(|count| {
        if count == 0 {
            return 0;
        }
        prefix += u128::from(count);
        let apportioned = (prefix * budget / total_len).truncate_to::<u32>();
        let frequency = 1 + apportioned - previous;
        previous = apportioned;
        frequency
    })
}

fn rans_starts(frequencies: &[u32; 256]) -> [u32; 256] {
    let mut total = 0u32;
    frequencies.map(|freq| {
        let start = total;
        total += freq;
        start
    })
}

/// Encode `input` with canonical 4-way interleaved 12-bit rANS into `out` (cleared first).
pub fn rans4_encode_into(input: &[u8], out: &mut cap::Vec<u8>) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    out.clear();
    if let Err(err) = encode_rans_stream(input, out) {
        // Renormalization can fail after the state slots have been reserved.
        out.clear();
        return Err(err);
    }
    Ok(())
}

fn encode_rans_stream(input: &[u8], out: &mut cap::Vec<u8>) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    if input.is_empty() {
        return Ok(());
    }
    let frequencies = rans_frequencies(input);
    let present = frequencies.iter().filter(|&&f| f != 0).count();
    let header_bytes = if present == 1 { 3 } else { 2 + present * 3 + RANS_LANES * 4 };
    let est_bytes = if present == 1 {
        header_bytes
    } else {
        header_bytes.saturating_add(input.len() / 2).saturating_add(16)
    };
    let _ = out.try_reserve(est_bytes);
    out.try_reserve(header_bytes)?;
    out.try_extend_from_slice(&present.truncate_to::<u16>().to_le_bytes())?;
    for (symbol, &freq) in (0..=u8::MAX).zip(&frequencies) {
        if freq == 0 {
            continue;
        }
        out.try_push(symbol).map_err(|r| r.why)?;
        if present > 1 {
            out.try_extend_from_slice(&freq.truncate_to::<u16>().to_le_bytes())?;
        }
    }
    if present == 1 {
        return Ok(());
    }
    // Reserve the 16-byte slot for the 4 final states.
    out.try_extend_from_slice(&[0u8; RANS_LANES * 4])?;

    let starts = rans_starts(&frequencies);
    // Floor reciprocal for division-free 4-lane encoding; corrected by at most +1 after multiply.
    let reciprocals = frequencies.map(|freq| (1u64 << 32) / u64::from(freq.max(1)));
    let mut states = [RANS_LOWER; RANS_LANES];
    let renorm_bound = RANS_UPPER >> RANS_SCALE; // 2^19

    for group in input.chunks(RANS_LANES).rev() {
        let mut words = [0u8; RANS_LANES * 2];
        let mut word_len = 0usize;
        let symbols: [usize; RANS_LANES] =
            core::array::from_fn(|lane| usize::from(group.get(lane).copied().unwrap_or(group[0])));
        let freqs = symbols.map(|s| frequencies[s]);
        let sym_starts = symbols.map(|s| starts[s]);
        let recips = symbols.map(|s| reciprocals[s]);

        for lane in (0..group.len()).rev() {
            if states[lane] >= renorm_bound * freqs[lane] {
                words[word_len..word_len + 2].copy_from_slice(&states[lane].truncate_to::<u16>().to_be_bytes());
                word_len += 2;
                states[lane] >>= 16;
            }
        }
        if word_len > 0 {
            out.try_extend_from_slice(&words[..word_len])?;
        }
        let advanced: [u32; RANS_LANES] = core::array::from_fn(|lane| {
            let (state, freq) = (states[lane], freqs[lane]);
            let quotient = ((u64::from(state) * recips[lane]) >> 32).truncate_to::<u32>();
            let remainder = state - quotient * freq;
            let correction = u32::from(remainder >= freq);
            ((quotient + correction) << RANS_SCALE) + remainder - correction * freq + sym_starts[lane]
        });
        states[..group.len()].copy_from_slice(&advanced[..group.len()]);
    }

    out.as_mut_slice()[header_bytes..].reverse();
    let state_slot = &mut out.as_mut_slice()[header_bytes - RANS_LANES * 4..header_bytes];
    for (bytes, state) in state_slot.chunks_exact_mut(4).zip(states) {
        bytes.copy_from_slice(&state.to_le_bytes());
    }
    Ok(())
}

/// Decode a canonical 4-way interleaved 12-bit rANS stream into an exact-length `output` slice.
/// A failed stream never exposes a partially decoded prefix.
pub fn rans4_decode(input: &[u8], output: &mut [u8]) -> Result<(), WireCodecError> {
    let dst = &mut *output;
    let result = rans4_decode_with(input, dst.len(), move || Ok(dst));
    if result.is_err() {
        output.fill(0);
    }
    result
}

fn rans4_decode_into(
    input: &[u8],
    len: usize,
    buf: &mut impl FrameOutput,
) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    buf.clear();
    let dst = &mut *buf;
    let result = rans4_decode_with(input, len, move || {
        dst.try_resize_zeroed(len)?;
        Ok(&mut **dst)
    });
    if result.is_err() {
        buf.clear();
    }
    result
}

// Materialize the destination only after validating the table and initial states.
fn rans4_decode_with<'a>(
    input: &[u8],
    len: usize,
    output: impl FnOnce() -> Result<&'a mut [u8], WireCodecError>,
) -> Result<(), WireCodecError> {
    if len == 0 {
        return if input.is_empty() {
            Ok(())
        } else {
            Err(WireCodecError::Malformed { what: "non-empty rANS stream for empty output", at: 0 })
        };
    }
    let present_bytes = input
        .get(0..2)
        .ok_or(WireCodecError::Malformed { what: "truncated rANS symbol count", at: 0 })?;
    let present = usize::from(u16::from_le_bytes([present_bytes[0], present_bytes[1]]));
    if present == 1 {
        if input.len() != 3 {
            return Err(WireCodecError::Malformed { what: "constant rANS stream must be 3 bytes", at: 0 });
        }
        output()?.fill(input[2]);
        return Ok(());
    }
    if !(2..=256).contains(&present) {
        return Err(WireCodecError::Malformed { what: "invalid rANS present symbol count", at: 0 });
    }
    let header_bytes = 2 + present * 3 + RANS_LANES * 4;
    if header_bytes > input.len() {
        return Err(WireCodecError::Malformed { what: "truncated rANS frequency table or states", at: 0 });
    }
    let (header_slice, mut stream) = input.split_at(header_bytes);
    // Each symbol consumes at most one whole 16-bit renormalization word.
    if stream.len() % 2 != 0 || stream.len() / 2 > len {
        return Err(WireCodecError::Malformed { what: "invalid rANS word count", at: usize_to_u64(header_bytes) });
    }

    let mut frequencies = [0u32; 256];
    let mut sym_table = [0u8; idx(RANS_TOTAL)];
    let mut total = 0u32;
    let mut prev_sym: Option<u8> = None;
    for entry in header_slice[2..header_bytes - RANS_LANES * 4].chunks_exact(3) {
        let sym = entry[0];
        let freq = u32::from(u16::from_le_bytes([entry[1], entry[2]]));
        if freq == 0 || total + freq > RANS_TOTAL || prev_sym.is_some_and(|p| p >= sym) {
            return Err(WireCodecError::Malformed { what: "invalid rANS frequency table", at: 2 });
        }
        prev_sym = Some(sym);
        frequencies[usize::from(sym)] = freq;
        sym_table[idx(total)..idx(total + freq)].fill(sym);
        total += freq;
    }
    if total != RANS_TOTAL {
        return Err(WireCodecError::Malformed { what: "rANS frequencies do not sum to 4096", at: 2 });
    }
    let starts = rans_starts(&frequencies);

    let state_base = header_bytes - RANS_LANES * 4;
    let mut states: [u32; RANS_LANES] = core::array::from_fn(|lane| {
        let at = state_base + lane * 4;
        u32::from_le_bytes([
            header_slice[at],
            header_slice[at + 1],
            header_slice[at + 2],
            header_slice[at + 3],
        ])
    });
    if states.iter().any(|state| !(RANS_LOWER..RANS_UPPER).contains(state)) {
        return Err(WireCodecError::Malformed { what: "initial rANS state out of bounds", at: usize_to_u64(state_base) });
    }

    for group in output()?.chunks_mut(RANS_LANES) {
        let slots = states.map(|state| state & (RANS_TOTAL - 1));
        let decoded = slots.map(|slot| sym_table[idx(slot)]);
        let advanced: [u32; RANS_LANES] = core::array::from_fn(|lane| {
            let sym = usize::from(decoded[lane]);
            frequencies[sym] * (states[lane] >> RANS_SCALE) + slots[lane] - starts[sym]
        });
        group.copy_from_slice(&decoded[..group.len()]);
        for lane in 0..group.len() {
            let mut state = advanced[lane];
            if state < RANS_LOWER {
                if stream.len() < 2 {
                    return Err(WireCodecError::Malformed { what: "truncated rANS renormalization stream", at: 0 });
                }
                let word = u16::from_le_bytes([stream[0], stream[1]]);
                stream = &stream[2..];
                state = (state << 16) | u32::from(word);
                if state < RANS_LOWER {
                    return Err(WireCodecError::Malformed { what: "renormalized rANS state below LOWER", at: 0 });
                }
            }
            states[lane] = state;
        }
    }
    if !stream.is_empty() {
        return Err(WireCodecError::Malformed { what: "trailing bytes in rANS stream", at: 0 });
    }
    if states != [RANS_LOWER; RANS_LANES] {
        return Err(WireCodecError::Malformed { what: "final rANS states did not return to LOWER", at: 0 });
    }
    Ok(())
}

// ============================================================================
// Transform 5b: Compact LZ77 (4-stream split) + 4-way rANS (`Method::LzRans4`)
// ============================================================================

#[inline]
fn lz_hash4(bytes: &[u8], at: usize) -> usize {
    let v = u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]]);
    idx(v.wrapping_mul(0x9E37_79B1) >> (32 - LZ_HASH_BITS))
}

fn push_varint_u32(mut v: u32, out: &mut cap::Vec<u8>) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    loop {
        let mut byte = v.to_le_bytes()[0] & 0x7F;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.try_push(byte).map_err(|r| r.why)?;
        if v == 0 {
            return Ok(());
        }
    }
}

fn read_varint_u32(bytes: &[u8], pos: &mut usize) -> Result<u32, WireCodecError> {
    let mut val = 0u32;
    let mut next = *pos;
    for shift in [0u32, 7, 14, 21, 28] {
        let b = *bytes
            .get(next)
            .ok_or(WireCodecError::Malformed { what: "truncated LZ77 varint", at: usize_to_u64(next) })?;
        if shift == 28 && (b & 0xF0) != 0 {
            return Err(WireCodecError::Malformed { what: "LZ77 varint overflows u32", at: usize_to_u64(next) });
        }
        if shift > 0 && b == 0 {
            return Err(WireCodecError::Malformed { what: "non-canonical overlong LZ77 varint", at: usize_to_u64(next) });
        }
        val |= u32::from(b & 0x7F) << shift;
        next += 1;
        if (b & 0x80) == 0 {
            *pos = next;
            return Ok(val);
        }
    }
    Err(WireCodecError::Malformed { what: "unterminated LZ77 varint", at: usize_to_u64(next) })
}

fn lz_rans4_encode(
    input: &[u8],
    out: &mut cap::Vec<u8>,
) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    out.clear();
    if input.is_empty() {
        return Ok(());
    }

    // Pre-size all 5 sub-streams up front so bump-arena allocators never suffer interleaved
    // geometric reallocations inside the LZ77 scan loop (`interleaved-bump-vec-push`). Fall back
    // to a smaller cap if a tight bounded allocator cannot reserve worst-case input size upfront.
    let tok_cap = input.len() / LZ_MIN_MATCH + 1;
    let extra_cap = (input.len() / 16).saturating_add(16);
    let stream = |capacity: usize, small: usize| {
        cap::Vec::<u8>::try_with_capacity(capacity)
            .or_else(|_| cap::Vec::try_with_capacity(capacity.min(small)))
    };
    let mut tokens = stream(tok_cap, 4096)?;
    let mut literals = stream(input.len(), 4096)?;
    let mut offsets_lo = stream(tok_cap, 4096)?;
    let mut offsets_hi = stream(tok_cap, 4096)?;
    let mut extra_lens = stream(extra_cap, 1024)?;

    let mut anchor = 0usize;
    if input.len() >= LZ_MIN_MATCH {
        let mut table = cap::Vec::try_from_elem(u32::MAX, LZ_HASH_SIZE)?;
        let tbl = table.as_mut_slice();

        let mut pos = 0usize;
        let match_limit = input.len() - LZ_MIN_MATCH;

        while pos <= match_limit {
            let h = lz_hash4(input, pos);
            let prev = tbl[h];
            tbl[h] = pos.truncate_to::<u32>();

            let mut matched_len = 0usize;
            let mut matched_off = 0usize;
            if prev != u32::MAX {
                // Slots hold low position bits. Recover the distance modulo 2^32 so
                // the window keeps working beyond 4 GiB. Verify even stale hits.
                let dist = idx(tbl[h].wrapping_sub(prev));
                let cand = pos.saturating_sub(dist);
                if dist >= 1 && dist <= pos.min(LZ_MAX_OFFSET) && input[cand..cand + 4] == input[pos..pos + 4] {
                    let mut mlen = 4usize;
                    let max_mlen = input.len() - pos;
                    // Compare 8 bytes per step using little-endian XOR + `trailing_zeros` (SWAR).
                    while mlen + 8 <= max_mlen {
                        let a = u64::from_le_bytes([
                            input[cand + mlen],
                            input[cand + mlen + 1],
                            input[cand + mlen + 2],
                            input[cand + mlen + 3],
                            input[cand + mlen + 4],
                            input[cand + mlen + 5],
                            input[cand + mlen + 6],
                            input[cand + mlen + 7],
                        ]);
                        let b = u64::from_le_bytes([
                            input[pos + mlen],
                            input[pos + mlen + 1],
                            input[pos + mlen + 2],
                            input[pos + mlen + 3],
                            input[pos + mlen + 4],
                            input[pos + mlen + 5],
                            input[pos + mlen + 6],
                            input[pos + mlen + 7],
                        ]);
                        let diff = a ^ b;
                        if diff != 0 {
                            mlen += idx(diff.trailing_zeros() / 8);
                            break;
                        }
                        mlen += 8;
                    }
                    while mlen < max_mlen && input[cand + mlen] == input[pos + mlen] {
                        mlen += 1;
                    }
                    matched_len = mlen;
                    matched_off = dist;
                }
            }

            if matched_len >= LZ_MIN_MATCH {
                let lit_len = pos - anchor;
                let lit_code = lit_len.min(15).to_le_bytes()[0];
                let mat_code = (matched_len - 3).min(15).to_le_bytes()[0]; // 4..=17 -> 1..=14, >=18 -> 15
                tokens.try_push((lit_code << 4) | mat_code).map_err(|r| r.why)?;
                if lit_len >= 15 {
                    let extra = wire_len32("LZ77 literal run", lit_len, 15)?;
                    push_varint_u32(extra, &mut extra_lens)?;
                }
                if matched_len >= 18 {
                    let extra = wire_len32("LZ77 match run", matched_len, 18)?;
                    push_varint_u32(extra, &mut extra_lens)?;
                }
                literals.try_extend_from_slice(&input[anchor..pos])?;
                let [lo, hi, ..] = matched_off.to_le_bytes();
                offsets_lo.try_push(lo).map_err(|r| r.why)?;
                offsets_hi.try_push(hi).map_err(|r| r.why)?;

                // Seed hash table at the penultimate byte of the match for better chaining.
                let next_pos = pos + matched_len;
                if next_pos > pos + 2 && next_pos - 2 <= match_limit {
                    let h_tail = lz_hash4(input, next_pos - 2);
                    tbl[h_tail] = (next_pos - 2).truncate_to::<u32>();
                }
                pos = next_pos;
                anchor = pos;
            } else {
                pos += 1;
            }
        }
    }

    if anchor < input.len() {
        let lit_len = input.len() - anchor;
        let lit_code = lit_len.min(15).to_le_bytes()[0];
        tokens.try_push(lit_code << 4).map_err(|r| r.why)?; // mat_code = 0 => trailing literals only
        if lit_len >= 15 {
            let extra = wire_len32("LZ77 trailing literal run", lit_len, 15)?;
            push_varint_u32(extra, &mut extra_lens)?;
        }
        literals.try_extend_from_slice(&input[anchor..])?;
    }

    // Encode each of the 5 sub-streams with rANS (or raw if smaller), streaming directly into
    // `out` after a reserved header slot to eliminate an intermediate `payloads` buffer copy.
    let streams: [&[u8]; LZ_SUBSTREAM_COUNT] = [
        tokens.as_slice(),
        literals.as_slice(),
        offsets_lo.as_slice(),
        offsets_hi.as_slice(),
        extra_lens.as_slice(),
    ];
    let mut header_buf = [0u8; LZ_SUBSTREAM_COUNT * LZ_SUBSTREAM_HDR_BYTES];
    let sum_sub: usize = streams.iter().map(|s| s.len()).sum();
    let max_sub: usize = streams.iter().map(|s| s.len()).max().unwrap_or(0);
    let mut scratch = cap::Vec::new();
    let _ = scratch.try_reserve(max_sub.saturating_add(1024));

    let _ = out.try_reserve(header_buf.len().saturating_add(sum_sub));
    out.try_extend_from_slice(&header_buf)?;

    for (idx, &raw_sub) in streams.iter().enumerate() {
        let (is_rans, blob): (u8, &[u8]) = if !raw_sub.is_empty() {
            rans4_encode_into(raw_sub, &mut scratch)?;
            if scratch.len() < raw_sub.len() {
                (1, scratch.as_slice())
            } else {
                (0, raw_sub)
            }
        } else {
            (0, raw_sub)
        };
        let raw_len_u32 = wire_len32("LZ77 sub-stream raw length", raw_sub.len(), 0)?;
        let wire_len_u32 = wire_len32("LZ77 sub-stream wire length", blob.len(), 0)?;
        let h_off = idx * LZ_SUBSTREAM_HDR_BYTES;
        header_buf[h_off..h_off + 4].copy_from_slice(&raw_len_u32.to_le_bytes());
        header_buf[h_off + 4..h_off + 8].copy_from_slice(&wire_len_u32.to_le_bytes());
        header_buf[h_off + 8] = is_rans;
        out.try_extend_from_slice(blob)?;
    }

    out.as_mut_slice()[..header_buf.len()].copy_from_slice(&header_buf);
    Ok(())
}

/// A directory entry sliced from the frame before any scratch allocation.
#[derive(Clone, Copy)]
enum CheckedSubstream<'a> {
    Raw(&'a [u8]),
    Rans { wire: &'a [u8], len: usize },
}

impl<'a> CheckedSubstream<'a> {
    fn len(self) -> usize {
        match self {
            Self::Raw(bytes) => bytes.len(),
            Self::Rans { len, .. } => len,
        }
    }

    fn decode(self, buf: &'a mut cap::Vec<u8>) -> Result<&'a [u8], WireCodecError> using alloc: Alloc<'_> {
        match self {
            Self::Raw(bytes) => Ok(bytes),
            Self::Rans { wire, len } => {
                rans4_decode_into(wire, len, buf)?;
                Ok(buf.as_slice())
            }
        }
    }
}

fn lz_rans4_decode(
    body: &[u8],
    expected_len: usize,
    out: &mut impl FrameOutput,
) -> Result<(), WireCodecError> using alloc: Alloc<'_> {
    if expected_len == 0 {
        return Err(WireCodecError::Malformed { what: "LzRans4 requires non-empty output", at: 0 });
    }
    let hdr_total = LZ_SUBSTREAM_COUNT * LZ_SUBSTREAM_HDR_BYTES;
    if body.len() < hdr_total {
        return Err(WireCodecError::Malformed { what: "truncated LzRans4 sub-stream directory", at: 0 });
    }

    let mut streams = [CheckedSubstream::Raw(&[]); LZ_SUBSTREAM_COUNT];
    let mut cursor = hdr_total;

    for i in 0..LZ_SUBSTREAM_COUNT {
        let h_off = i * LZ_SUBSTREAM_HDR_BYTES;
        let len = idx(u32::from_le_bytes([body[h_off], body[h_off + 1], body[h_off + 2], body[h_off + 3]]));
        let wire_len = idx(u32::from_le_bytes([body[h_off + 4], body[h_off + 5], body[h_off + 6], body[h_off + 7]]));
        let end = cursor.checked_add(wire_len).ok_or(WireCodecError::Malformed {
            what: "LzRans4 sub-stream offset overflow",
            at: usize_to_u64(h_off),
        })?;
        let wire = body.get(cursor..end).ok_or(WireCodecError::Malformed {
            what: "truncated LzRans4 sub-stream payload",
            at: usize_to_u64(h_off),
        })?;
        streams[i] = match body[h_off + 8] {
            0 if wire_len == len => CheckedSubstream::Raw(wire),
            0 => return Err(WireCodecError::Malformed {
                what: "raw LZ77 sub-stream length mismatch",
                at: usize_to_u64(h_off),
            }),
            1 => CheckedSubstream::Rans { wire, len },
            _ => return Err(WireCodecError::Malformed {
                what: "invalid LzRans4 sub-stream mode",
                at: usize_to_u64(h_off + 8),
            }),
        };
        cursor = end;
    }
    if cursor != body.len() {
        return Err(WireCodecError::Malformed { what: "trailing bytes after LzRans4 sub-streams", at: usize_to_u64(cursor) });
    }

    // Strict pre-allocation bounds derived from `expected_len` (already checked <= `max_decoded_bytes`).
    let raw_lens = streams.map(CheckedSubstream::len);
    let tok_max = expected_len / LZ_MIN_MATCH + 1;
    // Each extra length covers at least 15 output bytes. A second varint
    // byte requires another 128 bytes, and subsequent thresholds only grow.
    let extra_max = expected_len / 15;
    if raw_lens[0] == 0 || raw_lens[0] > tok_max {
        return Err(WireCodecError::TooLarge {
            what: "LzRans4 tokens stream",
            len: usize_to_u64(raw_lens[0]),
            most: usize_to_u64(tok_max),
        });
    }
    if raw_lens[1] > expected_len {
        return Err(WireCodecError::TooLarge {
            what: "LzRans4 literals stream",
            len: usize_to_u64(raw_lens[1]),
            most: usize_to_u64(expected_len),
        });
    }
    // Each match consumes one offset and produces at least four bytes.
    // Only the final token may consist entirely of literals.
    let matches = raw_lens[2];
    if matches != raw_lens[3]
        || matches > raw_lens[0]
        || raw_lens[0] - matches > 1
        || matches > (expected_len - raw_lens[1]) / LZ_MIN_MATCH
    {
        return Err(WireCodecError::Malformed { what: "LzRans4 offset stream lengths inconsistent", at: 0 });
    }
    if raw_lens[4] > extra_max {
        return Err(WireCodecError::TooLarge {
            what: "LzRans4 extra lengths stream",
            len: usize_to_u64(raw_lens[4]),
            most: usize_to_u64(extra_max),
        });
    }

    let mut tokens = cap::Vec::new();
    let mut literals = cap::Vec::new();
    let mut offsets_lo = cap::Vec::new();
    let mut offsets_hi = cap::Vec::new();
    let mut extra_lens = cap::Vec::new();

    let tok_slice = streams[0].decode(&mut tokens)?;
    let lit_slice = streams[1].decode(&mut literals)?;
    let lo_slice = streams[2].decode(&mut offsets_lo)?;
    let hi_slice = streams[3].decode(&mut offsets_hi)?;
    let extra_slice = streams[4].decode(&mut extra_lens)?;

    let mut lit_pos = 0usize;
    let mut off_pos = 0usize;
    let mut extra_pos = 0usize;

    for (tok_idx, &tok) in tok_slice.iter().enumerate() {
        let lit_code = usize::from(tok >> 4);
        let mat_code = usize::from(tok & 0x0F);

        let lit_len = if lit_code == 15 {
            let extra = idx(read_varint_u32(extra_slice, &mut extra_pos)?);
            15usize.checked_add(extra).ok_or(WireCodecError::Malformed { what: "LZ77 literal len overflow", at: 0 })?
        } else {
            lit_code
        };
        let match_len = if mat_code == 0 {
            if tok_idx + 1 != tok_slice.len() {
                return Err(WireCodecError::Malformed {
                    what: "end-of-block literal-only token before final token",
                    at: usize_to_u64(tok_idx),
                });
            }
            if lit_len == 0 {
                return Err(WireCodecError::Malformed {
                    what: "empty trailing literal-only LZ77 token",
                    at: usize_to_u64(tok_idx),
                });
            }
            0
        } else if mat_code == 15 {
            let extra = idx(read_varint_u32(extra_slice, &mut extra_pos)?);
            18usize.checked_add(extra).ok_or(WireCodecError::Malformed { what: "LZ77 match len overflow", at: 0 })?
        } else {
            mat_code + 3
        };

        if lit_len > 0 {
            let lit_end = lit_pos.checked_add(lit_len).ok_or(WireCodecError::Malformed {
                what: "LZ77 literal slice overflow",
                at: 0,
            })?;
            let lits = lit_slice.get(lit_pos..lit_end).ok_or(WireCodecError::Malformed {
                what: "LZ77 literals exhausted",
                at: usize_to_u64(lit_pos),
            })?;
            let new_len = out.len().checked_add(lit_len).ok_or(WireCodecError::Malformed {
                what: "LZ77 output length overflow",
                at: 0,
            })?;
            if new_len > expected_len {
                return Err(WireCodecError::Malformed { what: "LZ77 literals exceed declared output length", at: 0 });
            }
            out.try_extend_from_slice(lits)?;
            lit_pos = lit_end;
        }

        if match_len > 0 {
            if off_pos >= lo_slice.len() {
                return Err(WireCodecError::Malformed { what: "LZ77 offsets exhausted", at: usize_to_u64(off_pos) });
            }
            let offset = usize::from(u16::from_le_bytes([lo_slice[off_pos], hi_slice[off_pos]]));
            off_pos += 1;
            if offset == 0 || offset > out.len() {
                return Err(WireCodecError::Malformed { what: "LZ77 match offset out of window", at: usize_to_u64(off_pos) });
            }
            let new_len = out.len().checked_add(match_len).ok_or(WireCodecError::Malformed {
                what: "LZ77 output length overflow",
                at: 0,
            })?;
            if new_len > expected_len {
                return Err(WireCodecError::Malformed { what: "LZ77 match exceeds declared output length", at: 0 });
            }
            let dst = out.len();
            let src = dst - offset;
            out.try_resize_zeroed(new_len)?;
            let buf = &mut **out;
            if offset >= match_len {
                buf.copy_within(src..src + match_len, dst);
            } else if offset == 1 {
                let b = buf[src];
                buf[dst..new_len].fill(b);
            } else {
                // Overlapping RLE/periodic match: seed the first `offset` bytes, then double
                // via bulk `copy_within` in `O(log match_len)` copies instead of byte-by-byte.
                buf.copy_within(src..src + offset, dst);
                let mut copied = offset;
                while copied < match_len {
                    let step = copied.min(match_len - copied);
                    buf.copy_within(dst..dst + step, dst + copied);
                    copied += step;
                }
            }
        }
    }

    if lit_pos != lit_slice.len() || off_pos != lo_slice.len() || extra_pos != extra_slice.len() {
        return Err(WireCodecError::Malformed {
            what: "unconsumed bytes remaining in LzRans4 sub-streams",
            at: 0,
        });
    }
    if out.len() != expected_len {
        return Err(WireCodecError::Malformed {
            what: "LzRans4 decoded length disagrees with uncompressed_len",
            at: 0,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use blaze_own::{Alloc, AllocFailure, cap::Vec};
    use blaze_sim::Config;

    use super::{
        DecodePlant, EncodedMeta, FLAG_AARCH64_BCJ_TRANSPOSE, FLAG_X86_64_BCJ, HEADER_LEN,
        Method, PayloadKind, VERSION, WireCodecError, decode_fastlanes_u32, decode_fastlanes_u64,
        decode_payload_inner, decode_record, decode_typed_record, encode_fastlanes_u32,
        encode_fastlanes_u64, encode_frame, inspect_code_frame, lz_rans4_encode, rans4_encode_into,
        usize_to_u64,
    };
    use crate::declared::{Fields, Reflected, assert_declared};
    use blaze_format_core::test_writer::TestHeap;
    use crate::{Part, Record, SchemaHash, Slice, Writer, WriterOpts, must_ok, open, schema_of};

    fn heap() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    /// Encode an AArch64 `BL` instruction calling `target_word` from `pc_word`.
    fn aarch64_bl(pc_word: usize, target_word: isize) -> u32 {
        let rel = must_ok(i32::try_from(target_word - pc_word.cast_signed()), "test branch displacement");
        0x9400_0000 | (rel.cast_unsigned() & 0x03FF_FFFF)
    }

    /// Encode an AArch64 `B` instruction jumping to `target_word` from `pc_word`.
    fn aarch64_b(pc_word: usize, target_word: isize) -> u32 {
        let rel = must_ok(i32::try_from(target_word - pc_word.cast_signed()), "test branch displacement");
        0x1400_0000 | (rel.cast_unsigned() & 0x03FF_FFFF)
    }

    /// Encode an AArch64 `ADRP Xd, target_page` at instruction word index `pc_word`.
    fn aarch64_adrp(pc_word: usize, target_page: isize, rd: u32) -> u32 {
        let pc_page = (pc_word >> 10).cast_signed();
        let rel_page = must_ok(i32::try_from(target_page - pc_page), "test page delta").cast_unsigned() & 0x1F_FFFF;
        let immlo = rel_page & 0x3;
        let immhi = (rel_page >> 2) & 0x7_FFFF;
        0x9000_0000 | (immlo << 29) | (immhi << 5) | (rd & 0x1F)
    }

    /// Synthesize a realistic AArch64 machine code stream (`CodeRecord`) with repeated prologues,
    /// `BL` calls to shared runtime helpers, `ADRP`+`ADD` page references, and `B` branches.
    fn synthetic_aarch64_code(blocks: usize) -> Vec<u8> using alloc: Alloc<'_> {
        let mut raw = Vec::with_capacity(blocks * 32);
        let mut pc = 0usize;
        for b in 0..blocks {
            // stp x29, x30, [sp, #-16]! ; mov x29, sp
            let seq = [
                0xA9BF_7BFD_u32,
                0x9100_03FD_u32,
                aarch64_adrp(pc + 2, 0x120 + (b % 4).cast_signed(), 0),
                0x9101_0000_u32 | ((must_ok(u32::try_from(b), "test offset") & 0xF) << 10), // add x0, x0, #imm
                aarch64_bl(pc + 4, 0x4000 + (b % 3).cast_signed() * 16),
                aarch64_b(pc + 5, pc.cast_signed() + 7),
                0xA8C1_7BFD_u32, // ldp x29, x30, [sp], #16
                0xD65F_03C0_u32, // ret
            ];
            for insn in seq {
                raw.extend_from_slice(&insn.to_le_bytes());
                pc += 1;
            }
        }
        raw
    }

    /// Synthesize a realistic x86-64 machine code stream with repeated `E8 CALL rel32` and `E9 JMP rel32`.
    fn synthetic_x86_64_code(blocks: usize) -> Vec<u8> using alloc: Alloc<'_> {
        let mut raw = Vec::with_capacity(blocks * 20);
        let helpers: [i32; 3] = [0x1_0000, 0x1_0200, 0x1_0400];
        for b in 0..blocks {
            // push rbp; mov rbp, rsp; sub rsp, 0x20
            raw.extend_from_slice(&[0x55, 0x48, 0x89, 0xE5, 0x48, 0x83, 0xEC, 0x20]);
            // call helper[b % 3]
            let call_next = must_ok(i32::try_from(raw.len() + 5), "test offset");
            let rel_call = helpers[b % helpers.len()].wrapping_sub(call_next);
            raw.push(0xE8);
            raw.extend_from_slice(&rel_call.to_le_bytes());
            // jmp target
            let jmp_next = must_ok(i32::try_from(raw.len() + 5), "test offset");
            let rel_jmp = 0x2_0000_i32.wrapping_sub(jmp_next);
            raw.push(0xE9);
            raw.extend_from_slice(&rel_jmp.to_le_bytes());
            // add rsp, 0x20; pop rbp; ret
            raw.extend_from_slice(&[0x48, 0x83, 0xC4, 0x20, 0x5D, 0xC3]);
        }
        raw
    }

    fn round_trip_assert(kind: PayloadKind, raw: &[u8], wire: &mut Vec<u8>) -> EncodedMeta using alloc: Alloc<'_> {
        let meta = must_ok(encode_frame(kind, raw, wire), "encode_frame");
        assert_eq!(meta.raw_len, raw.len());
        assert_eq!(meta.wire_len, wire.len());
        assert!(
            wire.len() <= raw.len() + HEADER_LEN,
            "BZWC01 must never expand past 56-byte header: kind={kind:?} wire={} raw={}",
            wire.len(),
            raw.len()
        );

        let mut wire2 = Vec::new();
        must_ok(encode_frame(kind, raw, &mut wire2), "deterministic re-encode");
        assert_eq!(wire.as_slice(), wire2.as_slice(), "encoding must be deterministic");

        let mut decoded = Vec::new();
        let hdr = must_ok(
            decode_payload_inner(wire.as_slice(), usize_to_u64(raw.len()), &mut decoded, DecodePlant::None),
            "decode payload",
        );
        assert_eq!(hdr.kind, kind);
        assert_eq!(hdr.method, meta.method);
        assert_eq!(hdr.flags, meta.flags);
        assert_eq!(hdr.uncompressed_len, usize_to_u64(raw.len()));
        assert_eq!(hdr.digest, meta.digest);
        assert_eq!(decoded.as_slice(), raw, "lossless round-trip failed for {kind:?}");
        meta
    }

    #[test]
    fn checked_raw_code_borrows_verified_bytes_and_enforces_limits() {
        with alloc = heap() {
            let mut wire = Vec::new();
            let mut out = Vec::new();
            let raw = &[0x13, 0x37];
            for kind in [PayloadKind::Aarch64Code, PayloadKind::X86_64Code] {
                let meta = must_ok(encode_frame(kind, raw, &mut wire), "encode raw");
                assert_eq!(meta.method, Method::Raw);
                let frame = must_ok(inspect_code_frame(wire.as_slice()), "inspect raw");
                assert_eq!(frame.header().kind, kind);
                assert_eq!(frame.wire(), wire.as_slice());
                assert_eq!(frame.body(), raw);
                assert!(!frame.is_compressed());
                assert_eq!(frame.verified_raw_payload(), Some(&wire.as_slice()[HEADER_LEN..]));
                assert_eq!(frame.decode_into(2, &mut out), Ok(frame.header()));
                assert_eq!(out.as_slice(), raw);
                assert!(matches!(frame.decode_into(1, &mut out), Err(WireCodecError::TooLarge { .. })));
                assert!(out.is_empty());

                wire[24] ^= 1;
                assert!(matches!(inspect_code_frame(wire.as_slice()), Err(WireCodecError::DigestMismatch { .. })));
                wire[24] ^= 1;
                wire[16] = 1;
                assert!(matches!(inspect_code_frame(wire.as_slice()), Err(WireCodecError::Malformed { .. })));
            }
            must_ok(encode_frame(PayloadKind::RawBytes, raw, &mut wire), "encode data");
            assert!(matches!(inspect_code_frame(wire.as_slice()), Err(WireCodecError::Malformed { .. })));
        }
    }

    #[test]
    fn checked_entropy_code_defers_payload_verification_until_decode() {
        with alloc = heap() {
            let raw = [0x90u8; 256];
            let mut wire = Vec::new();
            let mut body = Vec::new();
            let mut out = Vec::new();
            for method in [Method::Rans4, Method::LzRans4] {
                must_ok(encode_frame(PayloadKind::X86_64Code, &raw, &mut wire), "encode header");
                // Force both methods independently of the encoder's size heuristic.
                wire.truncate(HEADER_LEN);
                wire[9] = method.to_byte();
                wire[10] = 0;
                assert!(matches!(inspect_code_frame(wire.as_slice()), Err(WireCodecError::Malformed { .. })));
                if method == Method::Rans4 {
                    must_ok(rans4_encode_into(&raw, &mut body), "rANS");
                } else {
                    must_ok(lz_rans4_encode(&raw, &mut body), "LZ");
                }
                wire.extend_from_slice(body.as_slice());
                let frame = must_ok(inspect_code_frame(wire.as_slice()), "inspect compressed");
                assert!(frame.is_compressed());
                assert_eq!(frame.body(), body.as_slice());
                assert_eq!(frame.verified_raw_payload(), None);
                assert_eq!(frame.decode_into(256, &mut out), Ok(frame.header()));
                assert_eq!(out.as_slice(), &raw);

                wire[24] ^= 1;
                let frame = must_ok(inspect_code_frame(wire.as_slice()), "envelope only");
                assert!(matches!(frame.decode_into(256, &mut out), Err(WireCodecError::DigestMismatch { .. })));
                assert!(out.is_empty());
                wire.as_mut_slice()[24..HEADER_LEN].fill(0);
                assert!(matches!(inspect_code_frame(wire.as_slice()), Err(WireCodecError::Malformed { .. })));
            }
        }
    }

    #[test]
    fn empty_code_envelopes_agree_with_the_decoder() {
        with alloc = heap() {
            let mut wire = Vec::new();
            let mut out = Vec::new();
            let meta = must_ok(encode_frame(PayloadKind::Aarch64Code, &[], &mut wire), "empty");
            assert_eq!(meta.method, Method::Raw);
            for method in [Method::Raw, Method::Rans4, Method::LzRans4] {
                wire.truncate(HEADER_LEN);
                wire[9] = method.to_byte();
                let frame = inspect_code_frame(wire.as_slice());
                assert_eq!(frame.is_ok(), method != Method::LzRans4);
                assert_eq!(frame.is_ok(), decode_payload_inner(wire.as_slice(), 0, &mut out, DecodePlant::None).is_ok());
                wire[24] ^= 1;
                assert!(inspect_code_frame(wire.as_slice()).is_err());
                assert!(decode_payload_inner(wire.as_slice(), 0, &mut out, DecodePlant::None).is_err());
                wire[24] ^= 1;
                wire.push(0);
                assert!(inspect_code_frame(wire.as_slice()).is_err());
                assert!(decode_payload_inner(wire.as_slice(), 0, &mut out, DecodePlant::None).is_err());
            }
        }
    }

    #[test]
    fn edge_inputs_round_trip_across_all_payload_kinds() {
        with alloc = heap() {
            let all_kinds = [
                PayloadKind::MonotonicU32,
                PayloadKind::MonotonicU64,
                PayloadKind::SymbolIds,
                PayloadKind::Aarch64Code,
                PayloadKind::X86_64Code,
                PayloadKind::Tags,
                PayloadKind::RawBytes,
            ];

            // Empty, 1-byte, 3-byte, 4-byte, 5-byte, 7-byte, 8-byte, non-multiple of 128, exact 128, 129, 257.
            let lengths = [0usize, 1, 3, 4, 5, 7, 8, 15, 16, 17, 508, 512, 516, 1023, 1024, 1029];
            let raw: [u8; 1029] = core::array::from_fn(|i| ((i * 37) ^ (i >> 3)).to_le_bytes()[0]);
            for kind in all_kinds {
                for &len in &lengths {
                    let mut wire = Vec::new();
                    round_trip_assert(kind, &raw[..len], &mut wire);
                }
            }
        }
    }

    #[test]
    fn bit_width_edge_cases_0_32_64_round_trip() {
        with alloc = heap() {
            // bit_width == 0 (constant stride) for u32 and u64.
            let mut const_u32 = [0u8; 300 * 4];
            let mut const_u64 = [0u8; 300 * 8];
            for (chunk, i) in const_u32.chunks_exact_mut(4).zip(0u32..) {
                chunk.copy_from_slice(&(1000 + i * 8).to_le_bytes());
            }
            for (chunk, i) in const_u64.chunks_exact_mut(8).zip(0u64..) {
                chunk.copy_from_slice(&(10_000_000_000 + i * 16).to_le_bytes());
            }
            let mut wire = Vec::new();
            let m32 = round_trip_assert(PayloadKind::MonotonicU32, const_u32.as_slice(), &mut wire);
            assert_eq!(m32.method, Method::FastLanesDelta);
            assert!(m32.wire_len < const_u32.len() / 10, "constant stride u32 must pack with bit_width=0");

            let m64 = round_trip_assert(PayloadKind::MonotonicU64, const_u64.as_slice(), &mut wire);
            assert_eq!(m64.method, Method::FastLanesDelta);
            assert!(m64.wire_len < const_u64.len() / 10, "constant stride u64 must pack with bit_width=0");

            // bit_width == 32 (full u32 dynamic range inside one block) and bit_width == 64 (full u64).
            let extreme_u32: [u32; 8] = [0, u32::MAX, 1, u32::MAX - 1, 0x8000_0000, 0x7FFF_FFFF, 0, u32::MAX];
            let buf32 = extreme_u32.map(u32::to_le_bytes);
            let buf32 = buf32.as_flattened();
            // Directly exercise encode/decode_fastlanes_u32 with bit_width=32!
            let mut fl32 = Vec::new();
            must_ok(encode_fastlanes_u32(buf32, &mut fl32), "fl32");
            let mut dec32 = Vec::new();
            must_ok(decode_fastlanes_u32(fl32.as_slice(), buf32.len(), &mut dec32), "dec32");
            assert_eq!(dec32.as_slice(), buf32);

            let extreme_u64: [u64; 8] = [0, u64::MAX, 1, u64::MAX - 1, 1u64 << 63, (1u64 << 63) - 1, 0, u64::MAX];
            let buf64 = extreme_u64.map(u64::to_le_bytes);
            let buf64 = buf64.as_flattened();
            let mut fl64 = Vec::new();
            must_ok(encode_fastlanes_u64(buf64, &mut fl64), "fl64");
            let mut dec64 = Vec::new();
            must_ok(decode_fastlanes_u64(fl64.as_slice(), buf64.len(), &mut dec64), "dec64");
            assert_eq!(dec64.as_slice(), buf64);

            // Signed negative-delta jitter (non-monotonic spans) packs tightly without overflow.
            let mut jitter = [0u8; 256 * 4];
            let mut cur = 50_000u32;
            for (chunk, i) in jitter.chunks_exact_mut(4).zip(0u32..) {
                cur = if i % 2 == 0 { cur.wrapping_add(3) } else { cur.wrapping_sub(1) };
                chunk.copy_from_slice(&cur.to_le_bytes());
            }
            let mj = round_trip_assert(PayloadKind::MonotonicU32, jitter.as_slice(), &mut wire);
            assert_eq!(mj.method, Method::FastLanesDelta);
            assert!(mj.wire_len < jitter.len() / 3);
        }
    }

    #[test]
    fn structured_columns_and_code_achieve_under_half_ratio() {
        with alloc = heap() {
            // Rule 23 (test-the-cause): verify structured transforms + entropy coding genuinely fire
            // and achieve < 0.5x wire ratio (not falling back to `Method::Raw`).

            // 1. MonotonicU32 spans column (1024 entries = 4096 B).
            let mut spans = [0u8; 1024 * 4];
            let mut pos = 128u32;
            for (chunk, i) in spans.chunks_exact_mut(4).zip(0u32..) {
                chunk.copy_from_slice(&pos.to_le_bytes());
                pos += 4 + (i % 13);
            }
            let mut wire = Vec::new();
            let meta_spans = round_trip_assert(PayloadKind::MonotonicU32, spans.as_slice(), &mut wire);
            assert_eq!(meta_spans.method, Method::FastLanesDelta);
            assert!(
                meta_spans.wire_len * 2 < spans.len(),
                "MonotonicU32 ratio must be < 0.5x: wire={} raw={}",
                meta_spans.wire_len,
                spans.len()
            );

            // 2. MonotonicU64 offsets column (512 entries = 4096 B).
            let mut offs64 = [0u8; 512 * 8];
            let mut off = 1_000_000_000u64;
            for (chunk, i) in offs64.chunks_exact_mut(8).zip(0u64..) {
                chunk.copy_from_slice(&off.to_le_bytes());
                off += 16 + (i % 31);
            }
            let meta_u64 = round_trip_assert(PayloadKind::MonotonicU64, offs64.as_slice(), &mut wire);
            assert_eq!(meta_u64.method, Method::FastLanesDelta);
            assert!(
                meta_u64.wire_len * 2 < offs64.len(),
                "MonotonicU64 ratio must be < 0.5x: wire={} raw={}",
                meta_u64.wire_len,
                offs64.len()
            );

            // 3. SymbolIds column (1024 refs over 48 distinct DefIds = 4096 B).
            let mut syms = [0u8; 1024 * 4];
            for (chunk, i) in syms.chunks_exact_mut(4).zip(0u32..) {
                let id = 10_000 + ((i * 7 + (i >> 2)) % 48) * 19;
                chunk.copy_from_slice(&id.to_le_bytes());
            }
            let meta_syms = round_trip_assert(PayloadKind::SymbolIds, syms.as_slice(), &mut wire);
            assert_eq!(meta_syms.method, Method::DictBitPack);
            assert!(
                meta_syms.wire_len * 2 < syms.len(),
                "SymbolIds ratio must be < 0.5x: wire={} raw={}",
                meta_syms.wire_len,
                syms.len()
            );

            // 4. Aarch64Code stream (256 functions/blocks = 8192 B).
            let arm64 = synthetic_aarch64_code(256);
            let meta_arm = round_trip_assert(PayloadKind::Aarch64Code, arm64.as_slice(), &mut wire);
            assert_ne!(meta_arm.method, Method::Raw);
            assert_eq!(meta_arm.flags, FLAG_AARCH64_BCJ_TRANSPOSE);
            assert!(
                meta_arm.wire_len * 2 < arm64.len(),
                "Aarch64Code ratio must be < 0.5x: wire={} raw={}",
                meta_arm.wire_len,
                arm64.len()
            );

            // 5. X86_64Code stream (256 blocks = 6144 B).
            let x64 = synthetic_x86_64_code(256);
            let meta_x64 = round_trip_assert(PayloadKind::X86_64Code, x64.as_slice(), &mut wire);
            assert_ne!(meta_x64.method, Method::Raw);
            assert_eq!(meta_x64.flags, FLAG_X86_64_BCJ);
            assert!(
                meta_x64.wire_len * 2 < x64.len(),
                "X86_64Code ratio must be < 0.5x: wire={} raw={}",
                meta_x64.wire_len,
                x64.len()
            );

            // 6. Tags / IR opcodes stream (4096 bytes of skewed opcode tags).
            let tags: [u8; 4096] = core::array::from_fn(|i| match i % 4 {
                0 => 1,
                1 => 2,
                _ => (i % 7).to_le_bytes()[0],
            });
            let meta_tags = round_trip_assert(PayloadKind::Tags, tags.as_slice(), &mut wire);
            assert_ne!(meta_tags.method, Method::Raw);
            assert!(
                meta_tags.wire_len * 2 < tags.len(),
                "Tags ratio must be < 0.5x: wire={} raw={}",
                meta_tags.wire_len,
                tags.len()
            );

            // 7. Incompressible pseudorandom noise automatically picks Method::Raw (<= raw + 56 B).
            let mut noise = [0u8; 2048];
            let mut s = 0x9E37_79B9_7F4A_7C15_u64;
            for byte in &mut noise {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                *byte = s.to_be_bytes()[0];
            }
            let meta_noise = round_trip_assert(PayloadKind::RawBytes, noise.as_slice(), &mut wire);
            assert_eq!(meta_noise.method, Method::Raw);
            assert_eq!(meta_noise.wire_len, noise.len() + HEADER_LEN);
        }
    }

    #[test]
    fn security_corruption_truncation_and_size_bomb_refused() {
        with alloc = heap() {
            let arm64 = synthetic_aarch64_code(32);
            let mut wire = Vec::new();
            round_trip_assert(PayloadKind::Aarch64Code, arm64.as_slice(), &mut wire);

            // 1. Declared uncompressed size bomb MUST be rejected BEFORE allocating.
            let mut bomb = Vec::with_capacity(wire.len());
            bomb.extend_from_slice(wire.as_slice());
            bomb.as_mut_slice()[16..24].copy_from_slice(&(1u64 << 50).to_le_bytes());
            let mut out = Vec::new();
            assert!(matches!(
                decode_payload_inner(bomb.as_slice(), 64 << 20, &mut out, DecodePlant::None),
                Err(WireCodecError::TooLarge { what: "declared uncompressed payload", .. })
            ));
            assert!(out.is_empty());

            // Caller cap exact-1 below real size is also refused before allocation.
            assert!(matches!(
                decode_payload_inner(wire.as_slice(), usize_to_u64(arm64.len() - 1), &mut out, DecodePlant::None),
                Err(WireCodecError::TooLarge { what: "declared uncompressed payload", .. })
            ));

            // 2. Every truncation prefix of `wire` must fail cleanly.
            let limit = usize_to_u64(arm64.len() * 2);
            for cut in 0..wire.len() {
                assert!(
                    decode_payload_inner(&wire.as_slice()[..cut], limit, &mut out, DecodePlant::None).is_err(),
                    "truncation at {cut} must be refused"
                );
                assert!(out.is_empty());
            }

            // 3. Flipping EVERY SINGLE BYTE in the wire frame must fail cleanly!
            let mut mutated = Vec::with_capacity(wire.len());
            for pos in 0..wire.len() {
                mutated.clear();
                mutated.extend_from_slice(wire.as_slice());
                mutated.as_mut_slice()[pos] ^= 0x01;
                assert!(
                    decode_payload_inner(mutated.as_slice(), limit, &mut out, DecodePlant::None).is_err(),
                    "bit flip at wire byte {pos} slipped past BZWC01 verification"
                );
                assert!(out.is_empty(), "failed decode must leave output empty");
            }
        }
    }

    #[test]
    fn previous_magic_and_version_are_refused() {
        with alloc = heap() {
            let mut wire = Vec::new();
            round_trip_assert(PayloadKind::RawBytes, b"hello BZWC01 wire codec", &mut wire);

            let mut bad_magic = Vec::with_capacity(wire.len());
            bad_magic.extend_from_slice(wire.as_slice());
            bad_magic.as_mut_slice()[0..6].copy_from_slice(b"BZWC00");
            let mut out = Vec::new();
            assert!(matches!(
                decode_payload_inner(bad_magic.as_slice(), 1024, &mut out, DecodePlant::None),
                Err(WireCodecError::BadMagic { found: [b'B', b'Z', b'W', b'C', b'0', b'0'] })
            ));

            let mut bad_ver = Vec::with_capacity(wire.len());
            bad_ver.extend_from_slice(wire.as_slice());
            bad_ver.as_mut_slice()[6..8].copy_from_slice(&0u16.to_le_bytes());
            assert!(matches!(
                decode_payload_inner(bad_ver.as_slice(), 1024, &mut out, DecodePlant::None),
                Err(WireCodecError::UnsupportedVersion { found: 0, wanted: VERSION })
            ));
        }
    }

    #[test]
    fn planted_bug_controls_catch_skipped_bcj_inverse_and_skipped_digest() {
        with alloc = heap() {

            // Plant 1: Skipping AArch64 BCJ reverse transform MUST be caught immediately by BLAKE3!
            let arm64 = synthetic_aarch64_code(16);
            let mut wire_arm = Vec::new();
            round_trip_assert(PayloadKind::Aarch64Code, arm64.as_slice(), &mut wire_arm);
            let mut out = Vec::new();
            assert!(
                matches!(
                    decode_payload_inner(
                        wire_arm.as_slice(),
                        usize_to_u64(arm64.len()),
                        &mut out,
                        DecodePlant::SkipBcjInverse,
                    ),
                    Err(WireCodecError::DigestMismatch { .. })
                ),
                "planted SkipBcjInverse on Aarch64Code must be caught by BLAKE3 oracle"
            );

            // Plant 1b: Skipping x86-64 BCJ reverse transform MUST be caught immediately by BLAKE3!
            let x64 = synthetic_x86_64_code(16);
            let mut wire_x64 = Vec::new();
            round_trip_assert(PayloadKind::X86_64Code, x64.as_slice(), &mut wire_x64);
            assert!(
                matches!(
                    decode_payload_inner(
                        wire_x64.as_slice(),
                        usize_to_u64(x64.len()),
                        &mut out,
                        DecodePlant::SkipBcjInverse,
                    ),
                    Err(WireCodecError::DigestMismatch { .. })
                ),
                "planted SkipBcjInverse on X86_64Code must be caught by BLAKE3 oracle"
            );

            // Plant 2: Corrupted digest on a Raw frame is caught normally, but slips through ONLY
            // when SkipDigestVerify is planted (proving the oracle tests the actual BLAKE3 check!).
            let raw_payload = b"raw incompressible-short";
            let mut wire_raw = Vec::new();
            let meta_raw = round_trip_assert(PayloadKind::RawBytes, raw_payload, &mut wire_raw);
            assert_eq!(meta_raw.method, Method::Raw);
            let mut tampered = Vec::with_capacity(wire_raw.len());
            tampered.extend_from_slice(wire_raw.as_slice());
            // Flip the last payload byte.
            let last = tampered.len() - 1;
            tampered.as_mut_slice()[last] ^= 0x80;
            assert!(matches!(
                decode_payload_inner(tampered.as_slice(), 1024, &mut out, DecodePlant::None),
                Err(WireCodecError::DigestMismatch { .. })
            ));
            assert!(
                decode_payload_inner(
                    tampered.as_slice(),
                    1024,
                    &mut out,
                    DecodePlant::SkipDigestVerify,
                )
                .is_ok(),
                "planted SkipDigestVerify must expose the tampered payload (proving check is live)"
            );
            assert_ne!(out.as_slice(), raw_payload);
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    #[repr(C)]
    struct WireSampleRecord {
        offsets: Slice<u32>,
        checksum: u64,
    }

    impl WireSampleRecord {
        const OFFSETS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("offsets");
        const CHECKSUM: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("checksum");
    }

    const _: () = assert!(
        size_of::<WireSampleRecord>() == size_of::<Slice<u32>>() + size_of::<u64>(),
        "WireSampleRecord has padding: order its fields by alignment",
    );

    impl crate::declared::Declared for WireSampleRecord {
        const SCHEMA: SchemaHash = schema_of(&[
            Part::Str("WireSampleRecord"),
            Part::U64(1),
            Part::Str("offsets"),
            Part::U64(usize_to_u64(Self::OFFSETS)),
            Part::Schema(<Slice<u32> as Record>::SCHEMA),
            Part::Str("checksum"),
            Part::U64(usize_to_u64(Self::CHECKSUM)),
            Part::Schema(<u64 as Record>::SCHEMA),
        ]);
        type Layout = Fields<(Slice<u32>, (u64, ()))>;
    }

    const _: () = assert_declared::<WireSampleRecord>();

    #[test]
    fn decode_record_reports_refusal_of_the_final_aligned_copy() {
        with alloc = heap() {
            let raw = [0u8; crate::ALIGN + 1];
            let mut wire = Vec::new();
            round_trip_assert(PayloadKind::MonotonicU32, &raw, &mut wire);
            // The decoded byte vector succeeds. Refuse the two aligned blocks it is copied into.
            let failing = blaze_own::testing::FailAt::at(blaze_own::testing::Counting::new(heap()), 1);
            assert!(matches!(
                decode_record(wire.as_slice(), usize_to_u64(raw.len()), &failing),
                Err(WireCodecError::Alloc(AllocFailure::Refused { layout, .. }))
                    if layout.align() == crate::ALIGN && layout.size() == 2 * crate::ALIGN
            ));
            failing.inner().assert_empty();
        }
    }

    #[test]
    fn decode_record_unpacks_aligned_blaze_format_record_zero_copy() {
        with alloc = heap() {
            let mut writer = Writer::new(WriterOpts {
                schema: WireSampleRecord::SCHEMA,
                alloc: TestHeap,
                capacity: None,
            });
            let vals: [u32; 64] = core::array::from_fn(|i| 100 + must_ok(u32::try_from(i), "test offset") * 4);
            let slice_ref = writer.push_slice(&vals);
            let at = writer.next::<WireSampleRecord>();
            let field = at + usize_to_u64(WireSampleRecord::OFFSETS);
            let root = WireSampleRecord {
                offsets: Slice::between(field, slice_ref, vals.len()),
                checksum: 0xDEAD_BEEF_CAFE_BABE,
            };
            let written = writer.push(&root);
            let bytes = writer.finish(written);

            let mut wire = Vec::new();
            must_ok(encode_frame(PayloadKind::RawBytes, bytes.as_slice(), &mut wire), "encode record");

            let (hdr, aligned) = must_ok(
                decode_typed_record::<WireSampleRecord, _>(wire.as_slice(), usize_to_u64(bytes.len()), heap()),
                "decode aligned record",
            );
            assert_eq!(hdr.uncompressed_len, usize_to_u64(bytes.len()));
            assert!(aligned.as_ptr().addr().is_multiple_of(crate::ALIGN), "record must be ALIGN-aligned for mmap/zero-copy");
            let opened = must_ok(open::<WireSampleRecord>(&aligned), "zero-copy open");
            assert_eq!(opened.checksum, 0xDEAD_BEEF_CAFE_BABE);
            assert_eq!(opened.offsets.get(&aligned), &vals);
        }
    }

    #[test]
    fn dst_property_round_trips_all_five_payload_families() {
        let kinds = [
            PayloadKind::MonotonicU32,
            PayloadKind::MonotonicU64,
            PayloadKind::SymbolIds,
            PayloadKind::Aarch64Code,
            PayloadKind::X86_64Code,
            PayloadKind::Tags,
            PayloadKind::RawBytes,
        ];
        blaze_sim::check(Config::cases(96), |tape| {
            with alloc = heap() {
                let kind = kinds[must_ok(usize::try_from(tape.below(usize_to_u64(kinds.len()), "payload kind")), "kind index")];
                let len = must_ok(usize::try_from(tape.below(1536, "payload len")), "bounded draw");
                let structured = tape.one_in(2, "structured");
                let mut raw = Vec::with_capacity(len);

                if structured {
                    match kind {
                        PayloadKind::MonotonicU32 => {
                            let mut v = must_ok(u32::try_from(tape.below(10_000, "base u32")), "bounded draw");
                            for _ in 0..(len / 4) {
                                raw.extend_from_slice(&v.to_le_bytes());
                                v = v.wrapping_add(must_ok(u32::try_from(tape.below(64, "delta")), "bounded draw"));
                            }
                            for _ in 0..(len % 4) {
                                raw.push(must_ok(u8::try_from(tape.below(256, "tail")), "bounded draw"));
                            }
                        }
                        PayloadKind::MonotonicU64 => {
                            let mut v = tape.below(1_000_000, "base u64");
                            for _ in 0..(len / 8) {
                                raw.extend_from_slice(&v.to_le_bytes());
                                v = v.wrapping_add(tape.below(128, "delta64"));
                            }
                            for _ in 0..(len % 8) {
                                raw.push(must_ok(u8::try_from(tape.below(256, "tail")), "bounded draw"));
                            }
                        }
                        PayloadKind::SymbolIds => {
                            let vocab = 1 + must_ok(u32::try_from(tape.below(32, "vocab")), "bounded draw");
                            for _ in 0..(len / 4) {
                                let sym = 500 + must_ok(u32::try_from(tape.below(u64::from(vocab), "sym")), "bounded draw") * 17;
                                raw.extend_from_slice(&sym.to_le_bytes());
                            }
                            for _ in 0..(len % 4) {
                                raw.push(must_ok(u8::try_from(tape.below(256, "tail")), "bounded draw"));
                            }
                        }
                        PayloadKind::Aarch64Code => {
                            let words = len / 4;
                            for pc in 0..words {
                                let pick = tape.below(4, "arm op");
                                let insn = match pick {
                                    0 => aarch64_bl(pc, 512),
                                    1 => aarch64_b(pc, 256),
                                    2 => aarch64_adrp(pc, 16, must_ok(u32::try_from(pc), "test offset") & 3),
                                    _ => 0xD65F_03C0_u32,
                                };
                                raw.extend_from_slice(&insn.to_le_bytes());
                            }
                            for _ in 0..(len % 4) {
                                raw.push(must_ok(u8::try_from(tape.below(256, "tail")), "bounded draw"));
                            }
                        }
                        PayloadKind::X86_64Code => {
                            while raw.len() < len {
                                if raw.len() + 5 <= len && tape.one_in(2, "call/jmp") {
                                    raw.push(if tape.one_in(2, "e8") { 0xE8 } else { 0xE9 });
                                    let next = must_ok(i32::try_from(raw.len() + 4), "test offset");
                                    let rel = 0x4000_i32.wrapping_sub(next);
                                    raw.extend_from_slice(&rel.to_le_bytes());
                                } else {
                                    raw.push(must_ok(u8::try_from(tape.below(16, "x86 byte")), "bounded draw"));
                                }
                            }
                        }
                        PayloadKind::Tags | PayloadKind::RawBytes => {
                            let alpha = 1 + tape.below(16, "alphabet");
                            for _ in 0..len {
                                raw.push(must_ok(u8::try_from(tape.below(alpha, "sym")), "bounded draw"));
                            }
                        }
                    }
                } else {
                    for _ in 0..len {
                        raw.push(must_ok(u8::try_from(tape.below(256, "rand byte")), "bounded draw"));
                    }
                }

                let mut wire = Vec::new();
                round_trip_assert(kind, raw.as_slice(), &mut wire);
            }
        });
    }
}
