//! A kept LIR: one blaze-format buffer whose root ([`LirRoot`]) holds every column of the
//! function as a [`Slice`], the same bytes a [`Func`] holds in memory. A consumer reads it in
//! place ([`read`] gives a [`View`]) with no decoding into another structure.
//!
//! The schema hash covers the root's every field, every table row's layout, LIR's
//! [`crate::VERSION`] and the operation table ([`crate::op::table_code`]), so a LIR of another
//! encoding reads as a schema mismatch, never as another function. [`read`] checks the buffer
//! as blaze-format does, then every tag, length and index of the function
//! ([`crate::verify::structure`]), so a reader may index the view it gets without checking.
//!
//! [`encode_packed`] writes the compressed BZLP01 representation. [`read_to_func_in`] accepts
//! either representation. The borrowed [`read`] and [`Persist::read`] require the original
//! uncompressed record because their views borrow the columns directly from the input.
//!
//! Whether to keep LIR in the store, and for which builds, is decided after the switch to LIR,
//! once measured (docs/plan/design/lir.md, open question 3): this is the record that is kept
//! then, and what the round-trip tests hold to its bytes now.

use core::mem::offset_of;

use blaze_format::{
    FormatError, Part, Persist, Placed, Record, SchemaHash, Slice, Writer, WriterIn, open_as, schema_of,
};

use blaze_format::SpanRef;

use crate::func::{
    AsmOperandRec, AsmPieceRec, AsmRec, CompoundRec, DataPositionRec, DataRec, DataRelocRec, InlinedRec, IntrinsicRec,
    MemAttrsRec, ParamFactsRec, ParamRec, RangeRec, RefRec, SigRec, SlotRec, VarRec,
};
use crate::{
    func::{Func, Head, View, columns},
    op::{Op, table_code},
    pack_wire::{self, PackWireError},
    verify::{self, VerifyError},
};

macro_rules! root {
    ($($(#[$meta:meta])* $name:ident: $ty:ty,)*) => {
        blaze_format::record! {
            /// A kept LIR function: its head, then each column.
            #[derive(Clone, Copy)]
            pub struct LirRoot: 1 {
                pub head: Head,
                $( pub $name: Slice<$ty>, )*
            }
        }

        /// Writes `view`'s columns, then the root naming them; returns where the root is.
        fn write_columns<P: WriterIn>(view: &View<'_>, out: &mut Writer<P>) -> u64 {
            $( let $name = Placed::push(out, view.$name); )*
            let at = out.next::<LirRoot>();
            let root = LirRoot {
                head: view.head,
                $( $name: $name.slice(at + offset_of!(LirRoot, $name) as u64), )*
            };
            let written = out.push(&root);
            debug_assert_eq!(written, at);
            at
        }

        /// The columns `root` names in `buffer`, each checked to lie in it.
        fn read_columns<'a>(root: &'a LirRoot, buffer: &'a [u8]) -> Result<View<'a>, FormatError> {
            Ok(View { head: root.head, $( $name: root.$name.follow(buffer)?, )* })
        }
    };
}

columns!(root);

const OPS: [u64; Op::COUNT] = table_code();

/// The schema of a LIR buffer.
pub const SCHEMA: SchemaHash = {
    let mut parts = [Part::U64(0); Op::COUNT + 4];
    parts[0] = Part::Str("blaze_lir::Func");
    parts[1] = Part::U64(crate::VERSION);
    parts[2] = Part::Schema(<LirRoot as Record>::SCHEMA);
    parts[3] = Part::Schema(<SpanRef as Record>::SCHEMA);
    let mut i = 0;
    while i < Op::COUNT {
        parts[4 + i] = Part::U64(OPS[i]);
        i += 1;
    }
    schema_of(&parts)
};

/// Why bytes are not a kept LIR.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ReadError {
    /// Not a buffer of this schema, or a record that leaves it.
    Format(FormatError),
    /// A buffer of this schema whose columns are not a function: `structure`'s refusal.
    Structure(VerifyError),
    /// A packed function failed to encode or decode.
    Packed(PackWireError),
}

impl core::fmt::Display for ReadError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ReadError::Format(error) => write!(f, "not a kept LIR: {error}"),
            ReadError::Structure(error) => write!(f, "a kept LIR that is not a function: {error}"),
            ReadError::Packed(error) => write!(f, "invalid packed LIR: {error}"),
        }
    }
}

impl core::error::Error for ReadError {}

/// `view` written into `out`, a writer of [`SCHEMA`]: where its root is.
pub fn write<P: WriterIn>(view: &View<'_>, out: &mut Writer<P>) -> u64 {
    write_columns(view, out)
}

/// `view` encoded into an explicit caller allocator (`blaze_own::Vec<u8, A>`).
pub fn to_bytes_in<A: core::alloc::Allocator>(view: &View<'_>, alloc: A) -> blaze_own::Vec<u8, A> {
    let mut out = Writer::new(blaze_format::WriterOpts {
        schema: SCHEMA,
        alloc: blaze_format::Own(alloc),
        capacity: None,
    });
    let root = write(view, &mut out);
    out.finish(root)
}

/// The function in `buffer`, read in place: its schema, its records' bounds, then every tag,
/// length and index of its columns.
pub fn read(buffer: &[u8]) -> Result<View<'_>, ReadError> {
    let root = open_as::<LirRoot>(buffer, SCHEMA).map_err(ReadError::Format)?;
    let view = read_columns(root, buffer).map_err(ReadError::Format)?;
    verify::structure(view).map_err(ReadError::Structure)?;
    Ok(view)
}

/// Encodes a function as BZLP01 in the caller's allocator.
pub fn encode_packed<A: core::alloc::Allocator>(
    view: &View<'_>,
    alloc: A,
) -> Result<blaze_own::Vec<u8, A>, ReadError> {
    pack_wire::pack_lir(view, alloc).map_err(ReadError::Packed)
}

/// Decodes only BZLP01, with no input alignment requirement.
pub fn decode_packed<A: core::alloc::Allocator + Copy>(
    buffer: &[u8],
    alloc: A,
) -> Result<Func<A>, ReadError> {
    pack_wire::unpack_lir_in(buffer, alloc).map_err(ReadError::Packed)
}

/// Decodes BZLP01 directly into `alloc`. Uncompressed records are read in place when
/// 16-byte aligned (`blaze_format::ALIGN`) and copied into aligned scratch otherwise.
pub fn read_to_func_in<A: core::alloc::Allocator + Copy>(
    buffer: &[u8],
    alloc: A,
) -> Result<Func<A>, ReadError> {
    if buffer.starts_with(pack_wire::MAGIC) {
        return decode_packed(buffer, alloc);
    }
    if (buffer.as_ptr() as usize).is_multiple_of(blaze_format::ALIGN) {
        return Ok(read(buffer)?.to_func_in(alloc));
    }
    let aligned = blaze_format::AlignedIn::copy_from(buffer, alloc);
    Ok(read(&aligned)?.to_func_in(alloc))
}

/// A function in any allocator, as the store keeps one: its record is [`to_bytes`] of it (the
/// bytes do not depend on the allocator).
impl<A: core::alloc::Allocator + Send + Sync + 'static> Persist for Func<A> {
    const SCHEMA: SchemaHash = SCHEMA;
    type Ref<'a> = View<'a>;

    fn write<P: WriterIn>(&self, out: &mut Writer<P>) -> u64 {
        write(&self.view(), out)
    }

    fn read(buffer: &[u8]) -> Result<View<'_>, FormatError> {
        let root = open_as::<LirRoot>(buffer, SCHEMA)?;
        let view = read_columns(root, buffer)?;
        verify::structure(view).map_err(|_| FormatError::Invalid {
            at: 0,
            what: "a LIR whose columns are not a function (see blaze_lir::persist::read)",
        })?;
        Ok(view)
    }
}

// ---- 16-byte-aligned zero-copy section table container (`BLZLIR03`) --------------------------

/// Required alignment of every section in a persisted LIR container (`blaze_format::ALIGN` = 16).
pub const SECTION_ALIGN: usize = blaze_format::ALIGN;

/// Header size in bytes for a container with `N` sections:
/// `magic (8B) | section_count (u32) | flags (u32) | N × (offset: u64, len: u64)`.
pub const fn section_header_len(sections: usize) -> usize {
    16 + sections * 16
}

/// Why a 16-byte-aligned LIR section table refused to open (Rule 3, Rule 74).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SectionTableError {
    /// Input shorter than the 16-byte fixed prefix or the section table header.
    Short { at: usize, len: usize },
    /// Leading 8-byte magic did not match the expected magic.
    BadMagic,
    /// Header section count did not match `N`, or reserved `flags` was non-zero.
    BadHeader { sections: u32, flags: u32 },
    /// Section `index` did not start at `prev_end.next_multiple_of(16)` or had non-zero pad bytes.
    Misaligned { index: usize, offset: u64, expected: u64 },
    /// Section `index` exceeded the buffer length.
    OutOfBounds { index: usize, end: u64, len: usize },
    /// Unexpected bytes after the last section.
    Trailing { end: u64, len: usize },
}

impl core::fmt::Display for SectionTableError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::Short { at, len } => write!(f, "section table truncated at byte {at} of {len}"),
            Self::BadMagic => write!(f, "section table magic mismatch"),
            Self::BadHeader { sections, flags } => write!(f, "section table header invalid (sections={sections}, flags={flags})"),
            Self::Misaligned { index, offset, expected } => write!(f, "section {index} at {offset} (expected 16B-aligned {expected} with zero padding)"),
            Self::OutOfBounds { index, end, len } => write!(f, "section {index} ends at {end} past buffer len {len}"),
            Self::Trailing { end, len } => write!(f, "section table has trailing bytes after {end} (len {len})"),
        }
    }
}

impl core::error::Error for SectionTableError {}

/// Zero-copy verified view over an `N`-section 16-byte-aligned container (zero heap allocations).
#[derive(Clone, Copy, Debug)]
pub struct SectionTableView<'a, const N: usize> {
    bytes: &'a [u8],
    ranges: [(usize, usize); N],
}

impl<'a, const N: usize> SectionTableView<'a, N> {
    /// Opens and strictly verifies all `N` section descriptors, 16-byte alignment, zero padding,
    /// and exact buffer length in O(N) with zero heap allocations.
    pub fn open(bytes: &'a [u8], magic: &[u8; 8]) -> Result<Self, SectionTableError> {
        let hdr_len = section_header_len(N);
        if bytes.len() < 8 {
            return Err(SectionTableError::Short { at: 0, len: bytes.len() });
        }
        if &bytes[..8] != magic {
            return Err(SectionTableError::BadMagic);
        }
        if bytes.len() < hdr_len {
            return Err(SectionTableError::Short { at: hdr_len, len: bytes.len() });
        }
        let section_count = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
        let flags = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
        if section_count as usize != N || flags != 0 {
            return Err(SectionTableError::BadHeader { sections: section_count, flags });
        }
        let mut ranges = [(0usize, 0usize); N];
        let mut prev_end = hdr_len as u64;
        for (i, slot) in ranges.iter_mut().enumerate() {
            let desc = 16 + i * 16;
            let off = u64::from_le_bytes([
                bytes[desc], bytes[desc + 1], bytes[desc + 2], bytes[desc + 3],
                bytes[desc + 4], bytes[desc + 5], bytes[desc + 6], bytes[desc + 7],
            ]);
            let len = u64::from_le_bytes([
                bytes[desc + 8], bytes[desc + 9], bytes[desc + 10], bytes[desc + 11],
                bytes[desc + 12], bytes[desc + 13], bytes[desc + 14], bytes[desc + 15],
            ]);
            let expected = prev_end.next_multiple_of(SECTION_ALIGN as u64);
            if off != expected {
                return Err(SectionTableError::Misaligned { index: i, offset: off, expected });
            }
            let Some(end) = off.checked_add(len) else {
                return Err(SectionTableError::OutOfBounds { index: i, end: u64::MAX, len: bytes.len() });
            };
            if end > bytes.len() as u64 {
                return Err(SectionTableError::OutOfBounds { index: i, end, len: bytes.len() });
            }
            let pad_start = usize::try_from(prev_end).map_err(|_| SectionTableError::OutOfBounds { index: i, end: prev_end, len: bytes.len() })?;
            let start_u = usize::try_from(off).map_err(|_| SectionTableError::OutOfBounds { index: i, end: off, len: bytes.len() })?;
            let end_u = usize::try_from(end).map_err(|_| SectionTableError::OutOfBounds { index: i, end, len: bytes.len() })?;
            if bytes[pad_start..start_u] != [0u8; SECTION_ALIGN][..start_u - pad_start] {
                return Err(SectionTableError::Misaligned { index: i, offset: off, expected });
            }
            *slot = (start_u, end_u);
            prev_end = end;
        }
        if prev_end != bytes.len() as u64 {
            return Err(SectionTableError::Trailing { end: prev_end, len: bytes.len() });
        }
        Ok(Self { bytes, ranges })
    }

    /// Direct zero-copy slice of section `index` inside the mapped buffer.
    #[inline]
    pub fn section(&self, index: usize) -> &'a [u8] {
        let (start, end) = self.ranges[index];
        &self.bytes[start..end]
    }
}

/// In-place builder for an `N`-section 16-byte-aligned container header.
pub struct SectionTableWriter<const N: usize> {
    base: usize,
    ranges: [(u64, u64); N],
}

impl<const N: usize> SectionTableWriter<N> {
    /// Reserves the 16-byte-aligned header (`magic + count + flags + N descriptors`) in `out`.
    pub fn begin<A: core::alloc::Allocator>(out: &mut blaze_own::Vec<u8, A>, magic: &[u8; 8]) -> Option<Self> {
        let base = out.len();
        let count_u32 = u32::try_from(N).ok()?;
        let hdr_len = section_header_len(N);
        out.reserve(hdr_len);
        out.extend_from_slice(magic);
        out.extend_from_slice(&count_u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.resize(base.checked_add(hdr_len)?, 0);
        Some(Self { base, ranges: [(0, 0); N] })
    }

    /// Pads `out` (relative to `begin`) to a 16-byte boundary and records section `index`'s start.
    #[inline]
    pub fn start_section<A: core::alloc::Allocator>(&mut self, out: &mut blaze_own::Vec<u8, A>, index: usize) -> Option<usize> {
        let rel = out.len().checked_sub(self.base)?;
        let aligned = rel.next_multiple_of(SECTION_ALIGN);
        out.resize(self.base.checked_add(aligned)?, 0);
        self.ranges[index].0 = u64::try_from(aligned).ok()?;
        Some(out.len())
    }

    /// Records section `index`'s exact byte length after writing its payload.
    #[inline]
    pub fn end_section<A: core::alloc::Allocator>(&mut self, out: &blaze_own::Vec<u8, A>, index: usize) -> Option<()> {
        let rel = u64::try_from(out.len().checked_sub(self.base)?).ok()?;
        self.ranges[index].1 = rel.checked_sub(self.ranges[index].0)?;
        Some(())
    }

    /// Patches the `(offset, len)` descriptors into the header reserved at `begin`.
    pub fn finish<A: core::alloc::Allocator>(self, out: &mut blaze_own::Vec<u8, A>) {
        for (i, (off, len)) in self.ranges.into_iter().enumerate() {
            let desc = self.base + 16 + i * 16;
            out[desc..desc + 8].copy_from_slice(&off.to_le_bytes());
            out[desc + 8..desc + 16].copy_from_slice(&len.to_le_bytes());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BlockKind, Builder, Full, builder::Variadic, func::Conv};
    use blaze_own::testing::TestHeap;

    #[test]
    fn owned_reader_detects_both_encodings_even_at_unaligned_offsets() {
        let mut builder = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = builder.sig(Conv::C, Variadic::No, &[], &[]);
        builder.set_signature(sig);
        let entry = builder.create_block(BlockKind::Normal);
        builder.begin(entry);
        builder.ret(&[]);
        let func = builder.finish_checked().unwrap();
        let view = func.view();
        let raw = to_bytes_in(&view, TestHeap);
        let packed = encode_packed(&view, TestHeap).unwrap();
        assert!(packed.starts_with(b"BZLP01"));
        assert_eq!(decode_packed(&packed, TestHeap).unwrap().view(), view);
        for bytes in [&raw[..], &packed[..]] {
            assert_eq!(read_to_func_in(bytes, TestHeap).unwrap().view(), view);
            let mut shifted = blaze_own::Vec::with_capacity_in(bytes.len() + 1, TestHeap);
            let offset =
                usize::from((shifted.as_ptr() as usize).is_multiple_of(blaze_format::ALIGN));
            shifted.resize(offset, 0);
            shifted.extend_from_slice(bytes);
            assert_eq!(read_to_func_in(&shifted[offset..], TestHeap).unwrap().view(), view);
        }
    }

    #[test]
    fn malformed_packed_record_keeps_the_codec_error() {
        assert_eq!(
            read_to_func_in(b"BZLP01", TestHeap).unwrap_err(),
            ReadError::Packed(PackWireError::Truncated),
        );
    }
}
