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

use core::mem::size_of;

use blaze_format::{
    FormatError, Part, Persist, Placed, Record, SchemaHash, Slice, Writer, WriterIn, open_as, schema_of,
};

use blaze_format::SpanRef;

use crate::func::{
    AsmOperandRec, AsmPieceRec, AsmRec, CompoundRec, DataPositionRec, DataRec, DataRelocRec, InlinedRec, IntrinsicRec,
    MemAttrsRec, ParamFactsRec, ParamRec, RangeRec, RefRec, SigRec, SlotRec, VarRec,
};
use crate::{
    func::{Func, Head, View},
    op::{Op, table_code},
    pack_wire::{self, PackWireError},
    verify::{self, VerifyError},
};

blaze_format::record! {
    /// A kept LIR function, with its head followed by the columns in record order.
    #[derive(Clone, Copy)]
    pub struct LirRoot: 1 {
        pub head: Head,
        pub ops: Slice<u8>,
        pub flags: Slice<u8>,
        pub tys: Slice<u16>,
        pub data: Slice<u32>,
        pub extra: Slice<u32>,
        pub attrs: Slice<u32>,
        pub locs: Slice<u32>,
        pub block_starts: Slice<u32>,
        pub block_kinds: Slice<u8>,
        pub compounds: Slice<CompoundRec>,
        pub compound_tys: Slice<u16>,
        pub sigs: Slice<SigRec>,
        pub sig_params: Slice<ParamRec>,
        pub param_facts: Slice<ParamFactsRec>,
        pub mem_attrs: Slice<MemAttrsRec>,
        pub ranges: Slice<RangeRec>,
        pub refs: Slice<RefRec>,
        pub datas: Slice<DataRec>,
        pub data_bytes: Slice<u8>,
        pub data_relocs: Slice<DataRelocRec>,
        pub data_positions: Slice<DataPositionRec>,
        pub intrinsics: Slice<IntrinsicRec>,
        pub slots: Slice<SlotRec>,
        pub asms: Slice<AsmRec>,
        pub asm_pieces: Slice<AsmPieceRec>,
        pub asm_operands: Slice<AsmOperandRec>,
        pub names: Slice<u8>,
        pub asm_text: Slice<u8>,
        pub spans: Slice<SpanRef>,
        pub span_scopes: Slice<u32>,
        pub span_inlined: Slice<u32>,
        pub variables: Slice<VarRec>,
        pub scope_parents: Slice<u32>,
        pub inlined: Slice<InlinedRec>,
        pub features: Slice<u8>,
    }
}

// record! requires repr(C) without padding. Advance by the concrete field type.
fn next_slice<T>(column: Placed, field: &mut u64, error: RootPlacementError) -> Result<Slice<T>, RootPlacementError> {
    let at = *field;
    *field = at.checked_add(crate::size64(size_of::<Slice<T>>())).ok_or(error)?;
    Ok(column.slice(at))
}

/// Writes the columns and checks that the relative offsets use the actual root position.
pub fn try_write<P: WriterIn>(view: &View<'_>, out: &mut Writer<P>) -> Result<u64, RootPlacementError> {
    let ops = Placed::push(out, view.ops);
    let flags = Placed::push(out, view.flags);
    let tys = Placed::push(out, view.tys);
    let data = Placed::push(out, view.data);
    let extra = Placed::push(out, view.extra);
    let attrs = Placed::push(out, view.attrs);
    let locs = Placed::push(out, view.locs);
    let block_starts = Placed::push(out, view.block_starts);
    let block_kinds = Placed::push(out, view.block_kinds);
    let compounds = Placed::push(out, view.compounds);
    let compound_tys = Placed::push(out, view.compound_tys);
    let sigs = Placed::push(out, view.sigs);
    let sig_params = Placed::push(out, view.sig_params);
    let param_facts = Placed::push(out, view.param_facts);
    let mem_attrs = Placed::push(out, view.mem_attrs);
    let ranges = Placed::push(out, view.ranges);
    let refs = Placed::push(out, view.refs);
    let datas = Placed::push(out, view.datas);
    let data_bytes = Placed::push(out, view.data_bytes);
    let data_relocs = Placed::push(out, view.data_relocs);
    let data_positions = Placed::push(out, view.data_positions);
    let intrinsics = Placed::push(out, view.intrinsics);
    let slots = Placed::push(out, view.slots);
    let asms = Placed::push(out, view.asms);
    let asm_pieces = Placed::push(out, view.asm_pieces);
    let asm_operands = Placed::push(out, view.asm_operands);
    let names = Placed::push(out, view.names);
    let asm_text = Placed::push(out, view.asm_text);
    let spans = Placed::push(out, view.spans);
    let span_scopes = Placed::push(out, view.span_scopes);
    let span_inlined = Placed::push(out, view.span_inlined);
    let variables = Placed::push(out, view.variables);
    let scope_parents = Placed::push(out, view.scope_parents);
    let inlined = Placed::push(out, view.inlined);
    let features = Placed::push(out, view.features);
    let expected = out.next::<LirRoot>();
    let written = out.pad(core::mem::align_of::<LirRoot>());
    let error = RootPlacementError { expected, written };
    let mut field = written.checked_add(crate::size64(size_of::<Head>())).ok_or(error)?;
    let root = LirRoot {
        head: view.head,
        ops: next_slice(ops, &mut field, error)?,
        flags: next_slice(flags, &mut field, error)?,
        tys: next_slice(tys, &mut field, error)?,
        data: next_slice(data, &mut field, error)?,
        extra: next_slice(extra, &mut field, error)?,
        attrs: next_slice(attrs, &mut field, error)?,
        locs: next_slice(locs, &mut field, error)?,
        block_starts: next_slice(block_starts, &mut field, error)?,
        block_kinds: next_slice(block_kinds, &mut field, error)?,
        compounds: next_slice(compounds, &mut field, error)?,
        compound_tys: next_slice(compound_tys, &mut field, error)?,
        sigs: next_slice(sigs, &mut field, error)?,
        sig_params: next_slice(sig_params, &mut field, error)?,
        param_facts: next_slice(param_facts, &mut field, error)?,
        mem_attrs: next_slice(mem_attrs, &mut field, error)?,
        ranges: next_slice(ranges, &mut field, error)?,
        refs: next_slice(refs, &mut field, error)?,
        datas: next_slice(datas, &mut field, error)?,
        data_bytes: next_slice(data_bytes, &mut field, error)?,
        data_relocs: next_slice(data_relocs, &mut field, error)?,
        data_positions: next_slice(data_positions, &mut field, error)?,
        intrinsics: next_slice(intrinsics, &mut field, error)?,
        slots: next_slice(slots, &mut field, error)?,
        asms: next_slice(asms, &mut field, error)?,
        asm_pieces: next_slice(asm_pieces, &mut field, error)?,
        asm_operands: next_slice(asm_operands, &mut field, error)?,
        names: next_slice(names, &mut field, error)?,
        asm_text: next_slice(asm_text, &mut field, error)?,
        spans: next_slice(spans, &mut field, error)?,
        span_scopes: next_slice(span_scopes, &mut field, error)?,
        span_inlined: next_slice(span_inlined, &mut field, error)?,
        variables: next_slice(variables, &mut field, error)?,
        scope_parents: next_slice(scope_parents, &mut field, error)?,
        inlined: next_slice(inlined, &mut field, error)?,
        features: next_slice(features, &mut field, error)?,
    };
    if field - written != crate::size64(size_of::<LirRoot>()) {
        return Err(error);
    }
    blaze_format::WriteBuffer::extend_from_slice(
        &mut out.bytes,
        blaze_format::bytes_of_slice(core::slice::from_ref(&root)),
    );
    if written != expected {
        return Err(error);
    }
    Ok(written)
}

fn read_columns<'a>(root: &'a LirRoot, buffer: &'a [u8]) -> Result<View<'a>, FormatError> {
    Ok(View {
        head: root.head,
        ops: root.ops.follow(buffer)?,
        flags: root.flags.follow(buffer)?,
        tys: root.tys.follow(buffer)?,
        data: root.data.follow(buffer)?,
        extra: root.extra.follow(buffer)?,
        attrs: root.attrs.follow(buffer)?,
        locs: root.locs.follow(buffer)?,
        block_starts: root.block_starts.follow(buffer)?,
        block_kinds: root.block_kinds.follow(buffer)?,
        compounds: root.compounds.follow(buffer)?,
        compound_tys: root.compound_tys.follow(buffer)?,
        sigs: root.sigs.follow(buffer)?,
        sig_params: root.sig_params.follow(buffer)?,
        param_facts: root.param_facts.follow(buffer)?,
        mem_attrs: root.mem_attrs.follow(buffer)?,
        ranges: root.ranges.follow(buffer)?,
        refs: root.refs.follow(buffer)?,
        datas: root.datas.follow(buffer)?,
        data_bytes: root.data_bytes.follow(buffer)?,
        data_relocs: root.data_relocs.follow(buffer)?,
        data_positions: root.data_positions.follow(buffer)?,
        intrinsics: root.intrinsics.follow(buffer)?,
        slots: root.slots.follow(buffer)?,
        asms: root.asms.follow(buffer)?,
        asm_pieces: root.asm_pieces.follow(buffer)?,
        asm_operands: root.asm_operands.follow(buffer)?,
        names: root.names.follow(buffer)?,
        asm_text: root.asm_text.follow(buffer)?,
        spans: root.spans.follow(buffer)?,
        span_scopes: root.span_scopes.follow(buffer)?,
        span_inlined: root.span_inlined.follow(buffer)?,
        variables: root.variables.follow(buffer)?,
        scope_parents: root.scope_parents.follow(buffer)?,
        inlined: root.inlined.follow(buffer)?,
        features: root.features.follow(buffer)?,
    })
}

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

/// A writer placed a record somewhere other than its predicted position.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootPlacementError {
    pub expected: u64,
    pub written: u64,
}

/// `view` written into `out`, a writer of [`SCHEMA`]: where its root is.
/// Use [`try_write`] for a custom writer whose placement contract is untrusted.
pub fn write<P: WriterIn>(view: &View<'_>, out: &mut Writer<P>) -> u64 {
    match try_write(view, out) {
        Ok(at) => at,
        Err(error) => error.written,
    }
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
/// Release the returned vector with the same allocation capability.
pub fn encode_packed(
    view: &View<'_>,
    alloc: blaze_own::Alloc<'_>,
) -> Result<blaze_own::cap::Vec<u8>, ReadError> {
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
    if buffer.as_ptr().addr() % blaze_format::ALIGN == 0 {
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
        let Ok(_) = verify::structure(view) else {
            return Err(FormatError::Invalid {
                at: 0,
                what: "a LIR whose columns are not a function (see blaze_lir::persist::read)",
            });
        };
        Ok(view)
    }
}

// ---- 16-byte-aligned zero-copy section table container (`BLZLIR03`) --------------------------

/// Required alignment of every section in a persisted LIR container (`blaze_format::ALIGN` = 16).
pub const SECTION_ALIGN: usize = blaze_format::ALIGN;

/// Header size in bytes for a container with `N` sections:
/// `magic (8B) | section_count (u32) | flags (u32) | N × (offset: u64, len: u64)`.
/// An unrepresentable header saturates to `usize::MAX`, larger than any valid slice.
pub const fn section_header_len(sections: usize) -> usize {
    sections.saturating_mul(16).saturating_add(16)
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
        Self::open_with(bytes, magic, |_, desc| {
            let (offset, length) = desc.split_at(8);
            if let (Ok(offset), Ok(length)) = (offset.try_into(), length.try_into()) {
                Some((u64::from_le_bytes(offset), u64::from_le_bytes(length)))
            } else {
                None
            }
        })
    }

    // The writer checks its proposed descriptors against the unmodified
    // header and payload using exactly the same rules as a reader.
    fn open_with(
        bytes: &'a [u8],
        magic: &[u8; 8],
        descriptor: impl Fn(usize, &[u8]) -> Option<(u64, u64)>,
    ) -> Result<Self, SectionTableError> {
        let hdr_len = section_header_len(N);
        if bytes.len() < 8 {
            return Err(SectionTableError::Short { at: 0, len: bytes.len() });
        }
        if !bytes.starts_with(magic) {
            return Err(SectionTableError::BadMagic);
        }
        let short = SectionTableError::Short { at: hdr_len, len: bytes.len() };
        let table = bytes.get(16..hdr_len).ok_or(short)?;
        let read_u32 = |at: core::ops::Range<usize>| {
            let raw = bytes.get(at).ok_or(short)?;
            let Ok(word) = raw.try_into() else { return Err(short) };
            Ok(u32::from_le_bytes(word))
        };
        let section_count = read_u32(8..12)?;
        let flags = read_u32(12..16)?;
        if usize::try_from(section_count) != Ok(N) || flags != 0 {
            return Err(SectionTableError::BadHeader { sections: section_count, flags });
        }
        let mut ranges = [(0usize, 0usize); N];
        let mut prev_end = crate::size64(hdr_len);
        for (i, (slot, desc)) in ranges.iter_mut().zip(table.chunks_exact(16)).enumerate() {
            let (off, len) = descriptor(i, desc).ok_or(short)?;
            let expected = prev_end.next_multiple_of(crate::size64(SECTION_ALIGN));
            if off != expected {
                return Err(SectionTableError::Misaligned { index: i, offset: off, expected });
            }
            let Some(end) = off.checked_add(len) else {
                return Err(SectionTableError::OutOfBounds { index: i, end: u64::MAX, len: bytes.len() });
            };
            if end > crate::size64(bytes.len()) {
                return Err(SectionTableError::OutOfBounds { index: i, end, len: bytes.len() });
            }
            let Ok(pad_start) = usize::try_from(prev_end) else {
                return Err(SectionTableError::OutOfBounds { index: i, end: prev_end, len: bytes.len() });
            };
            let Ok(start_u) = usize::try_from(off) else {
                return Err(SectionTableError::OutOfBounds { index: i, end: off, len: bytes.len() });
            };
            let Ok(end_u) = usize::try_from(end) else {
                return Err(SectionTableError::OutOfBounds { index: i, end, len: bytes.len() });
            };
            if bytes.get(pad_start..start_u).ok_or(short)?.iter().any(|&b| b != 0) {
                return Err(SectionTableError::Misaligned { index: i, offset: off, expected });
            }
            *slot = (start_u, end_u);
            prev_end = end;
        }
        if prev_end != crate::size64(bytes.len()) {
            return Err(SectionTableError::Trailing { end: prev_end, len: bytes.len() });
        }
        Ok(Self { bytes, ranges })
    }

    /// Distinguishes an absent section from a present empty section.
    #[inline]
    pub fn try_section(&self, index: usize) -> Option<&'a [u8]> {
        let &(start, end) = self.ranges.get(index)?;
        self.bytes.get(start..end)
    }

    /// Direct zero-copy slice of section `index`, empty for an out-of-range index.
    #[inline]
    pub fn section(&self, index: usize) -> &'a [u8] {
        self.try_section(index).unwrap_or(&[])
    }
}

/// A section write failed before the container could be published.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SectionWriteError {
    Allocation(blaze_own::AllocFailure),
    Overflow,
    InvalidStart { index: usize, completed: usize },
    InvalidEnd { index: usize, completed: usize },
    BufferLength { expected: usize, actual: usize },
    Incomplete { completed: usize, required: usize },
    InvalidFrame(SectionTableError),
}

/// In-place builder for an `N`-section 16-byte-aligned container header.
pub struct SectionTableWriter<const N: usize> {
    base: usize,
    magic: [u8; 8],
    completed: usize,
    cursor: SectionCursor,
    ranges: [(u64, u64); N],
}

enum SectionCursor {
    Between { end: usize },
    Active { start: usize },
}

impl<const N: usize> SectionTableWriter<N> {
    /// Reserves the 16-byte-aligned header (`magic + count + flags + N descriptors`) in `out`.
    pub fn begin<A: core::alloc::Allocator>(out: &mut blaze_own::Vec<u8, A>, magic: &[u8; 8]) -> Option<Self> {
        match Self::begin_with(out.len(), out, magic, |out, end| {
            out.try_reserve_exact(end - out.len())?;
            out.resize(end, 0);
            Ok(out.as_mut_slice())
        }) {
            Ok(writer) => Some(writer),
            Err(_) => None,
        }
    }

    /// Like [`Self::begin`], preserving the reason for allocation or framing failure.
    pub fn try_begin(
        out: &mut blaze_own::cap::Vec<u8>,
        magic: &[u8; 8],
        arena: blaze_own::Alloc<'_>,
    ) -> Result<Self, SectionWriteError> {
        Self::begin_with(out.len(), out, magic, |out, end| {
            (with alloc = arena { out.try_resize(end, 0) })?;
            Ok(out.as_mut_slice())
        })
    }

    fn begin_with<B>(
        base: usize,
        buffer: &mut B,
        magic: &[u8; 8],
        grow: impl FnOnce(&mut B, usize) -> Result<&mut [u8], blaze_own::AllocFailure>,
    ) -> Result<Self, SectionWriteError> {
        let Ok(count_u32) = u32::try_from(N) else { return Err(SectionWriteError::Overflow) };
        let hdr_len = section_header_len(N);
        let end = base.checked_add(hdr_len).ok_or(SectionWriteError::Overflow)?;
        let out = grow(buffer, end).map_err(SectionWriteError::Allocation)?;
        let header = out.get_mut(base..end).ok_or(SectionWriteError::Overflow)?;
        header.get_mut(..8).ok_or(SectionWriteError::Overflow)?.copy_from_slice(magic);
        header.get_mut(8..12).ok_or(SectionWriteError::Overflow)?.copy_from_slice(&count_u32.to_le_bytes());
        Ok(Self {
            base,
            magic: *magic,
            completed: 0,
            cursor: SectionCursor::Between { end },
            ranges: [(0, 0); N],
        })
    }

    /// Pads `out` (relative to `begin`) to a 16-byte boundary and records section `index`'s start.
    #[inline]
    pub fn start_section<A: core::alloc::Allocator>(&mut self, out: &mut blaze_own::Vec<u8, A>, index: usize) -> Option<usize> {
        match self.start_with(out.len(), index, |start| {
            out.try_reserve_exact(start - out.len())?;
            out.resize(start, 0);
            Ok(())
        }) {
            Ok(start) => Some(start),
            Err(_) => None,
        }
    }

    /// Opens exactly the next section, reserving its alignment padding before changing state.
    pub fn try_start_section(
        &mut self,
        out: &mut blaze_own::cap::Vec<u8>,
        index: usize,
        arena: blaze_own::Alloc<'_>,
    ) -> Result<usize, SectionWriteError> {
        self.start_with(out.len(), index, |start| {
            with alloc = arena { out.try_resize(start, 0) }
        })
    }

    fn start_with(
        &mut self,
        len: usize,
        index: usize,
        grow: impl FnOnce(usize) -> Result<(), blaze_own::AllocFailure>,
    ) -> Result<usize, SectionWriteError> {
        let invalid = SectionWriteError::InvalidStart { index, completed: self.completed };
        let SectionCursor::Between { end } = self.cursor else { return Err(invalid) };
        if index != self.completed || index >= N {
            return Err(invalid);
        }
        if len != end {
            return Err(SectionWriteError::BufferLength { expected: end, actual: len });
        }
        let rel = end - self.base;
        let rem = rel.checked_rem(SECTION_ALIGN).ok_or(SectionWriteError::Overflow)?;
        let aligned = if rem == 0 {
            rel
        } else {
            rel.checked_add(SECTION_ALIGN - rem).ok_or(SectionWriteError::Overflow)?
        };
        let start = self.base.checked_add(aligned).ok_or(SectionWriteError::Overflow)?;
        grow(start).map_err(SectionWriteError::Allocation)?;
        self.cursor = SectionCursor::Active { start };
        Ok(start)
    }

    /// Records section `index`'s exact byte length after writing its payload.
    #[inline]
    pub fn end_section(&mut self, out: &[u8], index: usize) -> Option<()> {
        match self.try_end_section(out, index) {
            Ok(()) => Some(()),
            Err(_) => None,
        }
    }

    /// Closes the active section, including a valid zero-length payload.
    pub fn try_end_section(
        &mut self,
        out: &[u8],
        index: usize,
    ) -> Result<(), SectionWriteError> {
        let invalid = SectionWriteError::InvalidEnd { index, completed: self.completed };
        let SectionCursor::Active { start } = self.cursor else { return Err(invalid) };
        if index != self.completed {
            return Err(invalid);
        }
        let len = out.len().checked_sub(start).ok_or(SectionWriteError::BufferLength {
            expected: start, actual: out.len(),
        })?;
        *self.ranges.get_mut(index).ok_or(invalid)? = (crate::size64(start - self.base), crate::size64(len));
        self.completed += 1;
        self.cursor = SectionCursor::Between { end: out.len() };
        Ok(())
    }

    /// Patches the `(offset, len)` descriptors into the header reserved at `begin`.
    /// On failure discard the unfinished container. Use [`Self::try_finish`] for diagnostics.
    pub fn finish<A: core::alloc::Allocator>(self, out: &mut blaze_own::Vec<u8, A>) {
        let base = self.base;
        if self.try_finish(out).is_err() {
            out.truncate(base);
        }
    }

    /// Checks completion, exact payload extent, header and padding before returning success.
    pub fn try_finish(
        self,
        out: &mut [u8],
    ) -> Result<(), SectionWriteError> {
        let incomplete = SectionWriteError::Incomplete { completed: self.completed, required: N };
        let SectionCursor::Between { end } = self.cursor else { return Err(incomplete) };
        if self.completed != N {
            return Err(incomplete);
        }
        if out.len() != end {
            return Err(SectionWriteError::BufferLength { expected: end, actual: out.len() });
        }
        // begin reserved the entire header and every subsequent end is at least that large.
        let container = out.get_mut(self.base..).ok_or(SectionWriteError::Overflow)?;
        SectionTableView::<N>::open_with(container, &self.magic, |i, _| self.ranges.get(i).copied())
            .map_err(SectionWriteError::InvalidFrame)?;
        let table = container.get_mut(16..section_header_len(N)).ok_or(SectionWriteError::Overflow)?;
        for (desc, (off, len)) in table.chunks_exact_mut(16).zip(self.ranges) {
            let (offset, length) = desc.split_at_mut(8);
            offset.copy_from_slice(&off.to_le_bytes());
            length.copy_from_slice(&len.to_le_bytes());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{
        PackWireError, ReadError, SectionTableError, SectionTableView, SectionTableWriter,
        SectionWriteError, decode_packed, encode_packed, read_to_func_in, section_header_len,
        to_bytes_in,
    };
    use crate::tests::{must_err, must_ok, must_some};
    use crate::{BlockKind, Builder, Full, builder::Variadic, func::Conv};
    use blaze_own::testing::TestHeap;

    #[test]
    fn section_writer_requires_ordered_complete_sections() {
        let arena = blaze_own::testing::heap().alloc();
        let mut bytes = blaze_own::LinearGuard::new(blaze_own::cap::Vec::new(), |v: blaze_own::cap::Vec<u8>| {
            with alloc = arena { v.free() }
        });
        let magic = b"sections";
        let mut writer = must_ok(SectionTableWriter::<2>::try_begin(&mut bytes, magic, arena));
        assert!(writer.try_end_section(&bytes, 0).is_err());
        assert!(writer.try_start_section(&mut bytes, 1, arena).is_err());
        must_ok(writer.try_start_section(&mut bytes, 0, arena));
        assert!(writer.try_start_section(&mut bytes, 0, arena).is_err());
        with alloc = arena { bytes.push(42) };
        assert!(writer.try_end_section(&bytes, 1).is_err());
        must_ok(writer.try_end_section(&bytes, 0));
        must_ok(writer.try_start_section(&mut bytes, 1, arena));
        must_ok(writer.try_end_section(&bytes, 1));
        must_ok(writer.try_finish(&mut bytes));
        let view = must_ok(SectionTableView::<2>::open(&bytes, magic));
        assert_eq!(view.try_section(0), Some(&[42u8][..]));
        assert_eq!(view.try_section(1), Some(&[][..]));
        assert_eq!(view.try_section(2), None);
    }

    #[test]
    fn failed_section_finish_leaves_descriptors_unmodified() {
        let arena = blaze_own::testing::heap().alloc();
        let mut bytes = crate::scratch_vec(0, arena);
        let mut writer = must_ok(SectionTableWriter::<2>::try_begin(&mut bytes, b"sections", arena));
        must_ok(writer.try_start_section(&mut bytes, 0, arena));
        bytes.push(42);
        must_ok(writer.try_end_section(&bytes, 0));
        must_ok(writer.try_start_section(&mut bytes, 1, arena));
        must_ok(writer.try_end_section(&bytes, 1));
        *must_some(bytes.as_mut_slice().last_mut()) = 1;
        assert!(matches!(
            writer.try_finish(&mut bytes),
            Err(SectionWriteError::InvalidFrame(SectionTableError::Misaligned { index: 1, .. }))
        ));
        assert_eq!(bytes.get(16..section_header_len(2)), Some(&[0u8; 32][..]));
    }

    #[test]
    fn section_writer_refuses_missing_payload_and_truncated_header() {
        let arena = blaze_own::testing::heap().alloc();
        let mut bytes = blaze_own::LinearGuard::new(blaze_own::cap::Vec::new(), |v: blaze_own::cap::Vec<u8>| {
            with alloc = arena { v.free() }
        });
        let writer = must_ok(SectionTableWriter::<1>::try_begin(&mut bytes, b"sections", arena));
        assert_eq!(writer.try_finish(&mut bytes), Err(SectionWriteError::Incomplete { completed: 0, required: 1 }));
        bytes.clear();
        let writer = must_ok(SectionTableWriter::<0>::try_begin(&mut bytes, b"sections", arena));
        bytes.truncate(8);
        assert_eq!(writer.try_finish(&mut bytes), Err(SectionWriteError::BufferLength { expected: 16, actual: 8 }));
    }

    #[test]
    fn owned_reader_detects_both_encodings_even_at_unaligned_offsets() {
        let mut builder = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = builder.sig(Conv::C, Variadic::No, &[], &[]);
        builder.set_signature(sig);
        let entry = builder.create_block(BlockKind::Normal);
        builder.begin(entry);
        builder.ret(&[]);
        let func = must_ok(builder.finish_checked());
        let view = func.view();
        let raw = to_bytes_in(&view, TestHeap);
        let arena = blaze_own::testing::heap().alloc();
        let packed = blaze_own::LinearGuard::new(must_ok(encode_packed(&view, arena)), |bytes: blaze_own::cap::Vec<u8>| {
            with alloc = arena { bytes.free() }
        });
        assert!(packed.starts_with(b"BZLP01"));
        assert_eq!(must_ok(decode_packed(&packed, TestHeap)).view(), view);
        for bytes in [&raw[..], &packed[..]] {
            assert_eq!(must_ok(read_to_func_in(bytes, TestHeap)).view(), view);
            let mut shifted = blaze_own::LinearGuard::new(
                with alloc = arena { blaze_own::cap::Vec::<u8>::with_capacity(bytes.len() + 1) },
                |v: blaze_own::cap::Vec<u8>| with alloc = arena { v.free() },
            );
            let offset =
                usize::from(shifted.as_ptr().addr() % blaze_format::ALIGN == 0);
            with alloc = arena {
                shifted.resize(offset, 0);
                shifted.extend_from_slice(bytes);
            };
            assert_eq!(must_ok(read_to_func_in(&shifted[offset..], TestHeap)).view(), view);
        }
    }

    #[test]
    fn malformed_packed_record_keeps_the_codec_error() {
        assert_eq!(
            must_err(read_to_func_in(b"BZLP01", TestHeap)),
            ReadError::Packed(PackWireError::Truncated),
        );
    }
}
