//! The BZZIR01 root in blaze-format's ordinary aligned, schema-checked envelope.
//! Reading verifies the envelope and the cross-column invariants once.
//! The file directory indexes the slab's own source buffer from byte zero.
//! Item instructions store deltas from their first token. Only file-scope
//! instructions without an owner use the slab origin directly.
pub(crate) mod opaque;

use crate::syntax::wide;
use crate::BpTreeView;
use blaze_surface::{FileItemsView, OwnedFileItems};
use crate::wire_size;
use blaze_format::{
    FormatError, Part as WirePart, Persist, Record, SchemaHash, Slice, Verified, Writer, WriterIn,
    declared::Reflected, schema_of,
};
use core::mem::size_of;
use crate::{Ctx, Edition, Extensions, Hole, ItemFingerprint, ItemIdentityKey, ItemKind,
    ItemMetadata, ItemSigHash, ItemBodyHash, ItemSpan, MacroCallExtra, MacroPlace, NONE,
    NodeRow, Origin, RangeU32, SpanMapView, ZirFile, ZirInst, ZirTag, blaze_flags, inst_flags,
    item_flags, lower, repr_flags};
use parser::SyntaxKind as K;

pub const MAGIC: [u8; 8] = *b"BZZIR01\0";
const VERIFICATION: u32 = 1 << 3;
const RENDERED_EXPANSION: u32 = 1 << 2;

/// One root shared by source files, body slabs and macro expansion slabs.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct ZirRecord {
    pub magic: [u8; 8],
    pub settings: u32,
    pub source_len: u32,
    pub tags: Slice<u8>,
    pub flags: Slice<u8>,
    pub data: Slice<u64>,
    pub extra: Slice<u32>,
    pub item_kind: Slice<u8>,
    pub item_flags: Slice<u16>,
    pub item_metadata: Slice<ItemMetadata>,
    pub item_parent: Slice<u32>,
    pub item_bp_bytes: Slice<u8>,
    pub item_name: Slice<u32>,
    pub item_disambig: Slice<u32>,
    pub item_sig_range: Slice<RangeU32>,
    pub item_body_range: Slice<RangeU32>,
    pub item_sig_hash: Slice<[u8; 32]>,
    pub item_body_hash: Slice<[u8; 32]>,
    pub inst_span_delta: Slice<u16>,
    pub span_overflow: Slice<ItemSpan>,
    pub span_overflow_inst: Slice<u32>,
    pub inst_item: Slice<u32>,
    pub item_file_starts: Slice<u32>,
    pub line_starts: Slice<u32>,
    pub strings: Slice<u8>,
    pub raw_tokens: Slice<u32>,
    pub token_ranges: Slice<RangeU32>,
    pub inst_tokens: Slice<RangeU32>,
    pub item_tokens: Slice<RangeU32>,
    pub item_sig_tokens: Slice<RangeU32>,
    pub hygiene: Slice<NodeRow>,
    pub token_inputs: Slice<RangeU32>,
    pub token_contexts: Slice<u32>,
    pub origin_map: Slice<Origin>,
    pub holes: Slice<Hole>,
    pub surface_record: Slice<u8>,
    pub surface_digest: [u8; 32],
    pub surface_names: Slice<[u8; 32]>,
}

impl ZirRecord {
    const MAGIC: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("magic");
    const SETTINGS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("settings");
    const SOURCE_LEN: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("source_len");
    const TAGS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("tags");
    const FLAGS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("flags");
    const DATA: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("data");
    const EXTRA: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("extra");
    const ITEM_KIND: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_kind");
    const ITEM_FLAGS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_flags");
    const ITEM_METADATA: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_metadata");
    const ITEM_PARENT: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_parent");
    const ITEM_BP_BYTES: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_bp_bytes");
    const ITEM_NAME: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_name");
    const ITEM_DISAMBIG: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_disambig");
    const ITEM_SIG_RANGE: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_sig_range");
    const ITEM_BODY_RANGE: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_body_range");
    const ITEM_SIG_HASH: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_sig_hash");
    const ITEM_BODY_HASH: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_body_hash");
    const INST_SPAN_DELTA: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("inst_span_delta");
    const SPAN_OVERFLOW: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("span_overflow");
    const SPAN_OVERFLOW_INST: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("span_overflow_inst");
    const INST_ITEM: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("inst_item");
    const ITEM_FILE_STARTS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_file_starts");
    const LINE_STARTS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("line_starts");
    const STRINGS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("strings");
    const RAW_TOKENS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("raw_tokens");
    const TOKEN_RANGES: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("token_ranges");
    const INST_TOKENS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("inst_tokens");
    const ITEM_TOKENS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_tokens");
    const ITEM_SIG_TOKENS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("item_sig_tokens");
    const HYGIENE: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("hygiene");
    const TOKEN_INPUTS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("token_inputs");
    const TOKEN_CONTEXTS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("token_contexts");
    const ORIGIN_MAP: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("origin_map");
    const HOLES: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("holes");
    const SURFACE_RECORD: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("surface_record");
    const SURFACE_DIGEST: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("surface_digest");
    const SURFACE_NAMES: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("surface_names");
}

const _: () = assert!(
    size_of::<ZirRecord>() == size_of::<[u8; 8]>()
        + size_of::<u32>()
        + size_of::<u32>()
        + size_of::<Slice<u8>>()
        + size_of::<Slice<u8>>()
        + size_of::<Slice<u64>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<u8>>()
        + size_of::<Slice<u16>>()
        + size_of::<Slice<ItemMetadata>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<u8>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<RangeU32>>()
        + size_of::<Slice<RangeU32>>()
        + size_of::<Slice<[u8; 32]>>()
        + size_of::<Slice<[u8; 32]>>()
        + size_of::<Slice<u16>>()
        + size_of::<Slice<ItemSpan>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<u8>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<RangeU32>>()
        + size_of::<Slice<RangeU32>>()
        + size_of::<Slice<RangeU32>>()
        + size_of::<Slice<RangeU32>>()
        + size_of::<Slice<NodeRow>>()
        + size_of::<Slice<RangeU32>>()
        + size_of::<Slice<u32>>()
        + size_of::<Slice<Origin>>()
        + size_of::<Slice<Hole>>()
        + size_of::<Slice<u8>>()
        + size_of::<[u8; 32]>()
        + size_of::<Slice<[u8; 32]>>(),
    "ZirRecord has padding: order its fields by alignment",
);

impl blaze_format::declared::Declared for ZirRecord {
    const SCHEMA: SchemaHash = schema_of(&[
        WirePart::Str("ZirRecord"),
        WirePart::U64(8),
        WirePart::Str("magic"),
        WirePart::U64(wire_size(Self::MAGIC)),
        WirePart::Schema(<[u8; 8] as Record>::SCHEMA),
        WirePart::Str("settings"),
        WirePart::U64(wire_size(Self::SETTINGS)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
        WirePart::Str("source_len"),
        WirePart::U64(wire_size(Self::SOURCE_LEN)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
        WirePart::Str("tags"),
        WirePart::U64(wire_size(Self::TAGS)),
        WirePart::Schema(<Slice<u8> as Record>::SCHEMA),
        WirePart::Str("flags"),
        WirePart::U64(wire_size(Self::FLAGS)),
        WirePart::Schema(<Slice<u8> as Record>::SCHEMA),
        WirePart::Str("data"),
        WirePart::U64(wire_size(Self::DATA)),
        WirePart::Schema(<Slice<u64> as Record>::SCHEMA),
        WirePart::Str("extra"),
        WirePart::U64(wire_size(Self::EXTRA)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("item_kind"),
        WirePart::U64(wire_size(Self::ITEM_KIND)),
        WirePart::Schema(<Slice<u8> as Record>::SCHEMA),
        WirePart::Str("item_flags"),
        WirePart::U64(wire_size(Self::ITEM_FLAGS)),
        WirePart::Schema(<Slice<u16> as Record>::SCHEMA),
        WirePart::Str("item_metadata"),
        WirePart::U64(wire_size(Self::ITEM_METADATA)),
        WirePart::Schema(<Slice<ItemMetadata> as Record>::SCHEMA),
        WirePart::Str("item_parent"),
        WirePart::U64(wire_size(Self::ITEM_PARENT)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("item_bp_bytes"),
        WirePart::U64(wire_size(Self::ITEM_BP_BYTES)),
        WirePart::Schema(<Slice<u8> as Record>::SCHEMA),
        WirePart::Str("item_name"),
        WirePart::U64(wire_size(Self::ITEM_NAME)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("item_disambig"),
        WirePart::U64(wire_size(Self::ITEM_DISAMBIG)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("item_sig_range"),
        WirePart::U64(wire_size(Self::ITEM_SIG_RANGE)),
        WirePart::Schema(<Slice<RangeU32> as Record>::SCHEMA),
        WirePart::Str("item_body_range"),
        WirePart::U64(wire_size(Self::ITEM_BODY_RANGE)),
        WirePart::Schema(<Slice<RangeU32> as Record>::SCHEMA),
        WirePart::Str("item_sig_hash"),
        WirePart::U64(wire_size(Self::ITEM_SIG_HASH)),
        WirePart::Schema(<Slice<[u8; 32]> as Record>::SCHEMA),
        WirePart::Str("item_body_hash"),
        WirePart::U64(wire_size(Self::ITEM_BODY_HASH)),
        WirePart::Schema(<Slice<[u8; 32]> as Record>::SCHEMA),
        WirePart::Str("inst_span_delta"),
        WirePart::U64(wire_size(Self::INST_SPAN_DELTA)),
        WirePart::Schema(<Slice<u16> as Record>::SCHEMA),
        WirePart::Str("span_overflow"),
        WirePart::U64(wire_size(Self::SPAN_OVERFLOW)),
        WirePart::Schema(<Slice<ItemSpan> as Record>::SCHEMA),
        WirePart::Str("span_overflow_inst"),
        WirePart::U64(wire_size(Self::SPAN_OVERFLOW_INST)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("inst_item"),
        WirePart::U64(wire_size(Self::INST_ITEM)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("item_file_starts"),
        WirePart::U64(wire_size(Self::ITEM_FILE_STARTS)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("line_starts"),
        WirePart::U64(wire_size(Self::LINE_STARTS)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("strings"),
        WirePart::U64(wire_size(Self::STRINGS)),
        WirePart::Schema(<Slice<u8> as Record>::SCHEMA),
        WirePart::Str("raw_tokens"),
        WirePart::U64(wire_size(Self::RAW_TOKENS)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("token_ranges"),
        WirePart::U64(wire_size(Self::TOKEN_RANGES)),
        WirePart::Schema(<Slice<RangeU32> as Record>::SCHEMA),
        WirePart::Str("inst_tokens"),
        WirePart::U64(wire_size(Self::INST_TOKENS)),
        WirePart::Schema(<Slice<RangeU32> as Record>::SCHEMA),
        WirePart::Str("item_tokens"),
        WirePart::U64(wire_size(Self::ITEM_TOKENS)),
        WirePart::Schema(<Slice<RangeU32> as Record>::SCHEMA),
        WirePart::Str("item_sig_tokens"),
        WirePart::U64(wire_size(Self::ITEM_SIG_TOKENS)),
        WirePart::Schema(<Slice<RangeU32> as Record>::SCHEMA),
        WirePart::Str("hygiene"),
        WirePart::U64(wire_size(Self::HYGIENE)),
        WirePart::Schema(<Slice<NodeRow> as Record>::SCHEMA),
        WirePart::Str("token_inputs"),
        WirePart::U64(wire_size(Self::TOKEN_INPUTS)),
        WirePart::Schema(<Slice<RangeU32> as Record>::SCHEMA),
        WirePart::Str("token_contexts"),
        WirePart::U64(wire_size(Self::TOKEN_CONTEXTS)),
        WirePart::Schema(<Slice<u32> as Record>::SCHEMA),
        WirePart::Str("origin_map"),
        WirePart::U64(wire_size(Self::ORIGIN_MAP)),
        WirePart::Schema(<Slice<Origin> as Record>::SCHEMA),
        WirePart::Str("holes"),
        WirePart::U64(wire_size(Self::HOLES)),
        WirePart::Schema(<Slice<Hole> as Record>::SCHEMA),
        WirePart::Str("surface_record"),
        WirePart::U64(wire_size(Self::SURFACE_RECORD)),
        WirePart::Schema(<Slice<u8> as Record>::SCHEMA),
        WirePart::Str("surface_digest"),
        WirePart::U64(wire_size(Self::SURFACE_DIGEST)),
        WirePart::Schema(<[u8; 32] as Record>::SCHEMA),
        WirePart::Str("surface_names"),
        WirePart::U64(wire_size(Self::SURFACE_NAMES)),
        WirePart::Schema(<Slice<[u8; 32]> as Record>::SCHEMA),
    ]);
    type Layout = blaze_format::declared::Fields<
        ([u8; 8], (u32, (u32, (Slice<u8>,
        (Slice<u8>, (Slice<u64>, (Slice<u32>, (Slice<u8>,
        (Slice<u16>, (Slice<ItemMetadata>, (Slice<u32>, (Slice<u8>,
        (Slice<u32>, (Slice<u32>, (Slice<RangeU32>, (Slice<RangeU32>,
        (Slice<[u8; 32]>, (Slice<[u8; 32]>, (Slice<u16>, (Slice<ItemSpan>,
        (Slice<u32>, (Slice<u32>, (Slice<u32>, (Slice<u32>,
        (Slice<u8>, (Slice<u32>, (Slice<RangeU32>, (Slice<RangeU32>,
        (Slice<RangeU32>, (Slice<RangeU32>, (Slice<NodeRow>, (Slice<RangeU32>,
        (Slice<u32>, (Slice<Origin>, (Slice<Hole>, (Slice<u8>,
        ([u8; 32], (Slice<[u8; 32]>, ())))))))))))))))))))))))))))))))))))))),
    >;
}

const _: () = blaze_format::declared::assert_declared::<ZirRecord>();

#[derive(Clone, Copy)]
struct SurfaceRecord<'a> {
    bytes: &'a [u8],
    parsed: Option<FileItemsView<'a>>,
}

impl PartialEq for SurfaceRecord<'_> {
    fn eq(&self, other: &Self) -> bool { self.bytes == other.bytes }
}

impl Eq for SurfaceRecord<'_> {}

impl<'a> SurfaceRecord<'a> {
    fn read(bytes: &'a [u8]) -> Result<Self, FormatError> {
        let parsed = if bytes.is_empty() { None } else { Some(FileItemsView::read(bytes)?) };
        Ok(Self { bytes, parsed })
    }
}

/// A checked immutable view needs no allocator, copying or subsequent record walk.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ZirView<'a> {
    pub tags: &'a [u8],
    pub flags: &'a [u8],
    pub data: &'a [u64],
    pub extra: &'a [u32],
    pub item_kind: &'a [u8],
    pub item_flags: &'a [u16],
    pub item_metadata: &'a [ItemMetadata],
    pub item_parent: &'a [u32],
    item_topology: Option<BpTreeView<'a>>,
    pub item_name: &'a [u32],
    pub item_disambig: &'a [u32],
    pub item_sig_range: &'a [RangeU32],
    pub item_body_range: &'a [RangeU32],
    pub item_sig_hash: &'a [[u8; 32]],
    pub item_body_hash: &'a [[u8; 32]],
    pub inst_span_delta: &'a [u16],
    pub span_overflow: &'a [ItemSpan],
    pub span_overflow_inst: &'a [u32],
    pub inst_item: &'a [u32],
    pub item_file_starts: &'a [u32],
    pub line_starts: &'a [u32],
    pub strings: &'a [u8],
    pub raw_tokens: &'a [u32],
    pub token_ranges: &'a [RangeU32],
    pub inst_tokens: &'a [RangeU32],
    pub item_tokens: &'a [RangeU32],
    pub item_sig_tokens: &'a [RangeU32],
    pub hygiene: &'a [NodeRow],
    /// Stream-token ranges of raw expansion tokens, omitted for a one-to-one mapping.
    pub token_inputs: &'a [RangeU32],
    /// Roots and hygiene references, parallel to original expansion stream tokens.
    pub token_contexts: &'a [u32],
    /// Origins parallel to original expansion stream tokens, including invisible delimiters.
    pub origin_map: &'a [Origin],
    pub holes: &'a [Hole],
    surface_record: SurfaceRecord<'a>,
    pub(crate) surface_digest: [u8; 32],
    pub(crate) surface_names: &'a [[u8; 32]],
    pub edition: Edition,
    pub extensions: Extensions,
    pub verification: parser::VerificationEnabled,
    pub source_len: u32,
    rendered_expansion: bool,
}

#[derive(Debug)]
pub enum ZirRecordError { Format(FormatError), Invalid(&'static str) }
impl From<FormatError> for ZirRecordError {
    fn from(error: FormatError) -> Self { Self::Format(error) }
}

#[inline]
fn at<T: Copy>(slice: &[T], index: usize, name: &'static str) -> Result<T, ZirRecordError> {
    slice.get(index).copied().ok_or(ZirRecordError::Invalid(name))
}

impl ZirFile {
    fn surface_bytes(&self) -> &[u8] {
        match &self.surface_record {
            Some(record) => record.as_bytes(),
            None => &[],
        }
    }

    pub fn item_source_range(&self, item: usize) -> Option<RangeU32> {
        self.view().item_source_range(item)
    }

    pub fn item_source_text(&self, item: usize) -> Option<&str> {
        self.view().item_source_text(item)
    }

    /// BPT1 preorder node IDs are item IDs. Top-level items are sibling roots,
    /// and an empty file has zero nodes. A deferred body has its own forest.
    pub fn item_bp_tree(&self) -> BpTreeView<'_> { self.view().item_bp_tree() }

    pub fn item_parent(&self, item: u32) -> Option<u32> { self.view().item_parent(item) }
    pub fn item_first_child(&self, item: u32) -> Option<u32> { self.view().item_first_child(item) }
    pub fn item_next_sibling(&self, item: u32) -> Option<u32> { self.item_bp_tree().next_sibling(item) }
    pub fn item_subtree_size(&self, item: u32) -> u32 { self.item_bp_tree().subtree_size(item) }
    pub fn item_depth(&self, item: u32) -> u32 { self.item_bp_tree().depth(item) }
    pub fn item_lca(&self, left: u32, right: u32) -> Option<u32> { self.item_bp_tree().lca(left, right) }

    pub fn view(&self) -> ZirView<'_> {
        let tree = self.item_bp_bytes.get(4..8).and_then(|count| {
            let nodes = u32::from_le_bytes(count.try_into().ok()?);
            Some(BpTreeView::from_built(&self.item_bp_bytes, nodes))
        });
        ZirView {
            tags: &self.tags, flags: &self.flags, data: &self.data, extra: &self.extra,
            item_kind: &self.item_kind, item_flags: &self.item_flags,
            item_metadata: &self.item_metadata,
            item_topology: tree,
            item_parent: &self.item_parent, item_name: &self.item_name,
            item_disambig: &self.item_disambig, item_sig_range: &self.item_sig_range,
            item_body_range: &self.item_body_range, item_sig_hash: &self.item_sig_hash,
            item_body_hash: &self.item_body_hash, inst_span_delta: &self.inst_span_delta,
            span_overflow: &self.span_overflow, span_overflow_inst: &self.span_overflow_inst,
            inst_item: &self.inst_item, item_file_starts: &self.item_file_starts,
            line_starts: &self.line_starts, strings: &self.strings, raw_tokens: &self.raw_tokens,
            token_ranges: &self.token_ranges, inst_tokens: &self.inst_tokens,
            item_tokens: &self.item_tokens, item_sig_tokens: &self.item_sig_tokens,
            hygiene: &self.hygiene, token_inputs: &self.token_inputs, token_contexts: &self.token_contexts,
            origin_map: &self.origin_map, holes: &self.holes,
            surface_record: SurfaceRecord {
                bytes: self.surface_bytes(),
                parsed: self.surface_record.as_ref().map(OwnedFileItems::view),
            },
            surface_digest: self.surface_digest,
            surface_names: &self.surface_names,
            edition: self.edition, extensions: self.extensions, source_len: self.source_len,
            verification: self.verification,
            rendered_expansion: self.rendered_expansion,
        }
    }
}

fn padded_end(bytes: &[u8], end: usize, alignment: usize) -> Result<usize, ZirRecordError> {
    let bad = || ZirRecordError::Invalid("ZIR padding");
    let Ok(next) = blaze_format::zero_copy::align_up(end, alignment) else {
        return Err(bad());
    };
    if bytes.get(end..next).ok_or_else(bad)?.iter().any(|&byte| byte != 0) {
        return Err(bad());
    }
    Ok(next)
}

// The generic verifier checks each reference in isolation and ignores empty offsets.
// Walk in writer order to exclude aliased columns, gaps and misaligned byte columns.
#[cfg(not(mblaze))]
fn read_column<'a, T: Record>(
    field: &'a Verified<Slice<T>>, cursor: &mut usize, alignment: usize,
) -> Result<&'a [T], ZirRecordError> {
    let start = padded_end(Verified::bytes(field), *cursor, alignment)?;
    let Ok(offset) = isize::try_from(field.offset) else {
        return Err(ZirRecordError::Invalid("ZIR column offset"));
    };
    if Verified::at(field).checked_add_signed(offset) != Some(start) {
        return Err(ZirRecordError::Invalid("ZIR column offset"));
    }
    let values = field.items().as_slice();
    *cursor = start.checked_add(core::mem::size_of_val(values))
        .ok_or(ZirRecordError::Invalid("ZIR column extent"))?;
    Ok(values)
}

// Stage 0 cannot reflect on the const-generic field offset. Use the same
// offset as the writer and check the slice against the original buffer.
#[cfg(mblaze)]
macro_rules! zir_column {
    ($root:ident, $record:ty, $name:ident) => {
        ($root, &$root.$name, offset_of!($record, $name))
    };
}

#[cfg(mblaze)]
fn read_column<'a, T: Record>(
    column: (&'a Verified<ZirRecord>, &'a Slice<T>, usize), cursor: &mut usize, alignment: usize,
) -> Result<&'a [T], ZirRecordError> {
    let (root, field, offset) = column;
    let bytes = Verified::bytes(root);
    let start = padded_end(bytes, *cursor, alignment)?;
    let at = Verified::at(root) + offset;
    if start as i64 - at as i64 != i64::from(field.offset) {
        return Err(ZirRecordError::Invalid("ZIR column offset"));
    }
    let values = field.follow(bytes)?;
    *cursor = start.checked_add(core::mem::size_of_val(values))
        .ok_or(ZirRecordError::Invalid("ZIR column extent"))?;
    Ok(values)
}

impl<'a> ZirView<'a> {
    /// The exact surface projection of a source-file parse, read in place.
    pub fn file_items(self) -> Option<FileItemsView<'a>> { self.surface_record.parsed }

    pub(crate) fn surface_bytes(self) -> &'a [u8] { self.surface_record.bytes }

    /// BPT1 preorder IDs index the item directory directly. Roots have no parent
    /// and the LCA of nodes in different roots is absent.
    pub fn item_bp_tree(&self) -> BpTreeView<'a> {
        self.item_topology.unwrap_or_else(BpTreeView::empty)
    }

    /// Admission proves the parent column agrees with BPT1, so direct queries
    /// need only one column load. In preorder the first child immediately follows.
    pub fn item_parent(&self, item: u32) -> Option<u32> {
        self.item_parent.get(wide(item)).copied().filter(|&parent| parent != NONE)
    }

    pub fn item_first_child(&self, item: u32) -> Option<u32> {
        let next = item.checked_add(1)?;
        (self.item_parent(next) == Some(item)).then_some(next)
    }
    pub fn item_next_sibling(&self, item: u32) -> Option<u32> { self.item_bp_tree().next_sibling(item) }
    pub fn item_subtree_size(&self, item: u32) -> u32 { self.item_bp_tree().subtree_size(item) }
    pub fn item_depth(&self, item: u32) -> u32 { self.item_bp_tree().depth(item) }
    pub fn item_lca(&self, left: u32, right: u32) -> Option<u32> { self.item_bp_tree().lca(left, right) }

    pub fn read(bytes: &'a [u8]) -> Result<Self, ZirRecordError> {
        Self::from_bytes(bytes)
    }

    /// Admit one aligned BZZIR01 extent. The outer format owns the LE header,
    /// schema version, and bounds of all columns. Keep the returned Copy view
    /// for subsequent queries to avoid repeating admission.
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, ZirRecordError> {
        let root = blaze_format::open::<ZirRecord>(bytes)?;
        if padded_end(bytes, Verified::bytes(root).len(), blaze_format::ALIGN)? != bytes.len() {
            return Err(ZirRecordError::Invalid("ZIR trailing bytes"));
        }
        Self::open_verified(root)
    }

    /// Finish ZIR admission from a structurally verified root, including one
    /// obtained through `blaze_format::open_verified` with an expected content ID.
    /// The envelope walk is already complete. Check the cross-column invariants.
    pub fn open_verified(root: &'a Verified<ZirRecord>) -> Result<Self, ZirRecordError> {
        if root.magic != MAGIC { return Err(ZirRecordError::Invalid("BZZIR01 magic")); }
        if root.settings & !(0xff03 | RENDERED_EXPANSION | VERIFICATION) != 0 { return Err(ZirRecordError::Invalid("unknown settings")); }
        let edition = Edition::from_u32(root.settings & 3);
        let [_, extension_bits, _, _] = root.settings.to_le_bytes();
        let extensions = Extensions::from_bits(extension_bits)
            .ok_or(ZirRecordError::Invalid("unknown syntax extension"))?;
        let mut cursor = blaze_format::HEADER_LEN;
        let view = Self {
            tags: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::TAGS }>(root, |r: &ZirRecord| &r.tags),
                &mut cursor, 8,
            )?,
            flags: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::FLAGS }>(root, |r: &ZirRecord| &r.flags),
                &mut cursor, 8,
            )?,
            data: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::DATA }>(root, |r: &ZirRecord| &r.data),
                &mut cursor, 8,
            )?,
            extra: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::EXTRA }>(root, |r: &ZirRecord| &r.extra),
                &mut cursor, 8,
            )?,
            item_kind: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_KIND }>(root, |r: &ZirRecord| &r.item_kind),
                &mut cursor, 8,
            )?,
            item_flags: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_FLAGS }>(root, |r: &ZirRecord| &r.item_flags),
                &mut cursor, 8,
            )?,
            item_metadata: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_METADATA }>(root, |r: &ZirRecord| &r.item_metadata),
                &mut cursor, 8,
            )?,
            item_parent: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_PARENT }>(root, |r: &ZirRecord| &r.item_parent),
                &mut cursor, 8,
            )?,
            item_topology: {
                let bytes = read_column(
                    Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_BP_BYTES }>(root, |r: &ZirRecord| &r.item_bp_bytes),
                    &mut cursor, 8,
                )?;
                Some(BpTreeView::from_bytes(bytes).map_err(|error| match error {
                    crate::BpTreeError::InvalidEncoding => ZirRecordError::Invalid("BPT1 encoding"),
                    crate::BpTreeError::TooManyNodes => ZirRecordError::Invalid("BPT1 node limit"),
                    crate::BpTreeError::Unbalanced => ZirRecordError::Invalid("BPT1 balance"),
                })?)
            },
            item_name: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_NAME }>(root, |r: &ZirRecord| &r.item_name),
                &mut cursor, 8,
            )?,
            item_disambig: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_DISAMBIG }>(root, |r: &ZirRecord| &r.item_disambig),
                &mut cursor, 8,
            )?,
            item_sig_range: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_SIG_RANGE }>(root, |r: &ZirRecord| &r.item_sig_range),
                &mut cursor, 8,
            )?,
            item_body_range: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_BODY_RANGE }>(root, |r: &ZirRecord| &r.item_body_range),
                &mut cursor, 8,
            )?,
            item_sig_hash: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_SIG_HASH }>(root, |r: &ZirRecord| &r.item_sig_hash),
                &mut cursor, 8,
            )?,
            item_body_hash: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_BODY_HASH }>(root, |r: &ZirRecord| &r.item_body_hash),
                &mut cursor, 8,
            )?,
            inst_span_delta: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::INST_SPAN_DELTA }>(root, |r: &ZirRecord| &r.inst_span_delta),
                &mut cursor, 8,
            )?,
            span_overflow: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::SPAN_OVERFLOW }>(root, |r: &ZirRecord| &r.span_overflow),
                &mut cursor, 8,
            )?,
            span_overflow_inst: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::SPAN_OVERFLOW_INST }>(root, |r: &ZirRecord| &r.span_overflow_inst),
                &mut cursor, 8,
            )?,
            inst_item: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::INST_ITEM }>(root, |r: &ZirRecord| &r.inst_item),
                &mut cursor, 8,
            )?,
            item_file_starts: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_FILE_STARTS }>(root, |r: &ZirRecord| &r.item_file_starts),
                &mut cursor, 8,
            )?,
            line_starts: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::LINE_STARTS }>(root, |r: &ZirRecord| &r.line_starts),
                &mut cursor, 8,
            )?,
            strings: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::STRINGS }>(root, |r: &ZirRecord| &r.strings),
                &mut cursor, 8,
            )?,
            raw_tokens: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::RAW_TOKENS }>(root, |r: &ZirRecord| &r.raw_tokens),
                &mut cursor, 8,
            )?,
            token_ranges: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::TOKEN_RANGES }>(root, |r: &ZirRecord| &r.token_ranges),
                &mut cursor, 8,
            )?,
            inst_tokens: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::INST_TOKENS }>(root, |r: &ZirRecord| &r.inst_tokens),
                &mut cursor, 8,
            )?,
            item_tokens: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_TOKENS }>(root, |r: &ZirRecord| &r.item_tokens),
                &mut cursor, 8,
            )?,
            item_sig_tokens: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ITEM_SIG_TOKENS }>(root, |r: &ZirRecord| &r.item_sig_tokens),
                &mut cursor, 8,
            )?,
            hygiene: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::HYGIENE }>(root, |r: &ZirRecord| &r.hygiene),
                &mut cursor, 8,
            )?,
            token_inputs: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::TOKEN_INPUTS }>(root, |r: &ZirRecord| &r.token_inputs),
                &mut cursor, 8,
            )?,
            token_contexts: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::TOKEN_CONTEXTS }>(root, |r: &ZirRecord| &r.token_contexts),
                &mut cursor, 8,
            )?,
            origin_map: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::ORIGIN_MAP }>(root, |r: &ZirRecord| &r.origin_map),
                &mut cursor, 8,
            )?,
            holes: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::HOLES }>(root, |r: &ZirRecord| &r.holes),
                &mut cursor, 8,
            )?,
            surface_record: SurfaceRecord::read(read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::SURFACE_RECORD }>(root, |r: &ZirRecord| &r.surface_record),
                &mut cursor, blaze_format::ALIGN,
            )?)?,
            surface_digest: root.surface_digest,
            surface_names: read_column(
                Verified::<ZirRecord>::field::<_, { ZirRecord::SURFACE_NAMES }>(root, |r: &ZirRecord| &r.surface_names),
                &mut cursor, 8,
            )?,
            edition, extensions, source_len: root.source_len,
            verification: parser::VerificationEnabled::from_bool(root.settings & VERIFICATION != 0),
            rendered_expansion: root.settings & RENDERED_EXPANSION != 0,
        };
        if padded_end(Verified::bytes(root), cursor, 8)? != Verified::at(root) {
            return Err(ZirRecordError::Invalid("ZIR root offset"));
        }
        view.validate()?;
        Ok(view)
    }

    /// `index` is a ZirInst, not an index into raw_tokens. Structural rows return "".
    /// Composite punctuation (such as `->`) returns its complete original lexeme.
    pub fn token_text(self, index: usize) -> &'a str {
        if self.flags.get(index).map_or(true, |&flags| flags & inst_flags::TOKEN == 0) { return ""; }
        let Some(tokens) = self.inst_tokens.get(index) else { return "" };
        let Some(ranges) = self.token_ranges.get(tokens.as_range()) else { return "" };
        let (Some(first), Some(last)) = (ranges.first(), ranges.last()) else { return "" };
        self.text(RangeU32 { start: first.start, end: last.end })
    }
    pub fn raw_token_text(self, index: usize) -> &'a str {
        self.token_ranges.get(index).map_or("", |&range| self.text(range))
    }
    /// Full file-relative byte range, starting at the item's first significant token.
    pub fn item_source_range(self, item: usize) -> Option<RangeU32> {
        let start = *self.item_file_starts.get(item)?;
        let tokens = self.item_tokens.get(item)?;
        let end = if tokens.is_empty() {
            start
        } else {
            self.token_ranges.get(tokens.as_range())?.last()?.end
        };
        Some(RangeU32 { start, end })
    }

    /// Source as written, including trivia between the item's tokens.
    pub fn item_source_text(self, item: usize) -> Option<&'a str> {
        let range = self.item_source_range(item)?;
        core::str::from_utf8(self.strings.get(range.as_range())?).ok()
    }

    pub fn item_name_text(self, index: usize) -> &'a str {
        let Some(&p) = self.item_name.get(index) else { return "" };
        let Some(&[start, len, ..]) = self.extra.get(wide(p)..) else { return "" };
        let Some(end) = start.checked_add(len) else { return "" };
        self.text(RangeU32 { start, end })
    }
    pub fn item_metadata(self, item: usize) -> ItemMetadata {
        self.item_metadata.get(item).copied().unwrap_or_default()
    }
    pub fn item_sig_hash_typed(self, item: usize) -> ItemSigHash {
        self.item_sig_hash.get(item).copied().map(ItemSigHash).unwrap_or_default()
    }
    pub fn item_body_hash_typed(self, item: usize) -> ItemBodyHash {
        self.item_body_hash.get(item).copied().map(ItemBodyHash).unwrap_or_default()
    }
    pub fn item_exports_body(self, item: usize) -> bool {
        crate::fingerprint::item_exports_body(self, item)
    }
    pub fn item_identity_key(self, item: usize) -> ItemIdentityKey {
        crate::fingerprint::item_identity_key(self, item)
    }
    pub fn item_fingerprint(self, item: usize) -> ItemFingerprint {
        crate::fingerprint::item_fingerprint(self, item)
    }
    pub fn span_map(self) -> SpanMapView<'a> { SpanMapView::from_view(self) }
    fn text(self, range: RangeU32) -> &'a str {
        self.strings.get(range.as_range()).and_then(|bytes| core::str::from_utf8(bytes).ok()).unwrap_or("")
    }
    pub fn item_span(self, inst: ZirInst) -> ItemSpan {
        let pair = wide(inst.0).checked_mul(2).and_then(|i| self.inst_span_delta.get(i..));
        let Some(&[lo, len, ..]) = pair else { return ItemSpan::default() };
        if lo != u16::MAX {
            ItemSpan { lo: u32::from(lo), hi: u32::from(lo) + u32::from(len) }
        } else {
            self.span_overflow_inst.binary_search(&inst.0).ok()
                .and_then(|i| self.span_overflow.get(i)).copied().unwrap_or_default()
        }
    }
    pub fn file_span(self, inst: ZirInst) -> ItemSpan {
        let relative = self.item_span(inst);
        let Some(&item) = self.inst_item.get(wide(inst.0)) else { return ItemSpan::default() };
        let base = if item == NONE { 0 } else {
            let Some(&start) = self.item_file_starts.get(wide(item)) else { return ItemSpan::default() };
            start
        };
        let Some(hi) = base.checked_add(relative.hi) else { return ItemSpan::default() };
        ItemSpan { lo: base.saturating_add(relative.lo), hi }
    }
    /// 1-based source line and byte column, materialized only for presentation.
    pub fn line_column(self, byte: u32) -> (u32, u32) {
        self.span_map().line_column(byte)
    }
    pub fn macro_call(self, inst: ZirInst) -> Option<MacroCallExtra> {
        let i = wide(inst.0);
        if self.tags.get(i).copied()? != ZirTag::MacroCall.byte() { return None; }
        let start = usize::try_from(*self.data.get(i)? & 0xffff_ffff).ok()?;
        MacroCallExtra::decode(self.extra.get(start..)?)
    }

    pub(crate) fn macro_events(self, inst: usize) -> Option<&'a [u32]> {
        let data = *self.data.get(inst)?;
        let start = usize::try_from(data & 0xffff_ffff).ok()?.checked_add(MacroCallExtra::WORDS)?;
        let end = start.checked_add(usize::try_from(data >> 32).ok()?)?;
        self.extra.get(start..end)
    }

    /// Original expansion stream tokens of a raw parser token. A lifetime has two.
    pub fn token_input(self, token: u32) -> Option<RangeU32> {
        if self.token_contexts.is_empty() || wide(token) >= self.raw_tokens.len() {
            return None;
        }
        if self.token_inputs.is_empty() {
            return Some(RangeU32 { start: token, end: token.checked_add(1)? });
        }
        self.token_inputs.get(wide(token)).copied()
    }

    pub fn input_token_context(self, token: u32) -> Option<Ctx> {
        Ctx::checked(*self.token_contexts.get(wide(token))?, self.hygiene.len())
    }

    /// The parser token's effective context. On a lifetime it comes from the name.
    pub fn token_context(self, token: u32) -> Option<Ctx> {
        self.input_token_context(self.token_input(token)?.end.checked_sub(1)?)
    }

    /// Expansion origins covered by the instruction, including invisible delimiters
    /// between its original tokens.
    pub fn inst_origins(self, inst: ZirInst) -> &'a [Origin] {
        let Some(tokens) = self.inst_tokens.get(wide(inst.0)) else { return &[] };
        if tokens.start >= tokens.end { return &[]; }
        match (self.token_input(tokens.start), self.token_input(tokens.end - 1)) {
            (Some(first), Some(last)) => self.origin_map.get(wide(first.start)..wide(last.end)).unwrap_or_default(),
            (None, Some(_)) | (None, None) | (Some(_), None) => &[],
        }
    }

    /// Validate every cross-column invariant before lending a view of untrusted records.
    /// Once this succeeds traversal uses slices directly without repeating checks.
    pub fn validate(self) -> Result<(), ZirRecordError> {
        let bad = |what| ZirRecordError::Invalid(what);
        let n = self.tags.len();
        if [self.flags.len(), self.data.len(), self.inst_item.len(), self.inst_tokens.len()].iter().any(|&v| v != n)
            || self.inst_span_delta.len() != n.checked_mul(2).ok_or(bad("instruction count overflow"))? {
            return Err(bad("unequal instruction columns"));
        }
        let Ok(instructions) = u32::try_from(n) else { return Err(bad("instruction count")) };
        let m = self.item_kind.len();
        let topology = self.item_topology.ok_or(bad("missing BPT1 topology"))?;
        if self.file_items().map_or(0, |file| file.len()) != self.surface_names.len() {
            return Err(bad("unequal surface columns"));
        }
        if wide(topology.len()) != m { return Err(bad("BPT1 item count")); }
        if [self.item_flags.len(), self.item_metadata.len(), self.item_parent.len(), self.item_name.len(), self.item_disambig.len(),
            self.item_sig_range.len(), self.item_body_range.len(), self.item_sig_hash.len(), self.item_body_hash.len(),
            self.item_file_starts.len(), self.item_tokens.len(), self.item_sig_tokens.len()].iter().any(|&v| v != m) {
            return Err(bad("unequal item columns"));
        }
        let Ok(text) = core::str::from_utf8(self.strings) else { return Err(bad("string pool UTF-8")) };
        let source = text.get(..wide(self.source_len)).ok_or(bad("source length"))?;
        if let Some(file) = self.file_items() {
            if file.file() != blaze_ids::ContentId::of(crate::FILE_ITEMS_DOMAIN, source.as_bytes()) {
                return Err(bad("surface source digest"));
            }
            // The writer stores each name and attribute once. Bound the aggregate
            // work even if a corrupt directory reuses the same long spans.
            let mut remaining = self.surface_record.bytes.len();
            for entry in file.items() {
                remaining = remaining.checked_sub(entry.name.len())
                    .and_then(|left| left.checked_sub(entry.attrs.to_usize().len()))
                    .ok_or(bad("surface item extents exceed record"))?;
                let item = entry.range.get(source).ok_or(bad("surface item outside source"))?;
                if entry.item.name.is_some_and(|name| name.get(item) != Some(entry.name))
                    || entry.signature.get(item).is_none()
                    || entry.body.is_some_and(|body| body.get(item).is_none())
                    || file.attrs(&entry.item).any(|attr| attr.range.get(item).is_none())
                {
                    return Err(bad("surface item extent"));
                }
            }
            if file.file_attrs().any(|attr| attr.range.get(source).is_none())
                || file.errors().any(|error| error.range.get(source).is_none())
            {
                return Err(bad("file attribute or error outside source"));
            }
        }
        let valid_range = |r: RangeU32, limit: usize| r.start <= r.end && wide(r.end) <= limit;
        let valid_text = |r: RangeU32| valid_range(r, text.len()) && text.is_char_boundary(wide(r.start)) && text.is_char_boundary(wide(r.end));
        if self.raw_tokens.len() != self.token_ranges.len() { return Err(bad("unequal token columns")); }
        let mut previous_end = 0;
        for (&word, &range) in self.raw_tokens.iter().zip(self.token_ranges) {
            // word_kind asserts its input is a valid SyntaxKind. Refuse before calling it.
            if !valid_text(range) || range.start < previous_end || range.is_empty() || range.end > self.source_len {
                return Err(bad("raw token source range"));
            }
            if !crate::body::valid_word(word)
                || parser::word_kind(word).is_trivia()
            {
                return Err(bad("packed parser token word"));
            }
            previous_end = range.end;
        }
        let mut lines = self.line_starts.iter().copied();
        if lines.next() != Some(0) { return Err(bad("line table")); }
        blaze_memchr::simd::try_for_each_newline(source.as_bytes(), |newline| {
            if lines.next().map(wide) != Some(newline + 1) { return Err(bad("line table")); }
            Ok(())
        })?;
        if lines.next().is_some() { return Err(bad("line table")); }
        if self.span_overflow_inst.len() != self.span_overflow.len() ||
            self.span_overflow_inst.windows(2).any(|p| matches!(p, [a, b] if a >= b)) {
            return Err(bad("span overflow ordering"));
        }
        // The checked prefix of item_parent is a linked stack. Each open pushes
        // its preorder ID, and each close pops a previously verified link.
        let mut bit = 0;
        let mut top = NONE;
        for (index, &kind) in (0..topology.len()).zip(self.item_kind) {
            let i = wide(index);
            let kind = ItemKind::from_byte(kind).ok_or(bad("item kind"))?;
            if at(self.item_flags, i, "item_flags")? & !item_flags::ALL != 0 { return Err(bad("unknown item flags")); }
            let metadata = at(self.item_metadata, i, "item_metadata")?;
            if metadata.repr.flags & !repr_flags::ALL != 0 { return Err(bad("unknown item repr flags")); }
            if metadata.blaze & !blaze_flags::ALL != 0 { return Err(bad("unknown item blaze flags")); }
            if metadata.repr.align != 0 && !metadata.repr.align.is_power_of_two() {
                return Err(bad("item repr alignment"));
            }
            if metadata.repr.packed != 0 && !metadata.repr.packed.is_power_of_two() {
                return Err(bad("item repr packing"));
            }
            while !topology.is_open_at(bit) {
                if top == NONE { return Err(bad("BPT1 parent disagrees with item directory")); }
                top = at(self.item_parent, wide(top), "item_parent")?;
                bit += 1;
            }
            if top != at(self.item_parent, i, "item_parent")? {
                return Err(bad("BPT1 parent disagrees with item directory"));
            }
            top = index;
            bit += 1;
            let signature = at(self.item_sig_range, i, "item_sig_range")?;
            let body = at(self.item_body_range, i, "item_body_range")?;
            if !valid_range(signature, n) || signature.is_empty() || !valid_range(body, n) || signature.end != body.start {
                return Err(bad("item instruction ranges"));
            }
            if at(self.item_flags, i, "item_flags")? & item_flags::LAZY_BODY != 0
                && (kind != ItemKind::Fn || body.is_empty() || at(self.tags, wide(body.start), "tags")? != ZirTag::LazyBody.byte())
            {
                return Err(bad("deferred function body"));
            }
            let root = wide(signature.start);
            let sig_tokens = at(self.item_sig_tokens, i, "item_sig_tokens")?;
            let tokens = at(self.item_tokens, i, "item_tokens")?;
            if !valid_range(sig_tokens, self.raw_tokens.len()) || !valid_range(tokens, self.raw_tokens.len())
                || sig_tokens.start != tokens.start || sig_tokens.end > tokens.end
            {
                return Err(bad("item token ranges"));
            }
            let file_start = self.token_ranges.get(wide(tokens.start)).map_or(self.source_len, |r| r.start);
            if at(self.item_file_starts, i, "item_file_starts")? != file_start {
                return Err(bad("item file start"));
            }
            if at(self.inst_item, root, "inst_item")? != top || at(self.inst_tokens, root, "inst_tokens")? != tokens {
                return Err(bad("item root references"));
            }
            let body_start = if body.is_empty() { tokens.end } else { at(self.inst_tokens, wide(body.start), "inst_tokens")?.start };
            if sig_tokens.end != body_start {
                return Err(bad("item signature token boundary"));
            }
            let (root_kind, size) = if at(self.tags, root, "tags")? == ZirTag::MacroCall.byte() {
                if self.macro_call(ZirInst(signature.start)).map_or(true, |call| call.place != MacroPlace::Item) {
                    return Err(bad("item macro root"));
                }
                (Some(ItemKind::MacroCall), 1)
            } else {
                let data = at(self.data, root, "data")?;
                let [lo, hi, _, _, a, b, c, d] = data.to_le_bytes();
                let syntax = u16::from_le_bytes([lo, hi]);
                let root_kind = (syntax < u16::from(K::__LAST)).then(|| K::from(syntax))
                    .and_then(|syntax| lower::item_kind(syntax, None));
                (root_kind, wide(u32::from_le_bytes([a, b, c, d])))
            };
            let expected = if kind == ItemKind::TraitAlias { ItemKind::Trait } else { kind };
            if root_kind != Some(expected) || size == 0 || size > n - root || root + size < wide(body.end) {
                return Err(bad("item root extent"));
            }
            let p = wide(at(self.item_name, i, "item_name")?);
            let pair = self.extra.get(p..p.checked_add(2).ok_or(bad("item name pointer"))?).ok_or(bad("item name pointer"))?;
            let &[start, len] = pair else { return Err(bad("item name pointer")) };
            let end = start.checked_add(len).ok_or(bad("item name length"))?;
            if !valid_text(RangeU32 { start, end }) { return Err(bad("item name UTF-8 range")); }
        }
        let mut overflow = 0;
        // Opaque macros and deferred bodies are emitted in source order. Each
        // variable-length event stream or block must be scanned at most once.
        let mut macro_end = 0;
        let mut opaque_token_end = 0;
        for inst in 0..instructions {
            let i = wide(inst);
            let tag = ZirTag::from_byte(at(self.tags, i, "tags")?).ok_or(bad("instruction tag"))?;
            let tokens = at(self.inst_tokens, i, "inst_tokens")?;
            if !valid_range(tokens, self.raw_tokens.len()) { return Err(bad("instruction token range")); }
            if (tag == ZirTag::Token && (at(self.flags, i, "flags")? != inst_flags::TOKEN || tokens.is_empty()))
                || (tag != ZirTag::Token && at(self.flags, i, "flags")? & inst_flags::TOKEN != 0)
            {
                return Err(bad("token instruction"));
            }
            let item = at(self.inst_item, i, "inst_item")?;
            if item != NONE && wide(item) >= m { return Err(bad("instruction item")); }
            let base = if item == NONE {
                0
            } else {
                let owner = at(self.item_tokens, wide(item), "item_tokens")?;
                if tokens.start < owner.start || tokens.end > owner.end {
                    return Err(bad("instruction outside owning item"));
                }
                at(self.item_file_starts, wide(item), "item_file_starts")?
            };
            let lo = at(self.inst_span_delta, i * 2, "inst_span_delta")?;
            let len = at(self.inst_span_delta, i * 2 + 1, "inst_span_delta")?;
            let span = if lo == u16::MAX {
                if len != u16::MAX || self.span_overflow_inst.get(overflow) != Some(&inst) {
                    return Err(bad("missing span overflow"));
                }
                let span = at(self.span_overflow, overflow, "span_overflow")?; overflow += 1; span
            } else {
                if len == u16::MAX { return Err(bad("invalid compact span")); }
                ItemSpan { lo: u32::from(lo), hi: u32::from(lo) + u32::from(len) }
            };
            // A file offset mistaken for a delta may still fit in the source.
            // Reconstruct both endpoints from the verified token directory.
            // Empty parser events point at the next token or EOF.
            let start = self.token_ranges.get(wide(tokens.start)).map_or(self.source_len, |r| r.start);
            let end = if tokens.is_empty() { start } else { at(self.token_ranges, wide(tokens.end) - 1, "token_ranges")?.end };
            if start.checked_sub(base) != Some(span.lo) || end.checked_sub(base) != Some(span.hi) {
                return Err(bad("item relative span"));
            }
            if tag == ZirTag::MacroCall {
                let call = self.macro_call(ZirInst(inst)).ok_or(bad("macro payload"))?;
                if tokens.start < opaque_token_end || wide(call.path_inst.0) != i
                    || call.delim > 3 || call.tok_start < tokens.start
                    || call.tok_start.checked_add(call.tok_len).map_or(true, |end| end > tokens.end)
                    || (call.hygiene_ctx != NONE && wide(call.hygiene_ctx) >= self.hygiene.len()) {
                    return Err(bad("macro payload references"));
                }
                let Ok(start) = usize::try_from(at(self.data, i, "data")? & 0xffff_ffff) else {
                    return Err(bad("macro offset"));
                };
                let events = self.macro_events(i).ok_or(bad("macro parser events"))?;
                if start < macro_end || !opaque::valid(events, self.raw_tokens.get(tokens.as_range()).ok_or(bad("instruction tokens"))?) {
                    return Err(bad("macro parser events"));
                }
                // macro_events checked both additions against the extra column.
                macro_end = start + MacroCallExtra::WORDS + events.len();
                opaque_token_end = tokens.end;
            } else if tag != ZirTag::Token {
                let Ok(size) = usize::try_from(at(self.data, i, "data")? >> 32) else {
                    return Err(bad("structural subtree size"));
                };
                if size == 0 || size > n - i { return Err(bad("structural subtree size")); }
                if tag == ZirTag::LazyBody {
                    if tokens.start < opaque_token_end || tokens.len() < 2 || size - 1 != wide(tokens.len())
                        || (at(self.data, i, "data")? & 0xffff_ffff) != u64::from(u16::from(K::BLOCK_EXPR))
                        || !is_block(self.raw_tokens.get(tokens.as_range()).ok_or(bad("instruction tokens"))?)
                        || item == NONE || at(self.item_kind, wide(item), "item_kind")? != ItemKind::Fn.byte()
                        || at(self.item_flags, wide(item), "item_flags")? & item_flags::LAZY_BODY == 0
                        || at(self.item_body_range, wide(item), "item_body_range")?.as_range() != (i..i + size)
                    {
                        return Err(bad("deferred function body"));
                    }
                    for (row, token) in (i + 1..i + size).zip(tokens.start..tokens.end) {
                        if at(self.tags, row, "tags")? != ZirTag::Token.byte() || at(self.inst_item, row, "inst_item")? != item
                            || at(self.inst_tokens, row, "inst_tokens")? != (RangeU32 { start: token, end: token + 1 })
                            || at(self.data, row, "data")? != u64::from(u16::from(parser::word_kind(at(self.raw_tokens, wide(token), "raw_tokens")?)))
                        {
                            return Err(bad("deferred token row"));
                        }
                    }
                    opaque_token_end = tokens.end;
                }
            }
            if tag != ZirTag::MacroCall {
                let data = at(self.data, i, "data")?;
                if (data & 0xffff) >= u64::from(u16::from(K::__LAST)) { return Err(bad("instruction syntax kind")); }
                let flags = data & 0xffff_0000;
                if tag == ZirTag::Token {
                    if data >> 32 != 0
                        || data & opaque::FLOAT_SPLIT == 0 && flags != 0
                        || data & opaque::FLOAT_SPLIT != 0 && (flags & !(opaque::FLOAT_SPLIT | opaque::ENDS_IN_DOT) != 0
                            || tokens.len() != 1 || (data & 0xffff) != u64::from(u16::from(K::FLOAT_NUMBER))
                            || parser::word_kind(at(self.raw_tokens, wide(tokens.start), "raw_tokens")?) != K::FLOAT_NUMBER
                            || (data & opaque::ENDS_IN_DOT != 0)
                                != (at(self.raw_tokens, wide(tokens.start), "raw_tokens")? & parser::JOINT == 0))
                    {
                        return Err(bad("token parser event"));
                    }
                } else if flags != 0 && (tag != ZirTag::Syntax || flags != opaque::PARSE_ERROR
                    || (data & 0xffff) != u64::from(u16::from(K::ERROR)) || data >> 32 != 1 || !at(self.inst_tokens, i, "inst_tokens")?.is_empty())
                {
                    return Err(bad("parse error event"));
                }
            }
        }
        if overflow != self.span_overflow.len() { return Err(bad("unused span overflow")); }
        let inputs = self.origin_map.len();
        let non_identity = inputs != 0 && (inputs != self.raw_tokens.len() || !self.token_inputs.is_empty());
        let maps = if non_identity { self.raw_tokens.len() } else { 0 };
        if self.token_contexts.len() != inputs || self.token_inputs.len() != maps {
            return Err(bad("unequal expansion token columns"));
        }
        let mut previous = RangeU32::default();
        for (index, (&word, range)) in self.raw_tokens.iter().zip(self.token_inputs).enumerate() {
            if !valid_range(*range, inputs) || range.is_empty() {
                return Err(bad("expansion parser token input range"));
            }
            let ordered = if self.rendered_expansion {
                // A renderer can spell one stream token as several words (`$crate`) or
                // combine adjacent tokens. Its projected ranges still move forward.
                range.start >= previous.start && range.end >= previous.end
            } else {
                use parser::SyntaxKind as K;
                let kind = parser::word_kind(word);
                // A lifetime can own an invalid name inside an opaque token tree. A split
                // `$crate` stream spelling can also be one parser identifier.
                let pair = range.len() == 2 && (matches!(kind, K::LIFETIME_IDENT | K::ERROR)
                    || (kind == K::IDENT && self.raw_token_text(index) == "$crate"));
                let signed_literal = index > 0 && *range == previous && range.len() == 1
                    && matches!(kind, K::INT_NUMBER | K::FLOAT_NUMBER)
                    && parser::word_kind(at(self.raw_tokens, index - 1, "raw_tokens")?) == K::MINUS
                    && self.raw_token_text(index - 1) == "-";
                signed_literal || (range.start >= previous.end && (range.len() == 1 || pair))
            };
            if !ordered {
                return Err(bad("expansion parser token input range"));
            }
            previous = *range;
        }
        for (i, ctx) in self.hygiene.iter().enumerate() {
            if let Some(why) = ctx.refused(i) { return Err(bad(why)); }
        }
        if self.token_contexts.iter().any(|&ctx| Ctx::checked(ctx, self.hygiene.len()).is_none()) {
            return Err(bad("expansion token context"));
        }
        if self.origin_map.iter().any(|origin| origin.token_origin().is_none()) {
            return Err(bad("expansion token origin"));
        }
        if self.holes.windows(2).any(|pair| matches!(pair, [a, b] if a.token >= b.token)) {
            return Err(bad("location hole order"));
        }
        for hole in self.holes {
            let kind = hole.kind().ok_or(bad("location hole"))?;
            if !self.token_input(hole.token).is_some_and(|input| input.len() == 1)
                || !crate::expand::is_location_placeholder(
                    kind,
                    at(self.raw_tokens, wide(hole.token), "raw_tokens")?,
                    self.strings.get(at(self.token_ranges, wide(hole.token), "token_ranges")?.as_range()).ok_or(bad("hole text"))?,
                )
            {
                return Err(bad("location hole"));
            }
        }
        Ok(())
    }
}

/// A deferred block consumes exactly one balanced brace group. Raw token words
/// cannot hide braces in a pre-lexed lazy token because replay needs every word.
fn is_block(words: &[u32]) -> bool {
    if words.first().map_or(true, |&word| parser::word_kind(word) != K::L_CURLY) {
        return false;
    }
    let mut depth = 0usize;
    for (i, &word) in words.iter().enumerate() {
        let kind = parser::word_kind(word);
        if kind == K::L_CURLY {
            depth += 1;
        } else if kind == K::R_CURLY {
            depth -= 1;
            if depth == 0 { return i + 1 == words.len(); }
        }
    }
    false
}

// Plan all references before extending the writer. Persist::write is infallible,
// so an unrepresentable record must fail before copying any of its columns.
fn plan_column<T>(end: &mut usize, values: &[T], alignment: usize) -> Option<u64> {
    let alignment = alignment.max(core::mem::align_of::<T>());
    let start = blaze_format::zero_copy::align_up(*end, alignment).ok()?;
    *end = start.checked_add(core::mem::size_of_val(values))?;
    u64::try_from(start).ok()
}

fn column_ref<T>(
    root: u64, field_offset: usize, start: u64, len: usize,
) -> Result<Slice<T>, blaze_format::Unfit> {
    let far = || blaze_format::Unfit::Far {
        field_at: u64::MAX, target_at: start, offset: "i32",
    };
    let Ok(offset) = u64::try_from(field_offset) else { return Err(far()) };
    let field_at = root.checked_add(offset).ok_or_else(far)?;
    Slice::between_as(field_at, start, len)
}

// ZirRecord has no padding. Advance in declaration order.
struct ColumnRefs {
    root: u64,
    offset: usize,
}

impl ColumnRefs {
    fn next<T>(&mut self, start: u64, values: &[T]) -> Option<Slice<T>> {
        let field = column_ref(self.root, self.offset, start, values.len()).ok()?;
        self.offset += core::mem::size_of_val(&field);
        Some(field)
    }
}

fn write_column<P: WriterIn, T: Record>(out: &mut Writer<P>, values: &[T]) {
    out.pad(8);
    out.push_slice(values);
}

impl ZirFile {
    fn plan_record(&self, start: u64) -> Option<ZirRecord> {
        let mut end = usize::try_from(start).ok()?;
        let tags = plan_column(&mut end, &self.tags, 8)?;
        let flags = plan_column(&mut end, &self.flags, 8)?;
        let data = plan_column(&mut end, &self.data, 8)?;
        let extra = plan_column(&mut end, &self.extra, 8)?;
        let item_kind = plan_column(&mut end, &self.item_kind, 8)?;
        let item_flags = plan_column(&mut end, &self.item_flags, 8)?;
        let item_metadata = plan_column(&mut end, &self.item_metadata, 8)?;
        let item_parent = plan_column(&mut end, &self.item_parent, 8)?;
        let item_bp_bytes = plan_column(&mut end, &self.item_bp_bytes, 8)?;
        let item_name = plan_column(&mut end, &self.item_name, 8)?;
        let item_disambig = plan_column(&mut end, &self.item_disambig, 8)?;
        let item_sig_range = plan_column(&mut end, &self.item_sig_range, 8)?;
        let item_body_range = plan_column(&mut end, &self.item_body_range, 8)?;
        let item_sig_hash = plan_column(&mut end, &self.item_sig_hash, 8)?;
        let item_body_hash = plan_column(&mut end, &self.item_body_hash, 8)?;
        let inst_span_delta = plan_column(&mut end, &self.inst_span_delta, 8)?;
        let span_overflow = plan_column(&mut end, &self.span_overflow, 8)?;
        let span_overflow_inst = plan_column(&mut end, &self.span_overflow_inst, 8)?;
        let inst_item = plan_column(&mut end, &self.inst_item, 8)?;
        let item_file_starts = plan_column(&mut end, &self.item_file_starts, 8)?;
        let line_starts = plan_column(&mut end, &self.line_starts, 8)?;
        let strings = plan_column(&mut end, &self.strings, 8)?;
        let raw_tokens = plan_column(&mut end, &self.raw_tokens, 8)?;
        let token_ranges = plan_column(&mut end, &self.token_ranges, 8)?;
        let inst_tokens = plan_column(&mut end, &self.inst_tokens, 8)?;
        let item_tokens = plan_column(&mut end, &self.item_tokens, 8)?;
        let item_sig_tokens = plan_column(&mut end, &self.item_sig_tokens, 8)?;
        let hygiene = plan_column(&mut end, &self.hygiene, 8)?;
        let token_inputs = plan_column(&mut end, &self.token_inputs, 8)?;
        let token_contexts = plan_column(&mut end, &self.token_contexts, 8)?;
        let origin_map = plan_column(&mut end, &self.origin_map, 8)?;
        let holes = plan_column(&mut end, &self.holes, 8)?;
        // Embedded buffers require stricter alignment even when empty.
        let surface_bytes = self.surface_bytes();
        let surface_record = plan_column(&mut end, surface_bytes, blaze_format::ALIGN)?;
        let surface_names = plan_column(&mut end, &self.surface_names, 8)?;
        let root = blaze_format::zero_copy::align_up(end, 8).ok()?;
        let end = root.checked_add(core::mem::size_of::<ZirRecord>())?;
        let padded = blaze_format::zero_copy::align_up(end, blaze_format::ALIGN).ok()?;
        isize::try_from(padded).ok()?;

        let settings = u32::from(crate::syntax::edition_byte(self.edition))
            | (u32::from(self.extensions.bits()) << 8)
            | if self.verification.is_enabled() { VERIFICATION } else { 0 }
            | if self.rendered_expansion { RENDERED_EXPANSION } else { 0 };
        let mut refs = ColumnRefs {
            root: u64::try_from(root).ok()?,
            offset: core::mem::size_of_val(&MAGIC)
                + core::mem::size_of_val(&settings)
                + core::mem::size_of_val(&self.source_len),
        };
        Some(ZirRecord {
            magic: MAGIC,
            settings,
            source_len: self.source_len,
            tags: refs.next(tags, &self.tags)?,
            flags: refs.next(flags, &self.flags)?,
            data: refs.next(data, &self.data)?,
            extra: refs.next(extra, &self.extra)?,
            item_kind: refs.next(item_kind, &self.item_kind)?,
            item_flags: refs.next(item_flags, &self.item_flags)?,
            item_metadata: refs.next(item_metadata, &self.item_metadata)?,
            item_parent: refs.next(item_parent, &self.item_parent)?,
            item_bp_bytes: refs.next(item_bp_bytes, &self.item_bp_bytes)?,
            item_name: refs.next(item_name, &self.item_name)?,
            item_disambig: refs.next(item_disambig, &self.item_disambig)?,
            item_sig_range: refs.next(item_sig_range, &self.item_sig_range)?,
            item_body_range: refs.next(item_body_range, &self.item_body_range)?,
            item_sig_hash: refs.next(item_sig_hash, &self.item_sig_hash)?,
            item_body_hash: refs.next(item_body_hash, &self.item_body_hash)?,
            inst_span_delta: refs.next(inst_span_delta, &self.inst_span_delta)?,
            span_overflow: refs.next(span_overflow, &self.span_overflow)?,
            span_overflow_inst: refs.next(span_overflow_inst, &self.span_overflow_inst)?,
            inst_item: refs.next(inst_item, &self.inst_item)?,
            item_file_starts: refs.next(item_file_starts, &self.item_file_starts)?,
            line_starts: refs.next(line_starts, &self.line_starts)?,
            strings: refs.next(strings, &self.strings)?,
            raw_tokens: refs.next(raw_tokens, &self.raw_tokens)?,
            token_ranges: refs.next(token_ranges, &self.token_ranges)?,
            inst_tokens: refs.next(inst_tokens, &self.inst_tokens)?,
            item_tokens: refs.next(item_tokens, &self.item_tokens)?,
            item_sig_tokens: refs.next(item_sig_tokens, &self.item_sig_tokens)?,
            hygiene: refs.next(hygiene, &self.hygiene)?,
            token_inputs: refs.next(token_inputs, &self.token_inputs)?,
            token_contexts: refs.next(token_contexts, &self.token_contexts)?,
            origin_map: refs.next(origin_map, &self.origin_map)?,
            holes: refs.next(holes, &self.holes)?,
            surface_record: refs.next(surface_record, surface_bytes)?,
            surface_digest: self.surface_digest,
            surface_names: {
                refs.offset += core::mem::size_of_val(&self.surface_digest);
                refs.next(surface_names, &self.surface_names)?
            },
        })
    }

    /// Write the flat columns to a fresh writer and return the root offset for `Writer::finish`.
    /// Use `blaze_format::to_bytes` to supply the schema and finish in one call.
    /// Persist cannot return errors. Emit a short, invalid root on wire overflow
    /// so finish succeeds and admission always refuses the result.
    pub fn encode_flat_aligned<P: WriterIn>(&self, out: &mut Writer<P>) -> u64 {
        let Some(root) = self.plan_record(out.next::<u8>()) else { return out.push(b"UNFITZIR") };
        write_column(out, &self.tags);
        write_column(out, &self.flags);
        write_column(out, &self.data);
        write_column(out, &self.extra);
        write_column(out, &self.item_kind);
        write_column(out, &self.item_flags);
        write_column(out, &self.item_metadata);
        write_column(out, &self.item_parent);
        write_column(out, &self.item_bp_bytes);
        write_column(out, &self.item_name);
        write_column(out, &self.item_disambig);
        write_column(out, &self.item_sig_range);
        write_column(out, &self.item_body_range);
        write_column(out, &self.item_sig_hash);
        write_column(out, &self.item_body_hash);
        write_column(out, &self.inst_span_delta);
        write_column(out, &self.span_overflow);
        write_column(out, &self.span_overflow_inst);
        write_column(out, &self.inst_item);
        write_column(out, &self.item_file_starts);
        write_column(out, &self.line_starts);
        write_column(out, &self.strings);
        write_column(out, &self.raw_tokens);
        write_column(out, &self.token_ranges);
        write_column(out, &self.inst_tokens);
        write_column(out, &self.item_tokens);
        write_column(out, &self.item_sig_tokens);
        write_column(out, &self.hygiene);
        write_column(out, &self.token_inputs);
        write_column(out, &self.token_contexts);
        write_column(out, &self.origin_map);
        write_column(out, &self.holes);
        out.push_buffer(self.surface_bytes());
        write_column(out, &self.surface_names);
        out.pad(8);
        out.push(&root)
    }
}

#[cfg(test)]
#[test]
fn column_displacement_includes_the_root_field_offset() -> Result<(), core::num::TryFromIntError> {
    let offset = MAGIC.len() + 2 * core::mem::size_of::<u32>();
    let root = (1u64 << 31) - u64::try_from(offset)?;
    assert!(matches!(column_ref::<u8>(root, offset, 0, 1),
        Ok(tags) if tags.offset == i32::MIN));
    assert!(matches!(column_ref::<u8>(root + 1, offset, 0, 1),
        Err(blaze_format::Unfit::Far { .. })));
    Ok(())
}

impl Persist for ZirFile {
    const SCHEMA: SchemaHash = ZirRecord::SCHEMA;
    type Ref<'a> = crate::ZirFlatView<'a>;

    fn write<P: WriterIn>(&self, out: &mut Writer<P>) -> u64 {
        self.encode_flat_aligned(out)
    }

    fn read(bytes: &[u8]) -> Result<crate::ZirFlatView<'_>, FormatError> {
        crate::ZirFlatView::read(bytes).map_err(|error| match error {
            ZirRecordError::Format(error) => error,
            ZirRecordError::Invalid(what) => FormatError::Invalid { at: 0, what },
        })
    }
}
