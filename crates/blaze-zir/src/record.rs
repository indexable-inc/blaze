//! The BZZIR01 root in blaze-format's ordinary aligned, schema-checked envelope.
//! Reading verifies the envelope and the cross-column invariants once.
pub(crate) mod opaque;

use core::mem::offset_of;
use crate::BpTreeView;
use blaze_surface::{FileItemsView, OwnedFileItems};
use blaze_format::{FormatError, Persist, Record, SchemaHash, Slice, Verified, Writer, WriterIn, field};
use crate::{Ctx, Edition, Extensions, Hole, ItemFingerprint, ItemIdentityKey, ItemKind,
    ItemMetadata, ItemSigHash, ItemBodyHash, ItemSpan, MacroCallExtra, MacroPlace, NONE,
    NodeRow, Origin, RangeU32, SpanMapView, ZirFile, ZirInst, ZirTag, blaze_flags, inst_flags,
    item_flags, lower, repr_flags};
use parser::SyntaxKind as K;

pub const MAGIC: [u8; 8] = *b"BZZIR01\0";
const VERIFICATION: u32 = 1 << 3;
const RENDERED_EXPANSION: u32 = 1 << 2;

blaze_format::record! {
    /// One root shared by source files, body slabs and macro expansion slabs.
    #[derive(Clone, Copy)]
    pub struct ZirRecord: 7 {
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
}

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
        let tree = self.item_bp_bytes.get(4..8).map(|count| {
            let nodes = u32::from_le_bytes(count.try_into().expect("BPT1 node count"));
            BpTreeView::from_built(&self.item_bp_bytes, nodes)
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
    let next = blaze_format::zero_copy::align_up(end, alignment).map_err(|_| bad())?;
    if bytes.get(end..next).ok_or_else(bad)?.iter().any(|&byte| byte != 0) {
        return Err(bad());
    }
    Ok(next)
}

// The generic verifier checks each reference in isolation and ignores empty offsets.
// Walk in writer order to exclude aliased columns, gaps and misaligned byte columns.
fn read_column<'a, T: Record>(
    field: &'a Verified<Slice<T>>, cursor: &mut usize, alignment: usize,
) -> Result<&'a [T], ZirRecordError> {
    let start = padded_end(Verified::bytes(field), *cursor, alignment)?;
    // Both positions are within one byte slice, hence at most isize::MAX.
    if start as i64 - Verified::at(field) as i64 != i64::from(field.offset) {
        return Err(ZirRecordError::Invalid("ZIR column offset"));
    }
    let values = field.items().as_slice();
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
        self.item_topology.expect("ZIR topology checked at publication")
    }

    /// Admission proves the parent column agrees with BPT1, so direct queries
    /// need only one column load. In preorder the first child immediately follows.
    pub fn item_parent(&self, item: u32) -> Option<u32> {
        self.item_parent.get(item as usize).copied().filter(|&parent| parent != NONE)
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
        let extensions = Extensions::from_bits((root.settings >> 8) as u8)
            .ok_or(ZirRecordError::Invalid("unknown syntax extension"))?;
        let mut cursor = blaze_format::HEADER_LEN;
        let view = Self {
            tags: read_column(field!(root, ZirRecord, tags), &mut cursor, 8)?,
            flags: read_column(field!(root, ZirRecord, flags), &mut cursor, 8)?,
            data: read_column(field!(root, ZirRecord, data), &mut cursor, 8)?,
            extra: read_column(field!(root, ZirRecord, extra), &mut cursor, 8)?,
            item_kind: read_column(field!(root, ZirRecord, item_kind), &mut cursor, 8)?,
            item_flags: read_column(field!(root, ZirRecord, item_flags), &mut cursor, 8)?,
            item_metadata: read_column(field!(root, ZirRecord, item_metadata), &mut cursor, 8)?,
            item_parent: read_column(field!(root, ZirRecord, item_parent), &mut cursor, 8)?,
            item_topology: {
                let bytes = read_column(field!(root, ZirRecord, item_bp_bytes), &mut cursor, 8)?;
                Some(BpTreeView::from_bytes(bytes).map_err(|_| ZirRecordError::Invalid("BPT1 encoding"))?)
            },
            item_name: read_column(field!(root, ZirRecord, item_name), &mut cursor, 8)?,
            item_disambig: read_column(field!(root, ZirRecord, item_disambig), &mut cursor, 8)?,
            item_sig_range: read_column(field!(root, ZirRecord, item_sig_range), &mut cursor, 8)?,
            item_body_range: read_column(field!(root, ZirRecord, item_body_range), &mut cursor, 8)?,
            item_sig_hash: read_column(field!(root, ZirRecord, item_sig_hash), &mut cursor, 8)?,
            item_body_hash: read_column(field!(root, ZirRecord, item_body_hash), &mut cursor, 8)?,
            inst_span_delta: read_column(field!(root, ZirRecord, inst_span_delta), &mut cursor, 8)?,
            span_overflow: read_column(field!(root, ZirRecord, span_overflow), &mut cursor, 8)?,
            span_overflow_inst: read_column(field!(root, ZirRecord, span_overflow_inst), &mut cursor, 8)?,
            inst_item: read_column(field!(root, ZirRecord, inst_item), &mut cursor, 8)?,
            item_file_starts: read_column(field!(root, ZirRecord, item_file_starts), &mut cursor, 8)?,
            line_starts: read_column(field!(root, ZirRecord, line_starts), &mut cursor, 8)?,
            strings: read_column(field!(root, ZirRecord, strings), &mut cursor, 8)?,
            raw_tokens: read_column(field!(root, ZirRecord, raw_tokens), &mut cursor, 8)?,
            token_ranges: read_column(field!(root, ZirRecord, token_ranges), &mut cursor, 8)?,
            inst_tokens: read_column(field!(root, ZirRecord, inst_tokens), &mut cursor, 8)?,
            item_tokens: read_column(field!(root, ZirRecord, item_tokens), &mut cursor, 8)?,
            item_sig_tokens: read_column(field!(root, ZirRecord, item_sig_tokens), &mut cursor, 8)?,
            hygiene: read_column(field!(root, ZirRecord, hygiene), &mut cursor, 8)?,
            token_inputs: read_column(field!(root, ZirRecord, token_inputs), &mut cursor, 8)?,
            token_contexts: read_column(field!(root, ZirRecord, token_contexts), &mut cursor, 8)?,
            origin_map: read_column(field!(root, ZirRecord, origin_map), &mut cursor, 8)?,
            holes: read_column(field!(root, ZirRecord, holes), &mut cursor, 8)?,
            surface_record: SurfaceRecord::read(read_column(
                field!(root, ZirRecord, surface_record), &mut cursor, blaze_format::ALIGN,
            )?)?,
            surface_digest: root.surface_digest,
            surface_names: read_column(field!(root, ZirRecord, surface_names), &mut cursor, 8)?,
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
        if self.flags[index] & inst_flags::TOKEN == 0 { return ""; }
        let tokens = self.inst_tokens[index];
        let lo = self.token_ranges[tokens.start as usize].start;
        let hi = self.token_ranges[(tokens.end - 1) as usize].end;
        self.text(RangeU32 { start: lo, end: hi })
    }
    pub fn raw_token_text(self, index: usize) -> &'a str { self.text(self.token_ranges[index]) }
    /// Full file-relative byte range, starting at the item's first significant token.
    pub fn item_source_range(self, item: usize) -> Option<RangeU32> {
        let start = *self.item_file_starts.get(item)?;
        let tokens = self.item_tokens.get(item)?;
        let end = if tokens.is_empty() {
            start
        } else {
            self.token_ranges.get((tokens.end - 1) as usize)?.end
        };
        Some(RangeU32 { start, end })
    }

    /// Source as written, including trivia between the item's tokens.
    pub fn item_source_text(self, item: usize) -> Option<&'a str> {
        let range = self.item_source_range(item)?;
        core::str::from_utf8(self.strings.get(range.as_range())?).ok()
    }

    pub fn item_name_text(self, index: usize) -> &'a str {
        let p = self.item_name[index] as usize;
        self.text(RangeU32 { start: self.extra[p], end: self.extra[p] + self.extra[p + 1] })
    }
    pub fn item_metadata(self, item: usize) -> ItemMetadata { self.item_metadata[item] }
    pub fn item_sig_hash_typed(self, item: usize) -> ItemSigHash {
        ItemSigHash(self.item_sig_hash[item])
    }
    pub fn item_body_hash_typed(self, item: usize) -> ItemBodyHash {
        ItemBodyHash(self.item_body_hash[item])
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
        core::str::from_utf8(&self.strings[range.as_range()]).expect("ZIR UTF-8 checked at publication")
    }
    pub fn item_span(self, inst: ZirInst) -> ItemSpan {
        let i = inst.0 as usize;
        let lo = self.inst_span_delta[2 * i];
        let len = self.inst_span_delta[2 * i + 1];
        if lo != u16::MAX {
            ItemSpan { lo: lo as u32, hi: lo as u32 + len as u32 }
        } else {
            let overflow = self.span_overflow_inst.binary_search(&inst.0).expect("ZIR overflow checked");
            self.span_overflow[overflow]
        }
    }
    pub fn file_span(self, inst: ZirInst) -> ItemSpan {
        let relative = self.item_span(inst);
        let item = self.inst_item[inst.0 as usize];
        let base = if item == NONE { 0 } else { self.item_file_starts[item as usize] };
        ItemSpan { lo: base + relative.lo, hi: base + relative.hi }
    }
    /// 1-based source line and byte column, materialized only for presentation.
    pub fn line_column(self, byte: u32) -> (u32, u32) {
        assert!(byte <= self.source_len);
        let line = self.line_starts.partition_point(|&start| start <= byte).saturating_sub(1);
        (line as u32 + 1, byte - self.line_starts[line] + 1)
    }
    pub fn macro_call(self, inst: ZirInst) -> Option<MacroCallExtra> {
        let i = inst.0 as usize;
        if self.tags.get(i).copied()? != ZirTag::MacroCall as u8 { return None; }
        MacroCallExtra::decode(self.extra.get(self.data[i] as u32 as usize..)?)
    }

    pub(crate) fn macro_events(self, inst: usize) -> Option<&'a [u32]> {
        let data = *self.data.get(inst)?;
        let start = (data as u32 as usize).checked_add(MacroCallExtra::WORDS)?;
        let end = start.checked_add((data >> 32) as usize)?;
        self.extra.get(start..end)
    }

    /// Original expansion stream tokens of a raw parser token. A lifetime has two.
    pub fn token_input(self, token: u32) -> Option<RangeU32> {
        if self.token_contexts.is_empty() || token as usize >= self.raw_tokens.len() {
            return None;
        }
        if self.token_inputs.is_empty() {
            return Some(RangeU32 { start: token, end: token + 1 });
        }
        self.token_inputs.get(token as usize).copied()
    }

    pub fn input_token_context(self, token: u32) -> Option<Ctx> {
        Ctx::checked(*self.token_contexts.get(token as usize)?, self.hygiene.len())
    }

    /// The parser token's effective context. On a lifetime it comes from the name.
    pub fn token_context(self, token: u32) -> Option<Ctx> {
        self.input_token_context(self.token_input(token)?.end - 1)
    }

    /// Expansion origins covered by the instruction, including invisible delimiters
    /// between its original tokens.
    pub fn inst_origins(self, inst: ZirInst) -> &'a [Origin] {
        let Some(tokens) = self.inst_tokens.get(inst.0 as usize) else { return &[] };
        if tokens.is_empty() { return &[]; }
        match (self.token_input(tokens.start), self.token_input(tokens.end - 1)) {
            (Some(first), Some(last)) => &self.origin_map[first.start as usize..last.end as usize],
            _ => &[],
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
        let m = self.item_kind.len();
        let topology = self.item_topology.ok_or(bad("missing BPT1 topology"))?;
        if self.file_items().map_or(0, |file| file.len()) != self.surface_names.len() {
            return Err(bad("unequal surface columns"));
        }
        if topology.len() as usize != m { return Err(bad("BPT1 item count")); }
        if [self.item_flags.len(), self.item_metadata.len(), self.item_parent.len(), self.item_name.len(), self.item_disambig.len(),
            self.item_sig_range.len(), self.item_body_range.len(), self.item_sig_hash.len(), self.item_body_hash.len(),
            self.item_file_starts.len(), self.item_tokens.len(), self.item_sig_tokens.len()].iter().any(|&v| v != m) {
            return Err(bad("unequal item columns"));
        }
        let text = core::str::from_utf8(self.strings).map_err(|_| bad("string pool UTF-8"))?;
        if !text.is_char_boundary(self.source_len as usize) { return Err(bad("source length")); }
        let source = &text[..self.source_len as usize];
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
        let valid_range = |r: RangeU32, limit: usize| r.start <= r.end && r.end as usize <= limit;
        let valid_text = |r: RangeU32| valid_range(r, text.len()) && text.is_char_boundary(r.start as usize) && text.is_char_boundary(r.end as usize);
        if self.raw_tokens.len() != self.token_ranges.len() { return Err(bad("unequal token columns")); }
        let mut previous_end = 0;
        for (&word, &range) in self.raw_tokens.iter().zip(self.token_ranges) {
            // word_kind asserts its input is a valid SyntaxKind. Refuse before calling it.
            // Tokens::new owns validation of packed parser words, including contextual kinds;
            // use token_word's public checked decoder for untrusted record words below.
            if !valid_text(range) || range.start < previous_end || range.is_empty() || range.end > self.source_len {
                return Err(bad("raw token source range"));
            }
            if parser::token_word(word).is_err()
                || matches!(parser::word_kind(word), K::EOF | K::__LAST)
                || parser::word_kind(word).is_trivia()
            {
                return Err(bad("packed parser token word"));
            }
            previous_end = range.end;
        }
        let mut lines = self.line_starts.iter().copied();
        if lines.next() != Some(0) { return Err(bad("line table")); }
        blaze_memchr::simd::try_for_each_newline(source.as_bytes(), |newline| {
            if lines.next() != Some((newline + 1) as u32) { return Err(bad("line table")); }
            Ok(())
        })?;
        if lines.next().is_some() { return Err(bad("line table")); }
        if self.span_overflow_inst.len() != self.span_overflow.len() ||
            self.span_overflow_inst.windows(2).any(|p| p[0] >= p[1]) {
            return Err(bad("span overflow ordering"));
        }
        // The checked prefix of item_parent is a linked stack. Each open pushes
        // its preorder ID, and each close pops a previously verified link.
        let mut bit = 0;
        let mut top = NONE;
        for (i, &kind) in self.item_kind.iter().enumerate() {
            let kind = ItemKind::from_byte(kind).ok_or(bad("item kind"))?;
            if self.item_flags[i] & !item_flags::ALL != 0 { return Err(bad("unknown item flags")); }
            let metadata = self.item_metadata[i];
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
                top = self.item_parent[top as usize];
                bit += 1;
            }
            if top != self.item_parent[i] {
                return Err(bad("BPT1 parent disagrees with item directory"));
            }
            top = i as u32;
            bit += 1;
            let signature = self.item_sig_range[i];
            let body = self.item_body_range[i];
            if !valid_range(signature, n) || signature.is_empty() || !valid_range(body, n) || signature.end != body.start {
                return Err(bad("item instruction ranges"));
            }
            if self.item_flags[i] & item_flags::LAZY_BODY != 0
                && (kind != ItemKind::Fn || body.is_empty() || self.tags[body.start as usize] != ZirTag::LazyBody as u8)
            {
                return Err(bad("deferred function body"));
            }
            let root = signature.start as usize;
            let sig_tokens = self.item_sig_tokens[i];
            let tokens = self.item_tokens[i];
            if !valid_range(sig_tokens, self.raw_tokens.len()) || !valid_range(tokens, self.raw_tokens.len())
                || sig_tokens.start != tokens.start || sig_tokens.end > tokens.end
            {
                return Err(bad("item token ranges"));
            }
            let file_start = self.token_ranges.get(tokens.start as usize).map_or(self.source_len, |r| r.start);
            if self.item_file_starts[i] != file_start {
                return Err(bad("item file start"));
            }
            if self.inst_item[root] != i as u32 || self.inst_tokens[root] != tokens {
                return Err(bad("item root references"));
            }
            let body_start = if body.is_empty() { tokens.end } else { self.inst_tokens[body.start as usize].start };
            if sig_tokens.end != body_start {
                return Err(bad("item signature token boundary"));
            }
            let (root_kind, size) = if self.tags[root] == ZirTag::MacroCall as u8 {
                if self.macro_call(ZirInst(root as u32)).is_none_or(|call| call.place != MacroPlace::Item) {
                    return Err(bad("item macro root"));
                }
                (Some(ItemKind::MacroCall), 1)
            } else {
                let syntax = self.data[root] as u16;
                let root_kind = (syntax < K::__LAST as u16).then(|| K::from(syntax))
                    .and_then(|syntax| lower::item_kind(syntax, None));
                (root_kind, (self.data[root] >> 32) as usize)
            };
            let expected = if kind == ItemKind::TraitAlias { ItemKind::Trait } else { kind };
            if root_kind != Some(expected) || size == 0 || size > n - root || root + size < body.end as usize {
                return Err(bad("item root extent"));
            }
            let p = self.item_name[i] as usize;
            let pair = self.extra.get(p..p.checked_add(2).ok_or(bad("item name pointer"))?).ok_or(bad("item name pointer"))?;
            let end = pair[0].checked_add(pair[1]).ok_or(bad("item name length"))?;
            if !valid_text(RangeU32 { start: pair[0], end }) { return Err(bad("item name UTF-8 range")); }
        }
        let mut overflow = 0;
        // Opaque macros and deferred bodies are emitted in source order. Each
        // variable-length event stream or block must be scanned at most once.
        let mut macro_end = 0;
        let mut opaque_token_end = 0;
        for i in 0..n {
            let tag = ZirTag::from_byte(self.tags[i]).ok_or(bad("instruction tag"))?;
            if !valid_range(self.inst_tokens[i], self.raw_tokens.len()) { return Err(bad("instruction token range")); }
            if (tag == ZirTag::Token && (self.flags[i] != inst_flags::TOKEN || self.inst_tokens[i].is_empty()))
                || (tag != ZirTag::Token && self.flags[i] & inst_flags::TOKEN != 0)
            {
                return Err(bad("token instruction"));
            }
            let item = self.inst_item[i];
            if item != NONE && item as usize >= m { return Err(bad("instruction item")); }
            let base = if item == NONE { 0 } else { self.item_file_starts[item as usize] };
            let lo = self.inst_span_delta[i * 2]; let len = self.inst_span_delta[i * 2 + 1];
            let span = if lo == u16::MAX {
                if len != u16::MAX || self.span_overflow_inst.get(overflow) != Some(&(i as u32)) {
                    return Err(bad("missing span overflow"));
                }
                let span = self.span_overflow[overflow]; overflow += 1; span
            } else {
                if len == u16::MAX { return Err(bad("invalid compact span")); }
                ItemSpan { lo: lo as u32, hi: lo as u32 + len as u32 }
            };
            if span.lo > span.hi || base.checked_add(span.hi).is_none_or(|hi| hi > self.source_len) {
                return Err(bad("item relative span"));
            }
            if tag == ZirTag::MacroCall {
                let call = self.macro_call(ZirInst(i as u32)).ok_or(bad("macro payload"))?;
                let tokens = self.inst_tokens[i];
                if tokens.start < opaque_token_end || call.path_inst.0 as usize != i
                    || call.delim > 3 || call.tok_start < tokens.start
                    || call.tok_start.checked_add(call.tok_len).is_none_or(|end| end > tokens.end)
                    || (call.hygiene_ctx != NONE && call.hygiene_ctx as usize >= self.hygiene.len()) {
                    return Err(bad("macro payload references"));
                }
                let start = self.data[i] as u32 as usize;
                let events = self.macro_events(i).ok_or(bad("macro parser events"))?;
                if start < macro_end || !opaque::valid(events, &self.raw_tokens[tokens.as_range()]) {
                    return Err(bad("macro parser events"));
                }
                // macro_events checked both additions against the extra column.
                macro_end = start + MacroCallExtra::WORDS + events.len();
                opaque_token_end = tokens.end;
            } else if tag != ZirTag::Token {
                let size = (self.data[i] >> 32) as usize;
                if size == 0 || size > n - i { return Err(bad("structural subtree size")); }
                if tag == ZirTag::LazyBody {
                    let tokens = self.inst_tokens[i];
                    if tokens.start < opaque_token_end || tokens.len() < 2 || size - 1 != tokens.len() as usize
                        || self.data[i] as u32 != K::BLOCK_EXPR as u32
                        || !is_block(&self.raw_tokens[tokens.as_range()])
                        || item == NONE || self.item_kind[item as usize] != ItemKind::Fn as u8
                        || self.item_flags[item as usize] & item_flags::LAZY_BODY == 0
                        || self.item_body_range[item as usize] != (RangeU32 { start: i as u32, end: (i + size) as u32 })
                    {
                        return Err(bad("deferred function body"));
                    }
                    for (row, token) in (i + 1..i + size).zip(tokens.start..tokens.end) {
                        if self.tags[row] != ZirTag::Token as u8 || self.inst_item[row] != item
                            || self.inst_tokens[row] != (RangeU32 { start: token, end: token + 1 })
                            || self.data[row] != parser::word_kind(self.raw_tokens[token as usize]) as u64
                        {
                            return Err(bad("deferred token row"));
                        }
                    }
                    opaque_token_end = tokens.end;
                }
            }
            if tag != ZirTag::MacroCall {
                let data = self.data[i];
                if data as u16 >= K::__LAST as u16 { return Err(bad("instruction syntax kind")); }
                let flags = data & 0xffff_0000;
                if tag == ZirTag::Token {
                    let tokens = self.inst_tokens[i];
                    if data >> 32 != 0
                        || data & opaque::FLOAT_SPLIT == 0 && flags != 0
                        || data & opaque::FLOAT_SPLIT != 0 && (flags & !(opaque::FLOAT_SPLIT | opaque::ENDS_IN_DOT) != 0
                            || tokens.len() != 1 || data as u16 != K::FLOAT_NUMBER as u16
                            || parser::word_kind(self.raw_tokens[tokens.start as usize]) != K::FLOAT_NUMBER
                            || (data & opaque::ENDS_IN_DOT != 0)
                                != (self.raw_tokens[tokens.start as usize] & parser::JOINT == 0))
                    {
                        return Err(bad("token parser event"));
                    }
                } else if flags != 0 && (tag != ZirTag::Syntax || flags != opaque::PARSE_ERROR
                    || data as u16 != K::ERROR as u16 || data >> 32 != 1 || !self.inst_tokens[i].is_empty())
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
                    && parser::word_kind(self.raw_tokens[index - 1]) == K::MINUS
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
        for hole in self.holes {
            let kind = hole.kind().ok_or(bad("location hole"))?;
            if !self.token_input(hole.token).is_some_and(|input| input.len() == 1)
                || !crate::expand::is_location_placeholder(
                    kind,
                    self.raw_tokens[hole.token as usize],
                    &self.strings[self.token_ranges[hole.token as usize].as_range()],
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
    if words.first().is_none_or(|&word| parser::word_kind(word) != K::L_CURLY) {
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

impl ZirFile {
    /// Write the flat columns to a fresh writer and return the root offset for `Writer::finish`.
    /// Use `blaze_format::to_bytes` to supply the schema and finish in one call.
    pub fn encode_flat_aligned<P: WriterIn>(&self, out: &mut Writer<P>) -> u64 {
        // All sections start at 8-byte boundaries, including byte-sized hot columns.
        out.pad(8); let tags = out.push_slice(&self.tags);
        out.pad(8); let flags = out.push_slice(&self.flags);
        out.pad(8); let data = out.push_slice(&self.data);
        out.pad(8); let extra = out.push_slice(&self.extra);
        out.pad(8); let item_kind = out.push_slice(&self.item_kind);
        out.pad(8); let item_flags = out.push_slice(&self.item_flags);
        out.pad(8); let item_metadata = out.push_slice(&self.item_metadata);
        out.pad(8); let item_parent = out.push_slice(&self.item_parent);
        out.pad(8); let item_bp_bytes = out.push_slice(&self.item_bp_bytes);
        out.pad(8); let item_name = out.push_slice(&self.item_name);
        out.pad(8); let item_disambig = out.push_slice(&self.item_disambig);
        out.pad(8); let item_sig_range = out.push_slice(&self.item_sig_range);
        out.pad(8); let item_body_range = out.push_slice(&self.item_body_range);
        out.pad(8); let item_sig_hash = out.push_slice(&self.item_sig_hash);
        out.pad(8); let item_body_hash = out.push_slice(&self.item_body_hash);
        out.pad(8); let inst_span_delta = out.push_slice(&self.inst_span_delta);
        out.pad(8); let span_overflow = out.push_slice(&self.span_overflow);
        out.pad(8); let span_overflow_inst = out.push_slice(&self.span_overflow_inst);
        out.pad(8); let inst_item = out.push_slice(&self.inst_item);
        out.pad(8); let item_file_starts = out.push_slice(&self.item_file_starts);
        out.pad(8); let line_starts = out.push_slice(&self.line_starts);
        out.pad(8); let strings = out.push_slice(&self.strings);
        out.pad(8); let raw_tokens = out.push_slice(&self.raw_tokens);
        out.pad(8); let token_ranges = out.push_slice(&self.token_ranges);
        out.pad(8); let inst_tokens = out.push_slice(&self.inst_tokens);
        out.pad(8); let item_tokens = out.push_slice(&self.item_tokens);
        out.pad(8); let item_sig_tokens = out.push_slice(&self.item_sig_tokens);
        out.pad(8); let hygiene = out.push_slice(&self.hygiene);
        out.pad(8); let token_inputs = out.push_slice(&self.token_inputs);
        out.pad(8); let token_contexts = out.push_slice(&self.token_contexts);
        out.pad(8); let origin_map = out.push_slice(&self.origin_map);
        out.pad(8); let holes = out.push_slice(&self.holes);
        let surface_bytes = self.surface_bytes();
        let surface_record = out.push_buffer(surface_bytes);
        out.pad(8);
        let surface_names = out.push_slice(&self.surface_names);
        out.pad(8);
        let at = out.next::<ZirRecord>();
        let root = ZirRecord {
            magic: MAGIC,
            settings: self.edition as u32 | ((self.extensions.bits() as u32) << 8)
                | if self.verification.is_enabled() { VERIFICATION } else { 0 }
                | if self.rendered_expansion { RENDERED_EXPANSION } else { 0 },
            source_len: self.source_len,
            tags: Slice::between(at + offset_of!(ZirRecord, tags) as u64, tags, self.tags.len()),
            flags: Slice::between(at + offset_of!(ZirRecord, flags) as u64, flags, self.flags.len()),
            data: Slice::between(at + offset_of!(ZirRecord, data) as u64, data, self.data.len()),
            extra: Slice::between(at + offset_of!(ZirRecord, extra) as u64, extra, self.extra.len()),
            item_kind: Slice::between(at + offset_of!(ZirRecord, item_kind) as u64, item_kind, self.item_kind.len()),
            item_flags: Slice::between(at + offset_of!(ZirRecord, item_flags) as u64, item_flags, self.item_flags.len()),
            item_metadata: Slice::between(at + offset_of!(ZirRecord, item_metadata) as u64, item_metadata, self.item_metadata.len()),
            item_parent: Slice::between(at + offset_of!(ZirRecord, item_parent) as u64, item_parent, self.item_parent.len()),
            item_bp_bytes: Slice::between(at + offset_of!(ZirRecord, item_bp_bytes) as u64, item_bp_bytes, self.item_bp_bytes.len()),
            item_name: Slice::between(at + offset_of!(ZirRecord, item_name) as u64, item_name, self.item_name.len()),
            item_disambig: Slice::between(at + offset_of!(ZirRecord, item_disambig) as u64, item_disambig, self.item_disambig.len()),
            item_sig_range: Slice::between(at + offset_of!(ZirRecord, item_sig_range) as u64, item_sig_range, self.item_sig_range.len()),
            item_body_range: Slice::between(at + offset_of!(ZirRecord, item_body_range) as u64, item_body_range, self.item_body_range.len()),
            item_sig_hash: Slice::between(at + offset_of!(ZirRecord, item_sig_hash) as u64, item_sig_hash, self.item_sig_hash.len()),
            item_body_hash: Slice::between(at + offset_of!(ZirRecord, item_body_hash) as u64, item_body_hash, self.item_body_hash.len()),
            inst_span_delta: Slice::between(at + offset_of!(ZirRecord, inst_span_delta) as u64, inst_span_delta, self.inst_span_delta.len()),
            span_overflow: Slice::between(at + offset_of!(ZirRecord, span_overflow) as u64, span_overflow, self.span_overflow.len()),
            span_overflow_inst: Slice::between(at + offset_of!(ZirRecord, span_overflow_inst) as u64, span_overflow_inst, self.span_overflow_inst.len()),
            inst_item: Slice::between(at + offset_of!(ZirRecord, inst_item) as u64, inst_item, self.inst_item.len()),
            item_file_starts: Slice::between(at + offset_of!(ZirRecord, item_file_starts) as u64, item_file_starts, self.item_file_starts.len()),
            line_starts: Slice::between(at + offset_of!(ZirRecord, line_starts) as u64, line_starts, self.line_starts.len()),
            strings: Slice::between(at + offset_of!(ZirRecord, strings) as u64, strings, self.strings.len()),
            raw_tokens: Slice::between(at + offset_of!(ZirRecord, raw_tokens) as u64, raw_tokens, self.raw_tokens.len()),
            token_ranges: Slice::between(at + offset_of!(ZirRecord, token_ranges) as u64, token_ranges, self.token_ranges.len()),
            inst_tokens: Slice::between(at + offset_of!(ZirRecord, inst_tokens) as u64, inst_tokens, self.inst_tokens.len()),
            item_tokens: Slice::between(at + offset_of!(ZirRecord, item_tokens) as u64, item_tokens, self.item_tokens.len()),
            item_sig_tokens: Slice::between(at + offset_of!(ZirRecord, item_sig_tokens) as u64, item_sig_tokens, self.item_sig_tokens.len()),
            hygiene: Slice::between(at + offset_of!(ZirRecord, hygiene) as u64, hygiene, self.hygiene.len()),
            token_inputs: Slice::between(at + offset_of!(ZirRecord, token_inputs) as u64, token_inputs, self.token_inputs.len()),
            token_contexts: Slice::between(at + offset_of!(ZirRecord, token_contexts) as u64, token_contexts, self.token_contexts.len()),
            origin_map: Slice::between(at + offset_of!(ZirRecord, origin_map) as u64, origin_map, self.origin_map.len()),
            holes: Slice::between(at + offset_of!(ZirRecord, holes) as u64, holes, self.holes.len()),
            surface_record: Slice::between(at + offset_of!(ZirRecord, surface_record) as u64, surface_record, surface_bytes.len()),
            surface_digest: self.surface_digest,
            surface_names: Slice::between(at + offset_of!(ZirRecord, surface_names) as u64, surface_names, self.surface_names.len()),
        };
        out.push(&root)
    }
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
