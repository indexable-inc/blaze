//! `BZIR01` — the unified, self-contained, zero-copy typed body record (Research R11 / Pillar #1).
//!
//! One blaze-format buffer per item body holding:
//! - the portable type table (`ty_nodes`, `ty_lists`, `record_schemas`, `record_names`) read in
//!   place through zero-copy [`PTysView<'b>`] with **0 heap allocations** and **0 `Vec<PNode>` decode**,
//! - the root [`BodyRoot`] and all embedded sub-bodies (`closures`, `coroutines`, `sub_consts`,
//!   `local_items`) in one flat `sub_bodies` table,
//! - the sorted closed-world [`RefEntry`] table and UTF-8 `ref_strings` so every `ItemKey`
//!   referenced by any body in the record resolves locally in O(log R) binary search,
//! - opaque hidden types, `format_args!` templates, polymorphic item sites, param usage flags,
//!   and optional `inline for` template bytes.
//!
//! Two proof-carrying entrypoints (rule 74):
//! - [`open`] verifies every structural, cryptographic (`table_id`), type-DAG, body (`verify_ref`),
//!   and closed-world `RefEntry` invariant once, returning [`VerifiedUnified<'b>`].
//! - [`open_verified_segment`] accepts a [`VerifiedSegment`] proof (obtained once at boot/fetch)
//!   and opens the buffer in **O(1)** header work without re-walking rows or allocating.
#![blaze::sans_io]

use blaze_format_core::{FormatError, Own, Placed, Record, Slice, Unfit, Writer, WriterOpts, open_as};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, Erased, Vec};

use crate::guarded::guard;
use blaze_typeck::{ItemKey, List, Name, PNode, PTy, PTys, RecordSchema, StableHasher};
use core::alloc::Allocator;
use core::cell::Cell;
use core::mem::offset_of;

use crate::body::{BodyRef, Callee, CalleeId, Const, ConstKind, NONE, Table, TyError};
use crate::code::{TyWords, decode_ty, encode_ty, join, split, ty_children};
use crate::record::{BodyRoot, EncodeError, OpenError, body_of, write_root};
use crate::verify::{Verified, VerifyError, verified_from_segment, verify_ref};

/// Magic tag identifying a `BZIR01` unified body record.
pub const UNIFIED_MAGIC: [u8; 8] = *b"BZIR01\0\0";

/// Current `BZIR01` format version.
pub const UNIFIED_VERSION: u32 = 1;

/// Feature/property bitflags stored in [`UnifiedBodyRoot::flags`].
pub mod unified_flags {
    pub const DROP_ELABORATED: u32 = 1 << 0;
    pub const HAS_INLINE_FOR: u32 = 1 << 1;
    pub const IS_CONST_FN: u32 = 1 << 2;
    pub const HAS_ASYNC: u32 = 1 << 3;
}

/// Kind discriminant stored in [`RefEntry::kind`].
pub mod ref_kind {
    pub const FN: u8 = 0;
    pub const METHOD: u8 = 1;
    pub const INTRINSIC: u8 = 2;
    pub const STATIC: u8 = 3;
    pub const CONST: u8 = 4;
    pub const ADT: u8 = 5;
    pub const TRAIT: u8 = 6;
    pub const OPAQUE: u8 = 7;
    pub const FOREIGN: u8 = 8;
    pub const CLOSURE_OWNER: u8 = 9;
    pub const COROUTINE_OWNER: u8 = 10;
}

/// Attribute bitflags stored in [`RefEntry::flags`].
pub mod ref_flags {
    pub const IS_EXTERN: u16 = 1 << 0;
    pub const IS_THREAD_LOCAL: u16 = 1 << 1;
    pub const HAS_CONST_VALUE: u16 = 1 << 2;
    pub const IS_TRACK_CALLER: u16 = 1 << 3;
}

/// Bitflags stored in [`SubConstEntry::flags`].
pub mod sub_const_flags {
    pub const IS_PROMOTED: u32 = 1 << 0;
}

/// Four domain-separated 64-bit hash lanes forming the 32-byte deterministic `table_id`.
const TABLE_DOMAINS: [&str; 4] = [
    "blaze-body.bzir01.table.v1.lane0",
    "blaze-body.bzir01.table.v1.lane1",
    "blaze-body.bzir01.table.v1.lane2",
    "blaze-body.bzir01.table.v1.lane3",
];

blaze_format_core::record! {
    /// Structural record schema mapping a `RecordSchema` hash to its sorted field names in
    /// `record_names[names_start..names_start + names_len]`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct RecordSchemaWords: 1 {
        pub schema: u64,
        pub names_start: u32,
        pub names_len: u32,
    }
}

blaze_format_core::record! {
    /// Closed-world reference table row: sorted strictly ascending by `join(key)`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct RefEntry: 1 {
        pub key: [u32; 4],
        pub name_start: u32,
        pub name_len: u32,
        pub arity: u32,
        pub kind: u8,
        pub _pad: u8,
        pub flags: u16,
    }
}

blaze_format_core::record! {
    /// Embedded closure descriptor pointing into `sub_bodies[body]`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct ClosureEntry: 1 {
        pub ordinal: u32,
        pub body: u32,
        pub sig_ty: u32,
        pub upvars_start: u32,
        pub upvars_len: u32,
        pub kind: u8,
        pub _pad0: u8,
        pub _pad1: u16,
    }
}

blaze_format_core::record! {
    /// Embedded coroutine / async-block descriptor pointing into `sub_bodies[body]`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct CoroutineEntry: 1 {
        pub ordinal: u32,
        pub body: u32,
        pub resume_ty: u32,
        pub yield_ty: u32,
        pub return_ty: u32,
        pub upvars_start: u32,
        pub upvars_len: u32,
        pub kind: u8,
        pub _pad0: u8,
        pub _pad1: u16,
    }
}

blaze_format_core::record! {
    /// Embedded anonymous const block or promoted constant body pointing into `sub_bodies[body]`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct SubConstEntry: 1 {
        pub expr_or_index: u32,
        pub flags: u32,
        pub body: u32,
        pub ty: u32,
    }
}

blaze_format_core::record! {
    /// Embedded local item body pointing into `sub_bodies[body]`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct LocalItemEntry: 1 {
        pub key: [u32; 4],
        pub body: u32,
        pub kind: u8,
        pub _pad0: u8,
        pub _pad1: u16,
    }
}

blaze_format_core::record! {
    /// Defining-scope hidden type binding for an `impl Trait` opaque item.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct OpaqueEntry: 1 {
        pub key: [u32; 4],
        pub hidden_ty: u32,
    }
}

blaze_format_core::record! {
    /// Template metadata row for `Value::FormatArgs { template, args }`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct FmtTemplateRow: 1 {
        pub literals_start: u32,
        pub literals_len: u32,
        pub pieces_start: u32,
        pub pieces_len: u32,
        pub flags: u32,
    }
}

blaze_format_core::record! {
    /// Polymorphic item instantiation site recorded during lowering.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct ItemSiteRow: 1 {
        pub key: [u32; 4],
        pub expr: u32,
        pub args_start: u32,
        pub args_len: u32,
    }
}

blaze_format_core::record! {
    /// Generic parameter usage summary for polymorphic codegen / specialization.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct ParamUseRow: 1 {
        pub param: u32,
        pub flags: u32,
    }
}

blaze_format_core::record! {
    /// Fixed-width SoA root of a `BZIR01` unified body record.
    #[derive(Clone, Copy)]
    pub struct UnifiedBodyRoot: 1 {
        pub magic: [u8; 8],
        pub version: u32,
        pub flags: u32,
        pub owner: [u32; 4],
        pub table_id: [u8; 32],
        pub ty_nodes: Slice<TyWords>,
        pub ty_lists: Slice<u32>,
        pub record_schemas: Slice<RecordSchemaWords>,
        pub record_names: Slice<u64>,
        pub root_body: Slice<BodyRoot>,
        pub sub_bodies: Slice<BodyRoot>,
        pub refs: Slice<RefEntry>,
        pub ref_strings: Slice<u8>,
        pub closures: Slice<ClosureEntry>,
        pub coroutines: Slice<CoroutineEntry>,
        pub sub_consts: Slice<SubConstEntry>,
        pub local_items: Slice<LocalItemEntry>,
        pub opaques: Slice<OpaqueEntry>,
        pub fmt_templates: Slice<FmtTemplateRow>,
        pub fmt_data: Slice<u8>,
        pub item_sites: Slice<ItemSiteRow>,
        pub poly_usage: Slice<ParamUseRow>,
        pub inline_for_tpl: Slice<u8>,
    }
}

impl RefEntry {
    /// Decodes the 128-bit [`ItemKey`].
    #[inline]
    pub fn item_key(self) -> ItemKey {
        ItemKey(join(self.key))
    }

    /// Encodes a [`RefEntry`] with canonical zeroed padding.
    #[inline]
    pub fn new(key: ItemKey, name_start: u32, name_len: u32, kind: u8, flags: u16, arity: u32) -> RefEntry {
        RefEntry { key: split(key.0), name_start, name_len, arity, kind, _pad: 0, flags }
    }
}

impl LocalItemEntry {
    #[inline]
    pub fn item_key(self) -> ItemKey {
        ItemKey(join(self.key))
    }
}

impl OpaqueEntry {
    #[inline]
    pub fn item_key(self) -> ItemKey {
        ItemKey(join(self.key))
    }
}

impl ItemSiteRow {
    #[inline]
    pub fn item_key(self) -> ItemKey {
        ItemKey(join(self.key))
    }
}

/// Zero-copy borrowed view over an mmap'd `BZIR01` portable type table.
///
/// Opening a `BZIR01` buffer creates `PTysView<'b>` directly over `&'b [TyWords]` and `&'b [u32]`
/// with **0 heap allocations** and **0 `Vec<PNode>` decode**.
#[derive(Clone, Copy, Debug)]
pub struct PTysView<'b> {
    nodes: &'b [TyWords],
    lists: &'b [u32],
    record_schemas: &'b [RecordSchemaWords],
    record_names: &'b [u64],
}

impl<'b> PTysView<'b> {
    /// Empty zero-copy view.
    pub const EMPTY: PTysView<'static> = PTysView {
        nodes: &[],
        lists: &[],
        record_schemas: &[],
        record_names: &[],
    };

    /// Constructs a zero-copy view from raw columns.
    #[inline]
    pub const fn new(
        nodes: &'b [TyWords],
        lists: &'b [u32],
        record_schemas: &'b [RecordSchemaWords],
        record_names: &'b [u64],
    ) -> PTysView<'b> {
        PTysView { nodes, lists, record_schemas, record_names }
    }

    /// Number of type nodes in the base table.
    #[inline]
    pub const fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether the base type table is empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Number of `u32` list entries in the base table.
    #[inline]
    pub const fn lists_len(&self) -> usize {
        self.lists.len()
    }

    /// Raw encoded node slice.
    #[inline]
    pub const fn raw_nodes(&self) -> &'b [TyWords] {
        self.nodes
    }

    /// Raw list word slice.
    #[inline]
    pub const fn raw_lists(&self) -> &'b [u32] {
        self.lists
    }

    /// Decodes node `t` on demand with zero allocation.
    #[inline]
    pub fn get(&self, t: PTy) -> Option<PNode> {
        let idx = usize::try_from(t.0).ok()?;
        let words = *self.nodes.get(idx)?;
        decode_ty(words)
    }

    /// Decodes node `t` or returns `TyError::NotInRecord(t)`.
    #[inline]
    pub fn node(&self, t: PTy) -> Result<PNode, TyError> {
        self.get(t).ok_or(TyError::NotInRecord(t))
    }

    /// Returns raw `u32` words for list `l`.
    #[inline]
    pub fn list_words(&self, l: List) -> Option<&'b [u32]> {
        let start = usize::try_from(l.start).ok()?;
        let len = usize::try_from(l.len).ok()?;
        let end = start.checked_add(len)?;
        self.lists.get(start..end)
    }

    /// Returns raw `u32` words for list `l` or `TyError::ListNotInRecord(l)`.
    #[inline]
    pub fn list(&self, l: List) -> Result<&'b [u32], TyError> {
        self.list_words(l).ok_or(TyError::ListNotInRecord(l))
    }

    /// Decodes a `ConstValue` fitting in `u64`.
    #[inline]
    pub fn value_u64(&self, t: PTy) -> Option<u64> {
        match self.get(t)? {
            PNode::ConstValue { bits, .. } => u64::try_from(bits).ok(),
            _ => None,
        }
    }

    /// Sorted field-name hashes of structural record `schema`, if present.
    pub fn record_names(&self, schema: RecordSchema) -> Option<&'b [u64]> {
        for row in self.record_schemas {
            if row.schema == schema.0 {
                let start = usize::try_from(row.names_start).ok()?;
                let len = usize::try_from(row.names_len).ok()?;
                let end = start.checked_add(len)?;
                return self.record_names.get(start..end);
            }
        }
        None
    }

    /// Field ordinal of `name` in structural record `schema`.
    pub fn record_field_index(&self, schema: RecordSchema, name: Name) -> Option<u32> {
        let names = self.record_names(schema)?;
        let pos = names.binary_search(&name.0).ok()?;
        u32::try_from(pos).ok()
    }

    /// Computes the deterministic 32-byte `table_id` directly from the zero-copy columns with
    /// zero heap allocation.
    pub fn table_id(&self) -> [u8; 32] {
        hash_ty_columns(
            self.nodes.iter().copied(),
            self.lists.iter().copied(),
            self.record_schemas,
            self.record_names,
        )
    }

    /// Resolves `t` against `body`'s overlay and this zero-copy base table.
    pub fn resolve_ty(&self, body: BodyRef<'b>, t: PTy) -> Result<PNode, TyError> {
        let types = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        let lists = u32::try_from(self.lists.len()).unwrap_or(u32::MAX);
        if body.ty_base != NONE && (types != body.ty_base || lists != body.list_base) {
            return Err(TyError::WrongRecord { types, lists, ty_base: body.ty_base, list_base: body.list_base });
        }
        match body.own_ty(t)? {
            Some(n) => Ok(n),
            None => self.node(t),
        }
    }

    /// Resolves list `l` against `body`'s overlay and this zero-copy base table, returning `&'b [u32]`.
    pub fn resolve_list(&self, body: BodyRef<'b>, l: List) -> Result<&'b [u32], TyError> {
        let types = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        let lists = u32::try_from(self.lists.len()).unwrap_or(u32::MAX);
        if body.ty_base != NONE && (types != body.ty_base || lists != body.list_base) {
            return Err(TyError::WrongRecord { types, lists, ty_base: body.ty_base, list_base: body.list_base });
        }
        match body.own_list(l)? {
            Some(s) => Ok(s),
            None => self.list(l),
        }
    }
}

/// Computes the deterministic 32-byte `table_id` over canonical type-table columns.
fn hash_ty_columns(
    nodes: impl Iterator<Item = TyWords>,
    lists: impl Iterator<Item = u32>,
    record_schemas: &[RecordSchemaWords],
    record_names: &[u64],
) -> [u8; 32] {
    let mut hashers = [
        StableHasher::new(TABLE_DOMAINS[0]),
        StableHasher::new(TABLE_DOMAINS[1]),
        StableHasher::new(TABLE_DOMAINS[2]),
        StableHasher::new(TABLE_DOMAINS[3]),
    ];
    let mut n_nodes = 0u64;
    for w in nodes {
        for h in &mut hashers {
            h.u32(w.tag);
            for word in w.w {
                h.u32(word);
            }
        }
        n_nodes += 1;
    }
    for h in &mut hashers {
        h.u64(n_nodes);
    }
    let mut n_lists = 0u64;
    for entry in lists {
        for h in &mut hashers {
            h.u32(entry);
        }
        n_lists += 1;
    }
    let n_schemas = u64::try_from(record_schemas.len()).unwrap_or(u64::MAX);
    let n_names = u64::try_from(record_names.len()).unwrap_or(u64::MAX);
    let mut out = [0u8; 32];
    for (lane, mut h) in hashers.into_iter().enumerate() {
        h.u64(n_lists);
        h.u64(n_schemas);
        for rs in record_schemas {
            h.u64(rs.schema);
            h.u32(rs.names_start);
            h.u32(rs.names_len);
        }
        h.u64(n_names);
        for &nm in record_names {
            h.u64(nm);
        }
        let digest = h.finish().to_le_bytes();
        let off = lane * 8;
        if let Some(dst) = out.get_mut(off..off + 8) {
            dst.copy_from_slice(&digest);
        }
    }
    out
}

/// Computes the canonical 32-byte `table_id` of a borrowed `PTys<'_>` table (matches
/// [`PTysView::table_id`] bit-for-bit).
pub fn table_id_of_ptys(
    tys: PTys<'_>,
    record_schemas: &[RecordSchemaWords],
    record_names: &[u64],
) -> [u8; 32] {
    hash_ty_columns(
        tys.nodes().map(|n| encode_ty(*n)),
        tys.lists().map(|t| t.0),
        record_schemas,
        record_names,
    )
}

/// A column of [`UnifiedBodyRoot`], named in [`UnifiedError::TooFar`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnifiedColumn {
    TyNodes,
    TyLists,
    RecordSchemas,
    RecordNames,
    RootBody,
    SubBodies,
    Refs,
    RefStrings,
    Closures,
    Coroutines,
    SubConsts,
    LocalItems,
    Opaques,
    FmtTemplates,
    FmtData,
    ItemSites,
    PolyUsage,
    InlineForTpl,
}

/// Why a `BZIR01` record could not be encoded or opened.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum UnifiedError {
    /// Blaze-format layout verification failed.
    Format(FormatError),
    /// Header magic is not `BZIR01\0\0`.
    BadMagic { found: [u8; 8] },
    /// Version mismatch.
    Version { found: u32, want: u32 },
    /// `root_body` slice did not contain exactly one `BodyRoot`.
    RootBodyCount { found: u32 },
    /// A type node failed canonical encode/decode.
    BadTyNode { row: u32 },
    /// A type node references a child >= its own index (non-DAG / out of range).
    BadTyChild { row: u32, child: PTy },
    /// A type node references a list outside `ty_lists`.
    BadTyList { row: u32, list: List },
    /// A `ty_lists` entry is out of range of `ty_nodes`.
    BadTyListEntry { entry: u32, ty: PTy },
    /// A `record_schemas` row points outside `record_names`.
    BadRecordSchema { row: u32 },
    /// `table_id` in the header disagrees with the embedded type table.
    TableMismatch { expected: [u8; 32], found: [u8; 32] },
    /// `refs` is not strictly sorted ascending by `ItemKey`.
    UnsortedRefs { row: u32 },
    /// `refs` contains duplicate `ItemKey`.
    DuplicateRef { key: ItemKey },
    /// A `RefEntry` has non-zero padding or invalid UTF-8 / out-of-range name slice.
    BadRefEntry { row: u32 },
    /// Closed-world violation: a body references an `ItemKey` absent from `refs`.
    MissingRef { key: ItemKey },
    /// A body overlay base disagrees with the embedded type table counts.
    BaseMismatch { sub_body: Option<u32>, lists: bool, base: u32, count: u32 },
    /// A sub-body index in `closures`/`coroutines`/`sub_consts`/`local_items` is out of range.
    BadSubBodyIndex { index: u32, count: u32 },
    /// A `FmtTemplateRow` points outside `fmt_data`.
    BadFmtTemplate { row: u32 },
    /// A body failed `blaze_body::record::body_of`.
    OpenBody { sub_body: Option<u32>, err: OpenError },
    /// A body failed `verify_ref`.
    VerifyBody { sub_body: Option<u32>, err: VerifyError },
    /// A body failed to encode.
    EncodeBody(EncodeError),
    /// A root slice exceeded `i32` offset reach.
    TooFar { column: UnifiedColumn, unfit: Unfit },
}

impl From<FormatError> for UnifiedError {
    fn from(e: FormatError) -> UnifiedError {
        UnifiedError::Format(e)
    }
}

/// Proof token that a store segment's `BZIR01` records were verified once at boot/fetch
/// (rule 74). Only [`VerifiedSegment::verify_buffer`] or [`VerifiedSegment::from_verified`] can
/// construct one.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedSegment {
    _private: (),
}

impl VerifiedSegment {
    /// Verifies `bytes` via [`open`] once and returns a [`VerifiedSegment`] proof.
    pub fn verify_buffer(bytes: &[u8]) -> Result<VerifiedSegment, UnifiedError> {
        let _ = open(bytes)?;
        Ok(VerifiedSegment { _private: () })
    }

    /// Extracts a [`VerifiedSegment`] proof from an already-verified [`VerifiedUnified`].
    #[inline]
    pub fn from_verified(_verified: VerifiedUnified<'_>) -> VerifiedSegment {
        VerifiedSegment { _private: () }
    }
}

/// Proof-carrying zero-copy handle to a verified `BZIR01` unified body record.
///
/// Constructed ONLY by [`open`] (full verification) or [`open_verified_segment`] (O(1) header
/// open with a [`VerifiedSegment`] proof). Every reader is zero-allocation and infallible for
/// verified indices.
#[derive(Clone, Copy)]
pub struct VerifiedUnified<'b> {
    buffer: &'b [u8],
    root: &'b UnifiedBodyRoot,
    tys: PTysView<'b>,
    root_body: Verified<'b>,
    sub_bodies: &'b [BodyRoot],
    refs: &'b [RefEntry],
    ref_strings: &'b [u8],
    closures: &'b [ClosureEntry],
    coroutines: &'b [CoroutineEntry],
    sub_consts: &'b [SubConstEntry],
    local_items: &'b [LocalItemEntry],
    opaques: &'b [OpaqueEntry],
    fmt_templates: &'b [FmtTemplateRow],
    fmt_data: &'b [u8],
    item_sites: &'b [ItemSiteRow],
    poly_usage: &'b [ParamUseRow],
    inline_for_tpl: &'b [u8],
}

impl<'b> VerifiedUnified<'b> {
    /// Owner item key of this unified record.
    #[inline]
    pub fn owner(&self) -> ItemKey {
        ItemKey(join(self.root.owner))
    }

    /// Feature/property bitflags ([`unified_flags`]).
    #[inline]
    pub fn flags(&self) -> u32 {
        self.root.flags
    }

    /// 32-byte deterministic `table_id` verified against [`Self::tys`].
    #[inline]
    pub fn table_id(&self) -> [u8; 32] {
        self.root.table_id
    }

    /// Zero-copy view of the embedded portable type table (0 allocations).
    #[inline]
    pub fn tys(&self) -> PTysView<'b> {
        self.tys
    }

    /// The verified root body.
    #[inline]
    pub fn root_body(&self) -> Verified<'b> {
        self.root_body
    }

    /// Number of embedded sub-bodies (`closures`, `coroutines`, `sub_consts`, `local_items`).
    #[inline]
    pub fn sub_body_count(&self) -> u32 {
        u32::try_from(self.sub_bodies.len()).unwrap_or(u32::MAX)
    }

    /// Opens embedded sub-body `index` in place as [`Verified<'b>`] (already verified at open).
    pub fn sub_body(&self, index: u32) -> Option<Verified<'b>> {
        let idx = usize::try_from(index).ok()?;
        let r = self.sub_bodies.get(idx)?;
        let body = body_of(r, self.buffer).ok()?;
        Some(verified_from_segment(body))
    }

    /// Resolves type handle `t` in `body` (root or sub-body) against the zero-copy base table +
    /// `body`'s overlay.
    #[inline]
    pub fn ty(&self, body: BodyRef<'b>, t: PTy) -> Result<PNode, TyError> {
        self.tys.resolve_ty(body, t)
    }

    /// Resolves type list `l` in `body` against the zero-copy base table + `body`'s overlay.
    #[inline]
    pub fn ty_list(&self, body: BodyRef<'b>, l: List) -> Result<&'b [u32], TyError> {
        self.tys.resolve_list(body, l)
    }

    /// Sorted closed-world reference table.
    #[inline]
    pub fn refs(&self) -> &'b [RefEntry] {
        self.refs
    }

    /// O(log R) lookup of `key` in the sorted closed-world reference table.
    #[inline]
    pub fn lookup_ref(&self, key: ItemKey) -> Option<&'b RefEntry> {
        let idx = self.refs.binary_search_by_key(&key.0, |r| join(r.key)).ok()?;
        self.refs.get(idx)
    }

    /// UTF-8 symbol/item name of `entry`.
    pub fn ref_name(&self, entry: &RefEntry) -> Option<&'b str> {
        let start = usize::try_from(entry.name_start).ok()?;
        let len = usize::try_from(entry.name_len).ok()?;
        let end = start.checked_add(len)?;
        let bytes = self.ref_strings.get(start..end)?;
        core::str::from_utf8(bytes).ok()
    }

    #[inline]
    pub fn closures(&self) -> &'b [ClosureEntry] {
        self.closures
    }

    #[inline]
    pub fn coroutines(&self) -> &'b [CoroutineEntry] {
        self.coroutines
    }

    #[inline]
    pub fn sub_consts(&self) -> &'b [SubConstEntry] {
        self.sub_consts
    }

    #[inline]
    pub fn local_items(&self) -> &'b [LocalItemEntry] {
        self.local_items
    }

    #[inline]
    pub fn opaques(&self) -> &'b [OpaqueEntry] {
        self.opaques
    }

    #[inline]
    pub fn fmt_templates(&self) -> &'b [FmtTemplateRow] {
        self.fmt_templates
    }

    #[inline]
    pub fn fmt_data(&self) -> &'b [u8] {
        self.fmt_data
    }

    #[inline]
    pub fn item_sites(&self) -> &'b [ItemSiteRow] {
        self.item_sites
    }

    #[inline]
    pub fn poly_usage(&self) -> &'b [ParamUseRow] {
        self.poly_usage
    }

    #[inline]
    pub fn inline_for_tpl(&self) -> &'b [u8] {
        self.inline_for_tpl
    }
}

/// Checks that every `ItemKey` referenced by `body`'s callees and constants exists in `refs`.
fn check_closed_world_refs(body: BodyRef<'_>, refs: &[RefEntry]) -> Result<(), UnifiedError> {
    let has = |key: ItemKey| refs.binary_search_by_key(&key.0, |r| join(r.key)).is_ok();
    for i in 0..body.callees() {
        let callee = body.callee(CalleeId(i)).map_err(|e| UnifiedError::VerifyBody {
            sub_body: None,
            err: VerifyError::BadRow(e),
        })?;
        match callee {
            Callee::FnItem { key, .. } | Callee::Method { key, .. } | Callee::Intrinsic { key, .. } => {
                if !has(key) {
                    return Err(UnifiedError::MissingRef { key });
                }
            }
            Callee::Value(_) => {}
        }
    }
    for i in 0..body.consts() {
        let decl = body.konst(Const(i)).map_err(|e| UnifiedError::VerifyBody {
            sub_body: None,
            err: VerifyError::BadRow(e),
        })?;
        match decl.kind {
            ConstKind::Item { key, .. } | ConstKind::FnItem { key, .. } | ConstKind::StaticAddr(key) => {
                if !has(key) {
                    return Err(UnifiedError::MissingRef { key });
                }
            }
            ConstKind::Scalar { .. }
            | ConstKind::Bytes { .. }
            | ConstKind::CStr { .. }
            | ConstKind::Promoted(_)
            | ConstKind::Anon(_)
            | ConstKind::Param(_) => {}
        }
    }
    Ok(())
}

/// Verifies a single body's overlay bases against `(types, lists)`, runs `verify_ref`, and checks
/// closed-world references against `refs`.
fn verify_embedded_body<'b>(
    body_root: &'b BodyRoot,
    bytes: &'b [u8],
    types: u32,
    lists: u32,
    refs: &[RefEntry],
    sub_body: Option<u32>,
) -> Result<Verified<'b>, UnifiedError> {
    let body = body_of(body_root, bytes).map_err(|err| UnifiedError::OpenBody { sub_body, err })?;
    if body.ty_base != NONE && body.ty_base != types {
        return Err(UnifiedError::BaseMismatch { sub_body, lists: false, base: body.ty_base, count: types });
    }
    if body.list_base != NONE && body.list_base != lists {
        return Err(UnifiedError::BaseMismatch { sub_body, lists: true, base: body.list_base, count: lists });
    }
    let verified = verify_ref(body).map_err(|err| UnifiedError::VerifyBody { sub_body, err })?;
    check_closed_world_refs(body, refs)?;
    Ok(verified)
}

/// Opens and fully verifies a `BZIR01` buffer in place with **0 heap allocations**.
///
/// Verifies:
/// 1. Blaze-format header, schema, alignment, and slice bounds.
/// 2. `UNIFIED_MAGIC` and `UNIFIED_VERSION`.
/// 3. Every `ty_nodes` row decodes canonically and forms an acyclic DAG whose lists lie in `ty_lists`.
/// 4. `table_id` matches the embedded type table bit-for-bit.
/// 5. `refs` is strictly sorted ascending by `ItemKey`, zero-padded, and every name is valid UTF-8.
/// 6. `root_body` and every embedded `sub_body` passes `verify_ref`, matches overlay bases, and
///    satisfies closed-world `RefEntry` resolution.
pub fn open(bytes: &[u8]) -> Result<VerifiedUnified<'_>, UnifiedError> {
    let root = open_as::<UnifiedBodyRoot>(bytes, <UnifiedBodyRoot as Record>::SCHEMA)?;
    if root.magic != UNIFIED_MAGIC {
        return Err(UnifiedError::BadMagic { found: root.magic });
    }
    if root.version != UNIFIED_VERSION {
        return Err(UnifiedError::Version { found: root.version, want: UNIFIED_VERSION });
    }
    let ty_nodes = root.ty_nodes.follow(bytes)?;
    let ty_lists = root.ty_lists.follow(bytes)?;
    let record_schemas = root.record_schemas.follow(bytes)?;
    let record_names = root.record_names.follow(bytes)?;
    let root_bodies = root.root_body.follow(bytes)?;
    let sub_bodies = root.sub_bodies.follow(bytes)?;
    let refs = root.refs.follow(bytes)?;
    let ref_strings = root.ref_strings.follow(bytes)?;
    let closures = root.closures.follow(bytes)?;
    let coroutines = root.coroutines.follow(bytes)?;
    let sub_consts = root.sub_consts.follow(bytes)?;
    let local_items = root.local_items.follow(bytes)?;
    let opaques = root.opaques.follow(bytes)?;
    let fmt_templates = root.fmt_templates.follow(bytes)?;
    let fmt_data = root.fmt_data.follow(bytes)?;
    let item_sites = root.item_sites.follow(bytes)?;
    let poly_usage = root.poly_usage.follow(bytes)?;
    let inline_for_tpl = root.inline_for_tpl.follow(bytes)?;

    let [root_body_raw] = root_bodies else {
        return Err(UnifiedError::RootBodyCount {
            found: u32::try_from(root_bodies.len()).unwrap_or(u32::MAX),
        });
    };

    // Verify type table DAG & list bounds (zero heap allocation).
    let n_tys = u32::try_from(ty_nodes.len()).unwrap_or(u32::MAX);
    let n_lists = u32::try_from(ty_lists.len()).unwrap_or(u32::MAX);
    for (idx, &t) in ty_lists.iter().enumerate() {
        if t >= n_tys {
            return Err(UnifiedError::BadTyListEntry {
                entry: u32::try_from(idx).unwrap_or(u32::MAX),
                ty: PTy(t),
            });
        }
    }
    for (idx, &w) in ty_nodes.iter().enumerate() {
        let row = u32::try_from(idx).unwrap_or(u32::MAX);
        let Some(node) = decode_ty(w) else {
            return Err(UnifiedError::BadTyNode { row });
        };
        let bad: Cell<Option<UnifiedError>> = Cell::new(None);
        fn record_bad(bad: &Cell<Option<UnifiedError>>, e: UnifiedError) {
            if let Some(prev) = bad.replace(Some(e)) {
                bad.set(Some(prev));
            }
        }
        ty_children(
            node,
            |child| {
                if child.0 >= row {
                    record_bad(&bad, UnifiedError::BadTyChild { row, child });
                }
            },
            |list| {
                let end = u64::from(list.start) + u64::from(list.len);
                if end > u64::from(n_lists) {
                    record_bad(&bad, UnifiedError::BadTyList { row, list });
                } else if let (Ok(s), Ok(e)) = (usize::try_from(list.start), usize::try_from(end))
                    && let Some(slice) = ty_lists.get(s..e)
                {
                    if let Some(&child) = slice.iter().find(|&&c| c >= row) {
                        record_bad(&bad, UnifiedError::BadTyChild { row, child: PTy(child) });
                    }
                }
            },
        );
        if let Some(e) = bad.into_inner() {
            return Err(e);
        }
    }
    let n_record_names = u64::try_from(record_names.len()).unwrap_or(u64::MAX);
    for (idx, rs) in record_schemas.iter().enumerate() {
        let end = u64::from(rs.names_start) + u64::from(rs.names_len);
        if end > n_record_names {
            return Err(UnifiedError::BadRecordSchema { row: u32::try_from(idx).unwrap_or(u32::MAX) });
        }
    }

    let tys = PTysView::new(ty_nodes, ty_lists, record_schemas, record_names);
    let computed_id = tys.table_id();
    if computed_id != root.table_id {
        return Err(UnifiedError::TableMismatch { expected: root.table_id, found: computed_id });
    }

    // Verify sorted unique refs + UTF-8 names.
    let n_ref_strings = u64::try_from(ref_strings.len()).unwrap_or(u64::MAX);
    let mut prev_key: Option<u128> = None;
    for (idx, entry) in refs.iter().enumerate() {
        let row = u32::try_from(idx).unwrap_or(u32::MAX);
        let k = join(entry.key);
        if let Some(prev) = prev_key {
            if k == prev {
                return Err(UnifiedError::DuplicateRef { key: ItemKey(k) });
            }
            if k < prev {
                return Err(UnifiedError::UnsortedRefs { row });
            }
        }
        prev_key = Some(k);
        if entry._pad != 0 {
            return Err(UnifiedError::BadRefEntry { row });
        }
        let end = u64::from(entry.name_start) + u64::from(entry.name_len);
        if end > n_ref_strings {
            return Err(UnifiedError::BadRefEntry { row });
        }
        let (Ok(s), Ok(e)) = (usize::try_from(entry.name_start), usize::try_from(end)) else {
            return Err(UnifiedError::BadRefEntry { row });
        };
        let name_slice = ref_strings
            .get(s..e)
            .ok_or(UnifiedError::BadRefEntry { row })?;
        if core::str::from_utf8(name_slice).is_err() {
            return Err(UnifiedError::BadRefEntry { row });
        }
    }

    // Verify format templates bounds.
    let n_fmt_data = u64::try_from(fmt_data.len()).unwrap_or(u64::MAX);
    for (idx, tpl) in fmt_templates.iter().enumerate() {
        let row = u32::try_from(idx).unwrap_or(u32::MAX);
        let l_end = u64::from(tpl.literals_start) + u64::from(tpl.literals_len);
        let p_end = u64::from(tpl.pieces_start) + u64::from(tpl.pieces_len);
        if l_end > n_fmt_data || p_end > n_fmt_data {
            return Err(UnifiedError::BadFmtTemplate { row });
        }
    }

    // Verify sub-body index references.
    let n_sub = u32::try_from(sub_bodies.len()).unwrap_or(u32::MAX);
    for c in closures {
        if c.body >= n_sub {
            return Err(UnifiedError::BadSubBodyIndex { index: c.body, count: n_sub });
        }
    }
    for c in coroutines {
        if c.body >= n_sub {
            return Err(UnifiedError::BadSubBodyIndex { index: c.body, count: n_sub });
        }
    }
    for c in sub_consts {
        if c.body >= n_sub {
            return Err(UnifiedError::BadSubBodyIndex { index: c.body, count: n_sub });
        }
    }
    for li in local_items {
        if li.body >= n_sub {
            return Err(UnifiedError::BadSubBodyIndex { index: li.body, count: n_sub });
        }
    }

    // Verify root body and every embedded sub-body.
    let root_body = verify_embedded_body(root_body_raw, bytes, n_tys, n_lists, refs, None)?;
    for (idx, sb) in sub_bodies.iter().enumerate() {
        let sub_id = u32::try_from(idx).unwrap_or(u32::MAX);
        let _ = verify_embedded_body(sb, bytes, n_tys, n_lists, refs, Some(sub_id))?;
    }

    Ok(VerifiedUnified {
        buffer: bytes,
        root,
        tys,
        root_body,
        sub_bodies,
        refs,
        ref_strings,
        closures,
        coroutines,
        sub_consts,
        local_items,
        opaques,
        fmt_templates,
        fmt_data,
        item_sites,
        poly_usage,
        inline_for_tpl,
    })
}

/// Opens a `BZIR01` buffer from a pre-verified store segment in **O(1)** header work
/// (zero row walks, zero `table_id` re-hash, zero heap allocations).
///
/// The caller supplies a [`VerifiedSegment`] proof proving the segment was verified once at
/// boot/fetch (rule 74).
pub fn open_verified_segment<'b>(
    bytes: &'b [u8],
    _proof: VerifiedSegment,
) -> Result<VerifiedUnified<'b>, UnifiedError> {
    let root = open_as::<UnifiedBodyRoot>(bytes, <UnifiedBodyRoot as Record>::SCHEMA)?;
    if root.magic != UNIFIED_MAGIC {
        return Err(UnifiedError::BadMagic { found: root.magic });
    }
    if root.version != UNIFIED_VERSION {
        return Err(UnifiedError::Version { found: root.version, want: UNIFIED_VERSION });
    }
    let ty_nodes = root.ty_nodes.follow(bytes)?;
    let ty_lists = root.ty_lists.follow(bytes)?;
    let record_schemas = root.record_schemas.follow(bytes)?;
    let record_names = root.record_names.follow(bytes)?;
    let root_bodies = root.root_body.follow(bytes)?;
    let [root_body_raw] = root_bodies else {
        return Err(UnifiedError::RootBodyCount {
            found: u32::try_from(root_bodies.len()).unwrap_or(u32::MAX),
        });
    };
    let root_body = verified_from_segment(
        body_of(root_body_raw, bytes).map_err(|err| UnifiedError::OpenBody { sub_body: None, err })?,
    );
    Ok(VerifiedUnified {
        buffer: bytes,
        root,
        tys: PTysView::new(ty_nodes, ty_lists, record_schemas, record_names),
        root_body,
        sub_bodies: root.sub_bodies.follow(bytes)?,
        refs: root.refs.follow(bytes)?,
        ref_strings: root.ref_strings.follow(bytes)?,
        closures: root.closures.follow(bytes)?,
        coroutines: root.coroutines.follow(bytes)?,
        sub_consts: root.sub_consts.follow(bytes)?,
        local_items: root.local_items.follow(bytes)?,
        opaques: root.opaques.follow(bytes)?,
        fmt_templates: root.fmt_templates.follow(bytes)?,
        fmt_data: root.fmt_data.follow(bytes)?,
        item_sites: root.item_sites.follow(bytes)?,
        poly_usage: root.poly_usage.follow(bytes)?,
        inline_for_tpl: root.inline_for_tpl.follow(bytes)?,
    })
}

/// Input bundle for [`encode`]: writes one deterministic `BZIR01` record into `alloc`.
pub struct UnifiedInput<'a> {
    pub owner: ItemKey,
    pub flags: u32,
    pub tys: PTys<'a>,
    pub record_schemas: &'a [RecordSchemaWords],
    pub record_names: &'a [u64],
    pub root_body: BodyRef<'a>,
    pub sub_bodies: &'a [BodyRef<'a>],
    pub refs: &'a [RefEntry],
    pub ref_strings: &'a [u8],
    pub closures: &'a [ClosureEntry],
    pub coroutines: &'a [CoroutineEntry],
    pub sub_consts: &'a [SubConstEntry],
    pub local_items: &'a [LocalItemEntry],
    pub opaques: &'a [OpaqueEntry],
    pub fmt_templates: &'a [FmtTemplateRow],
    pub fmt_data: &'a [u8],
    pub item_sites: &'a [ItemSiteRow],
    pub poly_usage: &'a [ParamUseRow],
    pub inline_for_tpl: &'a [u8],
}

fn reach<T>(p: Placed, at: u64, offset: usize, column: UnifiedColumn) -> Result<Slice<T>, UnifiedError> {
    let off = u64::try_from(offset).unwrap_or(u64::MAX);
    p.slice_as::<T, i32>(at + off).map_err(|unfit| UnifiedError::TooFar { column, unfit })
}

/// Encodes `input` into one canonical, deterministic `BZIR01` byte buffer in `alloc`.
///
/// Validates type-node canonicality, sortedness of `refs`, and computes the exact `table_id`
/// before writing. Equal inputs produce bit-for-bit identical bytes (rule 25).
pub fn encode<A: Allocator + Copy>(input: &UnifiedInput<'_>, alloc: A) -> Result<Vec<u8, A>, UnifiedError> {
    for (row, n) in input.tys.nodes().enumerate() {
        if decode_ty(encode_ty(*n)) != Some(*n) {
            return Err(UnifiedError::BadTyNode { row: u32::try_from(row).unwrap_or(u32::MAX) });
        }
    }
    let mut prev_key: Option<u128> = None;
    for (idx, r) in input.refs.iter().enumerate() {
        let k = join(r.key);
        if let Some(prev) = prev_key {
            if k == prev {
                return Err(UnifiedError::DuplicateRef { key: ItemKey(k) });
            }
            if k < prev {
                return Err(UnifiedError::UnsortedRefs { row: u32::try_from(idx).unwrap_or(u32::MAX) });
            }
        }
        prev_key = Some(k);
    }
    let table_id = table_id_of_ptys(input.tys, input.record_schemas, input.record_names);
    let mut out = Writer::new(WriterOpts {
        schema: <UnifiedBodyRoot as Record>::SCHEMA,
        alloc: Own(alloc),
        capacity: None,
    });
    let ty_nodes = Placed::push_each(&mut out, input.tys.len(), input.tys.nodes().map(|n| encode_ty(*n)));
    let ty_lists = Placed::push_each(&mut out, input.tys.lists_len(), input.tys.lists().map(|t| t.0));
    let record_schemas = Placed::push(&mut out, input.record_schemas);
    let record_names = Placed::push(&mut out, input.record_names);
    let root_at = write_root(&mut out, &input.root_body).map_err(UnifiedError::EncodeBody)?;
    let root_body_col = Placed { at: root_at, len: 1 };

    // Write each sub-body's tables first, then a contiguous slice of `BodyRoot` headers.
    let erased = Erased::new(&alloc);
    let cap_alloc = erased.handle();
    let sub_bodies_col = with alloc = cap_alloc {
        write_sub_bodies(&mut out, input.sub_bodies)
    }?;

    let refs = Placed::push(&mut out, input.refs);
    let ref_strings = Placed::push(&mut out, input.ref_strings);
    let closures = Placed::push(&mut out, input.closures);
    let coroutines = Placed::push(&mut out, input.coroutines);
    let sub_consts = Placed::push(&mut out, input.sub_consts);
    let local_items = Placed::push(&mut out, input.local_items);
    let opaques = Placed::push(&mut out, input.opaques);
    let fmt_templates = Placed::push(&mut out, input.fmt_templates);
    let fmt_data = Placed::push(&mut out, input.fmt_data);
    let item_sites = Placed::push(&mut out, input.item_sites);
    let poly_usage = Placed::push(&mut out, input.poly_usage);
    let inline_for_tpl = Placed::push(&mut out, input.inline_for_tpl);

    let at = out.next::<UnifiedBodyRoot>();
    let root = UnifiedBodyRoot {
        magic: UNIFIED_MAGIC,
        version: UNIFIED_VERSION,
        flags: input.flags,
        owner: split(input.owner.0),
        table_id,
        ty_nodes: reach(ty_nodes, at, offset_of!(UnifiedBodyRoot, ty_nodes), UnifiedColumn::TyNodes)?,
        ty_lists: reach(ty_lists, at, offset_of!(UnifiedBodyRoot, ty_lists), UnifiedColumn::TyLists)?,
        record_schemas: reach(record_schemas, at, offset_of!(UnifiedBodyRoot, record_schemas), UnifiedColumn::RecordSchemas)?,
        record_names: reach(record_names, at, offset_of!(UnifiedBodyRoot, record_names), UnifiedColumn::RecordNames)?,
        root_body: reach(root_body_col, at, offset_of!(UnifiedBodyRoot, root_body), UnifiedColumn::RootBody)?,
        sub_bodies: reach(sub_bodies_col, at, offset_of!(UnifiedBodyRoot, sub_bodies), UnifiedColumn::SubBodies)?,
        refs: reach(refs, at, offset_of!(UnifiedBodyRoot, refs), UnifiedColumn::Refs)?,
        ref_strings: reach(ref_strings, at, offset_of!(UnifiedBodyRoot, ref_strings), UnifiedColumn::RefStrings)?,
        closures: reach(closures, at, offset_of!(UnifiedBodyRoot, closures), UnifiedColumn::Closures)?,
        coroutines: reach(coroutines, at, offset_of!(UnifiedBodyRoot, coroutines), UnifiedColumn::Coroutines)?,
        sub_consts: reach(sub_consts, at, offset_of!(UnifiedBodyRoot, sub_consts), UnifiedColumn::SubConsts)?,
        local_items: reach(local_items, at, offset_of!(UnifiedBodyRoot, local_items), UnifiedColumn::LocalItems)?,
        opaques: reach(opaques, at, offset_of!(UnifiedBodyRoot, opaques), UnifiedColumn::Opaques)?,
        fmt_templates: reach(fmt_templates, at, offset_of!(UnifiedBodyRoot, fmt_templates), UnifiedColumn::FmtTemplates)?,
        fmt_data: reach(fmt_data, at, offset_of!(UnifiedBodyRoot, fmt_data), UnifiedColumn::FmtData)?,
        item_sites: reach(item_sites, at, offset_of!(UnifiedBodyRoot, item_sites), UnifiedColumn::ItemSites)?,
        poly_usage: reach(poly_usage, at, offset_of!(UnifiedBodyRoot, poly_usage), UnifiedColumn::PolyUsage)?,
        inline_for_tpl: reach(inline_for_tpl, at, offset_of!(UnifiedBodyRoot, inline_for_tpl), UnifiedColumn::InlineForTpl)?,
    };
    let written = out.push(&root);
    debug_assert_eq!(written, at);
    Ok(out.finish(at))
}

/// Re-encodes an already-opened [`VerifiedUnified`] into a fresh buffer (rule 26: byte-identical
/// to the original canonical encoding).
pub fn encode_verified<A: Allocator + Copy>(
    v: VerifiedUnified<'_>,
    alloc: A,
) -> Result<Vec<u8, A>, UnifiedError> {
    let erased = Erased::new(&alloc);
    let cap_alloc = erased.handle();
    let backing = alloc;
    with alloc = cap_alloc {
        encode_verified_in(v, backing)
    }
}

fn encode_verified_in<A: Allocator + Copy>(
    v: VerifiedUnified<'_>,
    backing: A,
) -> Result<Vec<u8, A>, UnifiedError> using alloc: Alloc<'_> {
    let mut sub_refs = guard(CapVec::with_capacity(v.sub_bodies.len()), alloc);
    for (idx, sb) in v.sub_bodies.iter().enumerate() {
        let sub_id = u32::try_from(idx).unwrap_or(u32::MAX);
        sub_refs.0.push(body_of(sb, v.buffer).map_err(|err| UnifiedError::OpenBody { sub_body: Some(sub_id), err })?);
    }
    let mut out = Writer::new(WriterOpts {
        schema: <UnifiedBodyRoot as Record>::SCHEMA,
        alloc: Own(backing),
        capacity: None,
    });
    let ty_nodes = Placed::push(&mut out, v.tys.nodes);
    let ty_lists = Placed::push(&mut out, v.tys.lists);
    let record_schemas = Placed::push(&mut out, v.tys.record_schemas);
    let record_names = Placed::push(&mut out, v.tys.record_names);
    let root_at = write_root(&mut out, &v.root_body.body()).map_err(UnifiedError::EncodeBody)?;
    let root_body_col = Placed { at: root_at, len: 1 };
    let sub_bodies_col = write_sub_bodies(&mut out, &sub_refs.0)?;
    let refs = Placed::push(&mut out, v.refs);
    let ref_strings = Placed::push(&mut out, v.ref_strings);
    let closures = Placed::push(&mut out, v.closures);
    let coroutines = Placed::push(&mut out, v.coroutines);
    let sub_consts = Placed::push(&mut out, v.sub_consts);
    let local_items = Placed::push(&mut out, v.local_items);
    let opaques = Placed::push(&mut out, v.opaques);
    let fmt_templates = Placed::push(&mut out, v.fmt_templates);
    let fmt_data = Placed::push(&mut out, v.fmt_data);
    let item_sites = Placed::push(&mut out, v.item_sites);
    let poly_usage = Placed::push(&mut out, v.poly_usage);
    let inline_for_tpl = Placed::push(&mut out, v.inline_for_tpl);

    let at = out.next::<UnifiedBodyRoot>();
    let root = UnifiedBodyRoot {
        magic: UNIFIED_MAGIC,
        version: UNIFIED_VERSION,
        flags: v.root.flags,
        owner: v.root.owner,
        table_id: v.root.table_id,
        ty_nodes: reach(ty_nodes, at, offset_of!(UnifiedBodyRoot, ty_nodes), UnifiedColumn::TyNodes)?,
        ty_lists: reach(ty_lists, at, offset_of!(UnifiedBodyRoot, ty_lists), UnifiedColumn::TyLists)?,
        record_schemas: reach(record_schemas, at, offset_of!(UnifiedBodyRoot, record_schemas), UnifiedColumn::RecordSchemas)?,
        record_names: reach(record_names, at, offset_of!(UnifiedBodyRoot, record_names), UnifiedColumn::RecordNames)?,
        root_body: reach(root_body_col, at, offset_of!(UnifiedBodyRoot, root_body), UnifiedColumn::RootBody)?,
        sub_bodies: reach(sub_bodies_col, at, offset_of!(UnifiedBodyRoot, sub_bodies), UnifiedColumn::SubBodies)?,
        refs: reach(refs, at, offset_of!(UnifiedBodyRoot, refs), UnifiedColumn::Refs)?,
        ref_strings: reach(ref_strings, at, offset_of!(UnifiedBodyRoot, ref_strings), UnifiedColumn::RefStrings)?,
        closures: reach(closures, at, offset_of!(UnifiedBodyRoot, closures), UnifiedColumn::Closures)?,
        coroutines: reach(coroutines, at, offset_of!(UnifiedBodyRoot, coroutines), UnifiedColumn::Coroutines)?,
        sub_consts: reach(sub_consts, at, offset_of!(UnifiedBodyRoot, sub_consts), UnifiedColumn::SubConsts)?,
        local_items: reach(local_items, at, offset_of!(UnifiedBodyRoot, local_items), UnifiedColumn::LocalItems)?,
        opaques: reach(opaques, at, offset_of!(UnifiedBodyRoot, opaques), UnifiedColumn::Opaques)?,
        fmt_templates: reach(fmt_templates, at, offset_of!(UnifiedBodyRoot, fmt_templates), UnifiedColumn::FmtTemplates)?,
        fmt_data: reach(fmt_data, at, offset_of!(UnifiedBodyRoot, fmt_data), UnifiedColumn::FmtData)?,
        item_sites: reach(item_sites, at, offset_of!(UnifiedBodyRoot, item_sites), UnifiedColumn::ItemSites)?,
        poly_usage: reach(poly_usage, at, offset_of!(UnifiedBodyRoot, poly_usage), UnifiedColumn::PolyUsage)?,
        inline_for_tpl: reach(inline_for_tpl, at, offset_of!(UnifiedBodyRoot, inline_for_tpl), UnifiedColumn::InlineForTpl)?,
    };
    let written = out.push(&root);
    debug_assert_eq!(written, at);
    Ok(out.finish(at))
}

/// Writes `sub_bodies` tables and then one contiguous `Slice<BodyRoot>` array in `out`.
fn write_sub_bodies<A: Allocator>(
    out: &mut Writer<Own<A>>,
    bodies: &[BodyRef<'_>],
) -> Result<Placed, UnifiedError> using alloc: Alloc<'_> {
    if bodies.is_empty() {
        return Ok(Placed { at: 0, len: 0 });
    }
    struct PlacedBody {
        ty_base: u32,
        list_base: u32,
        locals: Placed,
        local_places: Placed,
        places: Placed,
        consts: Placed,
        data: Placed,
        callees: Placed,
        stmts: Placed,
        spans: Placed,
        stmt_block: Placed,
        blocks: Placed,
        operands: Placed,
        cases: Placed,
        loans: Placed,
        subsets: Placed,
        placeholder: Placed,
        local_origins: Placed,
        known: Placed,
        tys: Placed,
        ty_lists: Placed,
        asms: Placed,
        asm_pieces: Placed,
        asm_ops: Placed,
    }
    let mut placed = guard(CapVec::<PlacedBody>::with_capacity(bodies.len()), alloc);
    for b in bodies {
        placed.0.push(PlacedBody {
            ty_base: b.ty_base,
            list_base: b.list_base,
            locals: Placed::push(out, b.locals),
            local_places: Placed::push(out, b.local_places),
            places: Placed::push(out, b.places),
            consts: Placed::push(out, b.consts),
            data: Placed::push(out, b.data),
            callees: Placed::push(out, b.callees),
            stmts: Placed::push(out, b.stmts),
            spans: Placed::push(out, b.spans),
            stmt_block: Placed::push(out, b.stmt_block),
            blocks: Placed::push(out, b.blocks),
            operands: Placed::push(out, b.operands),
            cases: Placed::push(out, b.cases),
            loans: Placed::push(out, b.loans),
            subsets: Placed::push(out, b.subsets),
            placeholder: Placed::push(out, b.placeholder),
            local_origins: Placed::push(out, b.local_origins),
            known: Placed::push(out, b.known),
            tys: Placed::push(out, b.tys),
            ty_lists: Placed::push(out, b.ty_lists),
            asms: Placed::push(out, b.asms),
            asm_pieces: Placed::push(out, b.asm_pieces),
            asm_ops: Placed::push(out, b.asm_ops),
        });
    }
    let first_at = out.next::<BodyRoot>();
    fn br_reach<T>(p: Placed, at: u64, off: usize, table: Table) -> Result<Slice<T>, UnifiedError> {
        let off_u64 = u64::try_from(off).unwrap_or(u64::MAX);
        p.slice_as::<T, i32>(at + off_u64)
            .map_err(|unfit| UnifiedError::EncodeBody(EncodeError::TooFar { table, unfit }))
    }
    for pb in placed.0.iter() {
        let at = out.next::<BodyRoot>();
        let r = BodyRoot {
            version: crate::record::VERSION,
            reserved: 0,
            ty_base: pb.ty_base,
            list_base: pb.list_base,
            locals: br_reach(pb.locals, at, offset_of!(BodyRoot, locals), Table::Locals)?,
            local_places: br_reach(pb.local_places, at, offset_of!(BodyRoot, local_places), Table::LocalPlaces)?,
            places: br_reach(pb.places, at, offset_of!(BodyRoot, places), Table::Places)?,
            consts: br_reach(pb.consts, at, offset_of!(BodyRoot, consts), Table::Consts)?,
            data: br_reach(pb.data, at, offset_of!(BodyRoot, data), Table::Data)?,
            callees: br_reach(pb.callees, at, offset_of!(BodyRoot, callees), Table::Callees)?,
            stmts: br_reach(pb.stmts, at, offset_of!(BodyRoot, stmts), Table::Stmts)?,
            spans: br_reach(pb.spans, at, offset_of!(BodyRoot, spans), Table::Spans)?,
            stmt_block: br_reach(pb.stmt_block, at, offset_of!(BodyRoot, stmt_block), Table::StmtBlocks)?,
            blocks: br_reach(pb.blocks, at, offset_of!(BodyRoot, blocks), Table::Blocks)?,
            operands: br_reach(pb.operands, at, offset_of!(BodyRoot, operands), Table::Operands)?,
            cases: br_reach(pb.cases, at, offset_of!(BodyRoot, cases), Table::Cases)?,
            loans: br_reach(pb.loans, at, offset_of!(BodyRoot, loans), Table::Loans)?,
            subsets: br_reach(pb.subsets, at, offset_of!(BodyRoot, subsets), Table::Subsets)?,
            placeholder: br_reach(pb.placeholder, at, offset_of!(BodyRoot, placeholder), Table::Origins)?,
            local_origins: br_reach(pb.local_origins, at, offset_of!(BodyRoot, local_origins), Table::LocalOrigins)?,
            known: br_reach(pb.known, at, offset_of!(BodyRoot, known), Table::Known)?,
            tys: br_reach(pb.tys, at, offset_of!(BodyRoot, tys), Table::Types)?,
            ty_lists: br_reach(pb.ty_lists, at, offset_of!(BodyRoot, ty_lists), Table::TyLists)?,
            asms: br_reach(pb.asms, at, offset_of!(BodyRoot, asms), Table::Asms)?,
            asm_pieces: br_reach(pb.asm_pieces, at, offset_of!(BodyRoot, asm_pieces), Table::AsmPieces)?,
            asm_ops: br_reach(pb.asm_ops, at, offset_of!(BodyRoot, asm_ops), Table::AsmOps)?,
        };
        let _ = out.push(&r);
    }
    Ok(Placed { at: first_at, len: bodies.len() })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;
    use blaze_typeck::{ItemKey, List, Mutbl, PNode, PTy, PTys, UintTy};

    use super::{
        ClosureEntry, RefEntry, UnifiedBodyRoot, UnifiedError, UnifiedInput, VerifiedSegment,
        encode, encode_verified, open, open_verified_segment, ref_kind, unified_flags,
    };
    use crate::{
        BlockKind, Body, BodyBuilder, Callee, ConstDecl, ConstKind, LocalDecl, LocalKind,
        Operand, Span, StmtKind, Unwind, Value,
    };

    const TYS: [PNode; 3] = [PNode::Bool, PNode::Uint(UintTy::U32), PNode::Tuple(List::EMPTY)];
    const NO_LISTS: [PTy; 0] = [];
    const OWNER: ItemKey = ItemKey(0x1111_2222_3333_4444);
    const CALLEE_KEY: ItemKey = ItemKey(0xaaaa_bbbb_cccc_dddd);

    fn body_calling_callee() -> Body<TestHeap> {
        let mut b = BodyBuilder::new_with_types_in(PTys::flat(&TYS, &NO_LISTS), TestHeap);
        let u32_ty = PTy(1);
        let ret = b.new_local(LocalDecl { ty: u32_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let entry = b.new_block(BlockKind::Normal);
        let done = b.new_block(BlockKind::Normal);
        b.start(entry);
        let callee = b.callee(Callee::FnItem { key: CALLEE_KEY, args: List::EMPTY });
        let args = b.operands(&[]);
        let ret_place = b.local_place(ret);
        b.terminate(
            StmtKind::Call {
                callee,
                args,
                dest: Some(ret_place),
                target: Some(done),
                unwind: Unwind::Continue,
            },
            Span::default(),
        );
        b.start(done);
        b.terminate(StmtKind::Return, Span::default());
        b.finish().expect("valid body")
    }

    fn simple_sub_body() -> Body<TestHeap> {
        let mut b = BodyBuilder::new_with_types_in(PTys::flat(&TYS, &NO_LISTS), TestHeap);
        let u32_ty = PTy(1);
        let ret = b.new_local(LocalDecl { ty: u32_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let entry = b.new_block(BlockKind::Normal);
        b.start(entry);
        let c = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 7 }, ty: u32_ty });
        let ret_place = b.local_place(ret);
        b.assign(ret_place, Value::Use(Operand::Const(c)), Span::default());
        b.terminate(StmtKind::Return, Span::default());
        b.finish().expect("valid sub body")
    }

    #[test]
    fn bzir01_round_trip_and_zero_copy_open() {
        let root = body_calling_callee();
        let sub = simple_sub_body();
        let ref_strings = b"helper_fn";
        let refs = [RefEntry::new(CALLEE_KEY, 0, ref_strings.len() as u32, ref_kind::FN, 0, 0)];
        let closures = [ClosureEntry {
            ordinal: 0,
            body: 0,
            sig_ty: 1,
            upvars_start: 0,
            upvars_len: 0,
            kind: 0,
            _pad0: 0,
            _pad1: 0,
        }];
        let sub_views = [sub.view()];
        let input = UnifiedInput {
            owner: OWNER,
            flags: unified_flags::DROP_ELABORATED,
            tys: PTys::flat(&TYS, &NO_LISTS),
            record_schemas: &[],
            record_names: &[],
            root_body: root.view(),
            sub_bodies: &sub_views,
            refs: &refs,
            ref_strings,
            closures: &closures,
            coroutines: &[],
            sub_consts: &[],
            local_items: &[],
            opaques: &[],
            fmt_templates: &[],
            fmt_data: &[],
            item_sites: &[],
            poly_usage: &[],
            inline_for_tpl: &[],
        };
        let bytes = encode(&input, TestHeap).expect("encodes BZIR01");
        let opened = open(&bytes).expect("opens and verifies BZIR01");
        assert_eq!(opened.owner(), OWNER);
        assert_eq!(opened.flags(), unified_flags::DROP_ELABORATED);
        assert_eq!(opened.tys().len(), TYS.len());
        assert_eq!(opened.tys().get(PTy(1)), Some(PNode::Uint(UintTy::U32)));
        let found = opened.lookup_ref(CALLEE_KEY).expect("closed-world ref");
        assert_eq!(opened.ref_name(found), Some("helper_fn"));
        assert_eq!(opened.sub_body_count(), 1);
        let sub_v = opened.sub_body(0).expect("sub body 0");
        assert_eq!(sub_v.blocks(), 1);

        // Rule 26: decode -> re-encode is byte-identical.
        let again = encode_verified(opened, TestHeap).expect("re-encodes");
        assert_eq!(bytes.as_slice(), again.as_slice());

        // Rule 74: O(1) open_verified_segment with VerifiedSegment proof.
        let seg = VerifiedSegment::verify_buffer(&bytes).expect("segment proof");
        let fast = open_verified_segment(&bytes, seg).expect("fast segment open");
        assert_eq!(fast.owner(), OWNER);
        assert_eq!(fast.table_id(), opened.table_id());
        assert_eq!(fast.tys().get(PTy(0)), Some(PNode::Bool));
    }

    #[test]
    fn planted_bug_dropped_ref_entry_is_rejected() {
        let root = body_calling_callee();
        let input = UnifiedInput {
            owner: OWNER,
            flags: 0,
            tys: PTys::flat(&TYS, &NO_LISTS),
            record_schemas: &[],
            record_names: &[],
            root_body: root.view(),
            sub_bodies: &[],
            refs: &[], // Planted bug: dropped CALLEE_KEY from closed-world refs!
            ref_strings: &[],
            closures: &[],
            coroutines: &[],
            sub_consts: &[],
            local_items: &[],
            opaques: &[],
            fmt_templates: &[],
            fmt_data: &[],
            item_sites: &[],
            poly_usage: &[],
            inline_for_tpl: &[],
        };
        let bytes = encode(&input, TestHeap).expect("raw encode succeeds");
        assert_eq!(open(&bytes).err(), Some(UnifiedError::MissingRef { key: CALLEE_KEY }));
    }

    #[test]
    fn planted_bug_corrupted_table_id_is_rejected() {
        let root = body_calling_callee();
        let ref_strings = b"helper_fn";
        let refs = [RefEntry::new(CALLEE_KEY, 0, ref_strings.len() as u32, ref_kind::FN, 0, 0)];
        let input = UnifiedInput {
            owner: OWNER,
            flags: 0,
            tys: PTys::flat(&TYS, &NO_LISTS),
            record_schemas: &[],
            record_names: &[],
            root_body: root.view(),
            sub_bodies: &[],
            refs: &refs,
            ref_strings,
            closures: &[],
            coroutines: &[],
            sub_consts: &[],
            local_items: &[],
            opaques: &[],
            fmt_templates: &[],
            fmt_data: &[],
            item_sites: &[],
            poly_usage: &[],
            inline_for_tpl: &[],
        };
        let mut bytes = encode(&input, TestHeap).expect("encodes");
        let hdr = blaze_format_core::header(&bytes).expect("header");
        let root_off = hdr.root as usize;
        let tid_off = root_off + core::mem::offset_of!(UnifiedBodyRoot, table_id);
        bytes[tid_off] ^= 0x01; // Planted bug: flip 1 bit of table_id
        assert!(matches!(open(&bytes), Err(UnifiedError::TableMismatch { .. })));
    }
}
