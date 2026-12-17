//! Portable types and full-Rust checked AIR bodies.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

use core::mem::size_of;
#[cfg(test)]
use core::mem::offset_of;

use blaze_format::{FormatError, Placed, Record, Rel, Slice, SpanRef, Writer, WriterIn, WriterOpts, field};
use blaze_lir::func::{
    AsmOperandKind, AsmOperandRec, AsmPieceRec, AsmRec, CompoundRec, DataPositionRec, DataRec, DataRelocRec,
    InlinedRec, IntrinsicRec, MemAttrsRec, ParamFactsRec, ParamRec, RangeRec, RefKind, RefRec, SigRec,
    SlotRec, VarRec,
};
use blaze_lir::{Head, LirTablesView};
use blaze_own::blaze_int::{Cast, Int, idx};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith};
use blaze_zir::{ItemMetadata, blaze_flags, repr_flags};

pub mod comptime_type;
mod record;

use self::record::{LirMetaRecord, STAGE_B_SCHEMA, open_stage_b_record};
pub use self::record::{AirRecordError, OpenAirRecord};
pub use blaze_flow::flow::FieldMask;

pub const BZAIR_MAGIC: [u8; 8] = *b"BZAIR01\0";
pub const BZAIR_VERSION: u32 = 2;

// Bound the wire image, including nested records, before walking any columns.
const MAX_RECORD_BYTES: usize = 128 * 1024 * 1024;
const MAX_TYPE_ROWS: usize = 1 << 20;
const MAX_LIST_ROWS: usize = 1 << 22;
// One allowance for outer ranges and one shared across every descendant.
const MAX_VALIDATION_WORK: usize = 2 * MAX_RECORD_BYTES;

fn charge(work: &mut usize, count: usize) -> bool {
    let Some(left) = work.checked_sub(count) else { return false };
    *work = left;
    true
}

pub mod record_flags {
    pub const DROP_ELABORATED: u32 = 1 << 0;
    pub const STAGE_B: u32 = 1 << 1;
    pub const HAS_WITNESSES: u32 = 1 << 2;
    pub const ALL: u32 = DROP_ELABORATED | STAGE_B | HAS_WITNESSES;
}

// The LIR schema generates owned columns, teardown, and record.rs's wire
// columns. A generic function cannot declare the corresponding named fields.
macro_rules! air_lir_meta {
    ($($column:ident: $ty:ty),* $(,)?) => {
        /// Owned LIR metadata. Operation columns stay with the Stage A or Stage B body.
        #[blaze::linear]
        pub struct AirLirMeta {
            pub head: Head,
            $(pub $column: Vec<$ty>,)*
        }

        impl AirLirMeta {
            pub fn new(head: Head) -> Self {
                Self { head, $($column: Vec::new(),)* }
            }

            pub fn view(&self) -> LirTablesView<'_> {
                LirTablesView { head: self.head, $($column: &self.$column,)* }
            }
        }

        impl Default for AirLirMeta {
            fn default() -> Self {
                Self::new(Head::default())
            }
        }

        impl core::fmt::Debug for AirLirMeta {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Debug::fmt(&self.view(), f)
            }
        }

        impl DropWith<Alloc<'_>> for AirLirMeta {
            fn drop_with(self, alloc: Alloc<'_>) {
                $(self.$column.drop_with(alloc);)*
            }
        }
    };
}

macro_rules! air_lir_columns {
    ($m:ident) => {$m! {
    compounds: CompoundRec,
    compound_tys: u16,
    sigs: SigRec,
    sig_params: ParamRec,
    param_facts: ParamFactsRec,
    mem_attrs: MemAttrsRec,
    ranges: RangeRec,
    refs: RefRec,
    datas: DataRec,
    data_bytes: u8,
    data_relocs: DataRelocRec,
    data_positions: DataPositionRec,
    intrinsics: IntrinsicRec,
    slots: SlotRec,
    asms: AsmRec,
    asm_pieces: AsmPieceRec,
    asm_operands: AsmOperandRec,
    names: u8,
    asm_text: u8,
    spans: SpanRef,
    span_scopes: u32,
    span_inlined: u32,
    variables: VarRec,
    scope_parents: u32,
    inlined: InlinedRec,
    features: u8,
    }};
}

pub(crate) use air_lir_columns;
air_lir_columns!(air_lir_meta);

// Declare distinct nominal handles together with their one-word codecs.
macro_rules! ids {
    ($($name:ident),* $(,)?) => {
        $(
            #[repr(transparent)]
            #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub struct $name(pub u32);
            impl $name {
                pub const fn index(self) -> usize { idx(self.0) }
            }
            impl Wire for $name {
                const WORDS: usize = 1;
                fn write(self, out: &mut WordWriter<'_>) { out.put(self.0); }
                fn read(input: &mut WordReader<'_>) -> Option<Self> { Some(Self(input.next()?)) }
            }
        )*
    };
}

// ItemId is a record-local reference directory row, never a process-local item index.
ids!(AirTy, ItemId, Local, PlaceId, Block, CalleeId, ConstId, ConstBitsId);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Range {
    pub start: u32,
    pub end: u32,
}

impl Range {
    pub const EMPTY: Self = Self { start: 0, end: 0 };

    pub const fn range(self) -> core::ops::Range<usize> {
        idx(self.start)..idx(self.end)
    }

    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }

    const fn fits(self, len: usize) -> bool {
        self.start <= self.end && idx(self.end) <= len
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortableTy {
    Unit,
    Bool,
    Char,
    Never,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    /// Arbitrary bit-width integer `u1`..`u127` / `i1`..`i127` (excluding standard widths `8, 16, 32, 64`).
    BitInt { signed: bool, bits: u8 },
    F16,
    F32,
    F64,
    F128,
    Str,
    SharedRef(AirTy),
    MutRef(AirTy),
    RawConst(AirTy),
    RawMut(AirTy),
    OutRef(AirTy),
    Slice(AirTy),
    Array(AirTy, u64),
    ArrayGeneric(AirTy, AirTy),
    Tuple(Range),
    Adt { item: ItemId, args: Range },
    FnDef { item: ItemId, args: Range },
    FnPtr { sig: Range, header: u8 },
    Closure { item: ItemId, ordinal: u32, args: Range },
    Coroutine { item: ItemId, ordinal: u32, args: Range },
    Future { ordinal: u32, env: AirTy, output: AirTy },
    DynTrait(Range),
    Param(u32),
    ConstParam(u32),
    ConstValue { ty: AirTy, bits: ConstBitsId },
    Opaque { item: ItemId, args: Range },
    Alias { item: ItemId, member: ItemId, args: Range },
    ExTrait { item: ItemId, args: Range },
    ExProjection { item: ItemId, args: Range, term: AirTy },
    ExAuto(ItemId),
    Foreign(ItemId),
    Record { schema: u64, fields: Range },
    Union(Range),
    Pattern { base: AirTy, members: Range },
    Capability(u32),
    Secret(AirTy),
}

/// Existing portable type tag assignments are retained where their meaning is unchanged.
pub mod ty_tag {
    pub const BOOL: u8 = 1;
    pub const CHAR: u8 = 2;
    pub const INT: u8 = 3;
    pub const UINT: u8 = 4;
    pub const FLOAT: u8 = 5;
    pub const STR: u8 = 6;
    pub const NEVER: u8 = 7;
    pub const TUPLE: u8 = 8;
    pub const REF: u8 = 9;
    pub const PTR: u8 = 10;
    pub const ARRAY: u8 = 11;
    pub const SLICE: u8 = 12;
    pub const PAT: u8 = 13;
    pub const ADT: u8 = 14;
    pub const FN_DEF: u8 = 15;
    pub const FN_PTR: u8 = 16;
    pub const CLOSURE: u8 = 17;
    pub const FUTURE: u8 = 18;
    pub const COROUTINE: u8 = 19;
    pub const PARAM: u8 = 20;
    pub const ALIAS: u8 = 21;
    pub const OPAQUE: u8 = 22;
    pub const CONST_VALUE: u8 = 25;
    pub const CONST_PARAM: u8 = 26;
    pub const DYNAMIC: u8 = 27;
    pub const EX_TRAIT: u8 = 28;
    pub const EX_PROJ: u8 = 29;
    pub const EX_AUTO: u8 = 30;
    pub const FOREIGN: u8 = 31;
    pub const RECORD: u8 = 32;
    pub const UNION: u8 = 33;
    pub const OUT_REF: u8 = 34;
    pub const UNIT: u8 = 35;
    pub const CAPABILITY: u8 = 36;
    pub const SECRET: u8 = 37;
    pub const ARRAY_GENERIC: u8 = 38;
    pub const BIT_INT: u8 = 39;
}

blaze_format::record! {
    /// Canonical encoding of one portable type. Unused words and reserved bytes are zero.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct TyWords: 1 {
        pub w: [u32; 4],
        pub tag: u8,
        reserved: [u8; 3],
    }
}

impl TyWords {
    pub const fn new(tag: u8, w: [u32; 4]) -> Self {
        Self { w, tag, reserved: [0; 3] }
    }
}

const SIGNED: [PortableTy; 6] = [
    PortableTy::Isize, PortableTy::I8, PortableTy::I16, PortableTy::I32,
    PortableTy::I64, PortableTy::I128,
];
const UNSIGNED: [PortableTy; 6] = [
    PortableTy::Usize, PortableTy::U8, PortableTy::U16, PortableTy::U32,
    PortableTy::U64, PortableTy::U128,
];
const FLOATS: [PortableTy; 4] = [
    PortableTy::F16, PortableTy::F32, PortableTy::F64, PortableTy::F128,
];

pub fn encode_ty(ty: PortableTy) -> TyWords {
    use PortableTy::*;
    use ty_tag::*;
    let (tag, w) = match ty {
        Unit => (UNIT, [0; 4]),
        Bool => (BOOL, [0; 4]),
        Char => (CHAR, [0; 4]),
        Never => (NEVER, [0; 4]),
        Str => (STR, [0; 4]),
        Isize => (INT, [0, 0, 0, 0]),
        I8 => (INT, [1, 0, 0, 0]),
        I16 => (INT, [2, 0, 0, 0]),
        I32 => (INT, [3, 0, 0, 0]),
        I64 => (INT, [4, 0, 0, 0]),
        I128 => (INT, [5, 0, 0, 0]),
        Usize => (UINT, [0, 0, 0, 0]),
        U8 => (UINT, [1, 0, 0, 0]),
        U16 => (UINT, [2, 0, 0, 0]),
        U32 => (UINT, [3, 0, 0, 0]),
        U64 => (UINT, [4, 0, 0, 0]),
        U128 => (UINT, [5, 0, 0, 0]),
        BitInt { signed, bits } => (BIT_INT, [u32::from(signed), u32::from(bits), 0, 0]),
        F16 => (FLOAT, [0, 0, 0, 0]),
        F32 => (FLOAT, [1, 0, 0, 0]),
        F64 => (FLOAT, [2, 0, 0, 0]),
        F128 => (FLOAT, [3, 0, 0, 0]),
        SharedRef(t) => (REF, [0, t.0, 0, 0]),
        MutRef(t) => (REF, [1, t.0, 0, 0]),
        RawConst(t) => (PTR, [0, t.0, 0, 0]),
        RawMut(t) => (PTR, [1, t.0, 0, 0]),
        OutRef(t) => (OUT_REF, [t.0, 0, 0, 0]),
        Slice(t) => (SLICE, [t.0, 0, 0, 0]),
        Array(t, n) => {
            let [lo, hi] = split_u64(n);
            (ARRAY, [t.0, lo, hi, 0])
        }
        ArrayGeneric(t, n) => (ARRAY_GENERIC, [t.0, n.0, 0, 0]),
        Tuple(r) => (TUPLE, [r.start, r.end, 0, 0]),
        Union(r) => (UNION, [r.start, r.end, 0, 0]),
        Pattern { base, members } => (PAT, [base.0, members.start, members.end, 0]),
        Adt { item, args } => (ADT, [item.0, args.start, args.end, 0]),
        FnDef { item, args } => (FN_DEF, [item.0, args.start, args.end, 0]),
        FnPtr { sig, header } => (FN_PTR, [sig.start, sig.end, u32::from(header), 0]),
        Closure { item, ordinal, args } => (CLOSURE, [item.0, ordinal, args.start, args.end]),
        Coroutine { item, ordinal, args } => (COROUTINE, [item.0, ordinal, args.start, args.end]),
        Future { ordinal, env, output } => (FUTURE, [ordinal, env.0, output.0, 0]),
        DynTrait(args) => (DYNAMIC, [args.start, args.end, 0, 0]),
        Param(index) => (PARAM, [index, 0, 0, 0]),
        ConstParam(index) => (CONST_PARAM, [index, 0, 0, 0]),
        ConstValue { ty, bits } => (CONST_VALUE, [ty.0, bits.0, 0, 0]),
        Opaque { item, args } => (OPAQUE, [item.0, args.start, args.end, 0]),
        Alias { item, member, args } => (ALIAS, [item.0, member.0, args.start, args.end]),
        ExTrait { item, args } => (EX_TRAIT, [item.0, args.start, args.end, 0]),
        ExProjection { item, args, term } => (EX_PROJ, [item.0, args.start, args.end, term.0]),
        ExAuto(item) => (EX_AUTO, [item.0, 0, 0, 0]),
        Foreign(item) => (FOREIGN, [item.0, 0, 0, 0]),
        Record { schema, fields } => {
            let [lo, hi] = split_u64(schema);
            (RECORD, [lo, hi, fields.start, fields.end])
        }
        Capability(cap) => (CAPABILITY, [cap, 0, 0, 0]),
        Secret(ty) => (SECRET, [ty.0, 0, 0, 0]),
    };
    TyWords::new(tag, w)
}

pub fn decode_ty(words: TyWords) -> Option<PortableTy> {
    let ty = decode_ty_form(words)?;
    (encode_ty(ty) == words).then_some(ty)
}

fn decode_ty_form(words: TyWords) -> Option<PortableTy> {
    use PortableTy::*;
    use ty_tag::*;
    let [a, b, c, d] = words.w;
    let range = |start, end| Range { start, end };
    let item = ItemId(a);
    let ty = match words.tag {
        UNIT => Unit,
        BOOL => Bool,
        CHAR => Char,
        NEVER => Never,
        STR => Str,
        INT => *SIGNED.get(idx(a))?,
        UINT => *UNSIGNED.get(idx(a))?,
        BIT_INT if a <= 1 && (1..=127).contains(&b) && !matches!(b, 8 | 16 | 32 | 64) => {
            let Ok(bits) = u8::try_from(b) else { return None };
            BitInt { signed: a == 1, bits }
        }
        FLOAT => *FLOATS.get(idx(a))?,
        REF if a == 0 => SharedRef(AirTy(b)),
        REF if a == 1 => MutRef(AirTy(b)),
        PTR if a == 0 => RawConst(AirTy(b)),
        PTR if a == 1 => RawMut(AirTy(b)),
        OUT_REF => OutRef(AirTy(a)),
        SLICE => Slice(AirTy(a)),
        ARRAY => Array(AirTy(a), u64::from(b) | (u64::from(c) << 32)),
        ARRAY_GENERIC => ArrayGeneric(AirTy(a), AirTy(b)),
        TUPLE => Tuple(range(a, b)),
        UNION => Union(range(a, b)),
        PAT => Pattern { base: AirTy(a), members: range(b, c) },
        ADT => Adt { item, args: range(b, c) },
        FN_DEF => FnDef { item, args: range(b, c) },
        FN_PTR => {
            let Ok(header) = u8::try_from(c) else { return None };
            FnPtr { sig: range(a, b), header }
        }
        CLOSURE => Closure { item, ordinal: b, args: range(c, d) },
        COROUTINE => Coroutine { item, ordinal: b, args: range(c, d) },
        FUTURE => Future { ordinal: a, env: AirTy(b), output: AirTy(c) },
        DYNAMIC => DynTrait(range(a, b)),
        PARAM => Param(a),
        CONST_PARAM => ConstParam(a),
        CONST_VALUE => ConstValue { ty: AirTy(a), bits: ConstBitsId(b) },
        OPAQUE => Opaque { item, args: range(b, c) },
        ALIAS => Alias { item, member: ItemId(b), args: range(c, d) },
        EX_TRAIT => ExTrait { item, args: range(b, c) },
        EX_PROJ => ExProjection { item, args: range(b, c), term: AirTy(d) },
        EX_AUTO => ExAuto(item),
        FOREIGN => Foreign(item),
        RECORD => Record { schema: u64::from(a) | (u64::from(b) << 32), fields: range(c, d) },
        CAPABILITY => Capability(a),
        SECRET => Secret(AirTy(a)),
        BIT_INT | REF | PTR | 0 | 23 | 24 | 40.. => return None,
    };
    Some(ty)
}

/// The indexed type nodes and the shared side column of type arguments.
#[blaze::linear]
pub struct PortableTys {
    failed: bool,
    nodes: Vec<TyWords>,
    lists: Vec<u32>,
    const_bits: Vec<[u32; 4]>,
}

impl PortableTys {
    pub const fn new() -> Self {
        Self { failed: false, nodes: Vec::new(), lists: Vec::new(), const_bits: Vec::new() }
    }

    /// A failed append poisons verification and returns an invalid type or range.
    pub fn push(&mut self, ty: PortableTy) -> AirTy using alloc: Alloc<'_> {
        let id = u32::try_from(self.nodes.len());
        if !self.failed && self.nodes.len() < MAX_TYPE_ROWS {
            if let Ok(index) = id {
                if self.nodes.try_push(encode_ty(ty)).is_ok() {
                    return AirTy(index);
                }
            }
        }
        self.failed = true;
        AirTy(u32::MAX)
    }

    pub fn push_list(&mut self, tys: &[AirTy]) -> Range using alloc: Alloc<'_> {
        let start = self.lists.len();
        if !self.failed && tys.len() <= MAX_LIST_ROWS.saturating_sub(start) {
            if let (Ok(start), Ok(end)) = (u32::try_from(start), u32::try_from(start + tys.len())) {
                if self.lists.try_extend_from_iter(tys.iter().map(|ty| ty.0)).is_ok() {
                    return Range { start, end };
                }
            }
        }
        self.failed = true;
        Range { start: u32::MAX, end: 0 }
    }

    /// Encode a const-generic argument with a full-width scalar payload.
    pub fn push_const(&mut self, ty: AirTy, bits: u128) -> AirTy using alloc: Alloc<'_> {
        if !self.failed && self.nodes.len() < MAX_TYPE_ROWS {
            if let Ok(index) = u32::try_from(self.const_bits.len()) {
                if self.const_bits.try_push(split_wide(bits)).is_ok() {
                    return self.push(PortableTy::ConstValue { ty, bits: ConstBitsId(index) });
                }
            }
        }
        self.failed = true;
        AirTy(u32::MAX)
    }

    pub fn const_bits(&self, id: ConstBitsId) -> Option<u128> {
        self.view().const_bits(id)
    }

    pub fn get(&self, ty: AirTy) -> Option<PortableTy> {
        self.view().get(ty)
    }

    pub fn view(&self) -> PortableTysView<'_> {
        PortableTysView {
            owner: Some(self),
            nodes: &self.nodes,
            lists: &self.lists,
            const_bits: &self.const_bits,
        }
    }
}

impl DropWith<Alloc<'_>> for PortableTys {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nodes.drop_with(alloc);
        self.lists.drop_with(alloc);
        self.const_bits.drop_with(alloc);
    }
}

impl Default for PortableTys {
    fn default() -> Self {
        Self::new()
    }
}

impl core::fmt::Debug for PortableTys {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(&self.view(), f)
    }
}

#[derive(Clone, Copy)]
pub struct PortableTysView<'a> {
    // Stage B layout callbacks borrow the owning table. Wire records have no owner.
    owner: Option<&'a PortableTys>,
    nodes: &'a [TyWords],
    lists: &'a [u32],
    const_bits: &'a [[u32; 4]],
}

impl core::fmt::Debug for PortableTysView<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PortableTysView")
            .field("nodes", &self.nodes)
            .field("lists", &self.lists)
            .field("const_bits", &self.const_bits)
            .finish()
    }
}

impl<'a> PortableTysView<'a> {
    fn materialize(self) -> PortableTys using alloc: Alloc<'_> {
        PortableTys {
            failed: false,
            nodes: Vec::from_slice(self.nodes),
            lists: Vec::from_slice(self.lists),
            const_bits: Vec::from_slice(self.const_bits),
        }
    }

    pub fn get(self, ty: AirTy) -> Option<PortableTy> {
        decode_ty(*self.nodes.get(ty.index())?)
    }

    pub fn list(self, range: Range) -> Option<impl ExactSizeIterator<Item = AirTy> + 'a> {
        Some(self.lists.get(range.range())?.iter().copied().map(AirTy))
    }

    pub fn words(self) -> &'a [TyWords] {
        self.nodes
    }

    pub fn list_words(self) -> &'a [u32] {
        self.lists
    }

    pub fn const_bits(self, id: ConstBitsId) -> Option<u128> {
        self.const_bits.get(id.index()).copied().map(join_wide)
    }

    pub fn const_words(self) -> &'a [[u32; 4]] {
        self.const_bits
    }

    pub fn len(self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(self) -> bool {
        self.nodes.is_empty()
    }
}

fn split_u64(bits: u64) -> [u32; 2] {
    let [a, b, c, d, e, f, g, h] = bits.to_le_bytes();
    [u32::from_le_bytes([a, b, c, d]), u32::from_le_bytes([e, f, g, h])]
}

const fn split_wide(bits: u128) -> [u32; 4] {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = bits.to_le_bytes();
    [
        u32::from_le_bytes([a, b, c, d]),
        u32::from_le_bytes([e, f, g, h]),
        u32::from_le_bytes([i, j, k, l]),
        u32::from_le_bytes([m, n, o, p]),
    ]
}

const fn join_wide([a, b, c, d]: [u32; 4]) -> u128 {
    Cast::<u32, u128>::widen(a)
        | (Cast::<u32, u128>::widen(b) << 32)
        | (Cast::<u32, u128>::widen(c) << 64)
        | (Cast::<u32, u128>::widen(d) << 96)
}

/// Enumerate word-level representations alongside their Rust forms. The only persisted values
/// are integer words. Opening a record never casts arbitrary bytes to Rust enums.
trait Wire: Copy {
    // Maximum words over all variants, checked before constructing a writer.
    const WORDS: usize;
    fn write(self, out: &mut WordWriter<'_>);
    fn read(input: &mut WordReader<'_>) -> Option<Self>;
}

struct WordWriter<'a>(&'a mut [u32]);
type WordReader<'a> = core::iter::Copied<core::slice::Iter<'a, u32>>;

impl WordWriter<'_> {
    fn put(&mut self, word: u32) {
        if let Some((first, rest)) = core::mem::take(&mut self.0).split_first_mut() {
            *first = word;
            self.0 = rest;
        }
    }
}

impl Wire for u32 {
    const WORDS: usize = 1;
    fn write(self, out: &mut WordWriter<'_>) { out.put(self); }
    fn read(input: &mut WordReader<'_>) -> Option<Self> { input.next() }
}

impl Wire for bool {
    const WORDS: usize = 1;
    fn write(self, out: &mut WordWriter<'_>) { out.put(u32::from(self)); }
    fn read(input: &mut WordReader<'_>) -> Option<Self> {
        match input.next()? {
            0 => Some(false),
            1 => Some(true),
            2.. => None,
        }
    }
}

impl Wire for u128 {
    const WORDS: usize = 4;
    fn write(self, out: &mut WordWriter<'_>) {
        for word in split_wide(self) {
            out.put(word);
        }
    }
    fn read(input: &mut WordReader<'_>) -> Option<Self> {
        Some(join_wide([input.next()?, input.next()?, input.next()?, input.next()?]))
    }
}

impl Wire for FieldMask {
    const WORDS: usize = 8;
    fn write(self, out: &mut WordWriter<'_>) {
        for word in self.words() {
            let [lo, hi] = split_u64(word);
            out.put(lo);
            out.put(hi);
        }
    }
    fn read(input: &mut WordReader<'_>) -> Option<Self> {
        let mut words = [0; 4];
        for word in &mut words {
            *word = u64::from(input.next()?) | (u64::from(input.next()?) << 32);
        }
        Some(Self(words))
    }
}

impl<T: Wire> Wire for Option<T> {
    const WORDS: usize = 1 + T::WORDS;
    fn write(self, out: &mut WordWriter<'_>) {
        self.is_some().write(out);
        if let Some(value) = self {
            value.write(out);
        }
    }
    fn read(input: &mut WordReader<'_>) -> Option<Self> {
        if bool::read(input)? {
            Some(Some(T::read(input)?))
        } else {
            Some(None)
        }
    }
}

impl Wire for Range {
    const WORDS: usize = 2;
    fn write(self, out: &mut WordWriter<'_>) {
        out.put(self.start);
        out.put(self.end);
    }
    fn read(input: &mut WordReader<'_>) -> Option<Self> {
        Some(Self { start: input.next()?, end: input.next()? })
    }
}

// Generate the enum/struct declarations and their wire codecs from the
// same field lists so changes to the schema cannot leave a stale decoder.
macro_rules! wire_enum {
    ($(#[$meta:meta])* pub enum $name:ident {
        $($variant:ident $(($($arg:ident: $arg_ty:ty),+))?
            $({$($field:ident: $ty:ty),* $(,)?})? = $tag:literal),* $(,)?
    }) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub enum $name {
            $($variant $(($($arg_ty),+))? $({$($field: $ty),*})?,)*
        }

        impl Wire for $name {
            const WORDS: usize = {
                let mut max = 0;
                $(
                    let width = 1usize $( $(+ <$arg_ty as Wire>::WORDS)+ )? $( $(+ <$ty as Wire>::WORDS)* )?;
                    if width > max { max = width; }
                )*
                max
            };

            fn write(self, out: &mut WordWriter<'_>) {
                match self {
                    $(Self::$variant $(($($arg),+))? $({$($field),*})? => {
                        out.put($tag);
                        $($($arg.write(out);)+)?
                        $($($field.write(out);)*)?
                    },)*
                }
            }

            fn read(input: &mut WordReader<'_>) -> Option<Self> {
                let tag = input.next()?;
                $(if tag == $tag {
                    return Some(Self::$variant $(( $(<$arg_ty as Wire>::read(input)?,)+ ))?
                        $({$($field: <$ty as Wire>::read(input)?),*})?);
                })*
                None
            }
        }
    };
}

macro_rules! wire_struct {
    ($(#[$meta:meta])* pub struct $name:ident { $($field:ident: $ty:ty),* $(,)? }) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub struct $name { $(pub $field: $ty,)* }
        impl Wire for $name {
            const WORDS: usize = 0 $(+ <$ty as Wire>::WORDS)*;
            fn write(self, out: &mut WordWriter<'_>) { $(self.$field.write(out);)* }
            fn read(input: &mut WordReader<'_>) -> Option<Self> {
                Some(Self { $($field: <$ty as Wire>::read(input)?,)* })
            }
        }
    };
}

wire_enum! {
    pub enum LocalKind {
        Return = 0,
        Param(index: u32) = 1,
        Var(binding: u32) = 2,
        Temp(expression: u32) = 3,
        DropFlag(local: Local) = 4,
    }
}

wire_struct! {
    pub struct DropContext { binding: Local, slot: u32 }
}

wire_struct! {
    pub struct LocalDecl {
        ty: AirTy,
        kind: LocalKind,
        mutable: bool,
        drop_context: Option<DropContext>,
        region_alloc: bool,
    }
}

wire_enum! {
    pub enum Proj {
        Field(index: u32) = 0,
        Fields(mask: FieldMask) = 1,
        Deref = 2,
        DerefBox = 3,
        Index(local: Local) = 4,
        ConstIndex { offset: u32, min_length: u32, from_end: bool } = 5,
        Subslice { from: u32, to: u32, from_end: bool } = 6,
        Downcast(variant: u32) = 7,
    }
}

wire_struct! {
    /// A root local or a projection of a preceding place in the same local.
    pub struct Place {
        local: Local,
        parent: Option<PlaceId>,
        projection: Option<Proj>,
        ty: AirTy,
    }
}

wire_enum! {
    pub enum ConstKind {
        Scalar { bits: u128 } = 0,
        Bytes(bytes: Range) = 1,
        Item { item: ItemId, args: Range } = 2,
        Promoted(index: u32) = 3,
        FnItem { item: ItemId, args: Range } = 4,
        StaticAddr(item: ItemId) = 5,
        Anon(expression: u32) = 6,
        Param(index: u32) = 7,
        CStr(bytes: Range) = 8,
    }
}

wire_struct! {
    pub struct ConstDecl { ty: AirTy, kind: ConstKind }
}

wire_enum! {
    pub enum Operand {
        Copy(place: PlaceId) = 0,
        Move(place: PlaceId) = 1,
        Const(value: ConstId) = 2,
    }
}

wire_enum! {
    pub enum Callee {
        FnItem { item: ItemId, args: Range } = 0,
        Method { item: ItemId, args: Range } = 1,
        Intrinsic { item: ItemId, args: Range } = 2,
        Value(value: Operand) = 3,
        WitnessMethod { witness: Operand, method: u32 } = 4,
    }
}

wire_enum! {
    pub enum BorrowKind { Shared = 0, Mut = 1, TwoPhase = 2, Shallow = 3, Out = 4 }
}

wire_enum! {
    pub enum BinOp {
        Add = 0, Sub = 1, Mul = 2, Div = 3, Rem = 4, BitXor = 5, BitAnd = 6, BitOr = 7,
        Shl = 8, Shr = 9, Eq = 10, Lt = 11, Le = 12, Ne = 13, Ge = 14, Gt = 15,
        Cmp = 16, Offset = 17,
    }
}

wire_enum! {
    pub enum UnOp { Not = 0, Neg = 1, PtrMetadata = 2 }
}

wire_enum! {
    pub enum CastKind {
        IntToInt = 0, IntToFloat = 1, FloatToInt = 2, FloatToFloat = 3,
        PtrToPtr = 4, FnPtrToPtr = 5, ExposeAddr = 6, FromExposedAddr = 7,
        Transmute = 8, Unsize = 9, ReifyFnPointer = 10, ClosureFnPointer = 11,
        UnsafeFnPointer = 12, MutToConstPointer = 13, ArrayToPointer = 14,
    }
}

wire_enum! {
    pub enum AggregateKind { Tuple = 0, Array = 1, Adt(variant: u32) = 2, Closure = 3, Coroutine = 4 }
}

wire_enum! {
    pub enum Value {
        Use(operand: Operand) = 0,
        RawAddress { place: PlaceId, mutable: bool } = 1,
        Binary { op: BinOp, lhs: Operand, rhs: Operand } = 2,
        CheckedBinary { op: BinOp, lhs: Operand, rhs: Operand } = 3,
        Unary { op: UnOp, operand: Operand } = 4,
        Cast { kind: CastKind, operand: Operand, ty: AirTy } = 5,
        Aggregate { kind: AggregateKind, ty: AirTy, operands: Range } = 6,
        Repeat { operand: Operand, count: ConstId } = 7,
        Len(place: PlaceId) = 8,
        Discriminant(place: PlaceId) = 9,
        SizeOf(ty: AirTy) = 10,
        AlignOf(ty: AirTy) = 11,
        ThreadLocalAddr(value: ConstId) = 12,
        OffsetOf { ty: AirTy, fields: Range } = 13,
        FormatArgs { template: u32, args: Range } = 14,
    }
}

wire_enum! {
    pub enum Unwind { Continue = 0, Cleanup(block: Block) = 1, Unreachable = 2, Terminate = 3 }
}

wire_enum! {
    pub enum ClosureKind { Fn = 0, FnMut = 1, FnOnce = 2 }
}

wire_enum! {
    pub enum SuspendKind { Await = 0, Do { operand: Operand, dest: PlaceId } = 1 }
}

wire_enum! {
    pub enum AssertKind {
        Overflow(op: BinOp) = 0,
        OverflowNeg = 1,
        Bounds = 2,
        DivisionByZero = 3,
        RemainderByZero = 4,
        ResumedAfterReturn = 5,
        ResumedAfterPanic = 6,
        User = 7,
    }
}

/// An AIR-only assembly template piece. Its operands are a constant ID and an integer format.
pub const ASM_CONST_PIECE: u32 = 2;

wire_enum! {
    /// The target architecture used when checking the assembly's registers.
    pub enum AsmArch { Aarch64 = 0, X86_64 = 1 }
}

wire_enum! {
    pub enum StmtKind {
        Nop = 0,
        Assign { dest: PlaceId, value: Value } = 1,
        BorrowPlace { dest: PlaceId, place: PlaceId, kind: BorrowKind, loan: u32 } = 2,
        TwoPhaseActivate(loan: u32) = 3,
        LoadPlace { dest: PlaceId, place: PlaceId } = 4,
        StorePlace { place: PlaceId, value: Operand } = 5,
        MovePlace { dest: PlaceId, place: PlaceId } = 6,
        DropPlace { place: PlaceId, next: Block, unwind: Unwind } = 7,
        DropWith { place: PlaceId, ctx: Local, is_bump_alloc: bool, needs_drop: bool, next: Block, unwind: Unwind } = 8,
        StorageLive(local: Local) = 9,
        StorageDead(local: Local) = 10,
        CallPoly { callee: CalleeId, witness_args: Range, using_args: Range, args: Range, dest: Option<PlaceId>, next: Option<Block>, unwind: Unwind } = 11,
        MakeClosure { dest: PlaceId, callee: CalleeId, captures: Range, kind: ClosureKind } = 12,
        Suspend { kind: SuspendKind, resume: Block, drop: Block } = 13,
        SwitchInt { on: Operand, cases: Range, otherwise: Block } = 14,
        Goto(next: Block) = 15,
        Return = 16,
        Resume = 17,
        Unreachable = 18,
        InlineAsm { asm: u32, arch: AsmArch, operands: Range, outputs: Range, next: Option<Block>, unwind: Unwind } = 19,
        Intrinsic { callee: CalleeId, args: Range, dest: Option<PlaceId>, next: Option<Block>, unwind: Unwind } = 20,
        Assert { cond: Operand, expected: bool, kind: AssertKind, msg: Range, next: Block, unwind: Unwind } = 21,
        Assume(cond: Operand) = 22,
        RefineCheck { cond: Operand, next: Block, unwind: Unwind } = 23,
        SetDiscriminant { place: PlaceId, variant: u32 } = 24,
        Cancelled = 25,
        Terminate = 26,
        FakeRead(place: PlaceId) = 27,
        Deinit(place: PlaceId) = 28,
        Defer(block: Block) = 29,
        TailCall { callee: CalleeId, args: Range } = 30,
    }
}

impl StmtKind {
    pub const fn is_terminator(self) -> bool {
        matches!(
            self,
            Self::DropPlace { .. } | Self::DropWith { .. } | Self::CallPoly { .. }
                | Self::Suspend { .. } | Self::SwitchInt { .. } | Self::Goto(_)
                | Self::Return | Self::Resume | Self::Unreachable | Self::InlineAsm { .. }
                | Self::Intrinsic { .. } | Self::Assert { .. } | Self::RefineCheck { .. }
                | Self::Cancelled | Self::Terminate | Self::TailCall { .. }
        )
    }
}

wire_struct! {
    /// Byte positions relative to the owning item.
    #[derive(Default)]
    pub struct Span { lo: u32, hi: u32 }
}

wire_struct! {
    pub struct Statement { kind: StmtKind, span: Span }
}

wire_enum! {
    pub enum BlockKind { Normal = 0, Cleanup = 1, Catch = 2, Terminate = 3 }
}

wire_struct! {
    pub struct BlockDecl { stmts: Range, kind: BlockKind }
}

wire_struct! {
    pub struct SwitchCase { value: u128, target: Block }
}

wire_struct! {
    pub struct LoanDecl { place: PlaceId, kind: BorrowKind, origin: u32, statement: u32 }
}

wire_struct! {
    pub struct Subset { statement: u32, from: u32, into: u32 }
}

blaze_format::record! {
    /// Global identity and metadata for a record-local ItemId.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct RefEntry: 1 {
        pub key: [u32; 4],
        pub name_start: u32,
        pub name_end: u32,
        pub arity: u32,
        pub kind: u16,
        pub flags: u16,
    }
}

pub mod ref_kind {
    pub const FN: u16 = 0;
    pub const METHOD: u16 = 1;
    pub const INTRINSIC: u16 = 2;
    pub const STATIC: u16 = 3;
    pub const CONST: u16 = 4;
    pub const ADT: u16 = 5;
    pub const TRAIT: u16 = 6;
    pub const OPAQUE: u16 = 7;
    pub const FOREIGN: u16 = 8;
    pub const CLOSURE_OWNER: u16 = 9;
    pub const COROUTINE_OWNER: u16 = 10;
}

pub mod ref_flags {
    pub const IS_EXTERN: u16 = 1 << 0;
    pub const IS_THREAD_LOCAL: u16 = 1 << 1;
    pub const HAS_CONST_VALUE: u16 = 1 << 2;
    pub const IS_TRACK_CALLER: u16 = 1 << 3;
    pub const ALL: u16 = IS_EXTERN | IS_THREAD_LOCAL | HAS_CONST_VALUE | IS_TRACK_CALLER;
}

impl RefEntry {
    pub const fn new(
        key: blaze_ids::Fingerprint,
        name: Range,
        arity: u32,
        kind: u16,
        flags: u16,
    ) -> Self {
        Self {
            key: split_wide(key.0),
            name_start: name.start,
            name_end: name.end,
            arity,
            kind,
            flags,
        }
    }

    pub const fn fingerprint(self) -> blaze_ids::Fingerprint {
        blaze_ids::Fingerprint(join_wide(self.key))
    }
}

blaze_format::record! {
    /// An embedded local item, with its nested record in the body's byte column.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct LocalItemEntry: 1 {
        pub item: u32,
        pub body_start: u32,
        pub body_end: u32,
    }
}

// One column declaration drives both the in-memory and persisted body types.
macro_rules! body_columns {
    ($m:ident) => {
        $m! {
            locals: LocalDecl => 8,
            places: Place => 14,
            consts: ConstDecl => 6,
            callees: Callee => 4,
            blocks: BlockDecl => 3,
            statements: Statement => 16,
            operands: Operand => 2,
            asm_outputs: Option<PlaceId> => 2,
            cases: SwitchCase => 5,
            loans: LoanDecl => 4,
            subsets: Subset => 3,
        }
    };
}

macro_rules! define_body {
    ($($column:ident: $ty:ty => $width:literal,)*) => {
        /// Incremental construction of flat Stage A tables.
        #[blaze::linear]
        pub struct AirBodyBuilder {
            pub tys: PortableTys,
            pub lir: AirLirMeta,
            pub metadata: ItemMetadata,
            pub flags: u32,
            pub origins: u32,
            pub refs: Vec<RefEntry>,
            pub local_items: Vec<LocalItemEntry>,
            pub data: Vec<u8>,
            $(pub $column: Vec<$ty>,)*
        }

        impl AirBodyBuilder {
            pub fn new(tys: PortableTys) -> Self {
                Self {
                    tys,
                    lir: AirLirMeta::default(),
                    metadata: ItemMetadata::default(),
                    flags: 0,
                    origins: 0,
                    refs: Vec::new(),
                    local_items: Vec::new(),
                    data: Vec::new(),
                    $($column: Vec::new(),)*
                }
            }

            pub fn finish(self) -> AirBody {
                AirBody { body: self, verified: false }
            }

            /// Borrow the builder's columns in logical statement order, before verification.
            pub fn as_lowering<'a>(&'a self, stmt_order: Option<&'a [u32]>) -> LoweringView<'a> {
                LoweringView { stmt_order, ..LoweringView::from_air_body_view(self.view()) }
            }
        }

        impl DropWith<Alloc<'_>> for AirBodyBuilder {
            fn drop_with(self, alloc: Alloc<'_>) {
                self.tys.drop_with(alloc);
                self.lir.drop_with(alloc);
                self.refs.drop_with(alloc);
                self.local_items.drop_with(alloc);
                self.data.drop_with(alloc);
                $(self.$column.drop_with(alloc);)*
            }
        }

        #[derive(Clone, Copy, Debug)]
        pub struct AirBodyView<'a> {
            pub tys: PortableTysView<'a>,
            pub lir: LirTablesView<'a>,
            pub metadata: ItemMetadata,
            pub flags: u32,
            pub origins: u32,
            pub refs: &'a [RefEntry],
            pub local_items: &'a [LocalItemEntry],
            pub data: &'a [u8],
            $(pub $column: &'a [$ty],)*
        }

        /// Borrowed Stage A columns. Statement references (including loans) are logical.
        #[derive(Clone, Copy, Debug)]
        pub struct LoweringView<'a> {
            pub tys: PortableTysView<'a>,
            pub lir: LirTablesView<'a>,
            pub metadata: ItemMetadata,
            pub flags: u32,
            pub origins: u32,
            pub refs: &'a [RefEntry],
            pub local_items: &'a [LocalItemEntry],
            pub data: &'a [u8],
            /// Logical to physical permutation. Omit for canonical storage.
            pub stmt_order: Option<&'a [u32]>,
            $(pub $column: &'a [$ty],)*
        }

        impl<'a> LoweringView<'a> {
            pub fn from_air_body_view(view: AirBodyView<'a>) -> Self {
                Self {
                    tys: view.tys,
                    lir: view.lir,
                    metadata: view.metadata,
                    flags: view.flags,
                    origins: view.origins,
                    refs: view.refs,
                    local_items: view.local_items,
                    data: view.data,
                    stmt_order: None,
                    $($column: view.$column,)*
                }
            }

            fn columns(self) -> Columns<'a> {
                Columns {
                    stmt_order: self.stmt_order,
                    tys: self.tys,
                    lir: self.lir,
                    metadata: self.metadata,
                    flags: self.flags,
                    origins: self.origins,
                    refs: self.refs,
                    local_items: self.local_items,
                    data: self.data,
                    $($column: Rows::Typed(self.$column),)*
                }
            }
        }

        impl AirBodyBuilder {
            fn view(&self) -> AirBodyView<'_> {
                AirBodyView {
                    tys: self.tys.view(),
                    lir: self.lir.view(),
                    metadata: self.metadata,
                    flags: self.flags,
                    origins: self.origins,
                    refs: &self.refs,
                    local_items: &self.local_items,
                    data: &self.data,
                    $($column: &self.$column,)*
                }
            }
        }

        #[derive(Clone, Copy)]
        struct Columns<'a> {
            stmt_order: Option<&'a [u32]>,
            tys: PortableTysView<'a>,
            lir: LirTablesView<'a>,
            metadata: ItemMetadata,
            flags: u32,
            origins: u32,
            refs: &'a [RefEntry],
            local_items: &'a [LocalItemEntry],
            data: &'a [u8],
            $($column: Rows<'a, $ty, $width>,)*
        }

        /// A Stage A record whose tables have been checked, borrowed in place.
        #[derive(Clone, Copy)]
        pub struct OpenAirBody<'a>(Columns<'a>);

        impl<'a> OpenAirBody<'a> {
            pub fn tys(self) -> PortableTysView<'a> { self.0.tys }
            pub fn lir(self) -> LirTablesView<'a> { self.0.lir }
            pub fn metadata(self) -> ItemMetadata { self.0.metadata }
            pub fn flags(self) -> u32 { self.0.flags }
            pub fn origins(self) -> u32 { self.0.origins }
            pub fn refs(self) -> &'a [RefEntry] { self.0.refs }
            pub fn local_items(self) -> &'a [LocalItemEntry] { self.0.local_items }
            pub fn data(self) -> &'a [u8] { self.0.data }
            $(pub fn $column(self) -> impl ExactSizeIterator<Item = $ty> + 'a {
                let rows = self.0.$column;
                CheckedRows { rows, remaining: 0..rows.len() }
            })*
        }
    };
}

/// Owned Stage A body. Verification returns a borrow so editing and proof cannot overlap.
#[blaze::linear]
pub struct AirBody {
    body: AirBodyBuilder,
    verified: bool,
}

body_columns!(define_body);

impl DropWith<Alloc<'_>> for AirBody {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.body.drop_with(alloc);
    }
}

impl AirBody {
    /// Validate the owned columns once before sharing borrowed verification proofs.
    pub fn check(&mut self) -> Result<(), BodyError> {
        self.verify()?;
        self.verified = true;
        Ok(())
    }

    pub fn verify(&self) -> Result<VerifiedAirBody<'_>, BodyError> {
        if !self.verified {
            self.body.as_lowering(None).columns().verify(None)?;
        }
        Ok(VerifiedAirBody(self))
    }
}

#[derive(Clone, Copy)]
pub struct VerifiedAirBody<'a>(&'a AirBody);

impl<'a> VerifiedAirBody<'a> {
    pub fn view(self) -> AirBodyView<'a> {
        self.0.body.view()
    }

    pub fn as_lowering(&self) -> VerifiedLowering<'a> {
        VerifiedLowering(self.0.body.as_lowering(None))
    }

    pub fn tys(self) -> &'a PortableTys {
        &self.0.body.tys
    }
}

/// The flag marks continuations where the terminator defines its result, killing
/// the previous value for liveness. Cleanup and cancellation keep the old value.
/// A malformed switch range emits no edges. Verify before using for dataflow.
pub fn air_stmt_succs(switch_cases: &[SwitchCase], stmt: StmtKind, mut f: impl FnMut(u32, bool)) {
    match stmt {
        StmtKind::Goto(next) => f(next.0, false),
        StmtKind::SwitchInt { cases, otherwise, .. } => {
            let Some(rows) = switch_cases.get(cases.range()) else { return };
            for case in rows {
                f(case.target.0, false);
            }
            f(otherwise.0, false);
        }
        StmtKind::DropPlace { next, unwind, .. }
        | StmtKind::DropWith { next, unwind, .. }
        | StmtKind::Assert { next, unwind, .. }
        | StmtKind::RefineCheck { next, unwind, .. } => {
            f(next.0, false);
            match unwind {
                Unwind::Cleanup(b) => f(b.0, false),
                Unwind::Continue | Unwind::Unreachable | Unwind::Terminate => {}
            }
        }
        StmtKind::CallPoly { next, unwind, .. }
        | StmtKind::Intrinsic { next, unwind, .. }
        | StmtKind::InlineAsm { next, unwind, .. } => {
            if let Some(next) = next {
                f(next.0, true);
            }
            match unwind {
                Unwind::Cleanup(b) => f(b.0, false),
                Unwind::Continue | Unwind::Unreachable | Unwind::Terminate => {}
            }
        }
        StmtKind::Suspend { resume, drop, .. } => {
            f(resume.0, true);
            f(drop.0, false);
        }
        StmtKind::Nop
        | StmtKind::Assign { .. }
        | StmtKind::BorrowPlace { .. }
        | StmtKind::TwoPhaseActivate(_)
        | StmtKind::LoadPlace { .. }
        | StmtKind::StorePlace { .. }
        | StmtKind::MovePlace { .. }
        | StmtKind::StorageLive(_)
        | StmtKind::StorageDead(_)
        | StmtKind::MakeClosure { .. }
        | StmtKind::Return
        | StmtKind::Resume
        | StmtKind::Unreachable
        | StmtKind::Assume(_)
        | StmtKind::SetDiscriminant { .. }
        | StmtKind::Cancelled
        | StmtKind::Terminate
        | StmtKind::FakeRead(_)
        | StmtKind::Deinit(_)
        | StmtKind::Defer(_)
        | StmtKind::TailCall { .. } => {}
    }
}

/// Optional facts collected while building the same body. Leave unknown facts unset.
#[derive(Clone, Copy, Debug, Default)]
pub struct LoweringHints<'a> {
    /// A DropPlace or DropWith statement occurs.
    pub has_drop: Option<bool>,
    /// At least one block is not Normal.
    pub has_landing: Option<bool>,
    /// A Suspend or Cancelled statement occurs.
    pub has_suspend: Option<bool>,
    /// First Suspend or Cancelled span in logical statement order.
    pub first_suspend_span: Option<Span>,
    /// First parentless place in column order for each local, indexed by local.
    pub root_places: Option<&'a [Option<PlaceId>]>,
}

impl<'a> LoweringView<'a> {
    pub fn stmt_len(&self) -> usize {
        self.statements.len()
    }

    /// Out-of-domain accesses yield an unreachable statement with an invalid span.
    pub fn statement_at(&self, index: usize) -> &'a Statement {
        const INVALID: Statement = Statement {
            kind: StmtKind::Unreachable,
            span: Span { lo: u32::MAX, hi: 0 },
        };
        if index >= self.statements.len() {
            return &INVALID;
        }
        physical_index(self.stmt_order, index)
            .and_then(|physical| self.statements.get(physical))
            .unwrap_or(&INVALID)
    }

    /// An unknown operand yields the out-of-domain type handle u32::MAX.
    pub fn operand_ty(&self, op: &Operand) -> AirTy {
        match *op {
            Operand::Copy(place) | Operand::Move(place) => self.places.get(place.index()).map(|row| row.ty),
            Operand::Const(id) => self.consts.get(id.index()).map(|row| row.ty),
        }.unwrap_or(AirTy(u32::MAX))
    }
}

fn physical_index(order: Option<&[u32]>, index: usize) -> Option<usize> {
    match order {
        Some(order) => Some(idx(*order.get(index)?)),
        None => Some(index),
    }
}

/// A borrowed lowering input checked by the Stage A verifier.
#[derive(Clone, Copy)]
pub struct VerifiedLowering<'a>(LoweringView<'a>);

impl<'a> VerifiedLowering<'a> {
    pub fn view(&self) -> LoweringView<'a> {
        self.0
    }

    pub fn tys(&self) -> PortableTysView<'a> {
        self.0.tys
    }

    /// Only wire-backed types need scratch storage for the layout callback API.
    ///
    /// # Panics
    /// Copying wire columns with `Vec::from_slice` panics on allocation failure.
    /// The callback requires a complete table and supplies the only return value
    /// of type `R`, so this API cannot propagate an allocation error.
    pub fn with_tys<R>(&self, scratch: Alloc<'_>, f: impl FnOnce(&PortableTys) -> R) -> R {
        if let Some(owner) = self.0.tys.owner {
            return f(owner);
        }
        let tys = with alloc = scratch { self.0.tys.materialize() };
        let guard = blaze_own::LinearGuard::new(tys, |tys: PortableTys| tys.drop_with(scratch));
        f(&guard)
    }
}

/// Verify without allocation, checking large permutations in bounded windows.
pub fn verify_lowering<'a>(view: LoweringView<'a>) -> Result<VerifiedLowering<'a>, BodyError> {
    view.columns().verify(None)?;
    Ok(VerifiedLowering(view))
}

/// Check even large permutations in one pass using one scratch bit per statement.
pub fn verify_lowering_in<'a>(
    view: LoweringView<'a>,
    scratch: Alloc<'_>,
) -> Result<VerifiedLowering<'a>, BodyError> {
    view.columns().verify(Some(scratch))?;
    Ok(VerifiedLowering(view))
}

#[derive(Clone, Copy)]
enum Rows<'a, T, const N: usize> {
    Typed(&'a [T]),
    Wire(&'a [[u32; N]]),
}

impl<T: Wire, const N: usize> Rows<'_, T, N> {
    fn len(self) -> usize {
        match self {
            Self::Typed(rows) => rows.len(),
            Self::Wire(rows) => rows.len(),
        }
    }

    fn get(self, index: usize) -> Option<T> {
        match self {
            Self::Typed(rows) => rows.get(index).copied(),
            Self::Wire(rows) => {
                let mut words = rows.get(index)?.iter().copied();
                let row = T::read(&mut words)?;
                words.all(|word| word == 0).then_some(row)
            }
        }
    }
}

// Only constructed after every row has decoded, over the same immutable slices.
struct CheckedRows<'a, T, const N: usize> {
    rows: Rows<'a, T, N>,
    remaining: core::ops::Range<usize>,
}

impl<T: Wire, const N: usize> Iterator for CheckedRows<'_, T, N> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.rows.get(self.remaining.next()?)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.remaining.size_hint()
    }
}

impl<T: Wire, const N: usize> ExactSizeIterator for CheckedRows<'_, T, N> {}

fn write_words<T: Wire, const N: usize>(row: T) -> [u32; N] {
    let mut words = [0; N];
    row.write(&mut WordWriter(&mut words));
    words
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyColumn {
    Types,
    TypeLists,
    Refs,
    LocalItems,
    Locals,
    Places,
    Constants,
    Callees,
    Blocks,
    Statements,
    Operands,
    AsmOutputs,
    Cases,
    Loans,
    Subsets,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyError {
    Scratch(blaze_own::AllocFailure),
    LocalFormat { index: usize, at: Option<u64>, what: &'static str },
    StageFlags(u32),
    Metadata,
    MissingEntry,
    BadRow { column: BodyColumn, index: u32 },
}

impl core::fmt::Display for BodyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Scratch(error) => write!(f, "Stage A statement permutation scratch allocation: {error}"),
            Self::LocalFormat { index, at, what } => {
                write!(f, "invalid Stage A local item {index}")?;
                if let Some(offset) = at {
                    write!(f, " at byte {offset}")?;
                }
                write!(f, ": {what}")
            }
            Self::StageFlags(flags) => write!(f, "invalid Stage A flags {flags:#x}"),
            Self::Metadata => f.write_str("invalid Stage A metadata or record layout"),
            Self::MissingEntry => f.write_str("Stage A body requires a return local and entry block"),
            Self::BadRow { column, index } => write!(f, "invalid Stage A {column:?} row {index}"),
        }
    }
}

impl core::error::Error for BodyError {}

fn bad_row(column: BodyColumn, index: usize) -> BodyError {
    BodyError::BadRow { column, index: u32::try_from(index).unwrap_or(u32::MAX) }
}

fn verify_rows<T: Wire, const N: usize>(
    rows: Rows<'_, T, N>,
    column: BodyColumn,
    mut valid: impl FnMut(usize, T) -> bool,
) -> Result<(), BodyError> {
    for index in 0..rows.len() {
        let row = rows.get(index).ok_or_else(|| bad_row(column, index))?;
        if !valid(index, row) {
            return Err(bad_row(column, index));
        }
    }
    Ok(())
}

impl PortableTy {
    fn children_valid(
        self,
        ty: impl Fn(AirTy) -> bool,
        mut list: impl FnMut(Range) -> bool,
        item: impl Fn(ItemId) -> bool,
    ) -> bool {
        use PortableTy::*;
        match self {
            SharedRef(t) | MutRef(t) | RawConst(t) | RawMut(t) | OutRef(t) | Slice(t)
            | Array(t, _) | Secret(t) => ty(t),
            ArrayGeneric(t, n) => ty(t) && ty(n),
            ConstValue { ty: value_ty, .. } => ty(value_ty),
            Future { env, output, .. } => ty(env) && ty(output),
            Tuple(args) | Union(args) | DynTrait(args) | Record { fields: args, .. } => list(args),
            Pattern { base, members } => ty(base) && list(members),
            Adt { item: id, args } | FnDef { item: id, args } | Opaque { item: id, args }
            | ExTrait { item: id, args } | Closure { item: id, args, .. }
            | Coroutine { item: id, args, .. } => item(id) && list(args),
            Alias { item: id, member, args } => item(id) && item(member) && list(args),
            ExProjection { item: id, args, term } => item(id) && list(args) && ty(term),
            ExAuto(id) | Foreign(id) => item(id),
            FnPtr { sig, .. } => list(sig) && !sig.is_empty(),
            Unit | Bool | Char | Never | I8 | I16 | I32 | I64 | I128 | Isize | U8 | U16
            | U32 | U64 | U128 | Usize | F16 | F32 | F64 | F128 | Str | Param(_)
            | ConstParam(_) | Capability(_) => true,
            BitInt { bits, .. } => (1..=127).contains(&bits) && !matches!(bits, 8 | 16 | 32 | 64),
        }
    }
}

// Equal length, in-range and injective implies a permutation. Windowing bounds
// stack usage when callers do not have an allocator.
fn verify_order(order: &[u32], len: usize, scratch: Option<Alloc<'_>>) -> Result<(), BodyError> {
    if len > MAX_RECORD_BYTES / size_of::<[u32; 16]>() {
        return Err(BodyError::Metadata);
    }
    if order.len() != len {
        return Err(bad_row(BodyColumn::Statements, order.len().min(len)));
    }
    const WORDS: usize = 128;
    let words = len / 64 + usize::from(len % 64 != 0);
    let valid = if let Some(alloc) = scratch.filter(|_| words > WORDS) {
        let mut seen = blaze_own::LinearGuard::new(Vec::new(), |v: Vec<u64>| v.drop_with(alloc));
        let filled = with alloc = alloc {
            seen.try_extend_from_iter(core::iter::repeat(0u64).take(words))
        };
        filled.map_err(BodyError::Scratch)?;
        valid_order_prefix(order, len, 0, &mut seen)
    } else {
        // An earlier logical duplicate can belong to a later physical window.
        // Report the same first invalid row with and without scratch.
        let mut prefix = len;
        for start in (0..len).step_by(WORDS * 64) {
            let window = order.get(..prefix).ok_or(BodyError::Metadata)?;
            prefix = valid_order_prefix(window, len, start, &mut [0u64; WORDS]);
            if prefix <= 1 {
                break;
            }
        }
        prefix
    };
    if valid != len {
        return Err(bad_row(BodyColumn::Statements, valid));
    }
    Ok(())
}

fn valid_order_prefix(order: &[u32], len: usize, start: usize, seen: &mut [u64]) -> usize {
    for (logical, &physical) in order.iter().enumerate() {
        let index = idx(physical);
        if index >= len {
            return logical;
        }
        let Some(offset) = index.checked_sub(start) else { continue };
        let Some(word) = seen.get_mut(offset / 64) else { continue };
        let bit = 1u64 << (offset % 64);
        if *word & bit != 0 {
            return logical;
        }
        *word |= bit;
    }
    order.len()
}

impl Columns<'_> {
    fn statement_at(&self, logical: usize) -> Option<Statement> {
        if logical >= self.statements.len() {
            return None;
        }
        self.statements.get(physical_index(self.stmt_order, logical)?)
    }

    fn verify(self, scratch: Option<Alloc<'_>>) -> Result<(), BodyError> {
        self.encoded_layout().ok_or(BodyError::Metadata)?;
        let mut work = MAX_VALIDATION_WORK;
        self.verify_rows_and_edges(scratch, &mut work)?;
        verify_local_items(self.data, self.local_items)
    }

    fn verify_rows_and_edges(self, scratch: Option<Alloc<'_>>, work: &mut usize) -> Result<(), BodyError> {
        if self.tys.owner.is_some_and(|owner| owner.failed)
            || self.tys.len() > MAX_TYPE_ROWS
            || self.tys.lists.len() > MAX_LIST_ROWS
            || self.tys.const_bits.len() > MAX_TYPE_ROWS
            || self.origins > 1 << 20
        {
            return Err(BodyError::Metadata);
        }
        if let Some(order) = self.stmt_order {
            verify_order(order, self.statements.len(), scratch)?;
        }
        if self.flags & !(record_flags::ALL & !record_flags::STAGE_B) != 0 {
            return Err(BodyError::StageFlags(self.flags));
        }
        let repr = self.metadata.repr;
        if self.metadata.blaze & !blaze_flags::ALL != 0 || repr.flags & !repr_flags::ALL != 0
            || (repr.align != 0 && !repr.align.is_power_of_two())
            || (repr.packed != 0 && !repr.packed.is_power_of_two())
        {
            return Err(BodyError::Metadata);
        }
        if self.locals.len() == 0 || self.blocks.len() == 0 {
            return Err(BodyError::MissingEntry);
        }
        if !valid_lir_with_budget(self.lir, work) || !self.valid_asm_references() {
            return Err(BodyError::Metadata);
        }
        let item = |id: ItemId| id.index() < self.refs.len();
        let ty = |id: AirTy| id.index() < self.tys.len();
        let local = |id: Local| id.index() < self.locals.len();
        let place = |id: PlaceId| id.index() < self.places.len();
        let mut name = |r: Range| {
            self.data.get(r.range()).is_some_and(|s| charge(work, s.len()) && core::str::from_utf8(s).is_ok())
        };
        let mut previous_key = None;
        for (index, entry) in self.refs.iter().enumerate() {
            if !name(Range { start: entry.name_start, end: entry.name_end })
                || !matches!(entry.kind, ref_kind::FN | ref_kind::METHOD | ref_kind::INTRINSIC
                    | ref_kind::STATIC | ref_kind::CONST | ref_kind::ADT | ref_kind::TRAIT
                    | ref_kind::OPAQUE | ref_kind::FOREIGN | ref_kind::CLOSURE_OWNER
                    | ref_kind::COROUTINE_OWNER)
                || entry.flags & !ref_flags::ALL != 0
                || entry.flags & ref_flags::IS_THREAD_LOCAL != 0 && entry.kind != ref_kind::STATIC
                || previous_key.is_some_and(|key| key >= entry.fingerprint().0)
            {
                return Err(bad_row(BodyColumn::Refs, index));
            }
            previous_key = Some(entry.fingerprint().0);
        }
        let mut previous_item = None;
        let mut last_body_end = 0;
        for (index, entry) in self.local_items.iter().enumerate() {
            if !item(ItemId(entry.item))
                || entry.body_start < last_body_end
                || entry.body_start >= entry.body_end
                || idx(entry.body_start) % blaze_format::ALIGN != 0
                || idx(entry.body_end) > self.data.len()
                || previous_item.is_some_and(|id| id >= entry.item)
            {
                return Err(bad_row(BodyColumn::LocalItems, index));
            }
            previous_item = Some(entry.item);
            last_body_end = entry.body_end;
        }
        for (index, &id) in self.tys.lists.iter().enumerate() {
            if !ty(AirTy(id)) {
                return Err(bad_row(BodyColumn::TypeLists, index));
            }
        }
        for (index, &words) in self.tys.nodes.iter().enumerate() {
            let Some(node) = decode_ty(words) else {
                return Err(bad_row(BodyColumn::Types, index));
            };
            let before = |id: AirTy| id.index() < index;
            if let PortableTy::ConstValue { bits, .. } = node {
                if self.tys.const_bits(bits).is_none() {
                    return Err(bad_row(BodyColumn::Types, index));
                }
            }
            if let PortableTy::ArrayGeneric(_, length) = node {
                if !matches!(self.tys.get(length), Some(PortableTy::ConstParam(_) | PortableTy::ConstValue { .. })) {
                    return Err(bad_row(BodyColumn::Types, index));
                }
            }
            if !node.children_valid(before, |r| self.tys.list(r).is_some_and(|mut list| {
                charge(work, list.len().saturating_mul(size_of::<u32>())) && list.all(before)
            }), item) {
                return Err(bad_row(BodyColumn::Types, index));
            }
        }
        let mut params_finished = false;
        verify_rows(self.locals, BodyColumn::Locals, |index, row| {
            if !ty(row.ty) || !row.drop_context.map_or(true, |cx| local(cx.binding)) {
                return false;
            }
            if index == 0 {
                return row.kind == LocalKind::Return;
            }
            match row.kind {
                LocalKind::Return => false,
                LocalKind::Param(param) => {
                    !params_finished && idx(param) == index - 1
                }
                LocalKind::Var(_) | LocalKind::Temp(_) => {
                    params_finished = true;
                    true
                }
                LocalKind::DropFlag(id) => {
                    params_finished = true;
                    local(id) && id.index() != index && self.tys.get(row.ty) == Some(PortableTy::Bool)
                }
            }
        })?;
        verify_rows(self.places, BodyColumn::Places, |index, row| {
            let Some(root_local) = self.locals.get(row.local.index()) else { return false; };
            if !ty(row.ty) {
                return false;
            }
            match (row.parent, row.projection) {
                (None, None) => row.ty == root_local.ty,
                (Some(parent), Some(projection)) => {
                    if parent.index() >= index { return false; }
                    let Some(base) = self.places.get(parent.index()) else { return false };
                    base.local == row.local && self.projection(base.ty, projection, row.ty)
                }
                (None, Some(_)) | (Some(_), None) => false,
            }
        })?;
        verify_rows(self.consts, BodyColumn::Constants, |_, row| {
            ty(row.ty) && match row.kind {
                ConstKind::Bytes(bytes) => bytes.fits(self.data.len()),
                ConstKind::CStr(bytes) => self.data.get(bytes.range()).is_some_and(|data| {
                    charge(work, data.len()) && data.split_last().is_some_and(|(last, interior)| *last == 0 && !interior.contains(&0))
                }),
                ConstKind::Item { item: id, args } | ConstKind::FnItem { item: id, args } => {
                    item(id) && args.fits(self.tys.lists.len())
                }
                ConstKind::StaticAddr(id) => self.refs.get(id.index())
                    .is_some_and(|entry| entry.kind == ref_kind::STATIC),
                ConstKind::Scalar { .. }
                | ConstKind::Promoted(_)
                | ConstKind::Anon(_)
                | ConstKind::Param(_) => true,
            }
        })?;
        verify_rows(self.callees, BodyColumn::Callees, |_, callee| {
            match callee {
                Callee::FnItem { item: id, args } | Callee::Method { item: id, args }
                | Callee::Intrinsic { item: id, args } => item(id) && args.fits(self.tys.lists.len()),
                Callee::Value(op) | Callee::WitnessMethod { witness: op, .. } => self.operand(op),
            }
        })?;
        verify_rows(self.operands, BodyColumn::Operands, |_, op| self.operand(op))?;
        verify_rows(self.asm_outputs, BodyColumn::AsmOutputs, |_, output| output.map_or(true, place))?;
        verify_rows(self.cases, BodyColumn::Cases, |_, case| self.block(case.target))?;
        verify_rows(self.loans, BodyColumn::Loans, |index, loan| {
            place(loan.place)
                && loan.origin < self.origins
                && self.statement_at(idx(loan.statement)).is_some_and(|row| {
                    matches!(
                        row.kind,
                        StmtKind::BorrowPlace { place, kind, loan: id, .. }
                            if place == loan.place && kind == loan.kind && idx(id) == index
                    )
                })
        })?;
        verify_rows(self.subsets, BodyColumn::Subsets, |_, subset| {
            idx(subset.statement) < self.statements.len()
                && subset.from < self.origins
                && subset.into < self.origins
        })?;
        let mut end = 0;
        verify_rows(self.blocks, BodyColumn::Blocks, |index, block| {
            if block.stmts.start != end || block.stmts.is_empty()
                || !block.stmts.fits(self.statements.len())
                || index == 0 && block.kind != BlockKind::Normal
            {
                return false;
            }
            end = block.stmts.end;
            true
        })?;
        if idx(end) != self.statements.len() {
            return Err(bad_row(BodyColumn::Statements, idx(end)));
        }
        for index in 0..self.blocks.len() {
            let block = self.blocks.get(index).ok_or_else(|| bad_row(BodyColumn::Blocks, index))?;
            for statement in block.stmts.range() {
                let row = self.statement_at(statement)
                    .ok_or_else(|| bad_row(BodyColumn::Statements, statement))?;
                if row.span.lo > row.span.hi
                    || row.kind.is_terminator() != (statement + 1 == idx(block.stmts.end))
                    || !self.statement(block.stmts, statement, row.kind, work)
                {
                    return Err(bad_row(BodyColumn::Statements, statement));
                }
            }
        }
        Ok(())
    }

    // Check facts carried by portable types here. ADT field layouts and
    // unresolved generic lengths are supplied later by the layout callback.
    fn projection(&self, base: AirTy, projection: Proj, result: AirTy) -> bool {
        let Some(parent) = self.tys.get(base) else { return false };
        let element_matches = || {
            if let PortableTy::Array(elem, _) | PortableTy::ArrayGeneric(elem, _) | PortableTy::Slice(elem) = parent {
                return elem == result;
            }
            true
        };
        match projection {
            Proj::Index(id) => id.index() < self.locals.len() && element_matches(),
            Proj::ConstIndex { offset, min_length, from_end } => {
                let valid = if from_end { offset != 0 && offset <= min_length } else { offset < min_length };
                valid && element_matches()
                    && !matches!(parent, PortableTy::Array(_, len) if len < u64::from(min_length))
            }
            Proj::Subslice { from, to, from_end } => {
                if let PortableTy::Array(elem, _) | PortableTy::ArrayGeneric(elem, _) = parent {
                    // Stage B resolves generic lengths through storage_layout.
                    // Array lengths are u64 even though each trim is u32.
                    let count = if let PortableTy::Array(_, len) = parent {
                        let end = if from_end { len.checked_sub(u64::from(to)) } else { Some(u64::from(to)) };
                        let Some(n) = end.filter(|&n| n <= len).and_then(|n| n.checked_sub(u64::from(from)))
                        else { return false };
                        Some(n)
                    } else if from_end {
                        None
                    } else {
                        let Some(n) = to.checked_sub(from) else { return false };
                        Some(u64::from(n))
                    };
                    let Some(output) = self.tys.get(result) else { return false };
                    if let PortableTy::Array(t, n) = output {
                        return t == elem && (count.is_none() || count == Some(n));
                    }
                    return matches!(output, PortableTy::ArrayGeneric(t, _) if t == elem);
                }
                if matches!(parent, PortableTy::Slice(_) | PortableTy::Str) && self.tys.get(result) != Some(parent) {
                    return false;
                }
                if from_end { from.checked_add(to).is_some() } else { from <= to }
            }
            Proj::Field(field) => {
                if let PortableTy::Tuple(fields) | PortableTy::Record { fields, .. } = parent {
                    return self.tys.list(fields).and_then(|mut tys| tys.nth(idx(field))) == Some(result);
                }
                true
            }
            Proj::Downcast(variant) => !matches!(parent, PortableTy::Union(members) if variant >= members.len()),
            Proj::Deref => {
                if let PortableTy::SharedRef(t) | PortableTy::MutRef(t) | PortableTy::OutRef(t)
                    | PortableTy::RawConst(t) | PortableTy::RawMut(t) = parent
                {
                    return t == result;
                }
                true
            }
            Proj::Fields(_) | Proj::DerefBox => true,
        }
    }

    fn operand(self, operand: Operand) -> bool {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => place.index() < self.places.len(),
            Operand::Const(id) => id.index() < self.consts.len(),
        }
    }

    fn block(self, block: Block) -> bool {
        block.index() < self.blocks.len()
    }

    fn unwind(self, unwind: Unwind) -> bool {
        match unwind {
            Unwind::Cleanup(block) => self.blocks.get(block.index())
                .is_some_and(|row| row.kind != BlockKind::Normal),
            Unwind::Continue | Unwind::Unreachable | Unwind::Terminate => true,
        }
    }

    fn value(self, value: Value) -> bool {
        let place = |id: PlaceId| id.index() < self.places.len();
        let ty = |id: AirTy| id.index() < self.tys.len();
        match value {
            Value::Use(op) | Value::Unary { operand: op, .. } => self.operand(op),
            Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                self.operand(lhs) && self.operand(rhs)
            }
            Value::RawAddress { place: id, .. } | Value::Len(id) | Value::Discriminant(id) => place(id),
            Value::Cast { operand, ty: id, .. } => self.operand(operand) && ty(id),
            Value::Aggregate { ty: id, operands, .. } => ty(id) && operands.fits(self.operands.len()),
            Value::Repeat { operand, count } => self.operand(operand) && count.index() < self.consts.len(),
            Value::SizeOf(id) | Value::AlignOf(id) => ty(id),
            Value::ThreadLocalAddr(id) => self.consts.get(id.index()).is_some_and(|constant| {
                let ConstKind::StaticAddr(item) = constant.kind else { return false };
                self.refs.get(item.index()).is_some_and(|entry| {
                    entry.kind == ref_kind::STATIC && entry.flags & ref_flags::IS_THREAD_LOCAL != 0
                })
            }),
            Value::OffsetOf { ty: id, fields } => ty(id) && fields.fits(self.data.len())
                && !fields.is_empty() && fields.len() % 4 == 0,
            Value::FormatArgs { args, .. } => args.fits(self.operands.len()),
        }
    }

    fn valid_asm_references(&self) -> bool {
        for piece in self.lir.asm_pieces {
            if piece.kind == ASM_CONST_PIECE && !self.consts.get(idx(piece.a)).is_some_and(|row| {
                matches!(row.kind, ConstKind::Scalar { .. } | ConstKind::Item { .. }
                    | ConstKind::Anon(_) | ConstKind::Param(_))
            }) {
                return false;
            }
        }
        self.lir.asm_operands.iter().all(|reg| {
            let Some(kind) = AsmOperandKind::from_byte(reg.kind) else { return false };
            if kind != AsmOperandKind::Sym {
                return kind != AsmOperandKind::Label && reg.aux == 0;
            }
            let Some(reference) = self.lir.refs.get(idx(reg.aux)) else { return false };
            match RefKind::from_word(reference.kind) {
                Some(RefKind::Func) => matches!(self.callees.get(idx(reference.place)),
                    Some(Callee::FnItem { .. } | Callee::Method { .. })),
                Some(RefKind::Static) => self.refs.get(idx(reference.place))
                    .is_some_and(|item| item.kind == ref_kind::STATIC
                        && item.flags & ref_flags::IS_THREAD_LOCAL == 0),
                Some(RefKind::Tls | RefKind::Data | RefKind::Vtable) | None => false,
            }
        })
    }

    fn statement(self, stmts: Range, index: usize, stmt: StmtKind, work: &mut usize) -> bool {
        let place = |id: PlaceId| id.index() < self.places.len();
        let local = |id: Local| id.index() < self.locals.len();
        let callee = |id: CalleeId| id.index() < self.callees.len();
        let operands = |args: Range| args.fits(self.operands.len());
        let block = |id| self.block(id);
        let call = |id, args, dest: Option<PlaceId>, next: Option<Block>, unwind| {
            callee(id) && operands(args) && dest.map_or(true, place)
                && next.map_or(true, block) && (dest.is_none() || next.is_some())
                && self.unwind(unwind)
        };
        match stmt {
            StmtKind::Assign { dest, value } => place(dest) && self.value(value),
            StmtKind::BorrowPlace { dest, place: src, kind, loan } => {
                place(dest) && place(src) && self.loans.get(idx(loan)).is_some_and(|row| {
                    row.place == src && row.kind == kind && idx(row.statement) == index
                })
            }
            // Across blocks, logical order need not be dominance order.
            StmtKind::TwoPhaseActivate(loan) => self.loans.get(idx(loan))
                .is_some_and(|row| row.kind == BorrowKind::TwoPhase
                    && (idx(row.statement) < index || row.statement >= stmts.end)),
            StmtKind::LoadPlace { dest, place: src } | StmtKind::MovePlace { dest, place: src } => {
                place(dest) && place(src)
            }
            StmtKind::StorePlace { place: dest, value } => place(dest) && self.operand(value),
            StmtKind::StorageLive(id) | StmtKind::StorageDead(id) => local(id),
            StmtKind::DropPlace { place: id, next, unwind } => place(id) && block(next) && self.unwind(unwind),
            StmtKind::DropWith { place: id, ctx, next, unwind, .. } => {
                place(id) && local(ctx) && block(next) && self.unwind(unwind)
            }
            StmtKind::CallPoly { callee: id, witness_args, using_args, args, dest, next, unwind } => {
                operands(witness_args) && operands(using_args)
                    && (witness_args.is_empty() || self.flags & record_flags::HAS_WITNESSES != 0)
                    && call(id, args, dest, next, unwind)
            }
            StmtKind::Intrinsic { callee: id, args, dest, next, unwind } => call(id, args, dest, next, unwind),
            StmtKind::MakeClosure { dest, callee: id, captures, .. } => {
                place(dest) && callee(id) && operands(captures)
            }
            StmtKind::Suspend { kind, resume, drop } => {
                block(resume) && block(drop) && match kind {
                    SuspendKind::Await => true,
                    SuspendKind::Do { operand, dest } => self.operand(operand) && place(dest),
                }
            }
            StmtKind::SwitchInt { on, cases, otherwise } => {
                self.operand(on) && block(otherwise) && cases.fits(self.cases.len())
                    && charge(work, idx(cases.len()).saturating_mul(size_of::<[u32; 5]>()))
                    && cases.range().zip(cases.range().skip(1)).all(|(left, right)| {
                        self.cases.get(left).zip(self.cases.get(right))
                            .is_some_and(|(a, b)| a.value < b.value)
                    })
            }
            StmtKind::Goto(id) | StmtKind::Defer(id) => block(id),
            StmtKind::InlineAsm { asm, operands: ops, outputs, next, unwind, .. } => {
                let Some(row) = self.lir.asms.get(idx(asm)) else { return false };
                let Some(registers) = table_rows(self.lir.asm_operands, row.operands_first, row.operands_len)
                else { return false };
                if next.is_none() != (row.options & AsmRec::NORETURN != 0)
                    || (row.options & AsmRec::NORETURN != 0 && !outputs.is_empty())
                    || (row.options & AsmRec::MAY_UNWIND == 0 && unwind != Unwind::Unreachable)
                {
                    return false;
                }
                if !charge(work, core::mem::size_of_val(registers)) {
                    return false;
                }
                let mut inputs = 0;
                let mut output_count = 0;
                for reg in registers {
                    let Some(kind) = AsmOperandKind::from_byte(reg.kind) else { return false };
                    inputs += u32::from(kind.takes());
                    output_count += u32::from(kind.gives());
                }
                operands(ops) && ops.len() == inputs
                    && outputs.fits(self.asm_outputs.len()) && outputs.len() == output_count
                    && next.map_or(true, block) && self.unwind(unwind)
            }
            StmtKind::Assert { cond, msg, next, unwind, .. } => {
                self.operand(cond) && operands(msg) && block(next) && self.unwind(unwind)
            }
            StmtKind::Assume(cond) => self.operand(cond),
            StmtKind::RefineCheck { cond, next, unwind } => {
                self.operand(cond) && block(next) && self.unwind(unwind)
            }
            StmtKind::SetDiscriminant { place: id, .. } | StmtKind::FakeRead(id)
            | StmtKind::Deinit(id) => place(id),
            StmtKind::TailCall { callee: id, args } => callee(id) && operands(args),
            StmtKind::Nop | StmtKind::Return | StmtKind::Resume | StmtKind::Unreachable
            | StmtKind::Cancelled | StmtKind::Terminate => true,
        }
    }
}

// AIR can carry an empty head and assembly-only tables before a target
// signature exists. LIR's full function verifier requires instruction
// columns, and its template tags do not include AIR constants.
fn valid_lir(lir: LirTablesView<'_>) -> bool {
    let mut work = MAX_VALIDATION_WORK;
    valid_lir_with_budget(lir, &mut work)
}

fn valid_lir_with_budget(lir: LirTablesView<'_>, work: &mut usize) -> bool {
    use blaze_lir::func::{Conv, Ext, FnAttrs, NONE, ParamKind, PositionField, SCOPE_IN, SlotKind};
    use blaze_lir::Ty;

    let head = lir.head;
    if !matches!(head.ptr_bits, 0 | 32 | 64) || head.attrs & !FnAttrs::ALL != 0
        || (idx(head.sig) >= lir.sigs.len() && !(head.sig == 0 && lir.sigs.is_empty()))
        || core::str::from_utf8(lir.features).is_err()
    {
        return false;
    }
    // Require disjoint variable-length rows before visiting their contents.
    fn tiles(mut rows: impl Iterator<Item = (u32, u32)>, total: usize) -> bool {
        let mut end = 0;
        rows.all(|(first, len)| {
            if first != end { return false; }
            let Some(next) = first.checked_add(len) else { return false };
            end = next;
            true
        }) && idx(end) == total
    }
    if !tiles(lir.compounds.iter().map(|r| (r.first, r.len)), lir.compound_tys.len())
        || !tiles(lir.sigs.iter().map(|r| (r.first, u32::from(r.params) + u32::from(r.rets))), lir.sig_params.len())
        || !tiles(lir.datas.iter().map(|r| (r.bytes_first, r.bytes_len)), lir.data_bytes.len())
        || !tiles(lir.datas.iter().map(|r| (r.relocs_first, r.relocs_len)), lir.data_relocs.len())
        || !tiles(lir.datas.iter().map(|r| (r.positions_first, r.positions_len)), lir.data_positions.len())
        || !tiles(lir.intrinsics.iter().map(|r| (r.name_first, r.name_len)), lir.names.len())
        || !tiles(lir.asms.iter().map(|r| (r.pieces_first, r.pieces_len)), lir.asm_pieces.len())
        || !tiles(lir.asms.iter().map(|r| (r.operands_first, r.operands_len)), lir.asm_operands.len())
    {
        return false;
    }
    let mem_bits = MemAttrsRec::NAMED.iter().fold(0, |bits, flag| bits | flag.0);
    if lir.compounds.iter().any(|r| r.len == 0)
        || lir.compound_tys.iter().any(|&word| {
            let ty = Ty(word);
            !ty.is_valid() || ty.is_none() || ty.compound_row().is_some()
        })
        || lir.sigs.iter().any(|r| Conv::from_byte(r.conv).is_none()
            || r.bits & !SigRec::VARIADIC != 0 || r.pad != [0; 2])
        || lir.sig_params.iter().any(|r| {
            let ty = Ty(r.ty);
            !ty.is_valid() || ty.is_none()
                || ty.compound_row().is_some_and(|id| idx(id) >= lir.compounds.len())
                || Ext::from_byte(r.ext).is_none() || ParamKind::from_byte(r.kind).is_none()
                || idx(r.facts) > lir.param_facts.len()
        })
        || lir.param_facts.iter().any(|r| idx(r.range) > lir.ranges.len()
            || r.align >= 64 || r.pad != [0; 6])
        || lir.mem_attrs.iter().any(|r| idx(r.range) > lir.ranges.len()
            || r.bits & !mem_bits != 0 || r.align >= 64 || r.src_align >= 64 || r.pointee_align >= 64)
        || lir.refs.iter().any(|r| match RefKind::from_word(r.kind) {
            None => true,
            Some(RefKind::Data) => idx(r.place) >= lir.datas.len(),
            Some(RefKind::Func | RefKind::Static | RefKind::Tls | RefKind::Vtable) => false,
        })
    {
        return false;
    }
    for data in lir.datas {
        let Some(relocs) = table_rows(lir.data_relocs, data.relocs_first, data.relocs_len) else { return false };
        let Some(positions) = table_rows(lir.data_positions, data.positions_first, data.positions_len) else { return false };
        let width = head.ptr_bits / 8;
        if data.align >= 32 || (width == 0 && !relocs.is_empty()) {
            return false;
        }
        let mut end = 0;
        for pos in positions {
            if pos.offset < end || PositionField::from_word(pos.field).is_none() {
                return false;
            }
            let Some(next) = pos.offset.checked_add(4) else { return false };
            if next > data.bytes_len { return false; }
            end = next;
        }
        for reloc in relocs {
            let Some(end) = reloc.offset.checked_add(width) else { return false };
            let i = positions.partition_point(|p| u64::from(p.offset) + 4 <= u64::from(reloc.offset));
            if idx(reloc.target) >= lir.refs.len() || end > data.bytes_len
                || positions.get(i).is_some_and(|p| p.offset < end)
            {
                return false;
            }
        }
    }
    let mut text = |bytes: &[u8], first, len| table_rows(bytes, first, len)
        .is_some_and(|s| charge(work, s.len()) && core::str::from_utf8(s).is_ok());
    let options = AsmRec::NAMED.iter().fold(0, |all, option| all | option.0);
    for row in lir.asms {
        let Some(pieces) = table_rows(lir.asm_pieces, row.pieces_first, row.pieces_len) else { return false };
        if row.options & !options != 0 || !text(lir.asm_text, row.clobbers_first, row.clobbers_len)
            || !pieces.iter().all(|p| match p.kind {
                AsmPieceRec::TEXT => text(lir.asm_text, p.a, p.b),
                AsmPieceRec::OPERAND => p.a < row.operands_len
                    && (p.b == 0 || char::from_u32(p.b).is_some_and(|m| m.is_ascii_alphanumeric())),
                ASM_CONST_PIECE => matches!(p.b & 0xff, 8 | 16 | 32 | 64 | 128) && p.b >> 8 <= 1,
                3.. => false,
            })
        {
            return false;
        }
    }
    let parent = |id: u32, len: usize| id == NONE || idx(id) < len;
    lir.asm_operands.iter().all(|r| {
        let Some(kind) = AsmOperandKind::from_byte(r.kind) else { return false };
        r.class <= 1 && r.pad == [0; 2] && text(lir.asm_text, r.reg_first, r.reg_len)
            && (kind != AsmOperandKind::Sym || idx(r.aux) < lir.refs.len())
    })
        && lir.intrinsics.iter().all(|r| idx(r.sig) < lir.sigs.len()
            && text(lir.names, r.name_first, r.name_len))
        && lir.slots.iter().all(|r| SlotKind::from_byte(r.kind).is_some() && r.pad == [0; 2] && r.align < 32)
        && (lir.span_scopes.is_empty() || lir.span_scopes.len() == lir.spans.len())
        && (lir.span_inlined.is_empty() || lir.span_inlined.len() == lir.spans.len())
        && lir.span_scopes.iter().all(|&s| s < SCOPE_IN || idx(s - SCOPE_IN) < lir.scope_parents.len())
        && lir.span_inlined.iter().all(|&i| parent(i, lir.inlined.len()))
        && lir.scope_parents.iter().enumerate().all(|(i, &p)| parent(p, i))
        && lir.inlined.iter().enumerate().all(|(i, r)| parent(r.parent, i))
        && lir.variables.iter().all(|r| idx(r.slot) < lir.slots.len()
            && parent(r.scope, lir.scope_parents.len()) && r.param <= 1)
}

fn table_rows<T>(rows: &[T], first: u32, len: u32) -> Option<&[T]> {
    let end = first.checked_add(len)?;
    rows.get(idx(first)..idx(end))
}

macro_rules! air_body_record {
    ($($column:ident: $ty:ty => $width:literal,)*) => {
        blaze_format::record! {
            #[derive(Clone, Copy)]
            struct AirBodyRecord: 1 {
                magic: [u8; 8],
                version: u32,
                flags: u32,
                metadata: ItemMetadata,
                lir: Rel<LirMetaRecord>,
                origins: u32,
                nodes: Slice<TyWords>,
                lists: Slice<u32>,
                const_bits: Slice<[u32; 4]>,
                refs: Slice<RefEntry>,
                local_items: Slice<LocalItemEntry>,
                data: Slice<u8>,
                $($column: Slice<[u32; $width]>,)*
            }
        }

        // record! guarantees repr(C) without padding. Skip the fixed header,
        // then walk every slice in the same order in preflight and emission.
        fn stage_a_fields() -> (usize, record::FieldOffsets) {
            let lir = size_of::<[u8; 8]>() + 2 * size_of::<u32>() + size_of::<ItemMetadata>();
            let first = lir + size_of::<Rel<LirMetaRecord>>() + size_of::<u32>();
            (lir, record::FieldOffsets::new(first))
        }

        /// Encode verified Stage A columns in the BZAIR01 envelope.
        pub fn encode_air_record<P: WriterIn>(body: &VerifiedAirBody<'_>, alloc: P) -> P::Buffer {
            let body = body.view();
            let mut out = Writer::new(WriterOpts {
                schema: AirBodyRecord::SCHEMA,
                alloc,
                capacity: None,
            });
            let nodes = Placed::push(&mut out, body.tys.nodes);
            let lists = Placed::push(&mut out, body.tys.lists);
            let const_bits = Placed::push(&mut out, body.tys.const_bits);
            let refs = Placed::push(&mut out, body.refs);
            let local_items = Placed::push(&mut out, body.local_items);
            out.pad(blaze_format::ALIGN);
            let data = Placed::push(&mut out, body.data);
            $(let $column = Placed::push_each(
                &mut out,
                body.$column.len(),
                body.$column.iter().copied().map(write_words::<$ty, $width>),
            );)*
            let lir = LirMetaRecord::write(&mut out, body.lir);
            let at = out.next::<AirBodyRecord>();
            let (lir_field, mut fields) = stage_a_fields();
            let root = out.push(&AirBodyRecord {
                magic: BZAIR_MAGIC,
                version: BZAIR_VERSION,
                flags: body.flags,
                metadata: body.metadata,
                origins: body.origins,
                lir: Rel::between(at + lir_field.widen_to::<u64>(), lir),
                nodes: nodes.slice(at + fields.next::<Slice<TyWords>>().widen_to::<u64>()),
                lists: lists.slice(at + fields.next::<Slice<u32>>().widen_to::<u64>()),
                const_bits: const_bits.slice(at + fields.next::<Slice<[u32; 4]>>().widen_to::<u64>()),
                refs: refs.slice(at + fields.next::<Slice<RefEntry>>().widen_to::<u64>()),
                local_items: local_items.slice(at + fields.next::<Slice<LocalItemEntry>>().widen_to::<u64>()),
                data: data.slice(at + fields.next::<Slice<u8>>().widen_to::<u64>()),
                $($column: $column.slice(at + fields.next::<Slice<[u32; $width]>>().widen_to::<u64>()),)*
            });
            out.finish(root)
        }

        impl Columns<'_> {
            // The infallible writer uses i32-relative offsets and u32 counts.
            fn encoded_layout(&self) -> Option<()> {
                $(if <$ty as Wire>::WORDS > $width { return None; })*
                let (lir_field, mut fields) = stage_a_fields();
                let mut layout = record::Layout::new(None);
                layout.column::<TyWords>(self.tys.len(), fields.next::<Slice<TyWords>>())?;
                layout.column::<u32>(self.tys.lists.len(), fields.next::<Slice<u32>>())?;
                layout.column::<[u32; 4]>(self.tys.const_bits.len(), fields.next::<Slice<[u32; 4]>>())?;
                layout.column::<RefEntry>(self.refs.len(), fields.next::<Slice<RefEntry>>())?;
                layout.column::<LocalItemEntry>(self.local_items.len(), fields.next::<Slice<LocalItemEntry>>())?;
                layout.pad_data()?;
                layout.column::<u8>(self.data.len(), fields.next::<Slice<u8>>())?;
                $(layout.column::<[u32; $width]>(self.$column.len(), fields.next::<Slice<[u32; $width]>>())?;)*
                layout.lir(self.lir, lir_field)?;
                layout.finish::<AirBodyRecord>()?;
                layout.within_budget()
            }
        }

        fn stage_a_layout(
            bytes: &[u8],
            root: &blaze_format::Verified<AirBodyRecord>,
            lir: &blaze_format::Verified<LirMetaRecord>,
        ) -> Option<()> {
            let mut layout = record::Layout::new(Some(bytes));
            layout.slice(field!(root, AirBodyRecord, nodes))?;
            layout.slice(field!(root, AirBodyRecord, lists))?;
            layout.slice(field!(root, AirBodyRecord, const_bits))?;
            layout.slice(field!(root, AirBodyRecord, refs))?;
            layout.slice(field!(root, AirBodyRecord, local_items))?;
            layout.pad_data()?;
            layout.slice(field!(root, AirBodyRecord, data))?;
            $(layout.slice(field!(root, AirBodyRecord, $column))?;)*
            layout.lir_record(lir)?;
            layout.root(root)
        }

        fn open_stage_a_record<'a>(bytes: &'a [u8], work: &mut usize) -> Result<OpenAirBody<'a>, AirBodyRecordError> {
            if bytes.len() > MAX_RECORD_BYTES {
                return Err(AirBodyRecordError::Header);
            }
            let root = blaze_format::open::<AirBodyRecord>(bytes).map_err(AirBodyRecordError::Format)?;
            if root.magic != BZAIR_MAGIC || root.version != BZAIR_VERSION {
                return Err(AirBodyRecordError::Header);
            }
            let Some(lir) = field!(root, AirBodyRecord, lir).target() else {
                return Err(AirBodyRecordError::Header);
            };
            stage_a_layout(bytes, root, lir).ok_or(AirBodyRecordError::Header)?;
            let columns = Columns {
                stmt_order: None,
                tys: PortableTysView {
                    owner: None,
                    nodes: field!(root, AirBodyRecord, nodes).items().as_slice(),
                    lists: field!(root, AirBodyRecord, lists).items().as_slice(),
                    const_bits: field!(root, AirBodyRecord, const_bits).items().as_slice(),
                },
                lir: LirMetaRecord::view(lir),
                metadata: root.metadata,
                flags: root.flags,
                origins: root.origins,
                refs: field!(root, AirBodyRecord, refs).items().as_slice(),
                local_items: field!(root, AirBodyRecord, local_items).items().as_slice(),
                data: field!(root, AirBodyRecord, data).items().as_slice(),
                $($column: Rows::Wire(field!(root, AirBodyRecord, $column).items().as_slice()),)*
            };
            columns.verify_rows_and_edges(None, work).map_err(AirBodyRecordError::StageA)?;
            Ok(OpenAirBody(columns))
        }
    };
}

body_columns!(air_body_record);

// The in-memory verifier exposes a Copy row diagnostic. Record readers keep
// the original FormatError (including schema IDs and bounds) via walk_local_items.
fn verify_local_items<'a>(
    data: &'a [u8],
    entries: &'a [LocalItemEntry],
) -> Result<(), BodyError> {
    walk_local_items(data, entries).map_err(|(index, error)| {
        let (at, what) = match error {
            AirBodyRecordError::StageA(cause) => return cause,
            AirBodyRecordError::Header => return bad_row(BodyColumn::LocalItems, index),
            AirBodyRecordError::StageB(AirRecordError::Invalid(what)) => (None, what),
            AirBodyRecordError::Format(cause) | AirBodyRecordError::StageB(AirRecordError::Format(cause)) => match cause {
                FormatError::Header(what) => (None, what),
                FormatError::Schema { .. } => (None, "schema mismatch"),
                FormatError::Invalid { at, what } | FormatError::Bound { at, what, .. }
                | FormatError::Zero { at, what } => (Some(at), what),
                FormatError::OutOfBounds { at } => (Some(at), "reference outside record or misaligned"),
                FormatError::Hash { .. } => (None, "content hash mismatch"),
                FormatError::Frame { at, .. } => (Some(at), "invalid compressed frame"),
            },
        };
        BodyError::LocalFormat { index, at, what }
    })
}

// A fixed stack holds only the remaining siblings and the outer error row.
// Charge embedded bytes on each descent, including a chain of single children.
fn walk_local_items<'a>(
    mut data: &'a [u8],
    mut entries: &'a [LocalItemEntry],
) -> Result<(), (usize, AirBodyRecordError)> {
    const MAX_DEPTH: usize = 64;
    let mut work = MAX_VALIDATION_WORK;
    let mut pending: [(&'a [u8], &'a [LocalItemEntry], usize); MAX_DEPTH] = [(&[], &[], 0); MAX_DEPTH];
    let mut depth = 0usize;
    let mut outer = 0usize;
    loop {
        if let Some((entry, rest)) = entries.split_first() {
            let invalid = || (outer, AirBodyRecordError::StageA(bad_row(BodyColumn::LocalItems, outer)));
            let bytes = data.get(idx(entry.body_start)..idx(entry.body_end))
                .ok_or_else(invalid)?;
            if !charge(&mut work, bytes.len()) {
                return Err(invalid());
            }
            let frame = pending.get_mut(depth).ok_or_else(invalid)?;
            let child = open_stage_a_record(bytes, &mut work).map_err(|cause| (outer, cause))?;
            *frame = (data, rest, outer);
            depth += 1;
            data = child.data();
            entries = child.local_items();
        } else {
            let Some(parent) = depth.checked_sub(1) else { return Ok(()) };
            depth = parent;
            let (bytes, rest, index) = pending.get(parent).copied()
                .ok_or((outer, AirBodyRecordError::StageA(BodyError::Metadata)))?;
            data = bytes;
            entries = rest;
            outer = index + usize::from(depth == 0);
        }
    }
}

/// A checked Stage A body or a Stage B record validated for wire shape only.
pub enum AirRecordView<'a> {
    StageA(OpenAirBody<'a>),
    StageB(OpenAirRecord<'a>),
}

#[derive(Debug)]
pub enum AirBodyRecordError {
    Format(FormatError),
    Header,
    StageA(BodyError),
    StageB(AirRecordError),
}

impl core::fmt::Display for AirBodyRecordError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Format(error) => write!(f, "BZAIR01 envelope: {error}"),
            Self::Header => f.write_str("invalid BZAIR01 header"),
            Self::StageA(error) => write!(f, "BZAIR01 Stage A: {error}"),
            Self::StageB(error) => core::fmt::Display::fmt(error, f),
        }
    }
}

impl core::error::Error for AirBodyRecordError {}

pub fn open_air_record(bytes: &[u8]) -> Result<AirRecordView<'_>, AirBodyRecordError> {
    if bytes.len() > MAX_RECORD_BYTES {
        return Err(AirBodyRecordError::Header);
    }
    let header = blaze_format::header(bytes).map_err(AirBodyRecordError::Format)?;
    if header.schema == AirBodyRecord::SCHEMA {
        let mut work = MAX_VALIDATION_WORK;
        let body = open_stage_a_record(bytes, &mut work)?;
        walk_local_items(body.data(), body.local_items()).map_err(|(outer, cause)| match cause {
            AirBodyRecordError::Header => AirBodyRecordError::StageA(bad_row(BodyColumn::LocalItems, outer)),
            error @ (AirBodyRecordError::Format(_) | AirBodyRecordError::StageA(_)
                | AirBodyRecordError::StageB(_)) => error,
        })?;
        Ok(AirRecordView::StageA(body))
    } else if header.schema == STAGE_B_SCHEMA {
        open_stage_b_record(bytes).map(AirRecordView::StageB).map_err(AirBodyRecordError::StageB)
    } else {
        Err(AirBodyRecordError::Format(FormatError::Schema {
            found: header.schema,
            wanted: AirBodyRecord::SCHEMA,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::{LinearGuard, testing::heap};

    #[test]
    fn lowering_order_checks_duplicates_beyond_first_bitmap_window() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let len = 8194;
            let mut order = LinearGuard::new(Vec::with_capacity(len), |v: Vec<u32>| v.drop_with(alloc));
            order.extend_from_iter((0..u32::try_from(len).unwrap()).rev());
            for scratch in [None, Some(alloc)] {
                assert_eq!(verify_order(&order, len, scratch), Ok(()));
            }
            order[1] = 8193;
            // A later duplicate in the first window must not mask row 1.
            order[3] = 8191;
            for scratch in [None, Some(alloc)] {
                assert_eq!(verify_order(&order, len, scratch), Err(bad_row(BodyColumn::Statements, 1)));
            }
        }
    }

    #[test]
    fn lowering_checks_logical_loan_and_terminator_positions() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let unit = types.push(PortableTy::Unit);
            let mut builder = AirBodyBuilder::new(types);
            builder.locals.push(LocalDecl {
                ty: unit, kind: LocalKind::Return, mutable: false, drop_context: None,
                region_alloc: false,
            });
            let place = PlaceId(0);
            builder.places.push(Place { local: Local(0), parent: None, projection: None, ty: unit });
            builder.origins = 1;
            builder.loans.push(LoanDecl { place, kind: BorrowKind::Shared, origin: 0, statement: 0 });
            let span = Span { lo: 1, hi: 2 };
            let borrow = Statement {
                kind: StmtKind::BorrowPlace { dest: place, place, kind: BorrowKind::Shared, loan: 0 },
                span,
            };
            let ret = Statement { kind: StmtKind::Return, span };
            builder.statements.push(borrow);
            builder.statements.push(Statement { kind: StmtKind::Nop, span });
            builder.statements.push(Statement { kind: StmtKind::Nop, span });
            builder.statements.push(ret);
            builder.blocks.push(BlockDecl { stmts: Range { start: 0, end: 4 }, kind: BlockKind::Normal });
            let body = LinearGuard::new(builder.finish(), |body: AirBody| body.drop_with(alloc));
            let mut view = body.verify().unwrap().as_lowering().view();
            assert!(view.stmt_order.is_none());
            let physical = [ret, view.statements[1], borrow, view.statements[2]];
            view.statements = &physical;
            view.stmt_order = Some(&[2, 1, 3, 0]);
            let proof = verify_lowering(view).unwrap();
            assert_eq!(*proof.view().statement_at(0), borrow);
            assert_eq!(*proof.view().statement_at(3), ret);
            assert!(verify_lowering_in(view, alloc).is_ok());
            assert_eq!(verify_order(&[], 0, None), Ok(()));
            let empty = LoweringView {
                statements: &[],
                stmt_order: Some(&[]),
                blocks: &[],
                loans: &[],
                ..view
            };
            assert_eq!(verify_lowering(empty).err(), Some(BodyError::MissingEntry));
            let loans = [LoanDecl { statement: 4, ..view.loans[0] }];
            assert_eq!(
                verify_lowering(LoweringView { loans: &loans, ..view }).err(),
                Some(bad_row(BodyColumn::Loans, 0)),
            );
            let blocks = [
                BlockDecl { stmts: Range { start: 0, end: 1 }, kind: BlockKind::Normal },
                BlockDecl { stmts: Range { start: 2, end: 4 }, kind: BlockKind::Normal },
            ];
            assert_eq!(
                verify_lowering(LoweringView { blocks: &blocks, ..view }).err(),
                Some(bad_row(BodyColumn::Blocks, 1)),
            );
            for (order, column, index) in [
                (&[2, 1, 1, 0][..], BodyColumn::Statements, 2),
                (&[2, 1, 4, 0][..], BodyColumn::Statements, 2),
                (&[2, 1, 0][..], BodyColumn::Statements, 3),
                (&[2, 1, 3, 0, 4][..], BodyColumn::Statements, 4),
                (&[1, 2, 3, 0][..], BodyColumn::Loans, 0),
                (&[2, 1, 0, 3][..], BodyColumn::Statements, 2),
            ] {
                assert_eq!(
                    verify_lowering(LoweringView { stmt_order: Some(order), ..view }).err(),
                    Some(bad_row(column, index)),
                );
            }
        }
    }

    #[test]
    fn lowering_rejects_invalid_projections_and_partial_field_words() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let byte = types.push(PortableTy::U8);
            let array = types.push(PortableTy::Array(byte, 2));
            let length = types.push(PortableTy::ConstParam(0));
            let generic = types.push(PortableTy::ArrayGeneric(byte, length));
            let fields = types.push_list(&[byte, array]);
            let tuple = types.push(PortableTy::Tuple(fields));
            let record = types.push(PortableTy::Record { schema: 1, fields });
            let mut builder = AirBodyBuilder::new(types);
            builder.locals.push(LocalDecl {
                ty: array, kind: LocalKind::Return, mutable: false, drop_context: None, region_alloc: false,
            });
            let root = Place { local: Local(0), parent: None, projection: None, ty: array };
            let element = Place {
                local: Local(0), parent: Some(PlaceId(0)), ty: byte,
                projection: Some(Proj::ConstIndex { offset: 1, min_length: 2, from_end: false }),
            };
            builder.places.push(root);
            builder.places.push(element);
            let span = Span::default();
            let ret = Statement { kind: StmtKind::Return, span };
            builder.statements.push(ret);
            builder.blocks.push(BlockDecl { stmts: Range { start: 0, end: 1 }, kind: BlockKind::Normal });
            let body = LinearGuard::new(builder.finish(), |body: AirBody| body.drop_with(alloc));
            let view = body.verify().unwrap().as_lowering().view();
            for parent in [tuple, record] {
                assert!(view.columns().projection(parent, Proj::Field(1), array));
                assert!(!view.columns().projection(parent, Proj::Field(1), byte));
                assert!(!view.columns().projection(parent, Proj::Field(2), byte));
            }
            let trim = Proj::Subslice { from: 1, to: 0, from_end: true };
            assert!(view.columns().projection(array, trim, generic));
            assert!(!view.columns().projection(array, trim, array));
            let wide = Proj::Subslice { from: u32::MAX, to: 1, from_end: true };
            assert!(view.columns().projection(generic, wide, array));
            for projection in [
                Proj::ConstIndex { offset: 2, min_length: 3, from_end: false },
                Proj::Subslice { from: u32::MAX, to: 1, from_end: true },
                Proj::Index(Local(u32::MAX)),
            ] {
                let places = [root, Place { projection: Some(projection), ..element }];
                assert_eq!(verify_lowering(LoweringView { places: &places, ..view }).err(),
                    Some(bad_row(BodyColumn::Places, 1)));
            }
            let statements = [Statement {
                kind: StmtKind::Assign {
                    dest: PlaceId(1), value: Value::OffsetOf { ty: array, fields: Range { start: 0, end: 3 } },
                }, span,
            }, ret];
            let blocks = [BlockDecl { stmts: Range { start: 0, end: 2 }, kind: BlockKind::Normal }];
            let invalid = LoweringView { statements: &statements, blocks: &blocks, data: &[0; 3], ..view };
            assert_eq!(verify_lowering(invalid).err(), Some(bad_row(BodyColumn::Statements, 0)));
        }
    }

    #[test]
    fn check_rejects_invalid_reference_kinds_and_tls_addresses() {
        let alloc = heap().alloc();
        with alloc = alloc {
            for (kind, flags, tls, expected) in [
                (ref_kind::STATIC, ref_flags::IS_THREAD_LOCAL, true, Ok(())),
                (ref_kind::STATIC, 0, false, Ok(())),
                (u16::MAX, 0, false, Err(bad_row(BodyColumn::Refs, 0))),
                (ref_kind::FN, ref_flags::IS_THREAD_LOCAL, true, Err(bad_row(BodyColumn::Refs, 0))),
                (ref_kind::FN, 0, false, Err(bad_row(BodyColumn::Constants, 0))),
                (ref_kind::STATIC, 0, true, Err(bad_row(BodyColumn::Statements, 0))),
            ] {
                let mut types = PortableTys::new();
                let unit = types.push(PortableTy::Unit);
                let ptr = types.push(PortableTy::RawConst(unit));
                let mut builder = AirBodyBuilder::new(types);
                builder.refs.push(RefEntry::new(
                    blaze_ids::Fingerprint(0), Range { start: 0, end: 0 }, 0, kind, flags,
                ));
                builder.locals.push(LocalDecl {
                    ty: ptr, kind: LocalKind::Return, mutable: false, drop_context: None,
                    region_alloc: false,
                });
                builder.places.push(Place { local: Local(0), parent: None, projection: None, ty: ptr });
                builder.consts.push(ConstDecl { ty: ptr, kind: ConstKind::StaticAddr(ItemId(0)) });
                let value = if tls {
                    Value::ThreadLocalAddr(ConstId(0))
                } else {
                    Value::Use(Operand::Const(ConstId(0)))
                };
                let span = Span { lo: 0, hi: 0 };
                builder.statements.push(Statement {
                    kind: StmtKind::Assign { dest: PlaceId(0), value }, span,
                });
                builder.statements.push(Statement { kind: StmtKind::Return, span });
                builder.blocks.push(BlockDecl { stmts: Range { start: 0, end: 2 }, kind: BlockKind::Normal });
                let mut body = LinearGuard::new(builder.finish(), |body: AirBody| body.drop_with(alloc));
                assert_eq!(body.check(), expected);
            }
        }
    }

    #[test]
    fn portable_type_words_preserve_wide_lengths_and_reject_unused_bits() {
        let args = Range { start: 17, end: 29 };
        for ty in [
            PortableTy::Array(AirTy(7), u64::MAX - 3),
            PortableTy::Coroutine { item: ItemId(3), ordinal: 4, args },
            PortableTy::FnPtr { sig: args, header: 31 },
            PortableTy::Record { schema: u64::MAX - 4, fields: args },
        ] {
            assert_eq!(decode_ty(encode_ty(ty)), Some(ty));
        }
        let mut bad = encode_ty(PortableTy::Unit);
        bad.w[3] = 1;
        assert!(decode_ty(bad).is_none());
        for tag in [0, 23, 24, 40, u8::MAX] {
            assert!(decode_ty(TyWords::new(tag, [0; 4])).is_none());
        }
    }

    #[test]
    fn statement_wire_rejects_unknown_tags_and_nonzero_padding() {
        let ret = Statement { kind: StmtKind::Return, span: Span { lo: 1, hi: 3 } };
        let mut words = write_words::<Statement, 16>(ret);
        assert_eq!(&words[..3], &[16, 1, 3]);
        assert_eq!(Rows::<Statement, 16>::Wire(&[words]).get(0), Some(ret));
        words[15] = 1;
        assert_eq!(Rows::<Statement, 16>::Wire(&[words]).get(0), None);
        words[15] = 0;
        words[0] = u32::MAX;
        assert_eq!(Rows::<Statement, 16>::Wire(&[words]).get(0), None);
    }

    #[test]
    fn checked_stage_a_record_borrows_tables_and_preserves_statements() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let unit = types.push(PortableTy::Unit);
            let wide = types.push_const(unit, u128::MAX - 7);
            let mut builder = AirBodyBuilder::new(types);
            builder.locals.push(LocalDecl {
                ty: unit,
                kind: LocalKind::Return,
                mutable: false,
                drop_context: None,
                region_alloc: false,
            });
            builder.places.push(Place { local: Local(0), parent: None, projection: None, ty: unit });
            let ret = Statement { kind: StmtKind::Return, span: Span { lo: 1, hi: 3 } };
            builder.statements.push(ret);
            builder.blocks.push(BlockDecl { stmts: Range { start: 0, end: 1 }, kind: BlockKind::Normal });
            let body = LinearGuard::new(builder.finish(), |body: AirBody| body.drop_with(alloc));
            let proof = body.verify().unwrap();
            let mut bytes = encode_air_record(&proof, blaze_format::Own(alloc));
            let AirRecordView::StageA(opened) = open_air_record(&bytes).unwrap() else {
                panic!("expected Stage A");
            };
            assert_eq!(opened.statements().next(), Some(ret));
            assert_eq!(opened.tys().get(unit), Some(PortableTy::Unit));
            let Some(PortableTy::ConstValue { bits, .. }) = opened.tys().get(wide) else {
                panic!("expected const generic argument");
            };
            assert_eq!(opened.tys().const_bits(bits), Some(u128::MAX - 7));
            let direct = proof.as_lowering();
            direct.with_tys(alloc, |tys| assert!(core::ptr::eq(tys, proof.tys())));
            let from_wire = verify_lowering(LoweringView { tys: opened.tys(), ..direct.view() }).unwrap();
            from_wire.with_tys(alloc, |tys| {
                assert_eq!(tys.get(wide), opened.tys().get(wide));
                assert_eq!(tys.const_bits(bits), Some(u128::MAX - 7));
            });
            let start = bytes.as_ptr().addr();
            let type_address = opened.tys().words().as_ptr().addr();
            assert!(type_address.checked_sub(start).is_some_and(|at| at < bytes.len()));

            let nested = [LocalItemEntry {
                item: 0, body_start: 0, body_end: u32::try_from(bytes.len()).unwrap(),
            }];
            assert_eq!(verify_local_items(&bytes, &nested), Ok(()));
            let short = [LocalItemEntry { item: 0, body_start: 0, body_end: 1 }];
            let Err((0, AirBodyRecordError::Format(FormatError::Header(what)))) =
                walk_local_items(&bytes, &short)
            else {
                panic!("expected the embedded record's format error");
            };
            assert_eq!(
                verify_local_items(&bytes, &short),
                Err(BodyError::LocalFormat { index: 0, at: None, what }),
            );
            let root = usize::try_from(blaze_format::header(&bytes).unwrap().root).unwrap();
            bytes[root] ^= 1;
            assert_eq!(verify_local_items(&bytes, &nested), Err(bad_row(BodyColumn::LocalItems, 0)));
            bytes[root] ^= 1;
            // Empty columns must have zero displacement even though the
            // generic format reader never follows an empty slice.
            bytes[root + offset_of!(AirBodyRecord, lists)] = 1;
            assert!(matches!(open_air_record(&bytes), Err(AirBodyRecordError::Header)));
        }
    }
}
