//! Shared LIR metadata and wire validation for persisted Stage B records.
#![forbid(unsafe_code)]

use core::mem::{align_of, size_of};

use blaze_format::{FormatError, Placed, Record, Rel, Slice, SpanRef, Verified, Writer, WriterIn, field};
use blaze_lir::func::{
    AsmOperandRec, AsmPieceRec, AsmRec, CompoundRec, DataPositionRec, DataRec, DataRelocRec,
    Head, InlinedRec, IntrinsicRec, LirTablesView, MemAttrsRec, ParamFactsRec, ParamRec,
    RangeRec, RefRec, SigRec, SlotRec, VarRec,
};
use blaze_own::blaze_int::{Int, idx};
use blaze_zir::{ItemMetadata, blaze_flags, repr_flags};

use super::{BZAIR_MAGIC, BZAIR_VERSION, air_lir_columns, record_flags, valid_lir};

/// `record!` requires padding-free repr(C). Walk fields in declaration order
/// for both preflight and emission, including fields for empty columns.
pub(super) struct FieldOffsets(usize);

impl FieldOffsets {
    pub(super) fn new(start: usize) -> Self {
        Self(start)
    }

    pub(super) fn next<T>(&mut self) -> usize {
        let at = self.0;
        self.0 = at.saturating_add(size_of::<T>());
        at
    }
}

/// Replay the writer's placements. With no bytes, preflight the size before
/// constructing any infallible i32-relative fields. On read, also require
/// disjoint columns in writer order, zero padding and no unclaimed bytes.
pub(super) struct Layout<'a> {
    bytes: Option<&'a [u8]>,
    end: usize,
    latest_root: usize,
}

impl<'a> Layout<'a> {
    pub(super) fn new(bytes: Option<&'a [u8]>) -> Self {
        Self { bytes, end: blaze_format::HEADER_LEN, latest_root: usize::MAX }
    }

    fn pad(&mut self, align: usize) -> Option<()> {
        let mask = align.checked_sub(1)?;
        let next = self.end.checked_add(mask)? & !mask;
        if let Some(bytes) = self.bytes {
            if bytes.get(self.end..next)?.iter().any(|&byte| byte != 0) {
                return None;
            }
        }
        self.end = next;
        Some(())
    }

    pub(super) fn pad_data(&mut self) -> Option<()> {
        self.pad(blaze_format::ALIGN)
    }

    fn place<T>(&mut self, count: usize) -> Option<usize> {
        self.pad(align_of::<T>())?;
        let start = self.end;
        self.end = start.checked_add(count.checked_mul(size_of::<T>())?)?;
        Some(start)
    }

    // A backward i32 displacement reaches exactly 2^31 bytes from the
    // field. Bytes after the field, including tail padding, do not count.
    fn constrain(&mut self, start: usize, field: usize) -> Option<()> {
        let reach = (1usize << 31).checked_sub(field)?;
        self.latest_root = self.latest_root.min(start.saturating_add(reach));
        Some(())
    }

    pub(super) fn column<T>(&mut self, count: usize, field: usize) -> Option<()> {
        if count != 0 {
            if u32::try_from(count).is_err() { return None; }
            let start = self.place::<T>(count)?;
            self.constrain(start, field)?;
        }
        Some(())
    }

    pub(super) fn slice<T: Record>(&mut self, field: &Verified<Slice<T>>) -> Option<()> {
        if field.is_empty() {
            return (field.offset == 0).then_some(());
        }
        let at = Verified::at(field).checked_sub(idx(field.offset.unsigned_abs()))?;
        (field.offset < 0 && self.place::<T>(field.count())? == at).then_some(())
    }

    pub(super) fn finish<T>(&mut self) -> Option<()> {
        let root = self.place::<T>(1)?;
        self.pad_data()?;
        (root <= self.latest_root && isize::try_from(self.end).is_ok()).then_some(())
    }

    pub(super) fn within_budget(&self) -> Option<()> {
        (self.end <= super::MAX_RECORD_BYTES).then_some(())
    }

    pub(super) fn root<T: Record>(&mut self, root: &Verified<T>) -> Option<()> {
        self.pad(align_of::<T>())?;
        if self.end != Verified::at(root) {
            return None;
        }
        self.finish::<T>()?;
        (self.end == self.bytes?.len()).then_some(())
    }
}

macro_rules! lir_meta_record {
    ($($name:ident: $ty:ty,)*) => {
        blaze_format::record! {
            #[derive(Clone, Copy)]
            pub(super) struct LirMetaRecord: 1 {
                head: Head,
                $($name: Slice<$ty>,)*
            }
        }

        impl LirMetaRecord {
            pub(super) fn write<P: WriterIn>(out: &mut Writer<P>, tables: LirTablesView<'_>) -> u64 {
                $(let $name = Placed::push(out, tables.$name);)*
                let at = out.next::<Self>();
                let mut fields = FieldOffsets::new(size_of::<Head>());
                out.push(&Self {
                    head: tables.head,
                    $($name: $name.slice(at + fields.next::<Slice<$ty>>().widen_to::<u64>()),)*
                })
            }

            pub(super) fn view(root: &Verified<Self>) -> LirTablesView<'_> {
                LirTablesView {
                    head: root.head,
                    $($name: field!(root, LirMetaRecord, $name).items().as_slice(),)*
                }
            }
        }

        impl Layout<'_> {
            pub(super) fn lir(&mut self, tables: LirTablesView<'_>, field: usize) -> Option<()> {
                let outer = self.latest_root;
                self.latest_root = usize::MAX;
                let mut fields = FieldOffsets::new(size_of::<Head>());
                $(self.column::<$ty>(tables.$name.len(), fields.next::<Slice<$ty>>())?;)*
                let start = self.place::<LirMetaRecord>(1)?;
                if start > self.latest_root { return None; }
                self.latest_root = outer;
                self.constrain(start, field)
            }

            pub(super) fn lir_record(&mut self, lir: &Verified<LirMetaRecord>) -> Option<()> {
                $(self.slice(field!(lir, LirMetaRecord, $name))?;)*
                (self.place::<LirMetaRecord>(1)? == Verified::at(lir)).then_some(())
            }
        }
    };
}

air_lir_columns!(lir_meta_record);

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    struct PlaceRecord: 2 {
        ty: u64,
        drop_id: u32,
        flags: u8,
        reserved: [u8; 3],
    }
}

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct AirRecord: 3 {
        magic: [u8; 8],
        version: u32,
        record_flags: u32,
        return_ty: u64,
        metadata: ItemMetadata,
        lir: Rel<LirMetaRecord>,
        reserved: u32,
        ops: Slice<u8>,
        flags: Slice<u8>,
        tys: Slice<u64>,
        data: Slice<u32>,
        extra: Slice<u32>,
        attrs: Slice<u32>,
        locs: Slice<u32>,
        block_starts: Slice<u32>,
        block_kinds: Slice<u8>,
        places: Slice<PlaceRecord>,
        params: Slice<u64>,
    }
}

#[derive(Debug)]
pub enum AirRecordError {
    Format(FormatError),
    Invalid(&'static str),
}

pub(super) const STAGE_B_SCHEMA: blaze_format::SchemaHash = AirRecord::SCHEMA;

impl core::fmt::Display for AirRecordError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Format(error) => write!(f, "BZAIR01 envelope: {error}"),
            Self::Invalid(what) => write!(f, "invalid BZAIR01 {what}"),
        }
    }
}

impl core::error::Error for AirRecordError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Ty {
    Unit,
    I64,
    U64,
    Bool,
    SharedRef,
    MutRef,
    /// Arrays contain only i64 elements; the length is part of their type.
    Array(u32),
    Slice,
    MutSlice,
    RawConst,
    RawMut,
    /// File-local enum declaration identity.
    Enum(u32),
    /// Explicit capability parameter, identified by its declared type.
    Capability(u32),
    /// File-local identity of a single-field i64 struct.
    Newtype(u32),
    SharedNewtypeRef(u32),
    MutNewtypeRef(u32),
}

// Keep the enum declaration and the byte decoder in wire order together.
macro_rules! opcodes {
    ($($op:ident,)*) => {
        /// Operands live in `extra`, addressed by the corresponding `data` entry.
        /// Branch destinations are instruction indices, never byte offsets.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(u8)]
        enum Op {
            $($op,)*
        }

        impl Op {
            fn from_byte(byte: u8) -> Option<Self> {
                const OPS: &[Op] = &[$(Op::$op,)*];
                OPS.get(usize::from(byte)).copied()
            }
        }
    };
}

opcodes! {
    Nop,
    Const,
    Param,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Neg,
    Not,
    Load,
    Store,
    Address,
    Read,
    Write,
    Jump,
    Branch,
    Return,
    Drop,
    Live,
    Dead,
    Take,
    ArrayEmpty,
    ArrayAppend,
    ArrayRepeat,
    Index,
    SetIndex,
    Slice,
    Len,
    RawAddress,
    RefToRaw,
    RawRead,
    RawWrite,
    UnsafeEnter,
    UnsafeExit,
    EnumStart,
    EnumAppend,
    Discriminant,
    Payload,
    CallArg,
    CapabilityValue,
    NewtypePack,
    NewtypeField,
}

#[derive(Clone, Copy)]
enum Arg {
    Immediate,
    Value,
    Place,
    Param,
    Target,
}

impl Op {
    // The operand schema also determines the extent of each row in extra.
    fn operands(self) -> &'static [Arg] {
        use Arg::{Immediate, Value};
        match self {
            Self::Nop | Self::ArrayEmpty | Self::UnsafeEnter | Self::UnsafeExit => &[],
            Self::Const => &[Immediate, Immediate],
            Self::Add
            | Self::Sub
            | Self::Mul
            | Self::Div
            | Self::Rem
            | Self::Eq
            | Self::Ne
            | Self::Lt
            | Self::Le
            | Self::Gt
            | Self::Ge
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor
            | Self::Shl
            | Self::Shr
            | Self::Write
            | Self::RawWrite
            | Self::ArrayAppend
            | Self::EnumAppend => &[Value, Value],
            Self::ArrayRepeat | Self::Payload => &[Value, Immediate],
            Self::Store | Self::Index => &[Arg::Place, Value],
            Self::SetIndex | Self::Slice => &[Arg::Place, Value, Value],
            Self::CallArg => &[Immediate, Immediate, Value],
            Self::Jump => &[Arg::Target],
            Self::Branch => &[Value, Arg::Target, Arg::Target],
            Self::Param => &[Arg::Param],
            Self::EnumStart => &[Immediate],
            Self::Load | Self::Address | Self::Drop | Self::Live | Self::Dead
            | Self::Take | Self::Len | Self::RawAddress => &[Arg::Place],
            Self::Neg | Self::Not | Self::Read | Self::Return
            | Self::RefToRaw
            | Self::RawRead
            | Self::Discriminant
            | Self::CapabilityValue
            | Self::NewtypePack
            | Self::NewtypeField => &[Value],
        }
    }

    fn produces_value(self) -> bool {
        !self.terminator() && !matches!(self,
            Self::Nop | Self::Store | Self::Write | Self::Drop | Self::Live | Self::Dead
            | Self::SetIndex | Self::RawWrite | Self::UnsafeEnter | Self::UnsafeExit)
    }

    fn terminator(self) -> bool {
        matches!(self, Self::Jump | Self::Branch | Self::Return)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Place {
    ty: Ty,
    mutable: bool,
    drop_id: Option<u32>,
}

fn decode_ty(word: u64) -> Result<Ty, AirRecordError> {
    // Only the payload-bearing tags may have nonzero high bits.
    let [a, b, c, d, e, f, g, h] = word.to_le_bytes();
    let tag = u32::from_le_bytes([a, b, c, d]);
    let payload = u32::from_le_bytes([e, f, g, h]);
    let ty = match word {
        0 => Ty::Unit,
        1 => Ty::I64,
        2 => Ty::U64,
        3 => Ty::Bool,
        4 => Ty::SharedRef,
        5 => Ty::MutRef,
        7 => Ty::Slice,
        8 => Ty::MutSlice,
        9 => Ty::RawConst,
        10 => Ty::RawMut,
        6 | 11..=u64::MAX => match tag {
            6 => Ty::Array(payload),
            11 => Ty::Enum(payload),
            12 => Ty::Capability(payload),
            13 => Ty::Newtype(payload),
            14 => Ty::SharedNewtypeRef(payload),
            15 => Ty::MutNewtypeRef(payload),
            0..=5 | 7..=10 | 16..=u32::MAX => return Err(AirRecordError::Invalid("type")),
        },
    };
    Ok(ty)
}

impl PlaceRecord {
    fn decode(&self) -> Result<Place, AirRecordError> {
        let has_drop = self.flags & 2 != 0;
        if self.reserved != [0; 3] || self.flags & !3 != 0 || (!has_drop && self.drop_id != 0) {
            return Err(AirRecordError::Invalid("place"));
        }
        Ok(Place {
            ty: decode_ty(self.ty)?,
            mutable: self.flags & 1 != 0,
            drop_id: has_drop.then_some(self.drop_id),
        })
    }
}

/// Borrowed record columns whose wire tags and metadata have been checked.
#[derive(Clone, Copy, Debug)]
pub struct OpenAirRecord<'a> {
    ops: &'a [u8],
    flags: &'a [u8],
    data: &'a [u32],
    extra: &'a [u32],
    attrs: &'a [u32],
    locs: &'a [u32],
    block_starts: &'a [u32],
    block_kinds: &'a [u8],
    tys: &'a [u64],
    params: &'a [u64],
    places: &'a [PlaceRecord],
}

fn stage_b_layout(bytes: &[u8], root: &Verified<AirRecord>, lir: &Verified<LirMetaRecord>) -> Option<()> {
    let mut layout = Layout::new(Some(bytes));
    layout.slice(field!(root, AirRecord, ops))?;
    layout.slice(field!(root, AirRecord, flags))?;
    layout.slice(field!(root, AirRecord, tys))?;
    layout.slice(field!(root, AirRecord, data))?;
    layout.slice(field!(root, AirRecord, extra))?;
    layout.slice(field!(root, AirRecord, attrs))?;
    layout.slice(field!(root, AirRecord, locs))?;
    layout.slice(field!(root, AirRecord, block_starts))?;
    layout.slice(field!(root, AirRecord, block_kinds))?;
    layout.slice(field!(root, AirRecord, places))?;
    layout.slice(field!(root, AirRecord, params))?;
    layout.lir_record(lir)?;
    layout.root(root)
}

pub(super) fn open_stage_b_record(bytes: &[u8]) -> Result<OpenAirRecord<'_>, AirRecordError> {
    if bytes.len() > super::MAX_RECORD_BYTES {
        return Err(AirRecordError::Invalid("record size"));
    }
    let root = blaze_format::open::<AirRecord>(bytes).map_err(AirRecordError::Format)?;
    let required = record_flags::STAGE_B | record_flags::DROP_ELABORATED;
    if root.magic != BZAIR_MAGIC || root.version != BZAIR_VERSION
        || root.record_flags != required
        || root.reserved != 0
    {
        return Err(AirRecordError::Invalid("header"));
    }
    if root.metadata.repr.flags & !repr_flags::ALL != 0
        || root.metadata.blaze & !blaze_flags::ALL != 0
        || (root.metadata.repr.align != 0 && !root.metadata.repr.align.is_power_of_two())
        || (root.metadata.repr.packed != 0 && !root.metadata.repr.packed.is_power_of_two())
    {
        return Err(AirRecordError::Invalid("item metadata"));
    }
    let lir = field!(root, AirRecord, lir).target()
        .ok_or_else(|| AirRecordError::Invalid("LIR metadata"))?;
    stage_b_layout(bytes, root, lir).ok_or(AirRecordError::Invalid("layout"))?;
    let tables = LirMetaRecord::view(lir);
    // Stage B has no Stage A constant directory for template substitutions.
    if !valid_lir(tables) || tables.asm_pieces.iter().any(|p| p.kind == super::ASM_CONST_PIECE) {
        return Err(AirRecordError::Invalid("LIR metadata"));
    }
    decode_ty(root.return_ty)?;
    let columns = OpenAirRecord {
        ops: field!(root, AirRecord, ops).items().as_slice(),
        flags: field!(root, AirRecord, flags).items().as_slice(),
        data: field!(root, AirRecord, data).items().as_slice(),
        extra: field!(root, AirRecord, extra).items().as_slice(),
        attrs: field!(root, AirRecord, attrs).items().as_slice(),
        locs: field!(root, AirRecord, locs).items().as_slice(),
        block_starts: field!(root, AirRecord, block_starts).items().as_slice(),
        block_kinds: field!(root, AirRecord, block_kinds).items().as_slice(),
        tys: field!(root, AirRecord, tys).items().as_slice(),
        params: field!(root, AirRecord, params).items().as_slice(),
        places: field!(root, AirRecord, places).items().as_slice(),
    };
    // LIR uses zero for no source location and one-based span indices otherwise.
    if columns.locs.iter().any(|&loc| idx(loc) > tables.spans.len()) {
        return Err(AirRecordError::Invalid("location"));
    }
    columns.check_wire(root.return_ty)?;
    Ok(columns)
}

impl OpenAirRecord<'_> {
    fn check_wire(&self, return_ty: u64) -> Result<(), AirRecordError> {
        let count = self.ops.len();
        if count == 0
            || [self.flags.len(), self.tys.len(), self.data.len(), self.attrs.len(), self.locs.len()]
                .iter()
                .any(|&len| len != count)
            || self.block_starts.len() > count
            || self.block_starts.len() != self.block_kinds.len()
            || self.block_starts.first() != Some(&0)
            || self.block_kinds.iter().any(|&kind| kind > 3)
        {
            return Err(AirRecordError::Invalid("column lengths"));
        }

        for &ty in self.params {
            decode_ty(ty)?;
        }
        for place in self.places {
            place.decode()?;
        }
        // Establish the search order before resolving even the first branch.
        if self.block_starts.iter().zip(self.block_starts.iter().skip(1)).any(|(a, b)| a >= b)
            || !matches!(self.block_starts.last(), Some(&last) if idx(last) < count)
        {
            return Err(AirRecordError::Invalid("block extent"));
        }
        let mut offset = 0usize;
        for (block, &start) in self.block_starts.iter().enumerate() {
            let start = idx(start);
            let end = self.block_starts.get(block + 1).copied().map_or(count, idx);
            for inst in start..end {
                let &byte = self.ops.get(inst).ok_or(AirRecordError::Invalid("column lengths"))?;
                let op = Op::from_byte(byte).filter(|_| byte < 0x80)
                    .ok_or_else(|| AirRecordError::Invalid("opcode"))?;
                if op.terminator() != (inst + 1 == end) {
                    return Err(AirRecordError::Invalid("block terminator"));
                }
                if self.data.get(inst).copied().map(idx) != Some(offset)
                    || self.attrs.get(inst) != Some(&0)
                    || self.flags.get(inst) != Some(&0)
                {
                    return Err(AirRecordError::Invalid("instruction operands"));
                }
                let schema = op.operands();
                let next = offset.checked_add(schema.len()).ok_or(AirRecordError::Invalid("operand extent"))?;
                let args = self.extra.get(offset..next).ok_or(AirRecordError::Invalid("operand extent"))?;
                offset = next;
                let &ty_word = self.tys.get(inst).ok_or(AirRecordError::Invalid("column lengths"))?;
                let ty = decode_ty(ty_word)?;
                if !op.produces_value() && ty != Ty::Unit {
                    return Err(AirRecordError::Invalid("instruction type"));
                }
                for (&kind, &arg) in schema.iter().zip(args) {
                    let index = idx(arg);
                    let valid = match kind {
                        Arg::Immediate => true,
                        Arg::Place => index < self.places.len(),
                        Arg::Param => self.params.get(index) == Some(&ty_word),
                        Arg::Target => self.block_starts.binary_search(&arg).is_ok(),
                        // Block order need not be dominance order. Only within
                        // this block must the defining instruction precede use.
                        Arg::Value => {
                            let &source = self.tys.get(index)
                                .ok_or(AirRecordError::Invalid("instruction reference"))?;
                            !(inst..end).contains(&index)
                                && self.ops.get(index).copied().and_then(Op::from_byte).is_some_and(Op::produces_value)
                                && (op != Op::Return || source == return_ty)
                                && (op != Op::Branch || decode_ty(source)? == Ty::Bool)
                        }
                    };
                    if !valid {
                        return Err(AirRecordError::Invalid("instruction reference"));
                    }
                }
            }
        }
        if offset != self.extra.len() {
            return Err(AirRecordError::Invalid("operand extent"));
        }
        Ok(())
    }
}

#[cfg(test)]
use core::mem::offset_of;

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{AirBodyRecordError, AirRecordView, open_air_record};
    use blaze_format::{Header, Own, WriterOpts};
    use blaze_lir::func::LirTables;

    #[test]
    fn layout_rejects_unrepresentable_lengths_without_allocating() {
        assert!(Layout::new(None).column::<u64>(usize::MAX, 0).is_none());
        let mut far = Layout::new(None);
        far.column::<u8>(1usize << 31, 8).unwrap();
        assert!(far.finish::<AirRecord>().is_none());
        #[cfg(target_pointer_width = "64")]
        {
            let mut exact = Layout::new(None);
            exact.column::<u8>((1usize << 31) - 8, 8).unwrap();
            assert!(exact.finish::<AirRecord>().is_some());
        }
    }

    #[test]
    fn branch_targets_are_instruction_indices_at_block_starts() {
        let body = OpenAirRecord {
            ops: &[2, 27, 28], // Param, Branch, Return
            flags: &[0; 3],
            data: &[0, 1, 4],
            extra: &[0, 0, 2, 2, 0],
            attrs: &[0; 3],
            locs: &[0; 3],
            block_starts: &[0, 2],
            block_kinds: &[0, 0],
            tys: &[3, 0, 0],
            params: &[3],
            places: &[],
        };
        assert!(body.check_wire(3).is_ok());
        for target in [1, 3, u32::MAX] {
            let args = [0, 0, target, 2, 0];
            assert!(OpenAirRecord { extra: &args, ..body }.check_wire(3).is_err());
        }
        assert!(OpenAirRecord { extra: &[0, 0, 2], ..body }.check_wire(3).is_err());
    }

    #[test]
    fn previous_stage_b_layout_requires_valid_wire_columns() {
        // The v2 identity function: Param(0), Return(0). Keep the persisted tags
        // literal so moving or renumbering an opcode cannot update this fixture.
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Writer::new(WriterOpts { schema: STAGE_B_SCHEMA, alloc: Own(alloc), capacity: None });
        let ops = Placed::push(&mut out, &[2u8, 28]);
        let flags = Placed::push(&mut out, &[0u8, 0]);
        let tys = Placed::push(&mut out, &[1u64, 0]);
        let data = Placed::push(&mut out, &[0u32, 1]);
        let extra = Placed::push(&mut out, &[0u32, 0]);
        let attrs = Placed::push(&mut out, &[0u32, 0]);
        let locs = Placed::push(&mut out, &[0u32, 0]);
        let starts = Placed::push(&mut out, &[0u32]);
        let kinds = Placed::push(&mut out, &[0u8]);
        let places = Placed::push(&mut out, &[PlaceRecord { ty: 1, drop_id: 0, flags: 0, reserved: [0; 3] }]);
        let params = Placed::push(&mut out, &[1u64]);
        let tables = LirTables::new_in(Head::default(), alloc);
        let lir = LirMetaRecord::write(&mut out, tables.view());
        let at = out.next::<AirRecord>();
        // Field offsets are pinned to the original AirRecord:3 layout.
        let root = out.push(&AirRecord {
            magic: *b"BZAIR01\0",
            version: 2,
            record_flags: 3,
            return_ty: 1,
            metadata: ItemMetadata::default(),
            lir: Rel::between(at + 40, lir),
            reserved: 0,
            ops: ops.slice(at + 48),
            flags: flags.slice(at + 56),
            tys: tys.slice(at + 64),
            data: data.slice(at + 72),
            extra: extra.slice(at + 80),
            attrs: attrs.slice(at + 88),
            locs: locs.slice(at + 96),
            block_starts: starts.slice(at + 104),
            block_kinds: kinds.slice(at + 112),
            places: places.slice(at + 120),
            params: params.slice(at + 128),
        });
        let mut bytes = out.finish(root);
        assert!(matches!(open_air_record(&bytes), Ok(AirRecordView::StageB(_))));
        for (offset, value, reason) in [
            (at, 0, "header"),
            (at + 8, 1, "header"),
            (at + 12, 1, "header"),
            (at + 12, 0x83, "header"),
            (at + 16, 16, "type"),
            (at + 28, 3, "item metadata"),
            (at + 44, 1, "header"),
            (lir, 7, "LIR metadata"),
            (ops.at, 0x80, "opcode"),
            (ops.at + 1, 0, "block terminator"),
            (flags.at, 1, "instruction operands"),
            (kinds.at + 1, 1, "layout"),
            (extra.at, 1, "instruction reference"),
            (extra.at + 4, 1, "instruction reference"),
            (attrs.at, 1, "instruction operands"),
            (locs.at, 1, "location"),
            (data.at + 4, 2, "instruction operands"),
            (starts.at, 1, "column lengths"),
            (kinds.at, 4, "column lengths"),
            (places.at + 12, 4, "place"),
            (params.at, 16, "type"),
        ] {
            let byte = usize::try_from(offset).expect("fixture byte offset");
            let saved = bytes[byte];
            bytes[byte] = value;
            assert!(matches!(
                open_air_record(&bytes),
                Err(AirBodyRecordError::StageB(AirRecordError::Invalid(found))) if found == reason
            ), "corrupt byte {byte} should fail validation of {reason}");
            bytes[byte] = saved;
        }
        bytes[offset_of!(Header, schema)] ^= 1;
        assert!(matches!(open_air_record(&bytes), Err(AirBodyRecordError::Format(FormatError::Schema { .. }))));
        bytes[offset_of!(Header, schema)] ^= 1;
        // Even when the outer length is self-consistent, extra blocks are not padding.
        bytes.extend_from_slice(&[0; blaze_format::ALIGN]);
        let len = u64::try_from(bytes.len()).unwrap().to_le_bytes();
        let start = offset_of!(Header, len);
        bytes[start..start + len.len()].copy_from_slice(&len);
        assert!(matches!(open_stage_b_record(&bytes), Err(AirRecordError::Invalid("layout"))));
    }
}
