//! BZAIR01 stores verified Stage B columns in the aligned Blaze record envelope.

use core::mem::offset_of;

use blaze_format::{FormatError, Placed, Record, Rel, Slice, SpanRef, Verified, Writer, WriterIn, WriterOpts, field};
use blaze_lir::func::{
    AsmOperandRec, AsmPieceRec, AsmRec, CompoundRec, DataPositionRec, DataRec, DataRelocRec,
    Head, InlinedRec, IntrinsicRec, LirTablesView, MemAttrsRec, ParamFactsRec, ParamRec,
    RangeRec, RefRec, SigRec, SlotRec, VarRec,
};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_zir::{ItemMetadata, blaze_flags, repr_flags};

use crate::tys::{AirLirMeta, BZAIR_MAGIC, BZAIR_VERSION, air_lir_columns, record_flags};
use crate::{AirFunc, Error, Op, Place, StageB, Ty, VerifiedAir};

macro_rules! lir_meta_record {
    ($($name:ident: $ty:ty,)*) => {
        blaze_format::record! {
            #[derive(Clone, Copy)]
            pub(crate) struct LirMetaRecord: 1 {
                head: Head,
                $($name: Slice<$ty>,)*
            }
        }

        impl LirMetaRecord {
            pub(crate) fn write<P: WriterIn>(out: &mut Writer<P>, tables: LirTablesView<'_>) -> u64 {
                $(let $name = Placed::push(out, tables.$name);)*
                let at = out.next::<Self>();
                out.push(&Self {
                    head: tables.head,
                    $($name: $name.slice(at + offset_of!(Self, $name) as u64),)*
                })
            }

            pub(crate) fn view(root: &Verified<Self>) -> LirTablesView<'_> {
                LirTablesView {
                    head: root.head,
                    $($name: field!(root, LirMetaRecord, $name).items().as_slice(),)*
                }
            }

            pub(crate) fn copy(tables: LirTablesView<'_>) -> AirLirMeta using alloc: Alloc<'_> {
                AirLirMeta {
                    head: tables.head,
                    $($name: Vec::from_slice(tables.$name),)*
                }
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
    Verification(Error),
}

pub(crate) const STAGE_B_SCHEMA: blaze_format::SchemaHash = AirRecord::SCHEMA;

impl core::fmt::Display for AirRecordError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Format(error) => write!(f, "BZAIR01 envelope: {error}"),
            Self::Invalid(what) => write!(f, "invalid BZAIR01 {what}"),
            Self::Verification(error) => write!(f, "BZAIR01 verification: {error}"),
        }
    }
}

impl core::error::Error for AirRecordError {}

impl DropWith<Alloc<'_>> for AirRecordError {
    fn drop_with(self, alloc: Alloc<'_>) {
        if let Self::Verification(error) = self {
            error.drop_with(alloc);
        }
    }
}

fn encode_ty(ty: Ty) -> u64 {
    match ty {
        Ty::Unit => 0,
        Ty::I64 => 1,
        Ty::U64 => 2,
        Ty::Bool => 3,
        Ty::SharedRef => 4,
        Ty::MutRef => 5,
        Ty::Array(len) => 6 | (u64::from(len) << 32),
        Ty::Slice => 7,
        Ty::MutSlice => 8,
        Ty::RawConst => 9,
        Ty::RawMut => 10,
        Ty::Enum(id) => 11 | (u64::from(id) << 32),
        Ty::Capability(id) => 12 | (u64::from(id) << 32),
        Ty::Newtype(id) => 13 | (u64::from(id) << 32),
        Ty::SharedNewtypeRef(id) => 14 | (u64::from(id) << 32),
        Ty::MutNewtypeRef(id) => 15 | (u64::from(id) << 32),
    }
}

fn decode_ty(word: u64) -> Result<Ty, AirRecordError> {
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
        word if word as u32 == 6 => Ty::Array((word >> 32) as u32),
        word if word as u32 == 11 => Ty::Enum((word >> 32) as u32),
        word if word as u32 == 12 => Ty::Capability((word >> 32) as u32),
        word if word as u32 == 13 => Ty::Newtype((word >> 32) as u32),
        word if word as u32 == 14 => Ty::SharedNewtypeRef((word >> 32) as u32),
        word if word as u32 == 15 => Ty::MutNewtypeRef((word >> 32) as u32),
        _ => return Err(AirRecordError::Invalid("type")),
    };
    Ok(ty)
}

impl PlaceRecord {
    fn encode(place: &Place) -> Self {
        Self {
            drop_id: place.drop_id.unwrap_or(0),
            ty: encode_ty(place.ty),
            flags: u8::from(place.mutable) | (u8::from(place.drop_id.is_some()) << 1),
            reserved: [0; 3],
        }
    }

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

impl VerifiedAir<'_, StageB> {
    /// Encode checked AIR directly into the caller's record buffer.
    pub fn to_record<P: WriterIn>(&self, alloc: P) -> P::Buffer {
        let f = self.func;
        let mut out = Writer::new(WriterOpts {
            schema: AirRecord::SCHEMA,
            alloc,
            capacity: None,
        });
        let ops = Placed::push_each(&mut out, f.ops.len(), f.ops.iter().map(|op| *op as u8));
        let flags = Placed::push(&mut out, &f.flags);
        let tys = Placed::push_each(&mut out, f.tys.len(), f.tys.iter().copied().map(encode_ty));
        let data = Placed::push(&mut out, &f.data);
        let extra = Placed::push(&mut out, &f.extra);
        let attrs = Placed::push(&mut out, &f.attrs);
        let locs = Placed::push(&mut out, &f.locs);
        let block_starts = Placed::push(&mut out, &f.block_starts);
        let block_kinds = Placed::push(&mut out, &f.block_kinds);
        let places = Placed::push_each(&mut out, f.places.len(), f.places.iter().map(PlaceRecord::encode));
        let params = Placed::push_each(&mut out, f.params.len(), f.params.iter().copied().map(encode_ty));
        let lir_at = LirMetaRecord::write(&mut out, f.lir.view());
        let at = out.next::<AirRecord>();
        let root = AirRecord {
            magic: BZAIR_MAGIC,
            version: BZAIR_VERSION,
            record_flags: record_flags::STAGE_B | record_flags::DROP_ELABORATED,
            return_ty: encode_ty(f.return_ty),
            metadata: f.metadata,
            lir: Rel::between(at + offset_of!(AirRecord, lir) as u64, lir_at),
            reserved: 0,
            ops: ops.slice(at + offset_of!(AirRecord, ops) as u64),
            flags: flags.slice(at + offset_of!(AirRecord, flags) as u64),
            tys: tys.slice(at + offset_of!(AirRecord, tys) as u64),
            data: data.slice(at + offset_of!(AirRecord, data) as u64),
            extra: extra.slice(at + offset_of!(AirRecord, extra) as u64),
            attrs: attrs.slice(at + offset_of!(AirRecord, attrs) as u64),
            locs: locs.slice(at + offset_of!(AirRecord, locs) as u64),
            block_starts: block_starts.slice(at + offset_of!(AirRecord, block_starts) as u64),
            block_kinds: block_kinds.slice(at + offset_of!(AirRecord, block_kinds) as u64),
            places: places.slice(at + offset_of!(AirRecord, places) as u64),
            params: params.slice(at + offset_of!(AirRecord, params) as u64),
        };
        let root = out.push(&root);
        out.finish(root)
    }
}

/// Borrowed record columns whose wire tags and metadata have been checked.
/// Use `to_owned` to validate SSA and ownership before emission or execution.
#[derive(Clone, Copy, Debug)]
pub struct OpenAirRecord<'a> {
    pub record_flags: u32,
    pub metadata: ItemMetadata,
    pub return_ty: Ty,
    pub lir: LirTablesView<'a>,
    pub ops: &'a [u8],
    pub flags: &'a [u8],
    pub data: &'a [u32],
    pub extra: &'a [u32],
    pub attrs: &'a [u32],
    pub locs: &'a [u32],
    pub block_starts: &'a [u32],
    pub block_kinds: &'a [u8],
    tys: &'a [u64],
    params: &'a [u64],
    places: &'a [PlaceRecord],
}

pub fn open_stage_b_record(bytes: &[u8]) -> Result<OpenAirRecord<'_>, AirRecordError> {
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
    let columns = OpenAirRecord {
        record_flags: root.record_flags,
        metadata: root.metadata,
        return_ty: decode_ty(root.return_ty)?,
        lir: LirMetaRecord::view(lir),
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
    columns.check_wire()?;
    Ok(columns)
}

impl OpenAirRecord<'_> {
    fn check_wire(&self) -> Result<(), AirRecordError> {
        let count = self.ops.len();
        if count == 0
            || [self.flags.len(), self.tys.len(), self.data.len(), self.attrs.len(), self.locs.len()]
                .iter()
                .any(|&len| len != count)
            || self.block_starts.len() != self.block_kinds.len()
            || self.block_starts.first() != Some(&0)
            || self.block_kinds.iter().any(|&kind| kind > 3)
        {
            return Err(AirRecordError::Invalid("column lengths"));
        }

        let mut offset = 0usize;
        for (block, &start) in self.block_starts.iter().enumerate() {
            let start = start as usize;
            let end = self.block_starts.get(block + 1).map_or(count, |&i| i as usize);
            if start >= end || end > count {
                return Err(AirRecordError::Invalid("block extent"));
            }
            for inst in start..end {
                let byte = self.ops[inst];
                let op = Op::from_byte(byte).filter(|_| byte < 0x80)
                    .ok_or_else(|| AirRecordError::Invalid("opcode"))?;
                if op.terminator() != (inst == end - 1) {
                    return Err(AirRecordError::Invalid("block terminator"));
                }
                if offset != self.data[inst] as usize || self.attrs[inst] != 0 || self.flags[inst] != 0 {
                    return Err(AirRecordError::Invalid("instruction operands"));
                }
                offset = offset.checked_add(op.arity()).ok_or_else(|| AirRecordError::Invalid("operand extent"))?;
                decode_ty(self.tys[inst])?;
            }
        }
        if offset != self.extra.len() {
            return Err(AirRecordError::Invalid("operand extent"));
        }
        for &ty in self.params {
            decode_ty(ty)?;
        }
        for place in self.places {
            place.decode()?;
        }
        Ok(())
    }

    pub fn to_owned(&self) -> Result<AirFunc<StageB>, AirRecordError> using alloc: Alloc<'_> {
        let mut func = LinearGuard::new(AirFunc::<StageB> {
            ops: Vec::with_capacity(self.ops.len()),
            flags: Vec::from_slice(self.flags),
            tys: Vec::with_capacity(self.tys.len()),
            data: Vec::from_slice(self.data),
            extra: Vec::from_slice(self.extra),
            attrs: Vec::from_slice(self.attrs),
            locs: Vec::from_slice(self.locs),
            block_starts: Vec::from_slice(self.block_starts),
            block_kinds: Vec::from_slice(self.block_kinds),
            places: Vec::with_capacity(self.places.len()),
            params: Vec::with_capacity(self.params.len()),
            return_ty: self.return_ty,
            metadata: self.metadata,
            lir: LirMetaRecord::copy(self.lir),
            stage: core::marker::PhantomData,
        }, |func| func.drop_with(alloc));
        for &byte in self.ops {
            func.ops.push(Op::from_byte(byte).ok_or_else(|| AirRecordError::Invalid("opcode"))?);
        }
        for &word in self.tys {
            func.tys.push(decode_ty(word)?);
        }
        for &word in self.params {
            func.params.push(decode_ty(word)?);
        }
        for place in self.places {
            func.places.push(place.decode()?);
        }
        func.verify().map_err(AirRecordError::Verification)?;
        Ok(LinearGuard::dismiss(func))
    }
}

impl AirFunc<StageB> {
    pub fn to_record<P: WriterIn>(&self, writer_alloc: P) -> Result<P::Buffer, AirRecordError>
    using alloc: Alloc<'_>
    {
        let verified = self.verify().map_err(AirRecordError::Verification)?;
        Ok(verified.to_record(writer_alloc))
    }

    /// Reopen a persisted function as owned AIR after checking the record and its instructions.
    pub fn read_record(bytes: &[u8]) -> Result<Self, AirRecordError> using alloc: Alloc<'_> {
        open_stage_b_record(bytes)?.to_owned()
    }
}
