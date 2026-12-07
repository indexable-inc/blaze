//! BZAIR01 stores verified Stage B columns in the aligned Blaze record envelope.

use core::mem::offset_of;

use blaze_format::{FormatError, Placed, Record, Slice, Writer, WriterIn, WriterOpts, field};
use blaze_zir::{ItemMetadata, blaze_flags, repr_flags};

use crate::{AirFunc, Error, Op, Place, StageB, Ty, VerifiedAir};

const MAGIC: [u8; 8] = *b"BZAIR01\0";

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct PlaceRecord: 2 {
        ty: u64,
        drop_id: u32,
        flags: u8,
        reserved: [u8; 3],
    }
}

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct AirRecord: 2 {
        magic: [u8; 8],
        return_ty: u64,
        metadata: ItemMetadata,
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
        let at = out.next::<AirRecord>();
        let root = AirRecord {
            magic: MAGIC,
            return_ty: encode_ty(f.return_ty),
            metadata: f.metadata,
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

impl AirFunc<StageB> {
    /// Reopen a persisted function as owned AIR after checking the record and its instructions.
    pub fn read_record(bytes: &[u8]) -> Result<Self, AirRecordError> {
        let root = blaze_format::open::<AirRecord>(bytes).map_err(AirRecordError::Format)?;
        if root.magic != MAGIC {
            return Err(AirRecordError::Invalid("header"));
        }
        if root.metadata.repr.flags & !repr_flags::ALL != 0
            || root.metadata.blaze & !blaze_flags::ALL != 0
            || (root.metadata.repr.align != 0 && !root.metadata.repr.align.is_power_of_two())
            || (root.metadata.repr.packed != 0 && !root.metadata.repr.packed.is_power_of_two())
        {
            return Err(AirRecordError::Invalid("item metadata"));
        }
        let func = Self {
            ops: field!(root, AirRecord, ops).items().as_slice().iter().map(|&byte| {
                Op::from_byte(byte).ok_or(AirRecordError::Invalid("opcode"))
            }).collect::<Result<_, _>>()?,
            flags: field!(root, AirRecord, flags).items().as_slice().to_vec(),
            tys: field!(root, AirRecord, tys).items().as_slice().iter().copied().map(decode_ty)
                .collect::<Result<_, _>>()?,
            data: field!(root, AirRecord, data).items().as_slice().to_vec(),
            extra: field!(root, AirRecord, extra).items().as_slice().to_vec(),
            attrs: field!(root, AirRecord, attrs).items().as_slice().to_vec(),
            locs: field!(root, AirRecord, locs).items().as_slice().to_vec(),
            block_starts: field!(root, AirRecord, block_starts).items().as_slice().to_vec(),
            block_kinds: field!(root, AirRecord, block_kinds).items().as_slice().to_vec(),
            places: field!(root, AirRecord, places).items().as_slice().iter().map(PlaceRecord::decode)
                .collect::<Result<_, _>>()?,
            params: field!(root, AirRecord, params).items().as_slice().iter().copied().map(decode_ty)
                .collect::<Result<_, _>>()?,
            return_ty: decode_ty(root.return_ty)?,
            metadata: root.metadata,
            stage: core::marker::PhantomData,
        };
        func.verify().map_err(AirRecordError::Verification)?;
        Ok(func)
    }
}
