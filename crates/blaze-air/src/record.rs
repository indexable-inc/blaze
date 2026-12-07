//! BZAIR01 stores verified Stage B columns in the aligned Blaze record envelope.

use core::mem::offset_of;

use blaze_format::{FormatError, Placed, Record, Slice, Writer, WriterIn, WriterOpts, field};

use crate::{AirFunc, Error, Op, Place, StageB, Ty, VerifiedAir};

const MAGIC: [u8; 8] = *b"BZAIR01\0";

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct PlaceRecord: 1 {
        drop_id: u32,
        ty: u8,
        flags: u8,
        reserved: u16,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct AirRecord: 1 {
        magic: [u8; 8],
        return_ty: u8,
        reserved: [u8; 3],
        ops: Slice<u8>,
        flags: Slice<u8>,
        tys: Slice<u8>,
        data: Slice<u32>,
        extra: Slice<u32>,
        attrs: Slice<u32>,
        locs: Slice<u32>,
        block_starts: Slice<u32>,
        block_kinds: Slice<u8>,
        places: Slice<PlaceRecord>,
        params: Slice<u8>,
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

fn ty(byte: u8) -> Result<Ty, AirRecordError> {
    [Ty::Unit, Ty::I64, Ty::U64, Ty::Bool, Ty::SharedRef, Ty::MutRef]
        .get(byte as usize)
        .copied()
        .ok_or(AirRecordError::Invalid("type"))
}

impl PlaceRecord {
    fn encode(place: &Place) -> Self {
        Self {
            drop_id: place.drop_id.unwrap_or(0),
            ty: place.ty as u8,
            flags: u8::from(place.mutable) | (u8::from(place.drop_id.is_some()) << 1),
            reserved: 0,
        }
    }

    fn decode(&self) -> Result<Place, AirRecordError> {
        let has_drop = self.flags & 2 != 0;
        if self.reserved != 0 || self.flags & !3 != 0 || (!has_drop && self.drop_id != 0) {
            return Err(AirRecordError::Invalid("place"));
        }
        Ok(Place {
            ty: ty(self.ty)?,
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
        let tys = Placed::push_each(&mut out, f.tys.len(), f.tys.iter().map(|ty| *ty as u8));
        let data = Placed::push(&mut out, &f.data);
        let extra = Placed::push(&mut out, &f.extra);
        let attrs = Placed::push(&mut out, &f.attrs);
        let locs = Placed::push(&mut out, &f.locs);
        let block_starts = Placed::push(&mut out, &f.block_starts);
        let block_kinds = Placed::push(&mut out, &f.block_kinds);
        let places = Placed::push_each(&mut out, f.places.len(), f.places.iter().map(PlaceRecord::encode));
        let params = Placed::push_each(&mut out, f.params.len(), f.params.iter().map(|ty| *ty as u8));
        let at = out.next::<AirRecord>();
        let root = AirRecord {
            magic: MAGIC,
            return_ty: f.return_ty as u8,
            reserved: [0; 3],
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
        if root.magic != MAGIC || root.reserved != [0; 3] {
            return Err(AirRecordError::Invalid("header"));
        }
        let func = Self {
            ops: field!(root, AirRecord, ops).items().as_slice().iter().map(|&byte| {
                Op::from_byte(byte).ok_or(AirRecordError::Invalid("opcode"))
            }).collect::<Result<_, _>>()?,
            flags: field!(root, AirRecord, flags).items().as_slice().to_vec(),
            tys: field!(root, AirRecord, tys).items().as_slice().iter().copied().map(ty)
                .collect::<Result<_, _>>()?,
            data: field!(root, AirRecord, data).items().as_slice().to_vec(),
            extra: field!(root, AirRecord, extra).items().as_slice().to_vec(),
            attrs: field!(root, AirRecord, attrs).items().as_slice().to_vec(),
            locs: field!(root, AirRecord, locs).items().as_slice().to_vec(),
            block_starts: field!(root, AirRecord, block_starts).items().as_slice().to_vec(),
            block_kinds: field!(root, AirRecord, block_kinds).items().as_slice().to_vec(),
            places: field!(root, AirRecord, places).items().as_slice().iter().map(PlaceRecord::decode)
                .collect::<Result<_, _>>()?,
            params: field!(root, AirRecord, params).items().as_slice().iter().copied().map(ty)
                .collect::<Result<_, _>>()?,
            return_ty: ty(root.return_ty)?,
            stage: core::marker::PhantomData,
        };
        func.verify().map_err(AirRecordError::Verification)?;
        Ok(func)
    }
}
