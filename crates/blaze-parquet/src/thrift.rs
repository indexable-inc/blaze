//! Thrift's compact protocol, the subset Parquet's footer and page headers use
//! (https://github.com/apache/thrift/blob/master/doc/specs/thrift-compact-protocol.md): structs
//! of fields, each a header (the id's delta from the last in its low nibble's partner, or the
//! id itself as a zigzag varint) and a value; varints, zigzag, binary as a length and bytes,
//! lists of one element type, booleans in the field header.
//!
//! The encoder appends to the caller's buffer. The decoder reads a slice: every length is held
//! to the bytes left, a varint to ten bytes, a nesting to [`DEPTH`], so a hostile footer is a
//! typed refusal, never a large allocation or a deep recursion.

use core::alloc::Allocator;

use blaze_int::Int;
use blaze_own::{Alloc, AllocFailure, Vec, cap};

use crate::ParquetError;

/// The compact protocol's type codes.
pub(crate) const TRUE: u8 = 1;
pub(crate) const FALSE: u8 = 2;
pub(crate) const BYTE: u8 = 3;
pub(crate) const I16: u8 = 4;
pub(crate) const I32: u8 = 5;
pub(crate) const I64: u8 = 6;
pub(crate) const DOUBLE: u8 = 7;
pub(crate) const BINARY: u8 = 8;
pub(crate) const LIST: u8 = 9;
pub(crate) const SET: u8 = 10;
pub(crate) const MAP: u8 = 11;
pub(crate) const STRUCT: u8 = 12;

/// How deep structs and lists may nest in what is read: Parquet's footer nests five deep.
pub(crate) const DEPTH: u32 = 32;

/// Zigzag is blaze-kit's `codec`, LEB128 is blaze-leb128; an `i32` zigzags as the `i64` it
/// widens to.
pub(crate) use blaze_kit::codec::zigzag;

/// Thrift writes to either the caller's file buffer or a merge's capability buffer.
pub(crate) trait ByteSink {
    fn byte_len(&self) -> usize;
    fn append_bytes(&mut self, bytes: &[u8]) -> Result<(), AllocFailure>;
}

impl<A: Allocator> ByteSink for Vec<u8, A> {
    fn byte_len(&self) -> usize { self.len() }

    fn append_bytes(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        self.try_extend_from_slice(bytes)
    }
}

impl ByteSink for (&mut cap::Vec<u8>, Alloc<'_>) {
    fn byte_len(&self) -> usize { self.0.len() }

    fn append_bytes(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        with alloc = self.1 { self.0.try_extend_from_slice(bytes) }
    }
}

pub(crate) fn varint(out: &mut impl ByteSink, value: u64) -> Result<(), crate::levels::Refused> {
    let (bytes, len) = blaze_leb128::encode_u64(value);
    let data = bytes.get(..len).ok_or(crate::levels::Refused)?;
    if out.append_bytes(data).is_err() {
        return Err(crate::levels::Refused);
    }
    Ok(())
}

/// The first failed write stops all further appends, including nested fields.
/// The outermost end reports it to the caller.
pub(crate) struct Struct<'a, S: ByteSink> {
    out: &'a mut S,
    last: i16,
    error: Option<ParquetError>,
}

impl<'a, S: ByteSink> Struct<'a, S> {
    pub(crate) fn new(out: &'a mut S) -> Struct<'a, S> {
        Struct { out, last: 0, error: None }
    }

    fn bytes(&mut self, bytes: &[u8]) {
        if self.error.is_none() && self.out.append_bytes(bytes).is_err() {
            self.error = Some(ParquetError::TooLarge { column: crate::column_name(""), what: "Thrift output allocation refused" });
        }
    }

    fn byte(&mut self, byte: u8) {
        self.bytes(&[byte]);
    }

    fn number(&mut self, value: u64) {
        if self.error.is_none() && varint(self.out, value).is_err() {
            self.error = Some(ParquetError::TooLarge { column: crate::column_name(""), what: "Thrift integer allocation refused" });
        }
    }

    // Compact sizes use an unsigned varint but must fit the reader's signed i32.
    fn size(&mut self, len: usize) {
        if self.error.is_some() {
            return;
        }
        if i32::try_from(len).is_err() {
            self.error = Some(ParquetError::TooLarge { column: crate::column_name(""), what: "Thrift size past i32" });
            return;
        }
        self.number(len.widen_to::<u64>());
    }

    fn nested(&mut self, fields: impl FnOnce(&mut Struct<'_, S>)) {
        let last = self.last;
        self.last = 0;
        fields(self);
        self.byte(0);
        self.last = last;
    }

    fn header(&mut self, id: i16, ty: u8) {
        let delta = i32::from(id) - i32::from(self.last);
        if (1..=15).contains(&delta) {
            self.byte(u32::from_ne_bytes(delta.to_ne_bytes()).truncate_to::<u8>() << 4 | ty);
        } else {
            self.byte(ty);
            self.number(zigzag(i64::from(id)));
        }
        self.last = id;
    }

    pub(crate) fn bool(&mut self, id: i16, value: bool) {
        self.header(id, if value { TRUE } else { FALSE });
    }

    pub(crate) fn i8(&mut self, id: i16, value: i8) {
        self.header(id, BYTE);
        self.byte(u8::from_ne_bytes(value.to_ne_bytes()));
    }

    pub(crate) fn i16(&mut self, id: i16, value: i16) {
        self.header(id, I16);
        self.number(zigzag(i64::from(value)));
    }

    pub(crate) fn i32(&mut self, id: i16, value: i32) {
        self.header(id, I32);
        self.number(zigzag(i64::from(value)));
    }

    pub(crate) fn i64(&mut self, id: i16, value: i64) {
        self.header(id, I64);
        self.number(zigzag(value));
    }

    pub(crate) fn binary(&mut self, id: i16, value: &[u8]) {
        self.header(id, BINARY);
        self.size(value.len());
        self.bytes(value);
    }

    /// A field of a struct, written by `fields`.
    pub(crate) fn strukt(&mut self, id: i16, fields: impl FnOnce(&mut Struct<'_, S>)) {
        self.header(id, STRUCT);
        self.nested(fields);
    }

    /// A field of an empty struct: a union's arm of no value (`STRING`, `LIST`, `NANOS`).
    pub(crate) fn empty(&mut self, id: i16) {
        self.strukt(id, |_| {});
    }

    /// A field of a list of `len` structs, each written by `each`.
    pub(crate) fn structs<T>(
        &mut self,
        id: i16,
        items: &[T],
        mut each: impl FnMut(&mut Struct<'_, S>, &T),
    ) {
        self.list_head(id, STRUCT, items.len());
        for item in items {
            if self.error.is_some() {
                break;
            }
            self.nested(|s| each(s, item));
        }
    }

    /// A field of a list of `len` structs, each written by `each` alike.
    pub(crate) fn repeated(&mut self, id: i16, len: usize, mut each: impl FnMut(&mut Struct<'_, S>)) {
        self.list_head(id, STRUCT, len);
        for _ in 0..len {
            if self.error.is_some() {
                break;
            }
            self.nested(&mut each);
        }
    }

    pub(crate) fn i32s(&mut self, id: i16, items: impl ExactSizeIterator<Item = i32>) {
        self.list_head(id, I32, items.len());
        for item in items {
            if self.error.is_some() {
                break;
            }
            self.number(zigzag(i64::from(item)));
        }
    }

    pub(crate) fn binaries<'b>(&mut self, id: i16, items: impl ExactSizeIterator<Item = &'b [u8]>) {
        self.list_head(id, BINARY, items.len());
        for item in items {
            if self.error.is_some() {
                break;
            }
            self.size(item.len());
            self.bytes(item);
        }
    }

    fn list_head(&mut self, id: i16, ty: u8, len: usize) {
        self.header(id, LIST);
        match u8::try_from(len) {
            Ok(short @ 0..15) => self.byte(short << 4 | ty),
            Ok(15..=u8::MAX) | Err(_) => {
                self.byte(0xF0 | ty);
                self.size(len);
            }
        }
    }

    /// The struct's end (a stop byte).
    pub(crate) fn end(mut self) -> Result<(), ParquetError> {
        self.byte(0);
        match self.error {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }
}

/// Compact-protocol bytes being read.
pub(crate) struct In<'a> {
    bytes: &'a [u8],
    at: usize,
    depth: u32,
    metadata_left: usize,
}

impl<'a> In<'a> {
    pub(crate) fn new(bytes: &'a [u8]) -> In<'a> {
        In { bytes, at: 0, depth: 0, metadata_left: 1 << 30 }
    }

    // Bound decoded bytes across the entire footer, including lists of tiny
    // wire records whose in-memory representation can be much larger.
    pub(crate) fn charge(&mut self, bytes: usize) -> Result<(), ParquetError> {
        self.metadata_left = self.metadata_left.checked_sub(bytes).ok_or_else(|| ParquetError::TooLarge {
            column: crate::column_name(""), what: "decoded Thrift metadata exceeds 1 GiB",
        })?;
        Ok(())
    }

    /// How many bytes were read.
    pub(crate) fn read(&self) -> usize {
        self.at
    }

    fn left(&self) -> usize {
        self.bytes.len() - self.at
    }

    fn bad(&self, what: &'static str) -> ParquetError {
        ParquetError::Thrift { what, at: self.at }
    }

    pub(crate) fn byte(&mut self) -> Result<u8, ParquetError> {
        let byte = *self.bytes.get(self.at).ok_or(ParquetError::Truncated { what: "thrift", at: self.at })?;
        self.at += 1;
        Ok(byte)
    }

    /// A LEB128 value (blaze-leb128, the one home); an overlong one is named at its first byte.
    pub(crate) fn varint(&mut self) -> Result<u64, ParquetError> {
        blaze_leb128::read_u64_shortest(self.bytes, &mut self.at).map_err(|error| match error {
            blaze_leb128::LebError::Truncated => ParquetError::Truncated { what: "thrift", at: self.bytes.len() },
            blaze_leb128::LebError::Overflow => self.bad("a varint past 64 bits"),
            blaze_leb128::LebError::NotShortest { .. } => self.bad("a nonminimal varint"),
            blaze_leb128::LebError::PlaceTooSmall { .. } => self.bad("a varint buffer too small"),
        })
    }

    pub(crate) fn i64(&mut self) -> Result<i64, ParquetError> {
        Ok(blaze_kit::codec::unzigzag(self.varint()?))
    }

    pub(crate) fn i32(&mut self) -> Result<i32, ParquetError> {
        let Ok(value) = i32::try_from(self.i64()?) else {
            return Err(self.bad("an i32 out of range"));
        };
        Ok(value)
    }

    pub(crate) fn i16(&mut self) -> Result<i16, ParquetError> {
        let Ok(value) = i16::try_from(self.i64()?) else {
            return Err(self.bad("an i16 out of range"));
        };
        Ok(value)
    }

    pub(crate) fn i8(&mut self) -> Result<i8, ParquetError> {
        Ok(i8::from_ne_bytes(self.byte()?.to_ne_bytes()))
    }

    // Compact sizes are nonnegative i32s encoded without zigzag.
    fn size(&mut self) -> Result<usize, ParquetError> {
        let Ok(len) = i32::try_from(self.varint()?) else {
            return Err(self.bad("a size past i32"));
        };
        let Ok(size) = usize::try_from(len) else {
            return Err(self.bad("a size past memory"));
        };
        Ok(size)
    }

    pub(crate) fn binary(&mut self) -> Result<&'a [u8], ParquetError> {
        let len = self.size()?;
        let end = self.at.checked_add(len).ok_or_else(|| self.bad("a binary past memory"))?;
        let out = self.bytes.get(self.at..end).ok_or(ParquetError::Truncated { what: "a thrift binary", at: self.at })?;
        self.charge(len)?;
        self.at = end;
        Ok(out)
    }

    pub(crate) fn string(&mut self) -> Result<&'a str, ParquetError> {
        let at = self.at;
        let Ok(text) = core::str::from_utf8(self.binary()?) else {
            return Err(ParquetError::Thrift { what: "a string not UTF-8", at });
        };
        Ok(text)
    }

    /// The next field's id and type, after `last`'s; `None` at the struct's end.
    pub(crate) fn field(&mut self, last: &mut i16) -> Result<Option<(i16, u8)>, ParquetError> {
        let byte = self.byte()?;
        if byte == 0 {
            return Ok(None);
        }
        let ty = byte & 0x0F;
        if !(TRUE..=STRUCT).contains(&ty) {
            return Err(self.bad("an unknown thrift field type"));
        }
        let delta = byte >> 4;
        let id = if delta == 0 {
            self.i16()?
        } else {
            last.checked_add(i16::from(delta)).ok_or_else(|| self.bad("a field id past i16"))?
        };
        *last = id;
        Ok(Some((id, ty)))
    }

    /// A list's element type and length, the length held to the bytes left (every element
    /// takes at least one).
    pub(crate) fn list_head(&mut self) -> Result<(u8, usize), ParquetError> {
        let byte = self.byte()?;
        let ty = byte & 0x0F;
        if !(TRUE..=STRUCT).contains(&ty) {
            return Err(self.bad("an unknown thrift element type"));
        }
        let len = match byte >> 4 {
            15 => self.size()?,
            short => usize::from(short),
        };
        if len > self.left() {
            return Err(ParquetError::Truncated { what: "a thrift list", at: self.at });
        }
        Ok((ty, len))
    }

    /// A boolean field's value, from its header's type.
    pub(crate) fn bool_of(&self, ty: u8) -> Result<bool, ParquetError> {
        match ty {
            TRUE => Ok(true),
            FALSE => Ok(false),
            _ => Err(self.bad("a bool field of another type")),
        }
    }

    /// Into a nested struct or list: refused past [`DEPTH`].
    pub(crate) fn enter(&mut self) -> Result<(), ParquetError> {
        if self.depth >= DEPTH {
            return Err(self.bad("structs nested too deep"));
        }
        self.depth += 1;
        Ok(())
    }

    pub(crate) fn leave(&mut self) {
        self.depth -= 1;
    }

    /// Past a value of type `ty` this reader has no use for.
    pub(crate) fn skip(&mut self, ty: u8) -> Result<(), ParquetError> {
        match ty {
            TRUE | FALSE => Ok(()),
            BYTE => self.byte().map(drop),
            I16 => self.i16().map(drop),
            I32 => self.i32().map(drop),
            I64 => self.i64().map(drop),
            DOUBLE => {
                if self.left() < 8 {
                    return Err(ParquetError::Truncated { what: "a thrift double", at: self.at });
                }
                self.at += 8;
                Ok(())
            }
            BINARY => self.binary().map(drop),
            LIST | SET => {
                self.enter()?;
                let (elem, len) = self.list_head()?;
                for _ in 0..len {
                    self.skip_element(elem)?;
                }
                self.leave();
                Ok(())
            }
            MAP => {
                self.enter()?;
                let len = self.size()?;
                if len > 0 {
                    let types = self.byte()?;
                    if len > self.left() / 2 {
                        return Err(ParquetError::Truncated { what: "a thrift map", at: self.at });
                    }
                    for _ in 0..len {
                        self.skip_element(types >> 4)?;
                        self.skip_element(types & 0x0F)?;
                    }
                }
                self.leave();
                Ok(())
            }
            STRUCT => self.strukt(|_, _, _| Ok(false)),
            _ => Err(self.bad("an unknown thrift type")),
        }
    }

    /// An element of a list: a boolean is a byte of its own there.
    fn skip_element(&mut self, ty: u8) -> Result<(), ParquetError> {
        match ty {
            TRUE | FALSE => {
                let value = self.byte()?;
                self.bool_of(value).map(drop)
            }
            _ => self.skip(ty),
        }
    }

    /// The fields of a struct, each given to `field` (its id and type), which reads its value
    /// or says `false` to skip it.
    pub(crate) fn strukt(
        &mut self,
        mut field: impl FnMut(&mut In<'a>, i16, u8) -> Result<bool, ParquetError>,
    ) -> Result<(), ParquetError> {
        self.enter()?;
        let mut last = 0;
        // Every field understood by Parquet fits this mask. In particular,
        // do not allow a second length or count to overwrite a rejected one.
        let mut seen = 0u64;
        while let Some((id, ty)) = self.field(&mut last)? {
            if let Ok(shift) = u32::try_from(id) {
                if let Some(bit) = 1u64.checked_shl(shift) {
                    if seen & bit != 0 {
                        return Err(self.bad("duplicate thrift field"));
                    }
                    seen |= bit;
                }
            }
            if !field(self, id, ty)? {
                self.skip(ty)?;
            }
        }
        self.leave();
        Ok(())
    }

    /// Refused unless `ty` is `want`: a field of a known id and another type.
    pub(crate) fn require_type(&self, ty: u8, want: u8, what: &'static str) -> Result<(), ParquetError> {
        if ty == want { Ok(()) } else { Err(self.bad(what)) }
    }

    /// A list of `want` elements, each read by `each`.
    pub(crate) fn list(
        &mut self,
        want: u8,
        what: &'static str,
        mut each: impl FnMut(&mut In<'a>) -> Result<(), ParquetError>,
    ) -> Result<(), ParquetError> {
        self.enter()?;
        let (ty, len) = self.list_head()?;
        if ty != want {
            return Err(self.bad(what));
        }
        for _ in 0..len {
            each(self)?;
        }
        self.leave();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{In, LIST, STRUCT};
    use crate::ParquetError;

    #[test]
    fn compact_varints_reject_padding_and_tenth_byte_overflow() {
        let invalid: [&[u8]; 3] = [
            &[0x80, 0],
            &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 2],
            &[0x80; 10],
        ];
        for bytes in invalid {
            let mut input = In::new(bytes);
            assert!(matches!(input.varint(), Err(ParquetError::Thrift { at: 0, .. })));
            assert_eq!(input.read(), 0);
        }
    }

    #[test]
    fn malformed_compact_collections_and_duplicate_fields_fail() -> Result<(), ParquetError> {
        assert!(In::new(&[0x0f]).skip(LIST).is_err());
        assert!(In::new(&[0xf5, 0x80, 0x80, 0x80, 0x80, 8]).skip(LIST).is_err());
        assert!(In::new(&[0x19; 34]).skip(LIST).is_err());
        assert!(In::new(&[0x15, 1, 0x05, 2, 0, 0]).strukt(|_, _, _| Ok(false)).is_err());
        assert!(In::new(&[0x15, 1, 0x05, 2, 0, 0]).skip(STRUCT).is_err());
        let mut input = In::new(&[1, 42]);
        input.charge(1 << 30)?;
        assert!(matches!(input.binary(), Err(ParquetError::TooLarge { .. })));
        Ok(())
    }
}
