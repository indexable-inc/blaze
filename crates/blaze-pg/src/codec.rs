//! The binary format of the five storages and their one-dimensional arrays, both ways.
//!
//! | Storage | Postgres type | OID | Array OID | Binary value |
//! |---|---|---|---|---|
//! | `Boolean` | `boolean` | 16 | 1000 | one byte, 0 or 1 |
//! | `Integer` | `bigint` | 20 | 1016 | 8 bytes, big-endian two's complement |
//! | `Real` | `double precision` | 701 | 1022 | 8 bytes, the IEEE 754 bits big-endian |
//! | `Text` | `text` | 25 | 1009 | the UTF-8 bytes (no NUL: Postgres text holds none) |
//! | `Blob` | `bytea` | 17 | 1001 | the bytes |
//!
//! An array is `int32` dimensions (1, or 0 when empty), `int32` has-null flag (0 or 1), the
//! element OID, then per dimension its `int32` length and lower bound (always 1 here), then each
//! element as `int32` length (-1 for null) and its bytes. Nothing else is read: a second
//! dimension, another lower bound, another element type is refused by name.

#![blaze::sans_io]

use alloc::vec::Vec;
use core::alloc::Allocator;
use core::fmt;

use blaze_sql::desc::{Storage, ValueRef};

use crate::proto::{INT32_BYTES, MESSAGE_MOST, Reader, put_i32, put_u32};

pub const BOOL: u32 = 16;
pub const BYTEA: u32 = 17;
pub const INT8: u32 = 20;
pub const TEXT: u32 = 25;
pub const FLOAT8: u32 = 701;
pub const BOOL_ARRAY: u32 = 1000;
pub const BYTEA_ARRAY: u32 = 1001;
pub const TEXT_ARRAY: u32 = 1009;
pub const INT8_ARRAY: u32 = 1016;
pub const FLOAT8_ARRAY: u32 = 1022;

/// The bytes of a `bigint` or a `double precision`: a 64-bit word.
const WIDE: usize = size_of::<u64>();

/// Even a single-column DataRow needs a frame length, column count and field length.
const VALUE_MOST: usize = MESSAGE_MOST - 2 * INT32_BYTES - size_of::<u16>();

/// Postgres's name of the type a [`Storage::Boolean`] is sent as, written once for the OID's
/// name and the storage's.
const BOOLEAN_NAME: &str = "boolean";

/// Postgres's name of the type a [`Storage::Integer`] is sent as.
const BIGINT_NAME: &str = "bigint";

/// Postgres's name of the type a [`Storage::Real`] is sent as.
const DOUBLE_NAME: &str = "double precision";

/// Postgres's name of the type a [`Storage::Text`] is sent as.
const TEXT_NAME: &str = "text";

/// Postgres's name of the type a [`Storage::Blob`] is sent as.
const BYTEA_NAME: &str = "bytea";

/// The OID of a value of `storage`.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn scalar_oid(storage: Storage) -> u32 {
    match storage {
        Storage::Boolean => BOOL,
        Storage::Integer => INT8,
        Storage::Real => FLOAT8,
        Storage::Text => TEXT,
        Storage::Blob => BYTEA,
    }
}

/// The OID of a one-dimensional array of `storage`.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn array_oid(storage: Storage) -> u32 {
    match storage {
        Storage::Boolean => BOOL_ARRAY,
        Storage::Integer => INT8_ARRAY,
        Storage::Real => FLOAT8_ARRAY,
        Storage::Text => TEXT_ARRAY,
        Storage::Blob => BYTEA_ARRAY,
    }
}

/// A type's name for messages; OIDs this crate does not speak are named by number by the
/// caller.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn type_name(oid: u32) -> Option<&'static str> {
    Some(match oid {
        BOOL => BOOLEAN_NAME,
        BYTEA => BYTEA_NAME,
        INT8 => BIGINT_NAME,
        TEXT => TEXT_NAME,
        FLOAT8 => DOUBLE_NAME,
        BOOL_ARRAY => "boolean[]",
        BYTEA_ARRAY => "bytea[]",
        TEXT_ARRAY => "text[]",
        INT8_ARRAY => "bigint[]",
        FLOAT8_ARRAY => "double precision[]",
        23 => "integer",
        21 => "smallint",
        700 => "real",
        1043 => "character varying",
        1042 => "character",
        1700 => "numeric",
        0 => "unspecified",
        _ => return None,
    })
}

/// An OID as `bigint (OID 20)`, or `OID 12345` for one without a name here.
pub struct Oid(pub u32);

impl fmt::Display for Oid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match type_name(self.0) {
            Some(name) => write!(f, "{name} (OID {})", self.0),
            None => write!(f, "OID {}", self.0),
        }
    }
}

fn storage_name(storage: Storage) -> &'static str {
    match storage {
        Storage::Boolean => BOOLEAN_NAME,
        Storage::Integer => BIGINT_NAME,
        Storage::Real => DOUBLE_NAME,
        Storage::Text => TEXT_NAME,
        Storage::Blob => BYTEA_NAME,
    }
}

/// Why a value cannot be bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    /// The output buffer cannot grow by the length word and payload.
    OutputCapacity { additional: usize },
    /// Its bytes are longer than a message may be.
    TooLong { len: usize },
    /// A text holds a NUL at this byte, which Postgres text cannot hold.
    TextHasNul { at: usize },
    /// Element `index` of an array of `expected` is a value of `got`.
    ElementStorage { index: usize, expected: Storage, got: Storage },
}

impl fmt::Display for EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            EncodeError::OutputCapacity { additional } => {
                write!(f, "cannot reserve {additional} bytes for a binary value")
            }
            EncodeError::TooLong { len } => {
                write!(f, "its {len} bytes exceed the maximum field payload ({VALUE_MOST})")
            }
            EncodeError::TextHasNul { at } => {
                write!(f, "its text has a NUL at byte {at}, which Postgres text cannot hold")
            }
            EncodeError::ElementStorage {
                index,
                expected:
                    expected @ (Storage::Boolean
                    | Storage::Integer
                    | Storage::Real
                    | Storage::Text
                    | Storage::Blob),
                got:
                    got @ (Storage::Boolean
                    | Storage::Integer
                    | Storage::Real
                    | Storage::Text
                    | Storage::Blob),
            } => write!(
                f,
                "element {index} of an array of {} is a {} value",
                storage_name(expected),
                storage_name(got)
            ),
        }
    }
}

/// Why bytes the server sent are not a value of the storage they were read as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueError {
    /// A `storage` value of `len` bytes: boolean takes 1, bigint and double precision 8.
    Length { storage: Storage, len: usize },
    /// A boolean byte other than 0 or 1.
    Boolean { byte: u8 },
    /// Text that is not UTF-8 past this byte.
    NotUtf8 { valid_up_to: usize },
    /// A NUL byte in a Postgres text value.
    TextHasNul { at: usize },
    /// A value length below -1.
    NegativeLength { len: i32 },
    /// An array of other than 0 or 1 dimensions.
    Dimensions { dimensions: i32 },
    /// A has-null flag other than 0 or 1.
    NullFlag { flag: i32 },
    /// A null element in an array whose flag says it has none.
    NullNotFlagged { index: u32 },
    /// An array's element OID, where `expected` was asked for.
    ElementOid { expected: u32, got: u32 },
    /// An array's lower bound other than 1.
    LowerBound { bound: i32 },
    /// An array's length below 0.
    ArrayLength { len: i32 },
    /// The bytes ended inside `field`.
    Truncated { field: &'static str },
    /// Bytes after the last element.
    Trailing { bytes: usize },
}

impl fmt::Display for ValueError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ValueError::Length {
                storage:
                    storage @ (Storage::Boolean
                    | Storage::Integer
                    | Storage::Real
                    | Storage::Text
                    | Storage::Blob),
                len,
            } => {
                let want = match storage {
                    Storage::Boolean => "1 byte",
                    Storage::Integer | Storage::Real => "8 bytes",
                    Storage::Text | Storage::Blob => "a payload fitting in one DataRow",
                };
                write!(f, "a {} value of {len} bytes (it takes {want})", storage_name(storage))
            }
            ValueError::Boolean { byte } => {
                write!(f, "a boolean byte {byte} (it is 0 or 1)")
            }
            ValueError::NotUtf8 { valid_up_to } => {
                write!(f, "text that is not UTF-8 after byte {valid_up_to}")
            }
            ValueError::TextHasNul { at } => write!(f, "text with a NUL at byte {at}"),
            ValueError::NegativeLength { len } => {
                write!(f, "a value length of {len} (below -1, the null)")
            }
            ValueError::Dimensions { dimensions } => {
                write!(
                    f,
                    "an array of {dimensions} dimensions (only one-dimensional arrays are read)"
                )
            }
            ValueError::NullFlag { flag } => write!(f, "an array has-null flag of {flag} (0 or 1)"),
            ValueError::NullNotFlagged { index } => {
                write!(f, "a null element {index} in an array whose flag says it has none")
            }
            ValueError::ElementOid { expected, got } => {
                write!(f, "an array of {}, where one of {} was asked for", Oid(got), Oid(expected))
            }
            ValueError::LowerBound { bound } => {
                write!(f, "an array with lower bound {bound} (only 1 is read)")
            }
            ValueError::ArrayLength { len } => write!(f, "an array of length {len}"),
            ValueError::Truncated { field } => write!(f, "bytes that end inside the {field}"),
            ValueError::Trailing { bytes } => {
                write!(f, "{bytes} bytes after the array's last element")
            }
        }
    }
}

fn check_text(value: ValueRef<'_>) -> Result<(), EncodeError> {
    if let ValueRef::Text(text) = value {
        if let Some(at) = text.bytes().position(|b| b == 0) {
            return Err(EncodeError::TextHasNul { at });
        }
    }
    Ok(())
}

/// The bytes of a checked non-null `value`, without a length.
fn body<'v>(
    value: &ValueRef<'v>,
    scratch: &'v mut [u8; WIDE],
) -> Option<&'v [u8]> {
    Some(match *value {
        ValueRef::Null => return None,
        ValueRef::Boolean(false) => &[0],
        ValueRef::Boolean(true) => &[1],
        ValueRef::Integer(it) => {
            *scratch = it.to_be_bytes();
            scratch.as_slice()
        }
        ValueRef::Real(it) => {
            *scratch = it.to_bits().to_be_bytes();
            scratch.as_slice()
        }
        ValueRef::Text(it) => it.as_bytes(),
        ValueRef::Blob(it) => it,
    })
}

/// Reserve the whole field before writing its length (-1 for a null).
fn put_len<A: Allocator>(out: &mut Vec<u8, A>, size: Option<usize>) -> Result<(), EncodeError> {
    let len = size.unwrap_or(0);
    if len > VALUE_MOST {
        return Err(EncodeError::TooLong { len });
    }
    // At most `MESSAGE_MOST`, below `i32::MAX`, so this refuses nothing more.
    let Ok(field) = i32::try_from(len) else {
        return Err(EncodeError::TooLong { len });
    };
    let additional = INT32_BYTES + len;
    out.try_reserve(additional).map_err(|_| EncodeError::OutputCapacity { additional })?;
    put_i32(out, if size.is_some() { field } else { -1 });
    Ok(())
}

/// Writes `value` as a bind parameter or a column: its `int32` length (-1 for null), then its
/// binary bytes.
#[blaze::pure]
#[blaze::nonblocking]
pub fn encode<A: Allocator>(value: ValueRef<'_>, out: &mut Vec<u8, A>) -> Result<(), EncodeError> {
    let len = body_len(value);
    if len > VALUE_MOST {
        return Err(EncodeError::TooLong { len });
    }
    check_text(value)?;
    write_value(value, out)
}

fn write_value<A: Allocator>(value: ValueRef<'_>, out: &mut Vec<u8, A>) -> Result<(), EncodeError> {
    let mut scratch = [0u8; WIDE];
    match body(&value, &mut scratch) {
        None => put_len(out, None)?,
        Some(bytes) => {
            put_len(out, Some(bytes.len()))?;
            out.extend_from_slice(bytes);
        }
    }
    Ok(())
}

/// Payload bytes excluding the length word. No payload is copied for sizing.
pub(crate) fn body_len(value: ValueRef<'_>) -> usize {
    match value {
        ValueRef::Null => 0,
        ValueRef::Boolean(_) => 1,
        ValueRef::Integer(_) | ValueRef::Real(_) => WIDE,
        ValueRef::Text(text) => text.len(),
        ValueRef::Blob(bytes) => bytes.len(),
    }
}

pub(crate) fn array_len(items: &[ValueRef<'_>]) -> usize {
    let header_words = if items.is_empty() { 3 } else { 5 };
    let minimum = items.len().saturating_add(header_words).saturating_mul(INT32_BYTES);
    if minimum > VALUE_MOST {
        return minimum;
    }
    let mut len = minimum;
    for &item in items {
        len = len.saturating_add(body_len(item));
        if len > VALUE_MOST {
            break;
        }
    }
    len
}

/// Writes a one-dimensional array of `storage` holding `items` (nulls allowed), with its
/// `int32` length first, as a bind parameter.
#[blaze::pure]
#[blaze::nonblocking]
pub fn encode_array<A: Allocator>(
    storage: Storage,
    items: &[ValueRef<'_>],
    out: &mut Vec<u8, A>,
) -> Result<(), EncodeError> {
    let len = array_len(items);
    let Ok(count) = i32::try_from(items.len()) else {
        return Err(EncodeError::TooLong { len });
    };
    if len > VALUE_MOST {
        return Err(EncodeError::TooLong { len });
    }
    // A malformed element must not force a reservation for the entire array.
    let mut has_null = false;
    for (index, item) in items.iter().enumerate() {
        match item.storage() {
            None => has_null = true,
            Some(got) if got != storage => {
                return Err(EncodeError::ElementStorage { index, expected: storage, got });
            }
            Some(_) => check_text(*item)?,
        }
    }
    let mark = out.len();
    put_len(out, Some(len))?;
    put_i32(out, i32::from(!items.is_empty()));
    put_i32(out, i32::from(has_null));
    put_u32(out, scalar_oid(storage));
    if !items.is_empty() {
        put_i32(out, count);
        put_i32(out, 1);
    }
    for &item in items {
        if let Err(error) = write_value(item, out) {
            out.truncate(mark);
            return Err(error);
        }
    }
    Ok(())
}

/// The value of `storage` in `bytes` (`None` is the null).
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn decode(storage: Storage, bytes: Option<&[u8]>) -> Result<ValueRef<'_>, ValueError> {
    let Some(bytes) = bytes else {
        return Ok(ValueRef::Null);
    };
    if bytes.len() > VALUE_MOST {
        return Err(ValueError::Length { storage, len: bytes.len() });
    }
    let eight = |bytes: &[u8]| -> Result<[u8; WIDE], ValueError> {
        let Ok(word) = <[u8; WIDE]>::try_from(bytes) else {
            return Err(ValueError::Length { storage, len: bytes.len() });
        };
        Ok(word)
    };
    Ok(match storage {
        Storage::Boolean => match *bytes {
            [0] => ValueRef::Boolean(false),
            [1] => ValueRef::Boolean(true),
            [byte] => return Err(ValueError::Boolean { byte }),
            _ => return Err(ValueError::Length { storage, len: bytes.len() }),
        },
        Storage::Integer => ValueRef::Integer(i64::from_be_bytes(eight(bytes)?)),
        Storage::Real => ValueRef::Real(f64::from_bits(u64::from_be_bytes(eight(bytes)?))),
        Storage::Text => match core::str::from_utf8(bytes) {
            Ok(text) => {
                if let Some(at) = text.bytes().position(|b| b == 0) {
                    return Err(ValueError::TextHasNul { at });
                }
                ValueRef::Text(text)
            }
            Err(error) => return Err(ValueError::NotUtf8 { valid_up_to: error.valid_up_to() }),
        },
        Storage::Blob => ValueRef::Blob(bytes),
    })
}

/// Splits one length-prefixed value off `bytes`: `None` for the null. `field` names it in
/// errors.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub(crate) fn split_value<'a>(
    bytes: &mut &'a [u8],
    field: &'static str,
) -> Result<Option<&'a [u8]>, ValueError> {
    let mut reader = Reader::new(*bytes);
    let Ok(len) = reader.i32(field) else {
        return Err(ValueError::Truncated { field });
    };
    if len == -1 {
        *bytes = reader.rest();
        return Ok(None);
    }
    let Ok(len) = usize::try_from(len) else {
        return Err(ValueError::NegativeLength { len });
    };
    let value = reader.take(len, field).map_err(|_| ValueError::Truncated { field })?;
    *bytes = reader.rest();
    Ok(Some(value))
}

/// The elements of a one-dimensional array of `storage` whose binary bytes are `bytes`
/// (without the value's own length). The header is checked here, each element as it is read.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn decode_array(storage: Storage, bytes: &[u8]) -> Result<Elements<'_>, ValueError> {
    if bytes.len() > VALUE_MOST {
        return Err(ValueError::Length { storage, len: bytes.len() });
    }
    let mut reader = Reader::new(bytes);
    let mut int = |field: &'static str| -> Result<i32, ValueError> {
        let Ok(value) = reader.i32(field) else {
            return Err(ValueError::Truncated { field });
        };
        Ok(value)
    };
    let dimensions = int("array's dimensions")?;
    let flag = int("array's has-null flag")?;
    // An OID is unsigned; the header writes it in an `int32`'s bits.
    let element = u32::from_ne_bytes(int("array's element OID")?.to_ne_bytes());
    if !(0..=1).contains(&flag) {
        return Err(ValueError::NullFlag { flag });
    }
    if element != scalar_oid(storage) {
        return Err(ValueError::ElementOid { expected: scalar_oid(storage), got: element });
    }
    let left = match dimensions {
        0 => 0,
        1 => {
            let len = int("array's length")?;
            let bound = int("array's lower bound")?;
            if bound != 1 {
                return Err(ValueError::LowerBound { bound });
            }
            match u32::try_from(len) {
                Ok(len) => len,
                Err(_) => return Err(ValueError::ArrayLength { len }),
            }
        }
        dimensions => return Err(ValueError::Dimensions { dimensions }),
    };
    // Do not expose an impossible count to left() or size_hint().
    let rest = reader.rest();
    if blaze_int::idx(left) > rest.len() / INT32_BYTES {
        return Err(ValueError::Truncated { field: "array's elements" });
    }
    Ok(Elements { storage, rest, left, index: 0, nulls: flag == 1, failure: None })
}

/// The elements of an array, decoded as they are read: an error ends it.
#[derive(Clone, Debug)]
pub struct Elements<'a> {
    storage: Storage,
    rest: &'a [u8],
    left: u32,
    index: u32,
    nulls: bool,
    failure: Option<ValueError>,
}

impl<'a> Elements<'a> {
    /// How many elements are still to come, as the header says.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn left(&self) -> u32 {
        self.left
    }

    /// After the last element: the array's bytes are used up.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn finish(&self) -> Result<(), ValueError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        match (self.left, self.rest.len()) {
            (0, 0) => Ok(()),
            (0, bytes) => Err(ValueError::Trailing { bytes }),
            (_, _) => Err(ValueError::Truncated { field: "array's elements" }),
        }
    }
}

impl<'a> Iterator for Elements<'a> {
    type Item = Result<ValueRef<'a>, ValueError>;

    /// At most the elements the header counts; at least one while any is left, as an error
    /// ends the array after itself.
    fn size_hint(&self) -> (usize, Option<usize>) {
        (usize::from(self.left > 0), Some(blaze_int::idx(self.left)))
    }

    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn next(&mut self) -> Option<Self::Item> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let index = self.index;
        self.index = self.index.saturating_add(1);
        let result = (|| {
            let value = split_value(&mut self.rest, "array element")?;
            if value.is_none() && !self.nulls {
                return Err(ValueError::NullNotFlagged { index });
            }
            decode(self.storage, value)
        })();
        if let Err(error) = &result {
            // An error ends the array: nothing after it is read.
            self.failure = Some(*error);
            self.left = 0;
            self.rest = &[];
        }
        Some(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejected_fields_do_not_consume_input_or_reserve_output() {
        for len in [-2i32, 1, i32::MAX] {
            let bytes = len.to_be_bytes();
            let mut rest = bytes.as_slice();
            assert!(split_value(&mut rest, "field").is_err());
            assert_eq!(rest, bytes.as_slice());
        }
        let mut out = Vec::new();
        let len = VALUE_MOST + 1;
        assert_eq!(put_len(&mut out, Some(len)), Err(EncodeError::TooLong { len }));
        let items = [ValueRef::Text("ok"), ValueRef::Text("a\0")];
        assert_eq!(
            encode_array(Storage::Text, &items, &mut out),
            Err(EncodeError::TextHasNul { at: 1 })
        );
        assert_eq!(out.capacity(), 0);
    }

    #[test]
    fn failed_array_iteration_cannot_finish_successfully() -> Result<(), ValueError> {
        let mut bytes = Vec::new();
        put_i32(&mut bytes, 1);
        put_i32(&mut bytes, 0);
        put_u32(&mut bytes, TEXT);
        put_i32(&mut bytes, 1);
        put_i32(&mut bytes, 1);
        put_i32(&mut bytes, 1);
        bytes.push(0xff);
        let mut items = decode_array(Storage::Text, &bytes)?;
        let error = ValueError::NotUtf8 { valid_up_to: 0 };
        assert_eq!(items.next(), Some(Err(error)));
        assert_eq!(items.next(), None);
        assert_eq!(items.finish(), Err(error));
        Ok(())
    }
}
