//! Strict typed SQL values, packed row encoding (`BZRW01`), and order-preserving sortable keys.
//!
//! - [`Value`] has lossless bidirectional conversion with [`blaze_sql::desc::ValueRef`] and
//!   [`blaze_sql::desc::Storage`].
//! - Every write validates against [`blaze_sql::schema::Table`] (SQLite `STRICT` mode always on).
//! - Sortable key encoding maps `Null`, `Bool`, `Int(i64)`, `Real(f64)`, `Text`, and `Blob` to
//!   self-delimiting byte sequences whose unsigned lexicographic byte order matches SQL total
//!   order (`NULL` < `false` < `true`, `i64::MIN..=i64::MAX`, IEEE-754 finite reals with `-0.0 ==
//!   +0.0`, UTF-8 text, and raw blobs), enabling direct B+Tree range scans for `ORDER BY` and
//!   `<` / `<=` / `>` / `>=` / `BETWEEN` predicates.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
use core::str;

use blaze_int::Int;
use blaze_own::{Alloc, Erased, String, ThinArcSlice, cap::Vec};
use blaze_sql::desc::{Storage, ValueRef};
use blaze_sql::schema::Table;

use crate::catalog::CatalogTable;
use crate::error::DbError;
use crate::exec::Row;

/// Packed row wire header magic (`"BZRW01"`).
pub const ROW_MAGIC: [u8; 6] = *b"BZRW01";

/// Maximum encoded row payload bytes fitting cleanly inside one 4 KiB B+Tree leaf page.
pub const MAX_ROW_BYTES: usize = 3800;

/// Maximum encoded B+Tree key bytes (supports composite secondary-index keys).
pub const MAX_KEY_BYTES: usize = 1024;

// Wire & sort-key type discriminant tags (1 byte each).
const TAG_NULL: u8 = 0x00;
const TAG_BOOL: u8 = 0x01;
const TAG_INT: u8 = 0x02;
const TAG_REAL: u8 = 0x03;
const TAG_TEXT: u8 = 0x04;
const TAG_BLOB: u8 = 0x05;

// Byte-string escape encoding constants for prefix-free sortable keys:
// - `0x00` inside payload is escaped as `[0x00, 0xFF]`.
// - End of string/blob is terminated by `[0x00, 0x00]`.
// Since `0x00 < 0xFF`, a shorter prefix always sorts strictly before any longer string starting
// with that prefix, and an embedded `0x00` (`[0x00, 0xFF]`) sorts strictly after the terminator
// (`[0x00, 0x00]`) and before any `0x01` byte!
const ESC_LEAD: u8 = 0x00;
const ESC_ZERO_TAIL: u8 = 0xFF;
const ESC_TERM_TAIL: u8 = 0x00;

/// Owned strict SQL value allocated in caller-provided allocator `A`.
#[derive(Debug)]
pub enum Value<A: Allocator> {
    Null,
    Bool(bool),
    Int(i64),
    Real(f64),
    Text(String<A>),
    Blob(ThinArcSlice<u8, A>),
}

impl<A: Allocator + Copy> Value<A> {
    /// Clones this value into allocator `B`.
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> Value<B> {
        match self {
            Value::Null => Value::Null,
            Value::Bool(v) => Value::Bool(*v),
            Value::Int(v) => Value::Int(*v),
            Value::Real(v) => Value::Real(*v),
            Value::Text(s) => Value::Text(String::from_str_in(s.as_str(), alloc)),
            Value::Blob(b) => Value::Blob(ThinArcSlice::from_slice_in(b.slice(), alloc)),
        }
    }
}

impl<A: Allocator + Clone> Clone for Value<A> {
    fn clone(&self) -> Self {
        match self {
            Value::Null => Value::Null,
            Value::Bool(v) => Value::Bool(*v),
            Value::Int(v) => Value::Int(*v),
            Value::Real(v) => Value::Real(*v),
            Value::Text(s) => Value::Text(s.clone()),
            Value::Blob(b) => Value::Blob(b.clone()),
        }
    }
}

impl<A: Allocator> Value<A> {
    /// Borrows this value as a [`blaze_sql::desc::ValueRef`].
    #[inline]
    #[must_use]
    pub fn as_value_ref(&self) -> ValueRef<'_> {
        match self {
            Value::Null => ValueRef::Null,
            Value::Bool(v) => ValueRef::Boolean(*v),
            Value::Int(v) => ValueRef::Integer(*v),
            Value::Real(v) => ValueRef::Real(*v),
            Value::Text(s) => ValueRef::Text(s.as_str()),
            Value::Blob(b) => ValueRef::Blob(b.slice()),
        }
    }

    /// Converts a borrowed [`blaze_sql::desc::ValueRef`] into an owned [`Value`].
    ///
    /// Rejects non-finite `f64` (`NaN`) with [`DbError::NonFiniteReal`] and normalizes `-0.0` to
    /// `+0.0` so SQL equality and key sorting agree identically.
    pub fn from_value_ref(v: ValueRef<'_>, alloc: A) -> Result<Self, DbError> {
        match v {
            ValueRef::Null => Ok(Value::Null),
            ValueRef::Boolean(b) => Ok(Value::Bool(b)),
            ValueRef::Integer(i) => Ok(Value::Int(i)),
            ValueRef::Real(r) => {
                if !r.is_finite() {
                    return Err(DbError::NonFiniteReal);
                }
                Ok(Value::Real(normalize_f64(r)))
            }
            ValueRef::Text(s) => Ok(Value::Text(String::try_from_str_in(s, alloc)?)),
            ValueRef::Blob(b) => Ok(Value::Blob(ThinArcSlice::try_from_slice_in(b, alloc)?)),
        }
    }

    /// Storage class of this value (`None` for `Null`).
    #[inline]
    #[must_use]
    pub fn storage(&self) -> Option<Storage> {
        match self {
            Value::Null => None,
            Value::Bool(_) => Some(Storage::Boolean),
            Value::Int(_) => Some(Storage::Integer),
            Value::Real(_) => Some(Storage::Real),
            Value::Text(_) => Some(Storage::Text),
            Value::Blob(_) => Some(Storage::Blob),
        }
    }

    /// Returns `true` if this value is `Value::Null`.
    #[inline]
    #[must_use]
    pub fn is_null(&self) -> bool {
        matches!(self, Value::Null)
    }

    /// SQL total ordering between two values (`Null` sorts smallest; `-0.0 == +0.0`).
    #[must_use]
    pub fn cmp_total<B: Allocator>(&self, other: &Value<B>) -> Ordering {
        cmp_value_ref_total(self.as_value_ref(), other.as_value_ref())
    }
}

impl<A: Allocator, B: Allocator> PartialEq<Value<B>> for Value<A> {
    fn eq(&self, other: &Value<B>) -> bool {
        self.cmp_total(other) == Ordering::Equal
    }
}

impl<A: Allocator> Eq for Value<A> {}

impl<A: Allocator> Hash for Value<A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        core::mem::discriminant(self).hash(state);
        match self {
            Value::Null => {}
            Value::Bool(v) => v.hash(state),
            Value::Int(v) => v.hash(state),
            Value::Real(v) => f64_order_bits(*v).hash(state),
            Value::Text(v) => v.as_str().hash(state),
            Value::Blob(v) => v.slice().hash(state),
        }
    }
}

impl<A: Allocator> PartialOrd for Value<A> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<A: Allocator> Ord for Value<A> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_total(other)
    }
}

/// Normalizes `-0.0` to `+0.0` for canonical SQL equality and sort-key encoding.
#[inline]
#[must_use]
pub fn normalize_f64(v: f64) -> f64 {
    if v == 0.0 { 0.0 } else { v }
}

/// Total ordering on [`ValueRef`] matching our B+Tree sort-key byte order identically.
#[must_use]
pub fn cmp_value_ref_total(a: ValueRef<'_>, b: ValueRef<'_>) -> Ordering {
    let rank = |v: ValueRef<'_>| -> u8 {
        match v {
            ValueRef::Null => TAG_NULL,
            ValueRef::Boolean(_) => TAG_BOOL,
            ValueRef::Integer(_) => TAG_INT,
            ValueRef::Real(_) => TAG_REAL,
            ValueRef::Text(_) => TAG_TEXT,
            ValueRef::Blob(_) => TAG_BLOB,
        }
    };
    let ra = rank(a);
    let rb = rank(b);
    if ra != rb {
        return ra.cmp(&rb);
    }
    match (a, b) {
        (ValueRef::Null, ValueRef::Null) => Ordering::Equal,
        (ValueRef::Boolean(x), ValueRef::Boolean(y)) => x.cmp(&y),
        (ValueRef::Integer(x), ValueRef::Integer(y)) => x.cmp(&y),
        (ValueRef::Real(x), ValueRef::Real(y)) => {
            let nx = normalize_f64(x);
            let ny = normalize_f64(y);
            f64_order_bits(nx).cmp(&f64_order_bits(ny))
        }
        (ValueRef::Text(x), ValueRef::Text(y)) => x.as_bytes().cmp(y.as_bytes()),
        (ValueRef::Blob(x), ValueRef::Blob(y)) => x.cmp(y),
        // Ranks already matched above; every matching pair is covered.
        (ValueRef::Null, _)
        | (ValueRef::Boolean(_), _)
        | (ValueRef::Integer(_), _)
        | (ValueRef::Real(_), _)
        | (ValueRef::Text(_), _)
        | (ValueRef::Blob(_), _) => Ordering::Equal,
    }
}

/// Validates a row of values against a [`blaze_sql::schema::Table`] in strict mode.
pub fn validate_row_against_table<A: Allocator>(
    table: &Table<'_>,
    values: &[Value<A>],
) -> Result<(), DbError> {
    if values.len() != table.columns.len() {
        return Err(DbError::SchemaMismatch { reason: "row column count does not match table" });
    }
    for (idx, (col, val)) in table.columns.iter().zip(values.iter()).enumerate() {
        let col_idx = u32::try_from(idx)?;
        // A nullable Rust field still cannot supply NULL for a primary key.
        validate_value_for_column(
            val.as_value_ref(),
            col.storage,
            col.nullable && !col.primary_key,
            col_idx,
        )?;
    }
    Ok(())
}

/// Validates a single [`ValueRef`] against a column's `storage` and `nullable` flags.
pub fn validate_value_for_column(
    val: ValueRef<'_>,
    expected: Storage,
    nullable: bool,
    column_index: u32,
) -> Result<(), DbError> {
    if let ValueRef::Real(r) = val {
        if !r.is_finite() {
            return Err(DbError::NonFiniteReal);
        }
    }
    validate_storage(val.storage(), expected, nullable, column_index)
}

fn validate_storage(
    found: Option<Storage>,
    expected: Storage,
    nullable: bool,
    column_index: u32,
) -> Result<(), DbError> {
    match found {
        None if !nullable => Err(DbError::NullConstraintViolation { column_index }),
        Some(actual) if actual != expected => Err(DbError::TypeMismatch { expected, found }),
        None | Some(_) => Ok(()),
    }
}

// ============================================================================
// Packed Row Codec (`BZRW01`)
// ============================================================================

/// Encodes a row of [`Value`]s into `BZRW01` packed row bytes.
pub fn encode_row<A: Allocator>(values: &[Value<A>]) -> Result<Vec<u8>, DbError> using alloc: Alloc<'_> {
    if values.len() > usize::from(u16::MAX) {
        return Err(DbError::RowTooLarge { len: values.len(), max: usize::from(u16::MAX) });
    }
    let col_count = u16::try_from(values.len())?;
    // Preflight total encoded size before allocating so oversized rows never allocate.
    let mut total_len = 8usize;
    for val in values {
        let field_len = match val {
            Value::Null => 1,
            Value::Bool(_) => 2,
            Value::Int(_) => 9,
            Value::Real(r) => {
                if !r.is_finite() {
                    return Err(DbError::NonFiniteReal);
                }
                9
            }
            Value::Text(s) => 5usize
                .checked_add(s.as_str().len())
                .ok_or(DbError::RowTooLarge { len: usize::MAX, max: MAX_ROW_BYTES })?,
            Value::Blob(b) => 5usize
                .checked_add(b.len())
                .ok_or(DbError::RowTooLarge { len: usize::MAX, max: MAX_ROW_BYTES })?,
        };
        total_len = total_len
            .checked_add(field_len)
            .ok_or(DbError::RowTooLarge { len: usize::MAX, max: MAX_ROW_BYTES })?;
        if total_len > MAX_ROW_BYTES {
            return Err(DbError::RowTooLarge { len: total_len, max: MAX_ROW_BYTES });
        }
    }

    let mut out = Vec::new();
    out.try_reserve_exact(total_len)?;
    out.try_extend_from_slice(&ROW_MAGIC)?;
    out.try_extend_from_slice(&col_count.to_le_bytes())?;

    for val in values {
        match val {
            Value::Null => {
                out.try_push(TAG_NULL)?;
            }
            Value::Bool(b) => {
                out.try_push(TAG_BOOL)?;
                out.try_push(u8::from(*b))?;
            }
            Value::Int(i) => {
                out.try_push(TAG_INT)?;
                out.try_extend_from_slice(&i.to_le_bytes())?;
            }
            Value::Real(r) => {
                let nr = normalize_f64(*r);
                out.try_push(TAG_REAL)?;
                out.try_extend_from_slice(&nr.to_bits().to_le_bytes())?;
            }
            Value::Text(s) => {
                let bytes = s.as_str().as_bytes();
                let len = u32::try_from(bytes.len())?;
                out.try_push(TAG_TEXT)?;
                out.try_extend_from_slice(&len.to_le_bytes())?;
                out.try_extend_from_slice(bytes)?;
            }
            Value::Blob(b) => {
                let bytes = b.slice();
                let len = u32::try_from(bytes.len())?;
                out.try_push(TAG_BLOB)?;
                out.try_extend_from_slice(&len.to_le_bytes())?;
                out.try_extend_from_slice(bytes)?;
            }
        }
    }
    Ok(out)
}

/// Decodes a `BZRW01` packed row byte slice into owned [`Value`]s.
pub fn decode_row<A: Allocator + Copy>(
    bytes: &[u8],
    alloc: A,
) -> Result<Row<A>, DbError> {
    Ok(VerifiedRecord::parse(bytes, alloc, None)?.into_row())
}

/// Complete canonical BZRW01 record. Only the parser can construct one.
/// The owning row drops all decoded fields if a later field fails validation.
#[must_use]
pub(crate) struct VerifiedRecord<A: Allocator>(Row<A>);

impl<A: Allocator + Copy> VerifiedRecord<A> {
    pub(crate) fn as_slice(&self) -> &[Value<A>] {
        self.0.as_slice()
    }

    pub(crate) fn into_row(self) -> Row<A> {
        self.0
    }

    /// The public codec has no catalog. Engine reads supply the table so width
    /// is checked before reservation and each field is checked as it arrives.
    pub(crate) fn parse(
        bytes: &[u8],
        alloc: A,
        table: Option<&CatalogTable<A>>,
    ) -> Result<Self, DbError> {
        if bytes.len() < 8 {
            return Err(DbError::CorruptRecord { reason: "row shorter than BZRW01 header" });
        }
        if bytes.len() > MAX_ROW_BYTES {
            return Err(DbError::CorruptRecord { reason: "row exceeds MAX_ROW_BYTES" });
        }
        let Some(magic) = bytes.get(0..6) else {
            return Err(DbError::CorruptRecord { reason: "missing BZRW01 magic" });
        };
        if magic != ROW_MAGIC {
            return Err(DbError::CorruptRecord { reason: "bad BZRW01 row magic" });
        }
        let col_count = usize::from(read_u16_le(bytes, 6)?);
        // Every encoded column consumes at least 1 byte (its tag); bound before allocating.
        if col_count > bytes.len() - 8 {
            return Err(DbError::CorruptRecord { reason: "row column count exceeds payload bytes" });
        }
        if let Some(table) = table {
            if col_count != table.columns.len() {
                return Err(DbError::SchemaMismatch { reason: "row column count mismatch" });
            }
        }
        let mut cursor = 8usize;
        let mut row = Row::new(alloc);
        let heap = Erased::new(alloc);
        with (alloc = heap.handle()) { row.values.try_reserve_exact(col_count)?; }

        for index in 0..col_count {
            let Some(&tag) = bytes.get(cursor) else {
                return Err(DbError::CorruptRecord { reason: "truncated row column tag" });
            };
            cursor += 1;
            let value = match tag {
                TAG_NULL => Value::Null,
                TAG_BOOL => {
                    let Some(&b) = bytes.get(cursor) else {
                        return Err(DbError::CorruptRecord { reason: "truncated bool value" });
                    };
                    cursor += 1;
                    let flag = match b {
                        0 => false,
                        1 => true,
                        _ => return Err(DbError::CorruptRecord { reason: "invalid bool byte" }),
                    };
                    Value::Bool(flag)
                }
                TAG_INT => {
                    let raw = read_u64_le(bytes, cursor)?;
                    cursor += 8;
                    Value::Int(i64::from_le_bytes(raw.to_le_bytes()))
                }
                TAG_REAL => {
                    let bits = read_u64_le(bytes, cursor)?;
                    cursor += 8;
                    let r = f64::from_bits(bits);
                    if !r.is_finite() {
                        return Err(DbError::CorruptRecord { reason: "non-finite f64 in row" });
                    }
                    // The writer normalizes zero. Do not hide a changed sign bit before
                    // the executor compares the row against its primary and index keys.
                    if bits == (-0.0f64).to_bits() {
                        return Err(DbError::CorruptRecord { reason: "noncanonical real in row" });
                    }
                    Value::Real(r)
                }
                TAG_TEXT => {
                    let len_u32 = read_u32_le(bytes, cursor)?;
                    cursor += 4;
                    let len = len_u32.widen_to::<usize>();
                    let Some(end) = cursor.checked_add(len) else {
                        return Err(DbError::CorruptRecord { reason: "text length overflow" });
                    };
                    let Some(slice) = bytes.get(cursor..end) else {
                        return Err(DbError::CorruptRecord { reason: "truncated text payload" });
                    };
                    cursor = end;
                    let text = str::from_utf8(slice)
                        .map_err(|source| DbError::InvalidUtf8 { field: "text column", source })?;
                    Value::Text(String::try_from_str_in(text, alloc)?)
                }
                TAG_BLOB => {
                    let len_u32 = read_u32_le(bytes, cursor)?;
                    cursor += 4;
                    let len = len_u32.widen_to::<usize>();
                    let Some(end) = cursor.checked_add(len) else {
                        return Err(DbError::CorruptRecord { reason: "blob length overflow" });
                    };
                    let Some(slice) = bytes.get(cursor..end) else {
                        return Err(DbError::CorruptRecord { reason: "truncated blob payload" });
                    };
                    cursor = end;
                    Value::Blob(ThinArcSlice::try_from_slice_in(slice, alloc)?)
                }
                _ => return Err(DbError::CorruptRecord { reason: "unknown row value tag" }),
            };
            if let Some(table) = table {
                let column = table.columns.get(index).ok_or(DbError::CorruptCatalog {
                    reason: "missing row column",
                })?;
                validate_storage(
                    value.storage(),
                    column.storage,
                    column.nullable && !column.primary_key,
                    u32::try_from(index)?,
                )?;
            }
            row.try_push(value)?;
        }

        if cursor != bytes.len() {
            return Err(DbError::CorruptRecord { reason: "trailing bytes after packed row" });
        }
        Ok(Self(row))
    }
}

// ============================================================================
// Order-Preserving Sortable Key Encoding
// ============================================================================

/// Converts a finite `f64` (with `-0.0` normalized to `+0.0`) to an unsigned `u64` whose natural
/// unsigned order matches IEEE-754 total numeric order.
#[inline]
#[must_use]
pub fn f64_order_bits(v: f64) -> u64 {
    let bits = normalize_f64(v).to_bits();
    if (bits >> 63) != 0 {
        !bits
    } else {
        bits ^ (1u64 << 63)
    }
}

/// Inverse of [`f64_order_bits`].
#[inline]
#[must_use]
pub fn f64_from_order_bits(ord: u64) -> f64 {
    let bits = if (ord >> 63) != 0 {
        ord ^ (1u64 << 63)
    } else {
        !ord
    };
    f64::from_bits(bits)
}

fn escaped_encoded_len(src: &[u8]) -> usize {
    let zeros = src.iter().filter(|&&b| b == ESC_LEAD).count();
    src.len().saturating_add(zeros).saturating_add(2)
}

/// Appends one prefix-free order-preserving encoded [`ValueRef`] to `out`.
///
/// Preflights the encoded length and checks `MAX_KEY_BYTES` before mutating `out` so errors
/// never leave partial key bytes in the caller's buffer.
pub fn append_sort_key(val: ValueRef<'_>, out: &mut Vec<u8>) -> Result<(), DbError> using alloc: Alloc<'_> {
    let needed = match val {
        ValueRef::Null => 1,
        ValueRef::Boolean(_) => 2,
        ValueRef::Integer(_) => 9,
        ValueRef::Real(r) => {
            if !r.is_finite() {
                return Err(DbError::NonFiniteReal);
            }
            9
        }
        ValueRef::Text(s) => 1usize.saturating_add(escaped_encoded_len(s.as_bytes())),
        ValueRef::Blob(b) => 1usize.saturating_add(escaped_encoded_len(b)),
    };
    let final_len = out.len().saturating_add(needed);
    if final_len > MAX_KEY_BYTES {
        return Err(DbError::KeyTooLarge { len: final_len, max: MAX_KEY_BYTES });
    }
    out.try_reserve(needed)?;

    match val {
        ValueRef::Null => {
            out.try_push(TAG_NULL)?;
        }
        ValueRef::Boolean(b) => {
            out.try_push(TAG_BOOL)?;
            out.try_push(u8::from(b))?;
        }
        ValueRef::Integer(i) => {
            out.try_push(TAG_INT)?;
            let ordered = u64::from_be_bytes(i.to_be_bytes()) ^ (1u64 << 63);
            out.try_extend_from_slice(&ordered.to_be_bytes())?;
        }
        ValueRef::Real(r) => {
            out.try_push(TAG_REAL)?;
            let ordered = f64_order_bits(r);
            out.try_extend_from_slice(&ordered.to_be_bytes())?;
        }
        ValueRef::Text(s) => {
            out.try_push(TAG_TEXT)?;
            append_escaped_bytes(s.as_bytes(), out)?;
        }
        ValueRef::Blob(b) => {
            out.try_push(TAG_BLOB)?;
            append_escaped_bytes(b, out)?;
        }
    }
    Ok(())
}

/// Encodes a single [`ValueRef`] as an order-preserving B+Tree key.
pub fn encode_sort_key(val: ValueRef<'_>) -> Result<Vec<u8>, DbError> using alloc: Alloc<'_> {
    let mut out = Vec::new();
    append_sort_key(val, &mut out)?;
    Ok(out)
}

/// Encodes a composite secondary-index key `(indexed_col_val, pk_val)`.
///
/// Because [`append_sort_key`] is prefix-free for every type, byte-lexicographic order on the
/// concatenated key matches `(indexed_col_val, pk_val)` tuple order identically.
pub fn encode_composite_index_key(
    indexed_val: ValueRef<'_>,
    pk_val: ValueRef<'_>,
) -> Result<Vec<u8>, DbError> using alloc: Alloc<'_> {
    let mut out = Vec::new();
    out.try_reserve_exact(32)?;
    append_sort_key(indexed_val, &mut out)?;
    append_sort_key(pk_val, &mut out)?;
    Ok(out)
}

/// The executor passes the primary key already checked against its table row.
pub(crate) fn encode_index_with_pk(
    val: ValueRef<'_>,
    pk_key: &[u8],
) -> Result<Vec<u8>, DbError> using alloc: Alloc<'_> {
    let mut out = encode_sort_key(val)?;
    let len = out.len().checked_add(pk_key.len()).ok_or(DbError::IntegerOverflow)?;
    if len > MAX_KEY_BYTES {
        return Err(DbError::KeyTooLarge { len, max: MAX_KEY_BYTES });
    }
    out.try_extend_from_slice(pk_key)?;
    Ok(out)
}

/// Decodes one prefix-free sort key starting at `bytes[0]`, returning `(value, bytes_consumed)`.
pub fn decode_sort_key_prefix<A: Allocator + Copy>(
    bytes: &[u8],
    alloc: A,
) -> Result<(Value<A>, usize), DbError> {
    let Some(&tag) = bytes.first() else {
        return Err(DbError::CorruptRecord { reason: "empty sort key" });
    };
    match tag {
        TAG_NULL => Ok((Value::Null, 1)),
        TAG_BOOL => {
            let Some(&b) = bytes.get(1) else {
                return Err(DbError::CorruptRecord { reason: "truncated bool sort key" });
            };
            let flag = match b {
                0 => false,
                1 => true,
                _ => return Err(DbError::CorruptRecord { reason: "invalid bool sort key byte" }),
            };
            Ok((Value::Bool(flag), 2))
        }
        TAG_INT => {
            let raw = read_u64_be(bytes, 1)?;
            let i = i64::from_be_bytes((raw ^ (1u64 << 63)).to_be_bytes());
            Ok((Value::Int(i), 9))
        }
        TAG_REAL => Ok((Value::Real(read_sort_real(bytes)?), 9)),
        TAG_TEXT | TAG_BLOB => {
            let provider = alloc;
            let heap = Erased::new(provider);
            with alloc = heap.handle() {
                let mut raw = Vec::new();
                let consumed = decode_escaped_bytes(bytes.get(1..).unwrap_or(&[]), &mut raw)?;
                let value = if tag == TAG_TEXT {
                    let text = str::from_utf8(raw.as_slice())
                        .map_err(|source| DbError::InvalidUtf8 { field: "text sort key", source })?;
                    Value::Text(String::try_from_str_in(text, provider)?)
                } else {
                    Value::Blob(ThinArcSlice::try_from_slice_in(raw.as_slice(), provider)?)
                };
                Ok((value, 1 + consumed))
            }
        }
        _ => Err(DbError::CorruptRecord { reason: "unknown sort key tag" }),
    }
}

/// Decodes an entire single-value sort key, asserting no trailing bytes remain.
pub fn decode_sort_key<A: Allocator + Copy>(
    bytes: &[u8],
    alloc: A,
) -> Result<Value<A>, DbError> {
    let (val, consumed) = decode_sort_key_prefix(bytes, alloc)?;
    if consumed != bytes.len() {
        return Err(DbError::CorruptRecord { reason: "trailing bytes after sort key" });
    }
    Ok(val)
}

/// Decodes a composite secondary-index key `(indexed_col_val, pk_key_slice)` returning the raw
/// suffix bytes of the encoded primary key (validating both components and ensuring no trailing
/// bytes remain).
pub fn split_composite_index_key<'a>(bytes: &'a [u8]) -> Result<(&'a [u8], &'a [u8]), DbError> {
    if bytes.len() > MAX_KEY_BYTES {
        return Err(DbError::CorruptRecord { reason: "oversized composite index key" });
    }
    let first_len = sort_key_encoded_len(bytes)?;
    let (Some(first), Some(rest)) = (bytes.get(..first_len), bytes.get(first_len..)) else {
        return Err(DbError::CorruptRecord { reason: "truncated composite index key" });
    };
    let second_len = sort_key_encoded_len(rest)?;
    if second_len != rest.len() {
        return Err(DbError::CorruptRecord {
            reason: "trailing bytes after composite index PK suffix",
        });
    }
    Ok((first, rest))
}

/// Returns the smallest byte string strictly greater than every key that begins with `prefix`,
/// or `None` if every byte in `prefix` is `0xFF`.
pub fn next_prefix_upper_bound(prefix: &[u8]) -> Result<Option<Vec<u8>>, DbError> using alloc: Alloc<'_> {
    let Some(index) = prefix.iter().rposition(|&byte| byte != u8::MAX) else {
        return Ok(None);
    };
    let bytes = prefix.get(..=index).ok_or(DbError::IntegerOverflow)?;
    let mut out = Vec::try_from_slice(bytes)?;
    let last = out.last_mut().ok_or(DbError::IntegerOverflow)?;
    *last = last.checked_add(1).ok_or(DbError::IntegerOverflow)?;
    Ok(Some(out))
}

fn read_sort_real(bytes: &[u8]) -> Result<f64, DbError> {
    let ord = read_u64_be(bytes, 1)?;
    let r = f64_from_order_bits(ord);
    if !r.is_finite() {
        return Err(DbError::CorruptRecord { reason: "non-finite real sort key" });
    }
    // Raw index suffixes are used directly for lookup. Accept only the encoder's zero.
    if r.to_bits() == (-0.0f64).to_bits() {
        return Err(DbError::CorruptRecord { reason: "noncanonical real sort key" });
    }
    Ok(r)
}

fn sort_key_encoded_len(bytes: &[u8]) -> Result<usize, DbError> {
    let Some(&tag) = bytes.first() else {
        return Err(DbError::CorruptRecord { reason: "empty sort key" });
    };
    match tag {
        TAG_NULL => Ok(1),
        TAG_BOOL => {
            if !matches!(bytes.get(1).copied(), Some(0 | 1)) {
                return Err(DbError::CorruptRecord { reason: "invalid bool sort key" });
            }
            Ok(2)
        }
        TAG_REAL => {
            read_sort_real(bytes)?;
            Ok(9)
        }
        TAG_INT => {
            if bytes.len() < 9 {
                return Err(DbError::CorruptRecord { reason: "truncated numeric sort key" });
            }
            Ok(9)
        }
        TAG_TEXT | TAG_BLOB => {
            let mut i = 1usize;
            let mut start = i;
            while i < bytes.len() {
                let Some(&b) = bytes.get(i) else {
                    break;
                };
                if b == ESC_LEAD {
                    // NUL is a character boundary, so check UTF-8 without allocating.
                    if tag == TAG_TEXT {
                        let chunk = bytes.get(start..i).ok_or(DbError::CorruptRecord {
                            reason: "truncated text sort key",
                        })?;
                        str::from_utf8(chunk).map_err(|source| DbError::InvalidUtf8 { field: "text sort key", source })?;
                    }
                    let Some(&next) = bytes.get(i + 1) else {
                        return Err(DbError::CorruptRecord { reason: "truncated escape in sort key" });
                    };
                    if next == ESC_TERM_TAIL {
                        return Ok(i + 2);
                    }
                    if next == ESC_ZERO_TAIL {
                        i += 2;
                        start = i;
                        continue;
                    }
                    return Err(DbError::CorruptRecord { reason: "invalid escape byte in sort key" });
                }
                i += 1;
            }
            Err(DbError::CorruptRecord { reason: "unterminated text/blob sort key" })
        }
        _ => Err(DbError::CorruptRecord { reason: "unknown sort key tag" }),
    }
}

fn append_escaped_bytes(src: &[u8], out: &mut Vec<u8>) -> Result<(), DbError> using alloc: Alloc<'_> {
    for &b in src {
        if b == ESC_LEAD {
            out.try_push(ESC_LEAD)?;
            out.try_push(ESC_ZERO_TAIL)?;
        } else {
            out.try_push(b)?;
        }
    }
    out.try_push(ESC_LEAD)?;
    out.try_push(ESC_TERM_TAIL)?;
    Ok(())
}

fn decode_escaped_bytes(src: &[u8], out: &mut Vec<u8>) -> Result<usize, DbError> using alloc: Alloc<'_> {
    let mut i = 0usize;
    while i < src.len() {
        // Count the tag and leave room for the two-byte terminator. The prefix
        // API may legitimately have another key after this component.
        if i > MAX_KEY_BYTES - 3 {
            return Err(DbError::CorruptRecord { reason: "oversized text/blob sort key" });
        }
        let Some(&b) = src.get(i) else {
            break;
        };
        if b == ESC_LEAD {
            let Some(&next) = src.get(i + 1) else {
                return Err(DbError::CorruptRecord { reason: "truncated escape sequence" });
            };
            if next == ESC_TERM_TAIL {
                return Ok(i + 2);
            }
            if next == ESC_ZERO_TAIL {
                out.try_push(0x00)?;
                i += 2;
                continue;
            }
            return Err(DbError::CorruptRecord { reason: "invalid escape sequence" });
        }
        out.try_push(b)?;
        i += 1;
    }
    Err(DbError::CorruptRecord { reason: "unterminated escaped sort key" })
}

// ============================================================================
// Exact Zero-`as`-Cast Numeric Conversions (`i64 <-> f64`)
// ============================================================================

/// Exact IEEE-754 round-to-nearest-even conversion from `i64` to `f64` with zero `as` casts.
#[must_use]
pub fn i64_to_f64(value: i64) -> f64 {
    if value == 0 {
        return 0.0;
    }
    let sign_bit: u64 = if value < 0 { 1u64 << 63 } else { 0 };
    let mag = value.unsigned_abs();
    let msb = 63u32 - mag.leading_zeros();
    let exp_biased = u64::from(1023u32 + msb);

    let mantissa_bits = if msb <= 52 {
        (mag << (52u32 - msb)) & ((1u64 << 52) - 1)
    } else {
        let shift = msb - 52u32;
        let shifted = mag >> shift;
        let rem_mask = (1u64 << shift) - 1;
        let rem = mag & rem_mask;
        let half = 1u64 << (shift - 1);
        let round_up = rem > half || (rem == half && (shifted & 1) != 0);
        let rounded = if round_up { shifted + 1 } else { shifted };
        // If rounding overflowed bit 52 -> bit 53, increment exponent by 1.
        if (rounded >> 53) != 0 {
            let new_exp = exp_biased + 1;
            return f64::from_bits(sign_bit | (new_exp << 52));
        }
        rounded & ((1u64 << 52) - 1)
    };

    f64::from_bits(sign_bit | (exp_biased << 52) | mantissa_bits)
}

/// Checked truncation toward zero from finite `f64` to `i64` with zero `as` casts.
pub fn f64_to_i64(value: f64) -> Result<i64, DbError> {
    if !value.is_finite() {
        return Err(DbError::InvalidCast { from: Storage::Real, to: Storage::Integer });
    }
    let bits = value.to_bits();
    let negative = (bits >> 63) != 0;
    let exp_biased = (bits >> 52) & 0x7FF;
    let frac = bits & ((1u64 << 52) - 1);

    if exp_biased < 1023 {
        return Ok(0);
    }
    let exp = exp_biased - 1023;
    if exp >= 63 {
        if negative && exp == 63 && frac == 0 {
            return Ok(i64::MIN);
        }
        return Err(DbError::InvalidCast { from: Storage::Real, to: Storage::Integer });
    }

    let sig = (1u64 << 52) | frac;
    let exp_u32 = u32::try_from(exp)?;
    let mag = if exp_u32 <= 52 {
        sig >> (52u32 - exp_u32)
    } else {
        sig << (exp_u32 - 52u32)
    };

    // exp < 63 above bounds the magnitude to i64::MAX.
    let pos = i64::try_from(mag)?;
    if negative {
        pos.checked_neg().ok_or(DbError::IntegerOverflow)
    } else {
        Ok(pos)
    }
}

// ============================================================================
// Byte Slice Readers
// ============================================================================

fn read_u16_le(buf: &[u8], off: usize) -> Result<u16, DbError> {
    let arr = buf.get(off..).and_then(|s| s.first_chunk::<2>())
        .ok_or(DbError::CorruptRecord { reason: "truncated u16" })?;
    Ok(u16::from_le_bytes(*arr))
}

fn read_u32_le(buf: &[u8], off: usize) -> Result<u32, DbError> {
    let arr = buf.get(off..).and_then(|s| s.first_chunk::<4>())
        .ok_or(DbError::CorruptRecord { reason: "truncated u32" })?;
    Ok(u32::from_le_bytes(*arr))
}

fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, DbError> {
    let arr = buf.get(off..).and_then(|s| s.first_chunk::<8>())
        .ok_or(DbError::CorruptRecord { reason: "truncated u64" })?;
    Ok(u64::from_le_bytes(*arr))
}

fn read_u64_be(buf: &[u8], off: usize) -> Result<u64, DbError> {
    let arr = buf.get(off..).and_then(|s| s.first_chunk::<8>())
        .ok_or(DbError::CorruptRecord { reason: "truncated u64" })?;
    Ok(u64::from_be_bytes(*arr))
}

#[cfg(test)]
mod tests {
    use super::{
        MAX_KEY_BYTES, TAG_BLOB, TAG_TEXT, Value, decode_row, decode_sort_key,
        decode_sort_key_prefix, encode_row, validate_row_against_table,
    };
    use blaze_own::testing::TestHeap;
    use blaze_sql::desc::Storage;
    use blaze_sql::schema::Table;
    use crate::{DbError, must_ok, must_some};

    #[test]
    fn nullable_field_cannot_supply_a_null_primary_key() {
        let mut column = blaze_sql::schema::Column {
            name: "id", storage: Storage::Integer, rust: Storage::Integer.plain(),
            nullable: true, primary_key: true,
        };
        let values = [Value::<TestHeap>::Null];
        assert_eq!(
            validate_row_against_table(&Table { name: "t", columns: &[column] }, &values),
            Err(DbError::NullConstraintViolation { column_index: 0 }),
        );
        column.primary_key = false;
        assert_eq!(validate_row_against_table(&Table { name: "t", columns: &[column] }, &values), Ok(()));
    }

    #[test]
    fn packed_real_rejects_negative_zero_on_disk() {
        with alloc = blaze_own::testing::heap().alloc() {
            let mut row = must_ok(encode_row(&[Value::<TestHeap>::Real(-0.0)]), "row");
            assert!(decode_row(row.as_slice(), TestHeap).is_ok());
            *must_some(row.as_mut_slice().last_mut(), "sign byte") = 0x80;
            assert!(matches!(decode_row(row.as_slice(), TestHeap), Err(DbError::CorruptRecord { .. })));
        }
    }

    #[test]
    fn escaped_key_limit_includes_tag_and_terminator() {
        for tag in [TAG_TEXT, TAG_BLOB] {
            let mut bytes = [b'x'; MAX_KEY_BYTES + 1];
            bytes[0] = tag;
            bytes[MAX_KEY_BYTES - 1] = 0;
            bytes[MAX_KEY_BYTES] = 0;
            assert!(matches!(decode_sort_key(&bytes, TestHeap), Err(DbError::CorruptRecord { .. })));
            bytes[MAX_KEY_BYTES - 2] = 0;
            let (_, used) = must_ok(decode_sort_key_prefix(&bytes, TestHeap), "full key plus null");
            assert_eq!(used, MAX_KEY_BYTES);
        }
    }
}
