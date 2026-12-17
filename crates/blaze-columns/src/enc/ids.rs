//! A column of fixed-width ids (`[u8; W]`; a 32-byte `ContentId` is `W = 32`): each distinct
//! id once, in a table in order of first use, and each row a bit-packed code into it, a
//! column of `For`/`Linear` blocks ([`IntPolicy::CONSTANT`]). An id is a uniformly random
//! string of bytes, so no scheme shrinks one; what shrinks is repetition, the same item
//! named by many rows of a record. A `get` is the codes column's `get` (an entry load and a
//! value load) and one load of the id from the table.
//!
//! # Layout
//!
//! Kind 3 (1 byte), `W` (1 byte), the distinct ids (`u32`), the table (`W` bytes an id), the
//! codes column. When every row is distinct the table is the rows and the codes are `0..n`,
//! one `Linear` block each with a width of 0: 24 bytes a 1,024 rows, so a dictionary never
//! loses more than 0.1% to plain rows of 32 bytes and the chooser has nothing to choose.

use blaze_int::Int;
use blaze_kit::Dict;
use blaze_own::{Alloc, cap::Vec};

use super::ints::{IntPolicy, IntView, encode_ints};
use super::plant::{self, Plant};
use super::{EncError, len32, read8, read32};

const KIND_IDS: u8 = 3;

/// Appends `rows` as a column of ids and returns the bytes written.
/// Supply the allocator of `out` for both growth and scratch.
pub fn encode_ids<const W: usize>(rows: &[[u8; W]], #[blaze::consumes] out: &mut Vec<u8>) -> Result<usize, EncError> using alloc: Alloc<'_> {
    let start = out.len();
    let Ok(width) = u8::try_from(W) else {
        return Err(EncError::TooLong { what: "an id's width", len: W });
    };
    let _ = len32(rows.len(), "an id column")?;
    let mut dict = Dict::<u32, [u8; W], Alloc<'_>>::new_in(alloc);
    for &row in rows {
        let _ = dict.try_push(row).map_err(|refused| EncError::Alloc(refused.why))?;
    }
    out.try_extend_from_slice(&[KIND_IDS, width])?;
    out.try_extend_from_slice(&len32(dict.distinct(), "an id column's table")?.to_le_bytes())?;
    let bytes = W.checked_mul(dict.distinct()).ok_or(EncError::TooLong {
        what: "an id column's table bytes", len: usize::MAX,
    })?;
    out.try_reserve(bytes)?;
    for id in dict.values() {
        out.try_extend_from_slice(id)?;
    }
    let mut codes = super::scratch(rows.len())?;
    for (row, &code) in dict.codes().iter().enumerate() {
        let code = u64::from(code);
        codes.push(if plant::on(Plant::DictCodePlusOne) && row > 0 { code + 1 } else { code });
    }
    let _ = encode_ints(&codes, IntPolicy::CONSTANT, out)?;
    Ok(out.len() - start)
}

/// A column of ids, checked once by [`IdView::open`]: reads through it check nothing again.
#[derive(Clone, Copy, Debug)]
pub struct IdView<'a, const W: usize> {
    table: &'a [[u8; W]],
    codes: IntView<'a>,
}

impl<'a, const W: usize> IdView<'a, W> {
    /// The column that is all of `bytes`: its width must be `W`, and every code must name an
    /// id of the table (checked here, once, by decoding the codes).
    pub fn open(bytes: &'a [u8]) -> Result<IdView<'a, W>, EncError> {
        if read8(bytes, 0, "a column's kind")? != KIND_IDS {
            return Err(EncError::Corrupt { what: "not a column of ids", at: 0 });
        }
        if usize::from(read8(bytes, 1, "an id's width")?) != W {
            return Err(EncError::Corrupt { what: "ids of another width", at: 1 });
        }
        let distinct = blaze_int::idx(read32(bytes, 2, "an id column's table")?);
        let table_end = 6usize.saturating_add(W.saturating_mul(distinct));
        let Some(table) = bytes.get(6..table_end) else {
            return Err(EncError::Corrupt { what: "a table past the column's end", at: 6 });
        };
        // Zero-width ids have one possible value and no payload. The byte
        // length alone cannot distinguish one such id from an empty table.
        let table: &'a [[u8; W]] = if W != 0 {
            blaze_own::pod::cast_slice::<u8, [u8; W]>(table)
                .map_err(|cause| EncError::Table { what: "id table", at: 6, cause })?
        } else if distinct == 0 {
            &[]
        } else if distinct == 1 {
            core::slice::from_ref(super::array_at::<W>(table, 0).ok_or(EncError::Corrupt {
                what: "a missing zero-width id", at: 6,
            })?)
        } else {
            return Err(EncError::Corrupt { what: "multiple distinct zero-width ids", at: 2 });
        };
        let encoded = bytes.get(table_end..).ok_or(EncError::Corrupt {
            what: "missing id codes", at: table_end,
        })?;
        let codes = IntView::open(encoded).map_err(|e| match e {
            EncError::Corrupt { what, at } => EncError::Corrupt { what, at: at.saturating_add(table_end) },
            EncError::Table { what, at, cause } => EncError::Table { what, at: at.saturating_add(table_end), cause },
            other @ (EncError::Alloc(_) | EncError::TooLong { .. } | EncError::AddressSpace { .. } | EncError::Buffer { .. }) => other,
        })?;
        // Verify once: no code past the table, so `get` indexes without a check that can fail.
        let mut block = [0u64; super::bits::BLOCK];
        for b in 0..codes.blocks() {
            let n = codes.decode_block(b, &mut block);
            if block.iter().take(n).any(|&code| code >= distinct.widen_to::<u64>()) {
                return Err(EncError::Corrupt { what: "a code past the id table", at: table_end });
            }
        }
        Ok(IdView { table, codes })
    }

    pub fn len(&self) -> usize {
        self.codes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.codes.is_empty()
    }

    /// The distinct ids, in order of first use.
    pub fn table(&self) -> &'a [[u8; W]] {
        self.table
    }

    /// Row `i`'s id, or an all-zero id outside the column. Zero is also a
    /// valid id, so check `i < len()` first to distinguish missing rows.
    #[inline(always)]
    pub fn get(&self, i: usize) -> &'a [u8; W] {
        if i >= self.len() {
            return &[0; W];
        }
        let code = usize::try_from(self.codes.get(i)).unwrap_or(usize::MAX);
        self.table.get(code).unwrap_or(&[0; W])
    }
}
