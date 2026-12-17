//! The attribute value table of the items record: each `link_name` / `export_name` value
//! written as a macro call (ring 0.17.14's `#[link_name = concat!(prefix!(), stringify!(f))]`),
//! as the crate's solve expanded it at its item ([`crate::attr_values`], `CrateNames::values`).
//! What outlives the solve is a record (rule 51): a command that reads the crate over its records
//! (a dependency, a later run) asks the symbol of a foreign fn here, by the item's key, and never
//! expands the value again (rule 77). The record is a section of the crate's `CrateScope`
//! record, so its key (the crate's: its package's name and version, its source, its features)
//! and its read list (the macros' sources the expansion asked) cover every input of a row
//! (rule 21).
//!
//! The section starts at the offset in header field [`F_VALUES_AT`] and has the count of rows in
//! header field [`F_VALUES_COUNT`], after everything the record held before it ([`append`]
//! writes after the last byte, 16-aligned). A crate with NO such value writes no section: both
//! fields stay 0 and the record's bytes are those of a record without the section.
//!
//! One 48-byte row per (item, attribute), sorted by (item key, attribute byte): the item's key
//! 32; the attribute u8 (its index in [`ATTRS`]); the state u8 ([`VALUE`]: the string,
//! [`REFUSED`]: the refusal's words); 2 zero bytes; the text's offset in the section's text u32;
//! its length u32; 4 zero bytes. Then a 16-byte sub-header (the text's length u32, 12 zero
//! bytes), then the text: every row's string, in row order.
//!
//! A refusal is kept as its words (`ValueRefused`'s `Display`: the item, the attribute, the
//! macro it stopped at, why, the last form reached): a reader over the record refuses by the
//! same words the solve gave (attr_values `RowRefusal::Recorded`).

use core::fmt::Write as _;

use blaze_id::ItemKey;
use blaze_own::blaze_int::idx;
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use crate::guarded::{GuardedString, guard};
use blaze_surface::RecordBytes;

use super::{ItemsRecord, ItemsRecordError, le32, pad, put32, u32_of};
use crate::attr_values::{ATTRS, RowRefusal, RowValue, ValueRow};

/// The header field holding how many rows the section has (0: no section).
pub(crate) const F_VALUES_COUNT: usize = 27;
/// The header field holding the section's offset (0: no section).
pub(crate) const F_VALUES_AT: usize = 28;
/// A row: item key 32, attribute u8, state u8, 2 zero bytes, text offset u32, length u32, 4 zero bytes.
pub(crate) const VALUE_ROW: usize = 48;
/// The sub-header between the rows and the text: the text's length u32, 12 zero bytes.
const TEXT_HEAD: usize = 16;
/// A row's state: its text is the value's string.
const VALUE: u8 = 0;
/// A row's state: its text is the refusal's words.
const REFUSED: u8 = 1;

/// The byte of attribute `attr` ([`ATTRS`]'s index).
fn attr_byte(attr: &str) -> Option<u8> {
    ATTRS.iter().position(|a| *a == attr).and_then(|i| u8::try_from(i).ok())
}

struct ByteCounter(usize);

impl core::fmt::Write for ByteCounter {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.0 = self.0.saturating_add(s.len());
        Ok(())
    }
}

/// Exact UTF-8 byte length of the value/refusal texts [`append`] writes for `rows`.
pub(super) fn text_len(rows: &[ValueRow<'_>]) -> Result<usize, ItemsRecordError> {
    let mut total = 0usize;
    for row in rows.iter() {
        match row.value {
            Ok(value) => total = total.saturating_add(value.len()),
            Err(refused) => {
                let mut counter = ByteCounter(0);
                write!(counter, "{refused}").map_err(|why| ItemsRecordError::RefusalFormat { item: row.item, why })?;
                total = total.saturating_add(counter.0);
            }
        }
    }
    Ok(total)
}

/// Exact upper bound on the bytes (including 16-byte alignment padding) that [`append`] pushes
/// onto `out` for `rows`, so callers can pre-size `out` without reallocating on a bump allocator
/// even for arbitrarily long `link_name`/`export_name` values or refusal messages.
pub(super) fn encoded_len_bound(rows: usize, text_bytes: usize) -> usize {
    if rows == 0 {
        return 0;
    }
    super::ALIGN
        .saturating_add(rows.saturating_mul(VALUE_ROW))
        .saturating_add(TEXT_HEAD)
        .saturating_add(text_bytes)
}

/// Appends the section for `rows` (the solve's, `CrateNames::values`) to `out`, a record whose
/// header is written, and sets its count and offset in the header. No rows: nothing is written.
pub(super) fn append(out: &mut RecordBytes<'_>, rows: &[ValueRow<'_>], text_bytes: usize) -> Result<(), ItemsRecordError> using alloc: Alloc<'_> {
    if rows.is_empty() {
        return Ok(());
    }
    // (item, attribute byte, the row's index), sorted: the section's order, never the solve's.
    let mut order = guard(Vec::with_capacity(rows.len()), alloc);
    for (i, row) in rows.iter().enumerate() {
        let attr = attr_byte(row.attr).ok_or(ItemsRecordError::Byte { what: "a value row's attribute (link_name or export_name)", byte: 0xff })?;
        order.0.push((row.item, attr, i));
    }
    let order = order.0.as_mut_slice();
    order.sort_unstable();
    if order.windows(2).any(|pair| (pair[0].0, pair[0].1) == (pair[1].0, pair[1].1)) {
        return Err(ItemsRecordError::Short { what: "the value table (two rows of one item and attribute)", at: 0 });
    }
    let mut text = GuardedString::with_capacity_in(text_bytes, alloc);
    let mut spans = guard(Vec::with_capacity(order.len()), alloc);
    for &(item, _, i) in order.iter() {
        let start = text.len();
        let state = match rows[i].value {
            Ok(value) => {
                text.push_str(value);
                VALUE
            }
            Err(refused) => {
                write!(text, "{refused}").map_err(|why| ItemsRecordError::RefusalFormat { item, why })?;
                REFUSED
            }
        };
        spans.0.push((state, u32_of(start, "the value table's text")?, u32_of(text.len() - start, "a value row's text")?));
    }
    pad(out)?;
    let at = u32_of(out.len(), "the value table")?;
    let count = u32_of(order.len(), "the value table's rows")?;
    for (&(item, attr, _), &(state, start, len)) in order.iter().zip(spans.0.iter()) {
        out.extend_from_slice(&item.0.0);
        out.extend_from_slice(&[attr, state, 0, 0]);
        put32(out, start);
        put32(out, len);
        put32(out, 0);
    }
    put32(out, u32_of(text.len(), "the value table's text")?);
    out.extend_from_slice(&[0u8; TEXT_HEAD - 4]);
    out.extend_from_slice(text.as_bytes());
    super::cols::patch_dir(out, 8 + 4 * F_VALUES_COUNT, [count, at])
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ValueTable {
    base: usize,
    count: usize,
    text_at: usize,
}

impl ValueTable {
    /// The unfiled list ends the record unless a final, aligned value table follows.
    pub(super) fn open(bytes: &[u8], previous_end: usize) -> Result<Option<Self>, ItemsRecordError> {
        let base = idx(le32(bytes, 8 + 4 * F_VALUES_AT));
        let count = idx(le32(bytes, 8 + 4 * F_VALUES_COUNT));
        let short = || ItemsRecordError::Short { what: "the value table", at: base };
        if count == 0 {
            if base != 0 || previous_end != bytes.len() {
                return Err(short());
            }
            return Ok(None);
        }
        if crate::names_record::padded_end(previous_end) != Some(base)
            || bytes.get(previous_end..base).map_or(true, |padding| padding.iter().any(|&byte| byte != 0))
        {
            return Err(short());
        }
        let head = count.checked_mul(VALUE_ROW).and_then(|len| base.checked_add(len)).ok_or_else(short)?;
        let text_at = head.checked_add(TEXT_HEAD).filter(|&end| end <= bytes.len()).ok_or_else(short)?;
        if idx(le32(bytes, head)) != bytes.len() - text_at {
            return Err(short());
        }
        Ok(Some(Self { base, count, text_at }))
    }
}

impl<'a> ItemsRecord<'a> {
    /// The value of `attr` (`link_name` or `export_name`) on `item`, written as a macro call and
    /// expanded at the item by the crate's solve: `Ok(value)` its string,
    /// `Err(RowRefusal::Recorded(words))` the refusal's words. One binary search of the section;
    /// no text of the crate is read. `Ok(None)`: no row (the value is no call, or the item has no
    /// such attribute).
    pub fn attr_value(&self, item: ItemKey, attr: &str) -> Result<Option<RowValue<'a>>, ItemsRecordError> {
        let Some(attr) = attr_byte(attr) else { return Ok(None) };
        let Some(ValueTable { base, count, text_at }) = self.values else { return Ok(None) };
        let row_key = |i: usize| {
            let r = base + i * VALUE_ROW;
            (&self.bytes[r..r + 32], self.bytes[r + 32])
        };
        let want = (&item.0.0[..], attr);
        // The first row not below (item, attr).
        let (mut lo, mut hi) = (0usize, count);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if row_key(mid) < want {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo >= count || row_key(lo) != want {
            return Ok(None);
        }
        let r = base + lo * VALUE_ROW;
        let (state, start, len) = (self.bytes[r + 33], idx(le32(self.bytes, r + 36)), idx(le32(self.bytes, r + 40)));
        let short = || ItemsRecordError::Short { what: "a value row's text", at: lo };
        let at = text_at.checked_add(start).ok_or_else(short)?;
        let bytes = at.checked_add(len).and_then(|end| self.bytes.get(at..end)).ok_or_else(short)?;
        let text = core::str::from_utf8(bytes).map_err(|why| ItemsRecordError::Utf8 {
            what: "a value row's text",
            at: at.saturating_add(why.valid_up_to()),
        })?;
        match state {
            VALUE => Ok(Some(Ok(text))),
            REFUSED => Ok(Some(Err(RowRefusal::Recorded(text)))),
            byte => Err(ItemsRecordError::Byte { what: "a value row's state", byte }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// No rows write no byte: after `append` of none, a record is byte for byte what it was,
    /// both header fields 0. TWIN: one row writes the section and sets both fields.
    #[test]
    fn no_rows_write_no_byte() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out: RecordBytes<'_> = RecordBytes::new_in(alloc);
        out.resize(8 + 4 * (F_VALUES_AT + 1), 0);
        out[..4].copy_from_slice(b"head");
        let before: std::vec::Vec<u8> = out.iter().copied().collect();
        with alloc = alloc { append(&mut out, &[], 0) }.unwrap_or_else(|e| panic!("append of no rows: {e:?}"));
        assert_eq!(out.as_slice(), before.as_slice(), "no rows, no byte");

        let rows = [ValueRow { item: ItemKey(blaze_id::ContentId([1; 32])), attr: "link_name", value: Ok("sym"), reads: &[] }];
        let text_bytes = text_len(&rows).expect("measure one row");
        with alloc = alloc { append(&mut out, &rows, text_bytes) }.unwrap_or_else(|e| panic!("append of one row: {e:?}"));
        assert!(out.len() > before.len(), "twin: one row writes the section");
        assert_eq!(le32(&out, 8 + 4 * F_VALUES_COUNT), 1);
        assert_ne!(le32(&out, 8 + 4 * F_VALUES_AT), 0);
        assert!(matches!(ValueTable::open(&out, before.len()), Ok(Some(_))));
        out.extend_from_slice(&[0]);
        assert!(ValueTable::open(&out, before.len()).is_err());
    }

    /// Pre-sizing `out` with `encoded_len_bound` prevents reallocation even for >250-byte
    /// `export_name`/`link_name` values on a bump allocator where `append` allocates scratch above `out`.
    #[test]
    fn long_values_do_not_reallocate_presized_output() {
        let frame = blaze_mem::Frame::with_reserve(1 << 20, blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.bump().alloc();
        let long_export = "export_symbol_".repeat(20);
        let long_link = "link_symbol_".repeat(24);
        assert!(long_export.len() > 250 && long_link.len() > 250);
        let rows = [
            ValueRow { item: ItemKey(blaze_id::ContentId([1; 32])), attr: "export_name", value: Ok(long_export.as_str()), reads: &[] },
            ValueRow { item: ItemKey(blaze_id::ContentId([2; 32])), attr: "link_name", value: Ok(long_link.as_str()), reads: &[] },
            ValueRow { item: ItemKey(blaze_id::ContentId([3; 32])), attr: "export_name", value: Ok(long_export.as_str()), reads: &[] },
        ];
        let base_len = 8 + 4 * (F_VALUES_AT + 1) + 5; // unaligned tail to exercise pad()
        let text_bytes = text_len(&rows).expect("measure long values");
        let bound = encoded_len_bound(rows.len(), text_bytes);
        let mut out: RecordBytes<'_> = RecordBytes::with_capacity_in(base_len + bound, alloc);
        out.resize(base_len, 0);
        let ptr_before = out.as_ptr();
        let cap_before = out.capacity();
        with alloc = alloc { append(&mut out, &rows, text_bytes) }.expect("append long values");
        assert_eq!(out.as_ptr(), ptr_before, "out must not reallocate when pre-sized with encoded_len_bound");
        assert_eq!(out.capacity(), cap_before, "out capacity must stay unchanged");
        assert!(out.len() <= base_len + bound, "encoded bytes must fit within encoded_len_bound");
        assert_eq!(frame.abandoned().bytes, 0, "no bump bytes abandoned during values::append");
    }
}
