//! The HPACK decoder (RFC 7541 sections 3, 4.2, 6): one field block in, its fields out, the
//! dynamic table updated as each representation says. One loop over the block; nothing recurses.
//!
//! Bounded (RFC 9113 section 10.5.1, "SETTINGS_MAX_HEADER_LIST_SIZE"): the caller passes the
//! most bytes the decoded list may hold, by section 4.1's accounting (name, value, 32 per
//! field). Past it the decoder stops copying fields out and says so ([`Decoded::over`]), but goes
//! on decoding to the block's end: the dynamic table must take every insertion the encoder made
//! or the two tables part ways (RFC 7541 section 2.2: "the decoder ... must process"). An indexed
//! field past the cap costs one lookup and no copy, so a block that names one large entry many
//! times (the header list bomb) costs time in its own length and memory in the cap alone.

#![blaze::sans_io]

use blaze_own::Alloc;
use blaze_own::cap::Vec;

use super::{
    Halt, HpackFault, MAX_FIELD_SIZE, MAX_FIELDS, get_int, huffman,
    table::{ENTRY_OVERHEAD, STATIC, STATIC_LEN, Side, Table, entry_size},
};
use crate::{Buffer, head::Fields};

/// What one block decoded to, beside the fields.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Decoded {
    /// The decoded list's size by section 4.1's accounting, all of it (past the cap too).
    pub list_size: u64,
    /// Whether a field, list size or field count exceeded its cap. Only the prefix was copied.
    pub over: bool,
}

/// One connection's decoder.
pub struct Decoder<'a> {
    table: Table<'a>,
    /// The SETTINGS_HEADER_TABLE_SIZE in force: the most a size update may set.
    allowed: u32,
    /// A size update is owed at the next block's start: the allowed maximum went below the
    /// table's.
    update_owed: Option<u32>,
    name: Buffer<'a, u8>,
    value: Buffer<'a, u8>,
}

impl<'a> Decoder<'a> {
    /// A decoder whose table may be `allowed` bytes (the peer's encoder starts at it: RFC 9113
    /// section 6.5.2, SETTINGS_HEADER_TABLE_SIZE's initial value is 4096).
    pub fn new(allowed: u32, alloc: Alloc<'a>) -> Decoder<'a> {
        let allowed = allowed.min(super::MAX_TABLE_SIZE);
        Decoder {
            table: Table::new(Side::Decoder, allowed, alloc),
            allowed,
            update_owed: None,
            name: Buffer::new_in(alloc),
            value: Buffer::new_in(alloc),
        }
    }

    /// The dynamic table.
    pub fn table(&self) -> &Table<'a> {
        &self.table
    }

    #[cfg(test)]
    pub(crate) fn plant(&mut self, plant: crate::plant::Plant) {
        self.table.plant = plant;
    }

    /// Our SETTINGS_HEADER_TABLE_SIZE took effect (the peer acknowledged it): a size update to
    /// at most `allowed` is owed first when it is below the table's maximum now.
    pub fn set_allowed(&mut self, allowed: u32) {
        let allowed = allowed.min(super::MAX_TABLE_SIZE);
        if allowed < self.table.max() {
            self.update_owed = Some(self.update_owed.map_or(allowed, |old| old.min(allowed)));
        }
        self.allowed = allowed;
    }

    /// Decodes `block` into `out` (appended), copying fields while the list is at most
    /// `most_list` bytes and at most 256 fields, each at most 64 KiB including overhead.
    pub fn decode(&mut self, block: &[u8], out: &mut Fields<'_>, most_list: u32) -> Result<Decoded, Halt> {
        let mut at = 0;
        let mut fields_seen = 0usize;
        let mut updates = 0u8;
        let mut decoded = Decoded { list_size: 0, over: false };
        while let Some(&first) = block.get(at) {
            if first & 0x20 != 0 && first & 0xc0 == 0 {
                // 001xxxxx: a dynamic table size update (section 6.3).
                if fields_seen != 0 {
                    return Err(HpackFault::SizeUpdateLate.into());
                }
                updates += 1;
                if updates > 2 {
                    return Err(HpackFault::SizeUpdatesOverTwo.into());
                }
                let size = get_int(block, &mut at, 5)?;
                let most = self.update_owed.unwrap_or(self.allowed);
                if size > most {
                    return Err(HpackFault::SizeOverMax { size, most }.into());
                }
                // Of two updates, the first must signal the smallest maximum.
                if updates == 2 && self.table.max() > size {
                    return Err(HpackFault::SizeOverMax { size: self.table.max(), most: size }.into());
                }
                self.table.set_max(size);
                self.update_owed = None;
                continue;
            }
            if self.update_owed.is_some() {
                return Err(HpackFault::SizeUpdateMissing.into());
            }
            fields_seen = fields_seen.saturating_add(1);
            if fields_seen > MAX_FIELDS {
                decoded.over = true;
            }
            if first & 0x80 != 0 {
                // 1xxxxxxx: an indexed field (section 6.1).
                let index = get_int(block, &mut at, 7)?;
                let (name, value) = lookup(&self.table, index)?;
                emit(out, name, value, false, entry_size(name, value), most_list, &mut decoded)?;
            } else {
                let indexed = first & 0x40 != 0;
                let never = !indexed && first & 0x10 != 0;
                let remaining = if decoded.over { 0 } else { u64::from(most_list).saturating_sub(decoded.list_size) };
                let table_limit = if indexed { u64::from(self.table.max()) } else { 0 };
                // Retain enough to synchronize the table even when the output budget is smaller.
                let budget = remaining.min(MAX_FIELD_SIZE).max(table_limit);
                let size = self.literal(block, &mut at, if indexed { 6 } else { 4 }, budget)?;
                emit(out, self.name.as_slice(), self.value.as_slice(), never, size, most_list, &mut decoded)?;
                if indexed {
                    if size > table_limit {
                        self.table.clear();
                    } else {
                        self.table.insert(self.name.as_slice(), self.value.as_slice())?;
                    }
                }
            }
        }
        if self.update_owed.is_some() {
            return Err(HpackFault::SizeUpdateMissing.into());
        }
        Ok(decoded)
    }

    /// Reads a literal's name (indexed or a string) into `self.name` and its value into
    /// `self.value`. A name taken from the dynamic table is copied: the insertion that follows
    /// may evict its entry (section 4.4's caution).
    fn literal(&mut self, block: &[u8], at: &mut usize, prefix: u8, limit: u64) -> Result<u64, Halt> {
        let index = get_int(block, at, prefix)?;
        let overhead = u64::from(ENTRY_OVERHEAD);
        let budget = limit.saturating_sub(overhead);
        self.name.vec_mut().clear();
        with alloc = self.name.alloc() {
            let name_len = if index == 0 {
                read_string(block, at, self.name.vec_mut(), budget)?
            } else {
                let (name, _) = lookup(&self.table, index)?;
                let len = u64::try_from(name.len()).map_err(HpackFault::Conversion)?;
                if len <= budget {
                    self.name.vec_mut().try_extend_from_slice(name)?;
                }
                len
            };
            self.value.vec_mut().clear();
            let value_len = read_string(block, at, self.value.vec_mut(), budget.saturating_sub(name_len))?;
            Ok(overhead.saturating_add(name_len).saturating_add(value_len))
        }
    }
}

/// The entry at `index` of the one address space (section 2.3.3).
fn lookup<'t>(table: &'t Table<'_>, index: u32) -> Result<(&'t [u8], &'t [u8]), HpackFault> {
    if index == 0 {
        return Err(HpackFault::IndexZero);
    }
    let missing = HpackFault::IndexOutOfRange { index, entries: STATIC_LEN.saturating_add(table.len()) };
    if index <= STATIC_LEN {
        let slot = index.checked_sub(1).ok_or(HpackFault::IndexZero)?;
        let slot = usize::try_from(slot).map_err(HpackFault::Conversion)?;
        return STATIC.get(slot).copied().ok_or(missing);
    }
    table.get(index.checked_sub(STATIC_LEN).ok_or(missing)?).ok_or(missing)
}

/// A string literal (section 5.2): `H` and a 7-bit-prefix length, then the octets.
fn read_string(block: &[u8], at: &mut usize, into: &mut Vec<u8>, budget: u64) -> Result<u64, Halt> using alloc: Alloc<'_> {
    let Some(&first) = block.get(*at) else {
        return Err(HpackFault::Truncated.into());
    };
    let huffman = first & 0x80 != 0;
    let length = get_int(block, at, 7)?;
    let len = usize::try_from(length).map_err(HpackFault::Conversion)?;
    let end = at.checked_add(len).ok_or(HpackFault::Truncated)?;
    let Some(bytes) = block.get(*at..end) else {
        return Err(HpackFault::Truncated.into());
    };
    *at = end;
    if huffman {
        huffman::decode_bounded(bytes, into, budget)
    } else {
        if u64::from(length) <= budget {
            into.try_extend_from_slice(bytes)?;
        }
        Ok(u64::from(length))
    }
}

/// Counts a field and copies it out while the list is within the cap.
fn emit(
    out: &mut Fields<'_>,
    name: &[u8],
    value: &[u8],
    never: bool,
    size: u64,
    most_list: u32,
    decoded: &mut Decoded,
) -> Result<(), Halt> {
    decoded.list_size = decoded.list_size.saturating_add(size);
    if size > MAX_FIELD_SIZE || decoded.list_size > u64::from(most_list) {
        decoded.over = true;
    }
    if !decoded.over {
        out.push(name, value, never)?;
    }
    Ok(())
}
