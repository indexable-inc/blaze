//! A trait's or an impl's members read in place (D114 rule 1): the owner's row is found by one
//! binary search of the owners table, and its members are a run of the members table, each row
//! read from the bytes when asked. Nothing is decoded ahead or kept; [`Members`] is a `Copy` of
//! a reference and two numbers.

use blaze_id::ItemKey;
use blaze_own::blaze_int::idx;
use blaze_surface::{ItemIndex, ItemKind};

use super::{
    BODY_HOLDS_ITEMS, CTOR_OR_WRITTEN_BY, ItemsRecord, ItemsRecordError, MemberRow, NAMED, T_MEMBERS, T_OWNERS, TextSpan, key_at, le32,
};
use crate::resolve::At;

/// An owner's members, in declaration order, as rows of its crate's items record.
#[derive(Clone, Copy)]
pub struct Members<'r, 'a> {
    record: &'r ItemsRecord<'a>,
    first: usize,
    count: usize,
}

impl<'r, 'a> Members<'r, 'a> {
    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Member `i`, read from its row; `Ok(None)` past the last.
    pub fn get(&self, i: usize) -> Result<Option<MemberRow<'a>>, ItemsRecordError> {
        if i >= self.count {
            return Ok(None);
        }
        self.record.member_row(self.first + i).map(Some)
    }

    /// Every member, each read from its row as the iterator reaches it.
    pub fn iter(&self) -> MemberRows<'r, 'a> {
        MemberRows { record: self.record, rows: self.first..self.first + self.count }
    }
}

/// Declaration-order rows, independent of the temporary `Members` handle.
pub struct MemberRows<'r, 'a> {
    record: &'r ItemsRecord<'a>,
    rows: core::ops::Range<usize>,
}

impl<'a> Iterator for MemberRows<'_, 'a> {
    type Item = Result<MemberRow<'a>, ItemsRecordError>;

    fn next(&mut self) -> Option<Self::Item> {
        self.rows.next().map(|i| self.record.member_row(i))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.rows.size_hint()
    }
}

impl ExactSizeIterator for MemberRows<'_, '_> {}

impl<'a> ItemsRecord<'a> {
    /// A trait's or an impl's members in declaration order (question 13), read in place;
    /// `Ok(None)` when `owner` is no trait or impl the crate holds members of.
    pub fn members(&self, owner: ItemKey) -> Result<Option<Members<'_, 'a>>, ItemsRecordError> {
        let Some(i) = self.find(T_OWNERS, owner) else { return Ok(None) };
        self.members_at(i).map(Some)
    }

    /// Merge the sorted owner table with a nondecreasing stream of item keys.
    pub fn members_for_item(&self, cursor: &mut usize, item: ItemKey) -> Result<Option<Members<'_, 'a>>, ItemsRecordError> {
        while *cursor < self.counts[T_OWNERS] {
            let owner = key_at(self.bytes, self.row(T_OWNERS, *cursor));
            if owner == item {
                return self.members_at(*cursor).map(Some);
            }
            if owner > item {
                break;
            }
            *cursor += 1;
        }
        Ok(None)
    }

    fn members_at(&self, i: usize) -> Result<Members<'_, 'a>, ItemsRecordError> {
        let r = self.row(T_OWNERS, i);
        let (first, count) = (idx(le32(self.bytes, r + 32)), idx(le32(self.bytes, r + 36)));
        if first.checked_add(count).map_or(true, |end| end > self.counts[T_MEMBERS]) {
            return Err(ItemsRecordError::Short { what: "an owner's member rows", at: first });
        }
        Ok(Members { record: self, first, count })
    }

    /// Member row `k` of the members table, below its count.
    fn member_row(&self, k: usize) -> Result<MemberRow<'a>, ItemsRecordError> {
        let cols = &self.member_cols;
        let meta = cols.meta.get(k);
        let name_len = u32::try_from(meta & 0xffff).unwrap_or(0);
        let kind_byte = u8::try_from((meta >> 16) & 0xff).unwrap_or(0);
        let flags = u8::try_from((meta >> 24) & 0xff).unwrap_or(0);
        let lifetimes = u16::try_from((meta >> 32) & 0xffff).unwrap_or(0);
        let outline = ItemIndex(cols.outline.get_u32(k));
        let at = self.at_of(cols.code.get_u32(k))?;
        let text = self.item_span(at, outline, cols.start.get_u32(k), cols.len.get_u32(k))?;
        let written_by = if flags & CTOR_OR_WRITTEN_BY != 0 {
            let Some(TextSpan { at: At::Expansion(call), .. }) = text else {
                return Err(ItemsRecordError::NoPlace { key: self.member_key(k) });
            };
            Some(call)
        } else {
            None
        };
        Ok(MemberRow {
            key: self.member_key(k),
            name: if flags & NAMED != 0 { Some(self.str_at("a member's name", cols.name_at.get_u32(k), name_len)?) } else { None },
            outline,
            kind: ItemKind::from_byte(kind_byte).ok_or(ItemsRecordError::Byte { what: "a member's kind", byte: kind_byte })?,
            body_holds_items: flags & BODY_HOLDS_ITEMS != 0,
            text,
            written_by,
            lifetimes: super::lifetimes_of(lifetimes),
        })
    }
}
