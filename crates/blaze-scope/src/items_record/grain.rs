//! An item's chain identifies its fine-grained dependency cell. Its body digest belongs to the
//! record that owns its text. File rows join the current FileItems entry by outline index.
//! Expansion rows refer to a digest stored after this section's chain rows.

use blaze_zir::file_items::Outline;
use blaze_id::{ContentId, ItemKey};
use blaze_surface::{Item, RecordBytes};

use super::{ItemsRecord, ItemsRecordError, NONE, T_ITEMS, id_at, le32, pad, put32, u32_of};
use crate::resolve::{At, CrateNames};

pub(super) const F_GRAIN_AT: usize = 37;
pub(super) const GRAIN_ROW: usize = 36;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ItemPieces {
    pub chain: ContentId,
    pub body: ContentId,
}

/// `item`'s chain in `outline` of `text`: for it and each entry it is written in, up to the
/// text's root, the kind's byte, the name as written (length, bytes; empty for none), the
/// disambiguator and, for an entry with no name (an impl, a `use`, a macro call), its head, so
/// two unnamed siblings never share a chain. A walk up the parents, no recursion.
///
/// The chain's one home is `blaze_zir::file_items::item_chain`: this is a call
/// to it, the bytes and the domain as they were.
pub fn item_chain(outline: &Outline<'_>, item: &Item, text: &str) -> ContentId {
    blaze_zir::file_items::item_chain(outline, item, text)
}

/// `item`'s two digests.
pub fn pieces_of(outline: &Outline<'_>, item: &Item, text: &str) -> ItemPieces {
    ItemPieces { chain: item_chain(outline, item, text), body: item.hash }
}

/// Appends the grain section for `items` (the item rows' keys, in their order) to `out`, a
/// record whose header is written, and sets its offset in the header.
pub(super) fn append(out: &mut RecordBytes<'_>, names: &CrateNames<'_>, items: &[ItemKey]) -> Result<(), ItemsRecordError> {
    pad(out)?;
    let at = u32_of(out.len(), "the item grain section")?;
    let expansion_count = items
        .iter()
        .filter(|key| matches!(names.tables.texts.get(*key), Some((_, At::Expansion(_)))))
        .count();
    let mut expansion_hashes = RecordBytes::with_capacity_in(expansion_count.saturating_mul(32), *out.allocator());
    for key in items {
        let (it, place) = names.tables.texts.get(key).ok_or(ItemsRecordError::NoOutline { item: *key })?;
        let (text, outline) = names.outline_at(*place).ok_or(ItemsRecordError::NoOutline { item: *key })?;
        let item = outline.items().get(it.item.0 as usize).ok_or(ItemsRecordError::NoOutline { item: *key })?;
        out.extend_from_slice(&item_chain(outline, item, text).0);
        let offset = match place {
            At::Expansion(_) => {
                let offset = u32_of(expansion_hashes.len(), "expansion item hashes")?;
                expansion_hashes.extend_from_slice(&item.hash.0);
                offset
            }
            At::File(_) => NONE,
        };
        put32(out, offset);
    }
    out.extend_from_slice(&expansion_hashes);
    let field = 8 + 4 * F_GRAIN_AT;
    out[field..field + 4].copy_from_slice(&at.to_le_bytes());
    Ok(())
}

impl<'a> ItemsRecord<'a> {
    /// Item row `i`'s chain, read directly from the grain section without opening its source file.
    pub fn chain_at(&self, i: usize) -> Result<ContentId, ItemsRecordError> {
        let short = ItemsRecordError::Short { what: "an item grain row", at: i };
        if self.counts.get(T_ITEMS).is_none_or(|&n| i >= n) {
            return Err(short);
        }
        let Ok(base) = usize::try_from(self.field(F_GRAIN_AT)) else {
            return Err(short);
        };
        if base == 0 {
            return Err(short);
        }
        let Some(r) = i.checked_mul(GRAIN_ROW).and_then(|o| base.checked_add(o)).filter(|r| r.checked_add(GRAIN_ROW).is_some_and(|end| end <= self.bytes.len())) else {
            return Err(short);
        };
        Ok(id_at(self.bytes, r))
    }

    /// The item `key`'s chain; `Ok(None)` when the crate has no item with text under that key.
    pub fn chain(&self, key: ItemKey) -> Result<Option<ContentId>, ItemsRecordError> {
        match self.find(T_ITEMS, key) {
            Some(i) => self.chain_at(i).map(Some),
            None => Ok(None),
        }
    }

    /// Item row `i`'s pieces, as the solve saw them.
    pub fn pieces_at(&self, i: usize) -> Result<ItemPieces, ItemsRecordError> {
        let short = ItemsRecordError::Short { what: "an item grain row", at: i };
        if self.counts.get(T_ITEMS).is_none_or(|&n| i >= n) {
            return Err(short);
        }
        let Ok(base) = usize::try_from(self.field(F_GRAIN_AT)) else {
            return Err(short);
        };
        if base == 0 {
            return Err(short);
        }
        let Some(r) = i.checked_mul(GRAIN_ROW).and_then(|o| base.checked_add(o)).filter(|r| r.checked_add(GRAIN_ROW).is_some_and(|end| end <= self.bytes.len())) else {
            return Err(short);
        };
        let offset = le32(self.bytes, r + 32);
        let body = match self.at_of(self.item_code(i))? {
            Some(At::File(file)) => {
                if offset != NONE {
                    return Err(short);
                }
                self.file_body_hash(file, self.item_outline(i))?
            }
            Some(At::Expansion(_)) => {
                let offset = offset as usize;
                let limit = self.field(super::owners::F_OWNED_AT) as usize;
                let hashes = self.counts[T_ITEMS].checked_mul(GRAIN_ROW).and_then(|n| base.checked_add(n)).ok_or(short)?;
                let pos = hashes.checked_add(offset).filter(|n| offset.is_multiple_of(32) && n.checked_add(32).is_some_and(|end| end <= limit))
                    .ok_or(ItemsRecordError::Short { what: "an expansion item hash", at: offset })?;
                id_at(self.bytes, pos)
            }
            None => return Err(ItemsRecordError::NoPlace { key: self.item_key(i) }),
        };
        Ok(ItemPieces { chain: id_at(self.bytes, r), body })
    }

    /// The item `key`'s pieces; `Ok(None)` when the crate has no item with text under that key.
    pub fn pieces(&self, key: ItemKey) -> Result<Option<ItemPieces>, ItemsRecordError> {
        match self.find(T_ITEMS, key) {
            Some(i) => self.pieces_at(i).map(Some),
            None => Ok(None),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum ItemNow<'a> {
    Same(super::ItemRow<'a>),
    Fresh { row: super::ItemRow<'a>, text: &'a str, body_changed: bool },
}

impl<'a, L: super::LoadItems<'a>> super::RecordItems<'a, L> {
    /// Compare two snapshots of the same surface. Only the FileItems records carry the
    /// before and after body digests. Trivia can move a span without changing either digest.
    pub fn item_now_since(&self, key: ItemKey, before: &ItemsRecord<'_>) -> Result<Option<ItemNow<'a>>, ItemsRecordError> {
        let Some((krate, record)) = self.of(key)? else { return Ok(None) };
        let Some(row) = record.item(key)? else { return Ok(None) };
        let at = row.text.ok_or(ItemsRecordError::NoPlace { key })?.at;
        let text = self.whole(krate, at)?;
        let old = before.identity(key)?.ok_or(ItemsRecordError::NoPlace { key })?;
        let (Some(At::File(old_file)), At::File(file)) = (old.at, at) else {
            if let (Some(At::Expansion(was)), At::Expansion(call)) = (old.at, at) {
                if was != call {
                    return Err(ItemsRecordError::NoPlace { key });
                }
                let saw = before.expansion(call).ok_or(ItemsRecordError::NoPlace { key })?.id;
                let found = record.expansion(call).ok_or(ItemsRecordError::NoPlace { key })?.id;
                if saw == found { return Ok(Some(ItemNow::Same(row))); }
                return Err(ItemsRecordError::Stale { krate: record.key(), file: None, call: Some(call), saw, found });
            }
            return Err(ItemsRecordError::NoPlace { key });
        };
        let (saw, was, previous) = before.file_entry(old_file, old.outline, |s, item| (s.surface(), s.id(), item.hash))?;
        let (found, now, current) = record.file_entry(file, row.outline, |s, item| (s.surface(), s.id(), item.hash))?;
        if saw != found {
            return Err(ItemsRecordError::Stale { krate: record.key(), file: Some(file), call: None, saw, found });
        }
        if was == now {
            return Ok(Some(ItemNow::Same(row)));
        }
        Ok(Some(ItemNow::Fresh { row, text, body_changed: previous != current }))
    }
}
