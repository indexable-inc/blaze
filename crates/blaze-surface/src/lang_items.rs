//! The `LangItems` record: the lang items one crate defines. The lookup across the crates a
//! crate loads (`blaze_impls::lang_item`) is blaze-impls'.
//!
//! A lang item is named by the text of its `#[lang = ".."]` ([`LangName`], 1 to
//! [`MAX_LANG_NAME`] bytes), not by an enum of this crate's: the table of lang items is
//! hir-def's (`lang_item::LangItemEnum`), and this record files whatever names a crate's
//! attributes give, so it neither duplicates that table nor moves when it grows.
//!
//! The layout (`LangRoot`, version 2): the crate's key, its entries (`LangEntry`: where the
//! name is in the names table, its length, and the item's key), sorted by name, so a lookup is
//! one binary search, and the names' bytes back to back. Version 1 held each name in a fixed
//! 32-byte field, which refused `core`'s `panic_misaligned_pointer_dereference` (36 bytes).
//!
//! Across the graph, rustc loads every crate's lang items and refuses a name defined twice
//! (E0152). `blaze_impls::lang_item` reads, in index order, the crates `from` loads that may
//! define lang items ([`CrateFlags::LANG_ITEMS`](crate::crate_graph::CrateFlags::LANG_ITEMS),
//! from each crate's roots: the language's crates and those with `#![feature(lang_items)]`),
//! typically `core`, `alloc` and `std`; every read is noted, and a second definition is a
//! refusal naming both.

use core::fmt;
#[cfg(test)]
use core::mem::offset_of;

use blaze_format::{FormatError, Part, Record, SchemaHash, Slice, Writer, WriterOpts, schema_of};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::Alloc;

use crate::scratch::ScratchVec;

use crate::column::{Layout, RecordBytes, Text, at_of_record, field_at, text_in, text_of};

/// The longest lang item name, in bytes: a bound on a table entry (rule 18), far past every
/// name rustc's table has (the longest, 36 bytes, is `panic_misaligned_pointer_dereference`).
pub const MAX_LANG_NAME: usize = 256;

/// The text of a `#[lang = ".."]`: 1 to [`MAX_LANG_NAME`] bytes with no NUL, borrowed from
/// the attribute or from the record it is read from. Names order by their bytes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LangName<'t>(&'t str);

/// Why text is not a [`LangName`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LangNameError {
    Empty,
    TooLong { len: usize },
    Nul,
}

impl fmt::Display for LangNameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LangNameError::Empty => f.write_str("an empty lang item name"),
            LangNameError::TooLong { len } => {
                write!(f, "a lang item name of {len} bytes, past the {MAX_LANG_NAME} a record holds")
            }
            LangNameError::Nul => f.write_str("a lang item name with a NUL byte"),
        }
    }
}

impl core::error::Error for LangNameError {}

impl<'t> LangName<'t> {
    /// The name `text` is.
    pub const fn new(text: &'t str) -> Result<LangName<'t>, LangNameError> {
        let bytes = text.as_bytes();
        if bytes.is_empty() {
            return Err(LangNameError::Empty);
        }
        if bytes.len() > MAX_LANG_NAME {
            return Err(LangNameError::TooLong { len: bytes.len() });
        }
        let mut at = 0;
        while at < bytes.len() {
            if bytes[at] == 0 {
                return Err(LangNameError::Nul);
            }
            at += 1;
        }
        Ok(LangName(text))
    }

    pub fn as_str(&self) -> &'t str {
        self.0
    }
}

impl fmt::Debug for LangName<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Display for LangName<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Why a crate's lang items are not a record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LangItemsError<'t> {
    /// The crate defines `name` twice (E0152): its two items, by key order.
    Duplicate { krate: CrateItemKey, name: LangName<'t>, first: ItemKey, second: ItemKey },
    /// An item not of the crate whose record is built.
    ForeignItem { krate: CrateItemKey, name: LangName<'t>, item: ItemKey },
    /// The tables exceed a record's count or relative offset limits.
    TooLarge { bytes: usize },
}

impl fmt::Display for LangItemsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LangItemsError::Duplicate { krate, name, first, second } => write!(
                f,
                "the crate {krate:x} defines the lang item `{name}` twice, as {first:x} and {second:x} (E0152)"
            ),
            LangItemsError::ForeignItem { krate, name, item } => write!(
                f,
                "the lang item `{name}` of the crate {krate:x} names {item:x}, an item of another crate"
            ),
            LangItemsError::TooLarge { bytes } => {
                write!(f, "lang item tables with {bytes} name bytes exceed the record's offset limits")
            }
        }
    }
}

impl core::error::Error for LangItemsError<'_> {}

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    struct LangEntry: 2 {
        item: ContentId,
        name_at: u32,
        name_len: u32,
    }
}

impl LangEntry {
    fn text(&self) -> Text {
        Text { at: self.name_at, len: self.name_len }
    }
}

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct LangRoot: 2 {
        krate: ContentId,
        entries: Slice<LangEntry>,
        names: Slice<u8>,
    }
}

type LangRootOffsets = crate::RecordOffsets<
    LangRoot, { blaze_format::declared::Reflected::<LangRoot>::COUNT },
>;

/// The schema of a `LangItems` buffer.
pub const LANG_SCHEMA: SchemaHash =
    schema_of(&[Part::Str("LangItems"), Part::U64(2), Part::Schema(LangRoot::SCHEMA)]);

/// `krate`'s `LangItems` record of `items`, in any order, in `alloc`: equal bytes for every
/// order.
pub fn build_lang_items<'a, 't>(
    krate: CrateItemKey,
    items: &[(LangName<'t>, ItemKey)],
    alloc: Alloc<'a>,
) -> Result<RecordBytes<'a>, LangItemsError<'t>> {
    with alloc = alloc {
        build_lang_items_record(krate, items)
    }
}

fn build_lang_items_record<'a, 't>(
    krate: CrateItemKey,
    items: &[(LangName<'t>, ItemKey)],
) -> Result<RecordBytes<'a>, LangItemsError<'t>> using alloc: Alloc<'a> {
    if let Some(&(name, item)) = items.iter().find(|(_, item)| !item.is_of(krate)) {
        return Err(LangItemsError::ForeignItem { krate, name, item });
    }
    let mut entries: ScratchVec<'a, (LangName<'t>, ItemKey)> = ScratchVec::from_slice_in(items, alloc);
    entries.sort_unstable();
    if let Some(pair) = entries.windows(2).find(|pair| pair[0].0 == pair[1].0) {
        return Err(LangItemsError::Duplicate {
            krate,
            name: pair[0].0,
            first: pair[0].1,
            second: pair[1].1,
        });
    }
    let total = entries.iter().try_fold(0usize, |total, (name, _)| {
        total.checked_add(name.0.len()).ok_or(LangItemsError::TooLarge { bytes: usize::MAX })
    })?;
    if u32::try_from(total).is_err() {
        return Err(LangItemsError::TooLarge { bytes: total });
    }
    let mut rows: ScratchVec<'a, LangEntry> = ScratchVec::with_capacity_in(entries.len(), alloc);
    let mut names: ScratchVec<'a, u8> = ScratchVec::with_capacity_in(total, alloc);
    for &(name, item) in entries.iter() {
        let at = u32::try_from(names.len()).map_err(|_| LangItemsError::TooLarge { bytes: total })?;
        let len = u32::try_from(name.0.len()).map_err(|_| LangItemsError::TooLarge { bytes: total })?;
        names.extend_from_slice(name.0.as_bytes());
        rows.push(LangEntry { item: item.0, name_at: at, name_len: len });
    }
    let mut out = Writer::new(WriterOpts { schema: LANG_SCHEMA, alloc: alloc, capacity: None });
    let entries_at = out.push_slice(&rows);
    let names_at = out.push_slice(&names);
    let at = out.next::<LangRoot>();
    let root = LangRoot {
        krate: krate.0,
        entries: Slice::between_as(field_at(at, const { LangRootOffsets::field("entries") }), entries_at, rows.len())
            .map_err(|_| LangItemsError::TooLarge { bytes: total })?,
        names: Slice::between_as(field_at(at, const { LangRootOffsets::field("names") }), names_at, names.len())
            .map_err(|_| LangItemsError::TooLarge { bytes: total })?,
    };
    let written = out.push(&root);
    debug_assert_eq!(written, at);
    Ok(out.finish(at))
}

/// A crate's `LangItems` read in place.
#[derive(Clone, Copy, Debug)]
pub struct LangItemsView<'a> {
    krate: CrateItemKey,
    entries: &'a [LangEntry],
    names: &'a str,
}

impl<'a> LangItemsView<'a> {
    /// The record in `buffer`, its schema, layout and every name checked: once, so a lookup
    /// reads names without checking them again.
    pub fn read(buffer: &'a [u8]) -> Result<LangItemsView<'a>, FormatError> {
        let root = blaze_format::open_as::<LangRoot>(buffer, LANG_SCHEMA)?;
        let krate = CrateItemKey(root.krate);
        let mut layout = Layout::new(buffer);
        let entries = layout.pushed(&root.entries)?;
        let bytes = layout.pushed(&root.names)?;
        layout.finish::<LangRoot>()?;
        let bad_names = |what| FormatError::Invalid { at: at_of_record(&root.names, buffer), what };
        let names = core::str::from_utf8(bytes)
            .map_err(|_| bad_names("invalid UTF-8 in lang item names"))?;
        let mut next = 0usize;
        let mut last: Option<LangName<'a>> = None;
        for entry in entries {
            let bad = |what| FormatError::Invalid { at: at_of_record(entry, buffer), what };
            if !ItemKey(entry.item).is_of(krate) {
                return Err(bad("a lang item from another crate"));
            }
            if usize::try_from(entry.name_at) != Ok(next) {
                return Err(bad("lang item names are not packed consecutively"));
            }
            let text = text_in(names, entry.text()).ok_or_else(|| bad("invalid lang item name span"))?;
            let name = LangName::new(text).map_err(|_| bad("invalid lang item name"))?;
            if last.map_or(false, |last| last >= name) {
                return Err(bad("lang items not sorted strictly by name"));
            }
            next = next.checked_add(text.len()).ok_or_else(|| bad("lang item name offset overflow"))?;
            last = Some(name);
        }
        if next != names.len() {
            return Err(bad_names("unclaimed lang item name bytes"));
        }
        Ok(LangItemsView { krate, entries, names })
    }

    pub fn krate(&self) -> CrateItemKey {
        self.krate
    }

    /// The item the crate defines as `name`.
    pub fn get(&self, name: LangName<'_>) -> Option<ItemKey> {
        match self.entries.binary_search_by(|entry| self.name_of(entry).as_str().cmp(name.as_str())) {
            Ok(at) => Some(ItemKey(self.entries[at].item)),
            Err(_) => None,
        }
    }

    /// Every lang item, by name.
    pub fn iter(&self) -> impl Iterator<Item = (LangName<'a>, ItemKey)> + 'a {
        let view = *self;
        view.entries.iter().map(move |entry| (view.name_of(entry), ItemKey(entry.item)))
    }

    /// The name of `entry`, which `read` checked.
    fn name_of(&self, entry: &LangEntry) -> LangName<'a> {
        LangName(text_of(self.names, entry.text()))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ContentId, CrateItemKey, ItemKey, LANG_SCHEMA, LangEntry, LangItemsView, LangName, LangRoot,
        MAX_LANG_NAME, Writer, WriterOpts, build_lang_items, offset_of,
    };
    use blaze_format::Aligned;
    use blaze_own::testing::heap;
    use crate::crate_graph::slice_field;

    const KRATE: CrateItemKey = CrateItemKey(ContentId([b'a'; 32]));

    fn record(entries: &[LangEntry], names: &[u8]) -> Aligned {
        let mut out = Writer::new(WriterOpts { schema: LANG_SCHEMA, alloc: heap().alloc(), capacity: None });
        let entries_at = out.push_slice(entries);
        let names_at = out.push_slice(names);
        let at = out.next::<LangRoot>();
        let root = LangRoot {
            krate: KRATE.0,
            entries: slice_field(at, offset_of!(LangRoot, entries), entries_at, entries.len()),
            names: slice_field(at, offset_of!(LangRoot, names), names_at, names.len()),
        };
        assert_eq!(out.push(&root), at);
        Aligned::copy_from(&out.finish(at))
    }

    #[test]
    fn lookups_and_iteration_use_sorted_utf8_names() {
        let mut other = KRATE.0;
        other.0[31] = 1;
        let [Ok(ascii), Ok(accented), Ok(missing)] = ["a", "é", "b"].map(LangName::new) else {
            panic!("expected valid language item names");
        };
        let a = (ascii, ItemKey(KRATE.0));
        let b = (accented, ItemKey(other));
        let Ok(record) = build_lang_items(KRATE, &[b, a], heap().alloc()) else { panic!("build language items") };
        let bytes = Aligned::copy_from(&record);
        let Ok(view) = LangItemsView::read(&bytes) else { panic!("read language items") };
        assert!(view.iter().eq([a, b]));
        assert_eq!(view.get(a.0), Some(a.1));
        assert_eq!(view.get(b.0), Some(b.1));
        assert_eq!(view.get(missing), None);
        let Ok(record) = build_lang_items(KRATE, &[], heap().alloc()) else { panic!("build empty language items") };
        let empty = Aligned::copy_from(&record);
        let Ok(view) = LangItemsView::read(&empty) else { panic!("read empty language items") };
        assert_eq!(view.get(a.0), None);
    }

    #[test]
    fn entries_must_belong_to_the_crate_and_partition_names_in_order() {
        let first = LangEntry { item: KRATE.0, name_at: 0, name_len: 1 };
        let second = LangEntry { name_at: 1, ..first };
        let pair = [first, second];
        assert!(LangItemsView::read(&record(&pair, b"ab")).is_ok());
        for names in [b"ba", b"aa"] {
            assert!(LangItemsView::read(&record(&pair, names)).is_err());
        }
        let foreign = LangEntry { item: ContentId([b'x'; 32]), ..second };
        assert!(LangItemsView::read(&record(&[first, foreign], b"ab")).is_err());
        assert!(LangItemsView::read(&record(&pair, b"abc")).is_err());
        let gap = LangEntry { name_at: 2, ..second };
        assert!(LangItemsView::read(&record(&[first, gap], b"abc")).is_err());
        let overlap = LangEntry { name_len: 2, ..first };
        assert!(LangItemsView::read(&record(&[overlap, second], b"ab")).is_err());
        for entry in [gap, LangEntry { name_at: u32::MAX, ..second }, LangEntry { name_len: u32::MAX, ..second }] {
            assert!(LangItemsView::read(&record(&[first, entry], b"ab")).is_err());
        }
    }

    #[test]
    fn names_obey_lang_name_byte_limits_and_encoding() {
        let check = |bytes: &[u8]| {
            let Ok(name_len) = u32::try_from(bytes.len()) else { panic!("test name exceeds u32") };
            let entry = LangEntry { item: KRATE.0, name_at: 0, name_len };
            LangItemsView::read(&record(&[entry], bytes)).is_ok()
        };
        assert!(check(&[b'a'; MAX_LANG_NAME]));
        assert!(!check(&[b'a'; MAX_LANG_NAME + 1]));
        assert!(!check(b""));
        assert!(!check(b"a\0b"));
        assert!(!check(b"\xff"));
    }

    #[test]
    fn names_cannot_alias_the_entry_table_even_if_the_bytes_match() {
        let bytes = record(&[LangEntry { item: KRATE.0, name_at: 0, name_len: 1 }], b"a");
        let Ok(view) = LangItemsView::read(&bytes) else { panic!("read language items") };
        let entry = crate::column::at_of_record(&view.entries[0], &bytes);
        let Ok(header) = blaze_format::header(&bytes) else { panic!("read language items header") };
        let Ok(root) = usize::try_from(header.root) else { panic!("root offset exceeds usize") };
        let field = root + offset_of!(LangRoot, names);
        let Ok(entry) = i32::try_from(entry) else { panic!("entry offset exceeds i32") };
        let Ok(field_at) = i32::try_from(field) else { panic!("names field offset exceeds i32") };
        let delta = entry - field_at;
        let mut corrupt = bytes.to_vec();
        corrupt[field..field + 4].copy_from_slice(&delta.to_le_bytes());
        assert!(LangItemsView::read(&Aligned::copy_from(&corrupt)).is_err());
    }
}
