//! What every record of this crate is written and read with: a column's place, a record's
//! string table, offsets in a buffer, and the checks a view makes once when it is read.

use core::mem::{align_of, size_of, size_of_val};
use core::ops::Range;

use blaze_format::{FormatError, Record, Slice, Writer};
use blaze_own::{Alloc, Int};
pub(crate) use blaze_own::blaze_int::idx as wide;

use crate::error::BuildError;
use crate::scratch::{ScratchString, scratch_string};

/// A finished record's bytes, as blaze-format's [`Writer::finish`] hands them back: its
/// `std` vector until the builders write through `Writer<Own<Alloc>>` (blaze-format has the
/// blaze-own form; the holders outside move with it), the one place this crate names `std`.
pub type RecordBytes<'a> = std::vec::Vec<u8, Alloc<'a>>;

/// No row: a parent at the top, an item index not given.
pub(crate) const NONE: u32 = u32::MAX;

/// Replays the writer in push order. Every table starts exactly after the previous
/// table and its zero padding, including empty slices whose offsets `follow` ignores.
pub(crate) struct Layout<'a> {
    buffer: &'a [u8],
    end: usize,
}

impl<'a> Layout<'a> {
    pub(crate) fn new(buffer: &'a [u8]) -> Self {
        Self { buffer, end: blaze_format::HEADER_LEN }
    }

    fn pad(&mut self, align: usize) -> Result<u64, FormatError> {
        let at = u64::try_from(self.end).map_err(|_| FormatError::Header("record offset overflow"))?;
        let invalid = || FormatError::Invalid { at, what: "missing or nonzero record padding" };
        let end = blaze_format::zero_copy::align_up(self.end, align).map_err(|_| invalid())?;
        let padding = self.buffer.get(self.end..end).ok_or_else(invalid)?;
        if padding.iter().any(|&byte| byte != 0) {
            return Err(invalid());
        }
        self.end = end;
        u64::try_from(end).map_err(|_| invalid())
    }

    /// A direct `Writer::push_slice`, which aligns even an empty table.
    pub(crate) fn pushed<T: Record>(&mut self, field: &'a Slice<T>) -> Result<&'a [T], FormatError> {
        let start = self.pad(align_of::<T>())?;
        // The table starts at field + offset. Check the inverse directly so
        // only a diagnostic needs to locate an arbitrary field in the buffer.
        let invalid = |what| FormatError::Invalid { at: at_of_record(field, self.buffer), what };
        let misplaced = || invalid("a table outside its writer position");
        let expected = start.checked_add_signed(-i64::from(field.offset)).ok_or_else(misplaced)?;
        let index = usize::try_from(expected).map_err(|_| misplaced())?;
        if self.buffer.get(index..).map(<[u8]>::as_ptr) != Some(core::ptr::addr_of!(*field).cast()) {
            return Err(misplaced());
        }
        let rows = field.follow(self.buffer)?;
        self.end = self.end.checked_add(size_of_val(rows))
            .ok_or_else(|| invalid("table end overflow"))?;
        Ok(rows)
    }

    /// Unlike a direct push, `Column::push` omits empty tables entirely.
    pub(crate) fn column<T: Record>(&mut self, field: &'a Slice<T>) -> Result<&'a [T], FormatError> {
        if !field.is_empty() {
            return self.pushed(field);
        }
        if field.offset != 0 {
            return Err(FormatError::Invalid {
                at: at_of_record(field, self.buffer),
                what: "an empty column with a nonzero offset",
            });
        }
        Ok(&[])
    }

    pub(crate) fn finish<R: Record>(mut self) -> Result<(), FormatError> {
        let at = blaze_format::header(self.buffer)?.root;
        if self.pad(align_of::<R>())? != at {
            return Err(FormatError::Invalid { at, what: "a root outside its writer position" });
        }
        self.end = self.end.checked_add(size_of::<R>())
            .ok_or(FormatError::Invalid { at, what: "root end overflow" })?;
        self.pad(blaze_format::ALIGN)?;
        if self.end != self.buffer.len() {
            return Err(FormatError::Invalid { at, what: "trailing bytes after the padded root" });
        }
        Ok(())
    }
}

blaze_format::record! {
    /// Text in a record's string table: `len` bytes from byte `at`, a whole `str` that was
    /// pushed, so it starts and ends on a character's boundary.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct Text: 1 {
        pub(crate) at: u32,
        pub(crate) len: u32,
    }
}

impl Text {
    pub(crate) fn range(self) -> Range<usize> {
        let start = wide(self.at);
        start..start.saturating_add(wide(self.len))
    }
}

/// How far `bytes`, a part of `buffer`, are from its start: what a [`FormatError`] names.
pub(crate) fn at_of(bytes: &[u8], buffer: &[u8]) -> u64 {
    // Record::check can be called with unrelated slices. Compare byte positions
    // without assuming common provenance, even for an empty slice at the end.
    let at = buffer.partition_point(|byte| core::ptr::addr_of!(*byte) < bytes.as_ptr());
    at.widen_to::<u64>()
}

/// [`at_of`] of a record read from `buffer`.
pub(crate) fn at_of_record<T: Record>(record: &T, buffer: &[u8]) -> u64 {
    at_of(blaze_format::bytes_of_slice(core::slice::from_ref(record)), buffer)
}

/// Where the field `offset` bytes into a record written at `at` is.
pub(crate) fn field_at(at: u64, offset: usize) -> u64 {
    at.saturating_add(offset.widen_to::<u64>())
}

/// A count of `table`'s rows as the `u32` a record holds, refused past `u32::MAX`.
pub(crate) fn count(len: usize, table: &'static str) -> Result<u32, BuildError> {
    u32::try_from(len).map_err(|_| BuildError::TooLarge { table })
}

/// Where a column was written: nowhere when it is empty. Over the writer's allocator, which
/// blaze-format's `Placed` is not.
#[derive(Clone, Copy)]
pub(crate) struct Column {
    at: u64,
    len: usize,
}

impl Column {
    /// Writes `values` as a column; an empty one writes nothing.
    pub(crate) fn push<T: Record>(out: &mut Writer<Alloc<'_>>, values: &[T]) -> Column {
        match values.is_empty() {
            true => Column { at: 0, len: 0 },
            false => Column { at: out.push_slice(values), len: values.len() },
        }
    }

    /// The slice of this column for the field `offset` bytes into a record written at `at`.
    pub(crate) fn try_slice<T>(self, at: u64, offset: usize) -> Result<Slice<T>, blaze_format::Unfit> {
        match self.len {
            0 => Ok(Slice::EMPTY),
            len => Slice::between_as(field_at(at, offset), self.at, len),
        }
    }
}

#[cfg(test)]
#[test]
fn column_distance_includes_the_root_field_offset() {
    let column = Column { at: 64, len: 1 };
    let root = 64 + (1u64 << 31) - 8;
    assert_eq!(column.try_slice::<u8>(root, 8).unwrap().offset, i32::MIN);
    assert!(column.try_slice::<u8>(root, 9).is_err());
}

/// Pushes `root` as the last record of `out` and finishes the buffer with it as its root.
/// `make` builds the root from where it will be written, so its slices can be made.
pub(crate) fn finish_with<'a, R: Record>(
    mut out: Writer<Alloc<'a>>,
    table: &'static str,
    make: impl FnOnce(u64) -> Result<R, blaze_format::Unfit>,
) -> Result<RecordBytes<'a>, BuildError> {
    let at = out.next::<R>();
    let root = make(at).map_err(|unfit| match unfit {
        blaze_format::Unfit::Far { .. } | blaze_format::Unfit::Long { .. } => BuildError::TooLarge { table },
        blaze_format::Unfit::Forward { .. } => BuildError::Disagrees { table, what: "column follows its root" },
    })?;
    let written = out.push(&root);
    debug_assert_eq!(written, at);
    Ok(out.finish(at))
}

/// A string table while it is built: each pushed text is appended whole, so the table is UTF-8
/// and every [`Text`] of it is on character boundaries.
///
/// A builder pushes each name into a staging table as it is given, and at its end into the
/// record's table in the record's own order ([`Strings::moved`]): two builders given the same
/// rows in another order write equal bytes (rule 25).
pub(crate) struct Strings<'a> {
    text: ScratchString<'a>,
}

impl<'a> Strings<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Strings<'a> {
        Strings { text: scratch_string(alloc) }
    }

    /// Appends `text`, refused when the table would pass `u32::MAX` bytes.
    pub(crate) fn push(&mut self, text: &str, table: &'static str) -> Result<Text, BuildError> {
        let at = count(self.text.0.len(), table)?;
        let len = count(text.len(), table)?;
        at.checked_add(len).ok_or(BuildError::TooLarge { table })?;
        with alloc = self.text.1 {
            self.text.0.push_str(text);
        }
        Ok(Text { at, len })
    }

    /// The text `text` names, a [`Text`] this table gave.
    pub(crate) fn of(&self, text: Text) -> Option<&str> {
        text_in(self.text.0.as_str(), text)
    }

    /// Appends the text `text` names in `staging` to this table.
    pub(crate) fn moved(
        &mut self,
        staging: &Strings<'_>,
        text: Text,
        table: &'static str,
    ) -> Result<Text, BuildError> {
        let name = staging.of(text).ok_or(BuildError::BadIndex { table, index: text.at })?;
        self.push(name, table)
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        self.text.0.as_bytes()
    }
}

/// The text `text` names in `strings`, a string table read from a buffer, or `None` when it
/// runs past the table or cuts a character.
pub(crate) fn text_in(strings: &str, text: Text) -> Option<&str> {
    let start = usize::try_from(text.at).ok()?;
    let end = start.checked_add(usize::try_from(text.len).ok()?)?;
    strings.get(start..end)
}

/// The text `text` names in `strings`, which the view's `read` checked with [`check_text`].
pub(crate) fn text_of(strings: &str, text: Text) -> &str {
    text_in(strings, text).expect("every name of a record is checked when its view is read")
}

/// [`text_in`], refused as a [`FormatError`] naming the row it is in.
pub(crate) fn check_text<T: Record>(
    strings: &str,
    text: Text,
    row: &T,
    buffer: &[u8],
) -> Result<(), FormatError> {
    match text_in(strings, text) {
        Some(_) => Ok(()),
        None => Err(FormatError::Invalid {
            at: at_of_record(row, buffer),
            what: "a name past its record's string table or inside a character",
        }),
    }
}

/// Whether `rows` are in strictly increasing order of `key`: what a view that probes them by
/// binary search checks once when it is read.
pub(crate) fn check_increasing<T: Record, K: Ord>(
    rows: &[T],
    buffer: &[u8],
    what: &'static str,
    key: impl Fn(&T) -> K,
) -> Result<(), FormatError> {
    match rows.windows(2).find(|pair| key(&pair[0]) >= key(&pair[1])) {
        None => Ok(()),
        Some(pair) => Err(FormatError::Invalid { at: at_of_record(&pair[1], buffer), what }),
    }
}

/// `index` as an option: [`NONE`] is none.
pub(crate) fn index_of(index: u32) -> Option<crate::ItemIndex> {
    match index {
        NONE => None,
        index => Some(crate::ItemIndex(index)),
    }
}

/// An optional index as a row holds it.
pub(crate) fn index_word(index: Option<crate::ItemIndex>) -> u32 {
    index.map_or(NONE, |index| index.0)
}

/// A key that may be absent, as a row holds it: all zeros is none. No item key is zero: its
/// first 8 bytes are its crate's key's, a BLAKE3 hash.
pub(crate) fn key_word(key: Option<blaze_id::ItemKey>) -> blaze_id::ContentId {
    key.map_or(blaze_id::ContentId([0; 32]), |key| key.0)
}

/// What [`key_word`] wrote.
pub(crate) fn key_of_word(word: blaze_id::ContentId) -> Option<blaze_id::ItemKey> {
    match word.0 == [0; 32] {
        true => None,
        false => Some(blaze_id::ItemKey(word)),
    }
}
