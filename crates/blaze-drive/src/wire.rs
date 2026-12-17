//! The byte form of the drive's own records: little-endian fixed-width fields, lengths before
//! lists, written once and read in place. Deterministic: no field holds the machine, a time or a
//! map's order (rule 25). Shape names and cell keys are sorted. Other lists retain task order.

use core::fmt;

use blaze_id::ContentId;

use crate::condition::Var;
use crate::key::{Key, Kind, Name};

/// Why bytes are not a record of the drive's.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct WireError {
    /// Which record form was being read (for example, `"drive record"`).
    pub what: &'static str,
    /// The byte where it stopped.
    pub at: u32,
    pub why: WireWhy,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WireWhy {
    /// Fewer bytes than the field needs.
    Short,
    /// A record identifier disagrees with its contents (magic or file path identity).
    Magic,
    /// A byte that is no task kind.
    Kind(u8),
    /// A tag byte this form does not have.
    Tag(u8),
    /// Neither a split variable nor the absent-variable sentinel.
    Split(u32),
    /// A count larger than the bytes left could hold.
    Count(u32),
    /// Bytes after the record's end.
    Trailing,
    /// A key list is not strictly increasing, or a range ends before its start.
    Unsorted,
    /// Text that is not UTF-8.
    Utf8,
    /// A padding byte that is not zero.
    Pad,
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a stored {} is not one at byte {}: {:?} (rule 3: refused, not read past)", self.what, self.at, self.why)
    }
}

impl core::error::Error for WireError {}

/// Writes directly into the caller's output, tracking the offset for payload alignment.
pub(crate) struct Writer<F> {
    append: F,
    at: usize,
    pub(crate) error: Option<crate::record::EncodeError>,
}

impl<F: FnMut(&[u8])> Writer<F> {
    pub(crate) fn new(magic: &[u8; 4], append: F) -> Self {
        let mut w = Writer { append, at: 0, error: None };
        w.raw(magic);
        w
    }

    pub(crate) fn u8(&mut self, value: u8) {
        self.raw(&[value]);
    }

    pub(crate) fn u16(&mut self, value: u16) {
        self.raw(&value.to_le_bytes());
    }

    pub(crate) fn u32(&mut self, value: u32) {
        self.raw(&value.to_le_bytes());
    }

    /// See the public record writers' BDR4 size precondition.
    pub(crate) fn count(&mut self, len: usize) {
        match u32::try_from(len) {
            Ok(n) => self.u32(n),
            Err(_) => {
                self.error.get_or_insert(crate::record::EncodeError::Count(len));
            }
        }
    }

    pub(crate) fn id(&mut self, id: &ContentId) {
        self.raw(&id.0);
    }

    pub(crate) fn key(&mut self, key: Key) {
        self.id(&key.0);
    }

    pub(crate) fn name(&mut self, name: Name) {
        self.u8(name.kind.wire_byte());
        self.id(&name.subject);
    }

    pub(crate) fn bytes(&mut self, bytes: &[u8]) {
        self.count(bytes.len());
        self.raw(bytes);
    }

    /// Bytes whose length was written before them.
    pub(crate) fn raw(&mut self, bytes: &[u8]) {
        if self.error.is_some() {
            return;
        }
        match self.at.checked_add(bytes.len()) {
            Some(end) => {
                (self.append)(bytes);
                self.at = end;
            }
            None => self.error = Some(crate::record::EncodeError::Size),
        }
    }

    /// Zero bytes up to the next multiple of `align` from the record's start: a payload that is a
    /// blaze-format buffer starts aligned in a store buffer aligned the same.
    pub(crate) fn pad_to(&mut self, align: usize) {
        if align == 0 {
            self.error.get_or_insert(crate::record::EncodeError::Alignment);
            return;
        }
        while self.error.is_none() && self.at % align != 0 {
            self.u8(0);
        }
    }

    /// A split variable or none: `u32::MAX` for none.
    pub(crate) fn split(&mut self, split: Option<Var>) {
        self.u32(split.map_or(u32::MAX, u32::from));
    }
}

/// A record being read in place.
pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    what: &'static str,
}

impl<'a> Reader<'a> {
    pub(crate) fn new(bytes: &'a [u8], magic: &[u8; 4], what: &'static str) -> Result<Reader<'a>, WireError> {
        let mut reader = Reader { bytes, at: 0, what };
        match reader.take(4)? == magic {
            true => Ok(reader),
            false => Err(reader.error(WireWhy::Magic)),
        }
    }

    /// A reader of bytes with no magic: a list's entries, already checked by their record.
    pub(crate) fn raw(bytes: &'a [u8], what: &'static str) -> Reader<'a> {
        Reader { bytes, at: 0, what }
    }

    /// The byte it will read next.
    pub(crate) fn position(&self) -> usize {
        self.at
    }

    pub(crate) fn error(&self, why: WireWhy) -> WireError {
        WireError { what: self.what, at: u32::try_from(self.at).unwrap_or(u32::MAX), why }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        let end = self.at.checked_add(n).ok_or(self.error(WireWhy::Short))?;
        let taken = self.bytes.get(self.at..end).ok_or(self.error(WireWhy::Short))?;
        self.at = end;
        Ok(taken)
    }

    pub(crate) fn array<const N: usize>(&mut self) -> Result<[u8; N], WireError> {
        let mut bytes = [0; N];
        bytes.copy_from_slice(self.take(N)?);
        Ok(bytes)
    }

    pub(crate) fn u8(&mut self) -> Result<u8, WireError> {
        Ok(u8::from_le_bytes(self.array()?))
    }

    pub(crate) fn u16(&mut self) -> Result<u16, WireError> {
        Ok(u16::from_le_bytes(self.array()?))
    }

    pub(crate) fn u32(&mut self) -> Result<u32, WireError> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    /// A count of a list whose entries are at least `least` bytes each: refused when the bytes
    /// left cannot hold it, so a corrupt count never sizes an allocation.
    pub(crate) fn count(&mut self, least: usize) -> Result<usize, WireError> {
        let n = self.u32()?;
        let left = self.bytes.len().checked_sub(self.at).ok_or(self.error(WireWhy::Short))?;
        let Ok(count) = usize::try_from(n) else { return Err(self.error(WireWhy::Count(n))) };
        if count > left / least.max(1) {
            return Err(self.error(WireWhy::Count(n)));
        }
        Ok(count)
    }

    pub(crate) fn id(&mut self) -> Result<ContentId, WireError> {
        Ok(ContentId(self.array()?))
    }

    pub(crate) fn name(&mut self) -> Result<Name, WireError> {
        let byte = self.u8()?;
        let kind = Kind::from_wire_byte(byte).ok_or(self.error(WireWhy::Kind(byte)))?;
        Ok(Name { kind, subject: self.id()? })
    }

    pub(crate) fn bytes(&mut self) -> Result<&'a [u8], WireError> {
        let n = self.count(1)?;
        self.take(n)
    }

    /// `n` bytes whose length was read before them.
    pub(crate) fn take_bytes(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        self.take(n)
    }

    /// The zero bytes [`Writer::pad_to`] wrote; a nonzero one is refused (one encoding).
    pub(crate) fn pad_to(&mut self, align: usize) -> Result<(), WireError> {
        if align == 0 {
            return Err(self.error(WireWhy::Pad));
        }
        while self.at % align != 0 {
            if self.u8()? != 0 {
                return Err(self.error(WireWhy::Pad));
            }
        }
        Ok(())
    }

    pub(crate) fn split(&mut self) -> Result<Option<Var>, WireError> {
        match self.array::<4>()? {
            [0xff, 0xff, 0xff, 0xff] => Ok(None),
            [lo, hi, 0, 0] => Ok(Some(Var::from_le_bytes([lo, hi]))),
            bytes => Err(self.error(WireWhy::Split(u32::from_le_bytes(bytes)))),
        }
    }

    pub(crate) fn done(&self) -> Result<(), WireError> {
        match self.at == self.bytes.len() {
            true => Ok(()),
            false => Err(self.error(WireWhy::Trailing)),
        }
    }
}

/// Bytes of a name on the wire.
pub(crate) const NAME_BYTES: usize = 33;

#[cfg(test)]
#[test]
fn split_distinguishes_variables_absence_and_invalid_words() {
    let read = |word: u32| Reader::raw(&word.to_le_bytes(), "split").split();
    assert_eq!(read(0), Ok(Some(0)));
    assert_eq!(read(u32::from(Var::MAX)), Ok(Some(Var::MAX)));
    assert_eq!(read(u32::MAX), Ok(None));
    for word in [u32::from(Var::MAX) + 1, u32::MAX - 1] {
        assert_eq!(read(word), Err(WireError { what: "split", at: 4, why: WireWhy::Split(word) }));
    }
}
