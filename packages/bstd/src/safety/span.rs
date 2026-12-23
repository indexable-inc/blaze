//! Source positions and item-relative byte ranges for incremental caches.
#![forbid(unsafe_code)]

/// An absolute byte position in a source file. For filesystem I/O use [`crate::fs::FileOffset`].
///
/// Deliberately omits `Hash` so incremental cache keys cannot accidentally depend on
/// an item's position in the file. Hash a [`RelSpan`] relative to the item instead.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct FileOffset(u32);

impl FileOffset {
    #[blaze::pure]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    #[blaze::pure]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[blaze::pure]
    pub const fn checked_add(self, delta: u32) -> Option<Self> {
        match self.0.checked_add(delta) {
            Some(raw) => Some(Self(raw)),
            None => None,
        }
    }

    /// Byte distance from `base`, if this position is at or after it.
    #[blaze::pure]
    pub const fn checked_sub(self, base: Self) -> Option<u32> {
        self.0.checked_sub(base.0)
    }
}

/// A half-open byte range relative to the start of an item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RelSpan {
    start: u32,
    len: u32,
}

impl RelSpan {
    /// Stores the two components. [`Self::end`] checks that their sum fits.
    #[blaze::pure]
    pub const fn new(start: u32, len: u32) -> Self {
        Self { start, len }
    }

    /// Convert absolute endpoints, requiring `base <= start <= end`.
    #[blaze::pure]
    pub fn from_relative(base: FileOffset, start: FileOffset, end: FileOffset) -> Option<Self> {
        Some(Self::new(start.checked_sub(base)?, end.checked_sub(start)?))
    }

    #[blaze::pure]
    pub const fn start(self) -> u32 {
        self.start
    }

    #[blaze::pure]
    pub const fn len(self) -> u32 {
        self.len
    }

    #[blaze::pure]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }

    #[blaze::pure]
    pub const fn end(self) -> Option<u32> {
        self.start.checked_add(self.len)
    }

    /// Recover the absolute start and exclusive end at the given item position.
    #[blaze::pure]
    pub fn to_absolute(self, base: FileOffset) -> Option<(FileOffset, FileOffset)> {
        let start = base.checked_add(self.start)?;
        Some((start, start.checked_add(self.len)?))
    }
}

#[cfg(test)]
mod tests {
    use super::{FileOffset, RelSpan};

    #[test]
    fn moving_an_item_preserves_relative_spans() {
        let base = FileOffset::new(100);
        let start = FileOffset::new(103);
        let end = FileOffset::new(108);
        let span = RelSpan::from_relative(base, start, end).expect("ordered endpoints");
        assert_eq!(base.raw(), 100);
        assert_eq!(span.start(), 3);
        assert_eq!(span.len(), 5);
        assert_eq!(span.end(), Some(8));
        assert!(!span.is_empty());
        assert_eq!(span.to_absolute(base), Some((start, end)));
        let moved = FileOffset::new(200);
        let (lo, hi) = span.to_absolute(moved).expect("representable endpoints");
        assert_eq!((lo.raw(), hi.raw()), (203, 208));
        assert_eq!(RelSpan::from_relative(moved, lo, hi), Some(span));
        assert_eq!(RelSpan::from_relative(start, base, end), None);
        assert_eq!(RelSpan::from_relative(base, end, start), None);
    }

    #[test]
    fn span_endpoints_never_wrap() {
        let zero = FileOffset::new(0);
        let last = FileOffset::new(u32::MAX);
        let empty = RelSpan::from_relative(zero, last, last).expect("empty at limit");
        assert!(empty.is_empty());
        assert_eq!(empty.end(), Some(u32::MAX));
        assert_eq!(empty.to_absolute(zero), Some((last, last)));
        assert_eq!(empty.to_absolute(FileOffset::new(1)), None);
        assert_eq!(RelSpan::new(0, 1).to_absolute(last), None);
        let overflow = RelSpan::new(u32::MAX, 1);
        assert_eq!(overflow.end(), None);
        assert_eq!(overflow.to_absolute(zero), None);
    }
}
