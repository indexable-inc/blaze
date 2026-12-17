//! Packed handles for rows indexed by variant tag.

use core::{fmt, mem::size_of};

/// Maximum row index representable inside an [`ArchetypeHandle`] (`(1 << 24) - 1 = 16,777,215`).
pub const MAX_ROWS_PER_VARIANT: u32 = (1 << 24) - 1;

/// Maximum number of variants addressable by an [`ArchetypeHandle`] (all 256 byte values).
pub const MAX_VARIANTS: usize = 256;

/// Compact 4-byte handle addressing one element in an archetypal store.
///
/// Bit layout:
/// - Bits `31..24`: `tag: u8` (variant / archetype discriminant, up to 256 variants).
/// - Bits `23..0`: `row: u24` (dense row index within that variant's column, `0..=16_777_215`).
///
/// Ordering handles by `Ord` groups them by `tag` first and then ascending `row`, matching
/// cache-friendly archetype-by-archetype sweeps.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArchetypeHandle(u32);

const _: () = assert!(size_of::<ArchetypeHandle>() == 4);

impl ArchetypeHandle {
    /// Packs `(tag, row)` into a 4-byte handle, returning `None` if `row > MAX_ROWS_PER_VARIANT`.
    #[inline]
    pub const fn new(tag: u8, row: u32) -> Option<Self> {
        if row > MAX_ROWS_PER_VARIANT {
            return None;
        }
        Some(Self((crate::blaze_int::Cast::<u8, u32>::widen(tag) << 24) | row))
    }

    /// Returns the 8-bit variant discriminant.
    #[inline]
    pub const fn tag(self) -> u8 {
        let [tag, ..] = self.0.to_be_bytes();
        tag
    }

    /// Returns the 24-bit dense row index within the variant's column.
    #[inline]
    pub const fn row(self) -> u32 {
        self.0 & MAX_ROWS_PER_VARIANT
    }

    /// Returns the raw packed `u32` representation.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Reconstructs a handle from its raw packed `u32` representation.
    #[inline]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

impl fmt::Debug for ArchetypeHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ArchetypeHandle")
            .field("tag", &self.tag())
            .field("row", &self.row())
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use super::*;

    #[test]
    fn archetype_handle_size_round_trip_and_overflow() {
        assert_eq!(size_of::<ArchetypeHandle>(), 4);
        assert_eq!(MAX_ROWS_PER_VARIANT, (1 << 24) - 1);

        // Min and max valid bounds across tags.
        for &tag in &[0u8, 1, 127, 255] {
            for &row in &[0u32, 1, 42, MAX_ROWS_PER_VARIANT] {
                let h = ArchetypeHandle::new(tag, row).expect("in-range handle");
                assert_eq!(h.tag(), tag);
                assert_eq!(h.row(), row);
                assert_eq!(ArchetypeHandle::from_raw(h.raw()), h);
            }
            // Refuses any row past 2^24 - 1.
            assert_eq!(ArchetypeHandle::new(tag, MAX_ROWS_PER_VARIANT + 1), None);
            assert_eq!(ArchetypeHandle::new(tag, u32::MAX), None);
        }
    }
}
