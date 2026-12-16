//! Where a column of records was written, for the [`Slice`] of a record written after it.
#![blaze::sans_io]

use core::mem::{align_of, size_of};

use crate::{Offset, Record, Slice, Unfit, WriteBuffer, Writer, WriterIn};

/// Where a column was written: nowhere when it is empty.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Placed {
    pub at: u64,
    pub len: usize,
}

impl Placed {
    pub const EMPTY: Placed = Placed { at: 0, len: 0 };

    /// Writes `values` as a column; an empty one writes nothing.
    pub fn push<T: Record, P: WriterIn>(out: &mut Writer<P>, values: &[T]) -> Placed {
        match values.is_empty() {
            true => Placed::EMPTY,
            false => Placed { at: out.push_slice(values), len: values.len() },
        }
    }

    /// Pushes the `len` values of `values` straight into `out`, one after another: a record's
    /// size is a multiple of its alignment, so none needs padding after the first.
    /// Panics if the byte length overflows or the iterator does not yield exactly `len` values.
    pub fn push_each<T: Record, P: WriterIn>(
        out: &mut Writer<P>,
        len: usize,
        mut values: impl Iterator<Item = T>,
    ) -> Placed {
        if len == 0 {
            assert!(values.next().is_none(), "nonempty iterator for an empty column");
            return Placed::EMPTY;
        }
        let bytes = len.checked_mul(size_of::<T>()).expect("column byte length overflow");
        out.bytes.reserve(bytes.checked_add(align_of::<T>()).expect("column capacity overflow"));
        let at = out.next::<T>();
        for _ in 0..len {
            let value = values.next().expect("too few values for column");
            out.push_slice(core::slice::from_ref(&value));
        }
        assert!(values.next().is_none(), "too many values for column");
        debug_assert_eq!(out.bytes.len() as u64, at + bytes as u64);
        Placed { at, len }
    }

    /// The slice of this column for a field that is written at `field_at`, after it: an `i32`
    /// offset, which reaches across any buffer under 2 GiB. Panics past that, or when the field
    /// is not after the column; a narrow slice is made by [`Placed::slice_as`].
    pub fn slice<T>(self, field_at: u64) -> Slice<T> {
        self.slice_as(field_at).unwrap_or_else(|unfit| panic!("{unfit}"))
    }

    /// [`Placed::slice`] with an offset of `O`, refused when the column is too far back or too
    /// long for it.
    pub fn slice_as<T, O: Offset>(self, field_at: u64) -> Result<Slice<T, O>, Unfit> {
        match self.len {
            0 => Ok(Slice::EMPTY),
            len => Slice::between_as(field_at, self.at, len),
        }
    }
}
