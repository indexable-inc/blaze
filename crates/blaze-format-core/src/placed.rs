//! Where a column of records was written, for the [`Slice`] of a record written after it.
#![blaze::sans_io]

use crate::{Offset, Record, Slice, Unfit, WriteBuffer, Writer, WriterIn};

/// A streamed column has no trusted size to reserve up front. Until the
/// iterator completes, discard its whole prefix on failure or unwind.
struct PendingColumn<'a, P: WriterIn> {
    out: &'a mut Writer<P>,
    rollback: Option<usize>,
}

impl<P: WriterIn> Drop for PendingColumn<'_, P> {
    fn drop(&mut self) {
        if let Some(len) = self.rollback {
            self.out.bytes.resize(len, 0);
        }
    }
}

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

    /// Writes at most `len` records without allocating from the claimed count. The returned
    /// column describes the actual values written, or has `at == u64::MAX` if
    /// placement failed and the column was discarded. Tests check the caller's count.
    pub fn push_each<T: Record, P: WriterIn>(
        out: &mut Writer<P>,
        len: usize,
        mut values: impl Iterator<Item = T>,
    ) -> Placed {
        let mut pending = PendingColumn { rollback: Some(out.bytes.len()), out };
        let mut column = Placed::EMPTY;
        for value in values.by_ref().take(len) {
            let at = pending.out.push_slice(core::slice::from_ref(&value));
            if at == u64::MAX {
                // Preserve the invalid offset rather than publishing a shorter column.
                return Placed { at, len };
            }
            if column.len == 0 {
                column.at = at;
            }
            column.len += 1;
        }
        #[cfg(test)]
        {
            assert_eq!(column.len, len, "too few values for column");
            assert!(values.next().is_none(), "too many values for column");
        }
        drop(values);
        pending.rollback = None;
        column
    }

    /// The slice of this column for a field that is written at `field_at`, after it: an `i32`
    /// offset, which reaches across any buffer under 2 GiB. Use [`Placed::slice_as`] for a
    /// narrow slice or to recover the cause of an unrepresentable offset.
    pub fn slice<T>(self, field_at: u64) -> Slice<T> {
        match self.len {
            0 => Slice::EMPTY,
            len => Slice::between(field_at, self.at, len),
        }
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
