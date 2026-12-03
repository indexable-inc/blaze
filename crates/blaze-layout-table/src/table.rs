//! Layout-polymorphic table container ([`PolyTable<'a, L>`]) over an explicit [`Alloc<'a>`].

use core::{fmt, marker::PhantomData};

use blaze_own::{AVec, Alloc};

use crate::layout::{LayoutKind, PhysicalLayout, TableSchema};

/// Error returned by [`PolyTable::push_zeroed`] when the table has reached its capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TableFull {
    pub capacity: usize,
}

impl fmt::Display for TableFull {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PolyTable is full (capacity = {})", self.capacity)
    }
}

impl core::error::Error for TableFull {}

/// Fixed-capacity table storing records of [`TableSchema`] in physical memory layout `L`.
///
/// Backed by a single zero-`unsafe` [`AVec<'a, u8>`] allocated from an explicit [`Alloc<'a>`].
/// Algorithms written generically over `L: PhysicalLayout` execute identically on [`crate::Aos`],
/// [`crate::Soa`], [`crate::AoSoA`], and [`crate::Swizzled2D`].
pub struct PolyTable<'a, L: PhysicalLayout> {
    schema: TableSchema,
    len: usize,
    cap: usize,
    buf: AVec<'a, u8>,
    _layout: PhantomData<L>,
}

impl<'a, L: PhysicalLayout> PolyTable<'a, L> {
    /// Allocates a zero-initialized backing buffer for `cap` rows of `schema` in layout `L`.
    pub fn with_capacity_in(schema: TableSchema, cap: usize, alloc: Alloc<'a>) -> Self {
        let total = L::total_bytes(&schema, cap);
        let buf = AVec::from_elem_in(0u8, total, alloc);
        Self { schema, len: 0, cap, buf, _layout: PhantomData }
    }

    /// Returns the table's schema.
    #[inline]
    pub const fn schema(&self) -> TableSchema {
        self.schema
    }

    /// Number of live rows currently stored in the table.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when the table contains zero live rows.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Fixed maximum number of rows this table can hold.
    #[inline]
    pub const fn capacity(&self) -> usize {
        self.cap
    }

    /// Runtime tag of this table's physical layout `L`.
    #[inline]
    pub const fn layout_kind(&self) -> LayoutKind {
        L::KIND
    }

    /// Total backing buffer size in bytes.
    #[inline]
    pub fn backing_bytes(&self) -> usize {
        self.buf.len()
    }

    /// Byte offset of `(row, field)` for a live row `row < self.len()`.
    #[inline]
    pub fn byte_offset(&self, row: usize, field: usize) -> Option<usize> {
        if row >= self.len {
            return None;
        }
        L::byte_offset(&self.schema, self.cap, row, field)
    }

    /// Resets the live row count to zero without deallocating backing memory.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Appends one zero-initialized row and returns its logical row index.
    pub fn push_zeroed(&mut self) -> Result<usize, TableFull> {
        if self.len >= self.cap {
            return Err(TableFull { capacity: self.cap });
        }
        let row = self.len;
        for field in 0..self.schema.field_count() {
            if let Some(desc) = self.schema.field(field)
                && let Some(off) = L::byte_offset(&self.schema, self.cap, row, field)
                && let Some(end) = off.checked_add(usize::from(desc.size))
                && let Some(slot) = self.buf.get_mut(off..end)
            {
                slot.fill(0);
            }
        }
        self.len += 1;
        Ok(row)
    }

    /// Reads the raw bytes of `(row, field)`, or `None` if out of bounds.
    #[inline]
    pub fn read_bytes(&self, row: usize, field: usize) -> Option<&[u8]> {
        if row >= self.len {
            return None;
        }
        let desc = self.schema.field(field)?;
        let off = L::byte_offset(&self.schema, self.cap, row, field)?;
        let end = off.checked_add(usize::from(desc.size))?;
        self.buf.get(off..end)
    }

    /// Overwrites the raw bytes of `(row, field)`. Returns `false` if out of bounds or if
    /// `src.len()` does not match the field's declared byte size.
    #[inline]
    pub fn write_bytes(&mut self, row: usize, field: usize, src: &[u8]) -> bool {
        if row >= self.len {
            return false;
        }
        let Some(desc) = self.schema.field(field) else {
            return false;
        };
        let size = usize::from(desc.size);
        if src.len() != size {
            return false;
        }
        let Some(off) = L::byte_offset(&self.schema, self.cap, row, field) else {
            return false;
        };
        let Some(end) = off.checked_add(size) else {
            return false;
        };
        let Some(dst) = self.buf.get_mut(off..end) else {
            return false;
        };
        dst.copy_from_slice(src);
        true
    }

    /// Reads a little-endian `f32` from a 4-byte field at `(row, field)`.
    #[inline]
    pub fn read_f32(&self, row: usize, field: usize) -> Option<f32> {
        let bytes = self.read_bytes(row, field)?;
        let arr: [u8; 4] = bytes.try_into().ok()?;
        Some(f32::from_le_bytes(arr))
    }

    /// Writes a little-endian `f32` into a 4-byte field at `(row, field)`.
    #[inline]
    pub fn write_f32(&mut self, row: usize, field: usize, val: f32) -> bool {
        self.write_bytes(row, field, &val.to_le_bytes())
    }

    /// Reads a little-endian `u32` from a 4-byte field at `(row, field)`.
    #[inline]
    pub fn read_u32(&self, row: usize, field: usize) -> Option<u32> {
        let bytes = self.read_bytes(row, field)?;
        let arr: [u8; 4] = bytes.try_into().ok()?;
        Some(u32::from_le_bytes(arr))
    }

    /// Writes a little-endian `u32` into a 4-byte field at `(row, field)`.
    #[inline]
    pub fn write_u32(&mut self, row: usize, field: usize, val: u32) -> bool {
        self.write_bytes(row, field, &val.to_le_bytes())
    }

    /// Losslessly migrates every live row and field into a new table with physical layout `L2`
    /// in `O(len * field_count)` time.
    pub fn convert_layout<L2: PhysicalLayout>(&self, alloc: Alloc<'a>) -> PolyTable<'a, L2> {
        let mut dst = PolyTable::<L2>::with_capacity_in(self.schema, self.cap, alloc);
        dst.len = self.len;
        let fields = self.schema.field_count();
        for row in 0..self.len {
            for field in 0..fields {
                if let Some(bytes) = self.read_bytes(row, field) {
                    let ok = dst.write_bytes(row, field, bytes);
                    debug_assert!(ok, "convert_layout destination field write must succeed");
                }
            }
        }
        dst
    }
}

impl<L: PhysicalLayout> fmt::Debug for PolyTable<'_, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PolyTable")
            .field("layout", &L::KIND)
            .field("len", &self.len)
            .field("cap", &self.cap)
            .field("backing_bytes", &self.buf.len())
            .finish()
    }
}
