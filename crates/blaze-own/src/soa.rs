//! A struct-of-arrays vector, as Zig's `MultiArrayList`: one packed column per field, all in one
//! allocation, so a loop over one field reads only that field's bytes.
//!
//! [`Soa<C, A>`] is the vector over a tuple `C` of up to [`MOST_FIELDS`] field types; the
//! [`soa!`] macro names it: a row struct, the vector, a row of references and one slice
//! accessor per field, every one of them safe code over [`Soa`]. All the unsafe code is here,
//! once, for every row type.
//!
//! ```ignore
//! soa! {
//!     pub struct Span, Spans, SpanRef {
//!         pub start: u32 => starts / starts_mut,
//!         pub len: u16 => lens / lens_mut,
//!         pub file: FileId => files / files_mut,
//!     }
//! }
//! let mut spans = Spans::new_in(&frame);
//! spans.push(Span { start: 3, len: 4, file });
//! let total: u32 = spans.starts().iter().sum();
//! ```
//!
//! # Layout
//!
//! For capacity `n` the block is `n * row_size` bytes, aligned to the most aligned field:
//! the columns one after another, ordered by alignment from most to least (ties in declaration
//! order), so each column starts aligned with no padding anywhere (every size is a multiple of
//! its alignment, and alignments are powers of two). A column's start is its prefix (the sizes
//! of the fields before it in that order) times `n`; the starts are kept, recomputed only when
//! the block moves. Fields sized 0 take no bytes; a row of only such fields never allocates.
//!
//! Growth doubles: a new block, each column copied to its new start, the old block freed, so
//! growing moves every column.
//!
//! # Relation to `blaze_mem::column` and `AppendVec`
//!
//! Different concepts, not duplicates: blaze-mem's `Column` is one field, appended to
//! concurrently in a reserved region that never moves, read lock-free while written, and
//! `AppendVec` one writer with lock-free readers; this vector has one owner, moves when it
//! grows, holds many fields, and lives in any allocator. A blaze-mem column of rows that wants
//! several fields is several columns indexed alike.
//!
//! Not here yet: `extend`, `drain`.

pub use core::alloc::Allocator;
use core::{
    alloc::Layout,
    any::type_name,
    fmt,
    iter::FusedIterator,
    marker::PhantomData,
    mem::{DropGuard, align_of, size_of},
    ptr::{self, NonNull},
    slice,
};

#[cfg(test)]
use crate::plant::{self, Plant};
use crate::{
    error::{AllocFailure, fail},
    vec::{Refused, Vec, out_of_bounds},
};

/// The most fields a row may have.
pub const MOST_FIELDS: usize = 12;

/// A field's size and alignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    pub size: usize,
    pub align: usize,
}

impl Field {
    pub const fn of<T>() -> Field {
        Field { size: size_of::<T>(), align: align_of::<T>() }
    }
}

/// Each field's prefix: the sizes of the fields laid out before it (more aligned, or as aligned
/// and declared earlier).
const fn prefix_of(fields: &[Field]) -> [usize; MOST_FIELDS] {
    assert!(fields.len() <= MOST_FIELDS, "a struct-of-arrays row has at most MOST_FIELDS fields");
    let mut prefix = [0; MOST_FIELDS];
    let mut i = 0;
    while i < fields.len() {
        let mut sum = 0;
        let mut j = 0;
        while j < fields.len() {
            let more = fields[j].align > fields[i].align;
            let same_earlier = fields[j].align == fields[i].align && j < i;
            if more || same_earlier {
                sum += fields[j].size;
            }
            j += 1;
        }
        prefix[i] = sum;
        i += 1;
    }
    prefix
}

const fn row_size(fields: &[Field]) -> usize {
    let mut sum = 0;
    let mut i = 0;
    while i < fields.len() {
        sum += fields[i].size;
        i += 1;
    }
    sum
}

const fn row_align(fields: &[Field]) -> usize {
    let mut most = 1;
    let mut i = 0;
    while i < fields.len() {
        if fields[i].align > most {
            most = fields[i].align;
        }
        i += 1;
    }
    most
}

const fn most_size(fields: &[Field]) -> usize {
    let mut most = 0;
    let mut i = 0;
    while i < fields.len() {
        if fields[i].size > most {
            most = fields[i].size;
        }
        i += 1;
    }
    most
}

/// The index of field `name` in `names`, for [`soa!`]'s accessors; a name not there fails the
/// build.
#[doc(hidden)]
pub const fn index_of(names: &[&str], name: &str) -> usize {
    let mut i = 0;
    while i < names.len() {
        let (a, b) = (names[i].as_bytes(), name.as_bytes());
        if a.len() == b.len() {
            let mut k = 0;
            while k < a.len() && a[k] == b[k] {
                k += 1;
            }
            if k == a.len() {
                return i;
            }
        }
        i += 1;
    }
    panic!("no field or variant of that name");
}

/// Where each column starts, in declaration order.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Cols {
    starts: [*mut u8; MOST_FIELDS],
}

impl Cols {
    /// Row `row` of column `field`, as a `T`.
    ///
    /// # Safety
    ///
    /// `field` names a column of `T` with a non-null, aligned start. `row` may
    /// equal capacity only to form an end pointer. At zero capacity the aligned
    /// sentinel permits a zero offset and an empty slice.
    #[inline]
    unsafe fn at<T>(self, field: usize, row: usize) -> *mut T {
        let Some(&start) = self.starts.get(field) else {
            out_of_bounds("Cols::at", field, MOST_FIELDS);
        };
        // SAFETY: a nonzero byte offset stays within the slab or one past it.
        // Zero offsets, including every ZST offset, need no allocation.
        unsafe { start.cast::<T>().add(row) }
    }
}

mod sealed {
    pub trait Sealed {}
}

/// A tuple of field types a [`Soa`] can hold: implemented here for tuples of 1 to
/// [`MOST_FIELDS`] types, and nowhere else (it is sealed), so the layout constants and the
/// unsafe methods are this crate's alone.
pub trait Columns: Sized + sealed::Sealed {
    #[doc(hidden)]
    const FIELDS: &'static [Field];
    #[doc(hidden)]
    const PREFIX: [usize; MOST_FIELDS] = prefix_of(Self::FIELDS);
    #[doc(hidden)]
    const ROW_SIZE: usize = row_size(Self::FIELDS);
    #[doc(hidden)]
    const ALIGN: usize = row_align(Self::FIELDS);
    #[doc(hidden)]
    const MOST_SIZE: usize = most_size(Self::FIELDS);

    /// A row by reference: a tuple of references, one per column.
    type Ref<'a>
    where
        Self: 'a;
    /// A row by mutable reference.
    type Mut<'a>
    where
        Self: 'a;
    /// Every column by shared slice: a tuple of `&'a [T_i]`, one per column.
    type Slices<'a>
    where
        Self: 'a;
    /// Every column by disjoint mutable slice: a tuple of `&'a mut [T_i]`, one per column.
    type SlicesMut<'a>
    where
        Self: 'a;

    /// # Safety
    ///
    /// Row `row` of every column is in the block and empty.
    #[doc(hidden)]
    unsafe fn write(self, cols: Cols, row: usize);

    /// Fills rows `from..to` of every column with copies of `self`'s fields, one contiguous
    /// column at a time.
    ///
    /// # Safety
    ///
    /// `from <= to`, and rows `from..to` of every column are in the block and empty.
    #[doc(hidden)]
    unsafe fn fill(self, cols: Cols, from: usize, to: usize)
    where
        Self: Copy;

    /// # Safety
    ///
    /// Row `row` of every column holds a value, which the caller then treats as moved out.
    #[doc(hidden)]
    unsafe fn read(cols: Cols, row: usize) -> Self;

    /// # Safety
    ///
    /// Row `row` holds values, not written for `'a`.
    #[doc(hidden)]
    unsafe fn get<'a>(cols: Cols, row: usize) -> Self::Ref<'a>
    where
        Self: 'a;

    /// # Safety
    ///
    /// Row `row` holds values, not otherwise read or written for `'a`.
    #[doc(hidden)]
    unsafe fn get_mut<'a>(cols: Cols, row: usize) -> Self::Mut<'a>
    where
        Self: 'a;

    /// # Safety
    ///
    /// Rows `0..len` of every column hold values, not written for `'a`.
    #[doc(hidden)]
    unsafe fn slices<'a>(cols: Cols, len: usize) -> Self::Slices<'a>
    where
        Self: 'a;

    /// # Safety
    ///
    /// Rows `0..len` of every column hold values, not otherwise read or written for `'a`.
    /// Every non-zero-sized column occupies a disjoint byte range in the block.
    #[doc(hidden)]
    unsafe fn slices_mut<'a>(cols: Cols, len: usize) -> Self::SlicesMut<'a>
    where
        Self: 'a;

    /// Drops rows `from..to` of every column, including the remaining columns on unwind.
    ///
    /// # Safety
    ///
    /// Those rows hold values, which the caller then treats as gone.
    #[doc(hidden)]
    unsafe fn drop_rows(cols: Cols, from: usize, to: usize);

    /// Reorders the first `order.len()` rows of every column so row `k` is the row that was at
    /// `order[k]`, through `scratch`.
    ///
    /// # Safety
    ///
    /// `order` is a permutation of `0..order.len()`, those rows hold values, and `scratch` has
    /// `order.len() * MOST_SIZE` bytes aligned to `ALIGN`, unused by anything else.
    #[doc(hidden)]
    unsafe fn permute(cols: Cols, order: &[usize], scratch: *mut u8);
}

/// Column `I`'s type.
pub trait ColumnAt<const I: usize>: Columns {
    type T;
}

/// Rows whose every field is `Clone`: a row clones from its references.
pub trait CloneColumns: Columns {
    #[doc(hidden)]
    fn clone_row(row: Self::Ref<'_>) -> Self;

    /// Whether every field's clone is a bitwise copy (`TrivialClone`, `spec`), so the rows clone
    /// by one block copy per column. Known at compile time for each tuple.
    #[doc(hidden)]
    fn trivial() -> bool;
}

/// Clones of `src`'s rows into `out`, which is empty with room for them: one block copy per
/// column when every field is `TrivialClone`, else a row at a time (a panicking clone leaves
/// `out` holding the rows made).
fn clone_rows<C: CloneColumns, A: Allocator, B: Allocator>(src: &Soa<C, A>, out: &mut Soa<C, B>) {
    if src.len == 0 {
        return;
    }
    if C::trivial() {
        for (field, info) in C::FIELDS.iter().enumerate() {
            if info.size == 0 {
                continue;
            }
            // SAFETY: `src.len > 0` and `info.size > 0`, so `src` and `out` hold distinct live
            // blocks (`out` is empty with `cap >= src.len`). Each field's clone is its bitwise
            // copy (`TrivialClone`, which `trivial` says of every field).
            unsafe { ptr::copy_nonoverlapping(src.col_start(field), out.col_start(field), info.size * src.len) };
        }
        out.len = src.len;
    } else {
        for row in src.iter() {
            // The room is reserved: the push does not allocate.
            out.push(C::clone_row(row));
        }
    }
}

/// Rows whose every field is `Debug`.
pub trait DebugColumns: Columns {
    #[doc(hidden)]
    fn debug_row(row: Self::Ref<'_>, list: &mut fmt::DebugList<'_, '_>);
}

/// Moves the rows of one column into the order `order` names, through `scratch`.
///
/// # Safety
///
/// As [`Columns::permute`], for this one column.
unsafe fn permute_one<T>(column: *mut T, order: &[usize], scratch: *mut T) {
    if size_of::<T>() == 0 {
        return;
    }
    for (k, &from) in order.iter().enumerate() {
        // SAFETY: `from` is a row holding a value, read once (a permutation); slot `k` of the
        // scratch is in it and empty. Bitwise moves: nothing is dropped or duplicated.
        unsafe { scratch.add(k).write(column.add(from).read()) };
    }
    // SAFETY: the scratch now holds every row, in order; the column's rows are moved-from, so
    // they are overwritten without a drop.
    unsafe { ptr::copy_nonoverlapping(scratch, column, order.len()) };
}

/// Moves `rows` rows of every column from row `from` to row `to`, bitwise; the ranges may
/// overlap.
///
/// # Safety
///
/// Both ranges are below the capacity of the block `cols` is in; the source holds values, which
/// the caller then counts at the destination.
pub(crate) unsafe fn shift<C: Columns>(cols: Cols, from: usize, to: usize, rows: usize) {
    if rows == 0 {
        return;
    }
    for (info, &start) in C::FIELDS.iter().zip(cols.starts.iter()) {
        if info.size == 0 {
            continue;
        }
        // SAFETY: `rows > 0` and `info.size > 0`, so both ranges are in the live column (the
        // caller's promise); `copy` allows the overlap.
        unsafe { ptr::copy(start.add(from * info.size), start.add(to * info.size), rows * info.size) };
    }
}

/// Dangling non-null base pointer aligned to `C::ALIGN`, used for empty or ZST-only SoA slabs.
#[inline(always)]
pub(crate) const fn dangling_for<C: Columns>() -> NonNull<u8> {
    // The sealed tuple type is at least as aligned as each of its fields.
    NonNull::<C>::dangling().cast()
}

/// Single-slab [`Layout`] for `cap` rows of `C`, or `None` on size/layout overflow.
#[inline(always)]
pub(crate) fn layout_for<C: Columns>(cap: usize) -> Option<Layout> {
    let size = C::ROW_SIZE.checked_mul(cap)?;
    Layout::from_size_align(size, C::ALIGN).ok()
}

/// A permutation moves one column at a time through this scratch allocation.
pub(crate) fn scratch_layout<C: Columns>(len: usize) -> Layout {
    let overflow = AllocFailure::CapacityOverflow { what: type_name::<C>(), len: 0, additional: len };
    let Some(bytes) = C::MOST_SIZE.checked_mul(len) else { fail(overflow) };
    Layout::from_size_align(bytes, C::ALIGN).unwrap_or_else(|_| fail(overflow))
}

/// Clamp speculative growth to the largest layout, keeping oversized requests
/// intact for `layout_for` to reject. Growing by one near this limit copies every row per push.
#[inline]
pub(crate) fn growth_capacity<C: Columns>(cap: usize, needed: usize) -> usize {
    let max_bytes = crate::error::MOST_COUNT & !(C::ALIGN - 1);
    let max_rows = if C::ROW_SIZE == 0 { usize::MAX } else { max_bytes / C::ROW_SIZE };
    cap.saturating_mul(2).max(4).min(max_rows).max(needed)
}

/// Start pointer of column `field` inside a slab at `base` of capacity `cap`.
#[inline(always)]
pub(crate) fn col_start_in<C: Columns>(base: NonNull<u8>, cap: usize, field: usize) -> *mut u8 {
    // Every preceding field has at least this alignment, so its size and hence
    // the entire prefix are multiples of this alignment. Offset the slab pointer
    // directly to preserve its provenance across all disjoint columns.
    // A row of fields sized 0 has every prefix 0, so its capacity of `usize::MAX` / `u32::MAX`
    // multiplies to 0; otherwise `prefix * cap <= row_size * cap`, the block's size.
    let Some(&offset) = C::PREFIX.get(field) else {
        out_of_bounds("Soa::col_start_in", field, MOST_FIELDS);
    };
    base.as_ptr().wrapping_add(offset.wrapping_mul(cap))
}

/// Computes all column start pointers for a slab at `base` of capacity `cap`.
#[inline(always)]
pub(crate) fn starts_in<C: Columns>(base: NonNull<u8>, cap: usize) -> Cols {
    let mut starts = [ptr::null_mut(); MOST_FIELDS];
    for (field, start) in starts.iter_mut().enumerate().take(C::FIELDS.len()) {
        *start = col_start_in::<C>(base, cap, field);
    }
    Cols { starts }
}

/// The state of a [`Soa::retain`]: rows below `write` are kept, `write..read` are empty,
/// `read..total` not yet seen.
struct Compact<'a, C: Columns> {
    len: &'a mut usize,
    cols: Cols,
    read: usize,
    write: usize,
    total: usize,
    _rows: PhantomData<C>,
}

impl<C: Columns> Compact<'_, C> {
    /// Moves the rows not yet seen down to the kept ones and sets the length: the end of a
    /// compaction, or its unwinding.
    fn finish(c: Compact<'_, C>) {
        let unseen = c.total - c.read;
        if unseen > 0 && c.read != c.write {
            // SAFETY: rows `read..total` hold values; `write..` below them are empty.
            unsafe { shift::<C>(c.cols, c.read, c.write, unseen) };
        }
        *c.len = c.write + unseen;
    }
}

// The `@` arms come first, so a recursive call never tries the main arm.
macro_rules! tuple_columns {
    (@each $all:tt $($i:tt $t:ident),+) => {
        $( tuple_columns!(@one $all $i $t); )+
    };
    (@one [$($all:ident),+] $i:tt $t:ident) => {
        impl<$($all),+> ColumnAt<$i> for ($($all,)+) {
            type T = $t;
        }
    };
    ($($i:tt $t:ident),+) => {
        impl<$($t: Clone),+> CloneColumns for ($($t,)+) {
            fn clone_row(row: Self::Ref<'_>) -> Self {
                ($( row.$i.clone(), )+)
            }

            #[inline]
            fn trivial() -> bool {
                true $( && <$t as crate::spec::CloneSlice>::trivial() )+
            }
        }

        impl<$($t: fmt::Debug),+> DebugColumns for ($($t,)+) {
            fn debug_row(row: Self::Ref<'_>, list: &mut fmt::DebugList<'_, '_>) {
                list.entry(&row);
            }
        }

        impl<$($t),+> sealed::Sealed for ($($t,)+) {}

        impl<$($t),+> Columns for ($($t,)+) {
            const FIELDS: &'static [Field] = &[$(Field::of::<$t>()),+];

            type Ref<'a> = ($(&'a $t,)+) where Self: 'a;
            type Mut<'a> = ($(&'a mut $t,)+) where Self: 'a;
            type Slices<'a> = ($(&'a [$t],)+) where Self: 'a;
            type SlicesMut<'a> = ($(&'a mut [$t],)+) where Self: 'a;

            /// # Safety
            /// Each field has an exclusively writable empty slot at `row`.
            #[inline]
            unsafe fn write(self, cols: Cols, row: usize) {
                // SAFETY: row `row` of each column is in the block and empty (the caller's
                // promise), column `$i` holding `$t`s.
                $( unsafe { cols.at::<$t>($i, row).write(self.$i) }; )+
            }

            /// # Safety
            /// `from <= to` and every column has exclusive empty slots in `from..to`.
            #[inline]
            unsafe fn fill(self, cols: Cols, from: usize, to: usize)
            where
                Self: Copy,
            {
                let count = to - from;
                if count == 0 {
                    return;
                }
                $(
                    if size_of::<$t>() != 0 {
                        // SAFETY: `count > 0` and `from < to <= cap`, so `from` and every
                        // `from + offset` (`offset < count`) is strictly below `cap`, aligned,
                        // empty, and disjoint from stack `self`. `Self: Copy` guarantees `$t` is
                        // bitwise-copyable with no drop glue.
                        let start = unsafe { cols.at::<$t>($i, from) };
                        let src: *const $t = &self.$i;
                        let mut offset = 0;
                        while offset < count {
                            // SAFETY: as above.
                            unsafe { ptr::copy_nonoverlapping(src, start.add(offset), 1) };
                            offset += 1;
                        }
                    }
                )+
            }

            /// # Safety
            /// The caller relinquishes ownership of every initialized field at `row`.
            #[inline]
            unsafe fn read(cols: Cols, row: usize) -> Self {
                // SAFETY: row `row` of each column holds a value (the caller's promise).
                ($( unsafe { cols.at::<$t>($i, row).read() }, )+)
            }

            /// # Safety
            /// Every field at `row` remains valid for shared access throughout `'a`.
            #[inline]
            unsafe fn get<'a>(cols: Cols, row: usize) -> Self::Ref<'a>
            where
                Self: 'a,
            {
                // SAFETY: row `row` holds values not written for `'a` (the caller's promise).
                ($( unsafe { &*cols.at::<$t>($i, row) }, )+)
            }

            /// # Safety
            /// Every initialized field at `row` is exclusively borrowed for `'a`.
            #[inline]
            unsafe fn get_mut<'a>(cols: Cols, row: usize) -> Self::Mut<'a>
            where
                Self: 'a,
            {
                // SAFETY: as `get`, with no other access for `'a`; the columns are disjoint.
                ($( unsafe { &mut *cols.at::<$t>($i, row) }, )+)
            }

            /// # Safety
            /// Each aligned column has `len` initialized elements shared for `'a`.
            #[inline]
            unsafe fn slices<'a>(cols: Cols, len: usize) -> Self::Slices<'a>
            where
                Self: 'a,
            {
                // SAFETY: rows `0..len` of each column hold values, aligned and unwritten for `'a`
                // (the caller's promise). `cols.at(i, 0)` adds 0, valid even when `cap == 0`.
                ($( unsafe { slice::from_raw_parts(cols.at::<$t>($i, 0), len) }, )+)
            }

            /// # Safety
            /// Each disjoint aligned column grants exclusive access to its first
            /// `len` initialized elements for `'a`.
            #[inline]
            unsafe fn slices_mut<'a>(cols: Cols, len: usize) -> Self::SlicesMut<'a>
            where
                Self: 'a,
            {
                // SAFETY: rows `0..len` of each column hold values, aligned, with no other access
                // for `'a` (the caller's promise). Every non-zero-sized column occupies a
                // non-overlapping `[PREFIX[$i] * cap .. PREFIX[$i] * cap + size_of::<$t>() * len)`
                // byte range, and zero-sized columns touch zero bytes, so every `&'a mut [$t]` is
                // disjoint.
                ($( unsafe { slice::from_raw_parts_mut(cols.at::<$t>($i, 0), len) }, )+)
            }

            /// # Safety
            /// The caller transfers the initialized range `from..to` in every
            /// column to the guards, including on unwind.
            unsafe fn drop_rows(cols: Cols, from: usize, to: usize) {
                if from == to {
                    return;
                }
                // One guard per column, all dropped at the end of the scope: a panicking drop in
                // one column still drops the others.
                $(
                    let _guard = DropGuard::new((), move |()| {
                        // SAFETY: rows `from..to` of column `$i` hold `$t`s (the caller's
                        // promise), each dropped once.
                        let run = unsafe { cols.at::<$t>($i, from) };
                        // SAFETY: as above.
                        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(run, to - from)) };
                    });
                )+
            }

            /// # Safety
            /// `order` permutes the exclusively owned initialized prefix of its
            /// length. Disjoint scratch fits that many elements of any column
            /// and meets every column's alignment.
            unsafe fn permute(cols: Cols, order: &[usize], scratch: *mut u8) {
                // SAFETY: as the trait's contract, one column at a time; the scratch is aligned
                // to the most aligned field and holds `order.len()` of the largest.
                $( unsafe { permute_one::<$t>(cols.at::<$t>($i, 0), order, scratch.cast::<$t>()) }; )+
            }
        }

        tuple_columns!(@each [$($t),+] $($i $t),+);
    };
}

tuple_columns!(0 T0);
tuple_columns!(0 T0, 1 T1);
tuple_columns!(0 T0, 1 T1, 2 T2);
tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3);
tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4);
tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5);
tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6);
tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7);
tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8);
tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8, 9 T9);
tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8, 9 T9, 10 T10);
tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8, 9 T9, 10 T10, 11 T11);

/// A struct-of-arrays vector of rows `C` (a tuple of field types) in `A`: one block, one packed column a field, so a pass over one field reads only that field's bytes.
///
/// # Invariants
///
/// `base` is a block of `alloc` for `Soa::layout(cap)` when `cap != 0` and rows are not sized
/// 0, else dangling aligned to `C::ALIGN`; column `field` starts at
/// `base + C::PREFIX[field] * cap`; rows `0..len` of every column hold values; `len <= cap`;
/// `cap` is `usize::MAX` when rows are sized 0.
#[cfg_attr(blaze, lang = "blaze_soa")]
pub struct Soa<C: Columns, A: Allocator> {
    base: NonNull<u8>,
    len: usize,
    cap: usize,
    alloc: A,
    /// Owns `C`s, for drop check and for `Send`/`Sync`.
    _owns: PhantomData<C>,
}

// Checked in this crate's test build (std's `Global` is the zero-sized allocator at hand), not
// in what ships.
#[cfg(all(test, target_pointer_width = "64"))]
const _: () = {
    assert!(core::mem::size_of::<Soa<(u32, u64), std::alloc::Global>>() == 24);
    assert!(core::mem::size_of::<Option<Soa<(u32, u64), std::alloc::Global>>>() == 24);
};

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(core::mem::size_of::<Soa<(u32, u64), crate::Alloc<'_>>>() == 32);
    assert!(core::mem::size_of::<Option<Soa<(u32, u64), crate::Alloc<'_>>>>() == 32);
};

// SAFETY: as `Vec<C, A>`'s: the vector owns its rows and its block, nothing shared.
unsafe impl<C: Columns + Send, A: Allocator + Send> Send for Soa<C, A> {}
// SAFETY: as `Vec<C, A>`'s: `&Soa` gives only `&` to rows and to the allocator.
unsafe impl<C: Columns + Sync, A: Allocator + Sync> Sync for Soa<C, A> {}

impl<C: Columns, A: Allocator> Soa<C, A> {
    #[inline(always)]
    fn dangling() -> NonNull<u8> {
        dangling_for::<C>()
    }

    #[inline(always)]
    fn layout(cap: usize) -> Option<Layout> {
        layout_for::<C>(cap)
    }

    #[inline(always)]
    fn col_start_in(base: NonNull<u8>, cap: usize, field: usize) -> *mut u8 {
        col_start_in::<C>(base, cap, field)
    }

    #[inline(always)]
    fn col_start(&self, field: usize) -> *mut u8 {
        col_start_in::<C>(self.base, self.cap, field)
    }

    #[inline(always)]
    fn cols(&self) -> Cols {
        starts_in::<C>(self.base, self.cap)
    }

    #[inline(always)]
    pub(crate) fn raw_parts(&self) -> (NonNull<u8>, usize, usize) {
        (self.base, self.len, self.cap)
    }

    pub fn new_in(alloc: A) -> Soa<C, A> {
        let base = Soa::<C, A>::dangling();
        let cap = if C::ROW_SIZE == 0 { usize::MAX } else { 0 };
        Soa { base, len: 0, cap, alloc, _owns: PhantomData }
    }

    pub fn with_capacity_in(capacity: usize, alloc: A) -> Soa<C, A> {
        let mut soa = Soa::new_in(alloc);
        soa.reserve(capacity);
        soa
    }

    pub fn try_with_capacity_in(capacity: usize, alloc: A) -> Result<Soa<C, A>, AllocFailure> {
        let mut soa = Soa::new_in(alloc);
        soa.try_reserve(capacity)?;
        Ok(soa)
    }

    /// `len` copies of `row` in `alloc`, filling one contiguous column at a time.
    #[track_caller]
    pub fn from_elem_in(row: C, len: usize, alloc: A) -> Soa<C, A>
    where
        C: Copy,
    {
        match Soa::try_from_elem_in(row, len, alloc) {
            Ok(soa) => soa,
            Err(failure) => fail(failure),
        }
    }

    /// Fallible form of [`Soa::from_elem_in`]: `len` copies of `row` in `alloc`.
    pub fn try_from_elem_in(row: C, len: usize, alloc: A) -> Result<Soa<C, A>, AllocFailure>
    where
        C: Copy,
    {
        let mut soa = Soa::try_with_capacity_in(len, alloc)?;
        if len != 0 {
            let cols = soa.cols();
            // SAFETY: `try_with_capacity_in(len)` ensured `soa.cap >= len`; rows `0..len` of
            // every column are in the block and empty. `C: Copy` cannot panic during fill and
            // has no drop glue.
            unsafe { C::fill(row, cols, 0, len) };
            soa.len = len;
        }
        Ok(soa)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.cap
    }

    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    pub fn reserve(&mut self, additional: usize) {
        if let Err(failure) = self.try_reserve(additional) {
            fail(failure);
        }
    }

    /// Room for `additional` more rows, doubling; the vector is as it was on failure.
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> {
        let what = type_name::<C>();
        let overflow = AllocFailure::CapacityOverflow { what, len: self.len, additional };
        let needed = self.len.checked_add(additional).ok_or(overflow)?;
        if needed <= self.cap {
            return Ok(());
        }
        self.grow_to(growth_capacity::<C>(self.cap, needed))
    }

    #[cold]
    fn grow_to(&mut self, new_cap: usize) -> Result<(), AllocFailure> {
        let what = type_name::<C>();
        let additional = new_cap - self.len;
        let overflow = AllocFailure::CapacityOverflow { what, len: self.len, additional };
        let layout = Soa::<C, A>::layout(new_cap).ok_or(overflow)?;
        let old = Soa::<C, A>::layout(self.cap).ok_or(overflow)?;
        let block = self.alloc.allocate(layout).map_err(|_| AllocFailure::Refused { what, layout })?;
        let base = block.cast::<u8>();
        if self.len != 0 {
            for (field, info) in C::FIELDS.iter().enumerate() {
                if info.size == 0 {
                    continue;
                }
                #[cfg(test)]
                if plant::on(Plant::SoaGrowSkipsColumn) && field + 1 == C::FIELDS.len() {
                    continue;
                }
                // SAFETY: `self.len > 0` and `info.size > 0`, so the old column holds `len` values
                // of `info.size` bytes and the new slab has room for `new_cap >= len` in a distinct
                // allocation. The bytes move: the old block is freed below without a drop.
                unsafe {
                    ptr::copy_nonoverlapping(
                        self.col_start(field),
                        Soa::<C, A>::col_start_in(base, new_cap, field),
                        info.size * self.len,
                    )
                };
            }
        }
        // All rows now belong to the new block, even if freeing the old one unwinds.
        let (old_base, old_cap) = (self.base, self.cap);
        self.base = base;
        self.cap = new_cap;
        if old_cap != 0 {
            // SAFETY: the old block is `alloc`'s for that layout (the invariant), freed once.
            unsafe { self.alloc.deallocate(old_base, old) };
            #[cfg(test)]
            crate::plant::after_free();
        }
        Ok(())
    }

    #[blaze::cost(amortized O(1))]
    pub fn push(&mut self, row: C) {
        if self.len == self.cap {
            self.reserve(1);
        }
        // SAFETY: `len < cap`: row `len` of every column is in the block and empty.
        unsafe { row.write(self.cols(), self.len) };
        self.len += 1;
    }

    /// [`Soa::push`], or the row back with the [`AllocFailure`].
    #[blaze::cost(amortized O(1))]
    pub fn try_push(&mut self, row: C) -> Result<(), Refused<C>> {
        if self.len == self.cap {
            if let Err(why) = self.try_reserve(1) {
                return Err(Refused { value: row, why });
            }
        }
        // SAFETY: as `push`.
        unsafe { row.write(self.cols(), self.len) };
        self.len += 1;
        Ok(())
    }

    #[blaze::cost(O(1))]
    pub fn pop(&mut self) -> Option<C> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        // SAFETY: the last row held values the length no longer counts.
        Some(unsafe { C::read(self.cols(), self.len) })
    }

    #[blaze::cost(O(1))]
    pub fn get(&self, row: usize) -> Option<C::Ref<'_>> {
        if row >= self.len {
            return None;
        }
        // SAFETY: `row < len` holds values; `&self` keeps them unwritten.
        Some(unsafe { C::get(self.cols(), row) })
    }

    #[blaze::cost(O(1))]
    pub fn get_mut(&mut self, row: usize) -> Option<C::Mut<'_>> {
        if row >= self.len {
            return None;
        }
        // SAFETY: as `get`, `&mut self` the only access.
        Some(unsafe { C::get_mut(self.cols(), row) })
    }

    /// Puts `new` at `row` and gives the row that was there.
    #[track_caller]
    pub fn replace(&mut self, row: usize, new: C) -> C {
        if row >= self.len {
            out_of_bounds("Soa::replace", row, self.len);
        }
        let cols = self.cols();
        // SAFETY: `row < len` holds values: read out, then the emptied slots written, nothing
        // that can panic between.
        unsafe {
            let old = C::read(cols, row);
            new.write(cols, row);
            old
        }
    }

    /// Puts `new` at `row`, dropping the row that was there.
    #[track_caller]
    pub fn set(&mut self, row: usize, new: C) {
        drop(self.replace(row, new));
    }

    /// Takes row `row` out and puts the last row in its place: constant time, the order changed.
    #[track_caller]
    pub fn remove_swap(&mut self, row: usize) -> C {
        if row >= self.len {
            out_of_bounds("Soa::remove_swap", row, self.len);
        }
        let last = self.len - 1;
        let cols = self.cols();
        // SAFETY: `row` and `last` hold values. `row` is read out; when they differ, the last
        // row moves into the emptied slots; the length then stops counting `last`.
        unsafe {
            let taken = C::read(cols, row);
            if row != last {
                C::read(cols, last).write(cols, row);
            }
            self.len = last;
            taken
        }
    }

    /// Drops the rows past `len`; nothing when it is no longer.
    pub fn truncate(&mut self, len: usize) {
        if len >= self.len {
            return;
        }
        let old = self.len;
        // The length goes first: a panicking drop leaves only rows not cut.
        self.len = len;
        // SAFETY: rows `len..old` held values the length no longer counts.
        unsafe { C::drop_rows(self.cols(), len, old) };
    }

    pub fn clear(&mut self) {
        self.truncate(0);
    }

    /// Makes the length `new_len`: appends copies of `row` when growing, or drops rows past
    /// `new_len` when shrinking.
    #[track_caller]
    pub fn resize(&mut self, new_len: usize, row: C)
    where
        C: Copy,
    {
        if let Err(failure) = self.try_resize(new_len, row) {
            fail(failure);
        }
    }

    /// Fallible form of [`Soa::resize`]; leaves the vector unchanged on allocation failure.
    pub fn try_resize(&mut self, new_len: usize, row: C) -> Result<(), AllocFailure>
    where
        C: Copy,
    {
        if new_len <= self.len {
            self.truncate(new_len);
            return Ok(());
        }
        let more = new_len - self.len;
        self.try_reserve(more)?;
        let cols = self.cols();
        // SAFETY: `try_reserve(more)` ensured `new_len <= self.cap`; rows `self.len..new_len`
        // of every column are in the block and empty. `C: Copy` cannot panic during fill and has
        // no drop glue.
        unsafe { C::fill(row, cols, self.len, new_len) };
        self.len = new_len;
        Ok(())
    }

    /// Puts `new` at `row`, moving the rows after it back one: `O(len - row)` per column.
    #[track_caller]
    pub fn insert_shift(&mut self, row: usize, new: C) {
        if row > self.len {
            out_of_bounds("Soa::insert_shift", row, self.len);
        }
        if self.len == self.cap {
            self.reserve(1);
        }
        let cols = self.cols();
        // SAFETY: `len < cap`: rows `row..len` move to `row + 1..len + 1`, in the capacity; row
        // `row` is then empty and written.
        unsafe {
            shift::<C>(cols, row, row + 1, self.len - row);
            new.write(cols, row);
        }
        self.len += 1;
    }

    /// Takes row `row` out, moving the rows after it forward one: `O(len - row)` per column.
    #[track_caller]
    pub fn remove_shift(&mut self, row: usize) -> C {
        if row >= self.len {
            out_of_bounds("Soa::remove_shift", row, self.len);
        }
        let cols = self.cols();
        // SAFETY: row `row` holds values, read out once; rows `row + 1..len` then move into its
        // place and the length stops counting the last.
        unsafe {
            let taken = C::read(cols, row);
            shift::<C>(cols, row + 1, row, self.len - row - 1);
            self.len -= 1;
            taken
        }
    }

    /// Keeps the rows `keep(self, row)` says yes to, in order.
    ///
    /// `keep` is asked of every row first, with the vector whole (a panic in it changes
    /// nothing); then the rows said no to are dropped and the rest moved down, a panicking drop
    /// keeping the rows not yet seen. Memory: one flag per row, from the vector's allocator.
    pub fn retain(&mut self, mut keep: impl FnMut(&Soa<C, A>, usize) -> bool) {
        let len = self.len;
        // The flags borrow only the allocator, which the compaction below does not touch.
        let mut kept = Vec::with_capacity_in(len, &self.alloc);
        for row in 0..len {
            kept.push(keep(self, row));
        }
        if kept.iter().all(|&k| k) {
            return;
        }
        let cols = self.cols();
        // Nothing counts as in the vector while it is compacted; the guard sets the length.
        self.len = 0;
        let compact = Compact::<C> { len: &mut self.len, cols, read: 0, write: 0, total: len, _rows: PhantomData };
        let mut at = DropGuard::new(compact, Compact::finish);
        for (read, &keep_row) in kept.iter().enumerate() {
            // Counted as gone before its drop, so a panic there does not drop it again.
            at.read += 1;
            if !keep_row {
                // SAFETY: row `read` holds values no longer counted, read out once; dropping the
                // tuple drops every field, a panic in one among the ways.
                drop(unsafe { C::read(cols, read) });
                continue;
            }
            let write = at.write;
            if read != write {
                // SAFETY: row `read` holds values; row `write < read` was emptied.
                unsafe { shift::<C>(cols, read, write, 1) };
            }
            at.write += 1;
        }
    }

    /// Column `I`, one slice of every row's field `I`.
    pub fn column<const I: usize>(&self) -> &[<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        // SAFETY: column `I` holds `len` values of its type from its start, aligned (the
        // layout); `&self` keeps them unwritten.
        unsafe { slice::from_raw_parts(self.col_start(I).cast::<<C as ColumnAt<I>>::T>(), self.len) }
    }

    pub fn column_mut<const I: usize>(&mut self) -> &mut [<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        // SAFETY: as `column`, `&mut self` the only access.
        unsafe { slice::from_raw_parts_mut(self.col_start(I).cast::<<C as ColumnAt<I>>::T>(), self.len) }
    }

    /// Every column at once, as a tuple of shared slices `&[T_i]`.
    #[inline]
    pub fn columns(&self) -> C::Slices<'_> {
        // SAFETY: rows `0..len` hold values; `&self` keeps them unwritten.
        unsafe { C::slices(self.cols(), self.len) }
    }

    /// Every column at once, as a tuple of disjoint mutable slices `&mut [T_i]`.
    #[inline]
    pub fn columns_mut(&mut self) -> C::SlicesMut<'_> {
        // SAFETY: rows `0..len` hold values; `&mut self` guarantees exclusive access and every
        // non-zero-sized column occupies a disjoint byte range in the block.
        unsafe { C::slices_mut(self.cols(), self.len) }
    }

    /// The rows by reference, in order.
    pub fn iter(&self) -> Iter<'_, C> {
        Iter { cols: self.cols(), at: 0, end: self.len, _rows: PhantomData }
    }

    /// Sorts the rows by `key(self, row)`, stable, moving every column once by one permutation.
    ///
    /// Cost: `len` calls of `key`, all made before any row moves (a panic in one leaves the
    /// rows as they were); `O(len log len)` comparisons of keys (a panicking comparison too
    /// leaves the rows as they were); then per column two moves of each row, through one
    /// scratch block of `len` times the largest field. Memory: the keys with their rows, `len`
    /// indices and the scratch, all from the vector's allocator and freed before it returns.
    pub fn sort_by_key<K: Ord>(&mut self, mut key: impl FnMut(&Soa<C, A>, usize) -> K) {
        let len = self.len;
        // Rows of fields sized 0 cannot be told apart: their order is not a thing to change,
        // and `key` is not called.
        if len < 2 || C::ROW_SIZE == 0 {
            return;
        }
        let mut keyed = Vec::with_capacity_in(len, &self.alloc);
        for row in 0..len {
            keyed.push((key(self, row), row));
        }
        // By key, then by row: stable, and an unstable sort needs no buffer.
        keyed.sort_unstable_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        let mut order = Vec::with_capacity_in(len, &self.alloc);
        order.extend(keyed.iter().map(|&(_, row)| row));
        drop(keyed);
        let layout = scratch_layout::<C>(len);
        let Ok(scratch) = self.alloc.allocate(layout) else {
            fail(AllocFailure::Refused { what: type_name::<C>(), layout });
        };
        let scratch = scratch.cast::<u8>();
        let alloc = &self.alloc;
        let _free = DropGuard::new(scratch, move |scratch| {
            // SAFETY: the scratch is `alloc`'s for `layout`, freed once.
            unsafe { alloc.deallocate(scratch, layout) };
        });
        let cols = starts_in::<C>(self.base, self.cap);
        // SAFETY: `order` is a permutation of `0..len` (each row once, sorted), rows `0..len`
        // hold values, and the scratch is sized and aligned as `permute` asks. No `&Soa` or row
        // reference is live while permuting.
        unsafe { C::permute(cols, &order, scratch.as_ptr()) };
    }
}

// SAFETY: `_owns: PhantomData<C>` keeps dropck's transitive ownership checks for
// fields with drop glue. Apart from running that glue, Drop uses only layout
// metadata and the allocator, whose lifetime requirements remain in force.
unsafe impl<#[may_dangle] C: Columns, A: Allocator> Drop for Soa<C, A> {
    fn drop(&mut self) {
        let (base, cap, len, cols) = (self.base, self.cap, self.len, self.cols());
        // The block is freed after the rows, a panicking drop among the ways.
        let _free = DropGuard::new(&self.alloc, move |alloc: &A| {
            if C::ROW_SIZE != 0 && cap != 0 {
                let layout = Soa::<C, A>::layout(cap).unwrap_or_else(|| {
                    fail(AllocFailure::CapacityOverflow { what: type_name::<C>(), len: 0, additional: cap })
                });
                // SAFETY: the block is `alloc`'s for that layout (the invariant), freed once.
                unsafe { alloc.deallocate(base, layout) };
            }
        });
        if len > 0 {
            // SAFETY: rows `0..len` hold values, dropped once; nothing reads them after.
            unsafe { C::drop_rows(cols, 0, len) };
        }
    }
}

impl<C: CloneColumns, A: Allocator> Soa<C, A> {
    /// A copy in another allocator: every column in one block of exactly `len` rows in `alloc`,
    /// each row cloned in turn (a row's fields are cloned by `Clone`, so a field that owns memory
    /// copies into its own allocator; the columns are what moves to `alloc`). A refusal or a
    /// panicking clone drops the rows made and frees the block.
    pub fn try_clone_in<B: Allocator>(&self, alloc: B) -> Result<Soa<C, B>, AllocFailure> {
        let mut out = Soa::try_with_capacity_in(self.len, alloc)?;
        clone_rows(self, &mut out);
        Ok(out)
    }

    /// [`Soa::try_clone_in`], panicking with the [`AllocFailure`].
    #[track_caller]
    pub fn clone_in<B: Allocator>(&self, alloc: B) -> Soa<C, B> {
        match self.try_clone_in(alloc) {
            Ok(copy) => copy,
            Err(failure) => fail(failure),
        }
    }
}

impl<C: CloneColumns, A: Allocator + Clone> Clone for Soa<C, A> {
    /// Allocates from the collection's own allocator: prefer `clone_in`. Each row cloned in
    /// turn into a block of exactly `len` rows; a panicking clone drops the clones made and
    /// frees the block.
    fn clone(&self) -> Soa<C, A> {
        let mut out = Soa::with_capacity_in(self.len, self.alloc.clone());
        clone_rows(self, &mut out);
        out
    }
}

impl<C: DebugColumns, A: Allocator> fmt::Debug for Soa<C, A> {
    /// As a list of rows, each a tuple of its fields.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        for row in self.iter() {
            C::debug_row(row, &mut list);
        }
        list.finish()
    }
}

/// A [`Soa`]'s rows by reference.
pub struct Iter<'a, C: Columns> {
    pub(crate) cols: Cols,
    pub(crate) at: usize,
    pub(crate) end: usize,
    pub(crate) _rows: PhantomData<&'a C>,
}

// SAFETY: as `slice::Iter<'a, C>`'s: it gives `&` to rows.
unsafe impl<C: Columns + Sync> Send for Iter<'_, C> {}
// SAFETY: as `Send`.
unsafe impl<C: Columns + Sync> Sync for Iter<'_, C> {}

impl<'a, C: Columns + 'a> Iterator for Iter<'a, C> {
    type Item = C::Ref<'a>;

    fn next(&mut self) -> Option<C::Ref<'a>> {
        if self.at == self.end {
            return None;
        }
        let row = self.at;
        self.at += 1;
        // SAFETY: `row < len` of the vector borrowed for `'a`, which keeps it unwritten.
        Some(unsafe { C::get(self.cols, row) })
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.end - self.at;
        (left, Some(left))
    }
}

impl<'a, C: Columns + 'a> DoubleEndedIterator for Iter<'a, C> {
    fn next_back(&mut self) -> Option<C::Ref<'a>> {
        if self.at == self.end {
            return None;
        }
        self.end -= 1;
        // SAFETY: as `next`.
        Some(unsafe { C::get(self.cols, self.end) })
    }
}

impl<'a, C: Columns + 'a> ExactSizeIterator for Iter<'a, C> {}

// SAFETY: `size_hint` is `end - at`, exactly the rows left.
unsafe impl<C: Columns> core::iter::TrustedLen for Iter<'_, C> {}
impl<'a, C: Columns + 'a> FusedIterator for Iter<'a, C> {}

/// Hidden adapter tying `C: Copy` to `Soa<C, A>` so [`soa!`] can forward `from_elem_in` and
/// `resize` through a `where Soa<Cols, A>: CopyRows<Cols, A>` bound without triggering
/// trivial-bound errors on non-`Copy` rows.
#[doc(hidden)]
pub trait CopyRows<C: Columns, A: Allocator>: Sized {
    fn from_elem_in(row: C, len: usize, alloc: A) -> Self;
    fn try_from_elem_in(row: C, len: usize, alloc: A) -> Result<Self, AllocFailure>;
    fn resize(&mut self, new_len: usize, row: C);
    fn try_resize(&mut self, new_len: usize, row: C) -> Result<(), AllocFailure>;
}

impl<C: Columns + Copy, A: Allocator> CopyRows<C, A> for Soa<C, A> {
    #[track_caller]
    #[inline]
    fn from_elem_in(row: C, len: usize, alloc: A) -> Self {
        Soa::from_elem_in(row, len, alloc)
    }

    #[inline]
    fn try_from_elem_in(row: C, len: usize, alloc: A) -> Result<Self, AllocFailure> {
        Soa::try_from_elem_in(row, len, alloc)
    }

    #[track_caller]
    #[inline]
    fn resize(&mut self, new_len: usize, row: C) {
        Soa::resize(self, new_len, row);
    }

    #[inline]
    fn try_resize(&mut self, new_len: usize, row: C) -> Result<(), AllocFailure> {
        Soa::try_resize(self, new_len, row)
    }
}

/// Names a [`Soa`]: a row struct, its vector, a row of references, and a slice accessor per
/// field (`field: Type => cols / cols_mut`; `macro_rules!` cannot make a plural, so the names
/// are given). Up to [`MOST_FIELDS`] fields. Everything it writes is safe code over [`Soa`].
///
/// Supports an optional single lifetime parameter on the row, vector, and ref types:
/// `pub struct Entry<'a>, Entries<'a>, EntryRef<'a> { ... }`.
#[macro_export]
macro_rules! soa {
    // Only the borrowed handle lives for this call. The allocation belongs to the
    // underlying allocator, whose invariant brand is carried by the generated table.
    (@with_alloc $brand:ident, $body:expr) => {{
        let erased = $crate::Erased::new($brand.alloc());
        with alloc = erased.handle() { $body }
    }};
    (
        $(#[$meta:meta])*
        $vis:vis struct $Row:ident, $Vec:ident, $Ref:ident {
            $(
                $(#[$fmeta:meta])*
                $fvis:vis $field:ident : $ty:ty => $cols:ident / $cols_mut:ident
            ),+ $(,)?
        }
    ) => {
        // The row's attributes (docs, derives) and each field's go on the row struct only: the
        // reference row and the vector are the macro's, and an attribute such as a derive's
        // helper need not mean anything on them.
        $(#[$meta])*
        $vis struct $Row {
            $( $(#[$fmeta])* $fvis $field: $ty, )+
        }

        #[doc = concat!("One row of a `", stringify!($Vec), "`, by reference.")]
        #[derive(Clone, Copy)]
        $vis struct $Ref<'a> {
            $( $fvis $field: &'a $ty, )+
        }

        #[doc = concat!("`", stringify!($Row), "`s, one column per field.")]
        $vis struct $Vec<A: $crate::soa::Allocator> {
            raw: $crate::soa::Soa<($($ty,)+), A>,
        }

        impl $Row {
            #[doc(hidden)]
            const __SOA_FIELDS: &'static [&'static str] = &[$(stringify!($field)),+];

            #[doc(hidden)]
            #[inline]
            fn __from_columns(($($field,)+): ($($ty,)+)) -> $Row {
                $Row { $($field),+ }
            }

            #[doc(hidden)]
            #[inline]
            fn __into_columns(self) -> ($($ty,)+) {
                let $Row { $($field),+ } = self;
                ($($field,)+)
            }
        }

        impl<'a> $Ref<'a> {
            #[doc(hidden)]
            #[inline]
            fn __from_columns(($($field,)+): ($(&'a $ty,)+)) -> $Ref<'a> {
                $Ref { $($field),+ }
            }
        }

        impl<A: $crate::soa::Allocator> $Vec<A> {
            pub fn new_in(alloc: A) -> $Vec<A> {
                $Vec { raw: $crate::soa::Soa::new_in(alloc) }
            }

            pub fn with_capacity_in(capacity: usize, alloc: A) -> $Vec<A> {
                $Vec { raw: $crate::soa::Soa::with_capacity_in(capacity, alloc) }
            }

            pub fn try_with_capacity_in(capacity: usize, alloc: A) -> ::core::result::Result<$Vec<A>, $crate::AllocFailure> {
                ::core::result::Result::Ok($Vec { raw: $crate::soa::Soa::try_with_capacity_in(capacity, alloc)? })
            }

            pub fn len(&self) -> usize {
                self.raw.len()
            }

            pub fn is_empty(&self) -> bool {
                self.raw.is_empty()
            }

            pub fn capacity(&self) -> usize {
                self.raw.capacity()
            }

            pub fn allocator(&self) -> &A {
                self.raw.allocator()
            }

            pub fn reserve(&mut self, additional: usize) {
                self.raw.reserve(additional);
            }

            pub fn try_reserve(&mut self, additional: usize) -> ::core::result::Result<(), $crate::AllocFailure> {
                self.raw.try_reserve(additional)
            }

            pub fn push(&mut self, row: $Row) {
                self.raw.push(row.__into_columns());
            }

            pub fn try_push(&mut self, row: $Row) -> ::core::result::Result<(), $crate::Refused<$Row>> {
                self.raw.try_push(row.__into_columns()).map_err(|refused| $crate::Refused {
                    value: $Row::__from_columns(refused.value),
                    why: refused.why,
                })
            }

            pub fn pop(&mut self) -> Option<$Row> {
                self.raw.pop().map($Row::__from_columns)
            }

            pub fn get(&self, row: usize) -> Option<$Ref<'_>> {
                self.raw.get(row).map($Ref::__from_columns)
            }

            #[track_caller]
            pub fn replace(&mut self, row: usize, new: $Row) -> $Row {
                $Row::__from_columns(self.raw.replace(row, new.__into_columns()))
            }

            #[track_caller]
            pub fn set(&mut self, row: usize, new: $Row) {
                self.raw.set(row, new.__into_columns());
            }

            /// Costs and panics as `Soa::remove_swap`'s.
            #[track_caller]
            pub fn remove_swap(&mut self, row: usize) -> $Row {
                $Row::__from_columns(self.raw.remove_swap(row))
            }

            /// Costs and panics as `Soa::insert_shift`'s: linear.
            #[track_caller]
            pub fn insert_shift(&mut self, row: usize, new: $Row) {
                self.raw.insert_shift(row, new.__into_columns());
            }

            /// Costs and panics as `Soa::remove_shift`'s: linear.
            #[track_caller]
            pub fn remove_shift(&mut self, row: usize) -> $Row {
                $Row::__from_columns(self.raw.remove_shift(row))
            }

            /// Keeps the rows `keep` says yes to; costs and panics as `Soa::retain`'s.
            pub fn retain(&mut self, mut keep: impl FnMut($Ref<'_>) -> bool) {
                self.raw.retain(|rows, row| {
                    rows.get(row).is_some_and(|columns| keep($Ref::__from_columns(columns)))
                });
            }

            pub fn truncate(&mut self, len: usize) {
                self.raw.truncate(len);
            }

            pub fn clear(&mut self) {
                self.raw.clear();
            }

            pub fn iter(
                &self,
            ) -> impl DoubleEndedIterator<Item = $Ref<'_>> + ExactSizeIterator {
                self.raw.iter().map($Ref::__from_columns)
            }

            /// Sorts the rows by `key`, stable; costs as `Soa::sort_by_key`'s.
            pub fn sort_by_key<K: Ord>(&mut self, mut key: impl FnMut($Ref<'_>) -> K) {
                self.raw.sort_by_key(|rows, row| {
                    rows.get(row).map(|columns| key($Ref::__from_columns(columns)))
                });
            }

            /// Every column at once, as a tuple of shared slices.
            #[inline]
            pub fn columns(&self) -> ($(&[$ty],)+) {
                self.raw.columns()
            }

            /// Every column at once, as a tuple of disjoint mutable slices.
            #[inline]
            pub fn columns_mut(&mut self) -> ($(&mut [$ty],)+) {
                self.raw.columns_mut()
            }

            /// The vector underneath, for what the names do not cover.
            pub fn as_soa(&self) -> &$crate::soa::Soa<($($ty,)+), A> {
                &self.raw
            }

            /// The vector underneath, by mutable reference, for what the names do not cover.
            pub fn as_soa_mut(&mut self) -> &mut $crate::soa::Soa<($($ty,)+), A> {
                &mut self.raw
            }

            $(
                #[doc = concat!("Every row's `", stringify!($field), "`, as one slice.")]
                pub fn $cols(&self) -> &[$ty] {
                    self.raw.column::<{ $crate::soa::index_of($Row::__SOA_FIELDS, stringify!($field)) }>()
                }

                pub fn $cols_mut(&mut self) -> &mut [$ty] {
                    self.raw.column_mut::<{ $crate::soa::index_of($Row::__SOA_FIELDS, stringify!($field)) }>()
                }
            )+
        }

        // Bounded through `A`, so a row type whose fields are not all `Clone` (or `Debug`) just
        // goes without the impl.
        impl<A: $crate::soa::Allocator> Clone for $Vec<A>
        where
            $crate::soa::Soa<($($ty,)+), A>: Clone,
        {
            /// Allocates from the collection's own allocator: prefer `clone_in`.
            fn clone(&self) -> $Vec<A> {
                $Vec { raw: self.raw.clone() }
            }
        }

        // Bounded through `A` / `B` (a bound on the row tuple alone would be a trivial bound, an
        // error for a row with a non-`Copy` / non-`Clone` field), so such a row goes without these.
        impl<A: $crate::soa::Allocator> $Vec<A> {
            /// `len` copies of `row` in `alloc`, as [`Soa::from_elem_in`]($crate::soa::Soa::from_elem_in).
            #[track_caller]
            pub fn from_elem_in(row: $Row, len: usize, alloc: A) -> $Vec<A>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::soa::CopyRows<($($ty,)+), A>,
            {
                $Vec {
                    raw: <$crate::soa::Soa<($($ty,)+), A> as $crate::soa::CopyRows<($($ty,)+), A>>::from_elem_in(
                        row.__into_columns(),
                        len,
                        alloc,
                    ),
                }
            }

            /// Fallible form of `from_elem_in`, as [`Soa::try_from_elem_in`]($crate::soa::Soa::try_from_elem_in).
            pub fn try_from_elem_in(
                row: $Row,
                len: usize,
                alloc: A,
            ) -> ::core::result::Result<$Vec<A>, $crate::AllocFailure>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::soa::CopyRows<($($ty,)+), A>,
            {
                ::core::result::Result::Ok($Vec {
                    raw: <$crate::soa::Soa<($($ty,)+), A> as $crate::soa::CopyRows<($($ty,)+), A>>::try_from_elem_in(
                        row.__into_columns(),
                        len,
                        alloc,
                    )?,
                })
            }

            /// Makes the length `new_len`, as [`Soa::resize`]($crate::soa::Soa::resize).
            #[track_caller]
            pub fn resize(&mut self, new_len: usize, row: $Row)
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::soa::CopyRows<($($ty,)+), A>,
            {
                <$crate::soa::Soa<($($ty,)+), A> as $crate::soa::CopyRows<($($ty,)+), A>>::resize(
                    &mut self.raw,
                    new_len,
                    row.__into_columns(),
                );
            }

            /// Fallible form of `resize`, as [`Soa::try_resize`]($crate::soa::Soa::try_resize).
            pub fn try_resize(
                &mut self,
                new_len: usize,
                row: $Row,
            ) -> ::core::result::Result<(), $crate::AllocFailure>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::soa::CopyRows<($($ty,)+), A>,
            {
                <$crate::soa::Soa<($($ty,)+), A> as $crate::soa::CopyRows<($($ty,)+), A>>::try_resize(
                    &mut self.raw,
                    new_len,
                    row.__into_columns(),
                )
            }

            /// A copy in another allocator, as [`Soa::try_clone_in`]($crate::soa::Soa::try_clone_in).
            pub fn try_clone_in<B: $crate::soa::Allocator>(&self, alloc: B) -> ::core::result::Result<$Vec<B>, $crate::AllocFailure>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::make::CloneIn<B, In = $crate::soa::Soa<($($ty,)+), B>>,
            {
                ::core::result::Result::Ok($Vec { raw: $crate::make::CloneIn::try_clone_in(&self.raw, alloc)? })
            }

            /// A copy in another allocator, as [`Soa::clone_in`]($crate::soa::Soa::clone_in).
            #[track_caller]
            pub fn clone_in<B: $crate::soa::Allocator>(&self, alloc: B) -> $Vec<B>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::make::CloneIn<B, In = $crate::soa::Soa<($($ty,)+), B>>,
            {
                $Vec { raw: $crate::make::CloneIn::clone_in(&self.raw, alloc) }
            }
        }

        impl<A: $crate::soa::Allocator> core::fmt::Debug for $Vec<A>
        where
            $crate::soa::Soa<($($ty,)+), A>: core::fmt::Debug,
        {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Debug::fmt(&self.raw, f)
            }
        }

        impl<'__soa, '__id, A: $crate::soa::Allocator> $crate::indexed_soa::BindCol<'__id>
            for &'__soa $Vec<A>
        {
            type Output = $crate::indexed_soa::BrandedSoa<'__soa, '__id, ($($ty,)+)>;

            #[inline(always)]
            fn col_len(&self) -> usize {
                self.raw.len()
            }

            #[inline(always)]
            fn bind_to(
                self,
                len: $crate::indexed_soa::BrandedLen<'__id>,
            ) -> ::core::result::Result<Self::Output, $crate::indexed_soa::LenMismatch> {
                len.bind_soa(&self.raw)
            }
        }

        impl<'__soa, '__id, A: $crate::soa::Allocator> $crate::indexed_soa::BindCol<'__id>
            for &'__soa mut $Vec<A>
        {
            type Output = $crate::indexed_soa::BrandedSoaMut<'__soa, '__id, ($($ty,)+)>;

            #[inline(always)]
            fn col_len(&self) -> usize {
                self.raw.len()
            }

            #[inline(always)]
            fn bind_to(
                self,
                len: $crate::indexed_soa::BrandedLen<'__id>,
            ) -> ::core::result::Result<Self::Output, $crate::indexed_soa::LenMismatch> {
                len.bind_soa_mut(&mut self.raw)
            }
        }
    };
    (
        unmanaged
        $(#[$meta:meta])*
        $vis:vis struct $Row:ident, $Vec:ident, $Ref:ident {
            $(
                $(#[$fmeta:meta])*
                $fvis:vis $field:ident : $ty:ty => $cols:ident / $cols_mut:ident
            ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        $vis struct $Row {
            $( $(#[$fmeta])* $fvis $field: $ty, )+
        }

        #[doc = concat!("One row of a `", stringify!($Vec), "`, by reference.")]
        #[derive(Clone, Copy)]
        $vis struct $Ref<'a> {
            $( $fvis $field: &'a $ty, )+
        }

        #[doc = concat!("Zero-stored-allocator linear `", stringify!($Row), "`s, one packed column per field (16 B).")]
        #[blaze::linear]
        $vis struct $Vec<'id> {
            raw: $crate::cap::Soa<($($ty,)+)>,
            _brand: ::core::marker::PhantomData<$crate::Brand<'id>>,
        }

        impl $Row {
            #[doc(hidden)]
            const __SOA_FIELDS: &'static [&'static str] = &[$(stringify!($field)),+];

            #[doc(hidden)]
            #[inline]
            fn __from_columns(($($field,)+): ($($ty,)+)) -> $Row {
                $Row { $($field),+ }
            }

            #[doc(hidden)]
            #[inline]
            fn __into_columns(self) -> ($($ty,)+) {
                let $Row { $($field),+ } = self;
                ($($field,)+)
            }
        }

        impl<'a> $Ref<'a> {
            #[doc(hidden)]
            #[inline]
            fn __from_columns(($($field,)+): ($(&'a $ty,)+)) -> $Ref<'a> {
                $Ref { $($field),+ }
            }
        }

        impl<'id> $Vec<'id> {
            #[inline]
            pub const fn new() -> $Vec<'id> {
                $Vec { raw: $crate::cap::Soa::new(), _brand: ::core::marker::PhantomData }
            }

            #[inline]
            #[track_caller]
            pub fn with_capacity_in<A: $crate::soa::Allocator>(
                alloc: &$crate::BrandedAlloc<'id, A>,
                capacity: usize,
            ) -> $Vec<'id> {
                $Vec {
                    raw: $crate::soa!(@with_alloc alloc, $crate::cap::Soa::with_capacity(capacity)),
                    _brand: ::core::marker::PhantomData,
                }
            }

            #[inline]
            pub fn try_with_capacity_in<A: $crate::soa::Allocator>(
                alloc: &$crate::BrandedAlloc<'id, A>,
                capacity: usize,
            ) -> ::core::result::Result<$Vec<'id>, $crate::AllocFailure> {
                ::core::result::Result::Ok($Vec {
                    raw: $crate::soa!(@with_alloc alloc, $crate::cap::Soa::try_with_capacity(capacity))?,
                    _brand: ::core::marker::PhantomData,
                })
            }

            #[inline]
            pub fn len(&self) -> usize {
                self.raw.len()
            }

            #[inline]
            pub fn is_empty(&self) -> bool {
                self.raw.is_empty()
            }

            #[inline]
            pub fn capacity(&self) -> usize {
                self.raw.capacity()
            }

            #[inline]
            #[track_caller]
            pub fn reserve<A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                additional: usize,
            ) {
                $crate::soa!(@with_alloc alloc, self.raw.reserve(additional));
            }

            #[inline]
            pub fn try_reserve<A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                additional: usize,
            ) -> ::core::result::Result<(), $crate::AllocFailure> {
                $crate::soa!(@with_alloc alloc, self.raw.try_reserve(additional))
            }

            #[inline]
            #[track_caller]
            pub fn push<A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                #[blaze::consumes] row: $Row,
            ) {
                $crate::soa!(@with_alloc alloc, self.raw.push(row.__into_columns()));
            }

            #[inline]
            pub fn try_push<A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                #[blaze::consumes] row: $Row,
            ) -> ::core::result::Result<(), $crate::Refused<$Row>> {
                $crate::soa!(@with_alloc alloc, self.raw.try_push(row.__into_columns())).map_err(|refused| $crate::Refused {
                    value: $Row::__from_columns(refused.value),
                    why: refused.why,
                })
            }

            #[inline]
            pub fn pop(#[blaze::consumes] &mut self) -> ::core::option::Option<$Row> {
                self.raw.pop().map($Row::__from_columns)
            }

            #[inline]
            pub fn get(&self, row: usize) -> ::core::option::Option<$Ref<'_>> {
                self.raw.get(row).map($Ref::__from_columns)
            }

            #[track_caller]
            pub fn replace(#[blaze::consumes] &mut self, row: usize, #[blaze::consumes] new: $Row) -> $Row {
                $Row::__from_columns(self.raw.replace(row, new.__into_columns()))
            }

            #[track_caller]
            pub fn set(&mut self, row: usize, new: $Row) {
                self.raw.set(row, new.__into_columns());
            }

            #[track_caller]
            pub fn remove_swap(#[blaze::consumes] &mut self, row: usize) -> $Row {
                $Row::__from_columns(self.raw.remove_swap(row))
            }

            #[track_caller]
            pub fn insert_shift<A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                row: usize,
                #[blaze::consumes] new: $Row,
            ) {
                $crate::soa!(@with_alloc alloc, self.raw.insert_shift(row, new.__into_columns()));
            }

            #[track_caller]
            pub fn remove_shift(#[blaze::consumes] &mut self, row: usize) -> $Row {
                $Row::__from_columns(self.raw.remove_shift(row))
            }

            pub fn truncate(&mut self, len: usize) {
                self.raw.truncate(len);
            }

            pub fn clear(&mut self) {
                self.raw.clear();
            }

            pub fn clear_with<A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                mut f: impl FnMut($Row, &$crate::BrandedAlloc<'id, A>),
            ) {
                self.raw.clear_with(|cols| f($Row::__from_columns(cols), alloc));
            }

            pub fn retain<A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                mut keep: impl FnMut($Ref<'_>) -> bool,
            ) {
                $crate::soa!(@with_alloc alloc, self.raw.retain(|rows, row| {
                    rows.get(row).is_some_and(|columns| keep($Ref::__from_columns(columns)))
                }));
            }

            pub fn sort_by_key<K: Ord, A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                mut key: impl FnMut($Ref<'_>) -> K,
            ) {
                $crate::soa!(@with_alloc alloc, self.raw.sort_by_key(|rows, row| {
                    rows.get(row).map(|columns| key($Ref::__from_columns(columns)))
                }));
            }

            pub fn iter(
                &self,
            ) -> impl ::core::iter::DoubleEndedIterator<Item = $Ref<'_>> + ::core::iter::ExactSizeIterator {
                self.raw.iter().map($Ref::__from_columns)
            }

            #[inline]
            pub fn columns(&self) -> ($(&[$ty],)+) {
                self.raw.columns()
            }

            #[inline]
            pub fn columns_mut(#[blaze::consumes] &mut self) -> ($(&mut [$ty],)+) {
                self.raw.columns_mut()
            }

            #[inline]
            pub fn as_soa(&self) -> &$crate::cap::Soa<($($ty,)+)> {
                &self.raw
            }

            #[inline]
            #[blaze::consumes]
            pub fn free<A: $crate::soa::Allocator>(self, alloc: &$crate::BrandedAlloc<'id, A>) {
                $crate::soa!(@with_alloc alloc, self.raw.free());
            }

            #[track_caller]
            pub fn from_elem_in<A: $crate::soa::Allocator>(
                alloc: &$crate::BrandedAlloc<'id, A>,
                row: $Row,
                len: usize,
            ) -> $Vec<'id>
            where
                $crate::cap::Soa<($($ty,)+)>: $crate::raw_soa::CapCopyRows<'id, ($($ty,)+)>,
            {
                $Vec {
                    raw: <$crate::cap::Soa<($($ty,)+)> as $crate::raw_soa::CapCopyRows<'id, ($($ty,)+)>>::from_elem_in(
                        alloc,
                        row.__into_columns(),
                        len,
                    ),
                    _brand: ::core::marker::PhantomData,
                }
            }

            pub fn try_from_elem_in<A: $crate::soa::Allocator>(
                alloc: &$crate::BrandedAlloc<'id, A>,
                row: $Row,
                len: usize,
            ) -> ::core::result::Result<$Vec<'id>, $crate::AllocFailure>
            where
                $crate::cap::Soa<($($ty,)+)>: $crate::raw_soa::CapCopyRows<'id, ($($ty,)+)>,
            {
                ::core::result::Result::Ok($Vec {
                    raw: <$crate::cap::Soa<($($ty,)+)> as $crate::raw_soa::CapCopyRows<'id, ($($ty,)+)>>::try_from_elem_in(
                        alloc,
                        row.__into_columns(),
                        len,
                    )?,
                    _brand: ::core::marker::PhantomData,
                })
            }

            #[track_caller]
            pub fn resize<A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                new_len: usize,
                row: $Row,
            )
            where
                $crate::cap::Soa<($($ty,)+)>: $crate::raw_soa::CapCopyRows<'id, ($($ty,)+)>,
            {
                <$crate::cap::Soa<($($ty,)+)> as $crate::raw_soa::CapCopyRows<'id, ($($ty,)+)>>::resize(
                    &mut self.raw,
                    alloc,
                    new_len,
                    row.__into_columns(),
                );
            }

            pub fn try_resize<A: $crate::soa::Allocator>(
                #[blaze::consumes] &mut self,
                alloc: &$crate::BrandedAlloc<'id, A>,
                new_len: usize,
                row: $Row,
            ) -> ::core::result::Result<(), $crate::AllocFailure>
            where
                $crate::cap::Soa<($($ty,)+)>: $crate::raw_soa::CapCopyRows<'id, ($($ty,)+)>,
            {
                <$crate::cap::Soa<($($ty,)+)> as $crate::raw_soa::CapCopyRows<'id, ($($ty,)+)>>::try_resize(
                    &mut self.raw,
                    alloc,
                    new_len,
                    row.__into_columns(),
                )
            }

            $(
                #[doc = concat!("Every row's `", stringify!($field), "`, as one slice.")]
                #[inline]
                pub fn $cols(&self) -> &[$ty] {
                    self.raw.column::<{ $crate::soa::index_of($Row::__SOA_FIELDS, stringify!($field)) }>()
                }

                #[inline]
                pub fn $cols_mut(#[blaze::consumes] &mut self) -> &mut [$ty] {
                    self.raw.column_mut::<{ $crate::soa::index_of($Row::__SOA_FIELDS, stringify!($field)) }>()
                }
            )+
        }

        impl<'__a, 'id, A: $crate::soa::Allocator> $crate::DropWith<&'__a $crate::BrandedAlloc<'id, A>>
            for $Vec<'id>
        {
            #[inline]
            #[blaze::consumes]
            fn drop_with(self, cx: &'__a $crate::BrandedAlloc<'id, A>) {
                self.free(cx);
            }
        }

        impl<'id> core::fmt::Debug for $Vec<'id>
        where
            $crate::cap::Soa<($($ty,)+)>: core::fmt::Debug,
        {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Debug::fmt(&self.raw, f)
            }
        }

        impl<'__soa, '__alloc, '__id> $crate::indexed_soa::BindCol<'__id> for &'__soa $Vec<'__alloc> {
            type Output = $crate::indexed_soa::BrandedSoa<'__soa, '__id, ($($ty,)+)>;

            #[inline(always)]
            fn col_len(&self) -> usize {
                self.raw.len()
            }

            #[inline(always)]
            fn bind_to(
                self,
                len: $crate::indexed_soa::BrandedLen<'__id>,
            ) -> ::core::result::Result<Self::Output, $crate::indexed_soa::LenMismatch> {
                len.bind_soa(&self.raw)
            }
        }

        impl<'__soa, '__alloc, '__id> $crate::indexed_soa::BindCol<'__id> for &'__soa mut $Vec<'__alloc> {
            type Output = $crate::indexed_soa::BrandedSoaMut<'__soa, '__id, ($($ty,)+)>;

            #[inline(always)]
            fn col_len(&self) -> usize {
                self.raw.len()
            }

            #[inline(always)]
            fn bind_to(
                self,
                len: $crate::indexed_soa::BrandedLen<'__id>,
            ) -> ::core::result::Result<Self::Output, $crate::indexed_soa::LenMismatch> {
                len.bind_soa_mut(&mut self.raw)
            }
        }
    };
    (
        frame
        $(#[$meta:meta])*
        $vis:vis struct $Row:ident, $Vec:ident, $Ref:ident {
            $(
                $(#[$fmeta:meta])*
                $fvis:vis $field:ident : $ty:ty => $cols:ident / $cols_mut:ident
            ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        $vis struct $Row {
            $( $(#[$fmeta])* $fvis $field: $ty, )+
        }

        #[doc = concat!("One row of a `", stringify!($Vec), "`, by reference.")]
        #[derive(Clone, Copy)]
        $vis struct $Ref<'a> {
            $( $fvis $field: &'a $ty, )+
        }

        #[doc = concat!("Zero-stored-allocator arena `", stringify!($Row), "`s, one packed column per field (16 B).")]
        $vis struct $Vec<'a> {
            raw: $crate::FrameSoa<'a, ($($ty,)+)>,
        }

        impl $Row {
            #[doc(hidden)]
            const __SOA_FIELDS: &'static [&'static str] = &[$(stringify!($field)),+];

            #[doc(hidden)]
            #[inline]
            fn __from_columns(($($field,)+): ($($ty,)+)) -> $Row {
                $Row { $($field),+ }
            }

            #[doc(hidden)]
            #[inline]
            fn __into_columns(self) -> ($($ty,)+) {
                let $Row { $($field),+ } = self;
                ($($field,)+)
            }
        }

        impl<'a> $Ref<'a> {
            #[doc(hidden)]
            #[inline]
            fn __from_columns(($($field,)+): ($(&'a $ty,)+)) -> $Ref<'a> {
                $Ref { $($field),+ }
            }
        }

        impl<'a> $Vec<'a> {
            #[inline]
            pub const fn new() -> $Vec<'a> {
                $Vec { raw: $crate::FrameSoa::new() }
            }

            #[inline]
            #[track_caller]
            pub fn with_capacity_in<A: $crate::soa::Allocator>(
                arena: &$crate::BrandedBump<'a, A>,
                capacity: usize,
            ) -> $Vec<'a> {
                $Vec { raw: $crate::FrameSoa::with_capacity_in(arena, capacity) }
            }

            #[inline]
            pub fn try_with_capacity_in<A: $crate::soa::Allocator>(
                arena: &$crate::BrandedBump<'a, A>,
                capacity: usize,
            ) -> ::core::result::Result<$Vec<'a>, $crate::AllocFailure> {
                ::core::result::Result::Ok($Vec {
                    raw: $crate::FrameSoa::try_with_capacity_in(arena, capacity)?,
                })
            }

            #[inline]
            pub fn len(&self) -> usize {
                self.raw.len()
            }

            #[inline]
            pub fn is_empty(&self) -> bool {
                self.raw.is_empty()
            }

            #[inline]
            pub fn capacity(&self) -> usize {
                self.raw.capacity()
            }

            #[inline]
            #[track_caller]
            pub fn reserve<A: $crate::soa::Allocator>(
                &mut self,
                arena: &$crate::BrandedBump<'a, A>,
                additional: usize,
            ) {
                self.raw.reserve(arena, additional);
            }

            #[inline]
            pub fn try_reserve<A: $crate::soa::Allocator>(
                &mut self,
                arena: &$crate::BrandedBump<'a, A>,
                additional: usize,
            ) -> ::core::result::Result<(), $crate::AllocFailure> {
                self.raw.try_reserve(arena, additional)
            }

            #[inline]
            #[track_caller]
            pub fn push<A: $crate::soa::Allocator>(
                &mut self,
                arena: &$crate::BrandedBump<'a, A>,
                row: $Row,
            ) {
                self.raw.push(arena, row.__into_columns());
            }

            #[inline]
            pub fn try_push<A: $crate::soa::Allocator>(
                &mut self,
                arena: &$crate::BrandedBump<'a, A>,
                row: $Row,
            ) -> ::core::result::Result<(), $crate::Refused<$Row>> {
                self.raw.try_push(arena, row.__into_columns()).map_err(|refused| $crate::Refused {
                    value: $Row::__from_columns(refused.value),
                    why: refused.why,
                })
            }

            #[inline]
            pub fn pop(&mut self) -> ::core::option::Option<$Row> {
                self.raw.pop().map($Row::__from_columns)
            }

            #[inline]
            pub fn get(&self, row: usize) -> ::core::option::Option<$Ref<'_>> {
                self.raw.get(row).map($Ref::__from_columns)
            }

            #[track_caller]
            pub fn replace(&mut self, row: usize, new: $Row) -> $Row {
                $Row::__from_columns(self.raw.replace(row, new.__into_columns()))
            }

            #[track_caller]
            pub fn set(&mut self, row: usize, new: $Row) {
                self.raw.set(row, new.__into_columns());
            }

            #[track_caller]
            pub fn remove_swap(&mut self, row: usize) -> $Row {
                $Row::__from_columns(self.raw.remove_swap(row))
            }

            #[track_caller]
            pub fn insert_shift<A: $crate::soa::Allocator>(
                &mut self,
                arena: &$crate::BrandedBump<'a, A>,
                row: usize,
                new: $Row,
            ) {
                self.raw.insert_shift(arena, row, new.__into_columns());
            }

            #[track_caller]
            pub fn remove_shift(&mut self, row: usize) -> $Row {
                $Row::__from_columns(self.raw.remove_shift(row))
            }

            pub fn truncate(&mut self, len: usize) {
                self.raw.truncate(len);
            }

            pub fn clear(&mut self) {
                self.raw.clear();
            }

            pub fn drop_elements(&mut self) {
                self.raw.drop_elements();
            }

            pub fn retain<A: $crate::soa::Allocator>(
                &mut self,
                arena: &$crate::BrandedBump<'a, A>,
                mut keep: impl FnMut($Ref<'_>) -> bool,
            ) {
                self.raw.retain(arena, |rows, row| {
                    rows.get(row).is_some_and(|columns| keep($Ref::__from_columns(columns)))
                });
            }

            pub fn sort_by_key<K: Ord, A: $crate::soa::Allocator>(
                &mut self,
                arena: &$crate::BrandedBump<'a, A>,
                mut key: impl FnMut($Ref<'_>) -> K,
            ) {
                self.raw.sort_by_key(arena, |rows, row| {
                    rows.get(row).map(|columns| key($Ref::__from_columns(columns)))
                });
            }

            pub fn iter(
                &self,
            ) -> impl ::core::iter::DoubleEndedIterator<Item = $Ref<'_>> + ::core::iter::ExactSizeIterator {
                self.raw.iter().map($Ref::__from_columns)
            }

            #[inline]
            pub fn columns(&self) -> ($(&[$ty],)+) {
                self.raw.columns()
            }

            #[inline]
            pub fn columns_mut(&mut self) -> ($(&mut [$ty],)+) {
                self.raw.columns_mut()
            }

            #[inline]
            pub fn as_soa(&self) -> &$crate::FrameSoa<'a, ($($ty,)+)> {
                &self.raw
            }

            #[inline]
            pub fn as_soa_mut(&mut self) -> &mut $crate::FrameSoa<'a, ($($ty,)+)> {
                &mut self.raw
            }

            #[track_caller]
            pub fn from_elem_in<A: $crate::soa::Allocator>(
                arena: &$crate::BrandedBump<'a, A>,
                row: $Row,
                len: usize,
            ) -> $Vec<'a>
            where
                $crate::FrameSoa<'a, ($($ty,)+)>: $crate::raw_soa::FrameCopyRows<'a, ($($ty,)+)>,
            {
                $Vec {
                    raw: <$crate::FrameSoa<'a, ($($ty,)+)> as $crate::raw_soa::FrameCopyRows<'a, ($($ty,)+)>>::from_elem_in(
                        arena,
                        row.__into_columns(),
                        len,
                    ),
                }
            }

            pub fn try_from_elem_in<A: $crate::soa::Allocator>(
                arena: &$crate::BrandedBump<'a, A>,
                row: $Row,
                len: usize,
            ) -> ::core::result::Result<$Vec<'a>, $crate::AllocFailure>
            where
                $crate::FrameSoa<'a, ($($ty,)+)>: $crate::raw_soa::FrameCopyRows<'a, ($($ty,)+)>,
            {
                ::core::result::Result::Ok($Vec {
                    raw: <$crate::FrameSoa<'a, ($($ty,)+)> as $crate::raw_soa::FrameCopyRows<'a, ($($ty,)+)>>::try_from_elem_in(
                        arena,
                        row.__into_columns(),
                        len,
                    )?,
                })
            }

            #[track_caller]
            pub fn resize<A: $crate::soa::Allocator>(
                &mut self,
                arena: &$crate::BrandedBump<'a, A>,
                new_len: usize,
                row: $Row,
            )
            where
                $crate::FrameSoa<'a, ($($ty,)+)>: $crate::raw_soa::FrameCopyRows<'a, ($($ty,)+)>,
            {
                <$crate::FrameSoa<'a, ($($ty,)+)> as $crate::raw_soa::FrameCopyRows<'a, ($($ty,)+)>>::resize(
                    &mut self.raw,
                    arena,
                    new_len,
                    row.__into_columns(),
                );
            }

            pub fn try_resize<A: $crate::soa::Allocator>(
                &mut self,
                arena: &$crate::BrandedBump<'a, A>,
                new_len: usize,
                row: $Row,
            ) -> ::core::result::Result<(), $crate::AllocFailure>
            where
                $crate::FrameSoa<'a, ($($ty,)+)>: $crate::raw_soa::FrameCopyRows<'a, ($($ty,)+)>,
            {
                <$crate::FrameSoa<'a, ($($ty,)+)> as $crate::raw_soa::FrameCopyRows<'a, ($($ty,)+)>>::try_resize(
                    &mut self.raw,
                    arena,
                    new_len,
                    row.__into_columns(),
                )
            }

            $(
                #[doc = concat!("Every row's `", stringify!($field), "`, as one slice.")]
                #[inline]
                pub fn $cols(&self) -> &[$ty] {
                    self.raw.column::<{ $crate::soa::index_of($Row::__SOA_FIELDS, stringify!($field)) }>()
                }

                #[inline]
                pub fn $cols_mut(&mut self) -> &mut [$ty] {
                    self.raw.column_mut::<{ $crate::soa::index_of($Row::__SOA_FIELDS, stringify!($field)) }>()
                }
            )+
        }

        impl Default for $Vec<'_> {
            #[inline]
            fn default() -> Self {
                Self::new()
            }
        }

        impl<'a> core::fmt::Debug for $Vec<'a>
        where
            $crate::FrameSoa<'a, ($($ty,)+)>: core::fmt::Debug,
        {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Debug::fmt(&self.raw, f)
            }
        }

        impl<'__soa, '__arena, '__id> $crate::indexed_soa::BindCol<'__id> for &'__soa $Vec<'__arena> {
            type Output = $crate::indexed_soa::BrandedSoa<'__soa, '__id, ($($ty,)+)>;

            #[inline(always)]
            fn col_len(&self) -> usize {
                self.raw.len()
            }

            #[inline(always)]
            fn bind_to(
                self,
                len: $crate::indexed_soa::BrandedLen<'__id>,
            ) -> ::core::result::Result<Self::Output, $crate::indexed_soa::LenMismatch> {
                len.bind_soa(&self.raw)
            }
        }

        impl<'__soa, '__arena, '__id> $crate::indexed_soa::BindCol<'__id> for &'__soa mut $Vec<'__arena> {
            type Output = $crate::indexed_soa::BrandedSoaMut<'__soa, '__id, ($($ty,)+)>;

            #[inline(always)]
            fn col_len(&self) -> usize {
                self.raw.len()
            }

            #[inline(always)]
            fn bind_to(
                self,
                len: $crate::indexed_soa::BrandedLen<'__id>,
            ) -> ::core::result::Result<Self::Output, $crate::indexed_soa::LenMismatch> {
                len.bind_soa_mut(&mut self.raw)
            }
        }
    };
    (
        $(#[$meta:meta])*
        $vis:vis struct $Row:ident < $lt:lifetime > , $Vec:ident < $lt_vec:lifetime > , $Ref:ident < $lt_ref:lifetime > {
            $(
                $(#[$fmeta:meta])*
                $fvis:vis $field:ident : $ty:ty => $cols:ident / $cols_mut:ident
            ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        $vis struct $Row<$lt> {
            $( $(#[$fmeta])* $fvis $field: $ty, )+
        }

        #[doc = concat!("One row of a `", stringify!($Vec), "`, by reference.")]
        #[derive(Clone, Copy)]
        $vis struct $Ref<'__soa, $lt> {
            $( $fvis $field: &'__soa $ty, )+
        }

        #[doc = concat!("`", stringify!($Row), "`s, one column per field.")]
        $vis struct $Vec<$lt, A: $crate::soa::Allocator> {
            raw: $crate::soa::Soa<($($ty,)+), A>,
        }

        impl<$lt> $Row<$lt> {
            #[doc(hidden)]
            const __SOA_FIELDS: &'static [&'static str] = &[$(stringify!($field)),+];

            #[doc(hidden)]
            #[inline]
            fn __from_columns(($($field,)+): ($($ty,)+)) -> $Row<$lt> {
                $Row { $($field),+ }
            }

            #[doc(hidden)]
            #[inline]
            fn __into_columns(self) -> ($($ty,)+) {
                let $Row { $($field),+ } = self;
                ($($field,)+)
            }
        }

        impl<'__soa, $lt> $Ref<'__soa, $lt> {
            #[doc(hidden)]
            #[inline]
            fn __from_columns(($($field,)+): ($(&'__soa $ty,)+)) -> $Ref<'__soa, $lt> {
                $Ref { $($field),+ }
            }
        }

        impl<$lt, A: $crate::soa::Allocator> $Vec<$lt, A> {
            pub fn new_in(alloc: A) -> $Vec<$lt, A> {
                $Vec { raw: $crate::soa::Soa::new_in(alloc) }
            }

            pub fn with_capacity_in(capacity: usize, alloc: A) -> $Vec<$lt, A> {
                $Vec { raw: $crate::soa::Soa::with_capacity_in(capacity, alloc) }
            }

            pub fn try_with_capacity_in(
                capacity: usize,
                alloc: A,
            ) -> ::core::result::Result<$Vec<$lt, A>, $crate::AllocFailure> {
                ::core::result::Result::Ok($Vec { raw: $crate::soa::Soa::try_with_capacity_in(capacity, alloc)? })
            }

            pub fn len(&self) -> usize {
                self.raw.len()
            }

            pub fn is_empty(&self) -> bool {
                self.raw.is_empty()
            }

            pub fn capacity(&self) -> usize {
                self.raw.capacity()
            }

            pub fn allocator(&self) -> &A {
                self.raw.allocator()
            }

            pub fn reserve(&mut self, additional: usize) {
                self.raw.reserve(additional);
            }

            pub fn try_reserve(&mut self, additional: usize) -> ::core::result::Result<(), $crate::AllocFailure> {
                self.raw.try_reserve(additional)
            }

            pub fn push(&mut self, row: $Row<$lt>) {
                self.raw.push(row.__into_columns());
            }

            pub fn try_push(&mut self, row: $Row<$lt>) -> ::core::result::Result<(), $crate::Refused<$Row<$lt>>> {
                self.raw.try_push(row.__into_columns()).map_err(|refused| $crate::Refused {
                    value: $Row::__from_columns(refused.value),
                    why: refused.why,
                })
            }

            pub fn pop(&mut self) -> Option<$Row<$lt>> {
                self.raw.pop().map($Row::__from_columns)
            }

            pub fn get(&self, row: usize) -> Option<$Ref<'_, $lt>> {
                self.raw.get(row).map($Ref::__from_columns)
            }

            #[track_caller]
            pub fn replace(&mut self, row: usize, new: $Row<$lt>) -> $Row<$lt> {
                $Row::__from_columns(self.raw.replace(row, new.__into_columns()))
            }

            #[track_caller]
            pub fn set(&mut self, row: usize, new: $Row<$lt>) {
                self.raw.set(row, new.__into_columns());
            }

            /// Costs and panics as `Soa::remove_swap`'s.
            #[track_caller]
            pub fn remove_swap(&mut self, row: usize) -> $Row<$lt> {
                $Row::__from_columns(self.raw.remove_swap(row))
            }

            /// Costs and panics as `Soa::insert_shift`'s: linear.
            #[track_caller]
            pub fn insert_shift(&mut self, row: usize, new: $Row<$lt>) {
                self.raw.insert_shift(row, new.__into_columns());
            }

            /// Costs and panics as `Soa::remove_shift`'s: linear.
            #[track_caller]
            pub fn remove_shift(&mut self, row: usize) -> $Row<$lt> {
                $Row::__from_columns(self.raw.remove_shift(row))
            }

            /// Keeps the rows `keep` says yes to; costs and panics as `Soa::retain`'s.
            pub fn retain(&mut self, mut keep: impl FnMut($Ref<'_, $lt>) -> bool) {
                self.raw.retain(|rows, row| {
                    rows.get(row).is_some_and(|columns| keep($Ref::__from_columns(columns)))
                });
            }

            pub fn truncate(&mut self, len: usize) {
                self.raw.truncate(len);
            }

            pub fn clear(&mut self) {
                self.raw.clear();
            }

            pub fn iter(
                &self,
            ) -> impl DoubleEndedIterator<Item = $Ref<'_, $lt>> + ExactSizeIterator {
                self.raw.iter().map($Ref::__from_columns)
            }

            /// Sorts the rows by `key`, stable; costs as `Soa::sort_by_key`'s.
            pub fn sort_by_key<K: Ord>(&mut self, mut key: impl FnMut($Ref<'_, $lt>) -> K) {
                self.raw.sort_by_key(|rows, row| {
                    rows.get(row).map(|columns| key($Ref::__from_columns(columns)))
                });
            }

            /// Every column at once, as a tuple of shared slices.
            #[inline]
            pub fn columns(&self) -> ($(&[$ty],)+) {
                self.raw.columns()
            }

            /// Every column at once, as a tuple of disjoint mutable slices.
            #[inline]
            pub fn columns_mut(&mut self) -> ($(&mut [$ty],)+) {
                self.raw.columns_mut()
            }

            /// The vector underneath, for what the names do not cover.
            pub fn as_soa(&self) -> &$crate::soa::Soa<($($ty,)+), A> {
                &self.raw
            }

            /// The vector underneath, by mutable reference, for what the names do not cover.
            pub fn as_soa_mut(&mut self) -> &mut $crate::soa::Soa<($($ty,)+), A> {
                &mut self.raw
            }

            $(
                #[doc = concat!("Every row's `", stringify!($field), "`, as one slice.")]
                pub fn $cols(&self) -> &[$ty] {
                    self.raw.column::<{ $crate::soa::index_of(<$Row<'static>>::__SOA_FIELDS, stringify!($field)) }>()
                }

                pub fn $cols_mut(&mut self) -> &mut [$ty] {
                    self.raw.column_mut::<{ $crate::soa::index_of(<$Row<'static>>::__SOA_FIELDS, stringify!($field)) }>()
                }
            )+
        }

        impl<$lt, A: $crate::soa::Allocator> Clone for $Vec<$lt, A>
        where
            $crate::soa::Soa<($($ty,)+), A>: Clone,
        {
            /// Allocates from the collection's own allocator: prefer `clone_in`.
            fn clone(&self) -> $Vec<$lt, A> {
                $Vec { raw: <$crate::soa::Soa<($($ty,)+), A> as ::core::clone::Clone>::clone(&self.raw) }
            }
        }

        impl<$lt, A: $crate::soa::Allocator> $Vec<$lt, A> {
            /// `len` copies of `row` in `alloc`, as [`Soa::from_elem_in`]($crate::soa::Soa::from_elem_in).
            #[track_caller]
            pub fn from_elem_in(row: $Row<$lt>, len: usize, alloc: A) -> $Vec<$lt, A>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::soa::CopyRows<($($ty,)+), A>,
            {
                $Vec {
                    raw: <$crate::soa::Soa<($($ty,)+), A> as $crate::soa::CopyRows<($($ty,)+), A>>::from_elem_in(
                        row.__into_columns(),
                        len,
                        alloc,
                    ),
                }
            }

            /// Fallible form of `from_elem_in`, as [`Soa::try_from_elem_in`]($crate::soa::Soa::try_from_elem_in).
            pub fn try_from_elem_in(
                row: $Row<$lt>,
                len: usize,
                alloc: A,
            ) -> ::core::result::Result<$Vec<$lt, A>, $crate::AllocFailure>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::soa::CopyRows<($($ty,)+), A>,
            {
                ::core::result::Result::Ok($Vec {
                    raw: <$crate::soa::Soa<($($ty,)+), A> as $crate::soa::CopyRows<($($ty,)+), A>>::try_from_elem_in(
                        row.__into_columns(),
                        len,
                        alloc,
                    )?,
                })
            }

            /// Makes the length `new_len`, as [`Soa::resize`]($crate::soa::Soa::resize).
            #[track_caller]
            pub fn resize(&mut self, new_len: usize, row: $Row<$lt>)
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::soa::CopyRows<($($ty,)+), A>,
            {
                <$crate::soa::Soa<($($ty,)+), A> as $crate::soa::CopyRows<($($ty,)+), A>>::resize(
                    &mut self.raw,
                    new_len,
                    row.__into_columns(),
                );
            }

            /// Fallible form of `resize`, as [`Soa::try_resize`]($crate::soa::Soa::try_resize).
            pub fn try_resize(
                &mut self,
                new_len: usize,
                row: $Row<$lt>,
            ) -> ::core::result::Result<(), $crate::AllocFailure>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::soa::CopyRows<($($ty,)+), A>,
            {
                <$crate::soa::Soa<($($ty,)+), A> as $crate::soa::CopyRows<($($ty,)+), A>>::try_resize(
                    &mut self.raw,
                    new_len,
                    row.__into_columns(),
                )
            }

            /// A copy in another allocator, as [`Soa::try_clone_in`]($crate::soa::Soa::try_clone_in).
            pub fn try_clone_in<B: $crate::soa::Allocator>(
                &self,
                alloc: B,
            ) -> ::core::result::Result<$Vec<$lt, B>, $crate::AllocFailure>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::make::CloneIn<B, In = $crate::soa::Soa<($($ty,)+), B>>,
            {
                ::core::result::Result::Ok($Vec { raw: $crate::make::CloneIn::try_clone_in(&self.raw, alloc)? })
            }

            /// A copy in another allocator, as [`Soa::clone_in`]($crate::soa::Soa::clone_in).
            #[track_caller]
            pub fn clone_in<B: $crate::soa::Allocator>(&self, alloc: B) -> $Vec<$lt, B>
            where
                $crate::soa::Soa<($($ty,)+), A>: $crate::make::CloneIn<B, In = $crate::soa::Soa<($($ty,)+), B>>,
            {
                $Vec { raw: $crate::make::CloneIn::clone_in(&self.raw, alloc) }
            }
        }

        impl<$lt, A: $crate::soa::Allocator> core::fmt::Debug for $Vec<$lt, A>
        where
            $crate::soa::Soa<($($ty,)+), A>: core::fmt::Debug,
        {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Debug::fmt(&self.raw, f)
            }
        }

        impl<'__soa, '__id, $lt, A: $crate::soa::Allocator> $crate::indexed_soa::BindCol<'__id>
            for &'__soa $Vec<$lt, A>
        {
            type Output = $crate::indexed_soa::BrandedSoa<'__soa, '__id, ($($ty,)+)>;

            #[inline(always)]
            fn col_len(&self) -> usize {
                self.raw.len()
            }

            #[inline(always)]
            fn bind_to(
                self,
                len: $crate::indexed_soa::BrandedLen<'__id>,
            ) -> ::core::result::Result<Self::Output, $crate::indexed_soa::LenMismatch> {
                len.bind_soa(&self.raw)
            }
        }

        impl<'__soa, '__id, $lt, A: $crate::soa::Allocator> $crate::indexed_soa::BindCol<'__id>
            for &'__soa mut $Vec<$lt, A>
        {
            type Output = $crate::indexed_soa::BrandedSoaMut<'__soa, '__id, ($($ty,)+)>;

            #[inline(always)]
            fn col_len(&self) -> usize {
                self.raw.len()
            }

            #[inline(always)]
            fn bind_to(
                self,
                len: $crate::indexed_soa::BrandedLen<'__id>,
            ) -> ::core::result::Result<Self::Output, $crate::indexed_soa::LenMismatch> {
                len.bind_soa_mut(&mut self.raw)
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Inline, testing::Counting};

    soa! {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        struct Entry, Entries, EntryRef {
            big: u64 => bigs / bigs_mut,
            tag: u8 => tags / tags_mut,
            unit: () => units / units_mut,
        }
    }

    soa! {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        struct Named<'a>, Nameds<'a>, NamedRef<'a> {
            name: &'a str => names / names_mut,
            weight: u32 => weights / weights_mut,
        }
    }

    #[test]
    fn growth_keeps_moved_rows_when_freeing_the_old_block_panics() {
        let alloc = Counting::new(crate::testing::TestHeap);
        let mut rows = Soa::new_in(&alloc);
        rows.push((11u64, 3u8));
        rows.push((22, 4));
        let old_cap = rows.capacity();
        crate::plant::expect_unwind_after_free(|| rows.try_reserve(old_cap));
        assert!(rows.capacity() > old_cap);
        assert_eq!(rows.column::<0>(), &[11, 22]);
        assert_eq!(rows.column::<1>(), &[3, 4]);
        rows.push((33, 5));
        assert_eq!(rows.pop(), Some((33, 5)));
        drop(rows);
        alloc.assert_empty();
    }

    #[test]
    fn cap_soa_resize_sort_and_retain_share_one_live_slab() {
        let counting = Counting::new(crate::testing::heap().alloc());
        let erased = crate::Erased::new(&counting);
        with alloc = erased.handle() {
            let mut rows = crate::cap::Soa::from_elem((2u8, 0u32), 2);
            rows.resize(5, (1, 0));
            rows.column_mut::<1>().copy_from_slice(&[0, 1, 2, 3, 4]);
            rows.sort_by_key(|table, row| table.column::<0>()[row]);
            assert_eq!(rows.column::<1>(), &[2, 3, 4, 0, 1]);
            rows.retain(|table, row| table.column::<1>()[row] % 2 == 0);
            assert_eq!(rows.column::<1>(), &[2, 4, 0]);
            assert_eq!(counting.live(), 1);
            let mut order = 0;
            rows.clear_with(|(_, id)| order = 10 * order + id);
            assert_eq!(order, 42);
            assert!(rows.is_empty());
            rows.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn soa_from_elem_in_and_resize_basic_and_zst() {
        let alloc = Counting::new(crate::testing::heap().alloc());
        {
            // Empty `from_elem_in` allocates nothing.
            let empty: Soa<(u64, u32, u8), _> = Soa::from_elem_in((1, 2, 3), 0, &alloc);
            assert!(empty.is_empty());
            assert_eq!(alloc.allocations(), 0);

            // Non-empty `from_elem_in` allocates one block and fills every column.
            let mut soa: Soa<(u64, u32, (), u8), _> = Soa::from_elem_in((42, 7, (), 0xAB), 6, &alloc);
            assert_eq!(soa.len(), 6);
            assert_eq!(alloc.live(), 1);
            assert_eq!(soa.column::<0>(), &[42; 6]);
            assert_eq!(soa.column::<1>(), &[7; 6]);
            assert_eq!(soa.column::<2>().len(), 6);
            assert_eq!(soa.column::<3>(), &[0xAB; 6]);

            // Grow via `resize`.
            soa.resize(10, (99, 13, (), 0xCD));
            assert_eq!(soa.len(), 10);
            assert_eq!(&soa.column::<0>()[..6], &[42; 6]);
            assert_eq!(&soa.column::<0>()[6..], &[99; 4]);
            assert_eq!(&soa.column::<1>()[..6], &[7; 6]);
            assert_eq!(&soa.column::<1>()[6..], &[13; 4]);
            assert_eq!(&soa.column::<3>()[..6], &[0xAB; 6]);
            assert_eq!(&soa.column::<3>()[6..], &[0xCD; 4]);

            // Shrink via `resize`.
            soa.resize(3, (0, 0, (), 0));
            assert_eq!(soa.len(), 3);
            assert_eq!(soa.column::<0>(), &[42; 3]);
            assert_eq!(soa.column::<1>(), &[7; 3]);
            assert_eq!(soa.column::<3>(), &[0xAB; 3]);

            // Pure-ZST `from_elem_in` and `resize` never allocate.
            let allocs_before = alloc.allocations();
            let mut zst: Soa<((), [u64; 0]), _> = Soa::from_elem_in(((), []), 1000, &alloc);
            assert_eq!(zst.len(), 1000);
            zst.resize(2500, ((), []));
            assert_eq!(zst.len(), 2500);
            zst.resize(10, ((), []));
            assert_eq!(zst.len(), 10);
            assert_eq!(alloc.allocations(), allocs_before);
        }
        assert!(alloc.check().is_ok());

        // Fallible `try_from_elem_in` / `try_resize` fail cleanly on a small `Inline`.
        let tiny = Inline::<64>::new();
        let err = Soa::<(u64, u64), _>::try_from_elem_in((1, 2), 64, &tiny);
        assert!(err.is_err());

        let mut ok_soa = Soa::<(u32, u32), _>::from_elem_in((1, 2), 1, &tiny);
        assert!(ok_soa.try_resize(100, (3, 4)).is_err());
        assert_eq!(ok_soa.len(), 1);
        assert_eq!(ok_soa.column::<0>(), &[1]);
        assert_eq!(ok_soa.column::<1>(), &[2]);
    }

    #[test]
    fn aligned_zst_columns_stay_aligned_across_growth() {
        #[repr(align(256))]
        struct Marker;

        let mut owned: Soa<(u8, Marker, u64), _> = Soa::new_in(crate::testing::heap().alloc());
        crate::testing::with_arena(|arena| {
            let mut frame: crate::FrameSoa<'_, (u8, Marker, u64)> = crate::FrameSoa::new();
            for len in 0..=9 {
                for (bytes, markers, words) in [owned.columns_mut(), frame.columns_mut()] {
                    assert_eq!((markers.as_ptr() as usize) % align_of::<Marker>(), 0);
                    assert_eq!(markers.len(), len);
                    if len > 0 {
                        bytes[len - 1] += 1;
                        words[len - 1] += 2;
                        assert_eq!(bytes[0], 4);
                        assert_eq!(words[0], 7);
                    }
                }
                owned.push((3, Marker, 5));
                frame.push(&arena, (3, Marker, 5));
            }
        });
    }

    #[test]
    fn soa_columns_and_columns_mut_simultaneous_disjoint_borrows() {
        let arena = Inline::<1024>::new();
        let mut soa: Soa<(u8, u64, (), u16), _> = Soa::from_elem_in((1, 10, (), 100), 5, &arena);
        {
            let (bytes, words, units, halves) = soa.columns_mut();
            assert_eq!(bytes.len(), 5);
            assert_eq!(words.len(), 5);
            assert_eq!(units.len(), 5);
            assert_eq!(halves.len(), 5);
            for i in 0..5 {
                bytes[i] = u8::try_from(i).unwrap_or(0);
                words[i] += u64::try_from(i).unwrap_or(0) * 10;
                halves[i] += u16::try_from(i).unwrap_or(0);
            }
        }
        let (bytes, words, units, halves) = soa.columns();
        assert_eq!(bytes, &[0, 1, 2, 3, 4]);
        assert_eq!(words, &[10, 20, 30, 40, 50]);
        assert_eq!(units.len(), 5);
        assert_eq!(halves, &[100, 101, 102, 103, 104]);
    }

    #[test]
    fn soa_macro_from_elem_resize_columns_mut_and_lifetime_param() {
        let arena = Inline::<2048>::new();
        let mut entries = Entries::from_elem_in(Entry { big: 5, tag: 1, unit: () }, 4, &arena);
        assert_eq!(entries.len(), 4);
        assert_eq!(entries.bigs(), &[5, 5, 5, 5]);
        assert_eq!(entries.tags(), &[1, 1, 1, 1]);

        entries.resize(6, Entry { big: 9, tag: 2, unit: () });
        assert_eq!(entries.bigs(), &[5, 5, 5, 5, 9, 9]);
        assert_eq!(entries.tags(), &[1, 1, 1, 1, 2, 2]);

        {
            let (bigs, tags, units) = entries.columns_mut();
            assert_eq!(units.len(), 6);
            for i in 0..6 {
                bigs[i] += u64::from(tags[i]);
                tags[i] *= 10;
            }
        }
        assert_eq!(entries.bigs(), &[6, 6, 6, 6, 11, 11]);
        assert_eq!(entries.tags(), &[10, 10, 10, 10, 20, 20]);

        // Lifetime-parameterized `soa!` works with `from_elem_in`, `resize`, `columns_mut`,
        // `get`, `iter`, `sort_by_key`, and `retain`.
        let label = "alpha";
        let other = "beta";
        let mut named = Nameds::from_elem_in(Named { name: label, weight: 10 }, 2, &arena);
        named.resize(4, Named { name: other, weight: 3 });
        {
            let (names, weights) = named.columns_mut();
            names[0] = "gamma";
            weights[0] = 20;
            weights[1] = 1;
        }
        named.sort_by_key(|r| *r.weight);
        assert_eq!(named.names(), &["alpha", "beta", "beta", "gamma"]);
        assert_eq!(named.weights(), &[1, 3, 3, 20]);
        named.retain(|r| *r.weight >= 3);
        assert_eq!(named.names(), &["beta", "beta", "gamma"]);
        assert_eq!(named.get(2).map(|r| (*r.name, *r.weight)), Some(("gamma", 20)));
    }

    #[test]
    fn soa_macro_binds_directly_in_with_soa_cols_with_bit_col() {
        let inline = Inline::<2048>::new();
        let erased = crate::Erased::new(&inline);
        let arena = crate::Arena::of_frame(&erased);
        let mut entries = Entries::from_elem_in(Entry { big: 10, tag: 2, unit: () }, 5, &inline);
        let mut active = with alloc = arena.alloc() { crate::cap::BitCol::from_elem(false, 5) };

        let updated = with_soa_cols!(
            |len|
            mut es = &mut entries,
            mut act = &mut active
            => {
                let (mut bigs, mut tags, _units) = es.columns_mut();
                for i in len.iter() {
                    let is_odd = (i.raw() & 1) == 1;
                    act.set(i, is_odd);
                    if act.get(i) {
                        bigs[i] += u64::from(i.raw());
                        tags[i] = u8::try_from(i.raw()).unwrap_or(0);
                    }
                }
                len.len()
            }
        );
        assert_eq!(updated, Ok(5));
        assert_eq!(entries.bigs(), &[10, 11, 10, 13, 10]);
        assert_eq!(entries.tags(), &[2, 1, 2, 3, 2]);

        let active_sum = with_soa_cols!(
            |len|
            es = &entries,
            act = &active
            => {
                let (bigs, tags, _units) = es.columns();
                let mut sum = 0u64;
                for i in act.iter_ones() {
                    sum += bigs[i] + u64::from(tags[i]);
                }
                let _ = len;
                sum
            }
        );
        // Active rows: 1 (11 + 1 = 12) and 3 (13 + 3 = 16) => 28.
        assert_eq!(active_sum, Ok(28));
        crate::DropWith::drop_with(active, arena);

        // Lifetime-parameterized `soa!` also binds directly in `with_soa_cols!`.
        let mut named = Nameds::from_elem_in(Named { name: "x", weight: 5 }, 3, &inline);
        let total_w = with_soa_cols!(
            |len|
            mut ns = &mut named
            => {
                let (_names, mut weights) = ns.columns_mut();
                let mut acc = 0u32;
                for i in len.iter() {
                    weights[i] += i.raw();
                    acc += weights[i];
                }
                acc
            }
        );
        assert_eq!(total_w, Ok(5 + 6 + 7));
        assert_eq!(named.weights(), &[5, 6, 7]);
    }

    #[test]
    fn empty_zst_and_aligned_zst_clone_sort_and_drop_soundness() {
        #[repr(align(256))]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        struct AlignedZst;

        let counting = Counting::new(crate::testing::heap().alloc());
        {
            // Empty non-ZST clone must not pass aliased dangling pointers or allocate.
            let empty: Soa<(u64, u8), _> = Soa::new_in(&counting);
            let empty_copy = empty.clone();
            assert!(empty_copy.is_empty());
            assert_eq!(counting.allocations(), 0);

            // All-ZST clone preserves length with zero allocations.
            let mut all_zst: Soa<(AlignedZst, ()), _> = Soa::new_in(&counting);
            all_zst.push((AlignedZst, ()));
            all_zst.push((AlignedZst, ()));
            let zst_copy = all_zst.clone();
            assert_eq!(zst_copy.len(), 2);
            assert_eq!((zst_copy.column::<0>().as_ptr() as usize) % align_of::<AlignedZst>(), 0);
            assert_eq!(counting.allocations(), 0);

            // Mixed over-aligned ZST + non-ZST grow, clone, sort_by_key, and retain.
            let mut mixed: Soa<(u8, AlignedZst, u64), _> = Soa::new_in(&counting);
            mixed.push((3, AlignedZst, 30));
            mixed.push((1, AlignedZst, 10));
            mixed.push((2, AlignedZst, 20));
            let mut cloned = mixed.clone();
            cloned.sort_by_key(|table, row| table.column::<0>()[row]);
            assert_eq!(cloned.column::<0>(), &[1, 2, 3]);
            assert_eq!(cloned.column::<2>(), &[10, 20, 30]);
            assert_eq!((cloned.column::<1>().as_ptr() as usize) % align_of::<AlignedZst>(), 0);
            cloned.retain(|table, row| table.column::<0>()[row] != 2);
            assert_eq!(cloned.column::<0>(), &[1, 3]);
            assert_eq!(cloned.column::<2>(), &[10, 30]);
        }
        counting.assert_empty();
    }

    #[test]
    fn multi_column_drop_and_retain_panic_unwind_cleanly() {
        use core::cell::Cell;
        use std::panic::{AssertUnwindSafe, catch_unwind};

        struct CountDrop<'a> {
            drops: &'a Cell<usize>,
            panic: bool,
        }

        impl Drop for CountDrop<'_> {
            fn drop(&mut self) {
                self.drops.set(self.drops.get() + 1);
                if self.panic {
                    panic!("injected column drop panic");
                }
            }
        }

        let counting = Counting::new(crate::testing::heap().alloc());
        let col0_drops = Cell::new(0usize);
        let col1_drops = Cell::new(0usize);

        // Panic in one column's Drop during Soa::drop still drops sibling columns and frees slab.
        {
            let mut soa = Soa::new_in(&counting);
            soa.push((
                CountDrop { drops: &col0_drops, panic: false },
                CountDrop { drops: &col1_drops, panic: false },
            ));
            soa.push((
                CountDrop { drops: &col0_drops, panic: false },
                CountDrop { drops: &col1_drops, panic: true },
            ));
            soa.push((
                CountDrop { drops: &col0_drops, panic: false },
                CountDrop { drops: &col1_drops, panic: false },
            ));
            assert!(catch_unwind(AssertUnwindSafe(move || drop(soa))).is_err());
        }
        assert_eq!(col0_drops.get(), 3);
        assert_eq!(col1_drops.get(), 3);
        counting.assert_empty();

        // Panic during retain compacts unseen rows and drops every row exactly once.
        col0_drops.set(0);
        col1_drops.set(0);
        {
            let mut soa = Soa::new_in(&counting);
            soa.push((
                CountDrop { drops: &col0_drops, panic: false },
                CountDrop { drops: &col1_drops, panic: false },
            ));
            soa.push((
                CountDrop { drops: &col0_drops, panic: true },
                CountDrop { drops: &col1_drops, panic: false },
            ));
            soa.push((
                CountDrop { drops: &col0_drops, panic: false },
                CountDrop { drops: &col1_drops, panic: false },
            ));
            assert!(catch_unwind(AssertUnwindSafe(|| {
                soa.retain(|_, row| row != 1);
            }))
            .is_err());
            assert_eq!(soa.len(), 2);
            assert_eq!(col0_drops.get(), 1);
            assert_eq!(col1_drops.get(), 1);
            drop(soa);
        }
        assert_eq!(col0_drops.get(), 3);
        assert_eq!(col1_drops.get(), 3);
        counting.assert_empty();
    }

    #[test]
    fn may_dangle_allows_non_drop_ref_rows_to_drop_after_referent() {
        let counting = Counting::new(crate::testing::heap().alloc());
        {
            let mut soa: Soa<(&u32, u8), _> = Soa::new_in(&counting);
            let value = 42u32;
            soa.push((&value, 7));
            assert_eq!(soa.column::<0>()[0], &42);
            // `value` drops before `soa`; `#[may_dangle]` permits `Soa::drop` since `&u32` has no drop glue.
        }
        counting.assert_empty();

        crate::testing::with_arena(|arena| {
            let mut frame: crate::FrameSoa<'_, (&u32, u8)> = crate::FrameSoa::new();
            let value = 99u32;
            frame.push(&arena, (&value, 3));
            assert_eq!(frame.column::<0>()[0], &99);
        });
    }
}
