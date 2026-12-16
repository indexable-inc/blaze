//! [`FrameTexts`] and [`FrameLists`]: many short strings, and many short rows, as one buffer and
//! one array of `u32` ends in an arena, holding no allocator (`UNMANAGED-RULES` section 2:
//! "`Vec<String>`, `Vec<Vec<T>>`"): at most `u32::MAX` bytes or items (refused with
//! `CapacityOverflow`), sharing `texts::Iter` and `lists::Iter` (one home each); a method that
//! may grow takes the arena first (`texts.push(&arena, "a")`). Nothing frees, grows or shrinks
//! through the arena (`Arena`'s point 1); dropping one drops the items.
//!
//! **Size.** 32 bytes: two arena vectors with `u32` indices.

use core::{mem, str};

use crate::{
    brand::Arena,
    error::AllocFailure,
    indexed_vec::FrameVecIdx,
    vec::out_of_bounds,
};

/// The type named in a refusal of [`FrameTexts`], saying the limit.
const TEXTS: &str = "FrameTexts bytes (ends are u32: at most u32::MAX bytes)";
/// The type named in a refusal of [`FrameLists`], saying the limit.
const LISTS: &str = "FrameLists items (row ends are u32: at most u32::MAX items)";

/// `len + additional` as an end, or the refusal naming `what`.
fn end_of(what: &'static str, len: usize, additional: usize) -> Result<u32, AllocFailure> {
    len.checked_add(additional)
        .and_then(|end| u32::try_from(end).ok())
        .ok_or(AllocFailure::CapacityOverflow { what, len, additional })
}

/// Strings end to end in one buffer in the arena borrowed for `'a`, in push order.
///
/// Invariant: `ends` is non-decreasing, its last is `bytes.len()`, and each run between two
/// ends is UTF-8.
pub struct FrameTexts<'a> {
    bytes: FrameVecIdx<'a, u8, u32>,
    ends: FrameVecIdx<'a, u32, u32>,
}

impl<'a> FrameTexts<'a> {
    /// No strings: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameTexts<'a> {
        FrameTexts { bytes: FrameVecIdx::new(), ends: FrameVecIdx::new() }
    }

    /// Room for `count` strings of `bytes` bytes in all.
    pub fn try_with_capacity_in(arena: &Arena<'a>, count: usize, bytes: usize) -> Result<FrameTexts<'a>, AllocFailure> {
        Ok(FrameTexts {
            bytes: FrameVecIdx::try_with_capacity_in(arena, bytes)?,
            ends: FrameVecIdx::try_with_capacity_in(arena, count)?,
        })
    }

    /// The number of strings.
    #[inline]
    pub fn len(&self) -> usize {
        self.ends.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    /// Every string's bytes end to end, UTF-8 in each run.
    #[inline]
    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Where each string ends in [`FrameTexts::bytes`].
    #[inline]
    pub fn ends(&self) -> &[u32] {
        self.ends.as_slice()
    }

    fn start(&self, i: usize) -> usize {
        if i == 0 { 0 } else { self.ends[i - 1] as usize }
    }

    pub fn get(&self, i: usize) -> Option<&str> {
        let end = *self.ends.get(i)? as usize;
        let run = &self.bytes[self.start(i)..end];
        // SAFETY: every run between two ends was pushed from a `&str`.
        Some(unsafe { str::from_utf8_unchecked(run) })
    }

    /// String `i`.
    ///
    /// # Panics
    ///
    /// When `i >= len()`.
    #[track_caller]
    pub fn text(&self, i: usize) -> &str {
        match self.get(i) {
            Some(text) => text,
            None => out_of_bounds("FrameTexts::text", i, self.len()),
        }
    }

    /// [`FrameTexts::push`], or the refusal with the texts as they were.
    pub fn try_push(&mut self, arena: &Arena<'a>, text: &str) -> Result<usize, AllocFailure> {
        let end = end_of(TEXTS, self.bytes.len(), text.len())?;
        self.ends.try_reserve(arena, 1)?;
        self.bytes.try_extend_from_slice(arena, text.as_bytes())?;
        let i = self.ends.len();
        if self.ends.try_push(arena, end).is_err() {
            unreachable!("FrameTexts: the end's room was reserved before the bytes");
        }
        Ok(i)
    }

    /// Pushes `text`; its index. A refusing arena panics naming it.
    #[track_caller]
    pub fn push(&mut self, arena: &Arena<'a>, text: &str) -> usize {
        match self.try_push(arena, text) {
            Ok(i) => i,
            Err(failure) => arena.fail(failure),
        }
    }

    /// Takes the last string off; `false` when there is none.
    pub fn pop(&mut self) -> bool {
        if self.ends.pop().is_none() {
            return false;
        }
        let start = self.ends.last().map_or(0, |end| *end as usize);
        self.bytes.truncate(start);
        true
    }

    pub fn clear(&mut self) {
        self.bytes.clear();
        self.ends.clear();
    }

    /// The strings, in push order.
    #[inline]
    pub fn iter(&self) -> crate::texts::Iter<'_> {
        crate::texts::Iter::new(self.bytes.as_slice(), self.ends.as_slice())
    }
}

impl Default for FrameTexts<'_> {
    #[inline]
    fn default() -> Self {
        FrameTexts::new()
    }
}

impl core::fmt::Debug for FrameTexts<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// Rows of `T` end to end in one buffer in the arena borrowed for `'a`, in push order: the flat
/// form of `Vec<Vec<T>>`.
///
/// Invariant: `ends` is non-decreasing and its last is `items.len()`.
pub struct FrameLists<'a, T> {
    items: FrameVecIdx<'a, T, u32>,
    ends: FrameVecIdx<'a, u32, u32>,
}

impl<'a, T> FrameLists<'a, T> {
    /// No rows: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameLists<'a, T> {
        FrameLists { items: FrameVecIdx::new(), ends: FrameVecIdx::new() }
    }

    /// Room for `rows` rows of `items` items in all.
    pub fn try_with_capacity_in(arena: &Arena<'a>, rows: usize, items: usize) -> Result<FrameLists<'a, T>, AllocFailure> {
        Ok(FrameLists {
            items: FrameVecIdx::try_with_capacity_in(arena, items)?,
            ends: FrameVecIdx::try_with_capacity_in(arena, rows)?,
        })
    }

    /// [`FrameLists::try_with_capacity_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn with_capacity_in(arena: &Arena<'a>, rows: usize, items: usize) -> FrameLists<'a, T> {
        match Self::try_with_capacity_in(arena, rows, items) {
            Ok(lists) => lists,
            Err(failure) => arena.fail(failure),
        }
    }

    /// The number of rows.
    #[inline]
    pub fn len(&self) -> usize {
        self.ends.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    /// Total number of items across all rows.
    #[inline]
    pub fn items_len(&self) -> usize {
        self.items.len()
    }

    /// Every row's items end to end.
    #[inline]
    pub fn items(&self) -> &[T] {
        self.items.as_slice()
    }

    /// Every row's items end to end, mutable in place (row boundaries stay fixed).
    #[inline]
    pub fn items_mut(&mut self) -> &mut [T] {
        self.items.as_mut_slice()
    }

    /// Where each row ends in [`FrameLists::items`].
    #[inline]
    pub fn ends(&self) -> &[u32] {
        self.ends.as_slice()
    }

    fn start(&self, row: usize) -> usize {
        if row == 0 { 0 } else { self.ends[row - 1] as usize }
    }

    pub fn get(&self, row: usize) -> Option<&[T]> {
        let end = *self.ends.get(row)? as usize;
        Some(&self.items[self.start(row)..end])
    }

    pub fn get_mut(&mut self, row: usize) -> Option<&mut [T]> {
        let end = *self.ends.get(row)? as usize;
        let start = self.start(row);
        Some(&mut self.items[start..end])
    }

    /// Row `row`.
    ///
    /// # Panics
    ///
    /// When `row >= len()`.
    #[track_caller]
    pub fn row(&self, row: usize) -> &[T] {
        match self.get(row) {
            Some(items) => items,
            None => out_of_bounds("FrameLists::row", row, self.len()),
        }
    }

    /// Row `row`, mutable in place.
    ///
    /// # Panics
    ///
    /// When `row >= len()`.
    #[track_caller]
    pub fn row_mut(&mut self, row: usize) -> &mut [T] {
        if row >= self.len() {
            out_of_bounds("FrameLists::row_mut", row, self.len());
        }
        let start = self.start(row);
        let end = self.ends[row] as usize;
        &mut self.items[start..end]
    }

    /// Appends a row cloned from `slice`, returning its row index; leaves `self` unchanged on
    /// refusal or `u32` end overflow.
    pub fn try_push_slice(&mut self, arena: &Arena<'a>, slice: &[T]) -> Result<usize, AllocFailure>
    where
        T: Clone,
    {
        let start = self.items.len();
        let end = end_of(LISTS, start, slice.len())?;
        self.ends.try_reserve(arena, 1)?;
        self.items.try_extend_from_slice(arena, slice)?;
        let row = self.ends.len();
        if self.ends.try_push(arena, end).is_err() {
            self.items.truncate(start);
            unreachable!("FrameLists: the row end's room was reserved before the slice");
        }
        Ok(row)
    }

    /// [`FrameLists::try_push_slice`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn push_slice(&mut self, arena: &Arena<'a>, slice: &[T]) -> usize
    where
        T: Clone,
    {
        match self.try_push_slice(arena, slice) {
            Ok(row) => row,
            Err(failure) => arena.fail(failure),
        }
    }

    /// [`FrameLists::push_row`], or the refusal with the lists as they were (the items the
    /// iterator gave dropped). A panic in `items` also leaves them as they were.
    pub fn try_push_row(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = T>) -> Result<usize, AllocFailure> {
        /// Cuts the items back to the row's start unless the row was closed.
        struct Cut<'v, 'a, T> {
            items: &'v mut FrameVecIdx<'a, T, u32>,
            start: usize,
        }
        impl<T> Drop for Cut<'_, '_, T> {
            fn drop(&mut self) {
                self.items.truncate(self.start);
            }
        }
        self.ends.try_reserve(arena, 1)?;
        let start = self.items.len();
        let cut = Cut { items: &mut self.items, start };
        cut.items.try_extend(arena, items)?;
        let end = end_of(LISTS, start, cut.items.len() - start)?;
        mem::forget(cut);
        let row = self.ends.len();
        if self.ends.try_push(arena, end).is_err() {
            unreachable!("FrameLists: the row end's room was reserved before the items");
        }
        Ok(row)
    }

    /// Pushes a row of `items`; its index. A refusing arena panics naming it.
    #[track_caller]
    pub fn push_row(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = T>) -> usize {
        match self.try_push_row(arena, items) {
            Ok(row) => row,
            Err(failure) => arena.fail(failure),
        }
    }

    /// Takes the last row's items off; `false` when there are no rows.
    pub fn pop_row(&mut self) -> bool {
        if self.ends.pop().is_none() {
            return false;
        }
        #[cfg(test)]
        if crate::plant::on(crate::plant::Plant::FrameListsPopKeepsItems) {
            return true;
        }
        let start = self.ends.last().map_or(0, |end| *end as usize);
        self.items.truncate(start);
        true
    }

    pub fn clear(&mut self) {
        // A panicking item destructor must leave no rows pointing into the cleared buffer.
        self.ends.clear();
        self.items.clear();
    }

    /// The rows, in push order.
    #[inline]
    pub fn iter(&self) -> crate::lists::Iter<'_, T> {
        crate::lists::Iter::over(self.items.as_slice(), self.ends.as_slice())
    }
}

impl<T> Default for FrameLists<'_, T> {
    #[inline]
    fn default() -> Self {
        FrameLists::new()
    }
}

impl<'b, T> IntoIterator for &'b FrameLists<'_, T> {
    type Item = &'b [T];
    type IntoIter = crate::lists::Iter<'b, T>;

    #[inline]
    fn into_iter(self) -> crate::lists::Iter<'b, T> {
        self.iter()
    }
}

impl<T: PartialEq> PartialEq<FrameLists<'_, T>> for FrameLists<'_, T> {
    #[inline]
    fn eq(&self, other: &FrameLists<'_, T>) -> bool {
        self.ends.as_slice() == other.ends.as_slice()
            && self.items.as_slice() == other.items.as_slice()
    }
}

impl<T: Eq> Eq for FrameLists<'_, T> {}

impl<T: core::fmt::Debug> core::fmt::Debug for FrameLists<'_, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<FrameTexts<'static>>() == 32);
    assert!(size_of::<FrameLists<'static, u64>>() == 32);
};

#[cfg(test)]
#[test]
fn clear_detaches_rows_before_panicking_item_drop() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use crate::{
        BrandedAlloc, UnmanagedLists,
        testing::{TestArena, TestArenaOpts, TestHeap},
        with_brand,
    };

    struct PanicOnDrop;
    impl Drop for PanicOnDrop {
        fn drop(&mut self) {
            panic!("injected item drop panic");
        }
    }

    let storage = TestArena::new(TestArenaOpts { chunk: 1024 });
    let arena = storage.arena();
    let mut frame = FrameLists::new();
    frame.push_row(&arena, [PanicOnDrop]);
    assert!(catch_unwind(AssertUnwindSafe(|| frame.clear())).is_err());
    assert_eq!(frame.len(), 0);
    assert_eq!(frame.items_len(), 0);
    assert!(frame.iter().next().is_none());
    drop(frame);

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(TestHeap, brand);
        let mut lists = UnmanagedLists::new();
        lists.push_row(&alloc, [PanicOnDrop]);
        assert!(catch_unwind(AssertUnwindSafe(|| lists.clear())).is_err());
        assert_eq!(lists.len(), 0);
        assert_eq!(lists.items_len(), 0);
        assert!(lists.iter().next().is_none());
        lists.free(&alloc);
    });
}
