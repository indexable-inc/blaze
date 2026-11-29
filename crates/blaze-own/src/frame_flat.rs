//! [`FrameTexts`] and [`FrameLists`]: many short strings, and many short rows, as one buffer and
//! one array of `u32` ends in an arena, holding no allocator. The arena twins of
//! [`Texts`](crate::Texts) and [`Lists`](crate::Lists) (`UNMANAGED-RULES` section 2: "`Vec<String>`,
//! `Vec<Vec<T>>`"): the same layout, limit (at most `u32::MAX` bytes or items, refused with
//! `CapacityOverflow`) and walk (`texts::Iter`, `lists::Iter`, one home each); a method that may
//! grow takes the arena first (`texts.push(&arena, "a")`). Nothing frees, grows or shrinks
//! through the arena (`Arena`'s point 1); dropping one drops the items.
//!
//! **Size.** 32 bytes: two [`FrameVec`]s.
//!
//! **Not a twin by storage.** `Texts<A>` stores two `Vec<_, A>`, each freeing what it replaces;
//! a storage parameter over both would put the arena on every call of the one and none of the
//! other. What is the same, the walk and the limit, is shared; the rest delegates to the vectors.

use core::{mem, str};

use crate::{
    brand::Arena,
    error::AllocFailure,
    frame_vec::FrameVec,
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
    bytes: FrameVec<'a, u8>,
    ends: FrameVec<'a, u32>,
}

impl<'a> FrameTexts<'a> {
    /// No strings: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameTexts<'a> {
        FrameTexts { bytes: FrameVec::new(), ends: FrameVec::new() }
    }

    /// Room for `count` strings of `bytes` bytes in all.
    pub fn try_with_capacity_in(arena: &Arena<'a>, count: usize, bytes: usize) -> Result<FrameTexts<'a>, AllocFailure> {
        Ok(FrameTexts { bytes: FrameVec::try_with_capacity_in(arena, bytes)?, ends: FrameVec::try_with_capacity_in(arena, count)? })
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
    items: FrameVec<'a, T>,
    ends: FrameVec<'a, u32>,
}

impl<'a, T> FrameLists<'a, T> {
    /// No rows: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameLists<'a, T> {
        FrameLists { items: FrameVec::new(), ends: FrameVec::new() }
    }

    /// Room for `rows` rows of `items` items in all.
    pub fn try_with_capacity_in(arena: &Arena<'a>, rows: usize, items: usize) -> Result<FrameLists<'a, T>, AllocFailure> {
        Ok(FrameLists { items: FrameVec::try_with_capacity_in(arena, items)?, ends: FrameVec::try_with_capacity_in(arena, rows)? })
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

    /// Every row's items end to end.
    #[inline]
    pub fn items(&self) -> &[T] {
        self.items.as_slice()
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

    /// [`FrameLists::push_row`], or the refusal with the lists as they were (the items the
    /// iterator gave dropped). A panic in `items` also leaves them as they were.
    pub fn try_push_row(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = T>) -> Result<usize, AllocFailure> {
        /// Cuts the items back to the row's start unless the row was closed.
        struct Cut<'v, 'a, T> {
            items: &'v mut FrameVec<'a, T>,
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
        self.items.clear();
        self.ends.clear();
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
