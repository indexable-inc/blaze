//! Hardware-floor branded unmanaged UTF-8 strings: [`FrameString`] (bump/frame arena) and
//! [`UnmanagedString`] (linear heap-backed string for [`DropWith`]).
//!
//! Both strings wrap [`FrameVecIdx<'id, u8, I>`](crate::FrameVecIdx) /
//! [`UnmanagedVecIdx<'id, u8, I>`](crate::UnmanagedVecIdx) with **zero stored allocator** and preserve
//! the exact hardware-floor header sizes and `NonNull` niches:
//!
//! | alias | `I` | size (64-bit) | `Option<Self>` | max bytes |
//! |---|---|---|---|---|
//! | [`FrameString`] / [`UnmanagedString`] | `u32` | **16 B** (align 8) | **16 B** | `u32::MAX` |
//! | [`SmallFrameString`] / [`SmallUnmanagedString`] | `u16` | **12 B** (align 4) | **12 B** | `u16::MAX` |
//! | [`LargeFrameString`] / [`LargeUnmanagedString`] | `usize` | **24 B** (align 8) | **24 B** | `isize::MAX` |

use core::{
    alloc::Allocator,
    borrow::{Borrow, BorrowMut},
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    mem::size_of,
    ops::{Deref, DerefMut},
    str,
};

use crate::{
    brand::{BrandedAlloc, BrandedBump, DropWith},
    error::{AllocFailure, fail_in},
    frame_vec::{FrameVecIdx, LenIdx, UnmanagedVecIdx},
};

/// Branded, linear, heap-backed unmanaged UTF-8 string (`16` bytes default, `12` bytes for
/// `I = u16`, `24` bytes for `I = usize`).
///
/// Stores **no allocator** and has **no `Drop` impl**: consume via [`UnmanagedString::free`],
/// [`UnmanagedString::into_bytes`], or [`DropWith::drop_with`] with the matching
/// `&BrandedAlloc<'id, A>`.
#[blaze::linear]
pub struct UnmanagedString<'id, I: LenIdx = u32> {
    /// Always valid UTF-8: only `&str` slices and UTF-8-encoded `char`s are appended, and
    /// truncation only happens at UTF-8 character boundaries.
    bytes: UnmanagedVecIdx<'id, u8, I>,
}

/// 12-byte (align 4) linear unmanaged UTF-8 string (`u16` len/cap, up to `65,535` bytes).
///
/// Packs with a `u32` tag into **16 bytes total**:
/// `size_of::<(u32, SmallUnmanagedString<'_>)>() == 16`.
pub type SmallUnmanagedString<'id> = UnmanagedString<'id, u16>;

/// 24-byte linear unmanaged UTF-8 string (`usize` len/cap) for > 4 GiB strings.
pub type LargeUnmanagedString<'id> = UnmanagedString<'id, usize>;

impl<'id, I: LenIdx> UnmanagedString<'id, I> {
    /// Creates an empty `UnmanagedString` with zero allocations (needs no allocator handle).
    #[inline]
    pub const fn new() -> Self {
        Self { bytes: UnmanagedVecIdx::new() }
    }

    /// Creates an empty `UnmanagedString` with room for at least `capacity` bytes in `alloc`.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        capacity: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, AllocFailure> {
        Ok(Self { bytes: UnmanagedVecIdx::try_with_capacity_in(alloc, capacity)? })
    }

    /// Creates an empty `UnmanagedString` with room for at least `capacity` bytes; panics with
    /// [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(capacity: usize, alloc: &BrandedAlloc<'id, A>) -> Self {
        match Self::try_with_capacity_in(capacity, alloc) {
            Ok(s) => s,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Creates an `UnmanagedString` holding a copy of `text` in `alloc`.
    #[inline]
    pub fn try_from_str_in<A: Allocator>(
        text: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, AllocFailure> {
        Ok(Self { bytes: UnmanagedVecIdx::try_from_slice_in(text.as_bytes(), alloc)? })
    }

    /// Creates an `UnmanagedString` holding a copy of `text` in `alloc`; panics with
    /// [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn from_str_in<A: Allocator>(text: &str, alloc: &BrandedAlloc<'id, A>) -> Self {
        match Self::try_from_str_in(text, alloc) {
            Ok(s) => s,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Clones `self` into a fresh `UnmanagedString` backed by `alloc`.
    #[inline]
    pub fn try_clone_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, AllocFailure> {
        Self::try_from_str_in(self.as_str(), alloc)
    }

    /// Clones `self` into a fresh `UnmanagedString` backed by `alloc`; panics with
    /// [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self::from_str_in(self.as_str(), alloc)
    }

    /// Reserves room for at least `additional` more bytes in `alloc` (amortized doubling).
    #[inline]
    pub fn try_reserve<A: Allocator>(
        &mut self,
        additional: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_reserve(alloc, additional)
    }

    /// [`UnmanagedString::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve<A: Allocator>(&mut self, additional: usize, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.reserve(alloc, additional);
    }

    /// Reserves room for at least `additional` more bytes without exponential over-allocation.
    #[inline]
    pub fn try_reserve_exact<A: Allocator>(
        &mut self,
        additional: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_reserve_exact(alloc, additional)
    }

    /// [`UnmanagedString::try_reserve_exact`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve_exact<A: Allocator>(&mut self, additional: usize, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.reserve_exact(alloc, additional);
    }

    /// Shrinks capacity down to `max(min_capacity, self.len())`; frees the block if `0`.
    #[inline]
    pub fn try_shrink_to<A: Allocator>(
        &mut self,
        min_capacity: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_shrink_to(alloc, min_capacity)
    }

    /// [`UnmanagedString::try_shrink_to`], panicking with [`AllocFailure`] on refusal.
    #[inline]
    #[track_caller]
    pub fn shrink_to<A: Allocator>(&mut self, min_capacity: usize, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.shrink_to(alloc, min_capacity);
    }

    /// Shrinks capacity as close to `self.len()` as possible.
    #[inline]
    pub fn try_shrink_to_fit<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_shrink_to_fit(alloc)
    }

    /// [`UnmanagedString::try_shrink_to_fit`], panicking with [`AllocFailure`] on refusal.
    #[inline]
    #[track_caller]
    pub fn shrink_to_fit<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.shrink_to_fit(alloc);
    }

    /// Appends `text` to `self`, leaving `self` unchanged if allocation fails.
    #[inline]
    pub fn try_push_str<A: Allocator>(
        &mut self,
        text: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_extend_from_slice(alloc, text.as_bytes())
    }

    /// Appends `text` to `self`; panics with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn push_str<A: Allocator>(&mut self, text: &str, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.extend_from_slice(alloc, text.as_bytes());
    }

    /// Appends a single Unicode scalar `ch` to `self`, leaving `self` unchanged on OOM.
    #[inline]
    pub fn try_push<A: Allocator>(
        &mut self,
        ch: char,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        let mut buf = [0u8; 4];
        self.try_push_str(ch.encode_utf8(&mut buf), alloc)
    }

    /// Appends a single Unicode scalar `ch` to `self`; panics with [`AllocFailure`] on OOM.
    #[inline]
    #[track_caller]
    pub fn push<A: Allocator>(&mut self, ch: char, alloc: &BrandedAlloc<'id, A>) {
        let mut buf = [0u8; 4];
        self.push_str(ch.encode_utf8(&mut buf), alloc);
    }

    /// Views the string contents as `&str`.
    #[inline]
    pub fn as_str(&self) -> &str {
        // SAFETY: `self.bytes` maintains the valid-UTF-8 invariant across all mutations.
        unsafe { str::from_utf8_unchecked(self.bytes.as_slice()) }
    }

    /// Views the string contents as `&mut str`.
    #[inline]
    pub fn as_mut_str(&mut self) -> &mut str {
        // SAFETY: `self.bytes` is valid UTF-8, and `&mut str` preserves UTF-8 validity.
        unsafe { str::from_utf8_unchecked_mut(self.bytes.as_mut_slice()) }
    }

    /// Views the underlying UTF-8 bytes as `&[u8]`.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Length of the string in bytes.
    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Length in the native index width `I`.
    #[inline]
    pub fn len_idx(&self) -> I {
        self.bytes.len_idx()
    }

    /// Returns `true` if the string has a byte length of `0`.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Allocated capacity in bytes.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    /// Allocated capacity in the native index width `I`.
    #[inline]
    pub fn cap_idx(&self) -> I {
        self.bytes.cap_idx()
    }

    /// Clears the string to length `0` while keeping its allocated buffer.
    #[inline]
    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    /// Removes and returns the last character, or `None` if empty.
    #[inline]
    pub fn pop(&mut self) -> Option<char> {
        let ch = self.as_str().chars().next_back()?;
        self.bytes.truncate(self.len() - ch.len_utf8());
        Some(ch)
    }

    /// Consumes the string and returns its underlying UTF-8 byte vector.
    #[inline]
    #[blaze::consumes]
    pub fn into_bytes(self) -> UnmanagedVecIdx<'id, u8, I> {
        self.bytes
    }

    /// Consumes the string and frees its backing block in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.free(alloc);
    }
}

impl<'a, 'id, I: LenIdx, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for UnmanagedString<'id, I>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl<I: LenIdx> Deref for UnmanagedString<'_, I> {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> DerefMut for UnmanagedString<'_, I> {
    #[inline]
    fn deref_mut(&mut self) -> &mut str {
        self.as_mut_str()
    }
}

impl<I: LenIdx> AsRef<str> for UnmanagedString<'_, I> {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> AsRef<[u8]> for UnmanagedString<'_, I> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl<I: LenIdx> Borrow<str> for UnmanagedString<'_, I> {
    #[inline]
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> BorrowMut<str> for UnmanagedString<'_, I> {
    #[inline]
    fn borrow_mut(&mut self) -> &mut str {
        self.as_mut_str()
    }
}

impl<I: LenIdx> fmt::Debug for UnmanagedString<'_, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl<I: LenIdx> fmt::Display for UnmanagedString<'_, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl<I: LenIdx, J: LenIdx> PartialEq<UnmanagedString<'_, J>> for UnmanagedString<'_, I> {
    #[inline]
    fn eq(&self, other: &UnmanagedString<'_, J>) -> bool {
        self.as_str() == other.as_str()
    }
}

impl<I: LenIdx> PartialEq<str> for UnmanagedString<'_, I> {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl<I: LenIdx> PartialEq<&str> for UnmanagedString<'_, I> {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl<I: LenIdx> PartialEq<UnmanagedString<'_, I>> for str {
    #[inline]
    fn eq(&self, other: &UnmanagedString<'_, I>) -> bool {
        self == other.as_str()
    }
}

impl<I: LenIdx> PartialEq<UnmanagedString<'_, I>> for &str {
    #[inline]
    fn eq(&self, other: &UnmanagedString<'_, I>) -> bool {
        *self == other.as_str()
    }
}

impl<I: LenIdx> Eq for UnmanagedString<'_, I> {}

impl<I: LenIdx> PartialOrd for UnmanagedString<'_, I> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<I: LenIdx> Ord for UnmanagedString<'_, I> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl<I: LenIdx> Hash for UnmanagedString<'_, I> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

/// Branded unmanaged bump-arena UTF-8 string (`16` bytes default, `12` bytes for `I = u16`, `24`
/// bytes for `I = usize`).
///
/// Allocates from a [`BrandedBump<'id, A>`] arena whose backing storage is reclaimed in O(1) on
/// reset or drop. Dropping a `FrameString` performs **zero `deallocate` calls**.
pub struct FrameString<'id, I: LenIdx = u32> {
    /// Always valid UTF-8: only `&str` slices and UTF-8-encoded `char`s are appended, and
    /// truncation only happens at UTF-8 character boundaries.
    bytes: FrameVecIdx<'id, u8, I>,
}

/// 12-byte (align 4) bump-arena UTF-8 string (`u16` len/cap, up to `65,535` bytes).
///
/// Packs with a `u32` tag into **16 bytes total**:
/// `size_of::<(u32, SmallFrameString<'_>)>() == 16`.
pub type SmallFrameString<'id> = FrameString<'id, u16>;

/// 24-byte bump-arena UTF-8 string (`usize` len/cap) for > 4 GiB strings.
pub type LargeFrameString<'id> = FrameString<'id, usize>;

impl<'id, I: LenIdx> FrameString<'id, I> {
    /// Creates an empty `FrameString` with zero allocations (needs no arena handle).
    #[inline]
    pub const fn new() -> Self {
        Self { bytes: FrameVecIdx::new() }
    }

    /// Creates an empty `FrameString` with room for at least `capacity` bytes in `arena`.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        capacity: usize,
        arena: &BrandedBump<'id, A>,
    ) -> Result<Self, AllocFailure> {
        Ok(Self { bytes: FrameVecIdx::try_with_capacity_in(arena, capacity)? })
    }

    /// Creates an empty `FrameString` with room for at least `capacity` bytes; panics with
    /// [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(capacity: usize, arena: &BrandedBump<'id, A>) -> Self {
        match Self::try_with_capacity_in(capacity, arena) {
            Ok(s) => s,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Creates a `FrameString` holding a copy of `text` in `arena`.
    #[inline]
    pub fn try_from_str_in<A: Allocator>(
        text: &str,
        arena: &BrandedBump<'id, A>,
    ) -> Result<Self, AllocFailure> {
        Ok(Self { bytes: FrameVecIdx::try_from_slice_in(arena, text.as_bytes())? })
    }

    /// Creates a `FrameString` holding a copy of `text` in `arena`; panics with [`AllocFailure`]
    /// on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn from_str_in<A: Allocator>(text: &str, arena: &BrandedBump<'id, A>) -> Self {
        match Self::try_from_str_in(text, arena) {
            Ok(s) => s,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Clones `self` into a fresh `FrameString` backed by `arena`.
    #[inline]
    pub fn try_clone_in<A: Allocator>(
        &self,
        arena: &BrandedBump<'id, A>,
    ) -> Result<Self, AllocFailure> {
        Self::try_from_str_in(self.as_str(), arena)
    }

    /// Clones `self` into a fresh `FrameString` backed by `arena`; panics with [`AllocFailure`]
    /// on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn clone_in<A: Allocator>(&self, arena: &BrandedBump<'id, A>) -> Self {
        Self::from_str_in(self.as_str(), arena)
    }

    /// Reserves room for at least `additional` more bytes in `arena` (amortized doubling).
    #[inline]
    pub fn try_reserve<A: Allocator>(
        &mut self,
        additional: usize,
        arena: &BrandedBump<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_reserve(arena, additional)
    }

    /// [`FrameString::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve<A: Allocator>(&mut self, additional: usize, arena: &BrandedBump<'id, A>) {
        self.bytes.reserve(arena, additional);
    }

    /// Reserves room for at least `additional` more bytes without exponential over-allocation.
    #[inline]
    pub fn try_reserve_exact<A: Allocator>(
        &mut self,
        additional: usize,
        arena: &BrandedBump<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_reserve_exact(arena, additional)
    }

    /// [`FrameString::try_reserve_exact`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve_exact<A: Allocator>(&mut self, additional: usize, arena: &BrandedBump<'id, A>) {
        self.bytes.reserve_exact(arena, additional);
    }

    /// Appends `text` to `self`, leaving `self` unchanged if allocation fails.
    #[inline]
    pub fn try_push_str<A: Allocator>(
        &mut self,
        text: &str,
        arena: &BrandedBump<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_extend_from_slice(arena, text.as_bytes())
    }

    /// Appends `text` to `self`; panics with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn push_str<A: Allocator>(&mut self, text: &str, arena: &BrandedBump<'id, A>) {
        self.bytes.extend_from_slice(arena, text.as_bytes());
    }

    /// Appends a single Unicode scalar `ch` to `self`, leaving `self` unchanged on OOM.
    #[inline]
    pub fn try_push<A: Allocator>(
        &mut self,
        ch: char,
        arena: &BrandedBump<'id, A>,
    ) -> Result<(), AllocFailure> {
        let mut buf = [0u8; 4];
        self.try_push_str(ch.encode_utf8(&mut buf), arena)
    }

    /// Appends a single Unicode scalar `ch` to `self`; panics with [`AllocFailure`] on OOM.
    #[inline]
    #[track_caller]
    pub fn push<A: Allocator>(&mut self, ch: char, arena: &BrandedBump<'id, A>) {
        let mut buf = [0u8; 4];
        self.push_str(ch.encode_utf8(&mut buf), arena);
    }

    /// Views the string contents as `&str`.
    #[inline]
    pub fn as_str(&self) -> &str {
        // SAFETY: `self.bytes` maintains the valid-UTF-8 invariant across all mutations.
        unsafe { str::from_utf8_unchecked(self.bytes.as_slice()) }
    }

    /// Views the string contents as `&mut str`.
    #[inline]
    pub fn as_mut_str(&mut self) -> &mut str {
        // SAFETY: `self.bytes` is valid UTF-8, and `&mut str` preserves UTF-8 validity.
        unsafe { str::from_utf8_unchecked_mut(self.bytes.as_mut_slice()) }
    }

    /// Views the underlying UTF-8 bytes as `&[u8]`.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Length of the string in bytes.
    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Length in the native index width `I`.
    #[inline]
    pub fn len_idx(&self) -> I {
        self.bytes.len_idx()
    }

    /// Returns `true` if the string has a byte length of `0`.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Allocated capacity in bytes.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    /// Allocated capacity in the native index width `I`.
    #[inline]
    pub fn cap_idx(&self) -> I {
        self.bytes.cap_idx()
    }

    /// Clears the string to length `0` while keeping its arena capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    /// Removes and returns the last character, or `None` if empty.
    #[inline]
    pub fn pop(&mut self) -> Option<char> {
        let ch = self.as_str().chars().next_back()?;
        self.bytes.truncate(self.len() - ch.len_utf8());
        Some(ch)
    }

    /// Consumes the string and returns its underlying UTF-8 byte vector.
    #[inline]
    pub fn into_bytes(self) -> FrameVecIdx<'id, u8, I> {
        self.bytes
    }
}

impl<'id, I: LenIdx> Default for FrameString<'id, I> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<I: LenIdx> Deref for FrameString<'_, I> {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> DerefMut for FrameString<'_, I> {
    #[inline]
    fn deref_mut(&mut self) -> &mut str {
        self.as_mut_str()
    }
}

impl<I: LenIdx> AsRef<str> for FrameString<'_, I> {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> AsRef<[u8]> for FrameString<'_, I> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl<I: LenIdx> Borrow<str> for FrameString<'_, I> {
    #[inline]
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> BorrowMut<str> for FrameString<'_, I> {
    #[inline]
    fn borrow_mut(&mut self) -> &mut str {
        self.as_mut_str()
    }
}

impl<I: LenIdx> fmt::Debug for FrameString<'_, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl<I: LenIdx> fmt::Display for FrameString<'_, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl<I: LenIdx, J: LenIdx> PartialEq<FrameString<'_, J>> for FrameString<'_, I> {
    #[inline]
    fn eq(&self, other: &FrameString<'_, J>) -> bool {
        self.as_str() == other.as_str()
    }
}

impl<I: LenIdx> PartialEq<str> for FrameString<'_, I> {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl<I: LenIdx> PartialEq<&str> for FrameString<'_, I> {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl<I: LenIdx> PartialEq<FrameString<'_, I>> for str {
    #[inline]
    fn eq(&self, other: &FrameString<'_, I>) -> bool {
        self == other.as_str()
    }
}

impl<I: LenIdx> PartialEq<FrameString<'_, I>> for &str {
    #[inline]
    fn eq(&self, other: &FrameString<'_, I>) -> bool {
        *self == other.as_str()
    }
}

impl<I: LenIdx> Eq for FrameString<'_, I> {}

impl<I: LenIdx> PartialOrd for FrameString<'_, I> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<I: LenIdx> Ord for FrameString<'_, I> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl<I: LenIdx> Hash for FrameString<'_, I> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

// Compile-time hardware-floor layout proofs (64-bit targets).
#[cfg(target_pointer_width = "64")]
const _: () = {
    // Default I = u32: strictly 16 bytes (2 ARM64 registers), Option niche = 16 bytes.
    assert!(size_of::<UnmanagedString<'_>>() == 16);
    assert!(size_of::<Option<UnmanagedString<'_>>>() == 16);
    assert!(size_of::<FrameString<'_>>() == 16);
    assert!(size_of::<Option<FrameString<'_>>>() == 16);
    // Small I = u16: strictly 12 bytes (align 4), packs with u32 tag into 16 bytes total.
    assert!(size_of::<SmallUnmanagedString<'_>>() == 12);
    assert!(size_of::<Option<SmallUnmanagedString<'_>>>() == 12);
    assert!(size_of::<SmallFrameString<'_>>() == 12);
    assert!(size_of::<Option<SmallFrameString<'_>>>() == 12);
    assert!(size_of::<(u32, SmallUnmanagedString<'_>)>() == 16);
    assert!(size_of::<(u32, SmallFrameString<'_>)>() == 16);
    // Large I = usize: 24 bytes, Option niche = 24 bytes.
    assert!(size_of::<LargeUnmanagedString<'_>>() == 24);
    assert!(size_of::<Option<LargeUnmanagedString<'_>>>() == 24);
    assert!(size_of::<LargeFrameString<'_>>() == 24);
    assert!(size_of::<Option<LargeFrameString<'_>>>() == 24);
};

#[cfg(test)]
mod tests {
    use core::{
        alloc::{AllocError, Allocator, Layout},
        cell::Cell,
        fmt::Write as _,
        hash::{Hash, Hasher},
        mem::size_of,
        ptr::NonNull,
    };

    use super::*;
    use crate::{
        BumpAlloc, Erased, FixedString, Inline,
        brand::{Arena, BrandedAlloc, DropWith, with_brand},
        frame_vec::UnmanagedVec,
        testing::{Counting, TestHeap, every_failure},
    };

    struct TrackDeallocBump<'a, const N: usize> {
        inline: &'a Inline<N>,
        deallocs: &'a Cell<usize>,
    }

    // SAFETY: delegates allocation to `&Inline<N>`, which is bulk-reclaimed on drop; `deallocate`
    // only increments a counter so tests can assert `FrameString` never calls it.
    unsafe impl<const N: usize> Allocator for TrackDeallocBump<'_, N> {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            (&self.inline).allocate(layout)
        }

        unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {
            self.deallocs.set(self.deallocs.get() + 1);
        }
    }

    // SAFETY: backed by `&Inline<N>`, which reclaims all allocations in bulk when dropped.
    unsafe impl<const N: usize> BumpAlloc for TrackDeallocBump<'_, N> {}

    struct SimpleHasher(u64);

    impl Hasher for SimpleHasher {
        fn finish(&self) -> u64 {
            self.0
        }

        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 = self.0.wrapping_mul(0x0100_0000_01B3) ^ u64::from(b);
            }
        }
    }

    fn hash_of<T: Hash + ?Sized>(val: &T) -> u64 {
        let mut h = SimpleHasher(0xCBF2_9CE4_8422_2325);
        val.hash(&mut h);
        h.finish()
    }

    #[test]
    fn layout_sizes_and_niches() {
        assert_eq!(size_of::<UnmanagedString<'_>>(), 16);
        assert_eq!(size_of::<Option<UnmanagedString<'_>>>(), 16);
        assert_eq!(size_of::<FrameString<'_>>(), 16);
        assert_eq!(size_of::<Option<FrameString<'_>>>(), 16);

        assert_eq!(size_of::<SmallUnmanagedString<'_>>(), 12);
        assert_eq!(size_of::<Option<SmallUnmanagedString<'_>>>(), 12);
        assert_eq!(size_of::<SmallFrameString<'_>>(), 12);
        assert_eq!(size_of::<Option<SmallFrameString<'_>>>(), 12);
        assert_eq!(size_of::<(u32, SmallUnmanagedString<'_>)>(), 16);
        assert_eq!(size_of::<(u32, SmallFrameString<'_>)>(), 16);

        assert_eq!(size_of::<LargeUnmanagedString<'_>>(), 24);
        assert_eq!(size_of::<Option<LargeUnmanagedString<'_>>>(), 24);
        assert_eq!(size_of::<LargeFrameString<'_>>(), 24);
        assert_eq!(size_of::<Option<LargeFrameString<'_>>>(), 24);
    }

    #[test]
    fn unmanaged_string_ops_utf8_traits_and_drop_with() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);

            let mut s: UnmanagedString<'_> = UnmanagedString::new();
            assert!(s.is_empty());
            assert_eq!(s.len(), 0);
            assert_eq!(s.as_str(), "");
            assert_eq!(s.capacity(), 0);

            s.push_str("héllo", &alloc);
            assert_eq!(s.try_push(' ', &alloc), Ok(()));
            assert_eq!(s.try_push_str("blaze", &alloc), Ok(()));
            s.push('!', &alloc);
            assert_eq!(s, "héllo blaze!");
            assert_eq!("héllo blaze!", s);
            assert_eq!(AsRef::<str>::as_ref(&s), "héllo blaze!");
            assert_eq!(s.len(), "héllo blaze!".len());

            // Hash matches `&str` (Borrow<str> contract).
            assert_eq!(hash_of(&s), hash_of(s.as_str()));

            // Display & Debug formatting into no_std FixedString.
            let mut disp = FixedString::<64>::new();
            assert!(write!(&mut disp, "{s}").is_ok());
            assert_eq!(disp.as_str(), "héllo blaze!");
            let mut dbg = FixedString::<64>::new();
            assert!(write!(&mut dbg, "{s:?}").is_ok());
            assert_eq!(dbg.as_str(), "\"héllo blaze!\"");

            // Clone, Ord, PartialOrd, pop, clear.
            let mut other = s.clone_in(&alloc);
            assert_eq!(s, other);
            assert_eq!(s.cmp(&other), Ordering::Equal);
            assert_eq!(other.pop(), Some('!'));
            assert!(other < s);
            assert!(s > other);

            other.clear();
            assert!(other.is_empty());
            assert_eq!(other.pop(), None);
            other.drop_with(&alloc);

            // into_bytes consumes UnmanagedString into UnmanagedVec<u8>.
            let bytes = s.into_bytes();
            assert_eq!(bytes.as_slice(), "héllo blaze!".as_bytes());
            bytes.free(&alloc);

            // SmallUnmanagedString u16 overflow refuses cleanly without truncation.
            let mut small = SmallUnmanagedString::from_str_in("hi", &alloc);
            let overflow = small.try_reserve(usize::from(u16::MAX), &alloc);
            assert!(matches!(overflow, Err(AllocFailure::CapacityOverflow { .. })));
            assert_eq!(small.as_str(), "hi");
            small.free(&alloc);

            // Option / Result DropWith composites.
            let opt: Option<UnmanagedString<'_>> =
                Some(UnmanagedString::from_str_in("scoped", &alloc));
            opt.drop_with(&alloc);
            let res: Result<UnmanagedString<'_>, u32> =
                Ok(UnmanagedString::from_str_in("result", &alloc));
            res.drop_with(&alloc);
        });
        counting.assert_empty();
    }

    #[test]
    fn frame_string_ops_utf8_traits_and_zero_deallocs() {
        let inline = Inline::<4096>::new();
        let deallocs = Cell::new(0usize);
        {
            let erased = Erased::new(TrackDeallocBump { inline: &inline, deallocs: &deallocs });
            let arena = Arena::of_frame(&erased);

            let mut s: FrameString<'_> = FrameString::from_str_in("alpha", &arena);
            assert_eq!(s.try_push('-', &arena), Ok(()));
            assert_eq!(s.try_push_str("βγδ", &arena), Ok(()));
            assert_eq!(s, "alpha-βγδ");
            assert_eq!("alpha-βγδ", s);
            assert_eq!(hash_of(&s), hash_of(s.as_str()));

            let mut disp = FixedString::<64>::new();
            assert!(write!(&mut disp, "{s}").is_ok());
            assert_eq!(disp.as_str(), "alpha-βγδ");

            let copy = s.clone_in(&arena);
            assert_eq!(s, copy);
            assert_eq!(s.cmp(&copy), Ordering::Equal);

            assert_eq!(s.pop(), Some('δ'));
            assert!(s < copy);
            s.clear();
            assert!(s.is_empty());

            let bytes = copy.into_bytes();
            assert_eq!(bytes.as_slice(), "alpha-βγδ".as_bytes());

            // SmallFrameString u16 overflow refuses cleanly.
            let small_err =
                SmallFrameString::try_with_capacity_in(usize::from(u16::MAX) + 1, &arena);
            assert!(matches!(small_err, Err(AllocFailure::CapacityOverflow { .. })));
        }
        assert_eq!(deallocs.get(), 0);
    }

    #[test]
    fn unmanaged_string_every_failure_zero_leaks() {
        let res = every_failure(&TestHeap, |alloc| -> Result<(), AllocFailure> {
            with_brand(|brand| {
                let branded = BrandedAlloc::new(alloc, brand);
                let mut lines: UnmanagedVec<'_, UnmanagedString<'_>> = UnmanagedVec::new();
                let run = (|| -> Result<(), AllocFailure> {
                    let mut s: UnmanagedString<'_> =
                        UnmanagedString::try_from_str_in("hello", &branded)?;
                    let build = (|| -> Result<(), AllocFailure> {
                        s.try_push(' ', &branded)?;
                        s.try_push_str("world — unmanaged UTF-8 string", &branded)?;
                        s.try_push('!', &branded)?;
                        Ok(())
                    })();
                    if let Err(err) = build {
                        // Contents before refusal remain valid UTF-8.
                        assert!(s.as_str().starts_with("hello"));
                        s.free(&branded);
                        return Err(err);
                    }
                    let copy = match s.try_clone_in(&branded) {
                        Ok(c) => c,
                        Err(err) => {
                            s.free(&branded);
                            return Err(err);
                        }
                    };
                    if let Err(refused) = lines.try_push(&branded, s) {
                        refused.value.free(&branded);
                        copy.free(&branded);
                        return Err(refused.why);
                    }
                    if let Err(refused) = lines.try_push(&branded, copy) {
                        refused.value.free(&branded);
                        return Err(refused.why);
                    }
                    Ok(())
                })();
                lines.free_elements_with(&branded);
                run
            })
        });
        assert!(res.is_ok(), "every allocation refusal must fail cleanly with zero leaks: {res:?}");
        if let Ok(events) = res {
            assert!(events >= 4, "expected multiple allocations/growths, saw {events}");
        }
    }
}
