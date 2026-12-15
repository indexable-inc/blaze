//! Indexed UTF-8 buffers for branded allocators and their borrowed formatting sinks.
//! A sink pairs a buffer with the allocation authority for one write. For capability-based
//! allocation use [`crate::cap::String`].

#[cfg(target_pointer_width = "64")]
use core::mem::size_of;
use core::{
    alloc::Allocator,
    borrow::{Borrow, BorrowMut},
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    ops::{Deref, DerefMut},
    str,
};

use crate::{
    brand::{Arena, BrandedAlloc, BrandedBump, DropWith},
    indexed_vec::{FrameVecIdx, LenIdx, UnmanagedVecIdx},
};

/// UTF-8 text tied to the arena borrow, with length and capacity stored in `I`.
pub struct FrameStringIdx<'a, I: LenIdx> {
    /// Every write appends an entire UTF-8 slice.
    bytes: FrameVecIdx<'a, u8, I>,
}

impl<'a, I: LenIdx> FrameStringIdx<'a, I> {
    utf8_buffer_methods!();
    branded_string_methods!(arena: BrandedBump<'a, A>);

    #[inline]
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(arena: &BrandedBump<'a, A>, capacity: usize) -> Self {
        Self { bytes: FrameVecIdx::with_capacity_in(arena, capacity) }
    }

    /// The finished text, as long-lived as the arena borrow: the string is consumed, its block
    /// left to the arena (which frees it in bulk).
    #[inline]
    pub fn into_str(self) -> &'a str {
        let bytes = self.bytes.into_slice();
        // SAFETY: the bytes are UTF-8 (the field's invariant).
        unsafe { str::from_utf8_unchecked(bytes) }
    }

    /// The string and `arena` together for one write: a blaze-text `Put`
    /// (`s.sink(&arena).put_str(..)`, or `write!`-like chains over it). Each write that does
    /// not fit panics with the refusal, naming the arena, as [`FrameStringIdx::push_str`] does.
    #[inline]
    pub fn sink<'s>(&'s mut self, arena: &Arena<'a>) -> FrameSink<'s, 'a, I> {
        FrameSink { string: self, arena: *arena }
    }
}

impl_str_traits!(I, J: LenIdx, FrameStringIdx<'_, I>, FrameStringIdx<'_, J>);
impl_str_fmt!(I: LenIdx, FrameStringIdx<'_, I>);
impl_mut_string_traits!(I: LenIdx, FrameStringIdx<'_, I>);

/// A [`FrameStringIdx`] lent with its arena for one write ([`FrameStringIdx::sink`]): blaze-text's
/// `Put` for arena text. Two words; made for a call and dropped after it.
pub struct FrameSink<'s, 'a, I: LenIdx = u32> {
    string: &'s mut FrameStringIdx<'a, I>,
    arena: Arena<'a>,
}

impl<'a, I: LenIdx> FrameSink<'_, 'a, I> {
    /// `text` at the end of the string, panicking with a refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn push_str(&mut self, text: &str) {
        self.string.push_str(&self.arena, text);
    }

    /// Room for `additional` more bytes, panicking with a refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) {
        self.string.reserve(&self.arena, additional);
    }
}

impl<I: LenIdx> fmt::Debug for FrameSink<'_, '_, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FrameSink").field(&self.string.as_str()).finish()
    }
}

/// `core::fmt` too (`write!(s.sink(&arena), ..)`), for code not yet on blaze-text.
impl<I: LenIdx> fmt::Write for FrameSink<'_, '_, I> {
    #[inline]
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.push_str(text);
        Ok(())
    }
}

/// Formats into a new arena buffer for [`frame_format!`](crate::frame_format).
/// Literal strings reserve their exact length.
///
/// # Panics
///
/// When the arena refuses (naming it), or when a formatting trait implementation returns an
/// error, which writing to a string never does by itself.
#[track_caller]
pub fn frame_format<'a>(arena: &Arena<'a>, args: fmt::Arguments<'_>) -> FrameStringIdx<'a, u32> {
    let capacity = args.as_str().map_or_else(|| args.estimated_capacity(), str::len);
    let mut out = FrameStringIdx::<u32>::with_capacity_in(arena, capacity);
    if fmt::Write::write_fmt(&mut out.sink(arena), args).is_err() {
        panic!("frame_format!: a formatting trait implementation returned an error when writing to an arena string, which never fails");
    }
    out
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<FrameStringIdx<'static, u32>>() == 16);
    assert!(size_of::<Option<FrameStringIdx<'static, u32>>>() == 16);
    assert!(size_of::<FrameStringIdx<'static, u16>>() == 12);
    assert!(size_of::<Option<FrameStringIdx<'static, u16>>>() == 12);
    assert!(size_of::<(u32, FrameStringIdx<'static, u16>)>() == 16);
    assert!(size_of::<FrameStringIdx<'static, usize>>() == 24);
    assert!(size_of::<Option<FrameStringIdx<'static, usize>>>() == 24);
    assert!(size_of::<FrameSink<'static, 'static>>() == 16);
};

/// Linear UTF-8 text with length and capacity stored in `I`. Release with
/// [`Self::free`] or [`DropWith::drop_with`] using the matching brand.
#[blaze::linear]
pub struct UnmanagedStringIdx<'id, I: LenIdx> {
    /// Every write appends an entire UTF-8 slice.
    bytes: UnmanagedVecIdx<'id, u8, I>,
}

impl<'id, I: LenIdx> UnmanagedStringIdx<'id, I> {
    utf8_buffer_methods!();
    branded_string_methods!(alloc: BrandedAlloc<'id, A>);

    #[inline]
    #[track_caller]
    pub fn from_str_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, text: &str) -> Self {
        Self { bytes: UnmanagedVecIdx::from_slice_in(alloc, text.as_bytes()) }
    }

    /// Lends `self` paired with `alloc` for one formatted write (`write!(s.sink(&alloc), ...)` or
    /// `blaze_text::Put`). Panics with [`crate::AllocFailure`] on OOM, matching [`Self::push_str`].
    #[inline]
    pub fn sink<'s, A: Allocator>(
        #[blaze::consumes] &'s mut self,
        alloc: &'s BrandedAlloc<'id, A>,
    ) -> UnmanagedSink<'s, 'id, A, I> {
        UnmanagedSink { string: self, alloc }
    }

    /// Consumes the string and frees its backing block in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.free(alloc);
    }
}

/// An [`UnmanagedStringIdx`] lent with its `&BrandedAlloc` for one write
/// ([`UnmanagedStringIdx::sink`]): implements [`core::fmt::Write`] (and `blaze_text::Put`).
pub struct UnmanagedSink<'s, 'id, A: Allocator, I: LenIdx = u32> {
    string: &'s mut UnmanagedStringIdx<'id, I>,
    alloc: &'s BrandedAlloc<'id, A>,
}

impl<'id, A: Allocator, I: LenIdx> UnmanagedSink<'_, 'id, A, I> {
    /// Appends `text` to the underlying string; panics with [`crate::AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn push_str(&mut self, text: &str) {
        self.string.push_str(self.alloc, text);
    }

    /// Reserves room for `additional` more bytes; panics with [`crate::AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) {
        self.string.reserve(self.alloc, additional);
    }
}

impl<A: Allocator, I: LenIdx> fmt::Debug for UnmanagedSink<'_, '_, A, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("UnmanagedSink").field(&self.string.as_str()).finish()
    }
}

impl<A: Allocator, I: LenIdx> fmt::Write for UnmanagedSink<'_, '_, A, I> {
    #[inline]
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.push_str(text);
        Ok(())
    }
}

impl<'a, 'id, I: LenIdx, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for UnmanagedStringIdx<'id, I>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl_str_traits!(I, J: LenIdx, UnmanagedStringIdx<'_, I>, UnmanagedStringIdx<'_, J>);
impl_str_fmt!(I: LenIdx, UnmanagedStringIdx<'_, I>);
impl_mut_string_traits!(I: LenIdx, UnmanagedStringIdx<'_, I>);

// Compile-time hardware-floor layout proofs (64-bit targets).
#[cfg(target_pointer_width = "64")]
const _: () = {
    // Default I = u32: strictly 16 bytes (2 ARM64 registers), Option niche = 16 bytes.
    assert!(size_of::<UnmanagedStringIdx<'_, u32>>() == 16);
    assert!(size_of::<Option<UnmanagedStringIdx<'_, u32>>>() == 16);
    // Small I = u16: strictly 12 bytes (align 4), packs with u32 tag into 16 bytes total.
    assert!(size_of::<UnmanagedStringIdx<'_, u16>>() == 12);
    assert!(size_of::<Option<UnmanagedStringIdx<'_, u16>>>() == 12);
    assert!(size_of::<(u32, UnmanagedStringIdx<'_, u16>)>() == 16);
    // Large I = usize: 24 bytes, Option niche = 24 bytes.
    assert!(size_of::<UnmanagedStringIdx<'_, usize>>() == 24);
    assert!(size_of::<Option<UnmanagedStringIdx<'_, usize>>>() == 24);
};
