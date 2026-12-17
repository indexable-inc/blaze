//! Fixed capacity, after Zig's bounded array and fixed-buffer allocator (rule 18: a table a
//! cap; rule 3: no fallback).
//!
//! - [`FixedVec<T, N>`]: up to `N` values stored inline, no allocator at all. A push past `N`
//!   is refused with [`Full`], which hands the value back and names the capacity; nothing grows.
//! - [`FixedString<N>`]: up to `N` bytes of UTF-8 inline, refused past `N` alike; a
//!   `fmt::Write` sink that fails rather than allocates. Its refusal is sticky (every later
//!   write is refused too) and it counts the bytes all writes wanted ([`Overflow`]), so a chain
//!   of writes never reads as a whole text when it was cut. [`FixedVec`]'s is not: a push
//!   hands its value back and the caller holds it, so nothing is lost unseen.
//! - [`Inline<BYTES>`]: an allocator over a buffer of `BYTES` inside itself, so any collection
//!   here can live on the stack: `Vec::new_in(&inline)`. It bumps a top and refuses when the
//!   buffer is full; it never asks another allocator. A free of the newest block, and a growth
//!   or shrink of it, happen in place (a stack discipline, which a growing vector's buffer and
//!   a scratch string follow); a free of an older block keeps its bytes until
//!   [`Inline::reset`].
//!
//! `Inline` is an allocator only by shared reference (`&Inline<BYTES>`): a block points into the
//! value, which must not move while a block is live, and a borrow is what keeps it still. It
//! is `!Sync` (its top is a `Cell`), so one thread uses it.

use core::{
    alloc::{AllocError, Allocator, Layout},
    cell::{Cell, UnsafeCell},
    fmt,
    hash::{Hash, Hasher},
    mem::MaybeUninit,
    ops::Deref,
    ptr::{self, NonNull},
};

pub use blaze_fixed::{FixedIntoIter, FixedIter, FixedVec, Full, IntoIter};

/// What a [`FixedString`] that refused a write says: its room, and the bytes all its writes
/// wanted (the refused ones too), to size the next buffer exactly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Overflow {
    pub capacity: usize,
    pub needed: usize,
}

impl fmt::Display for Overflow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a fixed string of {} bytes was asked for {}", self.capacity, self.needed)
    }
}

impl core::error::Error for Overflow {}

/// A text's first `N` bytes (at most 255), cut at a char boundary, and whether it was cut: a name
/// or a path said in a small error without the error owning the text (its owner is gone by the
/// time the error is printed). `N + 2` bytes, alignment 1: it is meant for a few bytes, where a
/// [`FixedString`] (two `usize`s beside its bytes) is for a text kept whole.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TextHead<const N: usize> {
    head: [u8; N],
    kept: u8,
    cut: bool,
}

impl<const N: usize> TextHead<N> {
    /// The first `N` bytes of `text` (fewer when a char would be split).
    pub fn of(text: &str) -> TextHead<N> {
        const { assert!(N <= 255, "a TextHead keeps at most 255 bytes: its length is one byte") };
        let mut kept = text.len().min(N);
        while !text.is_char_boundary(kept) {
            kept -= 1;
        }
        let mut head = [0u8; N];
        for (dst, byte) in head.iter_mut().zip(text.bytes().take(kept)) {
            *dst = byte;
        }
        // `kept <= N <= 255` (the assert above).
        TextHead { head, kept: u8::try_from(kept).unwrap_or(u8::MAX), cut: kept < text.len() }
    }

    /// The first `N` bytes of `value`'s `Display` form (fewer when a char would be split),
    /// written straight into the head: nothing is allocated.
    pub fn shown(value: &dyn fmt::Display) -> TextHead<N> {
        const { assert!(N <= 255, "a TextHead keeps at most 255 bytes: its length is one byte") };
        /// A sink that keeps the first `M` bytes and marks the rest cut.
        struct Keep<const M: usize>(TextHead<M>);
        impl<const M: usize> fmt::Write for Keep<M> {
            fn write_str(&mut self, text: &str) -> fmt::Result {
                let head = &mut self.0;
                if head.cut {
                    return Ok(());
                }
                let at = usize::from(head.kept);
                let mut take = text.len().min(M - at);
                while !text.is_char_boundary(take) {
                    take -= 1;
                }
                let dst = head.head.get_mut(at..at + take).ok_or(fmt::Error)?;
                dst.copy_from_slice(text.as_bytes().get(..take).ok_or(fmt::Error)?);
                // `at + take <= M <= 255` (`shown`'s assert).
                head.kept = u8::try_from(at + take).map_err(|_| fmt::Error)?;
                head.cut = take < text.len();
                Ok(())
            }
        }
        let mut keep = Keep::<N>(TextHead { head: [0; N], kept: 0, cut: false });
        // The sink never fails; a `Display` that fails stopped its text early, so what was kept
        // is marked cut, not taken as whole.
        if fmt::write(&mut keep, format_args!("{value}")).is_err() {
            keep.0.cut = true;
        }
        keep.0
    }

    /// The bytes kept: whole chars of the text, so valid UTF-8 ([`TextHead::of`]).
    pub fn kept(&self) -> &str {
        let bytes = self.head.get(..usize::from(self.kept)).unwrap_or_default();
        core::str::from_utf8(bytes).unwrap_or_default()
    }

    /// Whether the text was longer than what is kept.
    pub fn is_cut(&self) -> bool {
        self.cut
    }
}

/// The kept bytes, then `...` when the text was cut.
impl<const N: usize> fmt::Display for TextHead<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.kept())?;
        if self.cut {
            f.write_str("...")?;
        }
        Ok(())
    }
}

/// Up to `N` bytes of UTF-8, inline (see the module).
///
/// A refusal is sticky: once a write does not fit, every later write is refused too, until
/// [`FixedString::clear`], so a chain of writes never leaves a cut text that reads as whole;
/// [`FixedString::text`] says which it is, and how many bytes the writes wanted.
#[derive(Clone, Copy)]
pub struct FixedString<const N: usize> {
    /// Bytes `..len` are UTF-8, cut only at a character's boundary; the rest are zero.
    len: usize,
    bytes: [u8; N],
    /// The bytes every write since the last clear asked for, the refused ones too.
    needed: usize,
    /// A write was refused since the last clear.
    refused: bool,
}

impl<const N: usize> FixedString<N> {
    pub const fn new() -> FixedString<N> {
        FixedString { len: 0, bytes: [0; N], needed: 0, refused: false }
    }

    /// The text, or the [`Overflow`] when any write since the last clear was refused.
    pub fn text(&self) -> Result<&str, Overflow> {
        if self.refused {
            return Err(Overflow { capacity: N, needed: self.needed });
        }
        Ok(self.as_str())
    }

    /// Whether a write since the last clear was refused (and so every later one).
    #[inline]
    pub const fn is_refused(&self) -> bool {
        self.refused
    }

    /// The bytes every write since the last clear asked for, the refused ones too.
    #[inline]
    pub const fn needed(&self) -> usize {
        self.needed
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        // SAFETY: `self.len <= N` is maintained by `new`, `clear`, and `try_push_str`, and
        // bytes `..self.len` are only ever written from valid UTF-8 `str`s.
        unsafe {
            let bytes = core::slice::from_raw_parts(self.bytes.as_ptr(), self.len);
            core::str::from_utf8_unchecked(bytes)
        }
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// `N`.
    #[inline]
    pub const fn capacity(&self) -> usize {
        N
    }

    /// `text` at the end, or handed back whole (nothing written) when it does not fit or an
    /// earlier write was refused (the refusal is sticky).
    pub fn try_push_str<'t>(&mut self, text: &'t str) -> Result<(), Full<&'t str>> {
        self.needed = self.needed.saturating_add(text.len());
        let Some(end) = self.len.checked_add(text.len()) else {
            self.refused = true;
            return Err(Full { value: text, cap: N });
        };
        if self.refused || end > N {
            self.refused = true;
            return Err(Full { value: text, cap: N });
        }
        if let Some(dst) = self.bytes.get_mut(self.len..end) {
            dst.copy_from_slice(text.as_bytes());
        }
        self.len = end;
        Ok(())
    }

    /// `char` at the end, or handed back when its UTF-8 does not fit.
    pub fn try_push(&mut self, char: char) -> Result<(), Full<char>> {
        let mut buf = [0; 4];
        self.try_push_str(char.encode_utf8(&mut buf)).map_err(|_| Full { value: char, cap: N })
    }

    /// Empties it, the refusal and the count too.
    pub fn clear(&mut self) {
        self.len = 0;
        self.needed = 0;
        self.refused = false;
    }
}

impl<const N: usize> Default for FixedString<N> {
    fn default() -> FixedString<N> {
        FixedString::new()
    }
}

impl<const N: usize> Deref for FixedString<N> {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

/// A write that does not fit fails with `fmt::Error` and writes nothing of that piece.
impl<const N: usize> fmt::Write for FixedString<N> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.try_push_str(text).map_err(|_| fmt::Error)
    }
}

impl<const N: usize> fmt::Debug for FixedString<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl<const N: usize> fmt::Display for FixedString<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl<const N: usize> PartialEq for FixedString<N> {
    fn eq(&self, other: &FixedString<N>) -> bool {
        self.as_str() == other.as_str()
    }
}

impl<const N: usize> Eq for FixedString<N> {}

impl<const N: usize> Hash for FixedString<N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

/// An allocator over `BYTES` bytes inside itself (see the module).
#[blaze::bump_alloc]
pub struct Inline<const BYTES: usize> {
    /// Bytes `..top` are handed out or wasted; `top..` are free.
    top: Cell<usize>,
    buf: UnsafeCell<[MaybeUninit<u8>; BYTES]>,
}

impl<const BYTES: usize> Inline<BYTES> {
    pub const fn new() -> Inline<BYTES> {
        Inline { top: Cell::new(0), buf: UnsafeCell::new([MaybeUninit::uninit(); BYTES]) }
    }

    /// Bytes handed out, padding and freed older blocks included.
    pub fn used(&self) -> usize {
        self.top.get()
    }

    pub fn remaining(&self) -> usize {
        BYTES - self.top.get()
    }

    /// Frees every block at once: `&mut self` shows none is live.
    pub fn reset(&mut self) {
        self.top.set(0);
    }

    #[inline]
    fn base(&self) -> *mut u8 {
        self.buf.get().cast()
    }

    /// The offset of a block of this buffer.
    #[inline]
    fn offset(&self, ptr: NonNull<u8>) -> usize {
        ptr.as_ptr() as usize - self.base() as usize
    }

    /// Whether the block at `start` of `size` bytes is the newest, ending at the top.
    #[inline]
    fn is_newest(&self, start: usize, size: usize) -> bool {
        start + size == self.top.get()
    }

    /// The block of `size` bytes at offset `start`.
    #[inline]
    fn block(&self, start: usize, size: usize) -> NonNull<[u8]> {
        // SAFETY: `start <= BYTES`, inside the buffer or one past it, which is not null.
        let ptr = unsafe { NonNull::new_unchecked(self.base().add(start)) };
        NonNull::slice_from_raw_parts(ptr, size)
    }
}

impl<const BYTES: usize> Default for Inline<BYTES> {
    fn default() -> Inline<BYTES> {
        Inline::new()
    }
}

impl<const BYTES: usize> fmt::Debug for Inline<BYTES> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Inline").field("bytes", &BYTES).field("used", &self.used()).finish()
    }
}

// SAFETY: `&Inline<BYTES>` allocates from a fixed stack buffer reclaimed in bulk when `Inline`
// drops; forgetting a handle never leaks memory past the `Inline`'s lifetime.
unsafe impl<const BYTES: usize> crate::BumpAlloc for &Inline<BYTES> {}

// SAFETY: a block is a range of the buffer below the top, handed out once; the top only moves
// down over the newest block when that block is freed or shrunk, so no two live blocks overlap.
// The buffer does not move while a block is live, because the allocator is this shared
// reference and the value cannot move while it is borrowed. Growing in place keeps the bytes;
// growing elsewhere copies them; nothing is asked of any other allocator.
unsafe impl<const BYTES: usize> Allocator for &Inline<BYTES> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            // A zero-sized block needs no buffer bytes; return an aligned dangling address.
            let ptr = ptr::without_provenance_mut::<u8>(layout.align());
            // SAFETY: an alignment is never zero.
            return Ok(NonNull::slice_from_raw_parts(unsafe { NonNull::new_unchecked(ptr) }, 0));
        }
        let top = self.top.get();
        let addr = self.base() as usize + top;
        let aligned = crate::raw::checked_align_up(addr, layout.align()).ok_or(AllocError)?;
        let start = top + (aligned - addr);
        let end = start.checked_add(layout.size()).ok_or(AllocError)?;
        if end > BYTES {
            return Err(AllocError);
        }
        self.top.set(end);
        Ok(self.block(start, layout.size()))
    }

    /// # Safety
    /// Relinquish a live block from this allocator with a layout that fits it.
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        let start = self.offset(ptr);
        if self.is_newest(start, layout.size()) {
            self.top.set(start);
        }
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size at least as large.
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if old.size() == 0 {
            return self.allocate(new);
        }
        let start = self.offset(ptr);
        if self.is_newest(start, old.size()) && ptr.as_ptr() as usize % new.align() == 0 {
            let end = start.checked_add(new.size()).ok_or(AllocError)?;
            if end > BYTES {
                return Err(AllocError);
            }
            self.top.set(end);
            return Ok(self.block(start, new.size()));
        }
        let block = self.allocate(new)?;
        // SAFETY: the old block holds `old.size()` bytes; the new one, just taken above the
        // top, is at least as large and does not overlap it.
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), block.cast::<u8>().as_ptr(), old.size()) };
        // An older block keeps its bytes until `reset`; there is nothing to free.
        Ok(block)
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size no larger.
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if old.size() == 0 {
            return self.allocate(new);
        }
        let start = self.offset(ptr);
        if new.size() == 0 {
            if self.is_newest(start, old.size()) {
                self.top.set(start);
            }
            return self.allocate(new);
        }
        if ptr.as_ptr() as usize % new.align() != 0 {
            let block = self.allocate(new)?;
            // SAFETY: the new block, above the top, holds `new.size() <= old.size()` bytes and
            // does not overlap the old one.
            unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), block.cast::<u8>().as_ptr(), new.size()) };
            return Ok(block);
        }
        if self.is_newest(start, old.size()) {
            self.top.set(start + new.size());
        }
        Ok(self.block(start, new.size()))
    }
}

// Sound under `min_specialization`: a concrete type, its lifetime and length standing once.
// The answer is decided on addresses alone, so a block of any other allocator (whose address
// may lie anywhere, or before this buffer: hence the checked offset) is safe to ask about.
impl<const BYTES: usize> crate::alloc_ref::ExtendTop for &Inline<BYTES> {
    /// # Safety
    /// As required by `ExtendTop`, exclusively own a live, nonempty bump block for the borrow.
    /// Keep its alignment and request at least its current size.
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> crate::alloc_ref::Extension {
        let addr = ptr.as_ptr() as usize;
        let Some(start) = addr.checked_sub(self.base() as usize) else {
            return Ok(None);
        };
        // A block of this buffer ends at or below the top; one that ends exactly there is the
        // newest (blocks never overlap). The planted bug of the two-vector control drops that
        // check: any block of the buffer grows over whatever follows it.
        #[cfg(test)]
        let newest = if crate::plant::on(crate::plant::Plant::ExtendIgnoresTop) {
            start.checked_add(old.size()).is_some_and(|end| end <= self.top.get())
        } else {
            start.checked_add(old.size()) == Some(self.top.get())
        };
        #[cfg(not(test))]
        let newest = start.checked_add(old.size()) == Some(self.top.get());
        if old.size() == 0 || !newest || addr % new.align() != 0 {
            return Ok(None);
        }
        match start.checked_add(new.size()) {
            Some(end) if end <= BYTES => {
                // The newest block ends at the top (or, planted, below it), so `start..end` is
                // that block and free bytes of the buffer.
                self.top.set(end.max(self.top.get()));
                Ok(Some(self.block(start, new.size())))
            }
            Some(_) | None => Ok(None),
        }
    }
}

#[cfg(test)]
mod inline_zst_tests {
    use core::alloc::{Allocator, Layout};

    use super::Inline;

    #[test]
    fn inline_zst_alloc_grow_shrink_and_deallocate_preserve_top() {
        let inline = Inline::<32>::new();
        let alloc = &inline;

        // Over-aligned ZST consumes zero bytes even when align > BYTES.
        let zst_over = Layout::from_size_align(0, 128).unwrap();
        let z1 = alloc.allocate(zst_over).unwrap();
        assert_eq!(z1.len(), 0);
        assert_eq!(z1.cast::<u8>().as_ptr() as usize % 128, 0);
        assert_eq!(inline.used(), 0);

        // Allocate a real block, then interleave ZST alloc/grow/shrink/dealloc.
        let l16 = Layout::from_size_align(16, 1).unwrap();
        let a = alloc.allocate(l16).unwrap();
        assert_eq!(inline.used(), 16);

        let z2 = alloc.allocate(Layout::from_size_align(0, 1).unwrap()).unwrap();
        assert_eq!(inline.used(), 16);

        // Growing a ZST block allocates a fresh block without colliding with `a`.
        // SAFETY: `z2` is a live zero-sized allocation from `alloc`.
        let grown = unsafe { alloc.grow(z2.cast(), Layout::from_size_align(0, 1).unwrap(), Layout::from_size_align(8, 1).unwrap()) }.unwrap();
        assert_eq!(grown.len(), 8);
        assert_eq!(inline.used(), 24);

        // Shrinking the newest block to zero rewinds `top` and returns an aligned dangling ZST.
        // SAFETY: `grown` is a live 8-byte allocation from `alloc`.
        let shrunk = unsafe { alloc.shrink(grown.cast(), Layout::from_size_align(8, 1).unwrap(), zst_over) }.unwrap();
        assert_eq!(shrunk.len(), 0);
        assert_eq!(shrunk.cast::<u8>().as_ptr() as usize % 128, 0);
        assert_eq!(inline.used(), 16);

        // SAFETY: `shrunk`, `z1`, and `a` are live allocations from `alloc` with matching layouts.
        unsafe {
            alloc.deallocate(shrunk.cast(), zst_over);
            alloc.deallocate(z1.cast(), zst_over);
            alloc.deallocate(a.cast(), l16);
        }
        assert_eq!(inline.used(), 0);
    }
}
