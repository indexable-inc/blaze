//! Zero-`Cow` ownership views and arena-backed string/slice builders (`bstd::ownership`).
//!
//! Pairs directly with Blaze's comptime `Borrowed<'a, T>` and `BorrowedExcept<'a, T, keys>`
//! transforms to eliminate `Cow<'a, str>` discriminant tags, runtime branches on every read,
//! and `Drop` glue:
//! - [`OwnedView`] projects an owned type (`CapString`, `CapVec<T>`, `CapBox<T>`, or any user
//!   struct paired with `Borrowed<'a, Self>`) into a zero-copy borrowed view without allocating.
//! - [`MaterializeOwned`] opts into allocating an owned copy via explicit `using alloc: Alloc<'_>`.
//! - [`ArenaBorrowBuf<'a>`] returns a plain `&'a str` / `&'a [T]` (16 bytes, 0 `Cow` tag,
//!   0 `Drop`) whether borrowed verbatim from the input slice OR bump-allocated into the scratch
//!   [`Arena<'a>`] when escaping/normalization is required.

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;
use core::mem::needs_drop;

use blaze_own::cap::{Box as CapBox, String as CapString, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, Arena, FrameString, FrameVec};

// ---------------------------------------------------------------------------
// OwnedView & MaterializeOwned (zero-Cow bridge for Borrowed<'a, T>)
// ---------------------------------------------------------------------------

/// Zero-`Cow` projection from an owned value to its borrowed view (`Borrowed<'a, Self>`).
pub trait OwnedView {
    /// Zero-copy borrowed representation tied to lifetime `'a`.
    type Borrowed<'a>
    where
        Self: 'a;

    /// Borrows `self` as a zero-copy view without allocating.
    fn as_borrowed(&self) -> Self::Borrowed<'_>;
}

impl OwnedView for CapString {
    type Borrowed<'a> = &'a str;

    #[inline(always)]
    fn as_borrowed(&self) -> Self::Borrowed<'_> {
        self.as_str()
    }
}

impl<T> OwnedView for CapVec<T> {
    type Borrowed<'a>
        = &'a [T]
    where
        T: 'a;

    #[inline(always)]
    fn as_borrowed(&self) -> Self::Borrowed<'_> {
        self.as_slice()
    }
}

impl<T> OwnedView for CapBox<T> {
    type Borrowed<'a>
        = &'a T
    where
        T: 'a;

    #[inline(always)]
    fn as_borrowed(&self) -> Self::Borrowed<'_> {
        core::ops::Deref::deref(self)
    }
}

impl<'b> OwnedView for FrameString<'b> {
    type Borrowed<'a>
        = &'a str
    where
        'b: 'a;

    #[inline(always)]
    fn as_borrowed(&self) -> Self::Borrowed<'_> {
        self.as_str()
    }
}

impl<'b, T> OwnedView for FrameVec<'b, T> {
    type Borrowed<'a>
        = &'a [T]
    where
        'b: 'a,
        T: 'a;

    #[inline(always)]
    fn as_borrowed(&self) -> Self::Borrowed<'_> {
        self.as_slice()
    }
}

impl OwnedView for str {
    type Borrowed<'a> = &'a str;

    #[inline(always)]
    fn as_borrowed(&self) -> Self::Borrowed<'_> {
        self
    }
}

impl<T> OwnedView for [T] {
    type Borrowed<'a>
        = &'a [T]
    where
        T: 'a;

    #[inline(always)]
    fn as_borrowed(&self) -> Self::Borrowed<'_> {
        self
    }
}

/// Opt-in materialization from a borrowed view into an owned value backed by `using alloc: Alloc<'_>`.
pub trait MaterializeOwned<Owned> {
    /// Allocates an owned copy of `self` in the ambient `alloc` capability.
    fn materialize_owned(&self) -> Result<Owned, AllocFailure> using alloc: Alloc<'_>;
}

impl MaterializeOwned<CapString> for str {
    #[inline]
    fn materialize_owned(&self) -> Result<CapString, AllocFailure> using alloc: Alloc<'_> {
        CapString::try_from_str(self)
    }
}

impl MaterializeOwned<CapString> for &str {
    #[inline]
    fn materialize_owned(&self) -> Result<CapString, AllocFailure> using alloc: Alloc<'_> {
        CapString::try_from_str(self)
    }
}

impl<T: Copy> MaterializeOwned<CapVec<T>> for [T] {
    #[inline]
    fn materialize_owned(&self) -> Result<CapVec<T>, AllocFailure> using alloc: Alloc<'_> {
        CapVec::try_from_slice(self)
    }
}

impl<T: Copy> MaterializeOwned<CapVec<T>> for &[T] {
    #[inline]
    fn materialize_owned(&self) -> Result<CapVec<T>, AllocFailure> using alloc: Alloc<'_> {
        CapVec::try_from_slice(self)
    }
}

// ---------------------------------------------------------------------------
// ArenaBorrowBuf<'a> — Zero-Cow, Zero-Drop Arena String/Slice Helpers
// ---------------------------------------------------------------------------

/// 8-byte, `Copy`, zero-`Drop` scratch-arena helper that produces plain `&'a str` and `&'a [T]`
/// whether borrowed verbatim from input OR bump-allocated into `arena` — eliminating `Cow<'a, T>`
/// tags and destructors completely.
#[blaze::capability]
#[derive(Clone, Copy)]
pub struct ArenaBorrowBuf<'a> {
    arena: Arena<'a>,
}

const _: () = assert!(!needs_drop::<ArenaBorrowBuf<'static>>());

impl<'a> ArenaBorrowBuf<'a> {
    /// Wraps a scratch bump [`Arena<'a>`].
    #[inline(always)]
    #[must_use]
    pub const fn new(arena: Arena<'a>) -> Self {
        Self { arena }
    }

    /// Returns the underlying [`Arena<'a>`] handle.
    #[inline(always)]
    #[must_use]
    pub const fn arena(self) -> Arena<'a> {
        self.arena
    }

    /// Returns `input` verbatim as `&'a str` when `needs_transform` is `false` (zero copies,
    /// zero arena bytes); otherwise builds a transformed `&'a str` inside the scratch arena.
    #[inline]
    pub fn borrow_or_alloc_str<F>(
        self,
        input: &'a str,
        needs_transform: bool,
        transform: F,
    ) -> Result<&'a str, AllocFailure>
    where
        F: FnOnce(&str, &mut FrameString<'a>, &Arena<'a>) -> Result<(), AllocFailure>,
    {
        if !needs_transform {
            return Ok(input);
        }
        let mut buf = FrameString::try_with_capacity_in(&self.arena, input.len())?;
        transform(input, &mut buf, &self.arena)?;
        Ok(buf.into_str())
    }

    /// Returns `input` verbatim when it contains no ASCII uppercase bytes (zero copies, zero
    /// arena bytes); otherwise allocates an ASCII-lowercased `&'a str` in `self.arena`.
    #[inline]
    pub fn borrow_or_ascii_lowercase(self, input: &'a str) -> Result<&'a str, AllocFailure> {
        let has_upper = input.bytes().any(|b| b.is_ascii_uppercase());
        if !has_upper {
            return Ok(input);
        }
        let mut buf = FrameString::try_from_str_in(&self.arena, input)?;
        buf.as_mut_str().make_ascii_lowercase();
        Ok(buf.into_str())
    }

    /// Returns `input` verbatim when `escape` does not appear (zero copies, zero arena bytes);
    /// otherwise decodes escape sequences into `self.arena` and returns the plain `&'a str`.
    pub fn borrow_or_unescape<F>(
        self,
        input: &'a str,
        escape: char,
        mut decode: F,
    ) -> Result<&'a str, AllocFailure>
    where
        F: FnMut(char) -> Option<char>,
    {
        if !input.contains(escape) {
            return Ok(input);
        }
        let mut buf = FrameString::try_with_capacity_in(&self.arena, input.len())?;
        let mut chars = input.chars();
        while let Some(ch) = chars.next() {
            if ch == escape {
                match chars.next() {
                    Some(next) => {
                        let mapped = decode(next).unwrap_or(next);
                        buf.try_push(&self.arena, mapped)?;
                    }
                    None => buf.try_push(&self.arena, escape)?,
                }
            } else {
                buf.try_push(&self.arena, ch)?;
            }
        }
        Ok(buf.into_str())
    }

    /// Copies `text` into `self.arena` and returns a plain `&'a str`.
    #[inline]
    pub fn alloc_str(self, text: &str) -> Result<&'a str, AllocFailure> {
        self.arena.try_put_str(text)
    }

    /// Concatenates `parts` into a single contiguous `&'a str` in `self.arena` (one allocation).
    pub fn concat_strs(self, parts: &[&str]) -> Result<&'a str, AllocFailure> {
        if parts.is_empty() {
            return Ok("");
        }
        let mut total = 0usize;
        for &part in parts {
            total = total.checked_add(part.len()).ok_or(AllocFailure::CapacityOverflow {
                what: "str",
                len: total,
                additional: part.len(),
            })?;
        }
        let mut buf = FrameString::try_with_capacity_in(&self.arena, total)?;
        for &part in parts {
            buf.try_push_str(&self.arena, part)?;
        }
        Ok(buf.into_str())
    }

    /// Joins `parts` with `sep`, returning `""` for 0 parts and borrowing `parts[0]` verbatim
    /// with ZERO allocation when `parts.len() == 1`.
    pub fn join_borrowed(self, parts: &[&'a str], sep: &str) -> Result<&'a str, AllocFailure> {
        match parts {
            [] => Ok(""),
            [only] => Ok(only),
            _ => {
                let mut total = 0usize;
                for (i, &part) in parts.iter().enumerate() {
                    if i > 0 {
                        total = total.checked_add(sep.len()).ok_or(
                            AllocFailure::CapacityOverflow {
                                what: "str",
                                len: total,
                                additional: sep.len(),
                            },
                        )?;
                    }
                    total = total.checked_add(part.len()).ok_or(
                        AllocFailure::CapacityOverflow {
                            what: "str",
                            len: total,
                            additional: part.len(),
                        },
                    )?;
                }
                let mut buf = FrameString::try_with_capacity_in(&self.arena, total)?;
                for (i, &part) in parts.iter().enumerate() {
                    if i > 0 {
                        buf.try_push_str(&self.arena, sep)?;
                    }
                    buf.try_push_str(&self.arena, part)?;
                }
                Ok(buf.into_str())
            }
        }
    }

    /// Returns `input` verbatim as `&'a [T]` when `needs_transform` is `false` (zero copies,
    /// zero arena bytes); otherwise builds a transformed `&'a [T]` in `self.arena`.
    #[inline]
    pub fn borrow_or_alloc_slice<T: Copy, F>(
        self,
        input: &'a [T],
        needs_transform: bool,
        transform: F,
    ) -> Result<&'a [T], AllocFailure>
    where
        F: FnOnce(&[T], &mut FrameVec<'a, T>, &Arena<'a>) -> Result<(), AllocFailure>,
    {
        if !needs_transform {
            return Ok(input);
        }
        let mut buf = FrameVec::try_with_capacity_in(&self.arena, input.len())?;
        transform(input, &mut buf, &self.arena)?;
        let out: &'a [T] = buf.into_slice();
        Ok(out)
    }

    /// Copies `items` into `self.arena` and returns a plain `&'a [T]`.
    #[inline]
    pub fn alloc_slice<T: Copy>(self, items: &[T]) -> Result<&'a [T], AllocFailure> {
        let out: &'a [T] = self.arena.try_put_slice(items)?;
        Ok(out)
    }

    /// Places a `!needs_drop` value into `self.arena` and returns `&'a T` (zero `Drop`).
    #[inline]
    pub fn alloc_val<T>(self, value: T) -> Result<&'a T, AllocFailure> {
        self.arena.try_put(value).map(|r| -> &'a T { r }).map_err(|r| r.why)
    }

    /// Opens an incremental zero-`Cow` string builder backed by `self.arena`.
    #[inline]
    #[must_use]
    pub const fn str_builder(self) -> ArenaStrBuilder<'a> {
        ArenaStrBuilder::new(self.arena)
    }

    /// Opens an incremental zero-`Cow` slice builder backed by `self.arena`.
    #[inline]
    #[must_use]
    pub const fn slice_builder<T>(self) -> ArenaSliceBuilder<'a, T> {
        ArenaSliceBuilder::new(self.arena)
    }
}

impl fmt::Debug for ArenaBorrowBuf<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ArenaBorrowBuf").finish_non_exhaustive()
    }
}

/// Incremental scratch-arena string builder (`core::fmt::Write`-compatible) that freezes into a
/// plain `&'a str` with zero `Cow` tag and zero `Drop`.
#[blaze::capability]
pub struct ArenaStrBuilder<'a> {
    arena: Arena<'a>,
    buf: FrameString<'a>,
    failed: Option<AllocFailure>,
}

impl<'a> ArenaStrBuilder<'a> {
    /// Creates an empty builder without allocating until the first push.
    #[inline]
    #[must_use]
    pub const fn new(arena: Arena<'a>) -> Self {
        Self { arena, buf: FrameString::new(), failed: None }
    }

    /// Pre-reserves `capacity` bytes in `arena`.
    #[inline]
    pub fn try_with_capacity(arena: Arena<'a>, capacity: usize) -> Result<Self, AllocFailure> {
        let buf = FrameString::try_with_capacity_in(&arena, capacity)?;
        Ok(Self { arena, buf, failed: None })
    }

    /// Current length in UTF-8 bytes.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.buf.len()
    }

    /// Returns `true` iff no bytes have been pushed yet.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.buf.is_empty()
    }

    /// Borrows the text written so far.
    #[inline]
    #[must_use]
    pub fn as_str(&self) -> &str {
        self.buf.as_str()
    }

    /// Appends `text` into the scratch arena.
    #[inline]
    pub fn try_push_str(&mut self, text: &str) -> Result<(), AllocFailure> {
        if let Some(err) = self.failed {
            return Err(err);
        }
        if let Err(err) = self.buf.try_push_str(&self.arena, text) {
            self.failed = Some(err);
            return Err(err);
        }
        Ok(())
    }

    /// Appends one Unicode scalar value `ch` into the scratch arena.
    #[inline]
    pub fn try_push(&mut self, ch: char) -> Result<(), AllocFailure> {
        if let Some(err) = self.failed {
            return Err(err);
        }
        if let Err(err) = self.buf.try_push(&self.arena, ch) {
            self.failed = Some(err);
            return Err(err);
        }
        Ok(())
    }

    /// Freezes the builder into a plain `&'a str` (0 `Cow` tag, 0 `Drop`), returning the first
    /// recorded [`AllocFailure`] if any write failed.
    #[inline]
    pub fn finish(self) -> Result<&'a str, AllocFailure> {
        if let Some(err) = self.failed {
            return Err(err);
        }
        Ok(self.buf.into_str())
    }
}

impl fmt::Write for ArenaStrBuilder<'_> {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.try_push_str(s).is_err() {
            return Err(fmt::Error);
        }
        Ok(())
    }

    #[inline]
    fn write_char(&mut self, c: char) -> fmt::Result {
        if self.try_push(c).is_err() {
            return Err(fmt::Error);
        }
        Ok(())
    }
}

/// Incremental scratch-arena slice builder that freezes into a plain `&'a [T]` with zero `Cow`
/// tag and zero `Drop`.
#[blaze::capability]
pub struct ArenaSliceBuilder<'a, T> {
    arena: Arena<'a>,
    buf: FrameVec<'a, T>,
}

impl<'a, T> ArenaSliceBuilder<'a, T> {
    /// Creates an empty slice builder without allocating until the first push.
    #[inline]
    #[must_use]
    pub const fn new(arena: Arena<'a>) -> Self {
        Self { arena, buf: FrameVec::new() }
    }

    /// Pre-reserves room for `capacity` elements in `arena`.
    #[inline]
    pub fn try_with_capacity(arena: Arena<'a>, capacity: usize) -> Result<Self, AllocFailure> {
        let buf = FrameVec::try_with_capacity_in(&arena, capacity)?;
        Ok(Self { arena, buf })
    }

    /// Number of elements pushed so far.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.buf.len()
    }

    /// Returns `true` iff no elements have been pushed yet.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.buf.is_empty()
    }

    /// Borrows the elements written so far.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[T] {
        self.buf.as_slice()
    }

    /// Appends one element into the scratch arena.
    #[inline]
    pub fn try_push(&mut self, value: T) -> Result<(), AllocFailure> {
        self.buf.try_push(&self.arena, value).map_err(|r| r.why)
    }

    /// Appends a slice of `Copy` elements into the scratch arena.
    #[inline]
    pub fn try_extend_from_slice(&mut self, items: &[T]) -> Result<(), AllocFailure>
    where
        T: Copy,
    {
        self.buf.try_extend_from_slice(&self.arena, items)
    }

    /// Freezes the builder into a plain `&'a [T]` (0 `Cow` tag, 0 `Drop`).
    #[inline]
    #[must_use]
    pub fn finish(self) -> &'a [T]
    where
        T: Copy,
    {
        self.buf.into_slice()
    }
}

#[cfg(test)]
mod tests {
    use core::fmt::Write;
    use core::ptr;

    use blaze_own::cap::{String as CapString, Vec as CapVec};
    use blaze_own::testing::heap;
    use blaze_own::{Arena, DropWith, Erased, Inline, LinearGuard};

    use super::{ArenaBorrowBuf, MaterializeOwned, OwnedView};

    #[test]
    fn arena_borrow_buf_borrows_verbatim_or_bumps_into_arena_without_cow_tag() {
        let backing = Inline::<4096>::new();
        let erased = Erased::new(&backing);
        let arena = Arena::of_frame(&erased);
        let scratch = ArenaBorrowBuf::new(arena);

        // 1. Already-lowercase input is returned verbatim (exact pointer identity, 0 bytes copied).
        let clean = "api.blaze.dev";
        let out_clean: &str = scratch.borrow_or_ascii_lowercase(clean).expect("borrow clean");
        assert_eq!(out_clean, clean);
        assert!(ptr::eq(out_clean.as_ptr(), clean.as_ptr()));

        // 2. Mixed-case input is bump-allocated into the scratch arena as the exact same `&str` type.
        let mixed = "API.Blaze.Dev";
        let out_lower: &str = scratch.borrow_or_ascii_lowercase(mixed).expect("alloc lower");
        assert_eq!(out_lower, "api.blaze.dev");
        assert!(!ptr::eq(out_lower.as_ptr(), mixed.as_ptr()));

        // 3. Unescape fast path borrows verbatim; escaped path decodes into arena.
        let plain = "hello/world";
        let u_plain = scratch
            .borrow_or_unescape(plain, '\\', |c| match c {
                'n' => Some('\n'),
                't' => Some('\t'),
                other => Some(other),
            })
            .expect("unescape plain");
        assert!(ptr::eq(u_plain.as_ptr(), plain.as_ptr()));

        let escaped = r"line1\nline2\t\\ok";
        let u_esc = scratch
            .borrow_or_unescape(escaped, '\\', |c| match c {
                'n' => Some('\n'),
                't' => Some('\t'),
                other => Some(other),
            })
            .expect("unescape escaped");
        assert_eq!(u_esc, "line1\nline2\t\\ok");

        // 4. `join_borrowed` borrows single element with zero allocation and allocates for >= 2.
        let single_parts = [clean];
        let joined_single = scratch.join_borrowed(&single_parts, "/").expect("single join");
        assert!(ptr::eq(joined_single.as_ptr(), clean.as_ptr()));

        let multi_parts = ["api.blaze.dev", "v1", "items"];
        let joined_multi = scratch.join_borrowed(&multi_parts, "/").expect("multi join");
        assert_eq!(joined_multi, "api.blaze.dev/v1/items");

        // 5. Incremental `ArenaStrBuilder` supports `fmt::Write` and freezes to `&str`.
        let mut sb = scratch.str_builder();
        write!(&mut sb, "port={}", 443u16).expect("fmt write");
        let built: &str = sb.finish().expect("finish str");
        assert_eq!(built, "port=443");

        // 6. Slice borrow-or-alloc borrows untouched slice verbatim and allocates on transform.
        let nums = [1u32, 2, 3];
        let borrowed_nums = scratch
            .borrow_or_alloc_slice(&nums, false, |_, _, _| Ok(()))
            .expect("borrow slice");
        assert!(ptr::eq(borrowed_nums.as_ptr(), nums.as_ptr()));

        let doubled = scratch
            .borrow_or_alloc_slice(&nums, true, |src, dst, ar| {
                for &n in src {
                    dst.try_push(ar, n * 2).map_err(|r| r.why)?;
                }
                Ok(())
            })
            .expect("alloc doubled");
        assert_eq!(doubled, &[2, 4, 6]);
        assert!(!ptr::eq(doubled.as_ptr(), nums.as_ptr()));
    }

    #[test]
    fn owned_view_and_materialize_owned_roundtrip() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let owned_s = LinearGuard::new(
                "blaze-zero-cow".materialize_owned().expect("materialize str"),
                move |s: CapString| s.drop_with(alloc),
            );
            assert_eq!(owned_s.as_borrowed(), "blaze-zero-cow");

            let slice: &[u32] = &[10, 20, 30];
            let owned_v = LinearGuard::new(
                slice.materialize_owned().expect("materialize slice"),
                move |v: CapVec<u32>| v.drop_with(alloc),
            );
            assert_eq!(owned_v.as_borrowed(), &[10, 20, 30]);
        }
    }
}
