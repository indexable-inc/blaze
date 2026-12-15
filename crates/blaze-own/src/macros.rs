// Slice behavior is independent of storage. I and J are either length widths or allocators.
// Only like families compare across different widths or allocators.
macro_rules! impl_vec_slice_traits {
    ($bound:ident, $vec:ty, $other:ty) => {
        impl<T, I: $bound> Deref for $vec {
            type Target = [T];

            #[inline]
            fn deref(&self) -> &[T] {
                self.as_slice()
            }
        }

        impl<T, I: $bound> DerefMut for $vec {
            #[inline]
            fn deref_mut(&mut self) -> &mut [T] {
                self.as_mut_slice()
            }
        }

        impl<T, I: $bound> AsRef<[T]> for $vec {
            #[inline]
            fn as_ref(&self) -> &[T] {
                self.as_slice()
            }
        }

        impl<T, I: $bound> AsMut<[T]> for $vec {
            #[inline]
            fn as_mut(&mut self) -> &mut [T] {
                self.as_mut_slice()
            }
        }

        impl<T, I: $bound> Borrow<[T]> for $vec {
            #[inline]
            fn borrow(&self) -> &[T] {
                self.as_slice()
            }
        }

        impl<T, I: $bound> BorrowMut<[T]> for $vec {
            #[inline]
            fn borrow_mut(&mut self) -> &mut [T] {
                self.as_mut_slice()
            }
        }

        impl<T: core::fmt::Debug, I: $bound> core::fmt::Debug for $vec {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Debug::fmt(self.as_slice(), f)
            }
        }

        impl<T: PartialEq<U>, U, I: $bound, J: $bound> PartialEq<$other> for $vec {
            #[inline]
            fn eq(&self, other: &$other) -> bool {
                self.as_slice() == other.as_slice()
            }
        }

        impl<T: PartialEq<U>, U, I: $bound> PartialEq<[U]> for $vec {
            #[inline]
            fn eq(&self, other: &[U]) -> bool {
                self.as_slice() == other
            }
        }

        impl<T: PartialEq<U>, U, I: $bound> PartialEq<&[U]> for $vec {
            #[inline]
            fn eq(&self, other: &&[U]) -> bool {
                self.as_slice() == *other
            }
        }

        impl<T: PartialEq<U>, U, I: $bound, const N: usize> PartialEq<[U; N]> for $vec {
            #[inline]
            fn eq(&self, other: &[U; N]) -> bool {
                self.as_slice() == other.as_slice()
            }
        }

        impl<T: Eq, I: $bound> Eq for $vec {}

        impl<T: PartialOrd, I: $bound> PartialOrd for $vec {
            #[inline]
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                PartialOrd::partial_cmp(self.as_slice(), other.as_slice())
            }
        }

        impl<T: Ord, I: $bound> Ord for $vec {
            #[inline]
            fn cmp(&self, other: &Self) -> Ordering {
                Ord::cmp(self.as_slice(), other.as_slice())
            }
        }

        impl<T: Hash, I: $bound> Hash for $vec {
            #[inline]
            fn hash<H: Hasher>(&self, state: &mut H) {
                self.as_slice().hash(state);
            }
        }
    };
}

// Vec's indexing has its own effect annotations. Only the LenIdx families share these impls.
macro_rules! impl_vec_index {
    ($vec:ty) => {
        impl<T, I: LenIdx, Idx: SliceIndex<[T]>> Index<Idx> for $vec {
            type Output = Idx::Output;

            #[inline]
            fn index(&self, index: Idx) -> &Self::Output {
                Index::index(self.as_slice(), index)
            }
        }

        impl<T, I: LenIdx, Idx: SliceIndex<[T]>> IndexMut<Idx> for $vec {
            #[inline]
            fn index_mut(&mut self, index: Idx) -> &mut Self::Output {
                IndexMut::index_mut(self.as_mut_slice(), index)
            }
        }
    };
}

macro_rules! impl_vec_ref_iter {
    ($bound:ident, $vec:ty) => {
        impl<'a, T, I: $bound> IntoIterator for &'a $vec {
            type Item = &'a T;
            type IntoIter = slice::Iter<'a, T>;

            #[inline]
            fn into_iter(self) -> Self::IntoIter {
                self.as_slice().iter()
            }
        }

        impl<'a, T, I: $bound> IntoIterator for &'a mut $vec {
            type Item = &'a mut T;
            type IntoIter = slice::IterMut<'a, T>;

            #[inline]
            fn into_iter(self) -> Self::IntoIter {
                self.as_mut_slice().iter_mut()
            }
        }
    };
}

/// A [`Vec`](crate::Vec) of the values given, in the allocator given first:
/// `vec_in![alloc; a, b, c]`, or `vec_in![alloc; value; n]` for `n` clones of `value`. There is
/// no form without an allocator.
#[macro_export]
macro_rules! vec_in {
    ($alloc:expr $(;)?) => {
        $crate::Vec::new_in($alloc)
    };
    ($alloc:expr; $value:expr; $n:expr) => {
        $crate::Vec::from_elem_in($value, $n, $alloc)
    };
    ($alloc:expr; $($value:expr),* $(,)?) => {
        $crate::Vec::from_array_in([$($value),*], $alloc)
    };
}

/// `format!` into the allocator given first: `format_in!(frame, "{name}-{n}")` is a
/// [`String<&Frame>`](crate::String).
#[macro_export]
macro_rules! format_in {
    ($alloc:expr, $($arg:tt)*) => {
        $crate::text::format($alloc, ::core::format_args!($($arg)*))
    };
}

/// `format!` into the arena given first: `frame_format!(arena, "{name}-{n}")` is a
/// [`FrameString<'a>`](crate::FrameString) for an `arena: Arena<'a>` (or `&Arena<'a>`), the
/// unmanaged form of `format_in!` (`.into_str()` when it is finished). The whole text in one
/// call: `blaze_text::text_in_arena` when the parts are `Put` writes instead of `Display`.
#[macro_export]
macro_rules! frame_format {
    ($arena:expr, $($arg:tt)*) => {{
        // A coercion site: `&Arena` as it is, `&&Arena` by auto-deref.
        let arena: &$crate::Arena<'_> = &$arena;
        $crate::frame_string::frame_format(arena, ::core::format_args!($($arg)*))
    }};
}

/// `format!` appended to the caller's buffer, in place of a new string: `format_into!(&mut
/// buf, "{name}-{n}")` writes into `buf` (a [`String<A>`](crate::String) or any `fmt::Write`),
/// so a loop that formats reuses one buffer and allocates only when it grows.
#[macro_export]
macro_rules! format_into {
    ($out:expr, $($arg:tt)*) => {
        $crate::text::format_into($out, ::core::format_args!($($arg)*))
    };
}

// Box, Rc and Arc compare, format and hash the value behind Deref, never the
// address or the allocator. Each module defines its own access to the value.
macro_rules! impl_owner_traits {
    ($owner:ident) => {
        impl<T: ?Sized, A: Allocator> AsRef<T> for $owner<T, A> {
            fn as_ref(&self) -> &T {
                self
            }
        }

        impl<T: ?Sized, A: Allocator> Borrow<T> for $owner<T, A> {
            fn borrow(&self) -> &T {
                self
            }
        }

        impl<T: ?Sized + fmt::Debug, A: Allocator> fmt::Debug for $owner<T, A> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Debug::fmt(&**self, f)
            }
        }

        impl<T: ?Sized + fmt::Display, A: Allocator> fmt::Display for $owner<T, A> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(&**self, f)
            }
        }

        impl<T: ?Sized + PartialEq, A: Allocator> PartialEq for $owner<T, A> {
            #[inline]
            fn eq(&self, other: &$owner<T, A>) -> bool {
                PartialEq::eq(&**self, &**other)
            }
        }

        impl<T: ?Sized + Eq, A: Allocator> Eq for $owner<T, A> {}

        impl<T: ?Sized + PartialOrd, A: Allocator> PartialOrd for $owner<T, A> {
            #[inline]
            fn partial_cmp(&self, other: &$owner<T, A>) -> Option<Ordering> {
                PartialOrd::partial_cmp(&**self, &**other)
            }
        }

        impl<T: ?Sized + Ord, A: Allocator> Ord for $owner<T, A> {
            #[inline]
            fn cmp(&self, other: &$owner<T, A>) -> Ordering {
                Ord::cmp(&**self, &**other)
            }
        }

        impl<T: ?Sized + Hash, A: Allocator> Hash for $owner<T, A> {
            #[inline]
            fn hash<H: Hasher>(&self, state: &mut H) {
                (**self).hash(state);
            }
        }
    };
}

/// Zero-proc-macro declarative macro that generates `From<Inner>` for each single-payload
/// variant of an enum without hand-writing repetitive `impl From<...> for ...` blocks.
///
/// Lives in `blaze-own` so every leaf crate can use `blaze_own::enum_from!` without depending on
/// `blaze-std` (which re-exports it as `bstd::enum_from!`).
///
/// # Examples
/// ```ignore
/// blaze_own::enum_from!(AppError { Io(IoErr), Parse(ParseErr) });
/// blaze_own::enum_from!(<'a, T: Copy> GenericErr<'a, T> { Borrowed(&'a str), Val(T) });
/// ```
#[macro_export]
macro_rules! enum_from {
    (
        $name:ident {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl ::core::convert::From<$ty> for $name {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$lt:lifetime> $name:ident<$ga:lifetime> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$lt> ::core::convert::From<$ty> for $name<$ga> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$t:ident> $name:ident<$gt:ident> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$t> ::core::convert::From<$ty> for $name<$gt> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$lt:lifetime, $t:ident> $name:ident<$ga:lifetime, $gt:ident> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$lt, $t> ::core::convert::From<$ty> for $name<$ga, $gt> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$lt:lifetime, $t:ident : $tb:path> $name:ident<$ga:lifetime, $gt:ident> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$lt, $t: $tb> ::core::convert::From<$ty> for $name<$ga, $gt> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$t1:ident, $t2:ident> $name:ident<$g1:ident, $g2:ident> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$t1, $t2> ::core::convert::From<$ty> for $name<$g1, $g2> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
}

#[cfg(test)]
mod enum_from_tests {
    #[derive(Debug, PartialEq, Eq)]
    struct Alpha(u32);
    #[derive(Debug, PartialEq, Eq)]
    struct Beta(u8);

    #[derive(Debug, PartialEq, Eq)]
    enum Simple {
        A(Alpha),
        B(Beta),
        Unit,
    }
    enum_from!(Simple { A(Alpha), B(Beta) });

    #[derive(Debug, PartialEq, Eq)]
    struct Wrap<T>(T);

    #[derive(Debug, PartialEq, Eq)]
    enum Generic<'a, T> {
        Text(&'a str),
        Owned(Wrap<T>),
    }
    enum_from!(<'a, T> Generic<'a, T> { Text(&'a str), Owned(Wrap<T>) });

    #[test]
    fn enum_from_generates_concrete_and_generic_impls() {
        let a: Simple = Alpha(7).into();
        let b: Simple = Beta(3).into();
        assert_eq!(a, Simple::A(Alpha(7)));
        assert_eq!(b, Simple::B(Beta(3)));
        assert_ne!(a, Simple::Unit);

        let t: Generic<'_, u64> = "hi".into();
        let o: Generic<'_, u64> = Wrap(42u64).into();
        assert_eq!(t, Generic::Text("hi"));
        assert_eq!(o, Generic::Owned(Wrap(42)));
    }
}

// For strings whose private byte vector is always valid UTF-8. Only the owner
// decides how to grow, shrink or release the allocation.
macro_rules! utf8_buffer_methods {
    () => {
        /// Views the string contents as `&str`.
        #[inline(always)]
        pub fn as_str(&self) -> &str {
            // SAFETY: `self.bytes` maintains the valid-UTF-8 invariant across all mutations.
            unsafe { str::from_utf8_unchecked(self.bytes.as_slice()) }
        }

        /// Views the string contents as `&mut str`.
        #[inline(always)]
        pub fn as_mut_str(&mut self) -> &mut str {
            // SAFETY: `self.bytes` is valid UTF-8, and `&mut str` preserves UTF-8 validity.
            unsafe { str::from_utf8_unchecked_mut(self.bytes.as_mut_slice()) }
        }

        /// Views the underlying UTF-8 bytes as `&[u8]`.
        #[inline(always)]
        pub fn as_bytes(&self) -> &[u8] {
            self.bytes.as_slice()
        }

        /// Length of the string in bytes.
        #[inline(always)]
        pub fn len(&self) -> usize {
            self.bytes.len()
        }

        /// Returns `true` if the string has a byte length of `0`.
        #[inline(always)]
        pub fn is_empty(&self) -> bool {
            self.bytes.is_empty()
        }

        /// Allocated capacity in bytes.
        #[inline(always)]
        pub fn capacity(&self) -> usize {
            self.bytes.capacity()
        }

        /// Clears the string to length `0` while keeping its allocated buffer.
        #[inline]
        pub fn clear(&mut self) {
            self.bytes.clear();
        }
    };
}

// Both branded strings delegate growth and allocation diagnostics to their
// byte vectors. Appending a complete UTF-8 slice reserves before writing.
macro_rules! branded_string_methods {
    ($vec:ident, $arg:ident: $brand:ty) => {
        /// Creates an empty string without allocating.
        #[inline]
        pub const fn new() -> Self {
            Self { bytes: $vec::new() }
        }

        /// Creates an empty string with room for at least `capacity` bytes.
        #[inline]
        pub fn try_with_capacity_in<A: Allocator>(
            $arg: &$brand,
            capacity: usize,
        ) -> Result<Self, AllocFailure> {
            Ok(Self { bytes: $vec::try_with_capacity_in($arg, capacity)? })
        }

        /// [`Self::try_with_capacity_in`], panicking with [`AllocFailure`] on refusal.
        #[inline]
        #[track_caller]
        pub fn with_capacity_in<A: Allocator>($arg: &$brand, capacity: usize) -> Self {
            Self { bytes: $vec::with_capacity_in($arg, capacity) }
        }

        /// Copies `text`, returning [`AllocFailure`] on overflow or refusal.
        #[inline]
        pub fn try_from_str_in<A: Allocator>(
            $arg: &$brand,
            text: &str,
        ) -> Result<Self, AllocFailure> {
            Ok(Self { bytes: $vec::try_from_slice_in($arg, text.as_bytes())? })
        }

        /// [`Self::try_from_str_in`], panicking with [`AllocFailure`] on refusal.
        #[inline]
        #[track_caller]
        pub fn from_str_in<A: Allocator>($arg: &$brand, text: &str) -> Self {
            Self { bytes: $vec::from_slice_in($arg, text.as_bytes()) }
        }

        /// Length in the native index width `I`.
        #[inline]
        pub fn len_idx(&self) -> I {
            self.bytes.len_idx()
        }

        /// Allocated capacity in the native index width `I`.
        #[inline]
        pub fn cap_idx(&self) -> I {
            self.bytes.cap_idx()
        }

        /// Reserves room for at least `additional` more bytes (amortized doubling).
        #[inline]
        pub fn try_reserve<A: Allocator>(
            &mut self,
            $arg: &$brand,
            additional: usize,
        ) -> Result<(), AllocFailure> {
            self.bytes.try_reserve($arg, additional)
        }

        /// [`Self::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
        #[inline]
        #[track_caller]
        pub fn reserve<A: Allocator>(&mut self, $arg: &$brand, additional: usize) {
            self.bytes.reserve($arg, additional);
        }

        /// Reserves room for at least `additional` more bytes without exponential over-allocation.
        #[inline]
        pub fn try_reserve_exact<A: Allocator>(
            &mut self,
            $arg: &$brand,
            additional: usize,
        ) -> Result<(), AllocFailure> {
            self.bytes.try_reserve_exact($arg, additional)
        }

        /// [`Self::try_reserve_exact`], panicking with [`AllocFailure`] on overflow or OOM.
        #[inline]
        #[track_caller]
        pub fn reserve_exact<A: Allocator>(&mut self, $arg: &$brand, additional: usize) {
            self.bytes.reserve_exact($arg, additional);
        }

        /// Appends `text` to `self`, leaving `self` unchanged if allocation fails.
        #[inline]
        pub fn try_push_str<A: Allocator>(
            &mut self,
            $arg: &$brand,
            text: &str,
        ) -> Result<(), AllocFailure> {
            self.bytes.try_extend_from_slice($arg, text.as_bytes())
        }

        /// Appends `text` to `self`; panics with [`AllocFailure`] on overflow or OOM.
        #[inline]
        #[track_caller]
        pub fn push_str<A: Allocator>(&mut self, $arg: &$brand, text: &str) {
            self.bytes.extend_from_slice($arg, text.as_bytes());
        }

        /// Appends a single Unicode scalar `ch` to `self`, leaving `self` unchanged on OOM.
        #[inline]
        pub fn try_push<A: Allocator>(
            &mut self,
            $arg: &$brand,
            ch: char,
        ) -> Result<(), AllocFailure> {
            let mut buf = [0u8; 4];
            self.try_push_str($arg, ch.encode_utf8(&mut buf))
        }

        /// Appends a single Unicode scalar `ch` to `self`; panics with [`AllocFailure`] on OOM.
        #[inline]
        #[track_caller]
        pub fn push<A: Allocator>(&mut self, $arg: &$brand, ch: char) {
            let mut buf = [0u8; 4];
            self.push_str($arg, ch.encode_utf8(&mut buf));
        }

        /// Removes and returns the last character, or `None` if empty.
        #[inline]
        pub fn pop(&mut self) -> Option<char> {
            let ch = self.as_str().chars().next_back()?;
            self.bytes.truncate(self.len() - ch.len_utf8());
            Some(ch)
        }
    };
}

// A borrowed str and its owner must agree on equality, order and hashing.
// The two type parameters allow comparing across allocators or index widths.
macro_rules! impl_str_traits {
    ($param:ident, $rhs:ident: $bound:ident, $string:ty, $other:ty) => {
        impl<$param: $bound> Deref for $string {
            type Target = str;

            #[inline]
            fn deref(&self) -> &str {
                self.as_str()
            }
        }

        impl<$param: $bound> AsRef<str> for $string {
            #[inline]
            fn as_ref(&self) -> &str {
                self.as_str()
            }
        }

        impl<$param: $bound> AsRef<[u8]> for $string {
            #[inline]
            fn as_ref(&self) -> &[u8] {
                self.as_bytes()
            }
        }

        impl<$param: $bound> Borrow<str> for $string {
            #[inline]
            fn borrow(&self) -> &str {
                self.as_str()
            }
        }

        impl<$param: $bound, $rhs: $bound> PartialEq<$other> for $string {
            #[inline]
            fn eq(&self, other: &$other) -> bool {
                self.as_str() == other.as_str()
            }
        }

        impl<$param: $bound> Eq for $string {}

        impl<$param: $bound> PartialEq<str> for $string {
            #[inline]
            fn eq(&self, other: &str) -> bool {
                self.as_str() == other
            }
        }

        impl<$param: $bound> PartialEq<&str> for $string {
            #[inline]
            fn eq(&self, other: &&str) -> bool {
                self.as_str() == *other
            }
        }

        impl<$param: $bound> PartialOrd for $string {
            #[inline]
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }

        impl<$param: $bound> Ord for $string {
            #[inline]
            fn cmp(&self, other: &Self) -> Ordering {
                self.as_str().cmp(other.as_str())
            }
        }

        /// Hashes as `str` so a map can look up the string by `&str`.
        impl<$param: $bound> Hash for $string {
            #[inline]
            fn hash<H: Hasher>(&self, state: &mut H) {
                self.as_str().hash(state);
            }
        }
    };
}

macro_rules! impl_str_fmt {
    ($param:ident: $bound:ident, $string:ty) => {
        impl<$param: $bound> fmt::Debug for $string {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Debug::fmt(self.as_str(), f)
            }
        }

        impl<$param: $bound> fmt::Display for $string {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(self.as_str(), f)
            }
        }
    };
}

macro_rules! impl_mut_string_traits {
    ($param:ident: $bound:ident, $string:ty) => {
        impl<$param: $bound> DerefMut for $string {
            #[inline]
            fn deref_mut(&mut self) -> &mut str {
                self.as_mut_str()
            }
        }

        impl<$param: $bound> BorrowMut<str> for $string {
            #[inline]
            fn borrow_mut(&mut self) -> &mut str {
                self.as_mut_str()
            }
        }

        impl<$param: $bound> PartialEq<$string> for str {
            #[inline]
            fn eq(&self, other: &$string) -> bool {
                self == other.as_str()
            }
        }

        impl<$param: $bound> PartialEq<$string> for &str {
            #[inline]
            fn eq(&self, other: &$string) -> bool {
                *self == other.as_str()
            }
        }
    };
}
