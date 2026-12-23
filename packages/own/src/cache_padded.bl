//! Cache-line isolation for independently updated worker state.

#![forbid(unsafe_code)]

use core::ops::{Deref, DerefMut};

/// Minimum alignment and stride of nonempty padded values on this target.
pub const CACHE_LINE_BYTES: usize = core::mem::align_of::<CachePadded<u8>>();

/// Keeps neighboring writers off the cache lines occupied by `T`.
/// Wrap the shared state itself, inside any pointer to it.
#[cfg_attr(
    any(target_arch = "aarch64", target_arch = "powerpc64", target_arch = "arm64ec"),
    repr(align(128))
)]
#[cfg_attr(
    not(any(target_arch = "aarch64", target_arch = "powerpc64", target_arch = "arm64ec")),
    repr(align(64))
)]
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct CachePadded<T>(T);

impl<T> CachePadded<T> {
    #[inline]
    pub const fn new(value: T) -> Self {
        Self(value)
    }

    #[inline]
    pub fn into_inner(self) -> T {
        self.0
    }
}

impl<T> Deref for CachePadded<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> DerefMut for CachePadded<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

impl<T> From<T> for CachePadded<T> {
    #[inline]
    fn from(value: T) -> Self {
        Self::new(value)
    }
}

impl<T> AsRef<T> for CachePadded<T> {
    #[inline]
    fn as_ref(&self) -> &T {
        &self.0
    }
}

impl<T> AsMut<T> for CachePadded<T> {
    #[inline]
    fn as_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

#[cfg(test)]
mod tests {
    use core::mem::{align_of, size_of};

    use super::{CACHE_LINE_BYTES, CachePadded};

    #[test]
    fn adjacent_values_occupy_separate_lines() {
        let wide = cfg!(any(target_arch = "aarch64", target_arch = "powerpc64", target_arch = "arm64ec"));
        assert_eq!(CACHE_LINE_BYTES, if wide { 128 } else { 64 });
        assert_eq!(align_of::<CachePadded<u64>>(), CACHE_LINE_BYTES);
        assert_eq!(size_of::<[CachePadded<u64>; 2]>(), 2 * CACHE_LINE_BYTES);
    }

    #[test]
    fn borrows_and_moves_non_copy_values() {
        #[derive(Default)]
        struct Counter(u64);

        let mut value = CachePadded::<Counter>::default();
        assert_eq!((*value).0, 0);
        (*value).0 += 1;
        value.as_mut().0 += 2;
        assert_eq!(value.as_ref().0, 3);
        assert_eq!(value.into_inner().0, 3);
    }
}
