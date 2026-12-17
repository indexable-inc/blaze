//! Scanner results keep their teardown allocator across return boundaries.
use core::{fmt, ops::Deref};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, replace_linear};

/// A sorted set of feature names borrowed from the input files.
pub struct FeatureNames<'t, 'a>(Vec<&'t str>, Alloc<'a>);

impl<'t, 'a> FeatureNames<'t, 'a> {
    pub(crate) fn sorted(names: &[&'t str], alloc: Alloc<'a>) -> Self {
        let values = with alloc = alloc { Vec::from_slice(names) };
        let mut out = Self(values, alloc);
        out.0.sort_unstable();
        out.0.dedup();
        out
    }

    pub(crate) fn exclude(&mut self, declared: &Self) {
        self.0.retain_mut(|name| declared.binary_search(name).is_err());
    }

    pub fn as_slice(&self) -> &[&'t str] {
        self.0.as_slice()
    }

    /// Transfer storage and its matching teardown capability together to the caller.
    pub fn into_parts(mut self) -> (Vec<&'t str>, Alloc<'a>) {
        (replace_linear(&mut self.0, Vec::new()), self.1)
    }
}

impl Drop for FeatureNames<'_, '_> {
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free(); }
    }
}

impl<'t> Deref for FeatureNames<'t, '_> {
    type Target = [&'t str];

    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl fmt::Debug for FeatureNames<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

#[cfg(test)]
impl PartialEq for FeatureNames<'_, '_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

/// Owned text crossing ordinary Rust returns and formatting callbacks.
pub struct GuardedString<'a>(String, Alloc<'a>);

impl Drop for GuardedString<'_> {
    #[inline]
    fn drop(&mut self) {
        replace_linear(&mut self.0, String::new()).drop_with(self.1);
    }
}

impl<'a> GuardedString<'a> {
    #[inline]
    pub fn with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Self {
        let text = with alloc = alloc { String::with_capacity(capacity) };
        Self(text, alloc)
    }

    #[inline]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self(String::new(), alloc)
    }

    #[inline]
    pub fn from_str_in(s: &str, alloc: Alloc<'a>) -> Self {
        let text = with alloc = alloc { String::from_str(s) };
        Self(text, alloc)
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    /// Keep at most `len` bytes, dropping an incomplete final character.
    #[inline]
    pub fn truncate(&mut self, mut len: usize) {
        if len >= self.0.len() {
            return;
        }
        while !self.as_str().is_char_boundary(len) {
            len -= 1;
        }
        self.0.truncate(len);
    }

    #[inline]
    pub fn clear(&mut self) {
        self.truncate(0);
    }

    #[inline]
    pub fn push(&mut self, ch: char) {
        with alloc = self.1 { self.0.push(ch) }
    }

    #[inline]
    pub fn push_str(&mut self, s: &str) {
        with alloc = self.1 { self.0.push_str(s) }
    }
}

impl Deref for GuardedString<'_> {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Write for GuardedString<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push_str(s);
        Ok(())
    }
}

impl fmt::Debug for GuardedString<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Display for GuardedString<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl PartialEq for GuardedString<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for GuardedString<'_> {}

impl Clone for GuardedString<'_> {
    fn clone(&self) -> Self {
        Self::from_str_in(self.as_str(), self.1)
    }
}
