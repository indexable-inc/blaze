//! Zero-cost runtime typed field keys and lenses (`bstd::keyof`), pairing directly with Blaze's
//! comptime `KeyOf<T>`, `T[K]` indexed access, `Pick<T, ...>`, `Omit<T, ...>`, `Partial<T>`, and
//! `Required<T>`.
//!
//! Pure `#![no_std]` (`core` only), `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, and zero
//! stored allocators: every [`FieldLens`] carries a compile-time field name (`&'static str`),
//! declaration index (`u16`), shared accessor `fn(&T) -> &V`, and mutable accessor
//! `fn(&mut T) -> &mut V` that inline directly down to a constant struct byte offset.

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;
use core::hash::{Hash, Hasher};
use core::iter::FusedIterator;
use core::marker::PhantomData;
use core::mem;
use core::slice;

/// Zero-cost typed field accessor carrying a compile-time field name (`&'static str`),
/// declaration index (`u16`), shared getter `fn(&T) -> &V`, and mutable accessor
/// `fn(&mut T) -> &mut V`.
///
/// Safe (`#![forbid(unsafe_code)]`) and `Copy` for all `T` and `V` (even non-`Copy` types):
/// after inlining, `get` and `get_mut` lower directly to a single struct field offset.
pub struct FieldLens<T, V> {
    name: &'static str,
    index: u16,
    get: fn(&T) -> &V,
    get_mut: fn(&mut T) -> &mut V,
}

impl<T, V> Copy for FieldLens<T, V> {}

impl<T, V> Clone for FieldLens<T, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T, V> fmt::Debug for FieldLens<T, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FieldLens")
            .field("name", &self.name)
            .field("index", &self.index)
            .finish()
    }
}

impl<T, V> FieldLens<T, V> {
    /// Constructs a [`FieldLens`] from compile-time field metadata and safe field accessors.
    #[inline]
    #[must_use]
    pub const fn new(
        name: &'static str,
        index: u16,
        get: fn(&T) -> &V,
        get_mut: fn(&mut T) -> &mut V,
    ) -> Self {
        Self { name, index, get, get_mut }
    }

    /// Canonical declaration name of the target field.
    #[inline]
    #[must_use]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    /// Zero-based declaration index of the target field.
    #[inline]
    #[must_use]
    pub const fn index(&self) -> u16 {
        self.index
    }

    /// Borrows the field value from `target`.
    #[inline]
    #[must_use]
    pub fn get<'a>(&self, target: &'a T) -> &'a V {
        (self.get)(target)
    }

    /// Mutably borrows the field value from `target`.
    #[inline]
    #[must_use]
    pub fn get_mut<'a>(&self, target: &'a mut T) -> &'a mut V {
        (self.get_mut)(target)
    }

    /// Replaces the field value in `target` and returns the previous value.
    #[inline]
    pub fn set(&self, target: &mut T, value: V) -> V {
        mem::replace((self.get_mut)(target), value)
    }

    /// Mutates the field in place through `f` and returns `f`'s result.
    #[inline]
    pub fn update<F, R>(&self, target: &mut T, f: F) -> R
    where
        F: FnOnce(&mut V) -> R,
    {
        f((self.get_mut)(target))
    }

    /// Returns `true` iff both lenses identify the same field `(index, name)` on `T`.
    #[inline]
    #[must_use]
    pub fn same_field(&self, other: &Self) -> bool {
        self.index == other.index && self.name == other.name
    }
}

/// Compile-time field key descriptor binding a `KeyOf<T>` unit-enum token `K` to owner struct `T`,
/// canonical field name, declaration index, and byte offset.
pub struct FieldKey<T, K> {
    key: K,
    name: &'static str,
    index: u16,
    byte_offset: usize,
    _owner: PhantomData<fn(&T) -> &T>,
}

impl<T, K: Clone> Clone for FieldKey<T, K> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            key: self.key.clone(),
            name: self.name,
            index: self.index,
            byte_offset: self.byte_offset,
            _owner: PhantomData,
        }
    }
}

impl<T, K: Copy> Copy for FieldKey<T, K> {}

impl<T, K: PartialEq> PartialEq for FieldKey<T, K> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
            && self.index == other.index
            && self.byte_offset == other.byte_offset
            && self.name == other.name
    }
}

impl<T, K: Eq> Eq for FieldKey<T, K> {}

impl<T, K: Hash> Hash for FieldKey<T, K> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key.hash(state);
        self.name.hash(state);
        self.index.hash(state);
        self.byte_offset.hash(state);
    }
}

impl<T, K: fmt::Debug> fmt::Debug for FieldKey<T, K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FieldKey")
            .field("key", &self.key)
            .field("name", &self.name)
            .field("index", &self.index)
            .field("byte_offset", &self.byte_offset)
            .finish()
    }
}

impl<T, K> FieldKey<T, K> {
    /// Constructs a [`FieldKey`] from a `KeyOf<T>` token and compile-time field metadata.
    #[inline]
    #[must_use]
    pub const fn new(key: K, name: &'static str, index: u16, byte_offset: usize) -> Self {
        Self { key, name, index, byte_offset, _owner: PhantomData }
    }

    /// Returns a copy of the underlying `KeyOf<T>` token.
    #[inline]
    #[must_use]
    pub const fn key(&self) -> K
    where
        K: Copy,
    {
        self.key
    }

    /// Borrows the underlying `KeyOf<T>` token.
    #[inline]
    #[must_use]
    pub const fn key_ref(&self) -> &K {
        &self.key
    }

    /// Canonical field name.
    #[inline]
    #[must_use]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    /// Zero-based declaration index of this field.
    #[inline]
    #[must_use]
    pub const fn index(&self) -> u16 {
        self.index
    }

    /// Compile-time byte offset of this field inside `T`.
    #[inline]
    #[must_use]
    pub const fn byte_offset(&self) -> usize {
        self.byte_offset
    }

    /// Binds this field key to safe shared/mutable field accessors, producing a [`FieldLens`].
    #[inline]
    #[must_use]
    pub const fn lens<V>(
        &self,
        get: fn(&T) -> &V,
        get_mut: fn(&mut T) -> &mut V,
    ) -> FieldLens<T, V> {
        FieldLens::new(self.name, self.index, get, get_mut)
    }
}

/// Compile-time field-key vocabulary exposed by structs paired with `KeyOf<T>`.
pub trait KeyOf {
    /// Compact 1-byte `#[repr(u8)]` enum with one unit variant per field of `Self`.
    type Key: Copy + Eq + 'static;

    /// Declaration-ordered canonical field names of `Self`.
    const FIELD_NAMES: &'static [&'static str];

    /// Declaration-ordered `KeyOf<Self>` unit enum variants matching [`Self::FIELD_NAMES`].
    const FIELD_KEYS: &'static [Self::Key];

    /// Returns the canonical field name for `key`.
    fn field_name(key: Self::Key) -> &'static str;

    /// Returns the zero-based declaration index for `key`.
    fn field_index(key: Self::Key) -> u16;
}

/// Zero-allocation iterator projecting a single field `V` from every row in `&'a [T]`.
pub struct Pluck<'a, T, V> {
    iter: slice::Iter<'a, T>,
    key: FieldLens<T, V>,
}

impl<T, V> Clone for Pluck<'_, T, V> {
    #[inline]
    fn clone(&self) -> Self {
        Self { iter: self.iter.clone(), key: self.key }
    }
}

impl<T, V> fmt::Debug for Pluck<'_, T, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Pluck")
            .field("remaining", &self.iter.len())
            .field("key", &self.key)
            .finish()
    }
}

impl<'a, T, V: 'a> Iterator for Pluck<'a, T, V> {
    type Item = &'a V;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.iter.next().map(|row| self.key.get(row))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.iter.nth(n).map(|row| self.key.get(row))
    }

    #[inline]
    fn fold<B, F>(self, init: B, mut f: F) -> B
    where
        F: FnMut(B, Self::Item) -> B,
    {
        let key = self.key;
        self.iter.fold(init, move |acc, row| f(acc, key.get(row)))
    }
}

impl<'a, T, V: 'a> DoubleEndedIterator for Pluck<'a, T, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.iter.next_back().map(|row| self.key.get(row))
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        self.iter.nth_back(n).map(|row| self.key.get(row))
    }
}

impl<'a, T, V: 'a> ExactSizeIterator for Pluck<'a, T, V> {
    #[inline]
    fn len(&self) -> usize {
        self.iter.len()
    }
}

impl<'a, T, V: 'a> FusedIterator for Pluck<'a, T, V> {}

/// Zero-allocation mutable iterator projecting `&'a mut V` from every row in `&'a mut [T]`.
pub struct PluckMut<'a, T, V> {
    iter: slice::IterMut<'a, T>,
    key: FieldLens<T, V>,
}

impl<T, V> fmt::Debug for PluckMut<'_, T, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PluckMut")
            .field("remaining", &self.iter.len())
            .field("key", &self.key)
            .finish()
    }
}

impl<'a, T, V: 'a> Iterator for PluckMut<'a, T, V> {
    type Item = &'a mut V;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.iter.next().map(|row| self.key.get_mut(row))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.iter.nth(n).map(|row| self.key.get_mut(row))
    }

    #[inline]
    fn fold<B, F>(self, init: B, mut f: F) -> B
    where
        F: FnMut(B, Self::Item) -> B,
    {
        let key = self.key;
        self.iter.fold(init, move |acc, row| f(acc, key.get_mut(row)))
    }
}

impl<'a, T, V: 'a> DoubleEndedIterator for PluckMut<'a, T, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.iter.next_back().map(|row| self.key.get_mut(row))
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        self.iter.nth_back(n).map(|row| self.key.get_mut(row))
    }
}

impl<'a, T, V: 'a> ExactSizeIterator for PluckMut<'a, T, V> {
    #[inline]
    fn len(&self) -> usize {
        self.iter.len()
    }
}

impl<'a, T, V: 'a> FusedIterator for PluckMut<'a, T, V> {}

/// Zero-allocation iterator projecting a pair of fields `(&'a A, &'a B)` from every row in `&'a [T]`.
pub struct PluckPair<'a, T, A, B> {
    iter: slice::Iter<'a, T>,
    a: FieldLens<T, A>,
    b: FieldLens<T, B>,
}

impl<T, A, B> Clone for PluckPair<'_, T, A, B> {
    #[inline]
    fn clone(&self) -> Self {
        Self { iter: self.iter.clone(), a: self.a, b: self.b }
    }
}

impl<T, A, B> fmt::Debug for PluckPair<'_, T, A, B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PluckPair")
            .field("remaining", &self.iter.len())
            .field("a", &self.a)
            .field("b", &self.b)
            .finish()
    }
}

impl<'a, T, A: 'a, B: 'a> Iterator for PluckPair<'a, T, A, B> {
    type Item = (&'a A, &'a B);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.iter.next().map(|row| (self.a.get(row), self.b.get(row)))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.iter.nth(n).map(|row| (self.a.get(row), self.b.get(row)))
    }
}

impl<'a, T, A: 'a, B: 'a> DoubleEndedIterator for PluckPair<'a, T, A, B> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.iter.next_back().map(|row| (self.a.get(row), self.b.get(row)))
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        self.iter.nth_back(n).map(|row| (self.a.get(row), self.b.get(row)))
    }
}

impl<'a, T, A: 'a, B: 'a> ExactSizeIterator for PluckPair<'a, T, A, B> {
    #[inline]
    fn len(&self) -> usize {
        self.iter.len()
    }
}

impl<'a, T, A: 'a, B: 'a> FusedIterator for PluckPair<'a, T, A, B> {}

/// Returns a zero-allocation iterator yielding `&V` for the field selected by `key` across `rows`.
#[inline]
#[must_use]
pub fn pluck<T, V>(rows: &[T], key: FieldLens<T, V>) -> Pluck<'_, T, V> {
    Pluck { iter: rows.iter(), key }
}

/// Returns a zero-allocation mutable iterator yielding `&mut V` for `key` across `rows`.
#[inline]
#[must_use]
pub fn pluck_mut<T, V>(rows: &mut [T], key: FieldLens<T, V>) -> PluckMut<'_, T, V> {
    PluckMut { iter: rows.iter_mut(), key }
}

/// Returns a zero-allocation iterator yielding `(&A, &B)` across `rows`.
#[inline]
#[must_use]
pub fn pluck_pair<T, A, B>(
    rows: &[T],
    a: FieldLens<T, A>,
    b: FieldLens<T, B>,
) -> PluckPair<'_, T, A, B> {
    PluckPair { iter: rows.iter(), a, b }
}

/// Swaps `value` into the field identified by `key` on `target`, returning the previous value.
#[inline]
pub fn patch<T, V>(target: &mut T, key: FieldLens<T, V>, value: V) -> V {
    key.set(target, value)
}

/// Sorts `rows` in place in ascending order of the field selected by `key` with zero allocation
/// (`core::slice::sort_unstable_by`, O(n log n) worst-case).
#[inline]
pub fn sort_by_key_field<T, V: Ord>(rows: &mut [T], key: FieldLens<T, V>) {
    rows.sort_unstable_by(|a, b| key.get(a).cmp(key.get(b)));
}

/// Returns the first row in `rows` whose `key` field equals `needle`, or `None`.
#[inline]
#[must_use]
pub fn find_by_field<'a, T, V: PartialEq>(
    rows: &'a [T],
    key: FieldLens<T, V>,
    needle: &V,
) -> Option<&'a T> {
    rows.iter().find(|row| key.get(row) == needle)
}

/// Returns a mutable reference to the first row in `rows` whose `key` field equals `needle`.
#[inline]
#[must_use]
pub fn find_by_field_mut<'a, T, V: PartialEq>(
    rows: &'a mut [T],
    key: FieldLens<T, V>,
    needle: &V,
) -> Option<&'a mut T> {
    rows.iter_mut().find(|row| key.get(row) == needle)
}

/// Returns the index of the first row in `rows` whose `key` field equals `needle`, or `None`.
#[inline]
#[must_use]
pub fn position_by_field<T, V: PartialEq>(
    rows: &[T],
    key: FieldLens<T, V>,
    needle: &V,
) -> Option<usize> {
    rows.iter().position(|row| key.get(row) == needle)
}

/// Projects two typed fields from `row` as a shared pair `(&A, &B)`.
#[inline]
#[must_use]
pub fn project_pair<T, A, B>(
    row: &T,
    a: FieldLens<T, A>,
    b: FieldLens<T, B>,
) -> (&A, &B) {
    (a.get(row), b.get(row))
}

/// Projects three typed fields from `row` as a shared triple `(&A, &B, &C)`.
#[inline]
#[must_use]
pub fn project_triple<T, A, B, C>(
    row: &T,
    a: FieldLens<T, A>,
    b: FieldLens<T, B>,
    c: FieldLens<T, C>,
) -> (&A, &B, &C) {
    (a.get(row), b.get(row), c.get(row))
}

/// Constructs a safe, zero-cost [`FieldLens`] for a struct field in one expression.
///
/// Use the 4-argument form `field_lens!(User, email: &str, 1)` in `const` items, or the
/// 3-argument form `field_lens!(User, email, 1)` in expressions where the field type is inferred.
#[macro_export]
macro_rules! field_lens {
    ($ty:ty, $field:ident : $fty:ty, $index:expr $(,)?) => {
        $crate::keyof::FieldLens::<$ty, $fty>::new(
            ::core::stringify!($field),
            $index,
            |row: &$ty| &row.$field,
            |row: &mut $ty| &mut row.$field,
        )
    };
    ($ty:ty, $field:ident, $index:expr $(,)?) => {
        $crate::keyof::FieldLens::<$ty, _>::new(
            ::core::stringify!($field),
            $index,
            |row: &$ty| &row.$field,
            |row: &mut $ty| &mut row.$field,
        )
    };
}

pub use crate::field_lens;

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct User {
        id: u64,
        email: &'static str,
        score: i32,
        active: bool,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    #[repr(u8)]
    enum UserKey {
        Id = 0,
        Email = 1,
        Score = 2,
        Active = 3,
    }

    impl KeyOf for User {
        type Key = UserKey;

        const FIELD_NAMES: &'static [&'static str] = &["id", "email", "score", "active"];
        const FIELD_KEYS: &'static [UserKey] =
            &[UserKey::Id, UserKey::Email, UserKey::Score, UserKey::Active];

        fn field_name(key: UserKey) -> &'static str {
            match key {
                UserKey::Id => "id",
                UserKey::Email => "email",
                UserKey::Score => "score",
                UserKey::Active => "active",
            }
        }

        fn field_index(key: UserKey) -> u16 {
            match key {
                UserKey::Id => 0,
                UserKey::Email => 1,
                UserKey::Score => 2,
                UserKey::Active => 3,
            }
        }
    }

    const ID_LENS: FieldLens<User, u64> = field_lens!(User, id: u64, 0);
    const EMAIL_LENS: FieldLens<User, &'static str> = field_lens!(User, email: &'static str, 1);
    const SCORE_LENS: FieldLens<User, i32> = field_lens!(User, score: i32, 2);
    const ACTIVE_LENS: FieldLens<User, bool> = field_lens!(User, active: bool, 3);

    fn sample_users() -> [User; 4] {
        [
            User { id: 30, email: "cara@ix.dev", score: 85, active: true },
            User { id: 10, email: "ada@ix.dev", score: 120, active: true },
            User { id: 40, email: "dan@ix.dev", score: 40, active: false },
            User { id: 20, email: "ben@ix.dev", score: 95, active: true },
        ]
    }

    #[test]
    fn field_key_and_lens_metadata_and_zero_cost_access() {
        assert_eq!(core::mem::size_of::<UserKey>(), 1);
        assert_eq!(User::FIELD_NAMES, &["id", "email", "score", "active"]);
        assert_eq!(User::field_name(UserKey::Email), "email");
        assert_eq!(User::field_index(UserKey::Score), 2);

        let key = FieldKey::<User, UserKey>::new(
            UserKey::Email,
            "email",
            1,
            core::mem::offset_of!(User, email),
        );
        assert_eq!(key.key(), UserKey::Email);
        assert_eq!(key.name(), "email");
        assert_eq!(key.index(), 1);
        assert_eq!(key.byte_offset(), core::mem::offset_of!(User, email));

        let lens = key.lens(|u| &u.email, |u| &mut u.email);
        assert!(lens.same_field(&EMAIL_LENS));
        assert!(!lens.same_field(&ID_LENS));

        let mut user = User { id: 7, email: "old@ix.dev", score: 10, active: true };
        assert_eq!(*lens.get(&user), "old@ix.dev");
        let prev = patch(&mut user, lens, "new@ix.dev");
        assert_eq!(prev, "old@ix.dev");
        assert_eq!(user.email, "new@ix.dev");

        let doubled = SCORE_LENS.update(&mut user, |s| {
            *s *= 2;
            *s
        });
        assert_eq!(doubled, 20);
        assert_eq!(user.score, 20);
    }

    #[test]
    fn pluck_patch_sort_find_and_project_pair_on_realistic_structs() {
        let mut users = sample_users();

        // 1. pluck: zero-alloc forward, reverse, exact-size, nth.
        let mut emails = pluck(&users, EMAIL_LENS);
        assert_eq!(emails.len(), 4);
        assert_eq!(emails.next(), Some(&"cara@ix.dev"));
        assert_eq!(emails.next_back(), Some(&"ben@ix.dev"));
        assert_eq!(emails.len(), 2);
        assert_eq!(emails.next(), Some(&"ada@ix.dev"));
        assert_eq!(emails.next(), Some(&"dan@ix.dev"));
        assert_eq!(emails.next(), None);

        // 2. pluck_mut: in-place field transformation across slice.
        for score in pluck_mut(&mut users, SCORE_LENS) {
            *score += 5;
        }
        let sum: i32 = pluck(&users, SCORE_LENS).copied().sum();
        assert_eq!(sum, (85 + 120 + 40 + 95) + 20);

        // 3. find_by_field, find_by_field_mut, and position_by_field.
        let found = find_by_field(&users, EMAIL_LENS, &"ada@ix.dev").expect("find ada");
        assert_eq!(found.id, 10);
        assert_eq!(position_by_field(&users, ID_LENS, &40), Some(2));
        assert!(find_by_field(&users, EMAIL_LENS, &"missing@ix.dev").is_none());

        let dan = find_by_field_mut(&mut users, ID_LENS, &40).expect("find mut dan");
        let was_active = patch(dan, ACTIVE_LENS, true);
        assert!(!was_active);
        assert!(dan.active);

        // 4. project_pair & project_triple & pluck_pair.
        let (id, email) = project_pair(&users[1], ID_LENS, EMAIL_LENS);
        assert_eq!((*id, *email), (10, "ada@ix.dev"));
        let (id3, email3, active3) = project_triple(&users[2], ID_LENS, EMAIL_LENS, ACTIVE_LENS);
        assert_eq!((*id3, *email3, *active3), (40, "dan@ix.dev", true));
        let mut pairs = pluck_pair(&users, ID_LENS, EMAIL_LENS);
        assert_eq!(pairs.len(), 4);
        assert_eq!(pairs.next(), Some((&30, &"cara@ix.dev")));

        // 5. sort_by_key_field (ascending by id, then by score).
        sort_by_key_field(&mut users, ID_LENS);
        let ids: [u64; 4] = [users[0].id, users[1].id, users[2].id, users[3].id];
        assert_eq!(ids, [10, 20, 30, 40]);

        sort_by_key_field(&mut users, SCORE_LENS);
        let scores: [i32; 4] = [users[0].score, users[1].score, users[2].score, users[3].score];
        assert_eq!(scores, [45, 90, 100, 125]);

        // 6. Empty slice edge cases never panic.
        let mut empty: [User; 0] = [];
        assert_eq!(pluck(&empty, ID_LENS).len(), 0);
        assert_eq!(pluck(&empty, ID_LENS).next(), None);
        sort_by_key_field(&mut empty, ID_LENS);
        assert!(find_by_field(&empty, ID_LENS, &10).is_none());

        // 7. 3-arg inferred `field_lens!` and generic-function `field_lens!`.
        let inferred_score = field_lens!(User, score, 2);
        assert!(inferred_score.same_field(&SCORE_LENS));
        assert_eq!(*inferred_score.get(&users[0]), 45);

        struct Wrapper<T> {
            value: T,
        }
        fn make_value_lens<T>() -> FieldLens<Wrapper<T>, T> {
            field_lens!(Wrapper<T>, value: T, 0)
        }
        let mut wrapped = Wrapper { value: 99u32 };
        let wlens = make_value_lens::<u32>();
        assert_eq!(patch(&mut wrapped, wlens, 100u32), 99u32);
        assert_eq!(*wlens.get(&wrapped), 100u32);
    }
}
