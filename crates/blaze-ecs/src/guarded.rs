//! Allocation guards and fallible formatting for clients of the ECS.
//!
//! Use [`guard_in`] for a lifetime-bound owner such as a world, [`guard`] for an
//! independent value, and [`guard_vec_linear`] for a vector of linear elements.

use core::fmt::{self, Write as _};

use blaze_own::cap::{
    self, BTreeMap, BTreeSet, BitCol as CapBitCol, FlatMap as CapFlatMap, String as CapString, VecIdx,
};
use blaze_own::{Alloc, AllocFailure, Arena, Bump, DropWith, FixedString, LenIdx, LinearGuard};

use super::error::EcsError;

/// Covariant linear teardown guard pairing a `#[blaze::linear]` value with its owning `Alloc<'a>`.
///
/// Matches Blaze's canonical `Guarded<'a, T>` pattern with zero `as` casts.
pub type Guarded<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

/// Lifetime-bound linear teardown guard for types that implement `DropWith<Alloc<'a>>` (for
/// example `World<'a>`, `Table<'a>`, `cap::Vec<Table<'a>>`, `cap::Vec<DeferredOp<'a>>`).
pub type GuardedIn<'a, T> = LinearGuard<(T, Alloc<'a>), fn((T, Alloc<'a>))>;

/// Wrap a `#[blaze::linear]` value in a [`Guarded`] so early `?` returns always tear it down.
#[inline]
pub fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    let release_fn: for<'b> fn((T, Alloc<'b>)) = release::<T>;
    LinearGuard::new((value, alloc), release_fn)
}

/// Dismiss a [`Guarded`] without running teardown, returning the linear value.
#[inline]
pub fn dismiss<'a, T>(#[blaze::consumes] g: Guarded<'a, T>) -> T {
    let (value, _alloc) = LinearGuard::dismiss(g);
    value
}

/// Wrap a `'a`-bound `#[blaze::linear]` value in a [`GuardedIn`] so early `?` returns always tear
/// it down via `DropWith<Alloc<'a>>`.
#[inline]
pub fn guard_in<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> GuardedIn<'a, T> {
    fn release<'a, T: DropWith<Alloc<'a>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'a>)) {
        value.drop_with(alloc);
    }
    let release_fn: fn((T, Alloc<'a>)) = release::<'a, T>;
    LinearGuard::new((value, alloc), release_fn)
}

/// Dismiss a [`GuardedIn`] without running teardown, returning the linear value.
#[inline]
pub fn dismiss_in<'a, T>(#[blaze::consumes] g: GuardedIn<'a, T>) -> T {
    let (value, _alloc) = LinearGuard::dismiss(g);
    value
}

/// Guard a [`cap::Vec`] of `#[blaze::linear]` elements so early `?` returns run `T::drop_with(alloc)`
/// on every pushed element before freeing the vector buffer.
#[inline]
pub fn guard_vec_linear<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: cap::Vec<T>,
    alloc: Alloc<'a>,
) -> GuardedIn<'a, cap::Vec<T>> {
    fn release<'a, T: DropWith<Alloc<'a>>>(
        #[blaze::consumes] (value, alloc): (cap::Vec<T>, Alloc<'a>),
    ) {
        alloc.elements(value);
    }
    let release_fn: fn((cap::Vec<T>, Alloc<'a>)) = release::<'a, T>;
    LinearGuard::new((value, alloc), release_fn)
}

/// Guard a [`CapFlatMap`] with `#[blaze::linear]` keys so early `?` returns run `K::drop_with(alloc)`
/// on every entry before freeing the map buffer.
#[inline]
pub(crate) fn guard_flatmap_linear_key<'a, K: DropWith<Alloc<'a>>, V>(
    #[blaze::consumes] value: CapFlatMap<K, V>,
    alloc: Alloc<'a>,
) -> GuardedIn<'a, CapFlatMap<K, V>> {
    fn release<'a, K: DropWith<Alloc<'a>>, V>(
        #[blaze::consumes] (value, alloc): (CapFlatMap<K, V>, Alloc<'a>),
    ) {
        alloc.keys(value);
    }
    let release_fn: fn((CapFlatMap<K, V>, Alloc<'a>)) = release::<'a, K, V>;
    LinearGuard::new((value, alloc), release_fn)
}

/// Push a `#[blaze::linear]` element onto a [`cap::Vec`], properly consuming the element via
/// [`DropWith`] if allocation is refused.
#[inline]
#[blaze::consumes]
pub(crate) fn push_linear<T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] vec: &mut cap::Vec<T>,
    #[blaze::consumes] value: T,
) -> Result<(), EcsError>
using alloc: Alloc<'_> {
    push_linear_in(vec, value)
}

/// Push a `#[blaze::linear]` element onto a [`cap::Vec`] where `T: DropWith<Alloc<'a>>` (for `'a`-bound
/// linear structs such as `Table<'a>` or `Observer<'a>`).
#[inline]
#[blaze::consumes]
pub(crate) fn push_linear_in<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] vec: &mut cap::Vec<T>,
    #[blaze::consumes] value: T,
) -> Result<(), EcsError>
using alloc: Alloc<'a> {
    if let Err(refused) = vec.try_push(value) {
        refused.value.drop_with(alloc);
        return Err(EcsError::Alloc(refused.why));
    }
    Ok(())
}

/// Insert `(key, value)` into a [`CapFlatMap`] with a `#[blaze::linear]` key and non-linear value,
/// guaranteeing `key` is never dropped implicitly on overwrite or refusal.
#[inline]
#[blaze::consumes]
pub(crate) fn insert_linear_key<'a, K: Ord + DropWith<Alloc<'a>>, V>(
    #[blaze::consumes] map: &mut CapFlatMap<K, V>,
    #[blaze::consumes] key: K,
    value: V,
) -> Result<Option<V>, EcsError>
using alloc: Alloc<'a> {
    if let Some(slot) = map.get_mut(&key) {
        let prev = core::mem::replace(slot, value);
        key.drop_with(alloc);
        return Ok(Some(prev));
    }
    match map.try_insert(key, value) {
        Ok(prev) => Ok(prev),
        Err(refused) => {
            refused.value.0.drop_with(alloc);
            Err(EcsError::Alloc(refused.why))
        }
    }
}

/// Insert `(key, value)` into a [`CapFlatMap`] with a non-linear key and a `#[blaze::linear]`
/// value, properly consuming any replaced previous value or refused value via [`DropWith`].
#[inline]
#[blaze::consumes]
pub(crate) fn insert_linear_val<'a, K: Ord, V: DropWith<Alloc<'a>>>(
    #[blaze::consumes] map: &mut CapFlatMap<K, V>,
    key: K,
    #[blaze::consumes] value: V,
) -> Result<(), EcsError>
using alloc: Alloc<'a> {
    match map.try_insert(key, value) {
        Ok(Some(prev)) => {
            prev.drop_with(alloc);
            Ok(())
        }
        Ok(None) => Ok(()),
        Err(refused) => {
            refused.value.1.drop_with(alloc);
            Err(EcsError::Alloc(refused.why))
        }
    }
}

#[inline]
#[blaze::consumes]
pub(crate) fn flatmap_get_mut<'m, K: Ord, V>(
    #[blaze::consumes] map: &'m mut CapFlatMap<K, V>,
    key: &K,
) -> Option<&'m mut V> {
    map.get_mut(key)
}

#[inline]
#[blaze::consumes]
pub(crate) fn flatmap_remove_entry<K: Ord + core::borrow::Borrow<Q>, V, Q: Ord + ?Sized>(
    #[blaze::consumes] map: &mut CapFlatMap<K, V>,
    key: &Q,
) -> Option<(K, V)> {
    map.remove_entry(key)
}

#[inline]
#[blaze::consumes]
pub(crate) fn flatmap_iter_mut<K, V>(
    #[blaze::consumes] map: &mut CapFlatMap<K, V>,
) -> blaze_own::sorted::IterMut<'_, K, V> {
    map.iter_mut()
}

#[inline]
#[blaze::consumes]
pub(crate) fn flatmap_pop_last<K, V>(
    #[blaze::consumes] map: &mut CapFlatMap<K, V>,
) -> Option<(K, V)> {
    map.pop_last()
}

#[inline]
#[blaze::consumes]
pub(crate) fn get_two_mut<T>(
    #[blaze::consumes] values: &mut cap::Vec<T>,
    lower: usize,
    upper: usize,
) -> Option<(&mut T, &mut T)> {
    if lower >= upper || upper >= values.len() {
        return None;
    }
    let (left, right) = values.as_mut_slice().split_at_mut(upper);
    Some((left.get_mut(lower)?, right.get_mut(0)?))
}

mod sealed {
    pub trait Context {}
    impl Context for super::Alloc<'_> {}
    impl Context for super::Bump<'_> {}
    impl Context for super::Arena<'_> {}
}

/// Teardown context for ECS owners. Only `Alloc`, `Bump` and `Arena` can
/// determine whether a drained buffer needs a separate deallocation.
pub trait Release: Copy + sealed::Context {
    #[blaze::consumes]
    fn buffer<T, I: LenIdx>(self, items: VecIdx<T, I>);

    #[blaze::consumes]
    fn drain<T, I: LenIdx>(self, items: VecIdx<T, I>, release: impl FnMut(T)) {
        // Pop before calling user teardown. If it unwinds, the guard resumes
        // at the preceding element and returns the empty buffer to its context.
        let mut pending = LinearGuard::new((items, release), |(mut items, mut release)| {
            while let Some(item) = items.pop() {
                release(item);
            }
            self.buffer(items);
        });
        while let Some(item) = pending.0.pop() {
            (pending.1)(item);
        }
    }

    #[blaze::consumes]
    fn tree<K, V>(self, items: BTreeMap<K, V>);

    #[blaze::consumes]
    fn set<T>(self, items: BTreeSet<T>);

    #[blaze::consumes]
    fn toggles(self, bits: Option<CapBitCol>);

    #[blaze::consumes]
    fn elements<T: DropWith<Self>>(self, items: cap::Vec<T>) {
        self.drain(items, |item| item.drop_with(self));
    }

    #[blaze::consumes]
    fn keys<K: DropWith<Self>, V>(self, map: CapFlatMap<K, V>) {
        self.drain(map.into_vec(), |(key, _)| key.drop_with(self));
    }

    #[blaze::consumes]
    fn values<K, V: DropWith<Self>>(self, map: CapFlatMap<K, V>) {
        self.drain(map.into_vec(), |(_, value)| value.drop_with(self));
    }
}

/// Ties lifetime-bound owners to the same lifetime as their teardown context.
pub trait ReleaseIn<'a>: Release {}

impl<'a> ReleaseIn<'a> for Alloc<'a> {}

impl Release for Alloc<'_> {
    #[inline]
    #[blaze::consumes]
    fn buffer<T, I: LenIdx>(self, items: VecIdx<T, I>) {
        items.drop_with(self);
    }

    #[inline]
    #[blaze::consumes]
    fn drain<T, I: LenIdx>(self, items: VecIdx<T, I>, release: impl FnMut(T)) {
        items.drop_with_fn(self, release);
    }

    #[inline]
    #[blaze::consumes]
    fn tree<K, V>(self, items: BTreeMap<K, V>) {
        items.drop_with(self);
    }

    #[inline]
    #[blaze::consumes]
    fn set<T>(self, items: BTreeSet<T>) {
        items.drop_with(self);
    }

    #[inline]
    #[blaze::consumes]
    fn toggles(self, bits: Option<CapBitCol>) {
        bits.drop_with(self);
    }
}

impl<'a> ReleaseIn<'a> for Bump<'a> {}

impl Release for Bump<'_> {
    #[inline]
    #[blaze::consumes]
    fn buffer<T, I: LenIdx>(self, items: VecIdx<T, I>) {
        items.drop_with(self);
    }

    #[inline]
    #[blaze::consumes]
    fn tree<K, V>(self, items: BTreeMap<K, V>) {
        items.drop_with(self);
    }

    #[inline]
    #[blaze::consumes]
    fn set<T>(self, items: BTreeSet<T>) {
        items.drop_with(self);
    }

    #[inline]
    #[blaze::consumes]
    fn toggles(self, bits: Option<CapBitCol>) {
        bits.drop_with(self);
    }
}

impl<'a> ReleaseIn<'a> for Arena<'a> {}

impl Release for Arena<'_> {
    #[inline]
    #[blaze::consumes]
    fn buffer<T, I: LenIdx>(self, items: VecIdx<T, I>) {
        items.drop_with(self);
    }

    #[inline]
    #[blaze::consumes]
    fn tree<K, V>(self, items: BTreeMap<K, V>) {
        items.drop_with(self);
    }

    #[inline]
    #[blaze::consumes]
    fn set<T>(self, items: BTreeSet<T>) {
        items.drop_with(self);
    }

    #[inline]
    #[blaze::consumes]
    fn toggles(self, bits: Option<CapBitCol>) {
        bits.drop_with(self);
    }
}

/// O(1) swap-remove of bit `row` inside a [`CapBitCol`], preserving alignment with a table's
/// swap-removed entity slice. Returns the removed bit value if `row < len`.
#[inline]
pub(crate) fn bitcol_swap_remove(bits: &mut CapBitCol, row: usize) -> Option<bool> {
    let len = bits.len();
    if row >= len {
        return None;
    }
    let last = bits.pop()?;
    if row < bits.len() {
        let prev = bits.get(row)?;
        bits.set(row, last);
        Some(prev)
    } else {
        Some(last)
    }
}

/// Safe `fmt::Write` adapter over [`CapString`] that records any [`AllocFailure`] instead of
/// panicking or silently swallowing allocation refusal.
pub struct CapStringWriter<'s, 'a> {
    out: &'s mut CapString,
    alloc: Alloc<'a>,
    err: Option<AllocFailure>,
}

impl<'s, 'a> CapStringWriter<'s, 'a> {
    #[inline]
    pub fn new(out: &'s mut CapString, alloc: Alloc<'a>) -> Self {
        Self { out, alloc, err: None }
    }

    #[inline]
    pub fn finish(self) -> Result<(), AllocFailure> {
        match self.err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
}

impl fmt::Write for CapStringWriter<'_, '_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.err.is_some() {
            return Err(fmt::Error);
        }
        with alloc = self.alloc {
            if let Err(e) = self.out.try_push_str(s) {
                self.err = Some(e);
                return Err(fmt::Error);
            }
        }
        Ok(())
    }
}

/// Convert a finite `f64` to `f32` without integer/float `as` casts (Rule 106) by formatting to a
/// stack buffer and parsing via Eisel-Lemire exact rounding.
#[inline]
pub fn f64_to_f32_no_cast(v: f64) -> Option<f32> {
    if !v.is_finite() {
        return None;
    }
    // Every binary32 midpoint has at most 113 significant decimal digits
    // (25-bit numerator times at most 5^150). Preserve exact ties, even
    // for subnormals, and bound output length independently of exponent.
    let mut buf = FixedString::<128>::new();
    if write!(buf, "{v:.113e}").is_err() {
        return None;
    }
    match buf.as_str().parse::<f32>() {
        Ok(parsed) if parsed.is_finite() => Some(parsed),
        Ok(_) | Err(_) => None,
    }
}

#[cfg(test)]
#[test]
fn bump_and_arena_drain_each_element_once_in_reverse() -> Result<(), AllocFailure> {
    blaze_own::testing::with_arena(|arena| {
        with alloc = arena.alloc() {
            let items = cap::Vec::try_from_slice(&[1, 2, 3])?;
            let mut expected = [3, 2, 1].into_iter();
            arena.bump().drain(items, |item| assert_eq!(expected.next(), Some(item)));
            assert_eq!(expected.next(), None);

            let items = VecIdx::<u8, u32>::try_from_slice(&[4, 5, 6])?;
            let mut expected = [6, 5, 4].into_iter();
            arena.drain(items, |item| assert_eq!(expected.next(), Some(item)));
            assert_eq!(expected.next(), None);
        }
        Ok(())
    })
}
