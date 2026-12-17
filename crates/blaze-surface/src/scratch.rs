use core::ops::{Deref, DerefMut};

use blaze_hash::cap::Map;
use blaze_own::cap::{BrandedVecIdx, String, Vec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard};

/// Temporary columns never leave the writer's allocator scope. Keep cleanup
/// armed across fallible row conversion and release through that same brand.
pub(crate) fn scoped_vec<'cx, 'id, 'a, T>(
    cx: &'cx BrandedAlloc<'id, Alloc<'a>>,
    capacity: usize,
) -> LinearGuard<BrandedVecIdx<'id, T, usize>, impl FnOnce(BrandedVecIdx<'id, T, usize>) + 'cx> {
    let mut values = LinearGuard::new(BrandedVecIdx::<T, usize>::new(), move |v| v.free(cx));
    values.reserve(cx, capacity);
    values
}

// Keep the allocation grant with the cleanup callback for owners that may be dropped.
type WithAlloc<'a, T> = (T, Alloc<'a>);
type Cleanup<'a, T> = LinearGuard<WithAlloc<'a, T>, fn(WithAlloc<'a, T>)>;

pub(crate) type ScratchMap<'a, K, V> = Cleanup<'a, Map<K, V>>;
pub(crate) type ScratchString<'a> = Cleanup<'a, String>;

pub(crate) fn scratch_map<'a, K, V>(alloc: Alloc<'a>) -> ScratchMap<'a, K, V> {
    fn release<K, V>(#[blaze::consumes] (map, alloc): WithAlloc<'_, Map<K, V>>) {
        map.drop_with(alloc);
    }
    ScratchMap::<K, V>::new((Map::new(), alloc), release::<K, V>)
}

pub(crate) fn scratch_string(alloc: Alloc<'_>) -> ScratchString<'_> {
    fn release(#[blaze::consumes] (text, alloc): WithAlloc<'_, String>) {
        text.drop_with(alloc);
    }
    ScratchString::new((String::new(), alloc), release)
}

pub(crate) struct ScratchVec<'a, T>(Cleanup<'a, Vec<T>>);

impl<'a, T> ScratchVec<'a, T> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Self::guard(Vec::new(), alloc)
    }

    pub(crate) fn with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Self {
        with alloc = alloc {
            Self::guard(Vec::with_capacity(capacity), alloc)
        }
    }

    pub(crate) fn from_elem_in(value: T, len: usize, alloc: Alloc<'a>) -> Self
    where
        T: Clone,
    {
        with alloc = alloc {
            Self::guard(Vec::from_elem(value, len), alloc)
        }
    }

    pub(crate) fn from_slice_in(values: &[T], alloc: Alloc<'a>) -> Self
    where
        T: Clone,
    {
        with alloc = alloc {
            Self::guard(Vec::from_slice(values), alloc)
        }
    }

    pub(crate) fn from_iter_in(values: impl IntoIterator<Item = T>, alloc: Alloc<'a>) -> Self {
        let mut out = Self::new_in(alloc);
        with alloc = alloc {
            out.extend_from_iter(values);
        }
        out
    }

    pub(crate) fn free(#[blaze::consumes] self) {
        let (values, alloc) = LinearGuard::dismiss(self.0);
        values.drop_with(alloc);
    }

    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.0.1
    }

    pub(crate) fn dedup(&mut self)
    where
        T: Copy + PartialEq,
    {
        self.dedup_by(|a, b| a == b);
    }

    fn guard(#[blaze::consumes] values: Vec<T>, alloc: Alloc<'a>) -> Self {
        fn release<T>(#[blaze::consumes] (values, alloc): (Vec<T>, Alloc<'_>)) {
            values.drop_with(alloc);
        }
        Self(Cleanup::<Vec<T>>::new((values, alloc), release::<T>))
    }

    pub(crate) fn dedup_by(&mut self, same: impl FnMut(&T, &T) -> bool)
    where
        T: Copy,
    {
        let kept = dedup_prefix(self, same);
        self.truncate(kept);
    }
}

pub(crate) fn dedup_prefix<T: Copy>(values: &mut [T], mut same: impl FnMut(&T, &T) -> bool) -> usize {
    let mut kept = 0;
    for i in 0..values.len() {
        if kept == 0 || !same(&values[i], &values[kept - 1]) {
            values[kept] = values[i];
            kept += 1;
        }
    }
    kept
}

impl<T> Deref for ScratchVec<'_, T> {
    type Target = Vec<T>;

    fn deref(&self) -> &Vec<T> {
        &self.0.0
    }
}

impl<T> DerefMut for ScratchVec<'_, T> {
    fn deref_mut(&mut self) -> &mut Vec<T> {
        &mut self.0.0
    }
}
