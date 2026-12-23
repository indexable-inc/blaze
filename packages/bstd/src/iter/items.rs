use core::iter::{Enumerate, Filter, FilterMap, Map, Skip, Sum, Take, Zip};

/// Start a pipeline by borrowing a collection. Each step after the first uses
/// `Iterator`. A vector's `v.map(f)` leaves `v.len()` available.
/// Arrays and options keep their inherent `map`. Write `Items::map(&array, f)`
/// to borrow instead. An iterator's `iter.map(f)` takes the iterator by value.
/// If a shared reference itself implements Iterator, use `Iterator::map` or
/// `Items::map` to choose between the two traits.
pub trait Items: IntoIterator + Sized {
    #[inline]
    fn map<B, F: FnMut(Self::Item) -> B>(self, f: F) -> Map<Self::IntoIter, F> {
        Iterator::map(self.into_iter(), f)
    }

    #[inline]
    fn filter<P: FnMut(&Self::Item) -> bool>(self, predicate: P) -> Filter<Self::IntoIter, P> {
        Iterator::filter(self.into_iter(), predicate)
    }

    #[inline]
    fn filter_map<B, F: FnMut(Self::Item) -> Option<B>>(self, f: F) -> FilterMap<Self::IntoIter, F> {
        Iterator::filter_map(self.into_iter(), f)
    }

    #[inline]
    fn enumerate(self) -> Enumerate<Self::IntoIter> {
        Iterator::enumerate(self.into_iter())
    }

    #[inline]
    fn zip<U: IntoIterator>(self, other: U) -> Zip<Self::IntoIter, U::IntoIter> {
        Iterator::zip(self.into_iter(), other)
    }

    #[inline]
    fn take(self, n: usize) -> Take<Self::IntoIter> {
        Iterator::take(self.into_iter(), n)
    }

    #[inline]
    fn skip(self, n: usize) -> Skip<Self::IntoIter> {
        Iterator::skip(self.into_iter(), n)
    }

    #[inline]
    fn sum<S: Sum<Self::Item>>(self) -> S {
        Iterator::sum(self.into_iter())
    }
}

impl<T: ?Sized> Items for &T where Self: IntoIterator {}

#[cfg(test)]
mod tests;
