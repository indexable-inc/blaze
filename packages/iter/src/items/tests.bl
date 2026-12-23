use super::Items;

struct Batch([i32; 3]);

impl<'a> IntoIterator for &'a Batch {
    type Item = &'a i32;
    type IntoIter = core::slice::Iter<'a, i32>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

#[test]
fn borrowed_pipeline() {
    let v = Batch([1, 2, 3]);
    let mut it = v.map(|x| *x + 1);
    assert_eq!(it.next(), Some(2));
    assert_eq!(v.sum::<i32>(), 6);
    assert_eq!(v.filter(|x| **x > 1).sum::<i32>(), 5);
}

#[test]
fn existing_methods() {
    assert_eq!(Some(1).map(|x| x + 1), Some(2));
    assert_eq!([1, 2].map(|x| x + 1), [2, 3]);
    assert_eq!((1..3).map(|x| x + 1).sum::<i32>(), 5);
}

struct Cursor([i32; 1]);

impl Iterator for Cursor {
    type Item = i32;

    fn next(&mut self) -> Option<i32> {
        Some(self.0[0])
    }
}

impl<'a> IntoIterator for &'a Cursor {
    type Item = &'a i32;
    type IntoIter = core::slice::Iter<'a, i32>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

#[test]
fn iterator_precedes_borrow() {
    let cursor = Cursor([2]);
    assert_eq!(cursor.map(|x: i32| x).next(), Some(2));
}

#[test]
fn lazy_adapters() {
    let v = Batch([1, 2, 3]);
    let seen = core::cell::Cell::new(0);
    let mut it = v.filter_map(|x| {
        seen.set(*x);
        Some(*x)
    });
    assert_eq!(seen.get(), 0);
    assert_eq!(it.next(), Some(1));
    assert_eq!(seen.get(), 1);
    assert_eq!(v.enumerate().next(), Some((0, &1)));
    assert_eq!(v.take(1).next(), Some(&1));
    assert_eq!(v.skip(1).next(), Some(&2));
    assert_eq!(v.zip([4]).next(), Some((&1, 4)));
}
