use core::ops::Deref;
use core::ops::DerefMut;

struct Cell {
    value: i32,
}

impl Cell {
    fn increment(&mut self) {
        self.value += 1;
    }
}

struct Guard<T, const MUT: bool = true> {
    inner: T,
}

impl<T, const MUT: bool> Deref for Guard<T, MUT> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.inner
    }
}

impl<T> DerefMut for Guard<T, true> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.inner
    }
}

type ReadOnly<T, const MUT: bool = false> = Guard<T, MUT>;

impl<T> Guard<T, true> {
    fn freeze(self) -> Guard<T, false> {
        Guard { inner: self.inner }
    }
}

fn guard() -> Guard<Cell> {
    Guard { inner: Cell { value: 1 } }
}

fn main() {
    let mut cell = guard();
    cell.increment();
    let frozen: ReadOnly<Cell> = cell.freeze();
    assert_eq!(frozen.inner.value, 2);
}
