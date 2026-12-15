use core::ops::{Deref, DerefMut};

struct Rows<M> {
    values: M,
}

impl<M: Deref<Target = [u32]>> Rows<M> {
    fn first(&self) -> u32 {
        self.values[0]
    }
}

fn set_first<M: DerefMut<Target = [u32]>>(mut rows: M, value: u32) {
    rows.deref_mut()[0] = value;
}

fn main() {
    let mut values = [1u32];
    set_first(&mut values[..], 2);
    let rows = Rows { values: &values[..] };
    assert_eq!(rows.first(), 2);
}
