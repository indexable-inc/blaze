use core::ops::Deref;

struct Scratch {
    data: [u32; 3],
}

impl Deref for Scratch {
    type Target = [u32];

    fn deref(&self) -> &[u32] {
        &self.data
    }
}

trait Count {
    fn count_items(&self) -> usize;
}

impl<T> Count for &[T] {
    fn count_items(&self) -> usize {
        self.len()
    }
}

trait SliceCount {
    fn count_slice(&self) -> usize;
}

impl<T> SliceCount for [T] {
    fn count_slice(&self) -> usize {
        self.len()
    }
}

fn borrowed_len(scratch: &Scratch) -> usize {
    scratch.len()
}

fn main() {
    let scratch = Scratch { data: [1, 2, 3] };
    assert_eq!(scratch.len(), 3);
    assert_eq!(borrowed_len(&scratch), 3);
    let slice = &scratch.data[1..];
    assert_eq!(slice.count_items(), 2);
    assert_eq!(slice.count_slice(), 2);
}
