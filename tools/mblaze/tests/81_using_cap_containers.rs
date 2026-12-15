// Small storage makes the allocator selected at each operation observable.
#[derive(Clone, Copy)]
struct Alloc<'a> { id: &'a u32 }

#[blaze::drop_with]
trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}

mod cap {
    use super::{Alloc, DropWith};

    #[blaze::linear]
    pub struct VecIdx<T, I> { slot: Option<T>, capacity: I, owner: u32 }
    pub type Vec<T> = VecIdx<T, usize>;

    impl<T> VecIdx<T, usize> {
        pub fn with_capacity(n: usize) -> Self using alloc: Alloc<'_> {
            Self { slot: None, capacity: n, owner: *alloc.id }
        }
        pub fn from_elem(value: T, n: usize) -> Self using alloc: Alloc<'_> {
            let mut out = Self::with_capacity(n);
            out.push(value);
            out
        }
        pub fn push(#[blaze::consumes] &mut self, value: T) using alloc: Alloc<'_> {
            assert_eq!(self.owner, *alloc.id);
            assert_eq!(self.capacity, 1usize);
            self.slot = Some(value);
        }
        pub fn clone_in(&self) -> Self using alloc: Alloc<'_> where T: Copy {
            let mut out = Self::with_capacity(self.capacity);
            out.push(self.slot.unwrap());
            out
        }
        pub fn pop(&mut self) -> Option<T> { self.slot.take() }
        #[blaze::consumes]
        pub fn free(self) using alloc: Alloc<'_> {
            assert_eq!(self.owner, *alloc.id);
        }
    }

    impl<'a, T> DropWith<Alloc<'a>> for VecIdx<T, usize> {
        #[blaze::consumes]
        fn drop_with(self, cx: Alloc<'a>) {
            with alloc = cx { self.free() }
        }
    }

    #[blaze::linear]
    pub struct Box<T> { value: T, owner: u32 }
    impl<T> Box<T> {
        pub fn new(value: T) -> Self using alloc: Alloc<'_> {
            Self { value, owner: *alloc.id }
        }
        #[blaze::consumes]
        pub fn into_inner(self) -> T using alloc: Alloc<'_> {
            assert_eq!(self.owner, *alloc.id);
            self.value
        }
    }

    #[blaze::linear]
    pub struct String { bytes: Vec<u8> }
    impl String {
        pub fn with_capacity(n: usize) -> Self using alloc: Alloc<'_> {
            Self { bytes: Vec::with_capacity(n) }
        }
        pub fn push_str(&mut self, text: &str) using alloc: Alloc<'_> {
            self.bytes.push(text.as_bytes()[0]);
        }
        #[blaze::consumes]
        pub fn into_bytes(self) -> Vec<u8> { self.bytes }
    }
}

mod work {
    use super::{Alloc, DropWith};
    use super::cap::{Box, Vec};

    fn fill<T>(x: T) -> Vec<T> using alloc: Alloc<'_> {
        let mut v = Vec::<T>::with_capacity(1usize);
        Vec::push(&mut v, x);
        v
    }
    pub fn roundtrip<T>(x: T) -> T where T: Copy, using (alloc: Alloc<'_>) {
        let v = fill(x);
        let mut copy = v.clone_in();
        v.drop_with(alloc);
        let boxed = Box::<T>::new(copy.pop().unwrap());
        copy.free();
        boxed.into_inner()
    }
}

use cap::{String, Vec};
type Box<T> = cap::Box<T>;

fn main() {
    // Qualified standard macros stay independent of the imported linear types.
    let empty: alloc::vec::Vec<u8> = alloc::vec![];
    assert_eq!(empty.len(), 0usize);
    let plain: std::vec::Vec<u8> = std::vec![8u8; 0usize];
    assert_eq!(plain.len(), 0usize);
    let text: std::string::String = std::format!("ok");
    assert!(text.as_str() == "ok");

    let id = 41u32;
    let using alloc = Alloc { id: &id };
    let boxed = Box::new(42u32);
    assert_eq!(boxed.into_inner(), 42u32);
    let make_box = Box::<u32>::new;
    let from_item = make_box(43u32);
    assert_eq!(from_item.into_inner(), 43u32);
    assert_eq!(work::roundtrip(23u8), 23u8);
    assert_eq!(work::roundtrip(9000000000u64), 9000000000u64);
    let mut single: Vec<u8> = vec![11u8];
    assert_eq!(single.pop().unwrap(), 11u8);
    single.free();
    let mut repeated: Vec<u8> = vec![17u8; 1usize];
    assert_eq!(repeated.pop().unwrap(), 17u8);
    repeated.free();
    let s: String = format!("A");
    let mut bytes = s.into_bytes();
    assert_eq!(bytes.pop().unwrap(), 65u8);
    bytes.drop_with(alloc);
}
