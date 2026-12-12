// Keys compare by content, regardless of allocator identity.
#[derive(Clone, Copy)]
struct Key<A> {
    text: &'static str,
    allocator: A,
}

impl<A, B> PartialEq<Key<B>> for Key<A> {
    fn eq(&self, other: &Key<B>) -> bool {
        self.text == other.text
    }
}

fn main() {
    let a = Key { text: "name", allocator: 1u32 };
    let b = Key { text: "name", allocator: 2u32 };
    let c = Key { text: "version", allocator: 1u32 };
    assert!(a == b);
    assert!(!(a != b));
    assert!(a != c);
    assert!(&(0u32, a) == &(0u32, b));
    assert!(PartialEq::eq(&(0u32, a), &(0u32, b)));
    assert!((0u32, [a]) == (0u32, [b]));
    assert!((0u32, [a]) != (0u32, [c]));
}
