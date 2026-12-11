// Wave G end-to-end test: core_prelude, defaulted generics, GATs, slices, ranges, str helpers.

use core::alloc::Layout;
use core::cmp::Ord;
use core::num::NonZeroU32;

struct Tagged<T, Tag = u8> {
    val: T,
    tag: Tag,
}

impl<T, Tag> Tagged<T, Tag> {
    fn new(val: T, tag: Tag) -> Self {
        Self { val, tag }
    }
}

trait Container {
    type Item<T>;
    fn wrap_u32(&self, x: u32) -> Self::Item<u32>;
}

struct Identity;

impl Container for Identity {
    type Item<T> = T;
    fn wrap_u32(&self, x: u32) -> u32 {
        x + 10
    }
}

fn main() {
    let a: Tagged<u32> = Tagged::new(42u32, 7u8);
    let b: Tagged<u32, u16> = Tagged::new(100u32, 300u16);
    assert_eq!(a.val, 42u32);
    assert_eq!(a.tag, 7u8);
    assert_eq!(b.val, 100u32);
    assert_eq!(b.tag, 300u16);

    let id = Identity;
    assert_eq!(id.wrap_u32(5u32), 15u32);

    let nz = NonZeroU32::new(9u32).unwrap();
    assert_eq!(nz.get(), 9u32);
    let lay = Layout::new::<u64>();
    assert_eq!(lay.size(), 8usize);
    assert_eq!(lay.align(), 8usize);
    assert_eq!(Ord::min(12u32, 4u32), 4u32);
    assert_eq!(Ord::max(12u32, 4u32), 12u32);

    let sq: [u32; 4] = core::array::from_fn(|i| ((i + 1) * (i + 1)) as u32);
    assert_eq!(sq[0], 1u32);
    assert_eq!(sq[3], 16u32);

    let mut acc: u32 = 0;
    for k in (0usize..10usize).step_by(3usize) {
        acc += k as u32;
    }
    assert_eq!(acc, 18u32); // 0 + 3 + 6 + 9

    let mut held: u32 = 99;
    let taken = core::mem::take(&mut held);
    assert_eq!(taken, 99u32);
    assert_eq!(held, 0u32);

    let bytes: &[u8] = b"hello world";
    assert!(bytes.starts_with(b"hello"));
    assert!(bytes.ends_with(b"world"));
    assert!(b"RuSt".eq_ignore_ascii_case(b"rust"));
    let s = core::str::from_utf8(bytes).unwrap();
    assert!(s.contains("lo wo"));
    let trimmed = "  \tblaze\r\n ".trim();
    assert_eq!(trimmed, "blaze");
    let (lhs, rhs) = "key=val=2".split_once('=').unwrap();
    assert_eq!(lhs, "key");
    assert_eq!(rhs, "val=2");
    let last_seg = "a/b/c.rs".trim_end_matches('/').rsplit('/').next().unwrap();
    assert_eq!(last_seg, "c.rs");

    let arr4: [u8; 4] = bytes[..4].try_into().unwrap();
    assert_eq!(arr4[0], b'h');
    assert_eq!(arr4[3], b'l');

    println!("waveg_prelude_ok {}", acc + taken + a.val);
}
