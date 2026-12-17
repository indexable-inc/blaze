//! Standalone Stage-0 case using the same source modules as bstd.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

#[path = "../../../crates/blaze-int/src/lib.rs"]
mod int;
// blaze-int's time module refers to crate::Cast.
pub use int::Cast;
#[path = "../../../crates/blaze-std/src/safety/narrow.rs"]
mod narrow;
#[path = "../../../crates/blaze-std/src/safety/slice.rs"]
mod slice;
#[path = "../../../crates/blaze-std/src/safety/span.rs"]
mod span;
#[path = "../../../crates/blaze-std/src/secret.rs"]
mod secret;

use narrow::IntNarrowExt;
use secret::SecretBytes as Secret;
use slice::SliceSafeExt;
use span::{FileOffset, RelSpan};

fn spans() {
    let base = FileOffset::new(10);
    let start = FileOffset::new(12);
    let end = FileOffset::new(15);
    let span = RelSpan::from_relative(base, start, end).unwrap();
    assert_eq!(span.end().unwrap(), 5u32);
    let (lo, hi) = span.to_absolute(FileOffset::new(20)).unwrap();
    assert_eq!(lo.raw(), 22u32);
    assert_eq!(hi.raw(), 25u32);
    assert!(RelSpan::from_relative(base, end, start).is_none());
    assert!(span.to_absolute(FileOffset::new(u32::MAX - 2)).is_none());
}

fn slices(bytes: &mut [u8]) {
    assert!(bytes.try_split(5).is_none());
    assert!(bytes.try_subslice(3, 2).is_none());
    let (left, right) = bytes.try_split_mut(2).unwrap();
    assert!(left.try_copy_from(right).is_ok());
    let tail = right.try_subslice_mut(1, 2).unwrap();
    assert!(tail.try_copy_from(left).is_err());
    let (head, rest) = bytes.try_split(2).unwrap();
    assert_eq!(head[0], 3u8);
    assert_eq!(head[1], 4u8);
    assert_eq!(rest[1], 4u8);
}

fn narrowing(n: u64, len: usize) {
    assert!(n.try_u32().is_none());
    assert_eq!(n.trunc_u32(), 7u32);
    assert_eq!(n.sat_u32(), u32::MAX);
    assert!(len.try_u8().is_none());
    assert_eq!(len.try_u16().unwrap(), 256u16);
}

fn main() {
    spans();
    slices(&mut [1u8, 2, 3, 4]);
    narrowing(0x1_0000_0007, 256);

    let mut key = Secret::<5>::new([1u8, 2, 3, 4, 5]);
    let other = Secret::<5>::new([1u8, 2, 3, 4, 5]);
    assert_eq!(key.len(), 5usize);
    assert_eq!(key.expose()[4], 5u8);
    assert!(key.ct_eq(&other));
    key.zeroize_now();
    assert!(!key.ct_eq(&other));
    for byte in key.expose().iter() {
        assert_eq!(*byte, 0u8);
    }
}
