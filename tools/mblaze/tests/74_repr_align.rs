use core::alloc::Layout;
use core::mem::{size_of, align_of, offset_of};

#[repr(C, align(16))]
struct Block([u8; 16]);

#[repr(align(32))]
struct Padded<T>(T);

#[repr(C)]
struct Root {
    tag: u8,
    block: Block,
}

const ALIGN: usize = align_of::<Block>();
const OFFSET: usize = offset_of!(Root, block);
const STRIDE: usize = size_of::<Padded<u8>>();

fn main() {
    assert_eq!(FLAG, 1usize);
    assert_eq!(offset_of!(Header, flag), FLAG);
    assert_eq!(size_of::<Header>(), 4usize);
    assert_eq!(size_of::<Index>(), 2usize);
    assert_eq!(ALIGN, 16);
    assert_eq!(OFFSET, 16);
    assert_eq!(STRIDE, 32);
    assert_eq!(align_of::<Block>(), ALIGN);
    assert_eq!(offset_of!(Root, block), OFFSET);
    assert_eq!(size_of::<Padded<u8>>(), STRIDE);
    let layout = Layout::array::<Block>(3).unwrap();
    assert_eq!(layout.align(), ALIGN);
    assert_eq!(layout.size(), 48);
}

#[repr(u8)]
enum Edition { First, Second }

#[repr(u16)]
enum Index { A, B }

#[repr(C)]
struct Header { edition: Edition, flag: bool, index: Index }

const FLAG: usize = offset_of!(Header, flag);
