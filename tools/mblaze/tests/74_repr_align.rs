use core::alloc::Layout;
use core::mem::{size_of, align_of, offset_of};

#[repr(C, align(16))]
struct Block([u8; 16]);

#[repr(align(32))]
struct Padded<T>(T);

#[cfg_attr(all(target_arch = "aarch64", target_vendor = "apple"), repr(C, align(128)))]
#[cfg_attr(not(all(target_arch = "aarch64", target_vendor = "apple")), repr(C, align(64)))]
struct Line<T>(T);

#[repr(align(256))]
#[cfg_attr(not(test), derive(Clone), cfg_attr(all(), cfg(test)))]
struct Absent(TestOnlyType);

struct Byte(u8);

#[cfg_attr(all(not(test),), cfg_attr(any(), cfg(test)), repr(C, align(16)),)]
struct Selected(u8);

#[repr(C)]
struct Root {
    tag: u8,
    block: Block,
}

const ALIGN: usize = align_of::<Block>();
const OFFSET: usize = offset_of!(Root, block);
const STRIDE: usize = size_of::<Padded<u8>>();

fn main() {
    assert_eq!(cfg!(target_vendor = "apple"), cfg!(target_os = "macos"));
    let wide = cfg!(all(target_arch = "aarch64", target_os = "macos"));
    let line: usize = if wide { 128 } else { 64 };
    assert_eq!(align_of::<Line<u8>>(), line);
    assert_eq!(size_of::<Line<u8>>(), line);
    assert_eq!(align_of::<Byte>(), 1);
    assert_eq!(align_of::<Selected>(), 16);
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
