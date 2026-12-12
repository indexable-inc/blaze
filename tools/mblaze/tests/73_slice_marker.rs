use core::marker::PhantomData;

#[repr(transparent)]
struct View<T> {
    marker: PhantomData<fn() -> T>,
    bytes: [u8],
}

impl<T> View<T> {
    fn from_bytes(bytes: &[u8]) -> &Self {
        // SAFETY: the marker is zero-sized and the transparent tail is [u8].
        unsafe { &*(bytes as *const [u8] as *const Self) }
    }
    fn len(&self) -> usize { self.bytes.len() }
}

fn main() {
    assert_eq!(core::mem::size_of::<Column<u8>>(), 8usize);
    assert_eq!(RIGHT, 8usize);
    assert_eq!(core::mem::offset_of!(Root, right), RIGHT);
    assert_eq!(COLUMN.len, 2u32);
    let bytes = [3u8, 5u8, 7u8];
    let view = View::<u32>::from_bytes(&bytes);
    assert_eq!(view.len(), 3usize);
    assert_eq!(view.bytes[2], 7u8);
}

#[repr(C)]
struct Column<T> { offset: i32, len: u32, marker: PhantomData<T> }

#[repr(C)]
struct Root { left: Column<u8>, right: Column<u8> }

const COLUMN: Column<u8> = Column { offset: -8, len: 2, marker: PhantomData };
const RIGHT: usize = core::mem::offset_of!(Root, right);
