use core::ops::Index;

struct Blocks<T> {
    values: [T; 2],
}

impl<T> Index<usize> for Blocks<T> {
    type Output = T;

    fn index(&self, i: usize) -> &T {
        &self.values[i]
    }
}

trait ByteView {
    fn as_slice(&self) -> &[u8];
}

impl<T> ByteView for Blocks<T> {
    fn as_slice(&self) -> &[u8] {
        b"view"
    }
}

fn main() {
    let blocks = Blocks { values: [[0u8; 16], [1u8; 16]] };
    assert!(blocks.as_slice()[0] == b'v');
    assert!(u128::from_le_bytes(blocks[1usize]) == u128::from_le_bytes([1u8; 16]));
}
