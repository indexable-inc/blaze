fn u64(value: u64) -> i32 {
    value as i32
}

pub fn two() -> i32 {
    let convert = u64;
    convert(2)
}

struct Pair<T, U = T> {
    first: T,
    second: U,
}

struct Packet {
    bytes: [u8; WIDTH],
}

pub const WIDTH: usize = 2usize;

struct Buffer<T>(T);
type Bytes<const N: usize> = Buffer<[u8; N]>;

impl<const N: usize> Buffer<[u8; N]> {
    fn wrap(bytes: [u8; N]) -> Self {
        Buffer(bytes)
    }
}

pub fn check_local_lengths_and_defaults() {
    const LEN: usize = 2;
    let before: [u8; (4 - 1) - 1] = [1; LEN];
    let explicit = Bytes::<LEN>::wrap(before);
    let inferred = Bytes::wrap(explicit.0);
    assert!(inferred.0[1] == 1);
    let packet = Packet { bytes: before };
    assert!(packet.bytes[1] == 1);
    {
        const LEN: usize = 3;
        let inner: [u8; 3] = [2; LEN];
        assert!(inner[LEN - 1] == 2);
    }
    let after: [u8; 2] = [3; LEN];
    let pair: Pair<u8> = Pair::<u8> { first: before[1], second: after[1] };
    assert!(LEN == 2);
    assert!(pair.first == 1);
    assert!(pair.second == 3);
}

trait Storage {
    type Inner;
}

impl Storage for u32 {
    type Inner = u8;
}

// Resolve the field through a subtrait without passing its extra parameter
// to the parent that actually declares Inner.
trait ChildStorage<X>: Storage {}
impl ChildStorage<u16> for u32 {}

struct Projected<T>(T::Inner)
where
    T: ChildStorage<u16>;

const PROJECTED: Projected<u32> = Projected::<u32>(7u8);

pub fn check_projected_field() {
    let byte: u8 = PROJECTED.0;
    assert!(byte == 7);
}

pub type Sum = i32;

#[macro_export]
macro_rules! add_two {
    ($value:expr) => {
        { let value: $crate::Sum = $value; value + $crate::two() }
    };
}
