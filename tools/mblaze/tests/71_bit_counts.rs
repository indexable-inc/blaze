// A reverse bit reader skips the stop bit plus the leading zeros of its last byte.
fn start(last: u8) -> u32 { last.leading_zeros() + 1 }
fn main() {
    assert_eq!(start(0x80), 1u32);
    assert_eq!(start(1), 8u32);
    assert_eq!(0u16.trailing_zeros(), 16u32);
    assert_eq!(0xffu8.leading_ones(), 8u32);
    assert_eq!(0xffffu16.trailing_ones(), 16u32);
    let signed = -1i8;
    assert_eq!(signed.count_ones(), 8u32);
}
