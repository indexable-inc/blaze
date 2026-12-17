const ONE32: f32 = 1f32;
const ONE64: f64 = 1f64;

fn main() {
    assert_eq!(1f32.to_bits(), 0x3f800000u32);
    assert_eq!(1f64.to_bits(), 0x3ff0000000000000u64);
    assert_eq!(ONE32, 1.0f32);
    assert_eq!(ONE64, 1E0f64);
    assert_eq!(1e-4f32, 0.0001f32);
}
