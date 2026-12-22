//! arrayref = "=0.3.9"
use arrayref::{array_mut_ref, array_ref, array_refs, mut_array_refs};
fn main() { let mut d: [u8; 12] = std::array::from_fn(|i| i as u8 * 3); println!("{:?} {}", array_ref![d, 2, 4], u32::from_le_bytes(*array_ref![d, 4, 4])); let (a, b, c) = array_refs![&d, 2, 3, 7]; println!("{a:?} {b:?} {c:?}"); { let (x, y) = mut_array_refs![&mut d, 5, 7]; x[0] = 99; y[6] = 98; } *array_mut_ref![d, 3, 2] = [1, 2]; println!("{d:?}"); println!("{}", std::panic::catch_unwind(|| *array_ref![[0u8; 3][..], 1, 3]).is_err()); }
