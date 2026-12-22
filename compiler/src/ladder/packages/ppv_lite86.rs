//! ppv-lite86 = "=0.2.21"
use ppv_lite86::{ArithOps, Machine, MultiLane, RotateEachWord32, Store, VZip, dispatch, dispatch_light128, vec128_storage};
dispatch_light128!(m, Mach, { fn mix(a: &mut [u32; 4], b: [u32; 4]) { let mut x: Mach::u32x4 = m.vec(*a); let y: Mach::u32x4 = m.vec(b); for _ in 0..3 { x = (x + y).rotate_each_word_right7() ^ y; } *a = x.to_lanes(); } });
fn main() { let mut a = [1, u32::MAX, 0x8000_0000, 7]; mix(&mut a, [5, 6, 7, 8]); println!("{a:x?}"); let s = vec128_storage::from([1u32, 2, 3, 4]); println!("{:?}", <[u32; 4]>::from(s)); }
