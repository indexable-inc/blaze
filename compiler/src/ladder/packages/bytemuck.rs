//! bytemuck = { version = "=1.25.2", features = ["extern_crate_alloc"] }
use bytemuck::{Zeroable, cast, cast_slice, pod_read_unaligned, try_cast_slice, try_from_bytes};
fn main() {
    let v = [0x0403_0201u32, 0x0807_0605]; let b: &[u8] = cast_slice(&v); println!("{b:?}");
    println!("{:?} {:?}", cast::<f32, u32>(1.5), cast::<[u16; 4], u64>([1, 2, 3, 4]));
    println!("{:?} {:?}", try_cast_slice::<u8, u32>(&b[..7]).map_err(|e| e.to_string()), try_cast_slice::<u8, u16>(&b[..6]));
    println!("{:?} {:?}", try_from_bytes::<u32>(&b[1..5]).map_err(|e| e.to_string()), pod_read_unaligned::<u32>(&b[1..5]));
    let z: [u64; 3] = Zeroable::zeroed(); println!("{z:?} {:?}", bytemuck::bytes_of(&-2i16));
    let mut w = [0u8; 8]; bytemuck::cast_slice_mut::<u8, u8>(&mut w)[3] = 9; println!("{w:?} {:?}", bytemuck::allocation::pod_collect_to_vec::<u8, u64>(&w));
}
