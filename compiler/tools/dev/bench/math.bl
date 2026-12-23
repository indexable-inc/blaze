// Host layout expanded from packages/gpu/src/vec.bl vector!(Vec3, vec3, f32, x, y, z).
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Vec3 { pub x: f32, pub y: f32, pub z: f32 }
#[inline]
pub const fn vec3(x: f32, y: f32, z: f32) -> Vec3 { Vec3 { x, y, z } }
fn main() {
    let mut sum = 0u64;
    for i in 0u64..33554432u64 {
        let x = (i & 255) as f32;
        let y = ((i >> 8) & 255) as f32;
        let z = ((i >> 16) & 255) as f32;
        let a = vec3(x, y, z);
        let b = vec3(y + 1.0, z - 1.0, x + 2.0);
        let c = a.cross(b);
        sum += c.x.to_bits() as u64 + c.y.to_bits() as u64 + c.z.to_bits() as u64;
    }
    println!("{}", sum);
}
