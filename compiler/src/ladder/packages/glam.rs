//! glam = "=0.30.10"
use glam::{Mat4, Quat, Vec3};

fn main() {
    let a = Vec3::new(1.0, 2.0, 3.0);
    let b = Vec3::new(-4.0, 2.0, 1.0);
    println!("{} {:?}", a.dot(b), a.cross(b).to_array());
    let turn = Quat::from_xyzw(0.0, 1.0, 0.0, 0.0);
    let transform = Mat4::from_scale_rotation_translation(Vec3::splat(2.0), turn, b);
    let p = transform.transform_point3(a);
    println!("{:?} {:?}", p.to_array(), transform.transform_vector3(a).to_array());
    println!(
        "{} {}",
        transform.inverse().transform_point3(p) == a,
        Vec3::ZERO.try_normalize().is_none()
    );
}
