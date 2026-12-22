//! num-iter = "=0.1.46"
fn main() {
    println!("{:?}", num_iter::range(-3i8, 4).collect::<Vec<_>>());
    println!("{:?}", num_iter::range_step(10u32, 0, 3).collect::<Vec<_>>());
    println!("{:?}", num_iter::range_step(250u8, 255, 3).collect::<Vec<_>>());
    println!("{:?}", num_iter::range_step_inclusive(100i8, 127, 9).collect::<Vec<_>>());
    println!("{:?}", num_iter::range_step(9i64, -9, -4).collect::<Vec<_>>());
    println!("{:?} {:?}", num_iter::range_inclusive(0u64, 5).rev().collect::<Vec<_>>(), num_iter::range(0i128, 5).size_hint());
    println!("{:?}", num_iter::range_step_from(1u16, 2).take(4).collect::<Vec<_>>());
}
