//! oorandom = "=11.1.5"
fn main() {
    let mut r = oorandom::Rand32::new(4); let mut s = oorandom::Rand64::new_inc(4, 9);
    for _ in 0..5 { println!("{} {} {:?} {} {} {:?}", r.rand_u32(), r.rand_range(3..17), r.rand_float(), s.rand_u64(), s.rand_range(0..1000), s.rand_float()); }
    println!("{:?} {}", r.state(), oorandom::Rand32::new_inc(1, 2).rand_i32());
}
