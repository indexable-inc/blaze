//! subtle = { version = "=2.6.1", features = ["const-generics"] }
use subtle::*;
fn main() {
    let c = |b: bool| Choice::from(b as u8);
    println!("{} {} {} {}", (c(true) & c(false)).unwrap_u8(), (c(true) | c(false)).unwrap_u8(), (c(true) ^ c(true)).unwrap_u8(), (!c(false)).unwrap_u8());
    println!("{:?} {:?} {:?}", [1u8, 2, 3][..].ct_eq(&[1, 2, 3]), [1u8, 2][..].ct_eq(&[1, 2, 3]), (-5i64).ct_eq(&-5));
    for (a, b) in [(0u64, u64::MAX), (7, 7), (1 << 63, 3)] { print!("{:?} {:?} ", a.ct_gt(&b), a.ct_lt(&b)); } println!("{:?}", 200u8.ct_gt(&100));
    println!("{} {}", u32::conditional_select(&1, &2, c(true)), <[i16; 3]>::conditional_select(&[1; 3], &[9; 3], c(false))[2]);
    let (mut a, mut b) = (1u128, 2); u128::conditional_swap(&mut a, &mut b, c(true)); a.conditional_assign(&77, c(false)); let mut n = 5i32; n.conditional_negate(c(true)); println!("{a} {b} {n}");
    let o = |v: u8, s| CtOption::new(v, c(s)); println!("{:?} {:?} {}", o(3, true).map(|x| x + 1).into_option(), o(3, true).and_then(|x| o(x * 2, x > 5)).into_option(), o(1, false).unwrap_or(9)); println!("{:?} {:?}", o(1, false).ct_eq(&o(2, false)), o(4, false).or_else(|| o(5, true)).unwrap());
    println!("{:?}", std::cmp::Ordering::Less.ct_eq(&std::cmp::Ordering::Less));
}
