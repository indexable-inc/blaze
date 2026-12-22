//! fallible-iterator = "=0.3.0"
use fallible_iterator::{convert, DoubleEndedFallibleIterator, FallibleIterator};
fn it(v: Vec<Result<i32, String>>) -> impl DoubleEndedFallibleIterator<Item = i32, Error = String> { convert(v.into_iter()) }
fn main() {
    let bad = || vec![Ok(1), Ok(4), Err("e".to_string()), Ok(5)]; let ok = || (1..=6).map(Ok).collect::<Vec<_>>();
    println!("{:?} {:?} {:?}", it(bad()).collect::<Vec<_>>(), it(ok()).map(|x| Ok(x * x)).filter(|x| Ok(x % 2 == 0)).collect::<Vec<_>>(), it(bad()).take(2).count());
    println!("{:?} {:?} {:?}", it(ok()).fold(0, |a, x| if x > 5 { Err(format!("big {a}")) } else { Ok(a + x) }), it(ok()).max(), it(bad()).any(|x| Ok(x == 4)));
    println!("{:?}", it(ok()).zip(it(ok()).skip(2)).chain(it(vec![Ok(9)]).enumerate().map(|(a, b)| Ok((a as i32, b)))).step_by(2).collect::<Vec<_>>());
    let mut p = it(bad()).peekable(); println!("{:?}", p.peek()); println!("{:?} {:?} {:?} {:?}", p.next(), p.next(), p.next(), p.next()); println!("{:?} {:?}", it(ok()).rev().position(|x| Ok(x == 2)), it(ok()).partition::<Vec<_>, _>(|x| Ok(*x < 3)));
}
