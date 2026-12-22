//! either = "=1.15.0"
use either::{Either, Left, Right, for_both};
fn evens(up: bool) -> impl Iterator<Item = u32> { if up { Left((0..10).step_by(2)) } else { Right((0..10).rev().filter(|x| x % 2 == 0)) } }
fn main() {
    let (a, b): (Either<i32, u8>, Either<i32, u8>) = (Left(4), Right(9));
    println!("{a:?} {b:?} {} {}", a.is_left(), b.flip().left_or(0));
    println!("{} {}", a.either(|x| x, |y| y as i32 * 2), b.either(|x| x, |y| y as i32 * 2));
    println!("{:?} {:?}", evens(true).collect::<Vec<_>>(), evens(false).collect::<Vec<_>>());
    println!("{} {:?}", for_both!(b, x => x.to_string() + "!"), a.map_left(|x| x * 100).right_or_else(|x| x as u8));
    let r: Result<u8, i32> = b.into();
    println!("{r:?}");
}
