use std::marker::PhantomData; struct P<T: ?Sized> { _p: PhantomData<T> } trait Trait: Sized { const V: usize; } struct S<T>(T); impl<T> Trait for S<T> { const V: usize = 0; }
fn main() {
    println!("{}", if let &0 = &0 { 0 } else { 1 }); println!("{}", if let &&0 = &&0 { 0 } else { 1 }); println!("{}", if let &mut 0 = &mut 0 { 0 } else { 1 });
    println!("{}", if let &&mut 0 = &&mut 0 { 0 } else { 1 }); println!("{}", if let (0, 1) = (0, 1) { 0 } else { 1 }); println!("{}", if let [0] = b"\0" { 0 } else { 1 });
    let p = PhantomData::<u8>; println!("{}", if let PhantomData::<u8> {} = p { 0 } else { 1 }); println!("{}", if let ::std::marker::PhantomData = p {} == ());
    println!("{}", if let <S<u8> as Trait>::V = 0 { 0 } else { 1 }); println!("{}", if let -1..=1 = 0 { 0 } else { 1 });
    println!("{}", match &(1, 2) { (a, b) if a < b => *a, (_, b) => *b }); println!("{}", match &&[1, 2, 3] { [a, .., c] => a + c });
    println!("{}", match "ab" { "ab" => 1, _ => 2 }); println!("{}", match b"ab" { b"ab" => 1, _ => 2 });
    println!("{}", match &Some(3) { Some(x) => *x, None => 0 }); let _ = P::<u8> { _p: PhantomData };
}
