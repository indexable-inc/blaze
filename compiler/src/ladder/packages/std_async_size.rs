// The sizes of futures whose frame holds each local once in rustc too. Locals of different suspensions share no bytes
// in ours, and rustc pads what several suspensions keep, so other sizes differ.
use std::{mem::size_of_val as s, future::Future};
async fn y() {}
struct F<T>(T);
fn fuse<T: Future>(t: T) -> F<T> { F(t) }
impl<T> F<T> { fn poke(&mut self) {} }
fn main() {
    let mk = || async { 5 };
    println!("{}", s(&mk()));
    println!("{}", s(&async { let r; r = 5; r }));
    println!("{}", s(&async { let a = mk(); a.await }));
    println!("{}", s(&async { let r; let mut a = F(1u8); y().await; a.poke(); r = 3; r }));
    println!("{}", s(&async { let r; { let mut a = fuse(mk()); let mut b = fuse(mk()); y().await; a.poke(); b.poke(); r = 3; } r }));
    println!("{}", s(&async { let r: i32; { let mut a = fuse(mk()); let mut b = fuse(mk()); let mut p = || { a.poke(); b.poke(); std::task::Poll::Ready(4) }; r = std::future::poll_fn(move |_| p()).await; } r }));
}
