//! futures = "=0.3.31"
use futures::executor::block_on;
use std::future::{ready, Future};
async fn thrice<T>(f: impl AsyncFn(u32) -> T) -> [T; 3] { [f(1).await, f(2).await, f(3).await] }
async fn thrice_mut<T>(mut f: impl AsyncFnMut(u32) -> T) -> [T; 3] { [f(1).await, f(2).await, f(3).await] }
async fn once<T>(f: impl AsyncFnOnce(u32) -> T) -> T { f(7).await }
async fn retry<T, U>(retries: usize, f: impl AsyncFn() -> Result<T, U>) -> Result<T, U> { let mut r = f().await; for _ in 0..retries { if r.is_ok() { return r; } r = f().await; } r }
async fn double(n: u32) -> u32 { n * 2 }
struct Loud(&'static str); impl Drop for Loud { fn drop(&mut self) { println!("drop {}", self.0); } }
fn main() {
    let base = 10; println!("{:?}", block_on(thrice(|n| async move { n + base }))); println!("{:?}", block_on(thrice(double))); println!("{:?}", block_on(thrice(ready::<u32>)));
    let p: fn(u32) -> std::future::Ready<u32> = ready; println!("{:?}", block_on(thrice(&p)));
    let mut seen = Vec::new(); println!("{:?}", block_on(thrice_mut(|n| { seen.push(n); let l = seen.len(); async move { l as u32 * n } }))); println!("{seen:?}");
    let l = Loud("held"); println!("{}", block_on(once(move |n| { println!("in {}", l.0); async move { n + 1 } }))); let l = Loud("moved"); println!("{}", block_on(once(move |n| async move { let l = l; println!("in {}", l.0); n + 2 })));
    let left = std::cell::Cell::new(2u32); println!("{:?}", block_on(retry(5, || { let n = left.get(); left.set(n.saturating_sub(1)); async move { if n == 0 { Ok("done") } else { Err(n) } } })));
}
