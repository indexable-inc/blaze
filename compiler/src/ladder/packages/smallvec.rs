//! smallvec = "=1.16.7"
use smallvec::{SmallVec, smallvec};
struct Noisy(u32);
impl Drop for Noisy { fn drop(&mut self) { print!("-{} ", self.0); } }
fn main() {
    let mut v: SmallVec<[u32; 4]> = smallvec![5, 3, 9];
    println!("{v:?} {}", v.spilled());
    v.push(1); v.push(7); v.insert(2, 8);
    println!("{v:?} {} {}", v.spilled(), v.len());
    v.sort_unstable(); v.dedup(); v.retain(|x| *x % 2 == 1);
    println!("{v:?} {:?} {}", v.pop(), v.iter().sum::<u32>());
    v.extend(100..110);
    println!("{:?} {:?}", v.drain(1..4).collect::<Vec<_>>(), v);
    v.truncate(2); v.shrink_to_fit();
    println!("{v:?} {}", v.spilled());
    let mut n: SmallVec<[Noisy; 2]> = SmallVec::new();
    for i in 0..5 { n.push(Noisy(i)); }
    drop(n.remove(1)); n.truncate(3);
    println!("| {}", n.len());
    let words: SmallVec<[String; 2]> = "the quick brown fox".split(' ').map(str::to_owned).collect();
    println!("{}", words.clone().into_iter().rev().collect::<Vec<_>>().join("+"));
}
