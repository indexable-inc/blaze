//! anyhow = "=1.0.105"
use anyhow::{Context, Result, anyhow, bail, ensure};
#[derive(Debug)] struct E(u8); impl std::fmt::Display for E { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "e{}", self.0) } } impl std::error::Error for E {}
struct D; impl Drop for D { fn drop(&mut self) { println!("drop"); } }
fn a(n: i32) -> Result<i32> { let _d = D; ensure!(n > 0, "n was {n}"); if n == 1 { bail!(E(7)); } if n == 2 { "x".parse::<i32>().context("parsing")?; } if n == 3 { None::<i32>.with_context(|| format!("none {n}"))?; } ensure!(n != 4); Ok(n) }
fn main() { for n in 0..6 { match a(n).context("outer") { Ok(v) => println!("{v}"), Err(e) => { println!("{e} | {e:#} | {:?} {:?}", e.chain().map(|c| c.to_string()).collect::<Vec<_>>(), e.root_cause().to_string()); println!("{:?} {}", e.downcast_ref::<E>(), e.is::<std::num::ParseIntError>()); } } } let e = anyhow!(E(3)).context("c"); println!("{:?}", e.downcast::<E>()); println!("{:?}", anyhow!("plain")); println!("{}", std::mem::size_of::<anyhow::Error>()); }
