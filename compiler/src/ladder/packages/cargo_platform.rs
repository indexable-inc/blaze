//! cargo-platform = "=0.3.3"
use cargo_platform::{Cfg, Platform};
fn main() { let c: Vec<Cfg> = ["unix", "target_os=\"linux\"", "feature=\"x\""].iter().map(|s| s.parse().unwrap()).collect(); for p in ["cfg(unix)", "cfg(all(unix, not(target_os = \"macos\")))", "x86_64-unknown-linux-gnu", "cfg(any(windows, feature = \"y\"))", "cfg(all())", "cfg(a", "cfg(not(a, b))", "cfg(true)"] { match p.parse::<Platform>() { Ok(q) => println!("{q} {}", q.matches("x86_64-unknown-linux-gnu", &c)), Err(e) => println!("{e}") } } }
