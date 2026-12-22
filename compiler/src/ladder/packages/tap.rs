//! tap = "=1.0.1"
use tap::{Conv, Pipe, Tap, TapFallible, TapOptional, TryConv};
fn main() { let v = vec![3, 1, 2].tap_mut(|v| v.sort()).tap(|v| println!("{v:?}")).pipe(|v| v.len()); println!("{v} {}", 5u8.conv::<u32>()); println!("{:?}", 300i32.try_conv::<u8>().is_err()); let _ = Some(1).tap_some(|x| println!("s{x}")).tap_none(|| println!("n")); let _ = "x".parse::<i32>().tap_err(|e| println!("{e}")).tap_ok(|_| ()); println!("{}", "abc".pipe_ref(|s: &str| s.len())); }
