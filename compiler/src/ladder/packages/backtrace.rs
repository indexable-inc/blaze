//! backtrace = "=0.3.77"
#[inline(never)] fn deep(n: u32, out: &mut Vec<usize>) -> u32 { if n == 0 { backtrace::trace(|f| { out.push(f.ip() as usize); true }); 0 } else { std::hint::black_box(deep(n - 1, out)) + 1 } }
fn main() { let mut v = vec![]; println!("{}", deep(5, &mut v)); println!("{} {}", v.len() > 5, v.iter().all(|x| *x != 0)); println!("{}", backtrace::SymbolName::new(b"_ZN4core3fmt9Formatter3pad17h0123456789abcdefE")); }
