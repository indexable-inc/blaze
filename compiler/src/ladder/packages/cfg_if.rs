//! cfg-if = "=1.0.5"
use cfg_if::cfg_if;
cfg_if! { if #[cfg(windows)] { fn os() -> &'static str { "windows" } } else if #[cfg(all(unix, target_pointer_width = "64"))] { fn os() -> &'static str { "unix 64" } mod more { pub const X: u8 = 7; } } else { compile_error!("neither"); } }
fn main() { cfg_if! { if #[cfg(feature = "none")] { let x = 1u8; } else { let x = more::X; } } println!("{} {x}", os()); }
