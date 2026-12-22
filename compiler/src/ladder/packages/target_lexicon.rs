//! target-lexicon = "=0.13.6"
use target_lexicon::Triple;
fn main() { for t in ["x86_64-unknown-linux-gnu", "aarch64-apple-darwin", "thumbv7em-none-eabihf", "wasm32-wasip1", "riscv64gc-unknown-linux-musl", "i686-pc-windows-msvc", "foo-bar"] { match t.parse::<Triple>() { Ok(t) => println!("{t} {:?} {:?} {:?} {:?} {:?}", t.architecture, t.vendor, t.pointer_width(), t.endianness(), t.default_calling_convention()), Err(e) => println!("{e}") } } }
