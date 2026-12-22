//! toml_writer = "=1.2.0"
use toml_writer::{TomlWrite, TomlStringBuilder, TomlKeyBuilder};
fn main() { let mut s = String::new(); for v in ["plain", "it's", "a\nb", "q\"uote", "\u{1}", ""] { s.value(v).unwrap(); s.newline().unwrap(); s.key(v).unwrap(); s.newline().unwrap(); println!("{:?} {:?}", TomlStringBuilder::new(v).as_literal().is_some(), TomlKeyBuilder::new(v).as_unquoted().is_some()); } for f in [1.0, 0.1, f64::NAN, -1e100] { s.value(f).unwrap(); s.space().unwrap(); } s.value(-5i64).unwrap(); s.value(true).unwrap(); println!("{s}"); }
