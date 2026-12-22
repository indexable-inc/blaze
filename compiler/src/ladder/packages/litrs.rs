//! litrs = "=1.1.0"
use litrs::Literal;
fn main() { for s in ["12_3u8", "0xFFi32", "1.5e-3f32", "'\\n'", "b'x'", "\"a\\u{e9}\\\n  b\"", "r#\"q\"\"#", "b\"\\xff\"", "true", "0b12", "'ab'", "\"x", "1x", "999999999999999999999999999999999999999999"] { println!("{:?}", Literal::parse(s).map(|l| format!("{l} {l:?}")).map_err(|e| e.to_string())); } if let Literal::Integer(i) = Literal::parse("0o17_7").unwrap() { println!("{:?} {:?} {}", i.value::<u8>(), i.base(), i.raw_main_part()); } if let Literal::String(s) = Literal::parse("\"\\t\\x41\"").unwrap() { println!("{:?}", s.value()); } }
