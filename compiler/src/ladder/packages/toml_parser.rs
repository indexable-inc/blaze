//! toml_parser = "=1.1.7"
use toml_parser::{Source, lexer::TokenKind};
fn main() { let t = "a.b = [1, \"x\\n\"] # c\n[t]\nk='v'\n"; let s = Source::new(t); let v = s.lex().into_vec(); for x in &v { println!("{:?} {:?}", x.kind(), s.get(x).map(|r| r.as_str())); } println!("{}", v.iter().filter(|x| x.kind() == TokenKind::Newline).count()); }
