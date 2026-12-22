//! ident_case = "=1.0.1"
use ident_case::RenameRule::*;
fn main() { for r in [None, LowerCase, PascalCase, CamelCase, SnakeCase, ScreamingSnakeCase, KebabCase] { println!("{} {}", r.apply_to_variant("HelloBigWorld"), r.apply_to_field("hello_big_world")); } println!("{:?} {:?}", "camelCase".parse::<ident_case::RenameRule>(), "x".parse::<ident_case::RenameRule>().is_err()); }
