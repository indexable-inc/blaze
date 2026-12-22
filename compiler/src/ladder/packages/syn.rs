//! syn = { version = "=3.0.10", default-features = false, features = ["full", "parsing", "printing", "clone-impls", "visit"] }
//! quote = { version = "=1.0.47", default-features = false }
//! proc-macro2 = { version = "=1.0.107", default-features = false }
use quote::ToTokens;
use syn::{BinOp, Expr, File, Item, visit::{self, Visit}};
#[derive(Default)]
struct Seen { calls: Vec<String>, literals: usize, depth: usize, deepest: usize }
impl<'a> Visit<'a> for Seen {
    fn visit_expr(&mut self, e: &'a Expr) { self.depth += 1; self.deepest = self.deepest.max(self.depth); visit::visit_expr(self, e); self.depth -= 1; }
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) { self.calls.push(e.func.to_token_stream().to_string()); visit::visit_expr_call(self, e); }
    fn visit_lit(&mut self, _: &'a syn::Lit) { self.literals += 1; }
}
fn value(e: &Expr) -> i64 {
    match e {
        Expr::Binary(b) => { let (x, y) = (value(&b.left), value(&b.right)); match b.op { BinOp::Add(_) => x + y, BinOp::Sub(_) => x - y, BinOp::Mul(_) => x * y, BinOp::Shl(_) => x << y, _ => -1 } }
        Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(n), .. }) => n.base10_parse().unwrap(),
        Expr::Paren(p) => value(&p.expr),
        Expr::Unary(u) => -value(&u.expr),
        _ => -1000,
    }
}
fn main() {
    let text = "#[derive(Clone)] pub struct A<'a, T: Copy + 'a = u8, const N: usize = 3>(&'a [T; N], pub(crate) Vec<Option<T>>) where T: Send;
        impl<T> Tr for A<'_, T> { const X: u8 = b'x'; type Y = dyn Fn(u8) -> u8; fn f(&self, (a, b): (u8, u8)) -> impl Iterator<Item = u8> + '_ { let x = if a > 1 { g(h(1), 2.5) } else { return b\"x\" }; match x { Some(y @ 1..=3) if y != 2 => y, _ => loop { break 'a' } } } }
        enum E { A = 1, B { x: u8 }, C(u8) } mod m { use super::{a as b, c::*}; }";
    let file: File = syn::parse_str(text).unwrap();
    for i in &file.items {
        match i { Item::Struct(s) => println!("struct {} {} {}", s.ident, s.generics.params.len(), s.fields.len()), Item::Enum(e) => println!("enum {:?}", e.variants.iter().map(|v| (v.ident.to_string(), v.fields.len())).collect::<Vec<_>>()), Item::Impl(x) => println!("impl {}", x.items.len()), Item::Mod(m) => println!("mod {}", m.ident), _ => println!("other") }
    }
    println!("{}", file.to_token_stream());
    let mut s = Seen::default(); s.visit_file(&file); println!("{:?} {} {}", s.calls, s.literals, s.deepest);
    for e in ["1 + 2 * 3 - 4", "(1 + 2) * -3 << 2", "0x_ff + 1_000u16"] { println!("{}", value(&syn::parse_str(e).unwrap())); }
    for bad in ["1 +", "a b", "let x", "fn", "\"open", "a < b < c"] { println!("{:?}", syn::parse_str::<Expr>(bad).map(|e| e.to_token_stream().to_string()).map_err(|e| e.to_string())); }
    println!("{} {}", syn::parse_str::<syn::Type>("for<'a> fn(&'a u8, ..) -> !").unwrap().to_token_stream(), syn::parse_str::<syn::Path>("::a::b<C, 'd>::e").is_ok());
}
