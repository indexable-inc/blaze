//! quote = { version = "=1.0.47", default-features = false }
//! proc-macro2 = { version = "=1.0.107", default-features = false }
use proc_macro2::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};
use quote::{ToTokens, format_ident, quote};
struct Pair(u8, &'static str);
impl ToTokens for Pair { fn to_tokens(&self, t: &mut TokenStream) { let (a, b) = (self.0, self.1); t.extend(quote!((#a, #b))) } }
fn main() {
    let names = ["a", "b", "c"].map(|n| format_ident!("get_{}", n)); let types = [quote!(u8), quote!(Vec<T>), quote!(&'static str)];
    println!("{}", quote! { impl<T> S<T> { #(pub fn #names(&self) -> #types { self.#names.clone() })* } });
    println!("{}", quote!(#(#types),* ; #(#names =>)*)); let none: Option<u8> = None; let some = Some(Pair(3, "x\"y")); println!("{} | {}", quote!([#none]), quote!([#some]));
    println!("{}", quote!(1.5f32 'a' b"x" r#"raw"# x..=y a::<b>() !x && y |= z));
    let t: TokenStream = "fn r#type(x: &'a u8) -> f64 { x += 1.0e3; /* gone */ \"\\u{41}\" } // end".parse().unwrap(); println!("{t}");
    fn count(t: TokenStream, n: &mut [usize; 4]) { for x in t { match x { TokenTree::Group(g) => { n[0] += 1; count(g.stream(), n) } TokenTree::Ident(_) => n[1] += 1, TokenTree::Punct(p) => n[2] += 1 + (p.spacing() == Spacing::Joint) as usize * 100, TokenTree::Literal(_) => n[3] += 1 } } }
    let mut n = [0; 4]; count(t, &mut n); println!("{n:?}");
    let mut made = TokenStream::new(); made.extend([TokenTree::from(Ident::new("x", Span::call_site())), Punct::new('+', Spacing::Joint).into(), Punct::new('=', Spacing::Alone).into(), Literal::f64_unsuffixed(2.0).into(), Group::new(Delimiter::Bracket, quote!(a, b)).into()]); println!("{made}");
    println!("{} {} {} {}", Literal::string("a\n\"\u{1}é"), Literal::byte_string(b"\0\xff'\""), Literal::character('\''), Literal::i128_suffixed(-5)); for s in ["(", "a)", "'ab", "\"", "1x", "é = 'é'", "#!"] { println!("{s:?} {:?}", s.parse::<TokenStream>().map(|t| t.to_string()).map_err(|e| e.to_string())); }
    println!("{}", names[0] == "get_a" && names[0] < names[1]);
}
