// The macro crate of the confined tests. verify.sh compiles it without its attributes, which
// stand alone on their lines, as macros.zig does through the older compiler. The tests number
// `same` and `opens` as 0 and 1.
extern crate proc_macro;
use proc_macro::{Ident, Span, TokenStream, TokenTree};

#[proc_macro]
pub fn same(input: TokenStream) -> TokenStream { input }

/// Whether anything outside the grant can be read, or the library's path is known.
#[proc_macro]
pub fn opens(_: TokenStream) -> TokenStream {
    let open = std::fs::read_dir("..").is_ok() || std::fs::read("/etc/hosts").is_ok() || std::env::var_os("BLAZE_MACRO_HOST").is_some();
    TokenTree::Ident(Ident::new(if open { "true" } else { "false" }, Span::call_site())).into()
}

fn unit(name: &str) -> TokenStream {
    let word = |s| TokenTree::Ident(Ident::new(s, Span::call_site()));
    [word("pub"), word("struct"), word(name), TokenTree::Punct(proc_macro::Punct::new(';', proc_macro::Spacing::Alone))].into_iter().collect()
}

/// `struct NAMEShown;`
#[proc_macro_derive(Show, attributes(show))]
pub fn show(input: TokenStream) -> TokenStream {
    let mut words = input.into_iter().filter_map(|t| if let TokenTree::Ident(i) = t { Some(i.to_string()) } else { None });
    words.find(|w| w == "struct").expect("only structs");
    unit(&format!("{}Shown", words.next().unwrap()))
}

/// Asks where its input stands.
#[proc_macro]
pub fn placed(input: TokenStream) -> TokenStream {
    let span = input.into_iter().next().unwrap().span();
    unit(&format!("Line{}Column{}", span.line(), span.column()))
}

/// Joins the first and the last token, in either order.
#[proc_macro]
pub fn joined(input: TokenStream) -> TokenStream {
    let spans: Vec<_> = input.into_iter().map(|t| t.span()).collect();
    let (first, last) = (spans[0], spans[spans.len() - 1]);
    let all = first.join(last).unwrap();
    assert_eq!(all.byte_range(), last.join(first).unwrap().byte_range());
    unit(&format!("Line{}Column{}To{}", all.line(), all.column(), all.column() + all.byte_range().len()))
}

/// Reads a file of the package that calls it.
#[proc_macro]
pub fn reads(_: TokenStream) -> TokenStream {
    let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    unit(std::fs::read_to_string(format!("{dir}/notes")).expect("no notes").trim())
}

#[proc_macro]
pub fn crash(_: TokenStream) -> TokenStream { std::process::abort() }

/// Adds `struct ARGS;` after the item, or nothing without arguments.
#[proc_macro_attribute]
pub fn beside(args: TokenStream, item: TokenStream) -> TokenStream {
    if args.is_empty() { return item; }
    item.into_iter().chain(unit(&args.to_string())).collect()
}
