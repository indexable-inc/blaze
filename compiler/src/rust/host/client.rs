#![feature(proc_macro_internals, proc_macro_diagnostic)]
#![allow(internal_features)]
extern crate proc_macro;
use proc_macro::{TokenStream, bridge::client::Client};

fn rebuild(input: TokenStream) -> TokenStream {
    let site = proc_macro::Span::call_site();
    site.warning("fixture").note("detail").emit();
    let ident = proc_macro::Ident::new("generated", site);
    let value = proc_macro::Literal::u32_suffixed(42);
    input.into_iter().chain([ident.into(), value.into()]).collect()
}
fn generate(_: TokenStream) -> TokenStream {
    let manifest = std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap())
        .join("Cargo.toml");
    assert!(std::fs::read_to_string(manifest).unwrap().contains("caller"));
    let site = proc_macro::Span::call_site();
    let mut tokens = TokenStream::new();
    for name in ["pub", "struct", "Generated"] {
        tokens.extend([proc_macro::TokenTree::Ident(proc_macro::Ident::new(name, site))]);
    }
    tokens.extend([proc_macro::TokenTree::Punct(proc_macro::Punct::new(
        ';',
        proc_macro::Spacing::Alone,
    ))]);
    tokens
}
extern "C" {
    fn exercise(single: Client, pair: Client, generate: Client) -> i32;
}

#[no_mangle]
pub extern "C" fn blaze_entry() -> i32 {
    // Both callbacks are static repr(C) values from the pinned bridge.
    unsafe {
        exercise(
            Client::expand1(rebuild),
            Client::expand2(|attr, item| {
                assert!(attr.is_empty());
                rebuild(item)
            }),
            Client::expand1(generate),
        )
    }
}
