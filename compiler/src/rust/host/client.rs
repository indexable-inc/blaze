#![feature(
    proc_macro_internals,
    proc_macro_diagnostic,
    proc_macro_tracked_path,
    proc_macro_tracked_env
)]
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
fn generate(input: TokenStream) -> TokenStream {
    assert!(matches!(input.to_string().as_str(), "pub struct Owner ;" | "r#type :: path ([1u8])"));
    for spelling in ["42u32", "0xf0_u8", "1.2e-4f64", "r#\"raw\"#", "b'a'"] {
        assert_eq!(spelling.parse::<proc_macro::Literal>().unwrap().to_string(), spelling);
    }
    assert!("42 + 3".parse::<proc_macro::Literal>().is_err());
    assert!("([)]".parse::<TokenStream>().is_err());
    let parsed = "fn r#type<'a>() { /* nested */ foo::bar(42u32) }".parse::<TokenStream>().unwrap();
    assert_eq!(parsed.to_string(), "fn r#type < 'a > () { foo :: bar (42u32) }");
    let manifest =
        std::path::PathBuf::from(proc_macro::tracked::env_var("CARGO_MANIFEST_DIR").unwrap())
            .join("Cargo.toml");
    proc_macro::tracked::path(&manifest);
    assert!(std::fs::read_to_string(manifest).unwrap().contains("caller"));
    let site = proc_macro::Span::call_site();
    site.warning("generated").note("caller").emit();
    let mut tokens = TokenStream::new();
    for name in ["pub", "struct", "Generated"] {
        tokens.extend([proc_macro::TokenTree::Ident(proc_macro::Ident::new(name, site))]);
    }
    tokens.extend([proc_macro::TokenTree::Punct(proc_macro::Punct::new(
        ';',
        proc_macro::Spacing::Alone,
    ))]);
    for name in ["fn", "nested"] {
        tokens.extend([proc_macro::TokenTree::Ident(proc_macro::Ident::new(name, site))]);
    }
    let empty = proc_macro::Group::new(proc_macro::Delimiter::Parenthesis, TokenStream::new());
    tokens.extend([proc_macro::TokenTree::Group(empty.clone())]);
    let inner = TokenStream::from(proc_macro::TokenTree::Group(empty));
    let body = proc_macro::Group::new(proc_macro::Delimiter::Brace, inner);
    tokens.extend([proc_macro::TokenTree::Group(body)]);
    tokens
}
extern "C" {
    fn exercise(
        single: Client,
        pair: Client,
        generate: Client,
        pair_generate: Client,
        data: *const u8,
        len: usize,
    ) -> i32;
}

#[no_mangle]
pub extern "C" fn blaze_entry() -> i32 {
    let packet = std::fs::read(
        std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap()).join("requests"),
    )
    .unwrap();
    // Client values are repr(C) and packet lives throughout this synchronous call.
    unsafe {
        exercise(
            Client::expand1(rebuild),
            Client::expand2(|attr, item| {
                assert!(attr.is_empty());
                rebuild(item)
            }),
            Client::expand1(generate),
            Client::expand2(|attr, item| {
                assert_eq!(attr.to_string(), "mode = 42u32");
                generate(item)
            }),
            packet.as_ptr(),
            packet.len(),
        )
    }
}
