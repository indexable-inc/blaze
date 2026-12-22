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
extern "C" {
    fn exercise(single: Client, pair: Client) -> i32;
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
        )
    }
}
