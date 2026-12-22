#![feature(proc_macro_internals)]
#![allow(internal_features)]
extern crate proc_macro;
use proc_macro::{TokenStream, bridge::client::Client};

fn rebuild(input: TokenStream) -> TokenStream {
    input.into_iter().collect()
}
extern "C" {
    fn exercise(single: Client, pair: Client) -> i32;
}

#[no_mangle]
pub extern "C" fn blaze_entry() -> i32 {
    // Both callbacks are static repr(C) values from the pinned bridge.
    unsafe { exercise(Client::expand1(rebuild), Client::expand2(|attr, item| {
        assert!(attr.is_empty());
        rebuild(item)
    })) }
}
