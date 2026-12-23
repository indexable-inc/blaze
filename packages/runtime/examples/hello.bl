//! A program in the capability style under plain rustc: `main` takes its world, and
//! `#[blaze_runtime::main]` makes the process's `main` that hands it over (blaze_runtime::entry).

#![feature(macro_attr)]
#![forbid(unsafe_code)]

use blaze_runtime::{Cx, entry::Error, out::Out};

#[blaze_runtime::main]
fn main(cx: &Cx, out: Out) -> Result<(), Error> {
    out.line(cx, "hello from runtime")?;
    Ok(())
}
