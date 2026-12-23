//! refused: `main` cannot take a `blaze_runtime::Io`
// D104: a `main` names each capability it uses; a whole world (`Io`) is no `Grant`, refused at
// that parameter, and `Grant`'s note names what to write instead.
#![feature(macro_attr)]

use blaze_runtime::{Cx, Io, entry::Error};

#[blaze_runtime::main]
pub fn main(cx: &Cx, io: Io) -> Result<(), Error> {
    io.need_out()?.line(cx, "Hello, world!")?;
    Ok(())
}
