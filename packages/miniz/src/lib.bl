//! Adopted from miniz_oxide 0.9.1 (https://crates.io/crates/miniz_oxide/0.9.1), MIT, LICENSE.
//! Only the whole-buffer paths used by blaze-deflate's tests and benchmark.

#![no_std]
extern crate alloc;

mod adler;
pub mod deflate;
pub mod inflate;
mod shared;

use shared::MZ_DEFAULT_WINDOW_BITS;

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum DataFormat {
    Zlib,
    ZLibIgnoreChecksum,
    Raw,
}

impl DataFormat {
    fn to_window_bits(self) -> i32 {
        match self {
            Self::Zlib | Self::ZLibIgnoreChecksum => MZ_DEFAULT_WINDOW_BITS,
            Self::Raw => -MZ_DEFAULT_WINDOW_BITS,
        }
    }
}
