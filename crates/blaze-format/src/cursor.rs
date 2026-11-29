//! The checked little-endian byte cursor, re-exported from [`blaze_format_core::cursor`].

#![forbid(unsafe_code)]

pub use blaze_format_core::cursor::{Error, Put, Reader, Wanted};

#[cfg(test)]
use crate::leb::{self, LebError};
#[cfg(test)]
mod tests;
