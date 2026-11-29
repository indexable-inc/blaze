//! LEB128, re-exported from [`blaze_format_core::leb`].

#![forbid(unsafe_code)]

pub use blaze_format_core::leb::{
    LebError, MAX_LEN, PADDED, len_i64, len_u64, padded_i32, padded_u32, put_i64, put_padded_i64,
    put_padded_u64, put_u64, read_i32, read_i64, read_u32, read_u64, skip, write_i64_in,
    write_u64_in,
};
/// DEPRECATED (the `std` feature): appends to a vector on the global heap; [`write_u64_in`] and
/// [`write_i64_in`] replace them.
#[cfg(feature = "std")]
pub use blaze_format_core::leb::{write_i64, write_u64};

#[cfg(test)]
mod tests;
