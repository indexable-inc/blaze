//! Explicit newtypes, affine offsets and lengths, and selective delegation.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

pub use blaze_kit::newtype;
pub use blaze_kit::newtype::{
    Alignment, ByteLen, ByteOffset, ByteSpan, Port, TextLen, TextOffset, TextSpan,
};
