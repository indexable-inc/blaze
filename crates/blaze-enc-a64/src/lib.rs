//! AArch64 instruction words and standalone kernel encoders.

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

pub mod aarch64_spectre;
pub mod enc;
pub mod enc_probe;
pub mod enc_tls;
pub mod sme2;

#[cfg(test)]
mod enc_tests;
#[cfg(test)]
mod enc_tls_tests;
