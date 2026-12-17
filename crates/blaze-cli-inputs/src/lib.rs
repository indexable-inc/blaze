//! Data includes, signature identities and unit graph payloads shared by Blaze CLI tasks.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod data_include;
pub mod graph_payload;
pub mod signature;
