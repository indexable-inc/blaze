//! Profile collection, specialization and persistence shared by Blaze CLI drivers.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod bundle_hot;
pub mod key;
pub mod sketch;
pub mod guard;
pub mod store;
