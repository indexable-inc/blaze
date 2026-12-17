//! Engine record codecs, borrowed views and body coverage shared by Blaze CLI drivers.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod covered;
pub mod engine_listing_record;
pub mod engine_member_rows;
pub mod engine_members_record;
pub mod expansion_texts;
pub mod sections;
pub mod unit;
