//! ELF64 and Mach-O relocatable objects read into a shared model by [`object::read`].

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

use blaze_ar as ar;

pub mod elf;
pub mod macho;
pub mod object;
