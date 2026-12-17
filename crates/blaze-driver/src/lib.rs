//! Sans-IO front-end services shared by the CLI and embedders.
//! Start with [`edition::UnitDriverConfig`] for the calling unit. Borrow
//! [`world_hooks::FrontFunction`] from the defining unit's lowered head.
#![no_std]
#![feature(register_tool)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

pub mod diag_witness;
pub mod edition;
pub mod plan_cfg;
pub mod single_file;
pub mod world_hooks;
