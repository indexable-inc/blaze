//! Sans-IO front-end services shared by the CLI and embedders.
//! [`edition::CallerEdition`] selects call policy. [`edition::CalleeEdition`]
//! resolves the defining unit's guarantees from its [`world_hooks::FrontFunction`].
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
