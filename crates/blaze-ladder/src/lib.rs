//! The `blaze run` walking skeleton (crates/blaze-cli/tests/ladder/README.md): a program's
//! source files to code running in this process, through the new layer's pieces in one
//! straight line. Each stage is the shape the request machine will ask for as a task; the
//! README lists where this crate shortcuts the design, and the list shrinks.
//!
//! | module | what | stands in for |
//! |---|---|---|
//! | [`front`] | the words the seam ([`seam`]) and the front end ([`front2`]) share: function kinds, lang fns, literal values, repr parts | none: its home |
//! | [`front2`] | files to the checked program over blaze-scope's names, behind the seam | the item layer's `World` over its records |
//! | [`refusal`] | the program's files and a refusal as a finding, shared with blaze-cli's findings path | none: its home |
//! | [`place`] | every body behind its launcher slot in this process, outside symbols by `dlsym`, the entry called | blaze-run's `Parent` launching a child with lazy stubs |
//! | `run` | the straight line: check, build, emit, place, call | the request machine's tasks |

#![feature(allocator_api, thread_local)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

pub use blaze_build::compiled_world;

pub mod argv;
pub mod body_ids;
mod callee_shown;
mod class_chain;
mod clone_shim;
pub mod code_records;
pub mod crates;
pub mod declared_names;
pub mod direct_comptime;
mod emit_class;
mod fn_item_resolve;
mod fn_shim;
pub mod front2;
pub mod front_words;
pub(crate) mod guarded;
pub use guarded::{Covariant, format_covariant};
pub mod hot_meta;
pub mod library_set;
pub mod native_links;
mod natives;
pub mod panic_strategy;
pub mod personality;
pub mod place;
pub mod program_texts;
pub mod refusal;
pub mod resolve;
pub mod run;
pub mod scope;
pub mod seam;
pub mod stub;
pub mod symbols;
pub mod tls_index;
pub mod toolchain_image;
pub mod trap;

#[cfg(test)]
#[path = "../tests/proc_macro_fixture/mod.rs"]
mod proc_macro_fixture;

#[cfg(test)]
mod tests;

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}
