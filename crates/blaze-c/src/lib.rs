//! C in blaze, step 1 (docs/plan/design/c.md, decision D174): everything of a header import
//! that needs no C compiler.
//!
//! `blaze::c::import! { mod rocksdb; header "rocksdb/c.h"; include "vendor/rocksdb/include"; }`
//! is a built-in macro whose expansion is ordinary Rust declarations. This crate is that macro's
//! whole core, sans-IO:
//!
//! | module | what |
//! |---|---|
//! | [`grammar`] | the macro's arguments, parsed into a typed, normalized [`Request`] |
//! | [`model`] | what a header gives a Rust program, as columns ([`DeclsBuilder`]): types by the target's sizes, records with the front end's layout, enums, typedefs, functions, variables, constant macros, and a typed "not expressed" row for every construct left out |
//! | [`canon`] | the record: the model in its one canonical order, so two front ends that agree write equal bytes |
//! | [`view`] | the record read in place ([`DeclsView`]), checked once |
//! | [`place`] | where a header is read from: a root and a checked relative path, never a path of the machine |
//! | [`key`] | the request key (from text, before the work), the read list and the import key |
//! | [`front`] | the seam: [`CFrontEnd`], a machine that asks for file texts by effect and yields declarations |
//! | `front::aro` (feature `aro`) | C preprocessing and parsing into a syntax tree |
//! | [`import`] | the import machine over a front end, and [`import::import`], what the expansion side calls |
//! | [`render`] | a record to Rust text, with each declaration it could not render as a [`Finding`] |
//! | [`differ`] | the first difference between two records of one request, for the differential test |
//!
//! C++ (decision D176) extends this model and record and does not fork it: a declaration has a
//! namespace, a function row is one member of an overload set with its own linker symbol, a
//! record has methods, bases and a relocation fact, a type can be a reference, a function can
//! throw. C fills none of them; the rendering refuses each by a typed finding (`Cpp*` causes)
//! until C++'s steps are built.
//!
//! The crate opens no file, reads no clock and names no global allocator: a front end asks for a
//! file's text through [`front::FrontEffect::Read`], the import machine passes the ask on as an
//! [`import::ImportEffect::Read`], and the thin driver (the expansion's recorder, a test's map)
//! answers it.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate alloc;

use blaze_format_core::{WriteBuffer, WriterIn};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::Vec;

pub mod canon;
pub mod differ;
pub mod finding;
pub mod front;
pub mod grammar;
pub mod import;
pub mod key;
pub mod model;
pub mod place;
pub mod render;
pub mod view;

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

pub use canon::{CanonPlant, decls_schema, encode};
pub use differ::{Column, Difference, DifferPlant, Part, first_difference};
pub use finding::Finding;
pub use front::{
    CFrontEnd, FileNo, FrontEffect, FrontError, FrontFault, FrontInput, FrontState, ModelInclude, Search, SearchList,
    abi_row,
};
#[cfg(any(test, feature = "model-front-end"))]
pub use front::ModelFrontEnd;
pub use grammar::{
    Arg, C_SCALARS, Define, DefineValue, Expected, GrammarError, GrammarFault, MOST_POINTERS, MacroFn, MacroParam, MacroType,
    Pattern, Request, Tok, TokKind, parse,
};
pub use import::{
    Expansion, Files, Import, ImportEffect, ImportError, ImportEvent, ImportOpts, ImportState, Imported, import,
};
pub use key::{
    CAbi, CDataModel, CDialect, CSafetyMode, CTarget, Endian, ImportKey, KeyInputs, Read, ReadList, ReadsError, ReadsOpenError, ReadsView,
    RenderKey, RequestKey, Scalar, UnitKey, reads_schema,
};
pub use model::{
    Bitfield, CType, Conv, DeclKind, DeclsBuilder, DeclsOpts, EnumConst, EnumId, Field, FloatKind, FnAttrs, Function,
    HeaderId, IntKind, Linkage, MacroValue, MethodKind, ModelError, Name, NsId, Origin, Quals, RecordBody, RecordId,
    RecordKind, Relocation, TypeId, TypedefId, Unexpressed, ValueCategory, VarAttrs, VarId, VarInit, Variable,
};
pub use place::{Dir, Place, PlaceError, RelPath, Root, path_digest};
pub use render::{MacroFnFault, RenderError, Rendered, render};
pub use view::{DeclsView, Table, ViewError};

/// "None" in every `u32` reference column of the model and the record: no name, no owner, no
/// unit, the global namespace.
pub const NONE: u32 = u32::MAX;

/// `value` as an index.
pub(crate) fn at(value: u32) -> usize {
    blaze_own::LenIdx::to_usize(value)
}

/// `value` as a `u32` count or index, refused past `u32::MAX - 1` (the last value is [`NONE`]).
pub(crate) fn narrow(value: usize) -> Option<u32> {
    u32::try_from(value).ok().filter(|&v| v < NONE)
}

/// Keep scratch live across fallible steps and release it on every exit.
fn scoped<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
) -> LinearGuard<T, impl FnOnce(T)> using alloc: Alloc<'a> {
    LinearGuard::new(value, move |value| value.drop_with(alloc))
}

/// Compact adjacent equal keys in a sorted column of copyable rows.
fn dedup<T: Copy, K: Eq>(rows: &mut Vec<T>, key: impl Fn(T) -> K) {
    let mut last = None;
    rows.retain_mut(|row| {
        let current = key(*row);
        let keep = last.as_ref() != Some(&current);
        last = Some(current);
        keep
    });
}

/// A declaration or read-list record. The format writer grows this buffer directly,
/// so returning the completed record never copies its bytes.
pub struct RecordBytes<'a> {
    bytes: Vec<u8>,
    alloc: Alloc<'a>,
}

impl RecordBytes<'_> {
    pub fn as_slice(&self) -> &[u8] {
        self.bytes.as_slice()
    }
}

impl Drop for RecordBytes<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.bytes.clear_and_free() }
    }
}

/// The writer's trait methods have no capability parameter.
pub struct RecordIn<'a>(Alloc<'a>);

impl<'a> WriterIn for RecordIn<'a> {
    type Buffer = RecordBytes<'a>;

    fn buffer(self, capacity: usize) -> RecordBytes<'a> {
        with alloc = self.0 {
            RecordBytes { bytes: Vec::with_capacity(capacity), alloc: self.0 }
        }
    }
}

impl<'a> WriteBuffer for RecordBytes<'a> {
    type In = RecordIn<'a>;

    fn len(&self) -> usize {
        self.bytes.len()
    }

    fn clear(&mut self) {
        self.bytes.clear();
    }

    fn reserve(&mut self, additional: usize) {
        with alloc = self.alloc { self.bytes.reserve(additional) }
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        with alloc = self.alloc { self.bytes.extend_from_slice(bytes) }
    }

    fn resize(&mut self, len: usize, fill: u8) {
        with alloc = self.alloc { self.bytes.resize(len, fill) }
    }

    fn as_mut_slice(&mut self) -> &mut [u8] {
        self.bytes.as_mut_slice()
    }
}
