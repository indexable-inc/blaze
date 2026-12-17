//! blaze v2's data format (docs/plan/design/bottom.md section 13): **the bytes in memory are the
//! bytes on disk**. This crate is the part that defines and reads records, the checked
//! little-endian [`cursor`] and the [`leb`] codec. Their writers and [`derive_record`] encoders
//! append to `blaze_own::cap::Vec<u8>`. Use the same allocator for growth and teardown.
//!
//! A long-lived structure (a query's result, a pack of the store, the daemon's image) is a
//! tree of [`Record`]s in one byte buffer: no pointer, no `Arc`, aligned, little-endian, and
//! position-independent, each reference a [`Rel`] or a [`Slice`] counted from where it sits.
//! So a buffer is mmapped and read in place, and is the same bytes wherever it is mapped.
//!
//! A buffer starts with a [`Header`] naming its [`SchemaHash`]: a reader of another schema
//! refuses it by name ([`FormatError::Schema`]) and the daemon rebuilds what it held from the
//! store's results. A [`Persist`] type is one a query can return: written once into a buffer
//! in an allocator its caller names, read in place as its `Persist::Ref`.
//!
//! A reference always points at bytes written before the record that holds it: a [`Writer`]
//! writes children first and the root last. [`Record::check`] refuses any other reference, so
//! checking a buffer always ends, and costs what the records reached from the root are. Keep
//! columns of plain values ([`Slice`]s of integers): following one checks only its bounds.
//!
//! Spans are never in a record that is hashed: they sit in a side table (blaze-format's
//! `Spans`), and a record names one by [`SpanRef`].
//!
//! # `core` only
//!
//! With no feature on, this crate is `#![no_std]` with no `extern crate alloc`, nothing here
//! names `Global`, and the expansion of [`record!`] names `::core` and this crate only, with no
//! `unsafe` (the [`declared`] module says why that is sound): a `#![no_std]` crate that forbids
//! `unsafe_code` declares, writes ([`Writer`]`<`[`Own`]`<A>>`, made by [`Writer::new`] with the
//! allocator named, into `blaze_own::Vec<u8, A>`), persists ([`Persist`], [`to_bytes`]) and
//! reads records. The `alloc` feature adds `alloc`'s `Vec<u8, A>` as a writer's buffer, still in
//! a named allocator, for the crates not yet moved off it, and the deprecated item on the
//! global heap that callers not yet ported use (`Aligned`).
//!
//! The core is sans-IO: it reaches no clock, environment or IO. `#![blaze::sans_io]` is on each
//! module, not the root, for the reason the root's comment gives; `declared.rs` and
//! `verified.rs`, which define the exported macros, carry it nowhere for the same reason.
//!
//! # Nightly features
//!
//! | feature | what for |
//! |---|---|
//! | `type_info` | reading a declared record's struct by reflection ([`declared`]) |
//! | `const_cmp`, `const_trait_impl` | comparing two `TypeId`s in a constant |
//! | `allocator_api` | the optional `Global` and allocator-parameterized `alloc::vec::Vec` writer |
#![no_std]
#![cfg_attr(feature = "alloc", feature(allocator_api))]
#![feature(type_info, const_cmp, const_trait_impl)]
#![feature(thread_local, cfg_target_thread_local)]
// `register_tool` for `#[blaze::args]` (writer.rs) and each module's `#![blaze::sans_io]`.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// No `#![blaze::trust(unsafe, ..)]` and no `#![blaze::sans_io]` here, though the crate holds
// `unsafe` (`raw.rs`, the impls of `Record` here and in `declared.rs`) and is a sans-IO core:
// rustc treats a crate whose root carries a tool inner attribute as macro-expanded, and then
// refuses `$crate::__record_fields!`, the recursion `record!` builds its field list with
// (`macro_expanded_macro_exports_accessed_by_absolute_paths`, rust-lang/rust#52234). The lint
// that asks for the first, `blaze::workspace_unsafe`, is allow; the second is on each module that
// defines no exported macro (as blaze-sim does).
#![deny(blaze::sans_io_core)]

// Only `alloc`'s `Vec<u8, A>` as a writer's buffer and the deprecated global-heap `Aligned`.
#[cfg(feature = "alloc")]
extern crate alloc;
// Tests use std's collections and printing; the crate itself never sees `std`.
#[cfg(test)]
extern crate std;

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
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

pub mod cursor;
pub mod declared;
pub mod derive_record;
pub mod leb;
mod offset;
mod placed;
mod planted;
mod raw;
pub mod rows;
mod schema;
mod verified;
mod writer;
#[cfg(test)]
mod test_writer;
#[cfg(test)]
mod verified_tests;
#[cfg(test)]
mod writer_tests;

use crate::declared::Reflected;
use crate::derive_record::usize_to_u64 as wire_size;
use core::{
    fmt,
    marker::PhantomData,
    mem::{align_of, size_of},
};

use blaze_ids::{ContentId, Fingerprint};
use blaze_own::AllocFailure;

pub use crate::offset::{Offset, Unfit};
pub use crate::placed::Placed;
pub use crate::verified::{Items, Text, Verified};
pub use crate::schema::{
    FIELD_ID_DOMAIN, FN_SIG_DOMAIN, Part, SCHEMA_DOMAIN, schema, schema_hash_of, schema_of,
    schema_tag_of,
};
pub use crate::writer::{
    AlignedIn, Own, Persist, WRITER_CAPACITY, WriteBuffer, Writer, WriterIn, WriterOpts,
    read_verified, to_bytes,
};
// Deprecated, on the global heap: for the callers not yet ported (writer.rs says which).
#[cfg(feature = "alloc")]
pub use crate::writer::Aligned;

#[cfg(target_endian = "big")]
compile_error!("blaze's format is little-endian, as every target blaze runs on is");

/// The hash of a record type's layout: its fields' names, types, offsets and the schema hashes
/// of the records it holds. A change to any of them is a new schema.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(transparent)]
pub struct SchemaHash(pub ContentId);

/// A type whose value is its bytes.
///
/// # Safety
///
/// The implementor is `#[repr(C)]` (or a primitive) with no padding, no pointer, reference,
/// `Box` or `Arc` in it, and every bit pattern [`Record::check`] or [`Record::check_shallow`]
/// accepts is a valid value, as is every one when [`Record::SHALLOW_PLAIN`] holds: [`open`] and
/// [`Rel::get`] hand out `&Self` over bytes they have only checked with them. A struct is made
/// a record in safe code by [`record!`] ([`declared::Declared`]), whose one impl of this trait
/// checks the declaration against the struct.
pub unsafe trait Record: Copy + 'static {
    const SCHEMA: SchemaHash;
    /// Every `size_of::<Self>()` bytes are a valid value and hold no reference: `check`
    /// accepts anything at the right size and alignment, so a [`Slice`] of them is checked by
    /// its bounds alone, in O(1), however long it is.
    const PLAIN: bool = false;
    /// Every `size_of::<Self>()` bytes are a valid value once the [`Rel`]s and [`Slice`]s in it
    /// count as any bits (each is checked where it is followed): a view of one checks only
    /// where it is, so [`Slice::get`] of them is O(1), as for a [`Record::PLAIN`] one. `PLAIN`
    /// implies it; a record with a `bool` or an enum in its own bytes has it false.
    const SHALLOW_PLAIN: bool = Self::PLAIN;
    /// Whether this record and every by-value field or element inside it passes compile-time
    /// structural verification (`true` for hand-implemented `unsafe impl Record`; the transitive
    /// [`declared::Verdict::Sound`] result for [`declared::Declared`] records).
    const SOUND: bool = true;
    /// What must hold before any `Self` is viewed or its bytes read, evaluated at compile time
    /// where this crate does either: for a [`declared::Declared`] record, that its declaration
    /// is its type's; nothing for a record implemented by hand, whose `unsafe impl` promises it.
    const VERIFIED: () = ();
    /// Whether `bytes`, as for [`Record::check`], are a valid value, the [`Rel`]s and [`Slice`]s
    /// in it taken as they are and not followed: what [`Rel::get`] and [`Slice::get`] check of
    /// what they reach, the buffer having been checked whole by [`open`]. `check` accepts no
    /// more than this, so it is a sound default.
    fn check_shallow(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        Self::check(bytes, buffer)
    }
    /// Whether a [`WordTable`] may be reachable from a value (`true` when it may, `false` only
    /// when it can't): [`Record::columns`] walks only what may hold one.
    const COLUMNS: bool = false;
    /// Whether `bytes`, `size_of::<Self>()` of them at an aligned address, are a valid value,
    /// the [`Rel`]s and [`Slice`]s in it within `buffer`.
    /// Only plain records can use this default. All others must validate their bytes.
    fn check(_bytes: &[u8], _buffer: &[u8]) -> Result<(), FormatError> {
        const { assert!(Self::PLAIN, "non-plain records must implement Record::check") };
        Ok(())
    }
    /// Pushes each [`WordTable`] reachable from the value at `bytes`, which [`Record::check`]
    /// accepted. What blaze-format's `tiers::BufferColumns` packs, codec by column.
    /// Repeated references emit repeated tables. Discard partial output on error.
    fn columns<O: WordTables + ?Sized>(
        _bytes: &[u8], _buffer: &[u8], _out: &mut O,
    ) -> Result<(), ColumnError> {
        Ok(())
    }
}

/// The items of a [`Slice`] as a table of `u32` words: `rows` rows of `stride` words from
/// byte `at` of the buffer, one row an item. Each word of a row is a column of its own, so a
/// slice of records is packed field by field (a struct split into columns, as Parquet and
/// BtrBlocks split one). Words are moved bit for bit, so the bytes come back the same.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct WordTable {
    pub at: usize,
    pub rows: usize,
    pub stride: usize,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<WordTable>() == 24);

/// Why a column walk could not emit all the tables it reached.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ColumnError {
    Format(FormatError),
    Alloc(AllocFailure),
}

blaze_own::enum_from!(ColumnError { Format(FormatError), Alloc(AllocFailure) });

impl fmt::Display for ColumnError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Format(error) => fmt::Display::fmt(error, f),
            Self::Alloc(error) => fmt::Display::fmt(error, f),
        }
    }
}

impl core::error::Error for ColumnError {}

/// A fallible sink for the tables found by [`Record::columns`].
pub trait WordTables {
    fn push_table(&mut self, table: WordTable) -> Result<(), ColumnError>;
}

impl<F: FnMut(WordTable) -> Result<(), ColumnError>> WordTables for F {
    fn push_table(&mut self, table: WordTable) -> Result<(), ColumnError> {
        self(table)
    }
}

/// The words in a `T` when a [`Slice`] of them is a [`WordTable`], 0 when it is not: a `T`
/// a whole number of `u32` words long and at least as aligned as one, so each item starts on
/// a word. Its fields' meaning doesn't matter, only their bytes.
pub const fn row_words<T: Record>() -> usize {
    match size_of::<T>() % 4 == 0 && align_of::<T>() >= 4 {
        true => size_of::<T>() / 4,
        false => 0,
    }
}

/// The bytes of `values`, records, in place: what [`Writer::push_slice`] writes of them, so a
/// reader that wants a column as bytes (to hash it, to hand it on) takes no copy.
pub fn bytes_of_slice<T: Record>(values: &[T]) -> &[u8] {
    raw::bytes_of(values)
}

/// [`Record::columns`] of the field of type `F` at `offset` in `record`, a checked record.
pub fn field_columns<F: Record, O: WordTables + ?Sized>(
    record: &[u8],
    offset: usize,
    buffer: &[u8],
    out: &mut O,
) -> Result<(), ColumnError> {
    if F::COLUMNS {
        F::columns(field_bytes::<F>(record, offset, buffer)?, buffer, out)?;
    }
    Ok(())
}

/// Checks the field of type `F` at `offset` in `record`, the bytes of a record in `buffer`:
/// what a [`Record::check`] calls for each of its fields.
pub fn check_field<F: Record>(
    record: &[u8],
    offset: usize,
    buffer: &[u8],
) -> Result<(), FormatError> {
    F::check(field_bytes::<F>(record, offset, buffer)?, buffer)
}

/// [`check_field`] by [`Record::check_shallow`]: what a [`Record::check_shallow`] calls for
/// each field that is not [`Record::SHALLOW_PLAIN`].
pub fn check_field_shallow<F: Record>(
    record: &[u8],
    offset: usize,
    buffer: &[u8],
) -> Result<(), FormatError> {
    let bytes = field_bytes::<F>(record, offset, buffer)?;
    match F::SHALLOW_PLAIN {
        true => Ok(()),
        false => F::check_shallow(bytes, buffer),
    }
}

/// The bytes of the field of type `F` at `offset` in `record`, inside it and aligned for `F`.
fn field_bytes<'a, F: Record>(
    record: &'a [u8],
    offset: usize,
    buffer: &[u8],
) -> Result<&'a [u8], FormatError> {
    let at = crate::raw::offset_in(record, buffer);
    let at = at.saturating_add(wire_size(offset));
    let bytes = record
        .get(offset..)
        .and_then(|tail| tail.get(..size_of::<F>()))
        .ok_or(FormatError::Invalid { at, what: "a field past the end of its record" })?;
    if bytes.as_ptr().addr() % align_of::<F>() != 0 {
        return Err(FormatError::OutOfBounds { at });
    }
    Ok(bytes)
}

/// Whether `bytes` are where a `T` can be read: its size, at its alignment.
fn fits<T>(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
    let at = crate::raw::offset_in(bytes, buffer);
    match bytes.len() == size_of::<T>() && bytes.as_ptr().addr() % align_of::<T>() == 0 {
        true => Ok(()),
        false => Err(FormatError::Invalid { at, what: "a record of the wrong size or alignment" }),
    }
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for u8 {
    const SCHEMA: SchemaHash = schema("u8");
    const PLAIN: bool = true;
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for u16 {
    const SCHEMA: SchemaHash = schema("u16");
    const PLAIN: bool = true;
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for u32 {
    const SCHEMA: SchemaHash = schema("u32");
    const PLAIN: bool = true;
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for u64 {
    const SCHEMA: SchemaHash = schema("u64");
    const PLAIN: bool = true;
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for u128 {
    const SCHEMA: SchemaHash = schema("u128");
    const PLAIN: bool = true;
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for i8 {
    const SCHEMA: SchemaHash = schema("i8");
    const PLAIN: bool = true;
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for i16 {
    const SCHEMA: SchemaHash = schema("i16");
    const PLAIN: bool = true;
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for i32 {
    const SCHEMA: SchemaHash = schema("i32");
    const PLAIN: bool = true;
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for i64 {
    const SCHEMA: SchemaHash = schema("i64");
    const PLAIN: bool = true;
}

// SAFETY: integer without padding, valid for every bit pattern.
unsafe impl Record for i128 {
    const SCHEMA: SchemaHash = schema("i128");
    const PLAIN: bool = true;
}

// SAFETY: transparent wrapper over initialized bytes, valid for every bit pattern.
unsafe impl Record for ContentId {
    const SCHEMA: SchemaHash = schema("ContentId");
    const PLAIN: bool = true;
}

// SAFETY: transparent wrapper over initialized bytes, valid for every bit pattern.
unsafe impl Record for Fingerprint {
    const SCHEMA: SchemaHash = schema("Fingerprint");
    const PLAIN: bool = true;
}

// SAFETY: transparent wrapper over initialized bytes, valid for every bit pattern.
unsafe impl Record for SchemaHash {
    const SCHEMA: SchemaHash = schema("SchemaHash");
    const PLAIN: bool = true;
}

// SAFETY: one byte, and `check` accepts only 0 and 1.
unsafe impl Record for bool {
    const SCHEMA: SchemaHash = schema("bool");
    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        fits::<bool>(bytes, buffer)?;
        match bytes {
            [0] | [1] => Ok(()),
            _ => Err(FormatError::Invalid {
                at: crate::raw::offset_in(bytes, buffer),
                what: "a bool that is neither 0 nor 1",
            }),
        }
    }
}

// SAFETY: an array has no padding between its elements, each checked as a `T`.
unsafe impl<T: Record, const N: usize> Record for [T; N] {
    const SCHEMA: SchemaHash =
        schema_of(&[Part::Str("array"), Part::U64(wire_size(N)), Part::Schema(T::SCHEMA)]);
    const PLAIN: bool = N == 0 || T::PLAIN;
    const SHALLOW_PLAIN: bool = N == 0 || T::SHALLOW_PLAIN;
    const COLUMNS: bool = N != 0 && T::COLUMNS;
    const SOUND: bool = T::SOUND;
    const VERIFIED: () = T::VERIFIED;
    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        raw::check_slice::<T, true>(bytes, N, buffer)
    }
    fn check_shallow(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        raw::check_slice::<T, false>(bytes, N, buffer)
    }
    fn columns<O: WordTables + ?Sized>(
        bytes: &[u8], buffer: &[u8], out: &mut O,
    ) -> Result<(), ColumnError> {
        if !Self::COLUMNS || size_of::<T>() == 0 {
            return Ok(());
        }
        fits::<Self>(bytes, buffer)?;
        let _scope = check_ctx::inline_columns(bytes, buffer, N)?;
        (0..N).try_for_each(|i| field_columns::<T, O>(bytes, i * size_of::<T>(), buffer, out))
    }
}

/// A reference to a `T` elsewhere in the same buffer: its offset from this field's own
/// address, in bytes, an `O` ([`Offset`]: `i32`, or `i16` or `i8` for a target close behind).
/// 0 is no `T`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Rel<T, O: Offset = i32> {
    pub offset: O,
    of: PhantomData<fn() -> T>,
}

/// `len` `T`s in a row elsewhere in the same buffer, starting `offset` bytes from this field:
/// an `i32` and a `u32` by default, an `i16` and a `u16` or an `i8` and a `u8` ([`Offset`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Slice<T, O: Offset = i32> {
    pub offset: O,
    pub len: O::Len,
    of: PhantomData<fn() -> T>,
}

/// Bytes in the buffer, read as text by [`Slice::as_str`], which checks they are UTF-8 on each
/// read; a [`Text`] is checked once, by [`open`].
pub type Str = Slice<u8>;

/// Where `field` is in `buffer`, from its start.
fn position<F>(field: &F, buffer: &[u8]) -> Result<u64, FormatError> {
    let (address, base) = (core::ptr::from_ref(field).addr(), buffer.as_ptr().addr());
    let at = address.wrapping_sub(base);
    match address >= base && at.checked_add(size_of::<F>()).is_some_and(|end| end <= buffer.len()) {
        true => Ok(wire_size(at)),
        false => Err(FormatError::OutOfBounds { at: wire_size(at) }),
    }
}

/// The checked extent of a reference. Consumers never recompute its byte length.
struct Destination<'a> {
    at: u64,
    start: usize,
    count: usize,
    bytes: &'a [u8],
}

/// Where `count` `T`s that a field at `field_at` points `offset` bytes away from start, from
/// the buffer's start: after the header, before the field, aligned for `T`. What [`open`]'s
/// walk checks of every reference it reaches, so a [`Verified`] reads them with no check.
fn target<T>(
    field_at: u64, offset: i64, count: u64, buffer: &[u8],
) -> Result<Destination<'_>, FormatError> {
    let bad = FormatError::OutOfBounds { at: field_at };
    let Some(target) = field_at.checked_add_signed(offset) else {
        return Err(bad);
    };
    if target < wire_size(HEADER_LEN) || count > wire_size(usize::MAX >> 1) {
        return Err(bad);
    }
    let len =
        wire_size(size_of::<T>()).checked_mul(count).ok_or(FormatError::OutOfBounds { at: field_at })?;
    // The bound a [`Verified`] relies on to read a target inside the bytes before its field.
    let bound = match planted::forward() {
        false => field_at,
        true => wire_size(buffer.len()),
    };
    let Some(end) = target.checked_add(len).filter(|&end| end <= bound) else {
        return Err(bad);
    };
    // The bound is at most buffer.len(), so both endpoints fit usize.
    let (Ok(start), Ok(end), Ok(count)) = (
        usize::try_from(target), usize::try_from(end), usize::try_from(count),
    ) else {
        return Err(bad);
    };
    let Some(bytes) = buffer.get(start..end) else {
        return Err(bad);
    };
    match bytes.as_ptr().addr() % align_of::<T>() == 0 {
        true => Ok(Destination { at: field_at, start, count, bytes }),
        false => Err(bad),
    }
}

impl<T, O: Offset> Rel<T, O> {
    pub const NONE: Rel<T, O> = Rel { offset: O::ZERO, of: PhantomData };

    /// The reference a field at `field_at` holds to a `T` at `target_at`, both from the
    /// buffer's start: the `T` was written before the record holding the field. Refused when
    /// it was not, or when the distance does not fit an `O`: the form for a narrow offset
    /// (an `i32` one is [`Rel::between`]).
    pub fn between_as(field_at: u64, target_at: u64) -> Result<Rel<T, O>, Unfit> {
        let offset = offset::offset_between::<O>(field_at, target_at, true)?;
        Ok(Rel { offset, of: PhantomData })
    }

    pub fn is_none(&self) -> bool {
        self.offset == O::ZERO
    }
}

impl<T> Rel<T> {
    /// [`Rel::between_as`] for the default `i32` offset, which reaches across any buffer under
    /// 2 GiB: an unrepresentable edge
    /// gets a positive offset that verification rejects, even for a zero-sized target.
    pub fn between(field_at: u64, target_at: u64) -> Rel<T> {
        Rel::between_as(field_at, target_at).unwrap_or(Rel { offset: 1, of: PhantomData })
    }
}

impl<T: Record, O: Offset> Rel<T, O> {
    /// The `T` this points at, or `None` for [`Rel::NONE`] or an invalid reference.
    /// Use [`Rel::follow`] to distinguish an invalid reference from an absent one.
    pub fn get<'a>(&'a self, buffer: &'a [u8]) -> Option<&'a T> {
        self.follow(buffer).unwrap_or(None)
    }

    /// The `T` this points at, checked where it is and by [`Record::check_shallow`]: the
    /// references in it are checked when they are followed in turn, so following each
    /// reference of a buffer once costs what [`open`] did, not that times the depth.
    pub fn follow<'a>(&'a self, buffer: &'a [u8]) -> Result<Option<&'a T>, FormatError> {
        let Some(dest) = self.destination(buffer)? else {
            return Ok(None);
        };
        raw::view::<T, false>(dest.bytes, buffer).map(Some)
    }

    /// Field and target offsets, with this edge checked even on a memo hit.
    fn destination<'a>(&self, buffer: &'a [u8]) -> Result<Option<Destination<'a>>, FormatError> {
        if self.is_none() {
            return Ok(None);
        }
        let at = position(self, buffer)?;
        target::<T>(at, self.offset.distance(), 1, buffer).map(Some)
    }
}

impl<T, O: Offset> Slice<T, O> {
    pub const EMPTY: Slice<T, O> = Slice { offset: O::ZERO, len: O::LEN_ZERO, of: PhantomData };

    /// The slice a field at `field_at` holds of `len` `T`s at `target_at`, both from the
    /// buffer's start: the `T`s were written before the record holding the field. Refused
    /// when they were not, or when the distance or the length does not fit an `O`: the form
    /// for a narrow offset (an `i32` one is [`Slice::between`]).
    pub fn between_as(field_at: u64, target_at: u64, len: usize) -> Result<Slice<T, O>, Unfit> {
        let len = wire_size(len);
        let long = Unfit::Long { field_at, len, offset: O::NAME };
        let len = O::of_count(len).ok_or(long)?;
        let offset = offset::offset_between::<O>(field_at, target_at, false)?;
        Ok(Slice { offset, len, of: PhantomData })
    }

    /// How many `T`s.
    pub fn count(&self) -> usize {
        usize::try_from(O::count(self.len)).unwrap_or(usize::MAX)
    }

    pub fn is_empty(&self) -> bool {
        self.len == O::LEN_ZERO
    }
}

impl<T> Slice<T> {
    /// [`Slice::between_as`] for the default `i32` offset: an unrepresentable edge
    /// gets a nonempty forward reference that verification rejects.
    pub fn between(field_at: u64, target_at: u64, len: usize) -> Slice<T> {
        Slice::between_as(field_at, target_at, len)
            .unwrap_or(Slice { offset: 1, len: 1, of: PhantomData })
    }
}

impl<T: Record, O: Offset> Slice<T, O> {
    /// The `T`s this points at, or an empty slice on an invalid reference.
    /// Use [`Slice::follow`] to distinguish an invalid reference from an empty slice.
    pub fn get<'a>(&'a self, buffer: &'a [u8]) -> &'a [T] {
        self.follow(buffer).unwrap_or(&[])
    }

    /// The `T`s this points at, checked as [`Rel::follow`] checks its `T`: in O(1) for a
    /// [`Record::SHALLOW_PLAIN`] `T`, however long the slice.
    pub fn follow<'a>(&'a self, buffer: &'a [u8]) -> Result<&'a [T], FormatError> {
        self.follow_as::<false>(buffer)
    }

    /// Field offset, checked start and element count for a nonempty slice.
    fn destination<'a>(&self, buffer: &'a [u8]) -> Result<Option<Destination<'a>>, FormatError> {
        if self.is_empty() {
            return Ok(None);
        }
        let at = position(self, buffer)?;
        let count = O::count(self.len);
        target::<T>(at, self.offset.distance(), count, buffer).map(Some)
    }

    /// [`Slice::follow`], each `T` checked with all it reaches when `DEEP`: [`Record::check`].
    fn follow_as<'a, const DEEP: bool>(&'a self, buffer: &'a [u8]) -> Result<&'a [T], FormatError> {
        let Some(dest) = self.destination(buffer)? else {
            return Ok(&[]);
        };
        raw::view_slice::<T, DEEP>(dest.bytes, dest.count, buffer)
    }
}

impl<O: Offset> Slice<u8, O> {
    /// The text this points at, refused when it is not UTF-8.
    pub fn as_str<'a>(&'a self, buffer: &'a [u8]) -> Result<&'a str, FormatError> {
        let bytes = self.follow(buffer)?;
        utf8(bytes, buffer)
    }
}

/// `bytes`, a part of `buffer`, as text, refused when it is not UTF-8.
fn utf8<'a>(bytes: &'a [u8], buffer: &[u8]) -> Result<&'a str, FormatError> {
    core::str::from_utf8(bytes).map_err(|error| FormatError::Invalid {
        at: crate::raw::offset_in(bytes, buffer).saturating_add(wire_size(error.valid_up_to())),
        what: "text that is not UTF-8",
    })
}

/// The schema of a reference named `name` to `of`: the default width adds no part, so a
/// record of `i32` references keeps the hash it had before widths existed; another width adds
/// its name.
const fn reference_schema<O: Offset>(name: &str, of: SchemaHash) -> SchemaHash {
    match O::WIDE {
        true => schema_of(&[Part::Str(name), Part::Schema(of)]),
        false => schema_of(&[Part::Str(name), Part::Str(O::NAME), Part::Schema(of)]),
    }
}

// SAFETY: an `O` (an integer) and a zero-sized marker: every bit pattern is a `Rel`; `check`
// follows it and checks the `T` it reaches.
unsafe impl<T: Record, O: Offset> Record for Rel<T, O> {
    const SCHEMA: SchemaHash = reference_schema::<O>("Rel", T::SCHEMA);
    const SHALLOW_PLAIN: bool = true;
    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        let rel = raw::in_place::<Self>(bytes, buffer)?;
        let Some(dest) = rel.destination(buffer)? else {
            return Ok(());
        };
        let validate = || raw::view::<T, true>(dest.bytes, buffer).map(|_| ());
        if T::PLAIN {
            return validate();
        }
        let scope = check_ctx::enter(buffer, dest.at)?;
        scope.check::<T>(check_ctx::KIND_REL, dest.at, dest.start, 1, validate)
    }
    fn check_shallow(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        raw::in_place::<Rel<T, O>>(bytes, buffer).map(|_| ())
    }
    const COLUMNS: bool = !T::PLAIN;
    fn columns<W: WordTables + ?Sized>(
        bytes: &[u8], buffer: &[u8], out: &mut W,
    ) -> Result<(), ColumnError> {
        let rel = raw::in_place::<Self>(bytes, buffer)?;
        let Some(dest) = rel.destination(buffer)? else { return Ok(()) };
        if !T::COLUMNS || size_of::<T>() == 0 {
            return Ok(());
        }
        let scope = check_ctx::enter(buffer, dest.at)?;
        scope.charge(dest.at, 1)?;
        T::columns(dest.bytes, buffer, out)
    }
}

// SAFETY: an `O` and an `O::Len` (integers of one width, so no padding) and a zero-sized
// marker: every bit pattern is a `Slice`; `check` follows it and checks each `T` it reaches.
unsafe impl<T: Record, O: Offset> Record for Slice<T, O> {
    const SCHEMA: SchemaHash = reference_schema::<O>("Slice", T::SCHEMA);
    const SHALLOW_PLAIN: bool = true;
    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        let slice = raw::in_place::<Self>(bytes, buffer)?;
        if size_of::<T>() == 0 || T::PLAIN {
            return slice.follow_as::<true>(buffer).map(|_| ());
        }
        let Some(dest) = slice.destination(buffer)? else {
            return Ok(());
        };
        let scope = check_ctx::enter(buffer, dest.at)?;
        scope.check::<T>(check_ctx::KIND_SLICE, dest.at, dest.start, dest.count, || {
            raw::view_slice::<T, true>(dest.bytes, dest.count, buffer).map(|_| ())
        })
    }
    fn check_shallow(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        raw::in_place::<Slice<T, O>>(bytes, buffer).map(|_| ())
    }
    // `!T::PLAIN`, not `T::COLUMNS`: a record may hold slices of itself, and `PLAIN` never
    // refers back to the type.
    const COLUMNS: bool = row_words::<T>() > 0 || !T::PLAIN;
    fn columns<W: WordTables + ?Sized>(
        bytes: &[u8], buffer: &[u8], out: &mut W,
    ) -> Result<(), ColumnError> {
        let slice = raw::in_place::<Self>(bytes, buffer)?;
        let Some(dest) = slice.destination(buffer)? else { return Ok(()) };
        if row_words::<T>() > 0 {
            out.push_table(WordTable { at: dest.start, rows: dest.count, stride: row_words::<T>() })?;
        }
        if !T::COLUMNS || size_of::<T>() == 0 {
            return Ok(());
        }
        let scope = check_ctx::enter(buffer, dest.at)?;
        scope.charge(dest.at, dest.count)?;
        dest.bytes
            .chunks_exact(size_of::<T>())
            .try_for_each(|item| T::columns(item, buffer, out))
    }
}

/// What a buffer starts with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Header {
    /// `b"BLAZEV2\0"`.
    pub magic: [u8; 8],
    pub schema: SchemaHash,
    /// The whole buffer's length, this header included.
    pub len: u64,
    /// Where the root record is, from the buffer's start.
    pub root: u64,
}

pub const MAGIC: [u8; 8] = *b"BLAZEV2\0";

/// The alignment every buffer is mapped and written at: records align to at most this.
pub const ALIGN: usize = 16;

/// How long a [`Header`] is: no record is in the first this many bytes of a buffer.
pub const HEADER_LEN: usize = size_of::<Header>();

const _: () = assert!(HEADER_LEN == 8 + 32 + 8 + 8, "the header has padding");

const LEN_AT: usize = MAGIC.len() + size_of::<SchemaHash>();
const ROOT_AT: usize = LEN_AT + size_of::<u64>();

/// The header of `buffer`, checked: its magic, length, root offset, and that the buffer is at an
/// address aligned to [`ALIGN`], which every record in it relies on.
pub fn header(buffer: &[u8]) -> Result<Header, FormatError> {
    if buffer.len() < HEADER_LEN {
        return Err(FormatError::Header("shorter than a header"));
    }
    if buffer.as_ptr().addr() % ALIGN != 0 {
        return Err(FormatError::Header("not at an address aligned to 16 bytes"));
    }
    let short = || FormatError::Header("shorter than a header");
    let magic = derive_record::read_le_array::<8>(buffer, 0).ok_or_else(short)?;
    if magic != MAGIC {
        return Err(FormatError::Header("a wrong magic"));
    }
    let schema = derive_record::read_le_array(buffer, MAGIC.len()).ok_or_else(short)?;
    let header = Header {
        magic,
        schema: SchemaHash(ContentId(schema)),
        len: derive_record::read_le_u64(buffer, LEN_AT).ok_or_else(short)?,
        root: derive_record::read_le_u64(buffer, ROOT_AT).ok_or_else(short)?,
    };
    if header.len != wire_size(buffer.len()) {
        return Err(FormatError::Header("a length that is not the buffer's"));
    }
    // Writer::push reserves a byte even for a zero-sized root.
    if header.root < wire_size(HEADER_LEN) || header.root >= header.len {
        return Err(FormatError::OutOfBounds { at: header.root });
    }
    Ok(header)
}

/// The root `T` of `buffer`, after checking its header, its schema and every record reached
/// from the root: a [`Verified`], whose reads check nothing again. It derefs to the `T`.
pub fn open<T: Record>(buffer: &[u8]) -> Result<&Verified<T>, FormatError> {
    open_as::<T>(buffer, T::SCHEMA)
}

/// The root `R` of a buffer of schema `schema`, checked as [`open`] checks: what a
/// `Persist::read` opens its buffer with, the buffer's schema being the `Persist` type's.
pub fn open_as<R: Record>(buffer: &[u8], schema: SchemaHash) -> Result<&Verified<R>, FormatError> {
    let header = header(buffer)?;
    if header.schema != schema {
        return Err(FormatError::Schema { found: header.schema, wanted: schema });
    }
    record_at::<R>(buffer, header.root)
}

/// The root `R` of `buffer` with no check at all, in O(1): what a reader holding the proof of an
/// earlier [`open`] or [`open_as`] of the same bytes uses to view them again (D114 rule 1: a
/// record is checked once a process and read in place after; rule 74).
///
/// # Safety
///
/// [`open`] or [`open_as`] for `R` returned `Ok` for these same bytes, at this same address,
/// earlier in this process, and they have not changed since.
pub unsafe fn reopen<R: Record>(buffer: &[u8]) -> &Verified<R> {
    // Prior validation guarantees both conversions and the split. Keep the
    // split bounds-checked even for callers violating this unsafe contract.
    let root = derive_record::read_le_u64(buffer, ROOT_AT).unwrap_or(u64::MAX);
    let start = usize::try_from(root).unwrap_or(usize::MAX);
    let end = start.saturating_add(size_of::<R>());
    let (prefix, _) = buffer.split_at(end);
    // SAFETY: `record_at::<R>` accepted the `R` at the header's root offset of these unchanged
    // bytes (the caller's promise): `start + size_of::<R>()` is inside the buffer, the `R` is
    // aligned for it and deeply checked, so `Verified`'s invariant holds for the buffer's prefix
    // up to the `R`'s end, the slice `record_at` gave `Verified::assume`.
    unsafe { Verified::assume(prefix) }
}

/// The `R` at `at` in `buffer`, checked: past the header, inside the buffer, aligned for `R`,
/// and accepted by [`Record::check`], which follows every reference it reaches. A record found
/// by an offset of the caller's (a table placed beside the root); [`open_as`] reads the root
/// with it. The one place a [`Verified`] is made from bytes.
pub fn record_at<R: Record>(buffer: &[u8], at: u64) -> Result<&Verified<R>, FormatError> {
    let bad = || FormatError::OutOfBounds { at };
    let Ok(start) = usize::try_from(at) else { return Err(bad()) };
    let end = start
        .checked_add(size_of::<R>())
        .filter(|&end| end <= buffer.len() && start >= HEADER_LEN)
        .ok_or_else(bad)?;
    if buffer.as_ptr().addr().wrapping_add(start) % align_of::<R>() != 0 {
        return Err(bad());
    }
    let _scope = check_ctx::enter(buffer, at)?;
    let prefix = buffer.get(..end).ok_or_else(bad)?;
    raw::view::<R, true>(prefix.get(start..).ok_or_else(bad)?, buffer)?;
    // SAFETY: `Verified`'s invariant, for the buffer's bytes up to the `R`'s end: they start at
    // the start of `buffer`, the `R` is their last `size_of::<R>()` bytes, aligned for it
    // (checked above), and `R::check` (the deep one, `view::<R, true>`) accepted it against
    // `buffer` with every reference it reaches, each target before its field and so inside
    // these bytes.
    Ok(unsafe { Verified::assume(prefix) })
}

/// The domain of a buffer's content ID ([`buffer_id`]).
pub const BUFFER_DOMAIN: &str = "blaze v2 buffer 1";

/// The content ID of a whole buffer, its header included: what the store and the daemon's
/// image key a buffer by, and [`open_verified`] checks it against.
pub fn buffer_id(buffer: &[u8]) -> ContentId {
    ContentId::of(BUFFER_DOMAIN, buffer)
}

/// [`open_as`] of bytes from outside this process (the store, a pack, the image, the
/// network), after checking they are the buffer `key` names. A decoder that trusts what a
/// record holds beyond its bounds (a query ID, an interned handle) is only given bytes
/// opened this way.
pub fn open_verified<R: Record>(
    buffer: &[u8],
    schema: SchemaHash,
    key: ContentId,
) -> Result<&Verified<R>, FormatError> {
    verify(buffer, key)?;
    open_as::<R>(buffer, schema)
}

fn verify(buffer: &[u8], key: ContentId) -> Result<(), FormatError> {
    let found = buffer_id(buffer);
    match found == key {
        true => Ok(()),
        false => Err(FormatError::Hash { found, wanted: key }),
    }
}

/// A span in a span side table (docs/plan/design/bottom.md section 13): the anchor
/// is the content ID of the item the span is relative to, `index` its place in that item's
/// table. Never hashed into code: a formatting edit changes the table, not the code that
/// names it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(C)]
pub struct SpanRef {
    pub anchor: ContentId,
    pub index: u32,
}

const _: () = assert!(
    size_of::<SpanRef>() == 36 && size_of::<SpanRef>() == size_of::<ContentId>() + size_of::<u32>()
);

impl crate::declared::Declared for SpanRef {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("SpanRef"),
        Part::U64(1),
        Part::Str("anchor"),
        Part::U64(wire_size(Reflected::<SpanRef>::checked_offset::<{
            Reflected::<SpanRef>::COUNT
        }>("anchor"))),
        Part::Schema(<ContentId as Record>::SCHEMA),
        Part::Str("index"),
        Part::U64(wire_size(Reflected::<SpanRef>::checked_offset::<{
            Reflected::<SpanRef>::COUNT
        }>("index"))),
        Part::Schema(<u32 as Record>::SCHEMA),
    ]);
    type Layout = crate::declared::Fields<(ContentId, (u32, ()))>;
}

const _: () = crate::declared::assert_declared::<SpanRef>();

/// A span of an anchor's span table: bytes from the anchor's start, so an edit that moves
/// the anchor in its file moves none of its spans.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[repr(C)]
pub struct RelSpan {
    pub start: u32,
    pub len: u32,
}

const _: () = assert!(
    size_of::<RelSpan>() == 8 && size_of::<RelSpan>() == size_of::<u32>() + size_of::<u32>()
);

impl crate::declared::Declared for RelSpan {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("RelSpan"),
        Part::U64(1),
        Part::Str("start"),
        Part::U64(wire_size(Reflected::<RelSpan>::checked_offset::<{
            Reflected::<RelSpan>::COUNT
        }>("start"))),
        Part::Schema(<u32 as Record>::SCHEMA),
        Part::Str("len"),
        Part::U64(wire_size(Reflected::<RelSpan>::checked_offset::<{
            Reflected::<RelSpan>::COUNT
        }>("len"))),
        Part::Schema(<u32 as Record>::SCHEMA),
    ]);
    type Layout = crate::declared::Fields<(u32, (u32, ()))>;
}

const _: () = crate::declared::assert_declared::<RelSpan>();

/// Why bytes are not a value.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum FormatError {
    /// The buffer is of another schema: made by another blaze, or of another type.
    Schema { found: SchemaHash, wanted: SchemaHash },
    /// Not a buffer: a wrong magic, a length that is not the buffer's.
    Header(&'static str),
    /// A record at `at` that is not a valid value: `what` says why.
    Invalid { at: u64, what: &'static str },
    /// A length or index past what bounds it: `at` is the buffer's byte the value is at (the
    /// word or field holding it, or the record holding it where the reader has no finer
    /// place), `what` names the field and the bound (a list at most as long as the bytes left
    /// can hold, an index below its table's length), `found` is the value read and `bound` the
    /// bound's value.
    Bound { at: u64, what: &'static str, found: u64, bound: u64 },
    /// An ID word at `at` that is 0, which names nothing: `what` names the field.
    Zero { at: u64, what: &'static str },
    /// A reference at `at` that leaves the buffer or is misaligned.
    OutOfBounds { at: u64 },
    /// Bytes that are not the buffer their key names ([`open_verified`]).
    Hash { found: ContentId, wanted: ContentId },
    /// A cold column whose frame, at byte `at`, is not a standard zstd frame: `found` is what it
    /// starts with (a legacy or skippable frame's magic, or garbage), never handed to zstd.
    Frame { at: u64, found: [u8; 4] },
}

impl fmt::Display for FormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FormatError::Schema { found, wanted } => {
                write!(f, "a buffer of schema {} where {} was wanted", found.0, wanted.0)
            }
            FormatError::Header(what) => write!(f, "not a blaze buffer: {what}"),
            FormatError::Invalid { at, what } => write!(f, "invalid record at byte {at}: {what}"),
            FormatError::Bound { at, what, found, bound } => {
                write!(
                    f,
                    "invalid record at byte {at}: {what}: found {found}, past its bound {bound}"
                )
            }
            FormatError::Zero { at, what } => {
                write!(f, "invalid record at byte {at}: {what} is 0, which names nothing")
            }
            FormatError::OutOfBounds { at } => {
                write!(f, "a reference at byte {at} leaves the buffer or is misaligned")
            }
            FormatError::Hash { found, wanted } => {
                write!(f, "a buffer of content {found} where {wanted} was wanted")
            }
            FormatError::Frame { at, found } => {
                write!(
                    f,
                    "a cold column's frame at byte {at} starts with {found:02x?}, not zstd's magic [28, b5, 2f, fd]"
                )
            }
        }
    }
}

impl core::error::Error for FormatError {}

/// A walk shares proofs only while a guard keeps the same bytes borrowed. Recursive
/// Record::check calls carry just the buffer, so locate its active walk by address and length.
mod check_ctx {
    #![blaze::sans_io]

    use core::{
        any::TypeId,
        cell::UnsafeCell,
        hint::spin_loop,
        marker::PhantomData,
        num::NonZeroU8,
        sync::atomic::{AtomicBool, Ordering},
    };

    use super::{FormatError, Record};

    const SLOTS: usize = 64;
    // The total visit budget bounds work, but a linear chain uses one stack frame
    // per edge before the first proof can be cached. Bound roots and indirections
    // separately from the guards that keep a walk alive across inline fields.
    const MAX_ACTIVE: usize = 128;
    const MEMO_ENTRIES: usize = 2048;
    const UTF8_RANGES: usize = 64;
    pub(super) const KIND_REL: NonZeroU8 = NonZeroU8::MIN;
    pub(super) const KIND_SLICE: NonZeroU8 = KIND_REL.saturating_add(1);

    #[derive(Clone, Copy, PartialEq, Eq)]
    struct MemoKey {
        target: usize,
        count: usize,
        // T determines its schema and check. Distinct types can share a schema.
        ty: TypeId,
    }

    #[cfg(all(target_pointer_width = "64", not(mblaze)))]
    const _: () = assert!(core::mem::size_of::<MemoKey>() == 32);

    impl MemoKey {
        const EMPTY: Self = Self {
            target: 0,
            count: 0,
            ty: TypeId::of::<()>(),
        };

        fn index(self, kind: NonZeroU8) -> usize {
            let hash = self.target ^ self.count.rotate_left(7) ^ usize::from(kind.get());
            let mixed = crate::wire_size(hash).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            usize::try_from(mixed >> (u64::BITS - MEMO_ENTRIES.ilog2())).unwrap_or(0)
        }
    }

    struct SlotInner {
        worker: usize,
        ptr: usize,
        len: usize,
        refs: usize,
        depth: usize,
        visits_left: usize,
        utf8_bytes_left: usize,
        memo: [MemoKey; MEMO_ENTRIES],
        utf8_ranges: [(usize, usize); UTF8_RANGES],
        utf8_count: usize,
        // A zero byte marks an empty entry. Closing a walk only clears these tags.
        kinds: [Option<NonZeroU8>; MEMO_ENTRIES],
    }

    impl SlotInner {
        const EMPTY: Self = Self {
            worker: 0,
            ptr: 0,
            len: 0,
            refs: 0,
            depth: 0,
            visits_left: 0,
            utf8_bytes_left: 0,
            memo: [MemoKey::EMPTY; MEMO_ENTRIES],
            utf8_ranges: [(0, 0); UTF8_RANGES],
            utf8_count: 0,
            kinds: [None; MEMO_ENTRIES],
        };

        fn matches(&self, worker: usize, ptr: usize, len: usize) -> bool {
            self.refs != 0 && self.worker == worker && self.ptr == ptr && self.len == len
        }

        fn retain(&mut self, depth_cost: usize) {
            if self.refs == 0 {
                self.visits_left = self.len.saturating_mul(8).max(65_536);
                self.utf8_bytes_left = self.len.saturating_mul(4).max(65_536);
            }
            self.refs += 1;
            self.depth += depth_cost;
        }

        fn insert_range(&mut self, mut start: usize, mut end: usize) {
            let ranges = &mut self.utf8_ranges;
            let Some(active) = ranges.get(..self.utf8_count) else { return };
            let mut first = active.partition_point(|&(_, b)| b < start);
            let mut after = first;
            while let Some(&(a, b)) = active.get(after) {
                if a > end {
                    break;
                }
                start = start.min(a);
                end = end.max(b);
                after += 1;
            }
            if first == after && self.utf8_count == UTF8_RANGES {
                let Some((smallest, &(a, b))) = active.iter().enumerate()
                    .min_by_key(|&(_, &(a, b))| b - a) else { return };
                if end - start <= b - a {
                    return;
                }
                ranges.copy_within(smallest + 1..self.utf8_count, smallest);
                self.utf8_count -= 1;
                if smallest < first {
                    first -= 1;
                }
                after = first;
            }
            ranges.copy_within(after..self.utf8_count, first + 1);
            if let Some(slot) = ranges.get_mut(first) {
                *slot = (start, end);
                self.utf8_count = self.utf8_count - (after - first) + 1;
            }
        }
    }

    struct Release<'a>(&'a AtomicBool);

    fn acquire(flag: &AtomicBool) -> Release<'_> {
        while flag.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            core::hint::spin_loop();
        }
        Release(flag)
    }

    impl Drop for Release<'_> {
        fn drop(&mut self) {
            self.0.store(false, Ordering::Release);
        }
    }

    struct CheckSlot {
        inner: UnsafeCell<SlotInner>,
        busy: AtomicBool,
    }

    // SAFETY: all access to inner is serialized by busy. No reference to the contents
    // escapes with(), and Release publishes all changes even on unwind.
    unsafe impl Sync for CheckSlot {}

    impl CheckSlot {
        fn with<R>(&self, f: impl FnOnce(&mut SlotInner) -> R) -> R {
            let _release = acquire(&self.busy);
            // SAFETY: the acquire above grants exclusive access until _release drops.
            f(unsafe { &mut *self.inner.get() })
        }
    }

    static POOL: [CheckSlot; SLOTS] = [const {
        CheckSlot { inner: UnsafeCell::new(SlotInner::EMPTY), busy: AtomicBool::new(false) }
    }; SLOTS];
    static ASSIGNING: AtomicBool = AtomicBool::new(false);
    // Separate simultaneous walks of the same bytes so other threads cannot
    // exhaust a walk's depth or visit budget. Only the address is observed.
    #[cfg_attr(target_thread_local, thread_local)]
    static WORKER: u8 = 0;

    pub(super) struct ScopeGuard<'a> {
        slot: Option<&'static CheckSlot>,
        depth_cost: usize,
        // The slot stores the address and length. Keep the buffer borrowed until drop.
        _buffer: PhantomData<&'a [u8]>,
    }

    #[cfg(all(target_pointer_width = "64", not(mblaze)))]
    const _: () = assert!(core::mem::size_of::<ScopeGuard<'_>>() == 16);

    pub(super) fn enter(buffer: &[u8], at: u64) -> Result<ScopeGuard<'_>, FormatError> {
        enter_scope(buffer, at, false)
    }

    // An inline container owns the walk at the root. Nested containers share
    // the same visits without adding an indirection to the validation depth.
    pub(super) fn inline_columns<'a>(
        bytes: &[u8], buffer: &'a [u8], count: usize,
    ) -> Result<ScopeGuard<'a>, FormatError> {
        let at = crate::raw::offset_in(bytes, buffer);
        let scope = enter_scope(buffer, at, true)?;
        if count != 0 {
            scope.charge(at, count)?;
        }
        Ok(scope)
    }

    fn enter_scope(buffer: &[u8], at: u64, inline: bool) -> Result<ScopeGuard<'_>, FormatError> {
        let depth_cost = usize::from(!inline);
        let mut guard = ScopeGuard { slot: None, depth_cost, _buffer: PhantomData };
        if crate::planted::forward() || crate::planted::not_utf8() {
            return Ok(guard);
        }
        let worker = core::ptr::addr_of!(WORKER).addr();
        let ptr = buffer.as_ptr().addr();
        let len = buffer.len();
        let home = ((ptr >> 4) ^ (ptr >> 12) ^ len ^ (worker >> 12)) % SLOTS;
        // A check can reenter open on the same bytes. Waiting for the outer
        // guard to drop would wait on ourselves. Overlapping walks share proofs
        // and budget only while all guards borrow the same immutable buffer.
        let join = |slot: &'static CheckSlot| {
            slot.with(|inner| {
                if !inner.matches(worker, ptr, len) {
                    return Ok(false);
                }
                if !inline && inner.depth >= MAX_ACTIVE {
                    return Err(FormatError::Invalid {
                        at,
                        what: "too many active record checks on one buffer",
                    });
                }
                inner.retain(depth_cost);
                Ok(true)
            })
        };
        let invalid_slot = || FormatError::Invalid { at, what: "invalid record check slot" };
        let home_slot = POOL.get(home).ok_or_else(invalid_slot)?;
        if join(home_slot)? {
            guard.slot = Some(home_slot);
            return Ok(guard);
        }

        let _assigning = acquire(&ASSIGNING);
        let mut free = None;
        for i in 0..SLOTS {
            let slot = POOL.get((home + i) % SLOTS).ok_or_else(invalid_slot)?;
            if join(slot)? {
                guard.slot = Some(slot);
                return Ok(guard);
            }
            if free.is_none() && slot.with(|inner| inner.refs == 0) {
                free = Some(slot);
            }
        }
        // Nested opens on distinct buffers can hold the entire pool themselves.
        let slot = free.ok_or(FormatError::Invalid {
            at,
            what: "too many buffers undergoing record checks",
        })?;
        guard.depth_cost = 1;
        slot.with(|inner| {
            inner.worker = worker;
            inner.ptr = ptr;
            inner.len = len;
            inner.retain(guard.depth_cost);
        });
        guard.slot = Some(slot);
        Ok(guard)
    }

    impl Drop for ScopeGuard<'_> {
        fn drop(&mut self) {
            if let Some(slot) = self.slot {
                slot.with(|inner| {
                    inner.refs -= 1;
                    inner.depth -= self.depth_cost;
                    if inner.refs == 0 {
                        inner.worker = 0;
                        inner.ptr = 0;
                        inner.len = 0;
                        inner.visits_left = 0;
                        inner.utf8_bytes_left = 0;
                        inner.utf8_count = 0;
                        inner.kinds.fill(None);
                    }
                });
            }
        }
    }

    impl ScopeGuard<'_> {
        // Unlike validation, emission has side effects on every visit, even for aliases.
        pub(super) fn charge(&self, at: u64, count: usize) -> Result<(), FormatError> {
            let Some(slot) = self.slot else { return Ok(()) };
            slot.with(|inner| {
                inner.visits_left = inner.visits_left.checked_sub(count).ok_or(FormatError::Invalid {
                    at,
                    what: "record reference graph exceeds column budget",
                })?;
                Ok(())
            })
        }

        pub(super) fn check<T: Record>(
            &self,
            kind: NonZeroU8,
            at: u64,
            target: usize,
            count: usize,
            validate: impl FnOnce() -> Result<(), FormatError>,
        ) -> Result<(), FormatError> {
            let Some(slot) = self.slot else { return validate() };
            let key = MemoKey { target, count, ty: TypeId::of::<T>() };
            let index = key.index(kind);
            let hit = slot.with(|inner| -> Result<bool, FormatError> {
                if inner.kinds.get(index) == Some(&Some(kind)) && inner.memo.get(index) == Some(&key) {
                    return Ok(true);
                }
                inner.visits_left = inner.visits_left.checked_sub(count).ok_or(FormatError::Invalid {
                    at,
                    what: "record reference graph exceeds check budget",
                })?;
                Ok(false)
            })?;
            if !hit {
                validate()?;
                slot.with(|inner| {
                    if let (Some(entry), Some(tag)) =
                        (inner.memo.get_mut(index), inner.kinds.get_mut(index))
                    {
                        *entry = key;
                        *tag = Some(kind);
                    }
                });
            }
            Ok(())
        }
    }

    #[test]
    fn memo_proofs_require_the_same_type_and_reference_kind() -> Result<(), FormatError> {
        // A record can claim the same schema as another with weaker validation.
        #[derive(Clone, Copy)]
        #[repr(C)]
        struct Flag {
            value: bool,
        }
        impl crate::declared::Declared for Flag {
            const SCHEMA: crate::SchemaHash = u8::SCHEMA;
            type Layout = crate::declared::Fields<(bool, ())>;
        }
        const _: () = crate::declared::assert_declared::<Flag>();

        let bytes = [2u8];
        let guard = enter(&bytes, 0)?;
        guard.check::<u8>(KIND_REL, 0, 0, 1, || u8::check(&bytes, &bytes))?;
        let miss = || Err(FormatError::OutOfBounds { at: 0 });
        assert_eq!(guard.check::<u8>(KIND_REL, 0, 0, 1, miss), Ok(()));
        assert_eq!(guard.check::<u8>(KIND_SLICE, 0, 0, 1, miss), miss());
        assert!(guard.check::<Flag>(KIND_REL, 0, 0, 1, || Flag::check(&bytes, &bytes)).is_err());
        drop(guard);
        let fresh = enter(&bytes, 0)?;
        assert_eq!(fresh.check::<u8>(KIND_REL, 0, 0, 1, miss), miss());
        Ok(())
    }

    pub(super) fn check_utf8_range(
        dest: super::Destination<'_>, buffer: &[u8],
    ) -> Result<(), FormatError> {
        let start = dest.start;
        let guard = enter(buffer, crate::wire_size(start))?;
        let end = start.checked_add(dest.bytes.len())
            .ok_or(FormatError::OutOfBounds { at: dest.at })?;
        let invalid = || FormatError::Invalid { at: crate::wire_size(start), what: "text that is not UTF-8" };
        let Some(slot) = guard.slot else {
            return super::utf8(dest.bytes, buffer).map(|_| ());
        };
        let mut cursor = start;
        while cursor < end {
            // Copy just the next intersecting proof. Even if another reader evicts it
            // while we validate the gap, this guard still borrows the unchanged bytes.
            let (a, b) = slot.with(|inner| -> Result<(usize, usize), FormatError> {
                let ranges = inner.utf8_ranges.get(..inner.utf8_count).ok_or_else(invalid)?;
                let next = ranges.partition_point(|&(_, b)| b <= cursor);
                let (a, b) = ranges.get(next).copied().unwrap_or((end, end));
                let gap = a.min(end).saturating_sub(cursor);
                inner.utf8_bytes_left =
                    inner.utf8_bytes_left.checked_sub(gap).ok_or(FormatError::Invalid {
                        at: crate::wire_size(start),
                        what: "text validation exceeds check budget",
                    })?;
                Ok((a, b))
            })?;
            if cursor < a {
                let gap = buffer.get(cursor..a.min(end)).ok_or_else(invalid)?;
                super::utf8(gap, buffer)?;
                if a >= end {
                    break;
                }
            }
            // A subslice of valid UTF-8 is valid iff both cuts are character boundaries.
            let left = cursor.max(a);
            let right = b.min(end);
            if (left > a && *buffer.get(left).ok_or_else(invalid)? & 0xc0 == 0x80)
                || (right < b && *buffer.get(right).ok_or_else(invalid)? & 0xc0 == 0x80)
            {
                return Err(invalid());
            }
            cursor = right;
        }
        if start < end {
            slot.with(|inner| inner.insert_range(start, end));
        }
        Ok(())
    }
}
