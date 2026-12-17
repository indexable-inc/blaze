//! blaze's C SQLite driver (docs/plan/design/sql.md): runs a statement `blaze_sql::check`
//! made on the bundled amalgamation, through `libsqlite3-sys`'s raw FFI and nothing of rusqlite.
//!
//! The driver holds no decision the checker should make, and trusts none it made: [`prepare`]
//! renders the statement for SQLite and compares SQLite's own account of it (placeholders,
//! result columns and their names, one statement and nothing after it) with the checker's
//! description; [`Statement::column`] holds every value SQLite gives to the description's
//! storage and nullability; [`Connection::verify`] holds a database's tables to the schema.
//! Each difference is an [`Error`] naming the statement, table, column or parameter. Nothing is
//! coerced: a placeholder left unbound, a NaN (which SQLite would keep as null), a value of
//! another storage, a step after the statement finished, are each refused.
//!
//! A [`Connection`] is one `sqlite3` handle, opened without SQLite's own mutex: it is neither
//! `Send` nor `Sync`, and every [`Statement`] borrows it, so a statement never outlives the
//! connection it was prepared on. Deliberately forgetting a statement leaks its SQLite handle
//! and can keep the connection open.
//!
//! Every connection disables double-quoted string literals so an unresolved quoted identifier
//! fails instead of silently becoming text. It then turns on `pragma case_sensitive_like` and
//! reads it back (`'A' like 'a'` is false), or the open fails naming the pragma. SQLite's
//! `like` otherwise ignores ASCII case and Postgres's does not; with it on, a statement of the
//! subset means the same on both engines, and the checker types `like` once for both.
//!
//! File-backed connections also configure macOS / APFS-friendly defaults on open:
//! `busy_timeout = 5000`, `mmap_size = 268435456`, and `temp_store = memory` for all file
//! connections, plus `page_size = 16384`, `journal_mode = wal`, `synchronous = normal` (or
//! [`Synchronous::Full`] via [`OpenOpts`] / [`Connection::set_synchronous`]), and a 1 MiB
//! `SQLITE_FCNTL_CHUNK_SIZE` for read-write file connections. [`Connection::open_memory`] skips
//! the file-only pragmas.
//!
//! SQL and script inputs are limited to 16 MiB. Each statement's bound text and blobs
//! together, and each result row's text and blobs together, are limited to 64 MiB.
//! Bound text has an explicit length and may contain NUL, unlike SQL and file names.
//!
//! The text the driver keeps (a statement's, a name's, a message's) is a [`Text`]: UTF-8 bytes
//! on the global heap, allocated in the one module that names `Global` (`heap`). This crate is
//! a driver at the edge of the program, handed no allocator by its callers; an error is made
//! once and carried out, and a statement's names live as long as the statement.
//!
//! The waits here are SQLite's own file IO and locks, inside its calls (`sqlite3_step` above
//! all); they open no span yet. With `blaze-trace` (docs/plan/design/end-state.md, D178),
//! each step and prepare opens one named by the statement's text (every-wait-says-what). How a
//! fiber runs a blocking call into C SQLite is bstd's rule for blocking calls, not decided here.
//!
//! [`prepare`]: Connection::prepare

#![feature(allocator_api, allocator_ext, default_field_values)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::trust(
    unsafe,
    reason = "a driver of C SQLite through `libsqlite3-sys`'s raw FFI: each call takes a handle this crate opened and still owns, and a C string SQLite returns is borrowed only while SQLite keeps it valid (`c_text`)"
)]

#[cfg(test)]
mod tests;

use core::alloc::Allocator;
use core::ffi::{CStr, c_char, c_int, c_uint};
use core::fmt;
use core::num::TryFromIntError;
use core::ops::Deref;
use core::ptr::{self, NonNull};
use core::str::Utf8Error;
use std::alloc::Global;
use std::collections::{HashMap, TryReserveError};
use std::ffi::CString;

use blaze_int::{Int, idx};
use blaze_sql::Checked;
use blaze_sql::ddl;
use blaze_sql::desc::{Backend, Rendered, Returns, Slot, Storage, ValueRef};
use blaze_sql::render;
use blaze_sql::schema::{Schema, Table};
use libsqlite3_sys as ffi;

/// The driver's allocations on the global heap, each made here and nowhere else in the crate:
/// a driver at the edge of the program is handed no allocator, and what it keeps (a statement's
/// text and names, an error) lives until its caller drops it, on no task's lifetime.
mod heap {
    use std::alloc::Global;

    /// Limit speculative allocation even when SQLite or the caller supplies a large count.
    const INITIAL_ITEMS: usize = 256;
    const INITIAL_TEXT_BYTES: usize = 4096;

    /// An empty list that grows with the items copied into it.
    #[expect(
        blaze::hot_alloc,
        reason = "the driver's one list constructor: its callers hand it no allocator, and what it holds lives until the caller drops it"
    )]
    pub(crate) fn list<T>(capacity: usize) -> Vec<T, Global> {
        Vec::with_capacity_in(capacity.min(INITIAL_ITEMS), Global)
    }

    /// `value` behind a pointer, for an error that holds an error.
    #[expect(
        blaze::hot_alloc,
        reason = "an error that holds two errors is recursive, so it holds them boxed; made once, on a failed `create`"
    )]
    pub(crate) fn boxed<T>(value: T) -> Box<T, Global> {
        Box::new_in(value, Global)
    }

    /// Owned UTF-8 text copied from `text`.
    #[expect(
        blaze::hot_alloc,
        reason = "the driver's one text constructor: its callers hand it no allocator, and what it holds lives until the caller drops it"
    )]
    pub(crate) fn copy_text(text: &str) -> String {
        let mut copy = String::with_capacity(text.len().min(INITIAL_TEXT_BYTES));
        copy.push_str(text);
        copy
    }
}

/// Owned UTF-8 text: a statement's, a name's or a message's, as the driver keeps it.
#[derive(PartialEq, Eq)]
pub struct Text {
    text: String,
}

impl Text {
    /// A copy of `text`.
    pub fn of(text: &str) -> Text {
        Text { text: heap::copy_text(text) }
    }

    /// No text.
    pub fn empty() -> Text {
        Text::of("")
    }

    /// `bytes` as text, each run of bytes that is not UTF-8 written as one U+FFFD, as
    /// `String::from_utf8_lossy` writes it.
    pub fn lossy(bytes: &[u8]) -> Text {
        display(&Lossy(bytes))
    }

    /// `bytes` as text, or `bytes` back with why they are not UTF-8.
    fn from_utf8(bytes: Vec<u8, Global>) -> Result<Text, (Vec<u8, Global>, Utf8Error)> {
        String::from_utf8(bytes).map(|text| Text { text }).map_err(|error| {
            let source = error.utf8_error();
            (error.into_bytes(), source)
        })
    }

    /// Another `Text` of the same text.
    pub fn copy(&self) -> Text {
        Text::of(self.as_str())
    }

    /// Appends `text`, leaving the original unchanged if the combined length cannot fit.
    pub fn push_str(&mut self, text: &str) -> Result<(), TryReserveError> {
        self.text.try_reserve(text.len())?;
        self.text.push_str(text);
        Ok(())
    }

    pub fn as_str(&self) -> &str {
        self.text.as_str()
    }
}

impl Deref for Text {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl From<&str> for Text {
    fn from(text: &str) -> Text {
        Text::of(text)
    }
}

impl PartialEq<str> for Text {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for Text {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl fmt::Write for Text {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.push_str(text).map_err(|_| fmt::Error)
    }
}

impl fmt::Display for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

/// Bytes shown as text, each run that is not UTF-8 as one U+FFFD.
struct Lossy<'a>(&'a [u8]);

impl fmt::Display for Lossy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for chunk in self.0.utf8_chunks() {
            f.write_str(chunk.valid())?;
            if !chunk.invalid().is_empty() {
                f.write_str(REPLACEMENT)?;
            }
        }
        Ok(())
    }
}

/// What a run of bytes that is not UTF-8 is shown as: Unicode's replacement character, as
/// `String::from_utf8_lossy` shows it.
const REPLACEMENT: &str = "\u{FFFD}";

/// What a parameter or a result column admits: values of `storage`, and null when `nullable`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expected {
    pub storage: Storage,
    pub nullable: bool,
}

/// A value SQLite gave, by its storage class; the integer is kept to name a boolean out of
/// range.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Found {
    Null,
    Integer(i64),
    Real(f64),
    Text { bytes: usize },
    Blob { bytes: usize },
}

/// How what SQLite prepared differs from the checker's description of the statement.
/// Placeholders count from 1, columns from 0.
#[derive(Debug, PartialEq, Eq)]
pub enum PrepareDifference {
    /// The rendered text is not UTF-8.
    NotUtf8 { source: Utf8Error },
    /// The text is longer than SQLite's `int` length.
    TooLong { bytes: usize },
    /// The text held no statement.
    NoStatement,
    /// Text follows the first statement.
    Tail { rest: Text },
    /// SQLite counts `sqlite` placeholders; the rendering binds `slots`.
    ParameterCount { sqlite: c_int, slots: usize },
    /// Placeholder `placeholder` is not written `?placeholder`; `sqlite` is how it is written,
    /// `None` when it is an anonymous `?`.
    PlaceholderName { placeholder: usize, sqlite: Option<Text> },
    /// A slot binds parameter `param`, but the description has `params`.
    SlotParam { placeholder: usize, param: u32, params: usize },
    /// A slot binds a list whole, as an array, which SQLite has no form of.
    ArraySlot { placeholder: usize },
    /// SQLite returns `sqlite` columns; the description says `description`.
    ColumnCount { sqlite: c_int, description: usize },
    /// Result column `index` is named `sqlite` by SQLite and `description` by the checker.
    ColumnName { index: usize, sqlite: Text, description: Text },
}

/// How a database's table differs from the schema's.
#[derive(Debug, PartialEq, Eq)]
pub enum SchemaDifference {
    /// The database has no table of this name.
    Missing,
    /// The database has a table the schema lacks.
    Extra,
    /// The name is a `kind` (a view, a virtual table) in the database, not a table.
    NotATable { kind: Text },
    /// The table is not STRICT, so SQLite would keep a value of any storage in any column.
    NotStrict,
    /// The schema's column is not in the database's table.
    MissingColumn { column: Text },
    /// The database's table has a column after the schema's last.
    ExtraColumn { column: Text },
    /// The column is at `database_at` in the database and `schema_at` in the schema (from 0).
    ColumnAt { column: Text, schema_at: usize, database_at: usize },
    /// The column is generated or hidden in the database.
    Generated { column: Text },
    /// The column is declared as another storage than the schema's.
    Storage(DeclaredType),
    /// The column is nullable in one and `not null` in the other.
    Nullability { column: Text, nullable_in_schema: bool },
    /// The column's place in the primary key (from 1; 0 for none) differs.
    PrimaryKey { column: Text, schema: u32, database: i64 },
}

/// Column `column` is declared `declared` in the database; the schema stores `expected`.
#[derive(Debug, PartialEq, Eq)]
pub struct DeclaredType {
    pub column: Text,
    pub expected: Storage,
    pub declared: Text,
}

/// What SQLite prepared from `statement` differs from the description.
#[derive(Debug)]
pub struct PrepareError {
    pub statement: Text,
    pub difference: PrepareDifference,
}

/// The database's `table` differs from the schema's.
#[derive(Debug)]
pub struct SchemaError {
    pub table: Text,
    pub difference: SchemaDifference,
}

/// Column `column` (at `index`) of a row of `statement` held `got`, which the description does
/// not admit.
#[derive(Debug)]
pub struct ColumnTypeError {
    pub statement: Text,
    pub column: Text,
    pub index: usize,
    pub expected: Expected,
    pub got: Found,
}

/// Why the driver refused or SQLite failed. Each names the statement, table, column or
/// parameter it is about. Placeholders count from 1, columns from 0.
pub enum Error {
    /// The driver refused a byte count before copying or exposing the payload.
    Limit { what: &'static str, max_bytes: usize },
    /// SQLite answered `call` with result code `code` while running `statement`.
    Sqlite {
        call: &'static str,
        code: c_int,
        code_text: &'static CStr,
        message: Text,
        statement: Text,
    },
    /// The database at `path` did not open.
    Open { path: Text, code: c_int, code_text: &'static CStr, message: Text },
    /// The connection to `path` opened, but `pragma` did not take: `what`.
    Pragma { path: Text, pragma: &'static str, what: Text },
    /// `text`, handed to SQLite as a C string (`what`), holds a NUL byte at `at`.
    Nul { what: &'static str, text: Text, at: usize },
    /// The checker has no SQLite text for the statement.
    Render(Text),
    /// Writing `create table` text for `table` failed.
    Ddl { table: Text, source: fmt::Error },
    /// A script or C string could not grow to fit the input and its terminator.
    Buffer { what: &'static str, source: TryReserveError },
    /// `create` failed (`create`), and so did rolling its transaction back (`rollback`).
    Rollback { create: Box<Error, Global>, rollback: Box<Error, Global> },
    /// What SQLite prepared differs from the description.
    Prepare(PrepareError),
    /// A table of the database differs from the schema's.
    Schema(SchemaError),
    /// A row held a value the description does not admit.
    ColumnType(ColumnTypeError),
    /// Column `column` (at `index`) of `statement` holds text that is not UTF-8.
    NotUtf8 { statement: Text, column: Text, index: usize, source: Utf8Error },
    /// SQLite gave column `index` of `statement` a storage class (`class`) it does not document.
    StorageClass { statement: Text, index: usize, class: c_int },
    /// A value of storage `got` (`None`: null) was bound to placeholder `placeholder`, which
    /// binds parameter `param` and admits `expected`.
    BindType {
        statement: Text,
        placeholder: usize,
        param: Text,
        expected: Expected,
        got: Option<Storage>,
    },
    /// A NaN was bound to `param`; SQLite would keep it as null.
    BindNan { statement: Text, placeholder: usize, param: Text },
    /// `statement` has no placeholder `placeholder`; it has `count`.
    NoPlaceholder { statement: Text, placeholder: usize, count: usize },
    /// `statement`'s rows have no column `index`; they have `width`.
    NoColumn { statement: Text, index: usize, width: usize },
    /// `statement` was stepped with placeholder `placeholder` (parameter `param`) unbound.
    Unbound { statement: Text, placeholder: usize, param: Text },
    /// `call` is not allowed while `statement` is `state`.
    State { statement: Text, call: &'static str, state: &'static str },
    /// SQLite counted a negative number (`count`) of changed rows.
    Changes { statement: Text, count: i64, source: TryFromIntError },
    /// `what` of `statement`, `value`, is outside the C type SQLite takes it as.
    Range { statement: Text, what: &'static str, value: i128, source: TryFromIntError },
}

/// What one [`Statement::step`] gave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// A row, read with [`Statement::column`].
    Row,
    /// The statement finished; `changed` is the rows an `insert`, `update` or `delete` changed
    /// (`sqlite3_changes64`), and 0 for a statement that writes nothing.
    Done { changed: u64 },
}

/// How a database file is opened.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenMode {
    /// Read-write, creating the file if absent. Applies write-path defaults (`page_size = 16384`,
    /// `journal_mode = wal`, `synchronous`, `SQLITE_FCNTL_CHUNK_SIZE`) alongside the shared file
    /// pragmas (`busy_timeout`, `mmap_size`, `temp_store`).
    ReadWrite,
    /// Read-only, failing if the file does not exist. Applies only non-mutating pragmas
    /// (`case_sensitive_like`, `busy_timeout`, `mmap_size`, `temp_store`) and never attempts to
    /// change `page_size`, `journal_mode`, `synchronous`, or chunk size.
    ReadOnly,
}

/// Commit durability (`PRAGMA synchronous`) for read-write file databases.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Synchronous {
    /// `PRAGMA synchronous = normal` (SQLite level `1`): safe against application crashes in WAL
    /// mode while avoiding per-commit `F_FULLFSYNC` stalls on macOS; checkpoints still sync.
    Normal,
    /// `PRAGMA synchronous = full` (SQLite level `2`): syncs every WAL commit so committed
    /// transactions survive power loss and kernel panics.
    Full,
}

impl Synchronous {
    const fn pragma(self) -> &'static str {
        match self {
            Synchronous::Normal => SYNCHRONOUS_NORMAL,
            Synchronous::Full => SYNCHRONOUS_FULL,
        }
    }

    const fn code(self) -> i64 {
        match self {
            Synchronous::Normal => SYNCHRONOUS_NORMAL_CODE,
            Synchronous::Full => SYNCHRONOUS_FULL_CODE,
        }
    }
}

/// Options for [`Connection::open_with`] (`#[blaze::args]`, rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenOpts {
    /// Whether the database file is opened read-write (created if absent) or read-only.
    pub mode: OpenMode = OpenMode::ReadWrite,
    /// Commit durability on read-write file connections; ignored when `mode` is
    /// [`OpenMode::ReadOnly`].
    pub synchronous: Synchronous = Synchronous::Normal,
}

/// Whether an open targets an in-memory database or a file on disk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Target {
    Memory,
    File { mode: OpenMode, synchronous: Synchronous },
}

/// One open SQLite database. Not `Send`, not `Sync`: it is opened without SQLite's mutex.
///
/// # Invariants
///
/// `Connection::db` is an open `sqlite3` handle from when the connection is made until its
/// drop, which alone closes it. Upheld by `Connection::open_named`, the one constructor, and
/// `Connection::drop`.
pub struct Connection {
    db: NonNull<ffi::sqlite3>,
}

/// A statement prepared on a [`Connection`], with the checker's description of it.
pub struct Statement<'c> {
    raw: Raw<'c>,
    slots: Box<[Slot], Global>,
    params: Box<[Shape], Global>,
    columns: Box<[Shape], Global>,
    bound: Vec<Binding, Global>,
    bound_bytes: usize,
    state: State,
}

#[derive(Clone, Copy, Default)]
struct Binding {
    ready: bool,
    // Count the old copy even after a failed rebind. SQLite may still own it.
    bytes: usize,
}

// Limit the driver's SQL copies and the total variable-width payload of one
// bind set or result row. SQLite manages its own page cache and execution memory.
const MAX_SQL_BYTES: usize = 16 * 1024 * 1024;
const MAX_PAYLOAD_BYTES: usize = 64 * 1024 * 1024;

fn payload_bytes(current: usize, replaced: usize, added: usize) -> Result<usize, Error> {
    current
        .checked_sub(replaced)
        .and_then(|n| n.checked_add(added))
        .filter(|n| *n <= MAX_PAYLOAD_BYTES)
        .ok_or(Error::Limit { what: "row or parameter payload", max_bytes: MAX_PAYLOAD_BYTES })
}

/// Bound DDL during formatting, including doubled quotes and repeated key names.
struct Script {
    text: Text,
    // fmt::Write can only return fmt::Error. Keep the underlying driver error.
    failure: Option<Error>,
}

impl Script {
    fn append(&mut self, s: &str) -> Result<(), Error> {
        if self.text.len().checked_add(s.len()).is_none_or(|n| n > MAX_SQL_BYTES) {
            return Err(Error::Limit { what: "a script", max_bytes: MAX_SQL_BYTES });
        }
        self.text.push_str(s).map_err(|source| Error::Buffer { what: "a script", source })
    }
}

impl fmt::Write for Script {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.append(s).map_err(|error| {
            self.failure = Some(error);
            fmt::Error
        })
    }
}

/// A parameter or a result column: its name and what it admits.
struct Shape {
    name: Text,
    expected: Expected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    /// Before the first step: binds are taken.
    Ready,
    /// On a row.
    Row,
    /// Finished; a reset starts it again.
    Done,
    /// A step failed; a reset starts it again.
    Failed,
}

impl State {
    fn name(self) -> &'static str {
        match self {
            State::Ready => "ready (not yet stepped)",
            State::Row => "on a row",
            State::Done => "done (reset it first)",
            State::Failed => "failed (reset it first)",
        }
    }
}

/// A value as SQLite holds it, before it is held to a description.
enum RawValue<'a> {
    Null,
    Integer(i64),
    Real(f64),
    Text(&'a [u8]),
    Blob(&'a [u8]),
}

impl RawValue<'_> {
    fn found(&self) -> Found {
        match self {
            RawValue::Null => Found::Null,
            RawValue::Integer(value) => Found::Integer(*value),
            RawValue::Real(value) => Found::Real(*value),
            RawValue::Text(bytes) => Found::Text { bytes: bytes.len() },
            RawValue::Blob(bytes) => Found::Blob { bytes: bytes.len() },
        }
    }
}

/// One prepared `sqlite3_stmt` and its text; finalized on drop.
///
/// # Invariants
///
/// `Raw::stmt` is a live statement prepared on `Raw::connection`, finalized by the raw's drop
/// and by nothing else. Upheld by `Raw::prepare`, the one constructor, and `Raw::drop`.
struct Raw<'c> {
    stmt: NonNull<ffi::sqlite3_stmt>,
    connection: &'c Connection,
    text: Text,
}

/// The `pragma` that makes `like` compare ASCII case as Postgres's does.
const CASE_SENSITIVE_LIKE: &str = "pragma case_sensitive_like = on";
/// The query that proves [`CASE_SENSITIVE_LIKE`] took: it gives 0 once `like` minds case.
const LIKE_PROBE: &str = "select 'A' like 'a'";
/// 5 s bounded wait on lock contention instead of instant `SQLITE_BUSY`.
const BUSY_TIMEOUT_MS: i64 = 5_000;
const BUSY_TIMEOUT: &str = "pragma busy_timeout = 5000";
/// 16 KiB pages for newly created file databases: matches Apple Silicon's 16 KiB VM page size
/// and 4x 4 KiB SSD physical sectors; a harmless no-op on already-initialized databases.
const PAGE_SIZE: &str = "pragma page_size = 16384";
const PAGE_SIZE_QUERY: &str = "pragma main.page_size";
/// Sequential-append WAL mode: avoids APFS CoW random-write penalty on hot commits and lets
/// readers proceed without blocking writers.
const JOURNAL_MODE_WAL: &str = "pragma journal_mode = wal";
const WAL_MODE: &str = "wal";
/// WAL-safe `synchronous = normal` (code 1): avoids per-commit `F_FULLFSYNC` stalls on macOS.
const SYNCHRONOUS_NORMAL: &str = "pragma synchronous = normal";
const SYNCHRONOUS_NORMAL_CODE: i64 = 1;
/// Power-loss-safe `synchronous = full` (code 2).
const SYNCHRONOUS_FULL: &str = "pragma synchronous = full";
const SYNCHRONOUS_FULL_CODE: i64 = 2;
const SYNCHRONOUS_QUERY: &str = "pragma synchronous";
/// 256 MiB memory-mapped read window through unified memory / the kernel page cache.
const MMAP_SIZE: &str = "pragma mmap_size = 268435456";
/// Keep temporary B-trees and sorts in memory rather than spilling to disk.
const TEMP_STORE_MEMORY: &str = "pragma temp_store = memory";
const TEMP_STORE_QUERY: &str = "pragma temp_store";
const TEMP_STORE_MEMORY_CODE: i64 = 2;
/// 1 MiB file-growth chunk size via `SQLITE_FCNTL_CHUNK_SIZE`, reducing APFS extent fragmentation.
const CHUNK_SIZE_BYTES: c_int = 1 << 20;
const CHUNK_SIZE_LABEL: &str = "SQLITE_FCNTL_CHUNK_SIZE = 1048576";

/// The `main` schema name as a C string for `sqlite3_file_control` and `sqlite3_db_filename`.
// SAFETY: the literal has exactly one NUL, at the end.
const MAIN_SCHEMA_C: &CStr = unsafe { CStr::from_bytes_with_nul_unchecked(b"main\0") };
// SAFETY: the literal has exactly one NUL, at the end.
const MEMORY_PATH_C: &CStr = unsafe { CStr::from_bytes_with_nul_unchecked(b":memory:\0") };
// SAFETY: the literal has exactly one NUL, at the end.
const UNKNOWN_RESULT_CODE_C: &CStr =
    unsafe { CStr::from_bytes_with_nul_unchecked(b"unknown result code\0") };
/// Display name for an in-memory database.
const MEMORY_PATH: &str = ":memory:";

/// The tables, views and virtual tables of every attached schema.
const TABLE_LIST: &str = "select schema, name, type, strict from pragma_table_list";
/// [`TABLE_LIST`]'s column of the schema a table is in.
const LIST_SCHEMA: u32 = 0;
/// [`TABLE_LIST`]'s column of the table's name.
const LIST_NAME: u32 = 1;
/// [`TABLE_LIST`]'s column of what the name is ([`TABLE_KIND`], `view`, `virtual`, ...).
const LIST_KIND: u32 = 2;
/// [`TABLE_LIST`]'s column that is 1 for a STRICT table.
const LIST_STRICT: u32 = 3;

/// A table's columns in order, hidden and generated ones included: the table's name bound to
/// [`XINFO_TABLE`], its schema to [`XINFO_SCHEMA`].
const TABLE_XINFO: &str =
    "select name, type, \"notnull\", pk, hidden from pragma_table_xinfo(?1, ?2) order by cid";
/// [`TABLE_XINFO`]'s placeholder of the table's name.
const XINFO_TABLE: c_int = 1;
/// [`TABLE_XINFO`]'s placeholder of the schema the table is in.
const XINFO_SCHEMA: c_int = 2;
/// [`TABLE_XINFO`]'s column of the column's name.
const XINFO_NAME: u32 = 0;
/// [`TABLE_XINFO`]'s column of the column's declared type.
const XINFO_TYPE: u32 = 1;
/// [`TABLE_XINFO`]'s column that is 1 for a `not null` column.
const XINFO_NOT_NULL: u32 = 2;
/// [`TABLE_XINFO`]'s column of the column's place in the primary key, from 1; 0 for none.
const XINFO_KEY: u32 = 3;
/// [`TABLE_XINFO`]'s column that is not 0 for a hidden or generated column.
const XINFO_HIDDEN: u32 = 4;

/// The schema a connection's own tables are in; an attached database is another.
const MAIN_SCHEMA: &str = "main";
/// What [`TABLE_LIST`] calls a table (not a view or a virtual table).
const TABLE_KIND: &str = "table";
/// The prefix of SQLite's own tables (`sqlite_schema`, `sqlite_sequence`), which a schema
/// never holds; SQLite reserves it without regard to case.
const SQLITE_PREFIX: &str = "sqlite_";
/// The other name a STRICT table takes for an integer column, beside [`ddl::SQLITE_INTEGER`].
const SQLITE_INT_ALIAS: &str = "int";
/// How a null is named in a message.
const NULL: &str = "null";
/// Placeholders are numbered in decimal: `?12` is placeholder twelve.
const DECIMAL_RADIX: usize = 10;

impl Connection {
    /// A new, empty database in memory.
    pub fn open_memory() -> Result<Connection, Error> {
        Connection::open_named(MEMORY_PATH_C, MEMORY_PATH, Target::Memory)
    }

    /// The database file at `path` (UTF-8, as blaze's paths are), read-write, created if absent,
    /// configured with blaze's file-backed defaults (`page_size = 16384`, `journal_mode = wal`,
    /// `synchronous = normal`, `mmap_size = 268435456`, `busy_timeout = 5000`,
    /// `temp_store = memory`, and 1 MiB `SQLITE_FCNTL_CHUNK_SIZE`).
    /// SQLite opens it itself through its default VFS: the file system is reached in place, not
    /// through a handed `Dir` capability (a bstd gap: a SQLite VFS over `Dir<ReadWrite>`).
    pub fn open(path: &str) -> Result<Connection, Error> {
        Connection::open_with(path, OpenOpts { .. })
    }

    /// The database file at `path` (UTF-8), opened with explicit [`OpenOpts`].
    pub fn open_with(path: &str, opts: OpenOpts) -> Result<Connection, Error> {
        // SQLite treats these names as requests for ephemeral databases.
        if path.is_empty() || path == MEMORY_PATH {
            return Err(Error::Open {
                path: Text::of(path),
                code: ffi::SQLITE_CANTOPEN,
                code_text: code_text(ffi::SQLITE_CANTOPEN),
                message: Text::of("a file-backed connection requires a persistent path"),
            });
        }
        let name = nul_terminated(path.as_bytes(), "a database path", path)?;
        Connection::open_named(
            name.as_c_str(),
            path,
            Target::File { mode: opts.mode, synchronous: opts.synchronous },
        )
    }

    /// Sets `PRAGMA synchronous` on this connection and verifies it took.
    pub fn set_synchronous(&self, synchronous: Synchronous) -> Result<(), Error> {
        let shown = self.db_path();
        self.apply_synchronous(synchronous, shown.as_str())
    }

    fn open_named(name: &CStr, shown: &str, target: Target) -> Result<Connection, Error> {
        let mut db: *mut ffi::sqlite3 = ptr::null_mut();
        let mode_flags = match target {
            Target::Memory | Target::File { mode: OpenMode::ReadWrite, .. } => {
                ffi::SQLITE_OPEN_READWRITE | ffi::SQLITE_OPEN_CREATE
            }
            Target::File { mode: OpenMode::ReadOnly, .. } => ffi::SQLITE_OPEN_READONLY,
        };
        let flags = mode_flags | ffi::SQLITE_OPEN_NOMUTEX | ffi::SQLITE_OPEN_EXRESCODE;
        // SAFETY: `name` is a `CStr`, NUL-terminated (the `# Invariants` of [`CStr`]); upheld by
        // `CString::new` in `nul_terminated` and by the literal in `MEMORY_PATH_C`.
        // It outlives the call, `db` is a valid place for the handle, and a null VFS name is
        // SQLite's default VFS.
        let code = unsafe { ffi::sqlite3_open_v2(name.as_ptr(), &mut db, flags, ptr::null()) };
        let Some(db) = NonNull::new(db) else {
            return Err(Error::Open {
                path: Text::of(shown),
                code,
                code_text: code_text(code),
                message: Text::of("SQLite could not allocate a handle"),
            });
        };
        // From here the handle closes on drop, also when the open failed: SQLite gives a handle
        // even then, and it must be closed.
        let connection = Connection { db };
        if code != ffi::SQLITE_OK {
            return Err(Error::Open {
                path: Text::of(shown),
                code,
                code_text: code_text(code),
                message: connection.message(),
            });
        }
        // The renderer quotes identifiers with double quotes. SQLite's legacy string
        // interpretation could turn a missing column in a predicate into a constant.
        for (option, name) in [
            (ffi::SQLITE_DBCONFIG_DQS_DML, "SQLITE_DBCONFIG_DQS_DML"),
            (ffi::SQLITE_DBCONFIG_DQS_DDL, "SQLITE_DBCONFIG_DQS_DDL"),
        ] {
            // SAFETY: The connection owns the live handle. Both options take a C int
            // (zero disables the option) and an optional int* for the resulting state.
            let code = unsafe {
                ffi::sqlite3_db_config(db.as_ptr(), option, 0_i32, ptr::null_mut::<c_int>())
            };
            if code != ffi::SQLITE_OK {
                return Err(connection.failure("sqlite3_db_config", code, name));
            }
        }
        connection.case_sensitive_like(shown)?;
        match target {
            Target::Memory => {}
            Target::File { mode: OpenMode::ReadOnly, .. } => {
                connection.configure_file_common(shown)?;
            }
            Target::File { mode: OpenMode::ReadWrite, synchronous } => {
                connection.configure_file_read_write(shown, synchronous)?;
            }
        }
        Ok(connection)
    }

    /// Non-mutating pragmas shared by all file-backed connections (both read-only and read-write).
    fn configure_file_common(&self, shown: &str) -> Result<(), Error> {
        self.apply_busy_timeout(shown)?;
        self.validate_page_size(shown)?;
        self.apply_mmap_size(shown)?;
        self.apply_temp_store(shown)?;
        Ok(())
    }

    /// Full file-backed configuration for read-write connections.
    ///
    /// Order matters: `busy_timeout` runs first so `journal_mode = wal` waits on lock contention;
    /// `page_size = 16384` runs before `journal_mode = wal` so newly created databases initialize
    /// page 1 with 16 KiB pages (on already-initialized databases, `page_size` is a harmless no-op).
    fn configure_file_read_write(&self, shown: &str, synchronous: Synchronous) -> Result<(), Error> {
        self.apply_busy_timeout(shown)?;
        self.apply_page_size(shown)?;
        self.validate_page_size(shown)?;
        self.apply_journal_mode_wal(shown)?;
        self.apply_synchronous(synchronous, shown)?;
        self.apply_mmap_size(shown)?;
        self.apply_temp_store(shown)?;
        self.apply_chunk_size(shown)?;
        Ok(())
    }

    /// Turns on case-sensitive `like`, before anything else runs on the connection, and reads
    /// it back: SQLite ignores a pragma it does not know without an error, so the setting is
    /// proven by `'A' like 'a'` being false, not taken from the pragma's silence.
    fn case_sensitive_like(&self, shown: &str) -> Result<(), Error> {
        let refuse =
            |what: Text| Error::Pragma { path: Text::of(shown), pragma: CASE_SENSITIVE_LIKE, what };
        if let Err(error) = self.execute_script(CASE_SENSITIVE_LIKE) {
            return Err(refuse(display(&error)));
        }
        match self.query_int(LIKE_PROBE)? {
            Some(0) => Ok(()),
            Some(got) => Err(refuse(display(&format_args!(
                "`{LIKE_PROBE}` is {got} after it, so `like` still ignores case"
            )))),
            None => Err(refuse(display(&format_args!("`{LIKE_PROBE}` gave no row")))),
        }
    }

    fn apply_busy_timeout(&self, shown: &str) -> Result<(), Error> {
        let refuse =
            |what: Text| Error::Pragma { path: Text::of(shown), pragma: BUSY_TIMEOUT, what };
        let got = self.query_int(BUSY_TIMEOUT).map_err(|error| refuse(display(&error)))?;
        match got {
            Some(BUSY_TIMEOUT_MS) => Ok(()),
            Some(other) => Err(refuse(display(&format_args!(
                "read back {other} ms instead of {BUSY_TIMEOUT_MS} ms"
            )))),
            None => Err(refuse(Text::of("gave no row"))),
        }
    }

    fn apply_page_size(&self, shown: &str) -> Result<(), Error> {
        self.execute_script(PAGE_SIZE).map_err(|error| Error::Pragma {
            path: Text::of(shown),
            pragma: PAGE_SIZE,
            what: display(&error),
        })
    }

    // An existing file can legitimately retain any SQLite page size.
    fn validate_page_size(&self, shown: &str) -> Result<(), Error> {
        let size = self.query_int(PAGE_SIZE_QUERY)?;
        match size {
            Some(n) if (512..=65_536).contains(&n) && n.count_ones() == 1 => Ok(()),
            Some(_) | None => Err(Error::Pragma {
                path: Text::of(shown),
                pragma: PAGE_SIZE_QUERY,
                what: display(&format_args!("invalid page size {size:?}")),
            }),
        }
    }

    fn apply_journal_mode_wal(&self, shown: &str) -> Result<(), Error> {
        let refuse =
            |what: Text| Error::Pragma { path: Text::of(shown), pragma: JOURNAL_MODE_WAL, what };
        let got = self.query_text(JOURNAL_MODE_WAL).map_err(|error| refuse(display(&error)))?;
        match got {
            Some(mode) if mode.eq_ignore_ascii_case(WAL_MODE) => Ok(()),
            Some(mode) => Err(refuse(display(&format_args!(
                "SQLite kept journal_mode `{mode}` instead of `{WAL_MODE}`"
            )))),
            None => Err(refuse(Text::of("gave no row"))),
        }
    }

    fn apply_synchronous(&self, synchronous: Synchronous, shown: &str) -> Result<(), Error> {
        let pragma = synchronous.pragma();
        let refuse = |what: Text| Error::Pragma { path: Text::of(shown), pragma, what };
        if let Err(error) = self.execute_script(pragma) {
            return Err(refuse(display(&error)));
        }
        let got = self.query_int(SYNCHRONOUS_QUERY).map_err(|error| refuse(display(&error)))?;
        let want = synchronous.code();
        match got {
            Some(value) if value == want => Ok(()),
            Some(other) => Err(refuse(display(&format_args!(
                "`{SYNCHRONOUS_QUERY}` read back {other} instead of {want}"
            )))),
            None => Err(refuse(display(&format_args!("`{SYNCHRONOUS_QUERY}` gave no row")))),
        }
    }

    fn apply_mmap_size(&self, shown: &str) -> Result<(), Error> {
        let refuse = |what: Text| Error::Pragma { path: Text::of(shown), pragma: MMAP_SIZE, what };
        let got = self.query_int(MMAP_SIZE).map_err(|error| refuse(display(&error)))?;
        if let Some(size) = got.filter(|size| *size < 0) {
            return Err(refuse(display(&format_args!("read back negative mmap_size {size}"))));
        }
        Ok(())
    }

    fn apply_temp_store(&self, shown: &str) -> Result<(), Error> {
        let refuse =
            |what: Text| Error::Pragma { path: Text::of(shown), pragma: TEMP_STORE_MEMORY, what };
        if let Err(error) = self.execute_script(TEMP_STORE_MEMORY) {
            return Err(refuse(display(&error)));
        }
        let got = self.query_int(TEMP_STORE_QUERY).map_err(|error| refuse(display(&error)))?;
        match got {
            Some(TEMP_STORE_MEMORY_CODE) => Ok(()),
            Some(other) => Err(refuse(display(&format_args!(
                "`{TEMP_STORE_QUERY}` read back {other} instead of {TEMP_STORE_MEMORY_CODE}"
            )))),
            None => Err(refuse(display(&format_args!("`{TEMP_STORE_QUERY}` gave no row")))),
        }
    }

    fn apply_chunk_size(&self, shown: &str) -> Result<(), Error> {
        let mut chunk_size = CHUNK_SIZE_BYTES;
        // SAFETY: `Connection::db` is open (the `# Invariants` of [`Connection`]); upheld by
        // `Connection::open_named`. `MAIN_SCHEMA_C` is a static NUL-terminated C string, and
        // `chunk_size` is a valid `c_int` as `SQLITE_FCNTL_CHUNK_SIZE` specifies.
        let code = unsafe {
            ffi::sqlite3_file_control(
                self.db.as_ptr(),
                MAIN_SCHEMA_C.as_ptr(),
                ffi::SQLITE_FCNTL_CHUNK_SIZE,
                ptr::from_mut(&mut chunk_size).cast(),
            )
        };
        if code != ffi::SQLITE_OK {
            return Err(Error::Pragma {
                path: Text::of(shown),
                pragma: CHUNK_SIZE_LABEL,
                what: display(&format_args!(
                    "sqlite3_file_control returned {code} ({})",
                    Lossy(code_text(code).to_bytes())
                )),
            });
        }
        Ok(())
    }

    /// Runs a single-column integer query (used for pragma verification and tests),
    /// stepping it to completion so any finalization error is reported.
    pub(crate) fn query_int(&self, sql: &str) -> Result<Option<i64>, Error> {
        let mut raw = Raw::prepare(self, Text::of(sql), 0)?;
        if !raw.step()? {
            return Ok(None);
        }
        let value = raw.integer_at(0)?;
        while raw.step()? {}
        Ok(Some(value))
    }

    /// Runs a single-column text query (used for pragma verification and tests),
    /// stepping it to completion so any finalization error is reported.
    pub(crate) fn query_text(&self, sql: &str) -> Result<Option<Text>, Error> {
        let mut raw = Raw::prepare(self, Text::of(sql), 0)?;
        if !raw.step()? {
            return Ok(None);
        }
        let value = Text::of(raw.text_at(0)?);
        while raw.step()? {}
        Ok(Some(value))
    }

    /// Path of the `main` database as SQLite knows it, or `":memory:"` when unnamed.
    fn db_path(&self) -> Text {
        // SAFETY: `Connection::db` is open (the `# Invariants` of [`Connection`]); upheld by
        // `Connection::open_named`. `MAIN_SCHEMA_C` is a static NUL-terminated C string.
        let raw = unsafe { ffi::sqlite3_db_filename(self.db.as_ptr(), MAIN_SCHEMA_C.as_ptr()) };
        // SAFETY: `sqlite3_db_filename` returns null or a NUL-terminated string SQLite keeps
        // valid until the connection closes, copied here before any other call on it, as
        // [`c_text`] asks.
        let path = unsafe { c_text(raw) };
        match path {
            Some(path) if !path.to_bytes().is_empty() => Text::lossy(path.to_bytes()),
            Some(_) | None => Text::of(MEMORY_PATH),
        }
    }

    /// Runs `create table` (blaze_sql::ddl, Backend::Sqlite) for every table of `schema`, all
    /// in one transaction: either every table is created or none is.
    pub fn create(&self, schema: &Schema<'_>) -> Result<(), Error> {
        let mut script = Script { text: Text::empty(), failure: None };
        for table in schema.tables {
            if table.name.len() > MAX_SQL_BYTES {
                return Err(Error::Limit { what: "a table name", max_bytes: MAX_SQL_BYTES });
            }
            if let Err(source) = ddl::create_table(table, Backend::Sqlite, &mut script) {
                return Err(script.failure.unwrap_or_else(|| Error::Ddl {
                    table: Text::of(table.name),
                    source,
                }));
            }
            script.append(";\n")?;
        }
        script.append("commit;")?;
        // Validate and allocate the whole script before opening the transaction.
        // Rollback uses a static C string even if executing the DDL runs out of memory.
        let text = nul_terminated(script.text.as_bytes(), "a script", &script.text)?;
        // Only a successful BEGIN gives us a transaction to roll back. A nested
        // BEGIN fails while leaving the caller's transaction open.
        self.execute_script("begin;")?;
        let Err(create) = self.execute_c_script(&text, &script.text) else {
            return Ok(());
        };
        // SAFETY: `Connection::db` is open (the `# Invariants` of [`Connection`]); upheld by
        // `Connection::open_named`. The call only reads the handle's state.
        let in_transaction = unsafe { ffi::sqlite3_get_autocommit(self.db.as_ptr()) } == 0;
        if !in_transaction {
            return Err(create);
        }
        if let Err(rollback) = self.execute_c_script(c"rollback;", "rollback;") {
            return Err(Error::Rollback {
                create: heap::boxed(create),
                rollback: heap::boxed(rollback),
            });
        }
        Err(create)
    }

    /// Runs `sql`, every statement in it, with nothing bound and no rows read. Only
    /// [`Connection::create`], the open and the tests call it: no text decided at run time
    /// reaches it.
    pub(crate) fn execute_script(&self, sql: &str) -> Result<(), Error> {
        let text = nul_terminated(sql.as_bytes(), "a script", sql)?;
        self.execute_c_script(&text, sql)
    }

    fn execute_c_script(&self, text: &CStr, sql: &str) -> Result<(), Error> {
        // SAFETY: `Connection::db` is open (the `# Invariants` of [`Connection`]); upheld by
        // `Connection::open_named`. `text` is NUL-terminated and outlives the call; with no
        // callback the callback argument is never read; a null error out-pointer makes SQLite
        // keep the message on the handle, where `failure` reads it.
        let code = unsafe {
            ffi::sqlite3_exec(
                self.db.as_ptr(),
                text.as_ptr(),
                None,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        };
        if code != ffi::SQLITE_OK {
            return Err(self.failure("sqlite3_exec", code, sql));
        }
        Ok(())
    }

    /// The database's tables equal `schema`: names, column names in order, storage, not null,
    /// primary key, and each table is STRICT. Else an error naming the first difference: the
    /// schema's tables in order, then any table the database has and the schema lacks. Names
    /// match without regard to ASCII case, as SQLite's and the schema's do.
    ///
    /// A Boolean column's `check (.. in (0, 1))` is not read back; [`Statement::column`]
    /// refuses any other integer in it.
    pub fn verify(&self, schema: &Schema<'_>) -> Result<(), Error> {
        let mut tables = HashMap::new();
        self.tables(&mut tables)?;
        for table in schema.tables {
            let refuse =
                |difference| Error::Schema(SchemaError { table: Text::of(table.name), difference });
            let Some(found) = tables.get_mut(&table.name.to_ascii_lowercase()) else {
                return Err(refuse(SchemaDifference::Missing));
            };
            found.matched = true;
            if found.kind != TABLE_KIND {
                return Err(refuse(SchemaDifference::NotATable { kind: found.kind.copy() }));
            }
            if !found.strict {
                return Err(refuse(SchemaDifference::NotStrict));
            }
            let mut columns = heap::list(0);
            self.columns(table.name, &mut columns)?;
            compare_columns(table, &columns).map_err(refuse)?;
        }
        // Keep SQLite's binary name order for diagnostics without sorting the entire list.
        if let Some(extra) = tables
            .into_values()
            .filter(|found| !found.matched && found.kind == TABLE_KIND)
            .min_by(|a, b| a.name.as_str().cmp(b.name.as_str()))
        {
            return Err(Error::Schema(SchemaError {
                table: extra.name,
                difference: SchemaDifference::Extra,
            }));
        }
        Ok(())
    }

    /// Index main's tables and views by SQLite's ASCII-insensitive names.
    fn tables(&self, into: &mut HashMap<String, DbTable>) -> Result<(), Error> {
        let mut raw = Raw::prepare(self, Text::of(TABLE_LIST), 0)?;
        while raw.step()? {
            if raw.text_at(LIST_SCHEMA)? != MAIN_SCHEMA {
                continue;
            }
            let name = raw.text_at(LIST_NAME)?;
            if name
                .get(..SQLITE_PREFIX.len())
                .is_some_and(|prefix| prefix.eq_ignore_ascii_case(SQLITE_PREFIX))
            {
                continue;
            }
            into.entry(name.to_ascii_lowercase()).or_insert(DbTable {
                name: Text::of(name),
                kind: Text::of(raw.text_at(LIST_KIND)?),
                strict: raw.integer_at(LIST_STRICT)? != 0,
                matched: false,
            });
        }
        Ok(())
    }

    /// Pushes onto `into` the columns of `main`'s table `table`, in order, hidden and
    /// generated ones included.
    fn columns(&self, table: &str, into: &mut Vec<DbColumn, Global>) -> Result<(), Error> {
        let mut raw = Raw::prepare(self, Text::of(TABLE_XINFO), 0)?;
        raw.bind(XINFO_TABLE, ValueRef::Text(table))?;
        raw.bind(XINFO_SCHEMA, ValueRef::Text(MAIN_SCHEMA))?;
        while raw.step()? {
            into.push(DbColumn {
                name: Text::of(raw.text_at(XINFO_NAME)?),
                declared: Text::of(raw.text_at(XINFO_TYPE)?),
                not_null: raw.integer_at(XINFO_NOT_NULL)? != 0,
                key: raw.integer_at(XINFO_KEY)?,
                hidden: raw.integer_at(XINFO_HIDDEN)? != 0,
            });
        }
        Ok(())
    }

    /// Renders `checked` (Backend::Sqlite), prepares it, and compares what SQLite says with the
    /// description: placeholders, result columns and their names, and that the text is one
    /// statement with nothing after it.
    pub fn prepare<'c, A: Allocator + Copy>(
        &'c self,
        checked: &Checked<'_, A>,
        list_lens: &[u32],
    ) -> Result<Statement<'c>, Error> {
        let Rendered { text, slots } = render::render(checked, Backend::Sqlite, list_lens, Global)
            .map_err(|error| Error::Render(display(&error)))?;
        let text = Text::from_utf8(text).map_err(|(bytes, source)| {
            Error::Prepare(PrepareError {
                statement: Text::lossy(&bytes),
                difference: PrepareDifference::NotUtf8 { source },
            })
        })?;
        let raw = Raw::prepare(self, text, ffi::SQLITE_PREPARE_PERSISTENT)?;
        let refuse =
            |difference| Error::Prepare(PrepareError { statement: raw.text.copy(), difference });

        let description = checked.description();
        let mut params = heap::list(description.params.len());
        for param in description.params.iter() {
            params.push(Shape {
                name: Text::of(param.name),
                expected: Expected { storage: param.ty.storage, nullable: param.ty.nullable },
            });
        }
        let rows: &[_] = match &description.returns {
            Returns::Rows(rows) => rows,
            Returns::Count => &[],
        };
        let mut columns = heap::list(rows.len());
        for column in rows.iter() {
            columns.push(Shape {
                name: Text::of(column.name),
                expected: Expected { storage: column.ty.storage, nullable: column.ty.nullable },
            });
        }

        let stmt = raw.stmt.as_ptr();
        for (placeholder, slot) in (1usize..).zip(slots.iter()) {
            match *slot {
                Slot::Scalar { param } | Slot::ListItem { param, .. } => {
                    if idx(param) >= params.len() {
                        return Err(refuse(PrepareDifference::SlotParam {
                            placeholder,
                            param,
                            params: params.len(),
                        }));
                    }
                }
                Slot::Array { .. } => {
                    return Err(refuse(PrepareDifference::ArraySlot { placeholder }));
                }
            }
        }
        // SAFETY: `Raw::stmt` is live (the `# Invariants` of [`Raw`]); upheld by
        // `Raw::prepare`.
        let sqlite_params = unsafe { ffi::sqlite3_bind_parameter_count(stmt) };
        if i128::from(sqlite_params) != slots.len().widen_to::<i128>() {
            return Err(refuse(PrepareDifference::ParameterCount {
                sqlite: sqlite_params,
                slots: slots.len(),
            }));
        }
        for (k, placeholder) in (1..=sqlite_params).zip(1usize..) {
            // SAFETY: `Raw::stmt` is live (the `# Invariants` of [`Raw`]); upheld by
            // `Raw::prepare`. `k` is within 1..=sqlite3_bind_parameter_count; the name, when
            // there is one, is a NUL-terminated string the statement owns, read here before
            // any other call on it, as [`c_text`] asks.
            let name = unsafe { c_text(ffi::sqlite3_bind_parameter_name(stmt, k)) };
            let name = name.map(CStr::to_bytes);
            if !name.is_some_and(|name| is_placeholder(name, placeholder)) {
                return Err(refuse(PrepareDifference::PlaceholderName {
                    placeholder,
                    sqlite: name.map(Text::lossy),
                }));
            }
        }
        // SAFETY: `Raw::stmt` is live (the `# Invariants` of [`Raw`]); upheld by
        // `Raw::prepare`.
        let sqlite_columns = unsafe { ffi::sqlite3_column_count(stmt) };
        if i128::from(sqlite_columns) != columns.len().widen_to::<i128>() {
            return Err(refuse(PrepareDifference::ColumnCount {
                sqlite: sqlite_columns,
                description: columns.len(),
            }));
        }
        for (index, (at, column)) in (0..sqlite_columns).zip(columns.iter().enumerate()) {
            // SAFETY: `Raw::stmt` is live (the `# Invariants` of [`Raw`]); upheld by
            // `Raw::prepare`. `index` is below sqlite3_column_count; the name is a
            // NUL-terminated string the statement owns, read here before any other call on it,
            // as [`c_text`] asks.
            let name = unsafe { c_text(ffi::sqlite3_column_name(stmt, index)) };
            let Some(name) = name else {
                return Err(self.failure("sqlite3_column_name", ffi::SQLITE_NOMEM, &raw.text));
            };
            if name.to_bytes() != column.name.as_bytes() {
                return Err(refuse(PrepareDifference::ColumnName {
                    index: at,
                    sqlite: Text::lossy(name.to_bytes()),
                    description: column.name.copy(),
                }));
            }
        }

        let mut bound = heap::list(slots.len());
        bound.resize(slots.len(), Binding::default());
        Ok(Statement {
            raw,
            slots: slots.into_boxed_slice(),
            params: params.into_boxed_slice(),
            columns: columns.into_boxed_slice(),
            bound,
            bound_bytes: 0,
            state: State::Ready,
        })
    }

    /// SQLite's message for the last failure on this handle.
    fn message(&self) -> Text {
        // SAFETY: `Connection::db` is open (the `# Invariants` of [`Connection`]); upheld by
        // `Connection::open_named`. The message is a NUL-terminated string SQLite owns until
        // the next call on the handle, copied here before any, as [`c_text`] asks.
        let text = unsafe { c_text(ffi::sqlite3_errmsg(self.db.as_ptr())) };
        match text {
            Some(text) => Text::lossy(text.to_bytes()),
            None => Text::of("(SQLite gave no message)"),
        }
    }

    fn failure(&self, call: &'static str, code: c_int, statement: &str) -> Error {
        Error::Sqlite {
            call,
            code,
            code_text: code_text(code),
            message: self.message(),
            statement: Text::of(statement),
        }
    }
}

impl Drop for Connection {
    #[blaze::nopanic]
    fn drop(&mut self) {
        // SAFETY: `Connection::db` is open and closed only here (the `# Invariants` of
        // [`Connection`]); upheld by `Connection::open_named`. No statement remains accessible.
        // A forgotten statement can cause SQLITE_BUSY, leaving the handle allocated. Even
        // close_v2 would wait for that statement's missing finalize.
        let _ = unsafe { ffi::sqlite3_close(self.db.as_ptr()) };
    }
}

/// A row of `pragma_table_list`.
struct DbTable {
    name: Text,
    kind: Text,
    strict: bool,
    matched: bool,
}

/// A row of `pragma_table_xinfo`.
struct DbColumn {
    name: Text,
    declared: Text,
    not_null: bool,
    /// The column's place in the primary key, from 1; 0 for none.
    key: i64,
    hidden: bool,
}

fn compare_columns(table: &Table<'_>, found: &[DbColumn]) -> Result<(), SchemaDifference> {
    let mut key_places = 1..=u32::MAX;
    for (at, column) in table.columns.iter().enumerate() {
        let schema_key = if column.primary_key {
            // SQLite counts columns in a C int, so it cannot contain a key this wide.
            key_places.next().ok_or_else(|| SchemaDifference::MissingColumn {
                column: Text::of(column.name),
            })?
        } else {
            0
        };
        let named = |found: &DbColumn| found.name.eq_ignore_ascii_case(column.name);
        let Some(here) = found.get(at).filter(|here| named(*here)) else {
            return Err(match found.iter().position(named) {
                Some(database_at) => SchemaDifference::ColumnAt {
                    column: Text::of(column.name),
                    schema_at: at,
                    database_at,
                },
                None => SchemaDifference::MissingColumn { column: Text::of(column.name) },
            });
        };
        if here.hidden {
            return Err(SchemaDifference::Generated { column: Text::of(column.name) });
        }
        if !declares(column.storage, &here.declared) {
            return Err(SchemaDifference::Storage(DeclaredType {
                column: Text::of(column.name),
                expected: column.storage,
                declared: here.declared.copy(),
            }));
        }
        if here.not_null == column.nullable {
            return Err(SchemaDifference::Nullability {
                column: Text::of(column.name),
                nullable_in_schema: column.nullable,
            });
        }
        if here.key != i64::from(schema_key) {
            return Err(SchemaDifference::PrimaryKey {
                column: Text::of(column.name),
                schema: schema_key,
                database: here.key,
            });
        }
    }
    if let Some(extra) = found.get(table.columns.len()) {
        return Err(SchemaDifference::ExtraColumn { column: extra.name.copy() });
    }
    Ok(())
}

/// A STRICT table's declared type stores `storage`: the type `create table` writes for it
/// ([`ddl::type_name`]), and for an integer (and a Boolean, kept as one) also `int`; without
/// regard to ASCII case, as SQLite may answer it in another case than it was written in.
fn declares(storage: Storage, declared: &str) -> bool {
    let name = ddl::type_name(storage, Backend::Sqlite);
    declared.eq_ignore_ascii_case(name)
        || (name == ddl::SQLITE_INTEGER && declared.eq_ignore_ascii_case(SQLITE_INT_ALIAS))
}

impl<'c> Raw<'c> {
    /// Prepares `text`, which must be exactly one statement.
    fn prepare(connection: &'c Connection, text: Text, flags: c_uint) -> Result<Raw<'c>, Error> {
        if text.len() > MAX_SQL_BYTES {
            return Err(Error::Limit { what: "SQL statement", max_bytes: MAX_SQL_BYTES });
        }
        let Ok(length) = c_int::try_from(text.len()) else {
            let bytes = text.len();
            return Err(Error::Prepare(PrepareError {
                statement: text,
                difference: PrepareDifference::TooLong { bytes },
            }));
        };
        // SQLite stops at NUL even with an explicit length. Some pragmas take
        // effect during prepare, before we can inspect the unconsumed tail.
        if let Some(at) = text.as_bytes().iter().position(|byte| *byte == 0) {
            return Err(Error::Nul { what: "a statement", text, at });
        }
        let start = input_ptr(text.as_bytes()).cast::<c_char>();
        let mut stmt: *mut ffi::sqlite3_stmt = ptr::null_mut();
        let mut tail: *const c_char = ptr::null();
        // SAFETY: `Connection::db` is open (the `# Invariants` of [`Connection`]); upheld by
        // `Connection::open_named`. `start` points at `length` bytes of `text`, which outlives
        // the call (SQLite reads no further than `length`, nor past a NUL); `stmt` and `tail`
        // are valid places for SQLite's answers.
        let code = unsafe {
            ffi::sqlite3_prepare_v3(
                connection.db.as_ptr(),
                start,
                length,
                flags,
                &mut stmt,
                &mut tail,
            )
        };
        if code != ffi::SQLITE_OK {
            // On failure SQLite sets `stmt` to null: nothing to finalize.
            return Err(connection.failure("sqlite3_prepare_v3", code, &text));
        }
        let Some(stmt) = NonNull::new(stmt) else {
            return Err(Error::Prepare(PrepareError {
                statement: text,
                difference: PrepareDifference::NoStatement,
            }));
        };
        // From here the statement is finalized on drop.
        let raw = Raw { stmt, connection, text };
        // `tail` points into `text`, just past the first statement; compared as addresses.
        let used = tail.addr().checked_sub(start.addr());
        let rest = used.and_then(|used| raw.text.get(used..));
        match rest {
            Some("") => Ok(raw),
            Some(rest) => Err(Error::Prepare(PrepareError {
                statement: raw.text.copy(),
                difference: PrepareDifference::Tail { rest: Text::of(rest) },
            })),
            None => Err(Error::Prepare(PrepareError {
                statement: raw.text.copy(),
                difference: PrepareDifference::Tail {
                    rest: Text::of("(SQLite's tail is outside the text)"),
                },
            })),
        }
    }

    /// One step: `true` on a row, `false` when done.
    fn step(&mut self) -> Result<bool, Error> {
        // SAFETY: `Raw::stmt` is live (the `# Invariants` of [`Raw`]); upheld by
        // `Raw::prepare`. It is stepped by one thread: `Connection` is not `Sync`.
        let code = unsafe { ffi::sqlite3_step(self.stmt.as_ptr()) };
        match code {
            ffi::SQLITE_ROW => {
                // Charge SQLite's actual cells, even when a view or automatic
                // reprepare gives a different width or storage than described.
                let mut total = 0;
                for index in 0..self.row_width()? {
                    match self.value(index)? {
                        RawValue::Text(bytes) | RawValue::Blob(bytes) => {
                            total = payload_bytes(total, 0, bytes.len())?;
                        }
                        RawValue::Integer(_) | RawValue::Null | RawValue::Real(_) => {}
                    }
                }
                Ok(true)
            }
            ffi::SQLITE_DONE => Ok(false),
            code => Err(self.connection.failure("sqlite3_step", code, &self.text)),
        }
    }

    /// Binds `value` to placeholder `k`, with no check against a description.
    fn bind(&mut self, k: c_int, value: ValueRef<'_>) -> Result<(), Error> {
        let stmt = self.stmt.as_ptr();
        // SAFETY: `Raw::stmt` is live (the `# Invariants` of [`Raw`]); upheld by
        // `Raw::prepare`. It is not mid-step (the callers bind only before the first step);
        // SQLite answers SQLITE_RANGE for a `k` outside its placeholders. A text's or a blob's
        // pointer is valid for its length for the call, never null (input_ptr supplies a
        // static byte for empty values, so they bind as empty, not as null), and
        // SQLITE_TRANSIENT makes SQLite copy the bytes before it returns.
        let code = unsafe {
            match value {
                ValueRef::Null => ffi::sqlite3_bind_null(stmt, k),
                ValueRef::Boolean(value) => ffi::sqlite3_bind_int64(stmt, k, i64::from(value)),
                ValueRef::Integer(value) => ffi::sqlite3_bind_int64(stmt, k, value),
                ValueRef::Real(value) => ffi::sqlite3_bind_double(stmt, k, value),
                ValueRef::Text(text) => ffi::sqlite3_bind_text64(
                    stmt,
                    k,
                    input_ptr(text.as_bytes()).cast::<c_char>(),
                    text.len().widen_to::<u64>(),
                    ffi::SQLITE_TRANSIENT(),
                    u8::try_from(ffi::SQLITE_UTF8).map_err(|source| Error::Range {
                        statement: self.text.copy(),
                        what: "the SQLITE_UTF8 encoding",
                        value: i128::from(ffi::SQLITE_UTF8),
                        source,
                    })?,
                ),
                ValueRef::Blob(bytes) => ffi::sqlite3_bind_blob64(
                    stmt,
                    k,
                    input_ptr(bytes).cast(),
                    bytes.len().widen_to::<u64>(),
                    ffi::SQLITE_TRANSIENT(),
                ),
            }
        };
        if code != ffi::SQLITE_OK {
            return Err(self.connection.failure("sqlite3_bind", code, &self.text));
        }
        Ok(())
    }

    fn row_width(&self) -> Result<u32, Error> {
        let stmt = self.stmt.as_ptr();
        // SAFETY: Raw owns a live statement. data_count returns zero off a row and reflects
        // the current width even if SQLite automatically recompiled the statement on step.
        let count = unsafe { ffi::sqlite3_data_count(stmt) };
        u32::try_from(count).map_err(|source| Error::Range {
            statement: self.text.copy(),
            what: "the current row width",
            value: i128::from(count),
            source,
        })
    }

    /// Column `index` of the current row as SQLite holds it.
    fn value(&self, index: u32) -> Result<RawValue<'_>, Error> {
        let at = c_int::try_from(index).map_err(|source| Error::Range {
            statement: self.text.copy(),
            what: "a column index",
            value: i128::from(index),
            source,
        })?;
        let stmt = self.stmt.as_ptr();
        let count = self.row_width()?;
        if index >= count {
            return Err(Error::NoColumn {
                statement: self.text.copy(),
                index: idx(index),
                width: idx(count),
            });
        }
        // SAFETY: 0 <= at < count, so a row exists and the column is in bounds. Stepping,
        // resetting or finalizing this statement requires exclusive access.
        let class = unsafe { ffi::sqlite3_column_type(stmt, at) };
        match class {
            ffi::SQLITE_NULL => Ok(RawValue::Null),
            ffi::SQLITE_INTEGER => {
                // SAFETY: `Raw::stmt` is live and on a row (the `# Invariants` of [`Raw`]);
                // upheld above. The value is an integer, read as one.
                let value = unsafe { ffi::sqlite3_column_int64(stmt, at) };
                Ok(RawValue::Integer(value))
            }
            ffi::SQLITE_FLOAT => {
                // SAFETY: `Raw::stmt` is live and on a row (the `# Invariants` of [`Raw`]);
                // upheld above. The value is a real, read as one.
                let value = unsafe { ffi::sqlite3_column_double(stmt, at) };
                Ok(RawValue::Real(value))
            }
            ffi::SQLITE_TEXT => {
                // SAFETY: `Raw::stmt` is live and on a row (the `# Invariants` of [`Raw`]);
                // upheld above. The value is text, read as text.
                let data = unsafe { ffi::sqlite3_column_text(stmt, at) };
                // Even empty TEXT has a terminator. Check before the length
                // call can retry a failed conversion and change the error.
                if data.is_null() {
                    return Err(self.connection.failure(
                        "sqlite3_column_text",
                        ffi::SQLITE_NOMEM,
                        &self.text,
                    ));
                }
                // SAFETY: The same row and column remain live and the text is already UTF-8.
                let length = unsafe { ffi::sqlite3_column_bytes(stmt, at) };
                // SAFETY: The UTF-8 pointer and its byte count describe the same live cell.
                let bytes = unsafe { self.bytes(data, length, "sqlite3_column_text") }?;
                Ok(RawValue::Text(bytes))
            }
            ffi::SQLITE_BLOB => {
                // SAFETY: `Raw::stmt` is live and on a row (the `# Invariants` of [`Raw`]);
                // upheld above. The value is a blob, read as one.
                let data = unsafe { ffi::sqlite3_column_blob(stmt, at) };
                // A null blob pointer can also mean materialization failed.
                // Read the live connection's error before another column call.
                if data.is_null()
                    // SAFETY: `Raw` borrows the open connection for the statement's lifetime.
                    && unsafe { ffi::sqlite3_errcode(self.connection.db.as_ptr()) }
                        == ffi::SQLITE_NOMEM
                {
                    return Err(self.connection.failure(
                        "sqlite3_column_blob",
                        ffi::SQLITE_NOMEM,
                        &self.text,
                    ));
                }
                // SAFETY: The same row and column remain live and the blob needs no conversion.
                let length = unsafe { ffi::sqlite3_column_bytes(stmt, at) };
                // SAFETY: The blob pointer and its byte count describe the same live cell.
                let bytes = unsafe { self.bytes(data.cast(), length, "sqlite3_column_blob") }?;
                Ok(RawValue::Blob(bytes))
            }
            class => Err(Error::StorageClass {
                statement: self.text.copy(),
                index: idx(index),
                class,
            }),
        }
    }

    /// The `length` bytes at `data`, which SQLite gave for a column of the current row.
    ///
    /// # Safety
    /// For non-null `data` and positive `length`, the pointer must identify that many
    /// initialized bytes in a single SQLite allocation for this statement's current row.
    /// Obtain the pointer in the cell's own storage class before asking for its byte count.
    unsafe fn bytes(
        &self,
        data: *const u8,
        length: c_int,
        call: &'static str,
    ) -> Result<&[u8], Error> {
        let Ok(length) = usize::try_from(length) else {
            return Err(self.connection.failure(call, ffi::SQLITE_MISUSE, &self.text));
        };
        payload_bytes(0, 0, length)?;
        isize::try_from(length).map_err(|source| Error::Range {
            statement: self.text.copy(),
            what: "a column byte length",
            value: length.widen_to::<i128>(),
            source,
        })?;
        if length == 0 {
            // SQLite gives a null pointer for an empty blob.
            return Ok(&[]);
        }
        if data.is_null() {
            // A null pointer for a value that is not empty is SQLite out of memory.
            return Err(self.connection.failure(call, ffi::SQLITE_NOMEM, &self.text));
        }
        // SAFETY: The caller supplies one initialized cell, non-null above, aligned for u8.
        // The byte count fits isize as checked above.
        // SQLite keeps these `length` bytes valid until the statement steps,
        // resets or is finalized, or the column is read as another type. Stepping and resetting
        // take `&mut` of the statement and finalizing is its drop, so none happens while the
        // `&self` this slice borrows lives; and a column is only ever read in its own storage
        // class (text as text, a blob as a blob), so it is never converted.
        Ok(unsafe { core::slice::from_raw_parts(data, length) })
    }

    /// Column `index` of the current row, which must be text. For the driver's own queries.
    fn text_at(&self, index: u32) -> Result<&str, Error> {
        match self.value(index)? {
            RawValue::Text(bytes) => core::str::from_utf8(bytes).map_err(|source| Error::NotUtf8 {
                statement: self.text.copy(),
                column: Text::empty(),
                index: idx(index),
                source,
            }),
            found @ (RawValue::Null
            | RawValue::Integer(_)
            | RawValue::Real(_)
            | RawValue::Blob(_)) => Err(self.internal_type(index, Storage::Text, found.found())),
        }
    }

    /// Column `index` of the current row, which must be an integer. For the driver's own
    /// queries.
    fn integer_at(&self, index: u32) -> Result<i64, Error> {
        match self.value(index)? {
            RawValue::Integer(value) => Ok(value),
            found
            @ (RawValue::Null | RawValue::Real(_) | RawValue::Text(_) | RawValue::Blob(_)) => {
                Err(self.internal_type(index, Storage::Integer, found.found()))
            }
        }
    }

    fn internal_type(&self, index: u32, storage: Storage, got: Found) -> Error {
        Error::ColumnType(ColumnTypeError {
            statement: self.text.copy(),
            column: Text::empty(),
            index: idx(index),
            expected: Expected { storage, nullable: false },
            got,
        })
    }
}

impl Drop for Raw<'_> {
    #[blaze::nopanic]
    fn drop(&mut self) {
        // SAFETY: `Raw::stmt` is live and finalized only here (the `# Invariants` of [`Raw`]);
        // upheld by `Raw::prepare`. Its answer repeats the last step's failure, which that
        // step already returned.
        let _ = unsafe { ffi::sqlite3_finalize(self.stmt.as_ptr()) };
    }
}

impl Statement<'_> {
    /// What binds to each placeholder: `slots()[k - 1]` to placeholder `k`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn slots(&self) -> &[Slot] {
        &self.slots
    }

    /// Binds placeholder `k` (from 1). Text and blobs are copied by SQLite (SQLITE_TRANSIENT).
    /// The value must be of the parameter's storage, null only where it is nullable, and not a
    /// NaN; only before the first step (after [`Statement::reset`]). A failed rebind
    /// leaves the placeholder unbound until a successful bind.
    pub fn bind(&mut self, k: u32, value: ValueRef<'_>) -> Result<(), Error> {
        if self.state != State::Ready {
            return Err(self.state_error(core::any::type_name_of_val(&Self::bind)));
        }
        let placeholder = idx(k);
        let no_placeholder = || Error::NoPlaceholder {
            statement: self.raw.text.copy(),
            placeholder,
            count: self.slots.len(),
        };
        let Some(at) = placeholder.checked_sub(1) else {
            return Err(no_placeholder());
        };
        let Some(slot) = self.slots.get(at) else {
            return Err(no_placeholder());
        };
        let Some(bound) = self.bound.get_mut(at) else {
            return Err(no_placeholder());
        };
        // SQLite may discard an old binding even when the replacement fails.
        bound.ready = false;
        let Ok(k_c) = c_int::try_from(k) else {
            return Err(no_placeholder());
        };
        let param = match *slot {
            Slot::Scalar { param } | Slot::ListItem { param, .. } => param,
            Slot::Array { .. } => {
                return Err(Error::Prepare(PrepareError {
                    statement: self.raw.text.copy(),
                    difference: PrepareDifference::ArraySlot { placeholder },
                }));
            }
        };
        let Some(shape) = self.params.get(idx(param)) else {
            return Err(Error::Prepare(PrepareError {
                statement: self.raw.text.copy(),
                difference: PrepareDifference::SlotParam {
                    placeholder,
                    param,
                    params: self.params.len(),
                },
            }));
        };
        let admitted = value
            .storage()
            .map_or(shape.expected.nullable, |storage| storage == shape.expected.storage);
        if !admitted {
            return Err(Error::BindType {
                statement: self.raw.text.copy(),
                placeholder,
                param: shape.name.copy(),
                expected: shape.expected,
                got: value.storage(),
            });
        }
        if matches!(value, ValueRef::Real(real) if real.is_nan()) {
            return Err(Error::BindNan {
                statement: self.raw.text.copy(),
                placeholder,
                param: shape.name.copy(),
            });
        }
        let bytes = match value {
            ValueRef::Text(text) => text.len(),
            ValueRef::Blob(blob) => blob.len(),
            ValueRef::Null | ValueRef::Integer(_) | ValueRef::Real(_) | ValueRef::Boolean(_) => 0,
        };
        let total = payload_bytes(self.bound_bytes, bound.bytes, bytes)?;
        self.raw.bind(k_c, value)?;
        self.bound_bytes = total;
        *bound = Binding { ready: true, bytes };
        Ok(())
    }

    /// The next row, or the end. The first step needs every placeholder bound; a step after
    /// `Done` or a failure needs a [`Statement::reset`] first (SQLite would otherwise run the
    /// statement again).
    pub fn step(&mut self) -> Result<Step, Error> {
        match self.state {
            State::Ready => {
                if let Some(at) = self.bound.iter().position(|bound| !bound.ready) {
                    let param = match self.slots.get(at) {
                        Some(
                            Slot::Scalar { param }
                            | Slot::ListItem { param, .. }
                            | Slot::Array { param },
                        ) => self.params.get(idx(*param)).map(|shape| shape.name.copy()),
                        None => None,
                    };
                    return Err(Error::Unbound {
                        statement: self.raw.text.copy(),
                        placeholder: at + 1,
                        param: param.unwrap_or_else(Text::empty),
                    });
                }
            }
            State::Row => {}
            State::Done | State::Failed => {
                return Err(self.state_error(core::any::type_name_of_val(&Self::step)));
            }
        }
        // Failed until the step answers: a failed step leaves the statement for a reset.
        self.state = State::Failed;
        if self.raw.step()? {
            self.state = State::Row;
            return Ok(Step::Row);
        }
        self.state = State::Done;
        let stmt = self.raw.stmt.as_ptr();
        // SAFETY: `Raw::stmt` is live (the `# Invariants` of [`Raw`]); upheld by
        // `Raw::prepare`.
        if unsafe { ffi::sqlite3_stmt_readonly(stmt) } != 0 {
            return Ok(Step::Done { changed: 0 });
        }
        // SAFETY: `Connection::db` is open (the `# Invariants` of [`Connection`]); upheld by
        // `Connection::open_named`. The count is of the statement that just finished, as
        // nothing else ran on this connection in between (it is not `Sync`, and this is one
        // call).
        let count = unsafe { ffi::sqlite3_changes64(self.raw.connection.db.as_ptr()) };
        let changed = u64::try_from(count).map_err(|source| Error::Changes {
            statement: self.raw.text.copy(),
            count,
            source,
        })?;
        Ok(Step::Done { changed })
    }

    /// Column `index` (from 0) of the current row, checked against the description: null only
    /// where nullable; the storage class the description names (a Boolean is an integer 0 or
    /// 1); text that is UTF-8.
    pub fn column(&self, index: u32) -> Result<ValueRef<'_>, Error> {
        if self.state != State::Row {
            return Err(self.state_error(core::any::type_name_of_val(&Self::column)));
        }
        let Some(shape) = self.columns.get(idx(index)) else {
            return Err(Error::NoColumn {
                statement: self.raw.text.copy(),
                index: idx(index),
                width: self.columns.len(),
            });
        };
        let value = self.raw.value(index)?;
        let expected = shape.expected;
        let found = value.found();
        let refuse = || {
            Error::ColumnType(ColumnTypeError {
                statement: self.raw.text.copy(),
                column: shape.name.copy(),
                index: idx(index),
                expected,
                got: found,
            })
        };
        match value {
            RawValue::Null => {
                if expected.nullable {
                    Ok(ValueRef::Null)
                } else {
                    Err(refuse())
                }
            }
            RawValue::Integer(integer) => match expected.storage {
                Storage::Integer => Ok(ValueRef::Integer(integer)),
                Storage::Boolean => match integer {
                    0 => Ok(ValueRef::Boolean(false)),
                    1 => Ok(ValueRef::Boolean(true)),
                    _ => Err(refuse()),
                },
                Storage::Real | Storage::Text | Storage::Blob => Err(refuse()),
            },
            RawValue::Real(real) => match expected.storage {
                Storage::Real => Ok(ValueRef::Real(real)),
                Storage::Boolean | Storage::Integer | Storage::Text | Storage::Blob => {
                    Err(refuse())
                }
            },
            RawValue::Text(bytes) => match expected.storage {
                Storage::Text => {
                    core::str::from_utf8(bytes).map(ValueRef::Text).map_err(|source| {
                        Error::NotUtf8 {
                            statement: self.raw.text.copy(),
                            column: shape.name.copy(),
                            index: idx(index),
                            source,
                        }
                    })
                }
                Storage::Boolean | Storage::Integer | Storage::Real | Storage::Blob => {
                    Err(refuse())
                }
            },
            RawValue::Blob(bytes) => match expected.storage {
                Storage::Blob => Ok(ValueRef::Blob(bytes)),
                Storage::Boolean | Storage::Integer | Storage::Real | Storage::Text => {
                    Err(refuse())
                }
            },
        }
    }

    /// Back to before the first step, binds cleared. After a failed step, SQLite's reset
    /// answers that step's failure again, which the step already returned; it is not returned
    /// twice.
    pub fn reset(&mut self) -> Result<(), Error> {
        let stmt = self.raw.stmt.as_ptr();
        let failed = self.state == State::Failed;
        // SAFETY: `Raw::stmt` is live (the `# Invariants` of [`Raw`]); upheld by
        // `Raw::prepare`. A reset is allowed in any state.
        let code = unsafe { ffi::sqlite3_reset(stmt) };
        // A second SQLite call may replace the connection's diagnostic.
        let reset_error = (code != ffi::SQLITE_OK && !failed)
            .then(|| self.raw.connection.failure("sqlite3_reset", code, &self.raw.text));
        // SAFETY: `Raw::stmt` is live (the `# Invariants` of [`Raw`]); upheld by
        // `Raw::prepare`. Clearing the bindings is allowed in any state.
        let cleared = unsafe { ffi::sqlite3_clear_bindings(stmt) };
        if cleared == ffi::SQLITE_OK {
            self.bound.fill(Binding::default());
            self.bound_bytes = 0;
            self.state = State::Ready;
        } else {
            self.state = State::Failed;
        }
        if let Some(error) = reset_error {
            return Err(error);
        }
        if cleared != ffi::SQLITE_OK {
            return Err(self.raw.connection.failure(
                "sqlite3_clear_bindings",
                cleared,
                &self.raw.text,
            ));
        }
        Ok(())
    }

    fn state_error(&self, call: &'static str) -> Error {
        Error::State { statement: self.raw.text.copy(), call, state: self.state.name() }
    }
}

/// SQLite can call C memcpy even for a zero-byte copy. Give it an actual object in place
/// of an empty slice's potentially dangling pointer, retaining the original length.
fn input_ptr(bytes: &[u8]) -> *const u8 {
    if bytes.is_empty() { b"\0".as_ptr() } else { bytes.as_ptr() }
}

/// `bytes` and a NUL after them, refusing a NUL among them.
fn nul_terminated(bytes: &[u8], what: &'static str, shown: &str) -> Result<CString, Error> {
    if bytes.len() > MAX_SQL_BYTES {
        return Err(Error::Limit { what, max_bytes: MAX_SQL_BYTES });
    }
    if let Some(at) = bytes.iter().position(|byte| *byte == 0) {
        return Err(Error::Nul { what, text: Text::of(shown), at });
    }
    // The input slice fits isize, but adding the terminator can exceed Vec's limit.
    let capacity = bytes.len().checked_add(1)
        .ok_or(Error::Limit { what, max_bytes: MAX_SQL_BYTES })?;
    isize::try_from(capacity).map_err(|source| Error::Range {
        statement: Text::of(what),
        what: "the NUL-terminated byte length",
        value: capacity.widen_to::<i128>(),
        source,
    })?;
    let mut text = heap::list(0);
    text.try_reserve_exact(capacity).map_err(|source| Error::Buffer { what, source })?;
    text.extend_from_slice(bytes);
    CString::new(text).map_err(|error| Error::Nul {
        what,
        text: Text::of(shown),
        at: error.nul_position(),
    })
}

/// The NUL-terminated string at `text`; `None` for null.
///
/// # Safety
/// `text` is null or points at a NUL-terminated string within one allocation, including
/// the terminator within isize::MAX bytes. It must stay readable and unchanged for `'a`.
unsafe fn c_text<'a>(text: *const c_char) -> Option<&'a CStr> {
    if text.is_null() {
        return None;
    }
    // SAFETY: `text` is not null (checked above) and points at a NUL-terminated string valid
    // for `'a` (the `# Safety` of [`c_text`]); upheld by the caller.
    Some(unsafe { CStr::from_ptr(text) })
}

/// SQLite's English name for result code `code`.
fn code_text(code: c_int) -> &'static CStr {
    // SAFETY: `ffi::sqlite3_errstr` takes any code and answers a pointer into SQLite's static
    // table of NUL-terminated names, valid for the program's life, as [`c_text`] asks with
    // `'static`; upheld by `ffi::sqlite3_errstr`.
    let text = unsafe { c_text::<'static>(ffi::sqlite3_errstr(code)) };
    text.unwrap_or(UNKNOWN_RESULT_CODE_C)
}

/// `name` is `?k`: a `?` and `k` in decimal, without leading zeros.
fn is_placeholder(name: &[u8], k: usize) -> bool {
    let Some(digits) = name.strip_prefix(b"?") else {
        return false;
    };
    if digits.first().map_or(true, |first| *first == b'0') {
        return false;
    }
    let mut value: usize = 0;
    for digit in digits {
        if !digit.is_ascii_digit() {
            return false;
        }
        let Some(next) = value
            .checked_mul(DECIMAL_RADIX)
            .and_then(|value| value.checked_add(usize::from(digit - b'0')))
        else {
            return false;
        };
        value = next;
    }
    value == k
}

/// `value` written out as a [`Text`].
fn display(value: &dyn fmt::Display) -> Text {
    let mut text = Text::empty();
    if fmt::Write::write_fmt(&mut text, format_args!("{value}")).is_err() {
        return Text::of("(SQLite diagnostic formatting failed)");
    }
    text
}

fn storage_name(storage: Storage) -> &'static str {
    match storage {
        Storage::Boolean => "a boolean (an integer 0 or 1)",
        Storage::Integer => "an integer",
        Storage::Real => "a real",
        Storage::Text => "UTF-8 text",
        Storage::Blob => "a blob",
    }
}

impl fmt::Display for Expected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(storage_name(self.storage))?;
        if self.nullable {
            f.write_str(" or ")?;
            f.write_str(NULL)?;
        }
        Ok(())
    }
}

impl fmt::Display for Found {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Found::Null => f.write_str(NULL),
            Found::Integer(value) => write!(f, "the integer {value}"),
            Found::Real(value) => write!(f, "the real {value}"),
            Found::Text { bytes } => write!(f, "text of {bytes} bytes"),
            Found::Blob { bytes } => write!(f, "a blob of {bytes} bytes"),
        }
    }
}

impl fmt::Display for PrepareDifference {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PrepareDifference::NotUtf8 { source } => {
                write!(f, "the rendered text is not UTF-8: {source}")
            }
            PrepareDifference::TooLong { bytes } => {
                write!(f, "the text is {bytes} bytes, more than SQLite's `int` length holds")
            }
            PrepareDifference::NoStatement => f.write_str("the text holds no statement"),
            PrepareDifference::Tail { rest } => {
                write!(f, "text follows the first statement: `{rest}`; a text is one statement")
            }
            PrepareDifference::ParameterCount { sqlite, slots } => {
                write!(f, "SQLite counts {sqlite} placeholders, but the rendering binds {slots}")
            }
            PrepareDifference::PlaceholderName { placeholder, sqlite: Some(name) } => {
                write!(f, "placeholder {placeholder} is written `{name}`, not `?{placeholder}`")
            }
            PrepareDifference::PlaceholderName { placeholder, sqlite: None } => write!(
                f,
                "placeholder {placeholder} is an anonymous `?` or unused, not `?{placeholder}`"
            ),
            PrepareDifference::SlotParam { placeholder, param, params } => write!(
                f,
                "placeholder {placeholder} binds parameter {param}, but the description has {params}"
            ),
            PrepareDifference::ArraySlot { placeholder } => write!(
                f,
                "placeholder {placeholder} binds a list as an array, which SQLite has no form of"
            ),
            PrepareDifference::ColumnCount { sqlite, description } => {
                write!(f, "SQLite returns {sqlite} columns, but the description has {description}")
            }
            PrepareDifference::ColumnName { index, sqlite, description } => write!(
                f,
                "SQLite names result column {index} `{sqlite}`, but the description names it `{description}`"
            ),
        }
    }
}

impl fmt::Display for SchemaDifference {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SchemaDifference::Missing => f.write_str("the database has no such table"),
            SchemaDifference::Extra => f.write_str("the database has this table, the schema does not"),
            SchemaDifference::NotATable { kind } => write!(f, "it is a {kind} in the database, not a table"),
            SchemaDifference::NotStrict => {
                f.write_str("the table is not STRICT, so SQLite would keep a value of any storage in any column")
            }
            SchemaDifference::MissingColumn { column } => {
                write!(f, "column `{column}` is in the schema but not in the database")
            }
            SchemaDifference::ExtraColumn { column } => {
                write!(f, "column `{column}` is in the database but not in the schema")
            }
            SchemaDifference::ColumnAt { column, schema_at, database_at } => write!(
                f,
                "column `{column}` is column {database_at} in the database, column {schema_at} in the schema (from 0)"
            ),
            SchemaDifference::Generated { column } => {
                write!(f, "column `{column}` is generated or hidden in the database")
            }
            SchemaDifference::Storage(declared) => fmt::Display::fmt(declared, f),
            SchemaDifference::Nullability { column, nullable_in_schema: true } => write!(
                f,
                "column `{column}` is nullable in the schema but `not null` in the database"
            ),
            SchemaDifference::Nullability { column, nullable_in_schema: false } => write!(
                f,
                "column `{column}` is `not null` in the schema but nullable in the database"
            ),
            SchemaDifference::PrimaryKey { column, schema, database } => write!(
                f,
                "column `{column}` is at place {database} of the primary key in the database and {schema} in the schema (0: not in it)"
            ),
        }
    }
}

impl fmt::Display for DeclaredType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "column `{}` is declared `{}` in the database, but the schema stores {}",
            self.column,
            self.declared,
            storage_name(self.expected)
        )
    }
}

impl fmt::Display for PrepareError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "SQLite's account of `{}` differs from the checker's: {}",
            self.statement, self.difference
        )
    }
}

impl fmt::Display for SchemaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "table `{}` differs from the schema: {}", self.table, self.difference)
    }
}

impl fmt::Display for ColumnTypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "column `{}` (at {}) of `{}` held {}, but the description admits {}",
            self.column, self.index, self.statement, self.got, self.expected
        )
    }
}

// The driver creates at most one rollback layer, but callers can nest this enum.
const MAX_ERROR_DEPTH: usize = 64;

struct DebugError<'a>(&'a Error, usize);

impl fmt::Debug for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&DebugError(self, 0), f)
    }
}

impl fmt::Debug for DebugError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.1 >= MAX_ERROR_DEPTH {
            return f.write_str("(nested SQLite error omitted)");
        }
        // Match the derived representation, passing depth only through the recursive fields.
        match self.0 {
            Error::Limit { what, max_bytes } => f
                .debug_struct("Limit")
                .field("what", what)
                .field("max_bytes", max_bytes)
                .finish(),
            Error::Sqlite { call, code, code_text, message, statement } => f
                .debug_struct("Sqlite")
                .field("call", call)
                .field("code", code)
                .field("code_text", code_text)
                .field("message", message)
                .field("statement", statement)
                .finish(),
            Error::Open { path, code, code_text, message } => f
                .debug_struct("Open")
                .field("path", path)
                .field("code", code)
                .field("code_text", code_text)
                .field("message", message)
                .finish(),
            Error::Pragma { path, pragma, what } => f
                .debug_struct("Pragma")
                .field("path", path)
                .field("pragma", pragma)
                .field("what", what)
                .finish(),
            Error::Nul { what, text, at } => f
                .debug_struct("Nul")
                .field("what", what)
                .field("text", text)
                .field("at", at)
                .finish(),
            Error::Ddl { table, source } => f
                .debug_struct("Ddl")
                .field("table", table)
                .field("source", source)
                .finish(),
            Error::NotUtf8 { statement, column, index, source } => f
                .debug_struct("NotUtf8")
                .field("statement", statement)
                .field("column", column)
                .field("index", index)
                .field("source", source)
                .finish(),
            Error::StorageClass { statement, index, class } => f
                .debug_struct("StorageClass")
                .field("statement", statement)
                .field("index", index)
                .field("class", class)
                .finish(),
            Error::BindType { statement, placeholder, param, expected, got } => f
                .debug_struct("BindType")
                .field("statement", statement)
                .field("placeholder", placeholder)
                .field("param", param)
                .field("expected", expected)
                .field("got", got)
                .finish(),
            Error::BindNan { statement, placeholder, param } => f
                .debug_struct("BindNan")
                .field("statement", statement)
                .field("placeholder", placeholder)
                .field("param", param)
                .finish(),
            Error::NoPlaceholder { statement, placeholder, count } => f
                .debug_struct("NoPlaceholder")
                .field("statement", statement)
                .field("placeholder", placeholder)
                .field("count", count)
                .finish(),
            Error::NoColumn { statement, index, width } => f
                .debug_struct("NoColumn")
                .field("statement", statement)
                .field("index", index)
                .field("width", width)
                .finish(),
            Error::Unbound { statement, placeholder, param } => f
                .debug_struct("Unbound")
                .field("statement", statement)
                .field("placeholder", placeholder)
                .field("param", param)
                .finish(),
            Error::State { statement, call, state } => f
                .debug_struct("State")
                .field("statement", statement)
                .field("call", call)
                .field("state", state)
                .finish(),
            Error::Changes { statement, count, source } => f
                .debug_struct("Changes")
                .field("statement", statement)
                .field("count", count)
                .field("source", source)
                .finish(),
            Error::Range { statement, what, value, source } => f
                .debug_struct("Range")
                .field("statement", statement)
                .field("what", what)
                .field("value", value)
                .field("source", source)
                .finish(),
            Error::Render(value) => f.debug_tuple("Render").field(value).finish(),
            Error::Buffer { what, source } => f
                .debug_struct("Buffer")
                .field("what", what)
                .field("source", source)
                .finish(),
            Error::Prepare(value) => f.debug_tuple("Prepare").field(value).finish(),
            Error::Schema(value) => f.debug_tuple("Schema").field(value).finish(),
            Error::ColumnType(value) => f.debug_tuple("ColumnType").field(value).finish(),
            Error::Rollback { create, rollback } => f
                .debug_struct("Rollback")
                .field("create", &DebugError(create, self.1 + 1))
                .field("rollback", &DebugError(rollback, self.1 + 1))
                .finish(),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_at(f, 0)
    }
}

impl Error {
    fn fmt_at(&self, f: &mut fmt::Formatter<'_>, depth: usize) -> fmt::Result {
        if depth >= MAX_ERROR_DEPTH {
            return f.write_str("(nested SQLite error omitted)");
        }
        match self {
            Error::Limit { what, max_bytes } => {
                write!(f, "{what} exceeds the driver limit of {max_bytes} bytes")
            }
            Error::Sqlite { call, code, code_text, message, statement } => write!(
                f,
                "SQLite answered `{call}` with {code} ({}): {message}; statement: `{statement}`",
                Lossy(code_text.to_bytes())
            ),
            Error::Open { path, code, code_text, message } => write!(
                f,
                "SQLite did not open `{path}`: {code} ({}): {message}",
                Lossy(code_text.to_bytes())
            ),
            Error::Pragma { path, pragma, what } => {
                write!(f, "`{pragma}` did not take on the connection to `{path}`: {what}")
            }
            Error::Nul { what, text, at } => {
                write!(f, "{what} holds a NUL byte at {at}, which a C string cannot: `{text}`")
            }
            Error::Render(message) => write!(f, "no SQLite text for the statement: {message}"),
            Error::Buffer { what, source } => write!(f, "cannot reserve space for {what}: {source}"),
            Error::Ddl { table, source } => {
                write!(f, "writing `create table` for `{table}` failed: {source}")
            }
            Error::Rollback { create, rollback } => {
                f.write_str("creating the tables failed (")?;
                create.fmt_at(f, depth + 1)?;
                f.write_str("), and rolling back failed too (")?;
                rollback.fmt_at(f, depth + 1)?;
                f.write_str(")")
            }
            Error::Prepare(error) => fmt::Display::fmt(error, f),
            Error::Schema(error) => fmt::Display::fmt(error, f),
            Error::ColumnType(error) => fmt::Display::fmt(error, f),
            Error::NotUtf8 { statement, column, index, source } => write!(
                f,
                "column `{column}` (at {index}) of `{statement}` holds text that is not UTF-8: {source}"
            ),
            Error::StorageClass { statement, index, class } => write!(
                f,
                "SQLite gave column {index} of `{statement}` the undocumented storage class {class}"
            ),
            Error::BindType { statement, placeholder, param, expected, got } => {
                let got = got.map_or(NULL, storage_name);
                write!(
                    f,
                    "parameter `${param}` (placeholder {placeholder} of `{statement}`) admits {expected}, not {got}"
                )
            }
            Error::BindNan { statement, placeholder, param } => write!(
                f,
                "parameter `${param}` (placeholder {placeholder} of `{statement}`) was given a NaN, which SQLite would keep as null"
            ),
            Error::NoPlaceholder { statement, placeholder, count } => {
                write!(f, "`{statement}` has no placeholder {placeholder}; it has {count}, from 1")
            }
            Error::NoColumn { statement, index, width } => write!(
                f,
                "the rows of `{statement}` have no column {index}; they have {width}, from 0"
            ),
            Error::Unbound { statement, placeholder, param } => write!(
                f,
                "`{statement}` was stepped with placeholder {placeholder} (parameter `${param}`) unbound; SQLite would read it as null"
            ),
            Error::State { statement, call, state } => {
                write!(f, "`{call}` is not allowed on `{statement}` while it is {state}")
            }
            Error::Changes { statement, count, source } => {
                write!(f, "SQLite counted {count} changed rows for `{statement}`: {source}")
            }
            Error::Range { statement, what, value, source } => write!(
                f,
                "{what} of `{statement}`, {value}, is outside the C type SQLite takes: {source}"
            ),
        }
    }
}

impl core::error::Error for Error {}

#[cfg(test)]
#[test]
fn prepare_refuses_nul_before_applying_pragma() -> Result<(), Error> {
    let connection = Connection::open_memory()?;
    let prefix = "pragma case_sensitive_like = off";
    let sql = Text::of("pragma case_sensitive_like = off\0;");
    assert!(matches!(
        Raw::prepare(&connection, sql, 0),
        Err(Error::Nul { at, .. }) if at == prefix.len()
    ));
    assert_eq!(connection.query_int(LIKE_PROBE)?, Some(0));
    Ok(())
}

#[cfg(test)]
#[test]
fn failed_nested_create_preserves_caller_savepoint() -> Result<(), Error> {
    let connection = Connection::open_memory()?;
    connection.execute_script("savepoint outer_tx; savepoint inner_tx;")?;
    assert!(connection.create(&Schema { tables: &[] }).is_err());
    connection.execute_script("rollback to inner_tx; release inner_tx; release outer_tx;")?;
    connection.create(&Schema { tables: &[] })
}
