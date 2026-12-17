//! Typed lossless error surface for `blaze-db`.
//!
//! Every storage, corruption, schema, SQL, and runtime failure carries its concrete structured
//! cause without lossy string flattening or ambient allocation.

#![blaze::sans_io]

use core::fmt;

use blaze_own::AllocFailure;
use blaze_sql::desc::Storage;
use bstd::storage::{PageKind, StorageError};

/// Error returned by `blaze-db` pager, B+Tree, catalog, planner, and SQL executor operations.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DbError {
    /// Underlying `bstd::storage::BlockDriver` error.
    Storage(StorageError),
    /// Superblock failed magic, version, LBA, trailer, or BLAKE3 verification.
    CorruptSuperblock { lba: u64, reason: &'static str },
    /// A B+Tree, bitmap, or catalog page failed magic, trailer, LBA, or BLAKE3 verification.
    CorruptPage { page: u64, reason: &'static str },
    /// The physical page belongs to a different generation than the referencing parent.
    CorruptGeneration { page: u64, expected: u64, actual: u64 },
    /// A packed row (`BZRW01`) or sortable key failed structural decoding.
    CorruptRecord { reason: &'static str },
    /// The persistent catalog failed structural decoding.
    CorruptCatalog { reason: &'static str },
    /// Requested page block address is out of volume bounds.
    PageOutOfRange { page: u64, capacity: u64 },
    /// Volume has fewer than the minimum 4 KiB blocks required (superblock A, superblock B, bitmap, catalog).
    VolumeTooSmall { capacity: u64, min_blocks: u64 },
    /// Volume has no free 4 KiB blocks available for CoW allocation.
    OutOfSpace { needed: u64, capacity: u64 },
    /// Write or commit attempted on a read-only database or historical time-travel snapshot.
    ReadOnlyVolume,
    /// `begin_tx` called while a transaction is already active.
    TransactionAlreadyActive,
    /// `commit_tx` or `rollback_tx` called with no active transaction.
    NoActiveTransaction,
    /// The transaction is durable. Only reclamation of superseded pages failed.
    CommittedWithTrimError { txg: u64, source: StorageError },
    /// A prepared transaction must finish publication before this operation can run.
    CommitInProgress,
    /// `step_commit_phase` called on an active transaction before `prepare_commit`.
    CommitNotPrepared,
    /// A superblock write or sync had an ambiguous outcome. Reopen to recover the generation.
    ReopenRequired,
    /// Storage driver reported fewer completed batch writes than submitted.
    ShortBatchWrite { expected: usize, completed: u16 },
    /// Encoded B+Tree key exceeded the single-page maximum.
    KeyTooLarge { len: usize, max: usize },
    /// Encoded B+Tree value exceeded the single-page maximum.
    ValueTooLarge { len: usize, max: usize },
    /// Encoded row payload exceeded the single-page maximum.
    RowTooLarge { len: usize, max: usize },
    /// Attempted to create a table whose name already exists in the catalog.
    TableAlreadyExists,
    /// Referenced table does not exist in the catalog.
    TableNotFound,
    /// Referenced column does not exist on the target table.
    ColumnNotFound,
    /// Attempted to create an index whose name already exists in the catalog.
    IndexAlreadyExists,
    /// Referenced index does not exist in the catalog.
    IndexNotFound,
    /// Persisted catalog schema does not match the caller's `blaze_sql::Schema`.
    SchemaMismatch { reason: &'static str },
    /// Attempted to insert or update a row whose primary key already exists.
    DuplicatePrimaryKey,
    /// Attempted to insert or update a row violating a unique secondary index.
    DuplicateUniqueIndex,
    /// Attempted to write `NULL` into a `NOT NULL` column.
    NullConstraintViolation { column_index: u32 },
    /// Strict-mode column type mismatch (`STRICT` mode is always enforced).
    TypeMismatch { expected: Storage, found: Option<Storage> },
    /// Named SQL parameter was not supplied by the caller.
    MissingParameter { index: usize },
    /// Bound SQL parameter had the wrong storage type or list/scalar arity.
    ParameterTypeMismatch { expected: Storage, found: Option<Storage> },
    /// SQL text failed `blaze_sql::parse`.
    SqlSyntax { start: u32, end: u32 },
    /// SQL statement failed `blaze_sql::infer` against the schema.
    SqlType { start: u32, end: u32 },
    /// SQL form outside the supported executable subset.
    UnsupportedSql { feature: &'static str },
    /// Division or remainder by zero during SQL expression evaluation.
    DivisionByZero,
    /// Checked signed integer arithmetic overflow during SQL expression evaluation.
    IntegerOverflow,
    /// A value is outside the range of its destination integer type.
    IntegerConversion(core::num::TryFromIntError),
    /// Explicit `CAST(x AS type)` could not convert the runtime value losslessly/validly.
    InvalidCast { from: Storage, to: Storage },
    /// Non-finite floating-point value (`NaN` or infinity where disallowed).
    NonFiniteReal,
    /// Negative `LIMIT` or `OFFSET` value.
    LimitNegative { value: i64 },
    /// The requested layout or capacity could not be allocated.
    AllocFailed(AllocFailure),
    /// Formatting a SQL scalar as text failed.
    Format(fmt::Error),
    /// Invalid UTF-8 with its position within the encoded field.
    InvalidUtf8 { field: &'static str, source: core::str::Utf8Error },
    /// A SQL blob could not be converted to text.
    BlobUtf8(core::str::Utf8Error),
    /// SQL text could not be converted to an integer.
    ParseInteger(core::num::IntErrorKind),
    /// SQL text was empty or was not a floating-point literal.
    ParseReal { empty: bool },
}

impl From<StorageError> for DbError {
    #[inline]
    fn from(err: StorageError) -> Self {
        DbError::Storage(err)
    }
}

impl From<AllocFailure> for DbError {
    #[inline]
    fn from(source: AllocFailure) -> Self {
        DbError::AllocFailed(source)
    }
}

impl<T> From<blaze_own::Refused<T>> for DbError {
    fn from(refused: blaze_own::Refused<T>) -> Self {
        DbError::AllocFailed(refused.why)
    }
}

impl From<core::num::TryFromIntError> for DbError {
    fn from(source: core::num::TryFromIntError) -> Self {
        DbError::IntegerConversion(source)
    }
}

impl From<fmt::Error> for DbError {
    fn from(source: fmt::Error) -> Self {
        DbError::Format(source)
    }
}

fn page_kind_name(kind: PageKind) -> &'static str {
    match kind {
        PageKind::Superblock => "Superblock",
        PageKind::Directory => "Directory",
        PageKind::Data => "Data",
        PageKind::FreeBitmap => "FreeBitmap",
    }
}

fn fmt_storage_error(err: StorageError, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match err {
        StorageError::OutOfSpace => f.write_str("storage out of space"),
        StorageError::OutOfBounds => f.write_str("storage LBA out of bounds"),
        StorageError::BatchFull => f.write_str("storage IO batch full"),
        StorageError::CorruptPage { lba, expected_lba, checksum_mismatch } => write!(
            f,
            "corrupt storage page at LBA {} (expected LBA {}, checksum_mismatch={})",
            lba.as_u64(),
            expected_lba.as_u64(),
            checksum_mismatch
        ),
        StorageError::TornWrite { lba } => write!(f, "torn write at LBA {}", lba.as_u64()),
        StorageError::NoValidSuperblock => f.write_str("no valid storage superblock"),
        StorageError::KeyNotFound => f.write_str("storage key not found"),
        StorageError::TableFull => f.write_str("storage table full"),
        StorageError::PayloadTooLarge { len, max } => {
            write!(f, "storage payload too large ({len} > {max})")
        }
        StorageError::InvalidKeyLen { len, max } => {
            write!(f, "invalid storage key length ({len}, max {max})")
        }
        StorageError::InvalidSlot { slot, slots } => {
            write!(f, "invalid DMA slot {slot} (slots={slots})")
        }
        StorageError::UnexpectedPageKind { lba, expected, found } => write!(
            f,
            "unexpected page kind at LBA {}: expected {}, found {}",
            lba.as_u64(),
            page_kind_name(expected),
            page_kind_name(found)
        ),
        StorageError::ReadOnly => f.write_str("storage volume is read-only"),
        StorageError::IoError { lba, op, errno } => write!(
            f,
            "storage block {op:?} I/O error at LBA {} (errno={errno})",
            lba.as_u64()
        ),
    }
}

impl fmt::Display for DbError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DbError::Storage(err) => fmt_storage_error(err, f),
            DbError::CorruptSuperblock { lba, reason } => {
                write!(f, "corrupt superblock at LBA {lba}: {reason}")
            }
            DbError::CorruptPage { page, reason } => {
                write!(f, "corrupt page at LBA {page}: {reason}")
            }
            DbError::CorruptGeneration { page, expected, actual } => {
                write!(f, "corrupt page at LBA {page}: expected generation {expected}, actual {actual}")
            }
            DbError::CorruptRecord { reason } => write!(f, "corrupt record: {reason}"),
            DbError::CorruptCatalog { reason } => write!(f, "corrupt catalog: {reason}"),
            DbError::PageOutOfRange { page, capacity } => {
                write!(f, "page LBA {page} out of range (capacity {capacity})")
            }
            DbError::VolumeTooSmall { capacity, min_blocks } => {
                write!(f, "volume too small ({capacity} blocks, minimum {min_blocks})")
            }
            DbError::OutOfSpace { needed, capacity } => {
                write!(f, "out of space: needed {needed} blocks on {capacity}-block volume")
            }
            DbError::ReadOnlyVolume => f.write_str("cannot mutate read-only database volume"),
            DbError::TransactionAlreadyActive => f.write_str("transaction already active"),
            DbError::NoActiveTransaction => f.write_str("no active transaction"),
            DbError::CommittedWithTrimError { txg, source } => {
                write!(f, "generation {txg} committed, but trimming retired pages failed: ")?;
                fmt_storage_error(source, f)
            }
            DbError::CommitInProgress => f.write_str("commit in progress"),
            DbError::CommitNotPrepared => f.write_str("commit not prepared"),
            DbError::ReopenRequired => f.write_str("commit outcome unknown, reopen the database"),
            DbError::ShortBatchWrite { expected, completed } => {
                write!(f, "short storage batch write ({completed} of {expected} blocks completed)")
            }
            DbError::KeyTooLarge { len, max } => {
                write!(f, "encoded key too large ({len} bytes, max {max})")
            }
            DbError::ValueTooLarge { len, max } => {
                write!(f, "encoded value too large ({len} bytes, max {max})")
            }
            DbError::RowTooLarge { len, max } => {
                write!(f, "encoded row too large ({len} bytes, max {max})")
            }
            DbError::TableAlreadyExists => f.write_str("table already exists"),
            DbError::TableNotFound => f.write_str("table not found"),
            DbError::ColumnNotFound => f.write_str("column not found"),
            DbError::IndexAlreadyExists => f.write_str("index already exists"),
            DbError::IndexNotFound => f.write_str("index not found"),
            DbError::SchemaMismatch { reason } => write!(f, "schema mismatch: {reason}"),
            DbError::DuplicatePrimaryKey => f.write_str("duplicate primary key"),
            DbError::DuplicateUniqueIndex => f.write_str("duplicate unique index key"),
            DbError::NullConstraintViolation { column_index } => {
                write!(f, "NOT NULL constraint failed on column {column_index}")
            }
            DbError::TypeMismatch { expected, found } => {
                write!(f, "STRICT type mismatch: expected {expected:?}, found {found:?}")
            }
            DbError::MissingParameter { index } => write!(f, "missing SQL parameter #{index}"),
            DbError::ParameterTypeMismatch { expected, found } => {
                write!(f, "SQL parameter type mismatch: expected {expected:?}, found {found:?}")
            }
            DbError::SqlSyntax { start, end } => {
                write!(f, "SQL syntax error at bytes {start}..{end}")
            }
            DbError::SqlType { start, end } => {
                write!(f, "SQL type error at bytes {start}..{end}")
            }
            DbError::UnsupportedSql { feature } => {
                write!(f, "unsupported SQL feature: {feature}")
            }
            DbError::DivisionByZero => f.write_str("division by zero"),
            DbError::IntegerOverflow => f.write_str("signed integer overflow"),
            DbError::IntegerConversion(source) => write!(f, "integer conversion failed: {source}"),
            DbError::InvalidCast { from, to } => {
                write!(f, "invalid SQL CAST from {from:?} to {to:?}")
            }
            DbError::NonFiniteReal => f.write_str("non-finite floating-point value (NaN/Inf)"),
            DbError::LimitNegative { value } => {
                write!(f, "negative LIMIT/OFFSET value: {value}")
            }
            DbError::AllocFailed(source) => fmt::Display::fmt(&source, f),
            DbError::Format(source) => write!(f, "SQL scalar formatting failed: {source}"),
            DbError::InvalidUtf8 { field, source } => write!(f, "invalid UTF-8 in {field}: {source}"),
            DbError::BlobUtf8(source) => write!(f, "cannot cast blob to text: {source}"),
            DbError::ParseInteger(kind) => write!(f, "cannot cast text to integer: {kind:?}"),
            DbError::ParseReal { empty: true } => f.write_str("cannot cast empty text to real"),
            DbError::ParseReal { empty: false } => f.write_str("invalid real literal"),
        }
    }
}

impl fmt::Debug for DbError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::error::Error for DbError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::AllocFailed(source) = self {
            return Some(source);
        }
        if let Self::Format(source) = self {
            return Some(source);
        }
        if let Self::IntegerConversion(source) = self {
            return Some(source);
        }
        if let Self::InvalidUtf8 { source, .. } | Self::BlobUtf8(source) = self {
            return Some(source);
        }
        None
    }
}
