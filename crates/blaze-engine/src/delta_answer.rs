//! Incremental `BED8` delta-only answer commit journal and `DeltaAnswerView` (`LastAnswer`
//! overlay over an immutable `BEP9` base answer).
//!
//! # Problem
//!
//! Rewriting a full `BEP9` answer after a small edit touching `k` rows out of `N` total rows
//! pays `O(N)` encoding and root-assembly overhead. When `k <= DELTA_ROW_THRESHOLD` (`2,048` rows)
//! and `k / N < 5%`, emitting a compact `BED8` delta overlay record instead reduces commit output
//! to strictly `O(N_dirty)` bytes (`~1–32 KiB` instead of tens of MiB).
//!
//! # Wire format (`BED8`)
//!
//! Every integer is little-endian and fixed-width; every section is strictly sorted ascending by
//! its primary key for canonical determinism (Rule 25).
//!
//! ```text
//! header   = "BED8" | version u16 (1) | delta_depth u8 (1..=8) | flags u8 (0)
//!          | serial u64 | base_answer_digest [32] | parent_digest [32]
//!          | retired_count u32 | updated_count u32 | cell_count u32
//!          | reader_edit_count u32 | owed_cell_edit_count u32
//! body     = retired_count x Name (33 B each, strictly ascending)
//!          | updated_count x DeltaRow (strictly ascending by Name, disjoint from retired)
//!          | cell_count x DeltaCell (89 B each, strictly ascending by CellId)
//!          | reader_edit_count x DeltaReaderEdge (strictly ascending by (CellId, Name))
//!          | owed_cell_edit_count x DeltaOwedCellEdit (strictly ascending by CellId)
//! trailer  = blake3_checksum [32] (domain-separated BLAKE3 over header || body)
//! ```
//!
//! # Compaction / Auto-Rollup
//!
//! At most `MAX_DELTA_DEPTH` (`8`) deltas may chain onto one immutable `BEP9` base. Once depth
//! reaches `MAX_DELTA_DEPTH` (or an edit exceeds the dirty-row or 5% ratio threshold),
//! [`DeltaJournal::commit_delta`] folds the accumulated chain plus the incoming edit into a single
//! canonical [`FoldedDelta`] and returns [`DeltaCommitOutcome::RequiresFullRollup`] so the driver
//! compacts a fresh `BEP9` base and resets `delta_depth` to `0`.

use core::cmp::Ordering;
use core::fmt;
use core::slice;

use blaze_answer::{CellDigest, Flags, Serial, TreeDigest};
use blaze_drive::cells::Cell;
use blaze_drive::key::{ABSENT, Key, Kind, Name, content_key};
use blaze_id::ContentId;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, take_option};

use crate::engine::{CellId, Phase, Planned, Stage, read_at};
use crate::last::{BatchReads, Found, LastAnswer, LastError, LastRow, ReadOf, Touched, guard_column, search, try_guarded_column};
use crate::overlay::ModBloom;

/// Magic header identifying a `BED8` incremental delta answer record.
pub const DELTA_MAGIC: &[u8; 4] = b"BED8";
/// Wire format version for `BED8` delta records.
pub const DELTA_FORMAT_VERSION: u16 = 1;
/// Maximum dirty rows eligible for a `BED8` delta commit before triggering a full `BEP9` commit.
pub const DELTA_ROW_THRESHOLD: usize = 2_048;
/// Numerator of the maximum dirty-row ratio (`dirty_rows / base_rows < 5 / 100`).
pub const DELTA_RATIO_NUM: u64 = 5;
/// Denominator of the maximum dirty-row ratio (`dirty_rows / base_rows < 5 / 100`).
pub const DELTA_RATIO_DEN: u64 = 100;
/// Maximum number of chained `BED8` delta records permitted on top of one `BEP9` base before
/// automatic compaction rollup into a fresh `BEP9` base.
pub const MAX_DELTA_DEPTH: u8 = 8;

const DELTA_CHECKSUM_DOMAIN: &str = "blaze-engine delta answer bed8 v1";
const HEADER_BYTES: usize = 4 + 2 + 1 + 1 + 8 + 32 + 32 + 4 + 4 + 4 + 4 + 4;
const CHECKSUM_BYTES: usize = 32;
const NAME_BYTES: usize = 1 + 32;
const CELL_ID_BYTES: usize = NAME_BYTES + 16;
const DELTA_ROW_MIN_BYTES: usize = NAME_BYTES + 32 + 32 + 8 + 3 + NAME_BYTES + 32 + 1 + 4 + 4 + 4;
const DELTA_DEFINE_BYTES: usize = 16 + 32;
const DELTA_READ_BYTES: usize = CELL_ID_BYTES + 32;
const DELTA_CELL_BYTES: usize = CELL_ID_BYTES + 32 + 8;
const DELTA_READER_MIN_BYTES: usize = CELL_ID_BYTES + NAME_BYTES + 1;
const DELTA_OWED_CELL_MIN_BYTES: usize = CELL_ID_BYTES + 1;
const OWED_CELL_SETTLED: u8 = 0;
const OWED_CELL_ACTIVE: u8 = 1;
const READER_FLAG_ADDED: u8 = 1;
const READER_FLAG_HAS_BLOOM: u8 = 2;
const READER_FLAGS_MASK: u8 = READER_FLAG_ADDED | READER_FLAG_HAS_BLOOM;

/// Whether a commit wrote an incremental `BED8` delta or required a full `BEP9` answer write.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AnswerCommitMode {
    Delta,
    Full,
}

/// Why a commit selected [`AnswerCommitMode::Full`] instead of emitting a `BED8` delta.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FullCommitReason {
    NoBaseAnswer,
    DepthLimitReached { current_depth: u8, max_depth: u8 },
    DirtyRowsExceedThreshold { dirty_rows: usize, threshold: usize },
    DirtyRatioExceedsLimit { dirty_rows: usize, base_rows: usize },
}

impl fmt::Display for FullCommitReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            FullCommitReason::NoBaseAnswer => {
                write!(f, "no existing BEP9 base answer to attach a BED8 delta to")
            }
            FullCommitReason::DepthLimitReached { current_depth, max_depth } => {
                write!(f, "BED8 delta depth {current_depth} reached limit {max_depth}; rolling up into fresh BEP9 base")
            }
            FullCommitReason::DirtyRowsExceedThreshold { dirty_rows, threshold } => {
                write!(f, "dirty row count {dirty_rows} exceeds BED8 delta threshold {threshold}")
            }
            FullCommitReason::DirtyRatioExceedsLimit { dirty_rows, base_rows } => {
                write!(f, "dirty row ratio {dirty_rows}/{base_rows} meets or exceeds 5% BED8 delta cap")
            }
        }
    }
}

/// Result of evaluating the delta-vs-full commit policy before serialization.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CommitDecision {
    Delta { next_depth: u8 },
    Full { reason: FullCommitReason },
}

impl CommitDecision {
    /// Returns the commit mode selected by this decision.
    #[inline]
    pub const fn mode(self) -> AnswerCommitMode {
        match self {
            CommitDecision::Delta { .. } => AnswerCommitMode::Delta,
            CommitDecision::Full { .. } => AnswerCommitMode::Full,
        }
    }
}

/// Explicit observability counters emitted on every answer commit decision.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AnswerCommitStats {
    pub answer_commit_mode: AnswerCommitMode,
    pub full_reason: Option<FullCommitReason>,
    pub dirty_rows: usize,
    pub base_rows: usize,
    pub delta_depth: u8,
    pub delta_bytes_written: u64,
    pub base_bytes_avoided: u64,
}

/// Decides whether an edit with `dirty_rows` over a `BEP9` base of `base_rows` at
/// `current_delta_depth` should emit a `BED8` delta or compact into a fresh `BEP9` base.
pub fn decide_commit_mode(base_rows: usize, dirty_rows: usize, current_delta_depth: u8) -> CommitDecision {
    if base_rows == 0 {
        return CommitDecision::Full { reason: FullCommitReason::NoBaseAnswer };
    }
    if current_delta_depth >= MAX_DELTA_DEPTH {
        return CommitDecision::Full {
            reason: FullCommitReason::DepthLimitReached {
                current_depth: current_delta_depth,
                max_depth: MAX_DELTA_DEPTH,
            },
        };
    }
    if dirty_rows > DELTA_ROW_THRESHOLD {
        return CommitDecision::Full {
            reason: FullCommitReason::DirtyRowsExceedThreshold {
                dirty_rows,
                threshold: DELTA_ROW_THRESHOLD,
            },
        };
    }
    let dirty_u64 = u64::try_from(dirty_rows).unwrap_or(u64::MAX);
    let base_u64 = u64::try_from(base_rows).unwrap_or(u64::MAX);
    if dirty_u64.saturating_mul(DELTA_RATIO_DEN) >= base_u64.saturating_mul(DELTA_RATIO_NUM) {
        return CommitDecision::Full {
            reason: FullCommitReason::DirtyRatioExceedsLimit { dirty_rows, base_rows },
        };
    }
    CommitDecision::Delta { next_depth: current_delta_depth.saturating_add(1) }
}

/// Typed refusal returned when encoding, decoding, or chaining a `BED8` delta fails (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeltaCodecError {
    Truncated { need: usize, have: usize },
    TrailingBytes { extra: usize },
    BadMagic,
    UnsupportedVersion { found: u16 },
    InvalidDepth { depth: u8 },
    NonZeroFlags { flags: u8 },
    InvalidKind { byte: u8 },
    InvalidStage { byte: u8 },
    InvalidRowFlags { flags: u8 },
    InvalidReaderFlags { flags: u8 },
    InvalidOwedCellTag { tag: u8 },
    ChecksumMismatch,
    UnsortedOrDuplicate { what: &'static str },
    RowBothRetiredAndUpdated { task: Name },
    ChainBaseMismatch { expected: [u8; 32], found: [u8; 32] },
    ChainParentMismatch { expected: [u8; 32], found: [u8; 32] },
    ChainDepthMismatch { expected: u8, found: u8 },
    ChainTooDeep { max_depth: u8 },
    CountOverflow { what: &'static str, count: usize },
    HostCountOverflow { what: &'static str, count: u32 },
    Allocation(AllocFailure),
}

impl fmt::Display for DeltaCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DeltaCodecError::Truncated { need, have } => {
                write!(f, "BED8 delta truncated: need {need} bytes, have {have}")
            }
            DeltaCodecError::TrailingBytes { extra } => {
                write!(f, "BED8 delta has {extra} unexpected trailing bytes")
            }
            DeltaCodecError::BadMagic => write!(f, "BED8 delta magic mismatch"),
            DeltaCodecError::UnsupportedVersion { found } => {
                write!(f, "BED8 delta version {found} is not supported (expected {DELTA_FORMAT_VERSION})")
            }
            DeltaCodecError::InvalidDepth { depth } => {
                write!(f, "BED8 delta depth {depth} out of valid range 1..={MAX_DELTA_DEPTH}")
            }
            DeltaCodecError::NonZeroFlags { flags } => {
                write!(f, "BED8 delta has unknown reserved flags ({flags:#x})")
            }
            DeltaCodecError::InvalidKind { byte } => {
                write!(f, "BED8 delta contains unknown task kind byte {byte}")
            }
            DeltaCodecError::InvalidStage { byte } => {
                write!(f, "BED8 delta contains unknown stage byte {byte}")
            }
            DeltaCodecError::InvalidRowFlags { flags } => {
                write!(f, "BED8 delta contains inconsistent row flags ({flags:#x})")
            }
            DeltaCodecError::InvalidReaderFlags { flags } => {
                write!(f, "BED8 delta contains invalid reader-edge flags ({flags:#x})")
            }
            DeltaCodecError::InvalidOwedCellTag { tag } => {
                write!(f, "BED8 delta contains invalid owed-cell edit tag {tag}")
            }
            DeltaCodecError::ChecksumMismatch => {
                write!(f, "BED8 delta BLAKE3 integrity checksum mismatch")
            }
            DeltaCodecError::UnsortedOrDuplicate { what } => {
                write!(f, "BED8 delta contains out-of-order or duplicate entries in `{what}`")
            }
            DeltaCodecError::RowBothRetiredAndUpdated { task } => {
                write!(f, "BED8 delta both retires and updates task {task}")
            }
            DeltaCodecError::ChainBaseMismatch { .. } => {
                write!(f, "BED8 delta base_answer_digest does not match journal base")
            }
            DeltaCodecError::ChainParentMismatch { .. } => {
                write!(f, "BED8 delta parent_digest does not match previous delta head")
            }
            DeltaCodecError::ChainDepthMismatch { expected, found } => {
                write!(f, "BED8 delta depth mismatch: expected {expected}, found {found}")
            }
            DeltaCodecError::ChainTooDeep { max_depth } => {
                write!(f, "BED8 delta chain exceeds maximum depth {max_depth}")
            }
            DeltaCodecError::Allocation(cause) => write!(f, "BED8 delta allocation failed: {cause}"),
            DeltaCodecError::HostCountOverflow { what, count } => {
                write!(f, "BED8 delta {what} count {count} exceeds host capacity")
            }
            DeltaCodecError::CountOverflow { what, count } => {
                write!(f, "BED8 delta {what} count {count} exceeds wire capacity")
            }
        }
    }
}

impl core::error::Error for DeltaCodecError {}

impl From<AllocFailure> for DeltaCodecError {
    fn from(cause: AllocFailure) -> Self {
        Self::Allocation(cause)
    }
}

/// One cell digest update inside a `BED8` delta (`digest == ABSENT` means removed/undefined).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DeltaCell {
    pub cell: CellId,
    pub digest: ContentId,
    pub moved: Serial,
}

/// One reverse-index reader edge addition or removal inside a `BED8` delta.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DeltaReaderEdge {
    pub cell: CellId,
    pub reader: Name,
    pub added: bool,
    pub bloom: Option<ModBloom>,
}

/// One owed-cell addition (`Some(serial)`) or settlement (`None`) inside a `BED8` delta.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DeltaOwedCellEdit {
    pub cell: CellId,
    pub moved: Option<Serial>,
}

/// One added or updated row carried in a `BED8` delta record.
#[derive(PartialEq, Eq, Debug)]
#[blaze::linear]
pub struct DeltaRow {
    pub name: Name,
    pub key: Key,
    pub out: ContentId,
    pub serial: Serial,
    pub phase: Phase,
    pub file: Name,
    pub source: ContentId,
    pub flags: Flags,
    pub findings: u32,
    /// Defined cells and digests, strictly ascending by `Cell`.
    pub defines: CapVec<(Cell, ContentId)>,
    /// Reads in observation order, unique by `CellId`.
    pub reads: CapVec<(CellId, ContentId)>,
    /// Indices into `reads` sorted ascending by `CellId` for O(log reads) `read_of`.
    pub by_cell: CapVec<u32>,
}

fn wire_count(count: usize, what: &'static str) -> Result<u32, DeltaCodecError> {
    crate::pages::bep7::opt_u32(count).ok_or(DeltaCodecError::CountOverflow { what, count })
}

fn host_count(count: u32, what: &'static str) -> Result<usize, DeltaCodecError> {
    let Ok(value) = usize::try_from(count) else {
        return Err(DeltaCodecError::HostCountOverflow { what, count });
    };
    Ok(value)
}

// Check both columns before copying the inputs or reserving the encoded buffer.
fn row_counts(defines: usize, reads: usize) -> Result<(u32, u32), DeltaCodecError> {
    let defines = wire_count(defines, "row defines")?;
    let reads = wire_count(reads, "row reads")?;
    Ok((defines, reads))
}

fn find_entry<'a, T, K: Ord>(entries: &'a [T], key: &K, by: impl FnMut(&T) -> K) -> Option<&'a T> {
    match entries.binary_search_by_key(key, by) {
        Ok(index) => entries.get(index),
        Err(_) => None,
    }
}

impl DeltaRow {
    /// Builds a [`DeltaRow`] from its metadata, defines, and reads, sorting `defines` and
    /// building `by_cell` for O(log reads) binary search.
    pub fn build(
        name: Name,
        key: Key,
        out: ContentId,
        serial: Serial,
        phase: Phase,
        file: Name,
        source: ContentId,
        flags: Flags,
        findings: u32,
        defines_in: &[(Cell, ContentId)],
        reads_in: &[(CellId, ContentId)],
        alloc: Alloc<'_>,
    ) -> Result<Self, DeltaCodecError> {
        row_counts(defines_in.len(), reads_in.len())?;
        let mut defines = guard_column(with alloc = alloc { CapVec::try_from_slice(defines_in) }?, alloc);
        defines.as_mut_slice().sort_unstable_by_key(|&(cell, _)| cell);
        if defines.as_slice().windows(2).any(|w| matches!(w, [a, b] if a.0 >= b.0)) {
            return Err(DeltaCodecError::UnsortedOrDuplicate { what: "row defines" });
        }

        let reads = guard_column(with alloc = alloc { CapVec::try_from_slice(reads_in) }?, alloc);

        let by_cell = build_read_index(reads.as_slice(), alloc)?;
        Ok(Self {
            name,
            key,
            out,
            serial,
            phase,
            file,
            source,
            flags,
            findings,
            defines: LinearGuard::dismiss(defines),
            reads: LinearGuard::dismiss(reads),
            by_cell,
        })
    }

    /// Deep-clones this row using `alloc`.
    pub fn clone_in(&self, alloc: Alloc<'_>) -> Result<Self, DeltaCodecError> {
        let defines = guard_column(with alloc = alloc { CapVec::try_from_slice(self.defines.as_slice()) }?, alloc);
        let reads = guard_column(with alloc = alloc { CapVec::try_from_slice(self.reads.as_slice()) }?, alloc);
        let by_cell = guard_column(with alloc = alloc { CapVec::try_from_slice(self.by_cell.as_slice()) }?, alloc);
        Ok(Self {
            name: self.name,
            key: self.key,
            out: self.out,
            serial: self.serial,
            phase: self.phase,
            file: self.file,
            source: self.source,
            flags: self.flags,
            findings: self.findings,
            defines: LinearGuard::dismiss(defines),
            reads: LinearGuard::dismiss(reads),
            by_cell: LinearGuard::dismiss(by_cell),
        })
    }

    /// Projects this delta row onto the [`LastRow`] header expected by [`LastAnswer::row`].
    /// Returns a capacity error if either column exceeds the header's 32-bit count.
    pub fn to_last_row(&self) -> Result<LastRow, LastError> {
        let defines = LastError::row_count(self.name, "BED8 row defines", self.defines.len())?;
        let reads = LastError::row_count(self.name, "BED8 row reads", self.reads.len())?;
        Ok(LastRow {
            key: self.key,
            out: self.out,
            serial: self.serial,
            phase: self.phase,
            file: self.file,
            source: self.source,
            flags: self.flags,
            findings: self.findings,
            reads,
            defines,
        })
    }

    fn defined(&self, cell: Cell) -> ContentId {
        let defines = self.defines.as_slice();
        find_entry(defines, &cell, |entry| entry.0).map_or(ABSENT, |entry| entry.1)
    }

    /// Binary-searches `self.by_cell` for `cell` in `O(log reads)`.
    pub fn read_of(&self, cell: &CellId) -> ReadOf {
        let reads = self.reads.as_slice();
        let by_cell = self.by_cell.as_slice();
        let entry = |i: usize| by_cell.get(i).and_then(|&pos| read_at(reads, pos));
        let (found_idx, compared) = search(by_cell.len(), |i| {
            entry(i).map_or(Ordering::Greater, |(id, _)| id.cmp(cell))
        });
        let found = match found_idx.and_then(entry) {
            Some(&(_, seen)) => Found::Saw(seen),
            None => Found::NotRead,
        };
        ReadOf { found, compared }
    }
}

impl<'a> DropWith<Alloc<'a>> for DeltaRow {
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { defines, reads, by_cell, .. } = self;
        defines.drop_with(alloc);
        reads.drop_with(alloc);
        by_cell.drop_with(alloc);
    }
}

fn validate_read_index(reads: &[(CellId, ContentId)], order: &[u32]) -> Result<(), DeltaCodecError> {
    let invalid = DeltaCodecError::UnsortedOrDuplicate { what: "row reads" };
    if order.len() != reads.len() {
        return Err(invalid);
    }
    let mut previous = None;
    for &pos in order {
        let Some(&(cell, _)) = read_at(reads, pos) else { return Err(invalid) };
        if matches!(previous, Some(id) if id >= cell) {
            return Err(invalid);
        }
        previous = Some(cell);
    }
    Ok(())
}

fn build_read_index(reads: &[(CellId, ContentId)], alloc: Alloc<'_>) -> Result<CapVec<u32>, DeltaCodecError> {
    let count = wire_count(reads.len(), "row reads")?;
    let mut order = try_guarded_column::<u32>(reads.len(), alloc)?;
    with alloc = alloc {
        for idx in 0..count {
            order.push(idx);
        }
    }
    order.as_mut_slice().sort_unstable_by_key(|&i| read_at(reads, i).map(|r| r.0));
    validate_read_index(reads, order.as_slice())?;
    Ok(LinearGuard::dismiss(order))
}

/// Decoded, integrity-verified `BED8` incremental delta record.
#[derive(PartialEq, Eq, Debug)]
#[blaze::linear]
pub struct DeltaRecord(DeltaRecordFields);

/// Read-only columns of a verified [`DeltaRecord`].
#[derive(PartialEq, Eq, Debug)]
#[blaze::linear]
#[non_exhaustive]
pub struct DeltaRecordFields {
    pub delta_depth: u8,
    pub serial: Serial,
    pub base_answer_digest: [u8; 32],
    pub parent_digest: [u8; 32],
    /// Task names retired by this edit (strictly ascending, disjoint from `updated_rows`).
    pub retired_row_ids: CapVec<Name>,
    /// Added or updated rows (strictly ascending by `name`).
    pub updated_rows: CapVec<DeltaRow>,
    /// Cell digest / generation changes (strictly ascending by `cell`).
    pub cell_updates: CapVec<DeltaCell>,
    /// Reader reverse-index deltas (strictly ascending by `(cell, reader)`).
    pub reader_edits: CapVec<DeltaReaderEdge>,
    /// Owed-cell additions/settlements (strictly ascending by `cell`).
    pub owed_cell_edits: CapVec<DeltaOwedCellEdit>,
    /// BLAKE3 digest of this record's canonical encoded `BED8` bytes.
    pub record_digest: [u8; 32],
}

impl DeltaRecord {
    /// Borrow the verified columns without allowing mutation under the stored digest.
    pub fn fields(&self) -> &DeltaRecordFields {
        &self.0
    }

    /// Total number of dirty rows touched by this delta (`retired + updated`).
    #[inline]
    pub fn dirty_row_count(&self) -> usize {
        let fields = self.fields();
        fields.retired_row_ids.len().saturating_add(fields.updated_rows.len())
    }

    /// Encodes this delta into canonical, BLAKE3-checksummed `BED8` wire bytes.
    pub fn encode(&self) -> Result<CapVec<u8>, DeltaCodecError> using alloc: Alloc<'_> {
        let fields = self.fields();
        if fields.delta_depth == 0 || fields.delta_depth > MAX_DELTA_DEPTH {
            return Err(DeltaCodecError::InvalidDepth { depth: fields.delta_depth });
        }
        validate_generations(fields.serial, fields.updated_rows.as_slice(), fields.cell_updates.as_slice(), fields.owed_cell_edits.as_slice())?;
        validate_delta_sections(
            fields.retired_row_ids.as_slice(),
            fields.updated_rows.as_slice(),
            fields.cell_updates.as_slice(),
            fields.reader_edits.as_slice(),
            fields.owed_cell_edits.as_slice(),
        )?;

        let retired_count = wire_count(fields.retired_row_ids.len(), "retired_row_ids")?;
        let updated_count = wire_count(fields.updated_rows.len(), "updated_rows")?;
        let cell_count = wire_count(fields.cell_updates.len(), "cell_updates")?;
        let reader_count = wire_count(fields.reader_edits.len(), "reader_edits")?;
        let owed_cell_count = wire_count(fields.owed_cell_edits.len(), "owed_cell_edits")?;

        let encoded_len = estimate_encoded_bytes(fields);
        let mut out = LinearGuard::new(CapVec::try_with_capacity(encoded_len)?, |v: CapVec<u8>| v.drop_with(alloc));
        out.extend_from_slice(DELTA_MAGIC);
        out.extend_from_slice(&DELTA_FORMAT_VERSION.to_le_bytes());
        out.push(fields.delta_depth);
        out.push(0); // reserved flags
        out.extend_from_slice(&fields.serial.0.to_le_bytes());
        out.extend_from_slice(&fields.base_answer_digest);
        out.extend_from_slice(&fields.parent_digest);
        out.extend_from_slice(&retired_count.to_le_bytes());
        out.extend_from_slice(&updated_count.to_le_bytes());
        out.extend_from_slice(&cell_count.to_le_bytes());
        out.extend_from_slice(&reader_count.to_le_bytes());
        out.extend_from_slice(&owed_cell_count.to_le_bytes());

        for &name in fields.retired_row_ids.as_slice() {
            put_name(&mut out, name);
        }
        for row in fields.updated_rows.as_slice() {
            put_delta_row(&mut out, row)?;
        }
        for cell in fields.cell_updates.as_slice() {
            put_cell_id(&mut out, &cell.cell);
            out.extend_from_slice(&cell.digest.0);
            out.extend_from_slice(&cell.moved.0.to_le_bytes());
        }
        for edge in fields.reader_edits.as_slice() {
            put_cell_id(&mut out, &edge.cell);
            put_name(&mut out, edge.reader);
            let mut flags = 0u8;
            if edge.added {
                flags |= READER_FLAG_ADDED;
            }
            if edge.bloom.is_some() {
                flags |= READER_FLAG_HAS_BLOOM;
            }
            out.push(flags);
            if let Some(bloom) = edge.bloom {
                out.extend_from_slice(&bloom.0.to_le_bytes());
            }
        }
        for owed in fields.owed_cell_edits.as_slice() {
            put_cell_id(&mut out, &owed.cell);
            match owed.moved {
                Some(serial) => {
                    out.push(OWED_CELL_ACTIVE);
                    out.extend_from_slice(&serial.0.to_le_bytes());
                }
                None => out.push(OWED_CELL_SETTLED),
            }
        }

        let checksum = ContentId::of(DELTA_CHECKSUM_DOMAIN, out.as_slice()).0;
        out.extend_from_slice(&checksum);
        Ok(LinearGuard::dismiss(out))
    }

    /// Decodes and verifies a canonical `BED8` byte slice (checks magic, version, depth,
    /// BLAKE3 checksum, strict ordering, and disjointness before returning).
    pub fn decode(bytes: &[u8], alloc: Alloc<'_>) -> Result<Self, DeltaCodecError> {
        let min_len = HEADER_BYTES + CHECKSUM_BYTES;
        if bytes.len() < min_len {
            return Err(DeltaCodecError::Truncated { need: min_len, have: bytes.len() });
        }
        if !bytes.starts_with(DELTA_MAGIC) {
            return Err(DeltaCodecError::BadMagic);
        }
        let version = read_u16_le(bytes, 4)?;
        if version != DELTA_FORMAT_VERSION {
            return Err(DeltaCodecError::UnsupportedVersion { found: version });
        }
        let mut header = 6;
        let delta_depth = take_u8(bytes, &mut header)?;
        if delta_depth == 0 || delta_depth > MAX_DELTA_DEPTH {
            return Err(DeltaCodecError::InvalidDepth { depth: delta_depth });
        }
        let flags = take_u8(bytes, &mut header)?;
        if flags != 0 {
            return Err(DeltaCodecError::NonZeroFlags { flags });
        }

        // Rule 74: verify the BLAKE3 checksum over header || body before parsing variable entries.
        let truncated = DeltaCodecError::Truncated { need: min_len, have: bytes.len() };
        let payload_end = bytes.len().checked_sub(CHECKSUM_BYTES).ok_or(truncated)?;
        let body = bytes.get(..payload_end).ok_or(truncated)?;
        let expected_checksum = ContentId::of(DELTA_CHECKSUM_DOMAIN, body).0;
        if bytes.get(payload_end..) != Some(expected_checksum.as_slice()) {
            return Err(DeltaCodecError::ChecksumMismatch);
        }

        let serial = Serial(read_u64_le(bytes, 8)?);
        let base_answer_digest = read_array32(bytes, 16)?;
        let parent_digest = read_array32(bytes, 48)?;
        let retired_count = host_count(read_u32_le(bytes, 80)?, "retired_row_ids")?;
        let updated_count = host_count(read_u32_le(bytes, 84)?, "updated_rows")?;
        let cell_count = host_count(read_u32_le(bytes, 88)?, "cell_updates")?;
        let reader_count = host_count(read_u32_le(bytes, 92)?, "reader_edits")?;
        let owed_cell_count = host_count(read_u32_le(bytes, 96)?, "owed_cell_edits")?;

        let mut cursor = HEADER_BYTES;

        // Pre-validate section minimum byte footprints before allocating capacity (Rule 74 trust bound).
        let capacity = section_capacity::<Name>(body.len(), cursor, retired_count, NAME_BYTES)?;
        let mut retired_row_ids = try_guarded_column::<Name>(capacity, alloc)?;
        for _ in 0..retired_count {
            let name = take_name(body, &mut cursor)?;
            with alloc = alloc {
                retired_row_ids.try_push(name).map_err(|r| r.why)?;
            }
        }

        let capacity = section_capacity::<DeltaRow>(body.len(), cursor, updated_count, DELTA_ROW_MIN_BYTES)?;
        let mut updated_rows = LinearGuard::new(
            with alloc = alloc { CapVec::try_with_capacity(capacity) }?,
            |v: CapVec<DeltaRow>| v.drop_with_each(alloc, alloc),
        );
        for _ in 0..updated_count {
            with alloc = alloc {
                updated_rows.try_reserve(1)?;
            }
            let row = take_delta_row(body, &mut cursor, alloc)?;
            with alloc = alloc {
                updated_rows.push(row);
            }
        }

        let capacity = section_capacity::<DeltaCell>(body.len(), cursor, cell_count, DELTA_CELL_BYTES)?;
        let mut cell_updates = try_guarded_column::<DeltaCell>(capacity, alloc)?;
        for _ in 0..cell_count {
            let cell = take_cell_id(body, &mut cursor)?;
            let digest = ContentId(take_array::<32>(body, &mut cursor)?);
            let moved = Serial(take_u64_le(body, &mut cursor)?);
            with alloc = alloc {
                cell_updates.try_push(DeltaCell { cell, digest, moved }).map_err(|r| r.why)?;
            }
        }

        let capacity = section_capacity::<DeltaReaderEdge>(body.len(), cursor, reader_count, DELTA_READER_MIN_BYTES)?;
        let mut reader_edits = try_guarded_column::<DeltaReaderEdge>(capacity, alloc)?;
        for _ in 0..reader_count {
            let cell = take_cell_id(body, &mut cursor)?;
            let reader = take_name(body, &mut cursor)?;
            let edge_flags = take_u8(body, &mut cursor)?;
            if (edge_flags & !READER_FLAGS_MASK) != 0 {
                return Err(DeltaCodecError::InvalidReaderFlags { flags: edge_flags });
            }
            let added = (edge_flags & READER_FLAG_ADDED) != 0;
            let bloom = if (edge_flags & READER_FLAG_HAS_BLOOM) != 0 {
                Some(ModBloom::new(take_u128_le(body, &mut cursor)?))
            } else {
                None
            };
            with alloc = alloc {
                reader_edits.try_push(DeltaReaderEdge { cell, reader, added, bloom }).map_err(|r| r.why)?;
            }
        }

        let capacity = section_capacity::<DeltaOwedCellEdit>(body.len(), cursor, owed_cell_count, DELTA_OWED_CELL_MIN_BYTES)?;
        let mut owed_cell_edits = try_guarded_column::<DeltaOwedCellEdit>(capacity, alloc)?;
        for _ in 0..owed_cell_count {
            let cell = take_cell_id(body, &mut cursor)?;
            let tag = take_u8(body, &mut cursor)?;
            let moved = match tag {
                OWED_CELL_SETTLED => None,
                OWED_CELL_ACTIVE => Some(Serial(take_u64_le(body, &mut cursor)?)),
                other => return Err(DeltaCodecError::InvalidOwedCellTag { tag: other }),
            };
            with alloc = alloc {
                owed_cell_edits.try_push(DeltaOwedCellEdit { cell, moved }).map_err(|r| r.why)?;
            }
        }

        if cursor != payload_end {
            return Err(DeltaCodecError::TrailingBytes { extra: payload_end.saturating_sub(cursor) });
        }

        validate_delta_sections(
            retired_row_ids.as_slice(),
            updated_rows.as_slice(),
            cell_updates.as_slice(),
            reader_edits.as_slice(),
            owed_cell_edits.as_slice(),
        )?;

        validate_generations(serial, updated_rows.as_slice(), cell_updates.as_slice(), owed_cell_edits.as_slice())?;
        let record_digest = content_key(bytes).0.0;
        Ok(Self(DeltaRecordFields {
            delta_depth,
            serial,
            base_answer_digest,
            parent_digest,
            retired_row_ids: LinearGuard::dismiss(retired_row_ids),
            updated_rows: LinearGuard::dismiss(updated_rows),
            cell_updates: LinearGuard::dismiss(cell_updates),
            reader_edits: LinearGuard::dismiss(reader_edits),
            owed_cell_edits: LinearGuard::dismiss(owed_cell_edits),
            record_digest,
        }))
    }
}

impl<'a> DropWith<Alloc<'a>> for DeltaRecord {
    fn drop_with(self, alloc: Alloc<'a>) {
        let DeltaRecordFields { retired_row_ids, updated_rows, cell_updates, reader_edits, owed_cell_edits, .. } = self.0;
        retired_row_ids.drop_with(alloc);
        updated_rows.drop_with_each(alloc, alloc);
        cell_updates.drop_with(alloc);
        reader_edits.drop_with(alloc);
        owed_cell_edits.drop_with(alloc);
    }
}

/// Unencoded per-request dirty edit handed to [`DeltaJournal::commit_delta`].
#[blaze::linear]
pub struct DeltaEdit {
    pub serial: Serial,
    pub retired_row_ids: CapVec<Name>,
    pub updated_rows: CapVec<DeltaRow>,
    pub cell_updates: CapVec<DeltaCell>,
    pub reader_edits: CapVec<DeltaReaderEdge>,
    pub owed_cell_edits: CapVec<DeltaOwedCellEdit>,
}

impl DeltaEdit {
    /// Creates an empty edit for `serial`.
    pub const fn new(serial: Serial) -> Self {
        Self {
            serial,
            retired_row_ids: CapVec::new(),
            updated_rows: CapVec::new(),
            cell_updates: CapVec::new(),
            reader_edits: CapVec::new(),
            owed_cell_edits: CapVec::new(),
        }
    }

    /// Total number of dirty rows in this edit (`retired + updated`).
    #[inline]
    pub fn dirty_row_count(&self) -> usize {
        self.retired_row_ids.len().saturating_add(self.updated_rows.len())
    }

    /// Canonicalizes (sorts & deduplicates) sections so callers may append edits in any order.
    pub fn canonicalize(&mut self, alloc: Alloc<'_>) -> Result<(), DeltaCodecError> {
        self.retired_row_ids.as_mut_slice().sort_unstable();
        self.retired_row_ids.dedup();

        sort_delta_rows_by_name(&mut self.updated_rows, alloc)?;
        if self.updated_rows.as_slice().windows(2).any(|w| matches!(w, [a, b] if a.name >= b.name)) {
            return Err(DeltaCodecError::UnsortedOrDuplicate { what: "updated_rows" });
        }
        for &retired in self.retired_row_ids.as_slice() {
            if self.updated_rows.as_slice().binary_search_by_key(&retired, |r| r.name).is_ok() {
                return Err(DeltaCodecError::RowBothRetiredAndUpdated { task: retired });
            }
        }

        self.cell_updates.as_mut_slice().sort_unstable_by_key(|c| c.cell);
        if self.cell_updates.as_slice().windows(2).any(|w| matches!(w, [a, b] if a.cell >= b.cell)) {
            return Err(DeltaCodecError::UnsortedOrDuplicate { what: "cell_updates" });
        }

        self.reader_edits.as_mut_slice().sort_unstable_by_key(|e| (e.cell, e.reader));
        if self.reader_edits.as_slice().windows(2).any(|w| matches!(w, [a, b] if (a.cell, a.reader) >= (b.cell, b.reader))) {
            return Err(DeltaCodecError::UnsortedOrDuplicate { what: "reader_edits" });
        }

        self.owed_cell_edits.as_mut_slice().sort_unstable_by_key(|e| e.cell);
        if self.owed_cell_edits.as_slice().windows(2).any(|w| matches!(w, [a, b] if a.cell >= b.cell)) {
            return Err(DeltaCodecError::UnsortedOrDuplicate { what: "owed_cell_edits" });
        }
        Ok(())
    }
}

impl<'a> DropWith<Alloc<'a>> for DeltaEdit {
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { retired_row_ids, updated_rows, cell_updates, reader_edits, owed_cell_edits, .. } = self;
        retired_row_ids.drop_with(alloc);
        updated_rows.drop_with_each(alloc, alloc);
        cell_updates.drop_with(alloc);
        reader_edits.drop_with(alloc);
        owed_cell_edits.drop_with(alloc);
    }
}

/// Net folded changes produced when a `BED8` delta chain hits [`MAX_DELTA_DEPTH`] or the dirty
/// threshold and must roll up into a fresh `BEP9` base answer.
#[blaze::linear]
pub struct FoldedDelta {
    parent_digest: [u8; 32],
    pub serial: Serial,
    pub retired_row_ids: CapVec<Name>,
    pub updated_rows: CapVec<DeltaRow>,
    pub cell_updates: CapVec<DeltaCell>,
    pub reader_edits: CapVec<DeltaReaderEdge>,
    pub owed_cell_edits: CapVec<DeltaOwedCellEdit>,
}

impl<'a> DropWith<Alloc<'a>> for FoldedDelta {
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { retired_row_ids, updated_rows, cell_updates, reader_edits, owed_cell_edits, .. } = self;
        retired_row_ids.drop_with(alloc);
        updated_rows.drop_with_each(alloc, alloc);
        cell_updates.drop_with(alloc);
        reader_edits.drop_with(alloc);
        owed_cell_edits.drop_with(alloc);
    }
}

/// Result of [`DeltaJournal::commit_delta`].
#[blaze::linear]
pub enum DeltaCommitOutcome {
    /// Committed as an `O(N_dirty)` `BED8` delta record on top of the existing `BEP9` base.
    Delta {
        encoded: CapVec<u8>,
        record_digest: [u8; 32],
        stats: AnswerCommitStats,
    },
    /// Delta chain reached [`MAX_DELTA_DEPTH`] or dirty threshold; caller must write a fresh
    /// `BEP9` base applying `folded` and then call [`DeltaJournal::record_full_rollup`].
    RequiresFullRollup {
        folded: FoldedDelta,
        stats: AnswerCommitStats,
    },
}

impl DeltaCommitOutcome {
    /// Returns the explicit commit stats for either outcome.
    pub fn stats(&self) -> AnswerCommitStats {
        match self {
            DeltaCommitOutcome::Delta { stats, .. }
            | DeltaCommitOutcome::RequiresFullRollup { stats, .. } => *stats,
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for DeltaCommitOutcome {
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            DeltaCommitOutcome::Delta { encoded, .. } => encoded.drop_with(alloc),
            DeltaCommitOutcome::RequiresFullRollup { folded, .. } => folded.drop_with(alloc),
        }
    }
}

/// Stateful sans-IO journal tracking the current `BEP9` base answer and up to [`MAX_DELTA_DEPTH`]
/// chained `BED8` delta overlays.
#[blaze::linear]
pub struct DeltaJournal {
    base_answer_digest: [u8; 32],
    base_rows: usize,
    base_bytes: u64,
    base_serial: Serial,
    deltas: CapVec<DeltaRecord>,
}

impl DeltaJournal {
    /// Opens a fresh journal anchored at an immutable `BEP9` base answer.
    pub const fn new(base_answer_digest: [u8; 32], base_rows: usize, base_bytes: u64) -> Self {
        Self {
            base_answer_digest,
            base_rows,
            base_bytes,
            base_serial: Serial(0),
            deltas: CapVec::new(),
        }
    }

    /// Digest of the immutable `BEP9` base answer.
    #[inline]
    pub const fn base_answer_digest(&self) -> [u8; 32] {
        self.base_answer_digest
    }

    /// Current delta chain depth (`0..=MAX_DELTA_DEPTH`).
    #[inline]
    pub fn delta_depth(&self) -> u8 {
        u8::try_from(self.deltas.len()).unwrap_or(MAX_DELTA_DEPTH)
    }

    /// Digest of the current tip (`base_answer_digest` when depth is `0`, otherwise the latest
    /// `BED8` delta record's digest).
    pub fn head_digest(&self) -> [u8; 32] {
        match self.deltas.as_slice().last() {
            Some(last) => last.fields().record_digest,
            None => self.base_answer_digest,
        }
    }

    /// Borrowed slice of verified deltas in oldest-to-newest order.
    #[inline]
    pub fn deltas(&self) -> &[DeltaRecord] {
        self.deltas.as_slice()
    }

    fn validate_next_serial(&self, serial: Serial) -> Result<(), DeltaCodecError> {
        if serial <= self.deltas.as_slice().last().map_or(self.base_serial, |head| head.fields().serial) {
            return Err(DeltaCodecError::UnsortedOrDuplicate { what: "chain serials" });
        }
        Ok(())
    }

    /// Appends an already-decoded `BED8` delta record loaded from persistent storage, verifying
    /// base digest, parent linkage, and monotonic depth.
    pub fn push_verified_delta(&mut self, record: DeltaRecord, alloc: Alloc<'_>) -> Result<(), DeltaCodecError> {
        let guard = LinearGuard::new(record, |r: DeltaRecord| r.drop_with(alloc));
        let expected_depth = self.delta_depth().checked_add(1).ok_or(DeltaCodecError::ChainTooDeep {
            max_depth: MAX_DELTA_DEPTH,
        })?;
        if expected_depth > MAX_DELTA_DEPTH {
            return Err(DeltaCodecError::ChainTooDeep { max_depth: MAX_DELTA_DEPTH });
        }
        let fields = guard.fields();
        if fields.base_answer_digest != self.base_answer_digest {
            return Err(DeltaCodecError::ChainBaseMismatch {
                expected: self.base_answer_digest,
                found: fields.base_answer_digest,
            });
        }
        let expected_parent = self.head_digest();
        if fields.parent_digest != expected_parent {
            return Err(DeltaCodecError::ChainParentMismatch {
                expected: expected_parent,
                found: fields.parent_digest,
            });
        }
        if fields.delta_depth != expected_depth {
            return Err(DeltaCodecError::ChainDepthMismatch {
                expected: expected_depth,
                found: fields.delta_depth,
            });
        }
        self.validate_next_serial(fields.serial)?;
        validate_cell_history(self.deltas(), fields.cell_updates.as_slice())?;
        with alloc = alloc {
            // A failed growth must unwind through the guard that owns the nested rows.
            self.deltas.try_reserve(1)?;
            self.deltas.push(LinearGuard::dismiss(guard));
        }
        Ok(())
    }

    /// Commits `edit` as either an `O(N_dirty)` `BED8` delta or a compaction rollup request.
    pub fn commit_delta(&mut self, edit: DeltaEdit, alloc: Alloc<'_>) -> Result<DeltaCommitOutcome, DeltaCodecError> {
        let mut edit_guard = LinearGuard::new(edit, |e: DeltaEdit| e.drop_with(alloc));
        self.validate_next_serial(edit_guard.serial)?;
        edit_guard.canonicalize(alloc)?;
        validate_cell_history(self.deltas(), edit_guard.cell_updates.as_slice())?;

        let dirty_rows = edit_guard.dirty_row_count();
        let current_depth = self.delta_depth();
        match decide_commit_mode(self.base_rows, dirty_rows, current_depth) {
            CommitDecision::Delta { next_depth } => {
                let DeltaEdit {
                    serial,
                    retired_row_ids,
                    updated_rows,
                    cell_updates,
                    reader_edits,
                    owed_cell_edits,
                } = LinearGuard::dismiss(edit_guard);
                let mut record = LinearGuard::new(
                    DeltaRecord(DeltaRecordFields {
                        delta_depth: next_depth,
                        serial,
                        base_answer_digest: self.base_answer_digest,
                        parent_digest: self.head_digest(),
                        retired_row_ids,
                        updated_rows,
                        cell_updates,
                        reader_edits,
                        owed_cell_edits,
                        record_digest: [0u8; 32],
                    }),
                    |r: DeltaRecord| r.drop_with(alloc),
                );
                let encoded = LinearGuard::new(
                    with alloc = alloc { record.encode()? },
                    |v: CapVec<u8>| v.drop_with(alloc),
                );
                let digest = content_key(encoded.as_slice()).0.0;
                record.0.record_digest = digest;

                let Ok(delta_bytes_written) = u64::try_from(encoded.len()) else {
                    return Err(DeltaCodecError::CountOverflow { what: "encoded bytes", count: encoded.len() });
                };
                let base_bytes_avoided = self.base_bytes.saturating_sub(delta_bytes_written);

                with alloc = alloc {
                    self.deltas.try_reserve(1)?;
                    self.deltas.push(LinearGuard::dismiss(record));
                }

                let stats = AnswerCommitStats {
                    answer_commit_mode: AnswerCommitMode::Delta,
                    full_reason: None,
                    dirty_rows,
                    base_rows: self.base_rows,
                    delta_depth: next_depth,
                    delta_bytes_written,
                    base_bytes_avoided,
                };
                Ok(DeltaCommitOutcome::Delta {
                    encoded: LinearGuard::dismiss(encoded),
                    record_digest: digest,
                    stats,
                })
            }
            CommitDecision::Full { reason } => {
                validate_delta_sections(
                    edit_guard.retired_row_ids.as_slice(), edit_guard.updated_rows.as_slice(), edit_guard.cell_updates.as_slice(),
                    edit_guard.reader_edits.as_slice(), edit_guard.owed_cell_edits.as_slice(),
                )?;
                validate_generations(
                    edit_guard.serial, edit_guard.updated_rows.as_slice(),
                    edit_guard.cell_updates.as_slice(), edit_guard.owed_cell_edits.as_slice(),
                )?;
                let incoming = LinearGuard::dismiss(edit_guard);
                let folded = fold_chain_with_edit(self.deltas.as_slice(), self.head_digest(), incoming, alloc)?;
                let stats = AnswerCommitStats {
                    answer_commit_mode: AnswerCommitMode::Full,
                    full_reason: Some(reason),
                    dirty_rows,
                    base_rows: self.base_rows,
                    delta_depth: 0,
                    delta_bytes_written: 0,
                    base_bytes_avoided: 0,
                };
                Ok(DeltaCommitOutcome::RequiresFullRollup { folded, stats })
            }
        }
    }

    /// Confirm the fold that produced the persisted base. A competing commit
    /// invalidates the proposal and must never be discarded by a late writer.
    pub fn record_full_rollup(
        &mut self,
        folded: &FoldedDelta,
        new_base_digest: [u8; 32],
        new_base_rows: usize,
        new_base_bytes: u64,
        alloc: Alloc<'_>,
    ) -> Result<(), DeltaCodecError> {
        let expected = self.head_digest();
        if folded.parent_digest != expected {
            return Err(DeltaCodecError::ChainParentMismatch { expected, found: folded.parent_digest });
        }
        self.validate_next_serial(folded.serial)?;
        self.base_serial = folded.serial;
        while let Some(delta) = self.deltas.pop() {
            delta.drop_with(alloc);
        }
        self.base_answer_digest = new_base_digest;
        self.base_rows = new_base_rows;
        self.base_bytes = new_base_bytes;
        Ok(())
    }

    /// Opens an O(1)-indexed [`DeltaAnswerView`] over `base` and all active chained deltas.
    pub fn view<'b, L: LastAnswer<Task = Name, Cell = CellId>>(
        &'b self,
        base: &'b L,
        alloc: Alloc<'_>,
    ) -> Result<DeltaAnswerView<'b, L>, DeltaCodecError> {
        if base.serial() < self.base_serial {
            return Err(DeltaCodecError::UnsortedOrDuplicate { what: "stale rollup base" });
        }
        DeltaAnswerView::open(base, self.deltas.as_slice(), alloc)
    }
}

impl<'a> DropWith<Alloc<'a>> for DeltaJournal {
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { deltas, .. } = self;
        deltas.drop_with_each(alloc, alloc);
    }
}

#[derive(Clone, Copy)]
enum RowOverride<'b> {
    Retired,
    Updated { delta_idx: usize, row: &'b DeltaRow },
}

// A replaced row supplies its full read set even when the journal only
// supplies changed masks. Never inherit a mask from a previous incarnation.
fn missing_reader_edges(
    rows: &[DeltaRow],
    edits: &[DeltaReaderEdge],
    mut emit: impl FnMut(DeltaReaderEdge) -> Result<(), AllocFailure>,
) -> Result<(), AllocFailure> {
    for row in rows {
        for &(cell, _) in row.reads.as_slice() {
            let key = (cell, row.name);
            if edits.binary_search_by_key(&key, |e| (e.cell, e.reader)).is_err() {
                emit(DeltaReaderEdge { cell, reader: row.name, added: true, bloom: None })?;
            }
        }
    }
    Ok(())
}

/// Compact in-memory lookup index built once from `<= 8` `BED8` deltas so every row, cell, and
/// reader query resolves in O(log K) where `K` is only the dirty set (never touching `BEP9` base
/// pages for overridden keys).
#[blaze::linear]
struct DeltaOverlayIndex<'b> {
    rows: CapVec<(Name, RowOverride<'b>)>,
    cells: CapVec<DeltaCell>,
    readers: CapVec<DeltaReaderEdge>,
    owed_cells: CapVec<DeltaOwedCellEdit>,
}

impl<'b> DeltaOverlayIndex<'b> {
    fn build(deltas: &'b [DeltaRecord], alloc: Alloc<'_>) -> Result<Self, DeltaCodecError> {
        let mut total_rows = 0usize;
        let mut total_cells = 0usize;
        let mut total_readers = 0usize;
        let mut total_owed_cells = 0usize;
        for record in deltas {
            total_rows = total_rows.saturating_add(record.dirty_row_count());
            let delta = record.fields();
            total_cells = total_cells.saturating_add(delta.cell_updates.len());
            total_readers = total_readers.saturating_add(delta.reader_edits.len());
            total_owed_cells = total_owed_cells.saturating_add(delta.owed_cell_edits.len());
        }

        // Collect tagged entries with sequence numbers so newest delta wins deterministically.
        let mut raw_rows = try_guarded_column(total_rows, alloc)?;
        let mut raw_cells = try_guarded_column(total_cells, alloc)?;
        let mut raw_readers = try_guarded_column(total_readers, alloc)?;
        let mut raw_owed_cells = try_guarded_column(total_owed_cells, alloc)?;

        for (seq, record) in deltas.iter().enumerate() {
            let delta = record.fields();
            with alloc = alloc {
                for &name in delta.retired_row_ids.as_slice() {
                    raw_rows.push((name, seq, RowOverride::Retired));
                }
                for row in delta.updated_rows.as_slice() {
                    raw_rows.push((row.name, seq, RowOverride::Updated { delta_idx: seq, row }));
                }
                for &cell in delta.cell_updates.as_slice() {
                    raw_cells.push((seq, cell));
                }
                for &edge in delta.reader_edits.as_slice() {
                    raw_readers.try_push((seq, edge)).map_err(|r| r.why)?;
                }
                missing_reader_edges(delta.updated_rows.as_slice(), delta.reader_edits.as_slice(), |edge| {
                    raw_readers.try_push((seq, edge)).map_err(|r| r.why)
                })?;
                for &owed in delta.owed_cell_edits.as_slice() {
                    raw_owed_cells.push((seq, owed));
                }
            }
        }

        raw_rows.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        let mut rows = try_guarded_column::<(Name, RowOverride<'b>)>(raw_rows.len(), alloc)?;
        for &(name, _, ov) in raw_rows.as_slice() {
            if let Some(last) = rows.as_mut_slice().last_mut().filter(|last| last.0 == name) {
                last.1 = ov;
            } else {
                with alloc = alloc {
                    rows.push((name, ov));
                }
            }
        }
        drop(raw_rows);

        raw_cells.as_mut_slice().sort_unstable_by(|a, b| a.1.cell.cmp(&b.1.cell).then_with(|| a.0.cmp(&b.0)));
        let mut cells = try_guarded_column::<DeltaCell>(raw_cells.len(), alloc)?;
        for &(_, cell) in raw_cells.as_slice() {
            if let Some(last) = cells.as_mut_slice().last_mut().filter(|last| last.cell == cell.cell) {
                *last = cell;
            } else {
                with alloc = alloc {
                    cells.push(cell);
                }
            }
        }
        drop(raw_cells);

        raw_readers
            .as_mut_slice()
            .sort_unstable_by(|a, b| (a.1.cell, a.1.reader).cmp(&(b.1.cell, b.1.reader)).then_with(|| a.0.cmp(&b.0)));
        let mut readers = try_guarded_column::<DeltaReaderEdge>(raw_readers.len(), alloc)?;
        for &(seq, mut edge) in raw_readers.as_slice() {
            if let Some(&(_, change)) = find_entry(rows.as_slice(), &edge.reader, |r| r.0) {
                let obsolete = match change {
                    RowOverride::Retired => true,
                    RowOverride::Updated { delta_idx, .. } => delta_idx > seq,
                };
                if obsolete {
                    edge.added = false;
                    edge.bloom = None;
                }
            }
            if let Some(last) = readers.as_mut_slice().last_mut()
                .filter(|last| last.cell == edge.cell && last.reader == edge.reader)
            {
                *last = edge;
            } else {
                with alloc = alloc {
                    readers.push(edge);
                }
            }
        }
        drop(raw_readers);

        raw_owed_cells
            .as_mut_slice()
            .sort_unstable_by(|a, b| a.1.cell.cmp(&b.1.cell).then_with(|| a.0.cmp(&b.0)));
        let mut owed_cells = try_guarded_column::<DeltaOwedCellEdit>(raw_owed_cells.len(), alloc)?;
        for &(_, owed) in raw_owed_cells.as_slice() {
            if let Some(last) = owed_cells.as_mut_slice().last_mut().filter(|last| last.cell == owed.cell) {
                *last = owed;
            } else {
                with alloc = alloc {
                    owed_cells.push(owed);
                }
            }
        }
        Ok(Self {
            rows: LinearGuard::dismiss(rows),
            cells: LinearGuard::dismiss(cells),
            readers: LinearGuard::dismiss(readers),
            owed_cells: LinearGuard::dismiss(owed_cells),
        })
    }

    fn owed_edit(&self, id: &CellId) -> Option<DeltaOwedCellEdit> {
        let edits = self.owed_cells.as_slice();
        find_entry(edits, id, |e| e.cell).copied()
    }

    fn row(&self, name: Name) -> Option<RowOverride<'b>> {
        find_entry(self.rows.as_slice(), &name, |r| r.0).map(|r| r.1)
    }

    fn cell(&self, id: &CellId) -> Option<DeltaCell> {
        find_entry(self.cells.as_slice(), id, |c| c.cell).copied()
    }

    fn reader_edits_for(&self, cell: &CellId) -> &[DeltaReaderEdge] {
        let slice = self.readers.as_slice();
        let start = slice.partition_point(|e| e.cell < *cell);
        let end = slice.partition_point(|e| e.cell <= *cell);
        slice.get(start..end).unwrap_or_default()
    }

    fn reader_edit(&self, cell: &CellId, reader: Name) -> Option<DeltaReaderEdge> {
        let slice = self.readers.as_slice();
        find_entry(slice, &(*cell, reader), |e| (e.cell, e.reader)).copied()
    }
}

impl<'a> DropWith<Alloc<'a>> for DeltaOverlayIndex<'_> {
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { rows, cells, readers, owed_cells } = self;
        rows.drop_with(alloc);
        cells.drop_with(alloc);
        readers.drop_with(alloc);
        owed_cells.drop_with(alloc);
    }
}

/// Iterator over a row's read cells returned by [`DeltaAnswerView::reads`].
pub enum DeltaReads<'r, B: Iterator<Item = CellId>> {
    Delta(slice::Iter<'r, (CellId, ContentId)>),
    Base(B),
}

impl<B: Iterator<Item = CellId>> Iterator for DeltaReads<'_, B> {
    type Item = CellId;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            DeltaReads::Delta(iter) => iter.next().map(|&(cell, _)| cell),
            DeltaReads::Base(iter) => iter.next(),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            DeltaReads::Delta(iter) => iter.size_hint(),
            DeltaReads::Base(iter) => iter.size_hint(),
        }
    }
}

/// Iterator over a row's defined cells returned by [`DeltaAnswerView::defines`].
pub enum DeltaDefines<'r, B: Iterator<Item = (CellId, CellDigest)>> {
    Delta {
        of: Name,
        inner: slice::Iter<'r, (Cell, ContentId)>,
    },
    Base(B),
}

impl<B: Iterator<Item = (CellId, CellDigest)>> Iterator for DeltaDefines<'_, B> {
    type Item = (CellId, CellDigest);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            DeltaDefines::Delta { of, inner } => inner.next().map(|&(cell, digest)| {
                let d = if digest == ABSENT { CellDigest::ABSENT } else { CellDigest::of(&digest) };
                (CellId { of: *of, cell }, d)
            }),
            DeltaDefines::Base(iter) => iter.next(),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            DeltaDefines::Delta { inner, .. } => inner.size_hint(),
            DeltaDefines::Base(iter) => iter.size_hint(),
        }
    }
}

/// Iterator over a row's seen digests returned by [`DeltaAnswerView::seen`].
pub enum DeltaSeen<'r, B: Iterator<Item = (CellId, ContentId)>> {
    Delta(slice::Iter<'r, (CellId, ContentId)>),
    Base(B),
}

impl<B: Iterator<Item = (CellId, ContentId)>> Iterator for DeltaSeen<'_, B> {
    type Item = (CellId, ContentId);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            DeltaSeen::Delta(iter) => iter.next().copied(),
            DeltaSeen::Base(iter) => iter.next(),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            DeltaSeen::Delta(iter) => iter.size_hint(),
            DeltaSeen::Base(iter) => iter.size_hint(),
        }
    }
}

/// Live [`LastAnswer`] view resolving queries against up to [`MAX_DELTA_DEPTH`] `BED8` delta
/// overlays first and falling back to the immutable `BEP9` base answer for untouched rows/cells.
#[blaze::linear]
pub struct DeltaAnswerView<'b, L: LastAnswer<Task = Name, Cell = CellId>> {
    base: &'b L,
    deltas: &'b [DeltaRecord],
    index: DeltaOverlayIndex<'b>,
    invalid: Option<LastError>,
    /// Latest non-inline overrides in (file, name) order. Rollup never needs this column.
    by_file: CapVec<(Name, Name)>,
}

impl<'b, L: LastAnswer<Task = Name, Cell = CellId>> DeltaAnswerView<'b, L> {
    /// Opens a delta overlay view over `base` and `deltas` (oldest-to-newest).
    pub fn open(base: &'b L, deltas: &'b [DeltaRecord], alloc: Alloc<'_>) -> Result<Self, DeltaCodecError> {
        let index = DeltaOverlayIndex::build(deltas, alloc)?;
        let mut guard = LinearGuard::new(
            Self { base, deltas, index, invalid: None, by_file: CapVec::new() },
            |view: Self| view.drop_with(alloc),
        );
        let view = &mut *guard;
        view.invalid = view.validate_overlay().err();
        for &(name, ov) in view.index.rows.as_slice() {
            let RowOverride::Updated { row, .. } = ov else { continue };
            if (row.flags.0 & Flags::INLINE) == 0 {
                with alloc = alloc {
                    view.by_file.try_push((row.file, name)).map_err(|r| r.why)?;
                }
            }
        }
        crate::readers::canonicalize_in_place(view.by_file.as_mut_slice());
        Ok(LinearGuard::dismiss(guard))
    }

    // A caller can open a slice of independently decoded records without
    // going through the journal. Check linkage once, then compare only dirty
    // rows and edges against the effective answer, including inherited cells.
    fn validate_overlay(&self) -> Result<(), LastError> {
        let invalid = |section: &'static str, at| LastError::Answer(blaze_answer::AnswerError::Unsorted {
            segment: blaze_answer::ROOT, section, at,
        });
        let mut previous = self.base.serial();
        let base_digest = self.deltas.first().map(|d| d.fields().base_answer_digest);
        let mut parent = base_digest;
        for (at, record) in self.deltas.iter().enumerate() {
            let delta = record.fields();
            if at.checked_add(1) != Some(usize::from(delta.delta_depth))
                || Some(delta.parent_digest) != parent
                || Some(delta.base_answer_digest) != base_digest
            {
                return Err(invalid("BED8 chain linkage", at));
            }
            if delta.serial <= previous {
                return Err(invalid("BED8 chain serials", at));
            }
            for cell in delta.cell_updates.as_slice() {
                if cell.moved <= previous {
                    // A carried stamp must still describe the same value.
                    let prior = self.deltas.iter().take(at).rev().find_map(|older| {
                        let cells = older.fields().cell_updates.as_slice();
                        find_entry(cells, &cell.cell, |c| c.cell).copied()
                    });
                    let stale = match prior {
                        Some(old) => old.moved > cell.moved || old.digest != cell.digest,
                        None => self.base.moved(cell.cell) > cell.moved || !self.base.content_eq(cell.cell, &cell.digest),
                    };
                    if stale {
                        return Err(invalid("BED8 stale cell generation", at));
                    }
                }
            }
            previous = delta.serial;
            parent = Some(delta.record_digest);
        }
        for (at, &(name, change)) in self.index.rows.as_slice().iter().enumerate() {
            let defines: &[(Cell, ContentId)] = match change {
                RowOverride::Retired => &[],
                RowOverride::Updated { row, .. } => row.defines.as_slice(),
            };
            for &(cell, digest) in defines {
                if !self.content_eq(CellId { of: name, cell }, &digest) {
                    return Err(invalid("BED8 row and cell disagree", at));
                }
            }
            if let Some(old) = self.base.defines(name) {
                for (id, _) in old {
                    if defines.binary_search_by_key(&id.cell, |d| d.0).is_err() && self.content(id) != ABSENT {
                        return Err(invalid("BED8 missing cell tombstone", at));
                    }
                }
            }
        }
        for (at, update) in self.index.cells.as_slice().iter().enumerate() {
            let id = update.cell;
            let expected = match self.index.row(id.of) {
                Some(RowOverride::Updated { row, .. }) => row.defined(id.cell),
                Some(RowOverride::Retired) => ABSENT,
                None => self.base.content(id),
            };
            if update.digest != expected {
                return Err(invalid("BED8 missing definer update", at));
            }
        }
        for (at, edge) in self.index.readers.as_slice().iter().enumerate() {
            let read = self.read_of(edge.reader, edge.cell)?.found;
            if edge.added == matches!(read, Found::NotRead) {
                return Err(invalid("BED8 reader edit contradicts row reads", at));
            }
        }
        Ok(())
    }

    /// Number of active chained `BED8` delta records overlaid on top of `base`.
    #[inline]
    pub const fn delta_depth(&self) -> usize {
        self.deltas.len()
    }

    fn require_valid(&self) -> Result<(), LastError> {
        match self.refusal() {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }
}

impl<'a, L: LastAnswer<Task = Name, Cell = CellId>> DropWith<Alloc<'a>> for DeltaAnswerView<'_, L> {
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { index, by_file, .. } = self;
        by_file.drop_with(alloc);
        index.drop_with(alloc);
    }
}

impl<L: LastAnswer<Task = Name, Cell = CellId>> LastAnswer for DeltaAnswerView<'_, L> {
    type Task = Name;
    type Cell = CellId;
    type Reads<'r>
        = DeltaReads<'r, L::Reads<'r>>
    where
        Self: 'r;
    type Defines<'r>
        = DeltaDefines<'r, L::Defines<'r>>
    where
        Self: 'r;
    type Seen<'r>
        = DeltaSeen<'r, L::Seen<'r>>
    where
        Self: 'r;

    fn refusal(&self) -> Option<LastError> {
        self.base.refusal().or(self.invalid)
    }

    fn serial(&self) -> Serial {
        match self.deltas.last() {
            Some(last) => last.fields().serial,
            None => self.base.serial(),
        }
    }

    fn certificate(&self, tree: &TreeDigest) -> bool {
        if self.deltas.is_empty() && self.refusal().is_none() {
            self.base.certificate(tree)
        } else {
            false
        }
    }

    fn task(&self, name: &Name) -> Option<Name> {
        Some(*name)
    }

    fn name(&self, task: Name) -> Option<Name> {
        Some(task)
    }

    fn cell(&self, id: &CellId) -> Option<CellId> {
        Some(*id)
    }

    fn cell_id(&self, cell: CellId) -> Option<CellId> {
        Some(cell)
    }

    fn row(&self, task: Name) -> Result<Option<LastRow>, LastError> {
        self.require_valid()?;
        match self.index.row(task) {
            Some(RowOverride::Retired) => Ok(None),
            Some(RowOverride::Updated { row, .. }) => {
                row.to_last_row().map(Some)
            }
            None => self.base.row(task),
        }
    }

    fn reads(&self, task: Name) -> Option<Self::Reads<'_>> {
        if self.refusal().is_some() { return None; }
        match self.index.row(task) {
            Some(RowOverride::Retired) => None,
            Some(RowOverride::Updated { row, .. }) if row.flags.0 & Flags::UNMADE != 0 => None,
            Some(RowOverride::Updated { row, .. }) => {
                Some(DeltaReads::Delta(row.reads.as_slice().iter()))
            }
            None => self.base.reads(task).map(DeltaReads::Base),
        }
    }

    fn defines(&self, task: Name) -> Option<Self::Defines<'_>> {
        if self.refusal().is_some() { return None; }
        match self.index.row(task) {
            Some(RowOverride::Retired) => None,
            Some(RowOverride::Updated { row, .. }) if row.flags.0 & Flags::UNMADE != 0 => None,
            Some(RowOverride::Updated { row, .. }) => {
                Some(DeltaDefines::Delta { of: task, inner: row.defines.as_slice().iter() })
            }
            None => self.base.defines(task).map(DeltaDefines::Base),
        }
    }

    fn stands(&self, task: Name) -> Option<bool> {
        if self.refusal().is_some() {
            return None;
        }
        let stands = if let Some(mut seen) = self.seen(task) {
            seen.all(|(cell, digest)| self.content_eq(cell, &digest))
        } else {
            let Ok(Some(row)) = self.row(task) else { return None };
            let mut reads = self.reads(task)?;
            reads.all(|cell| self.moved(cell) <= row.serial)
        };
        // A lookup above can be the first access to a refused base page.
        self.refusal().is_none().then_some(stands)
    }

    fn read_of(&self, task: Name, cell: CellId) -> Result<ReadOf, LastError> {
        self.require_valid()?;
        match self.index.row(task) {
            Some(RowOverride::Retired) => Ok(ReadOf { found: Found::NotRead, compared: 0 }),
            Some(RowOverride::Updated { row, .. }) => Ok(row.read_of(&cell)),
            None => self.base.read_of(task, cell),
        }
    }

    fn batch_reads(&self, task: Name) -> Result<BatchReads<Self::Seen<'_>, Self::Reads<'_>>, LastError> {
        self.require_valid()?;
        Ok(match self.index.row(task) {
            Some(RowOverride::Retired) => BatchReads::Missing,
            Some(RowOverride::Updated { row, .. }) => {
                if row.flags.0 & Flags::UNMADE != 0 {
                    return Ok(BatchReads::Point);
                }
                let plan = Planned { name: task, phase: row.phase, file: row.file, source: row.source };
                BatchReads::Seen(plan, DeltaSeen::Delta(row.reads.as_slice().iter()))
            }
            None => match self.base.batch_reads(task)? {
                BatchReads::Point => BatchReads::Point,
                BatchReads::Missing => BatchReads::Missing,
                BatchReads::Seen(plan, seen) => BatchReads::Seen(plan, DeltaSeen::Base(seen)),
                BatchReads::Generation(plan, serial, reads) => BatchReads::Generation(plan, serial, DeltaReads::Base(reads)),
            },
        })
    }

    fn row_exists_if_gen_reads(&self, task: Name) -> Result<Option<bool>, LastError> {
        self.require_valid()?;
        if self.index.row(task).is_some() {
            return Ok(None);
        }
        self.base.row_exists_if_gen_reads(task)
    }

    fn content_eq(&self, cell: CellId, want: &ContentId) -> bool {
        if self.refusal().is_some() {
            return false;
        }
        match self.index.cell(&cell) {
            Some(entry) => entry.digest == *want,
            None => self.base.content_eq(cell, want),
        }
    }

    fn digest(&self, cell: CellId) -> CellDigest {
        if self.refusal().is_some() {
            return CellDigest::ABSENT;
        }
        match self.index.cell(&cell) {
            Some(entry) if entry.digest == ABSENT => CellDigest::ABSENT,
            Some(entry) => CellDigest::of(&entry.digest),
            None => self.base.digest(cell),
        }
    }

    fn content(&self, cell: CellId) -> ContentId {
        if self.refusal().is_some() {
            return ABSENT;
        }
        match self.index.cell(&cell) {
            Some(entry) => entry.digest,
            None => self.base.content(cell),
        }
    }

    fn moved(&self, cell: CellId) -> Serial {
        if self.refusal().is_some() {
            return Serial(u64::MAX);
        }
        let moved = match self.index.cell(&cell) {
            Some(entry) => entry.moved,
            None => self.base.moved(cell),
        };
        // An absent cell may have no defining entry. The debt still
        // witnesses its movement for generation-only readers.
        self.index.owed_edit(&cell).and_then(|edit| edit.moved).map_or(moved, |at| moved.max(at))
    }

    fn seen(&self, task: Name) -> Option<Self::Seen<'_>> {
        if self.refusal().is_some() { return None; }
        match self.index.row(task) {
            Some(RowOverride::Retired) => None,
            Some(RowOverride::Updated { row, .. }) if row.flags.0 & Flags::UNMADE != 0 => None,
            Some(RowOverride::Updated { row, .. }) => {
                Some(DeltaSeen::Delta(row.reads.as_slice().iter()))
            }
            None => self.base.seen(task).map(DeltaSeen::Base),
        }
    }

    fn readers(&self, cell: CellId) -> Result<CapVec<Name>, LastError> using alloc: Alloc<'_> {
        self.require_valid()?;
        let mut base_readers = guard_column(self.base.readers(cell)?, alloc);
        // Replaced rows are reinserted from the new read sets below.
        base_readers.retain_mut(|reader| self.index.row(*reader).is_none());
        let edits = self.index.reader_edits_for(&cell);
        crate::readers::merge_readers(&mut base_readers, edits.iter().map(|e| (e.reader, e.added)))?;
        Ok(LinearGuard::dismiss(base_readers))
    }

    fn reader_bloom(&self, cell: CellId, task: Name) -> Option<ModBloom> {
        if self.refusal().is_some() { return None; }
        match self.index.reader_edit(&cell, task) {
            Some(edge) if !edge.added => None,
            Some(edge) => edge.bloom,
            None if self.index.row(task).is_some() => None,
            None => self.base.reader_bloom(cell, task),
        }
    }

    fn for_each_reader_bloom(&self, cell: CellId, tasks: &[Name], mut visit: impl FnMut(usize, ModBloom)) {
        if self.refusal().is_some() {
            return;
        }
        let edits = self.index.reader_edits_for(&cell);
        if edits.is_empty() && self.index.rows.is_empty() {
            self.base.for_each_reader_bloom(cell, tasks, visit);
            return;
        }
        // Base callbacks need not be in task order. Suppress every overridden
        // edge, including explicit removals and additions without a mask.
        self.base.for_each_reader_bloom(cell, tasks, |index, bloom| {
            let Some(&task) = tasks.get(index) else { return };
            if self.index.row(task).is_none()
                && edits.binary_search_by_key(&task, |edge| edge.reader).is_err()
            {
                visit(index, bloom);
            }
        });
        for (index, task) in tasks.iter().enumerate() {
            let Some(edge) = find_entry(edits, task, |edge| edge.reader) else { continue };
            if let Some(bloom) = edge.bloom.filter(|_| edge.added) {
                visit(index, bloom);
            }
        }
    }

    fn file_tasks(&self, file: Name) -> Result<CapVec<Name>, LastError> using alloc: Alloc<'_> {
        self.require_valid()?;
        let base_tasks = guard_column(self.base.file_tasks(file)?, alloc);
        if self.index.rows.is_empty() {
            return Ok(LinearGuard::dismiss(base_tasks));
        }
        let mut out = try_guarded_column(base_tasks.len(), alloc)?;
        for &task in base_tasks.as_slice() {
            if self.index.row(task).is_none() {
                out.try_push(task).map_err(|r| r.why)?;
            }
        }
        let members = self.by_file.as_slice();
        let first = members.partition_point(|&(owner, _)| owner < file);
        for &(owner, name) in members.iter().skip(first) {
            if owner != file {
                break;
            }
            out.try_push(name).map_err(|r| r.why)?;
        }
        crate::readers::canonicalize(&mut out, alloc, |&name| crate::readers::name_order(name))?;
        out.dedup();
        Ok(LinearGuard::dismiss(out))
    }

    fn owed(&self) -> Result<CapVec<Planned>, LastError> using alloc: Alloc<'_> {
        self.require_valid()?;
        let base_owed = guard_column(self.base.owed()?, alloc);
        if self.index.rows.is_empty() {
            return Ok(LinearGuard::dismiss(base_owed));
        }
        let mut out = try_guarded_column(base_owed.len(), alloc)?;
        for &plan in base_owed.as_slice() {
            if self.index.row(plan.name).is_none() {
                out.try_push(plan).map_err(|r| r.why)?;
            }
        }
        for &(name, ov) in self.index.rows.as_slice() {
            let RowOverride::Updated { row, .. } = ov else { continue };
            if (row.flags.0 & Flags::OWED) != 0 {
                out.try_push(Planned { name, phase: row.phase, source: row.source, file: row.file }).map_err(|r| r.why)?;
            }
        }
        out.sort_unstable_by_key(|p| p.name);
        Ok(LinearGuard::dismiss(out))
    }

    fn owed_cells(&self) -> Result<CapVec<(CellId, Serial)>, LastError> using alloc: Alloc<'_> {
        self.require_valid()?;
        let base_owed = guard_column(self.base.owed_cells()?, alloc);
        if self.index.owed_cells.is_empty() && self.index.cells.is_empty() {
            return Ok(LinearGuard::dismiss(base_owed));
        }
        let mut out = try_guarded_column(
            base_owed.len().saturating_add(self.index.owed_cells.len()),
            alloc,
        )?;
        for &(cell, serial) in base_owed.as_slice() {
            // Every edited cell is shadowed here and emitted at most once below.
            if self.index.owed_edit(&cell).is_none() {
                let eff_serial = self.index.cell(&cell).map_or(serial, |updated| serial.max(updated.moved));
                out.try_push((cell, eff_serial)).map_err(|r| r.why)?;
            }
        }
        for &edit in self.index.owed_cells.as_slice() {
            if let Some(serial) = edit.moved {
                let moved = self.index.cell(&edit.cell).map_or(serial, |updated| serial.max(updated.moved));
                out.try_push((edit.cell, moved)).map_err(|r| r.why)?;
            }
        }
        out.sort_unstable_by_key(|&(cell, _)| cell);
        Ok(LinearGuard::dismiss(out))
    }

    fn with_findings(&self) -> Result<CapVec<(Name, u32)>, LastError> using alloc: Alloc<'_> {
        self.require_valid()?;
        let base_findings = guard_column(self.base.with_findings()?, alloc);
        if self.index.rows.is_empty() {
            return Ok(LinearGuard::dismiss(base_findings));
        }
        let mut out = try_guarded_column(base_findings.len(), alloc)?;
        for &(name, count) in base_findings.as_slice() {
            if self.index.row(name).is_none() {
                out.try_push((name, count)).map_err(|r| r.why)?;
            }
        }
        for &(name, ov) in self.index.rows.as_slice() {
            let RowOverride::Updated { row, .. } = ov else { continue };
            if row.findings > 0 || (row.flags.0 & Flags::FAILED) != 0 {
                out.try_push((name, row.findings)).map_err(|r| r.why)?;
            }
        }
        out.sort_unstable_by_key(|&(name, _)| name);
        Ok(LinearGuard::dismiss(out))
    }

    fn touched(&self) -> Touched {
        self.base.touched()
    }
}

// ---------------------------------------------------------------------------
// Internal canonicalization, folding, and wire helpers
// ---------------------------------------------------------------------------

fn fold_chain_with_edit(
    deltas: &[DeltaRecord],
    parent_digest: [u8; 32],
    incoming: DeltaEdit,
    alloc: Alloc<'_>,
) -> Result<FoldedDelta, DeltaCodecError> {
    let mut incoming_guard = LinearGuard::new(incoming, |e: DeltaEdit| e.drop_with(alloc));
    let serial = incoming_guard.serial;

    // Build unified overlay across existing chain + incoming edit; newest layer wins.
    let existing_index = LinearGuard::new(
        DeltaOverlayIndex::build(deltas, alloc)?,
        |idx: DeltaOverlayIndex<'_>| idx.drop_with(alloc),
    );

    let mut retired_row_ids = LinearGuard::new(
        with alloc = alloc { CapVec::new() },
        |v: CapVec<Name>| v.drop_with(alloc),
    );
    let mut updated_rows = LinearGuard::new(
        with alloc = alloc { CapVec::new() },
        |v: CapVec<DeltaRow>| v.drop_with_each(alloc, alloc),
    );

    for &(name, ov) in existing_index.rows.as_slice() {
        let overridden_by_incoming = incoming_guard.retired_row_ids.as_slice().binary_search(&name).is_ok()
            || incoming_guard.updated_rows.as_slice().binary_search_by_key(&name, |r| r.name).is_ok();
        if overridden_by_incoming {
            continue;
        }
        match ov {
            RowOverride::Retired => {
                with alloc = alloc {
                    retired_row_ids.try_push(name).map_err(|r| r.why)?;
                }
            }
            RowOverride::Updated { row, .. } => {
                with alloc = alloc {
                    updated_rows.try_reserve(1)?;
                    updated_rows.push(row.clone_in(alloc)?);
                }
            }
        }
    }

    let mut cell_updates = LinearGuard::new(
        with alloc = alloc { CapVec::new() },
        |v: CapVec<DeltaCell>| v.drop_with(alloc),
    );
    for &cell in existing_index.cells.as_slice() {
        if incoming_guard.cell_updates.as_slice().binary_search_by_key(&cell.cell, |c| c.cell).is_err() {
            with alloc = alloc {
                cell_updates.try_push(cell).map_err(|r| r.why)?;
            }
        }
    }

    let mut reader_edits = LinearGuard::new(
        with alloc = alloc { CapVec::new() },
        |v: CapVec<DeltaReaderEdge>| v.drop_with(alloc),
    );
    let mut inferred = try_guarded_column(0, alloc)?;
    missing_reader_edges(incoming_guard.updated_rows.as_slice(), incoming_guard.reader_edits.as_slice(), |edge| {
        with alloc = alloc { inferred.try_push(edge).map_err(|r| r.why) }
    })?;
    if !inferred.is_empty() {
        with alloc = alloc { incoming_guard.reader_edits.try_extend_from_slice(inferred.as_slice())?; }
        incoming_guard.reader_edits.as_mut_slice().sort_unstable_by_key(|e| (e.cell, e.reader));
    }
    for edge in existing_index.readers.as_slice() {
        let mut edge = *edge;
        if incoming_guard
            .reader_edits
            .as_slice()
            .binary_search_by_key(&(edge.cell, edge.reader), |e| (e.cell, e.reader))
            .is_err()
        {
            if incoming_guard.retired_row_ids.as_slice().binary_search(&edge.reader).is_ok()
                || incoming_guard.updated_rows.as_slice().binary_search_by_key(&edge.reader, |row| row.name).is_ok()
            {
                edge.added = false;
                edge.bloom = None;
            }
            with alloc = alloc {
                reader_edits.try_push(edge).map_err(|r| r.why)?;
            }
        }
    }

    let mut owed_cell_edits = LinearGuard::new(
        with alloc = alloc { CapVec::new() },
        |v: CapVec<DeltaOwedCellEdit>| v.drop_with(alloc),
    );
    for &owed in existing_index.owed_cells.as_slice() {
        if incoming_guard
            .owed_cell_edits
            .as_slice()
            .binary_search_by_key(&owed.cell, |e| e.cell)
            .is_err()
        {
            with alloc = alloc {
                owed_cell_edits.try_push(owed).map_err(|r| r.why)?;
            }
        }
    }

    with alloc = alloc {
        retired_row_ids.try_extend_from_slice(incoming_guard.retired_row_ids.as_slice())?;
        cell_updates.try_extend_from_slice(incoming_guard.cell_updates.as_slice())?;
        reader_edits.try_extend_from_slice(incoming_guard.reader_edits.as_slice())?;
        owed_cell_edits.try_extend_from_slice(incoming_guard.owed_cell_edits.as_slice())?;
        updated_rows.try_reserve(incoming_guard.updated_rows.len())?;
        while let Some(row) = incoming_guard.updated_rows.pop() {
            updated_rows.push(row);
        }
    }
    drop(incoming_guard);

    retired_row_ids.as_mut_slice().sort_unstable();
    sort_delta_rows_by_name(&mut updated_rows, alloc)?;
    cell_updates.as_mut_slice().sort_unstable_by_key(|c| c.cell);
    reader_edits.as_mut_slice().sort_unstable_by_key(|e| (e.cell, e.reader));
    owed_cell_edits.as_mut_slice().sort_unstable_by_key(|e| e.cell);
    for edit in owed_cell_edits.as_mut_slice() {
        if let Some(serial) = edit.moved {
            if let Some(update) = find_entry(cell_updates.as_slice(), &edit.cell, |c| c.cell) {
                edit.moved = Some(serial.max(update.moved));
            }
        }
    }

    // An independent edge or cell edit can contradict a row from an older layer.
    validate_delta_sections(
        retired_row_ids.as_slice(), updated_rows.as_slice(), cell_updates.as_slice(),
        reader_edits.as_slice(), owed_cell_edits.as_slice(),
    )?;
    Ok(FoldedDelta {
        parent_digest,
        serial,
        retired_row_ids: LinearGuard::dismiss(retired_row_ids),
        updated_rows: LinearGuard::dismiss(updated_rows),
        cell_updates: LinearGuard::dismiss(cell_updates),
        reader_edits: LinearGuard::dismiss(reader_edits),
        owed_cell_edits: LinearGuard::dismiss(owed_cell_edits),
    })
}

/// Linear-safe `O(N log N)` sort of `CapVec<DeltaRow>` ascending by `DeltaRow::name`.
/// Never passes `&mut [DeltaRow]` to an unmarked `core::slice` generic method (`LinearKind::GenericSink`).
fn sort_delta_rows_by_name(rows: &mut CapVec<DeltaRow>, alloc: Alloc<'_>) -> Result<(), DeltaCodecError> {
    let len = rows.len();
    if len <= 1 {
        return Ok(());
    }
    let mut order = try_guarded_column::<(Name, usize)>(len, alloc)?;
    // Pop into staging in reverse order. Record each slot as it is created.
    let mut staging: CapVec<Option<DeltaRow>> = with alloc = alloc { CapVec::try_with_capacity(len) }?;
    with alloc = alloc {
        while let Some(row) = rows.pop() {
            order.push((row.name, staging.len()));
            staging.push(Some(row));
        }
    }
    order.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
    for &(_, src_idx) in order.as_slice() {
        if let Some(slot) = staging.get_mut_at(src_idx) {
            if let Some(row) = take_option(slot) {
                with alloc = alloc {
                    rows.push(row);
                }
            }
        }
    }
    while let Some(slot) = staging.pop() {
        if let Some(leftover) = slot {
            leftover.drop_with(alloc);
        }
    }
    staging.drop_with(alloc);
    Ok(())
}

// Folding discards older stamps, so reject contradictions before they can
// disappear into a new base. A carry must preserve the previous value.
fn validate_cell_history(history: &[DeltaRecord], cells: &[DeltaCell]) -> Result<(), DeltaCodecError> {
    let Some(head) = history.last() else { return Ok(()) };
    for cell in cells {
        if cell.moved <= head.fields().serial {
            let prior = history.iter().rev().find_map(|older| {
                find_entry(older.fields().cell_updates.as_slice(), &cell.cell, |c| c.cell)
            });
            if matches!(prior, Some(old) if old.moved > cell.moved || old.digest != cell.digest) {
                return Err(DeltaCodecError::UnsortedOrDuplicate { what: "stale cell generation" });
            }
        }
    }
    Ok(())
}

fn validate_generations(
    serial: Serial,
    rows: &[DeltaRow],
    cells: &[DeltaCell],
    owed: &[DeltaOwedCellEdit],
) -> Result<(), DeltaCodecError> {
    if serial == Serial(0) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "chain serials" });
    }
    if rows.iter().any(|row| row.serial > serial) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "row serial after request" });
    }
    if cells.iter().any(|cell| cell.moved > serial) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "cell movement after request" });
    }
    if owed.iter().any(|edit| matches!(edit.moved, Some(at) if at > serial)) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "owed cell movement after request" });
    }
    Ok(())
}

fn validate_delta_sections(
    retired: &[Name],
    updated: &[DeltaRow],
    cells: &[DeltaCell],
    readers: &[DeltaReaderEdge],
    owed_cells: &[DeltaOwedCellEdit],
) -> Result<(), DeltaCodecError> {
    if retired.windows(2).any(|w| matches!(w, [a, b] if a >= b)) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "retired_row_ids" });
    }
    if updated.windows(2).any(|w| matches!(w, [a, b] if a.name >= b.name)) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "updated_rows" });
    }
    for &name in retired {
        if updated.binary_search_by_key(&name, |r| r.name).is_ok() {
            return Err(DeltaCodecError::RowBothRetiredAndUpdated { task: name });
        }
    }
    for row in updated {
        let flags = row.flags.0;
        if flags & !(Flags::FAILED | Flags::OWED | Flags::INLINE | Flags::UNMADE) != 0
            || (flags & Flags::UNMADE != 0 && (flags & Flags::OWED == 0 || !row.reads.is_empty() || !row.defines.is_empty()))
            || (flags & Flags::FAILED != 0 && !row.defines.is_empty())
        {
            return Err(DeltaCodecError::InvalidRowFlags { flags });
        }
        row_counts(row.defines.len(), row.reads.len())?;
        if row.defines.as_slice().windows(2).any(|w| matches!(w, [a, b] if a.0 >= b.0)) {
            return Err(DeltaCodecError::UnsortedOrDuplicate { what: "row defines" });
        }
        validate_read_index(row.reads.as_slice(), row.by_cell.as_slice())?;
    }
    if cells.windows(2).any(|w| matches!(w, [a, b] if a.cell >= b.cell)) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "cell_updates" });
    }
    for update in cells {
        let id = update.cell;
        if let Some(row) = find_entry(updated, &id.of, |row| row.name) {
            if row.defined(id.cell) != update.digest {
                return Err(DeltaCodecError::UnsortedOrDuplicate { what: "cell update contradicts row defines" });
            }
        } else if update.digest != ABSENT && retired.binary_search(&id.of).is_ok() {
            return Err(DeltaCodecError::RowBothRetiredAndUpdated { task: id.of });
        }
    }
    if readers.windows(2).any(|w| matches!(w, [a, b] if (a.cell, a.reader) >= (b.cell, b.reader))) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "reader_edits" });
    }
    for edge in readers {
        if let Some(row) = find_entry(updated, &edge.reader, |row| row.name) {
            let reads = matches!(row.read_of(&edge.cell).found, Found::Saw(_));
            if reads != edge.added {
                return Err(DeltaCodecError::UnsortedOrDuplicate { what: "reader edit contradicts row reads" });
            }
        } else if edge.added && retired.binary_search(&edge.reader).is_ok() {
            return Err(DeltaCodecError::RowBothRetiredAndUpdated { task: edge.reader });
        }
    }
    if owed_cells.windows(2).any(|w| matches!(w, [a, b] if a.cell >= b.cell)) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "owed_cell_edits" });
    }
    Ok(())
}

fn estimate_encoded_bytes(record: &DeltaRecordFields) -> usize {
    let mut bytes = HEADER_BYTES + CHECKSUM_BYTES;
    bytes = bytes.saturating_add(record.retired_row_ids.len().saturating_mul(NAME_BYTES));
    for row in record.updated_rows.as_slice() {
        let row_fixed = DELTA_ROW_MIN_BYTES;
        let defs = row.defines.len().saturating_mul(DELTA_DEFINE_BYTES);
        let reads = row.reads.len().saturating_mul(DELTA_READ_BYTES);
        bytes = bytes.saturating_add(row_fixed).saturating_add(defs).saturating_add(reads);
    }
    bytes = bytes.saturating_add(record.cell_updates.len().saturating_mul(DELTA_CELL_BYTES));
    for edge in record.reader_edits.as_slice() {
        let extra = if edge.bloom.is_some() { 16 } else { 0 };
        bytes = bytes.saturating_add(DELTA_READER_MIN_BYTES + extra);
    }
    for owed in record.owed_cell_edits.as_slice() {
        let extra = if owed.moved.is_some() { 8 } else { 0 };
        bytes = bytes.saturating_add(DELTA_OWED_CELL_MIN_BYTES + extra);
    }
    bytes
}

fn put_name(out: &mut CapVec<u8>, name: Name) using alloc: Alloc<'_> {
    out.push(name.kind.wire_byte());
    out.extend_from_slice(&name.subject.0);
}

fn put_cell_id(out: &mut CapVec<u8>, cell: &CellId) using alloc: Alloc<'_> {
    put_name(out, cell.of);
    out.extend_from_slice(&cell.cell.0);
}

fn put_delta_row(out: &mut CapVec<u8>, row: &DeltaRow) -> Result<(), DeltaCodecError> using alloc: Alloc<'_> {
    let (defines_len, reads_len) = row_counts(row.defines.len(), row.reads.len())?;

    put_name(out, row.name);
    out.extend_from_slice(&row.key.0.0);
    out.extend_from_slice(&row.out.0);
    out.extend_from_slice(&row.serial.0.to_le_bytes());
    // Same stage discriminant and Stage::ALL order as the base answer.
    out.push(row.phase.stage.wire_byte());
    out.extend_from_slice(&row.phase.wave.to_le_bytes());
    put_name(out, row.file);
    out.extend_from_slice(&row.source.0);
    out.push(row.flags.0);
    out.extend_from_slice(&row.findings.to_le_bytes());
    out.extend_from_slice(&defines_len.to_le_bytes());
    out.extend_from_slice(&reads_len.to_le_bytes());

    for &(cell, digest) in row.defines.as_slice() {
        out.extend_from_slice(&cell.0);
        out.extend_from_slice(&digest.0);
    }
    for &(cell_id, seen) in row.reads.as_slice() {
        put_cell_id(out, &cell_id);
        out.extend_from_slice(&seen.0);
    }
    Ok(())
}

// Reserve at most one batch from a wire count. Larger sections grow as entries decode.
fn section_capacity<T>(
    total_len: usize,
    cursor: usize,
    count: usize,
    min_entry_bytes: usize,
) -> Result<usize, DeltaCodecError> {
    if core::alloc::Layout::array::<T>(count).is_err() {
        return Err(DeltaCodecError::Allocation(AllocFailure::CapacityOverflow {
            what: core::any::type_name::<T>(), len: 0, additional: count,
        }));
    }
    let min_bytes = count
        .checked_mul(min_entry_bytes)
        .and_then(|n| cursor.checked_add(n))
        .ok_or(DeltaCodecError::Truncated { need: usize::MAX, have: total_len })?;
    if min_bytes > total_len {
        return Err(DeltaCodecError::Truncated { need: min_bytes, have: total_len });
    }
    Ok(count.min(4096))
}

fn take_array<const N: usize>(bytes: &[u8], cursor: &mut usize) -> Result<[u8; N], DeltaCodecError> {
    let end = cursor.checked_add(N).ok_or(DeltaCodecError::Truncated {
        need: usize::MAX,
        have: bytes.len(),
    })?;
    let slice = bytes.get(*cursor..end).ok_or(DeltaCodecError::Truncated {
        need: end,
        have: bytes.len(),
    })?;
    let Ok(array) = <[u8; N]>::try_from(slice) else {
        return Err(DeltaCodecError::Truncated { need: end, have: bytes.len() });
    };
    *cursor = end;
    Ok(array)
}

fn take_u8(bytes: &[u8], cursor: &mut usize) -> Result<u8, DeltaCodecError> {
    Ok(u8::from_le_bytes(take_array(bytes, cursor)?))
}

fn take_u16_le(bytes: &[u8], cursor: &mut usize) -> Result<u16, DeltaCodecError> {
    Ok(u16::from_le_bytes(take_array(bytes, cursor)?))
}

fn take_u32_le(bytes: &[u8], cursor: &mut usize) -> Result<u32, DeltaCodecError> {
    Ok(u32::from_le_bytes(take_array(bytes, cursor)?))
}

fn take_u64_le(bytes: &[u8], cursor: &mut usize) -> Result<u64, DeltaCodecError> {
    Ok(u64::from_le_bytes(take_array(bytes, cursor)?))
}

fn take_u128_le(bytes: &[u8], cursor: &mut usize) -> Result<u128, DeltaCodecError> {
    Ok(u128::from_le_bytes(take_array(bytes, cursor)?))
}

fn read_u16_le(bytes: &[u8], at: usize) -> Result<u16, DeltaCodecError> {
    let mut c = at;
    take_u16_le(bytes, &mut c)
}

fn read_u32_le(bytes: &[u8], at: usize) -> Result<u32, DeltaCodecError> {
    let mut c = at;
    take_u32_le(bytes, &mut c)
}

fn read_u64_le(bytes: &[u8], at: usize) -> Result<u64, DeltaCodecError> {
    let mut c = at;
    take_u64_le(bytes, &mut c)
}

fn read_array32(bytes: &[u8], at: usize) -> Result<[u8; 32], DeltaCodecError> {
    let mut c = at;
    take_array::<32>(bytes, &mut c)
}

fn take_name(bytes: &[u8], cursor: &mut usize) -> Result<Name, DeltaCodecError> {
    let kind_byte = take_u8(bytes, cursor)?;
    let kind = Kind::from_wire_byte(kind_byte)
        .ok_or(DeltaCodecError::InvalidKind { byte: kind_byte })?;
    let subject = ContentId(take_array::<32>(bytes, cursor)?);
    Ok(Name::new(kind, subject))
}

fn take_cell_id(bytes: &[u8], cursor: &mut usize) -> Result<CellId, DeltaCodecError> {
    let of = take_name(bytes, cursor)?;
    let cell = Cell(take_array::<16>(bytes, cursor)?);
    Ok(CellId { of, cell })
}

fn take_delta_row(bytes: &[u8], cursor: &mut usize, alloc: Alloc<'_>) -> Result<DeltaRow, DeltaCodecError> {
    let name = take_name(bytes, cursor)?;
    let key = Key(ContentId(take_array::<32>(bytes, cursor)?));
    let out = ContentId(take_array::<32>(bytes, cursor)?);
    let serial = Serial(take_u64_le(bytes, cursor)?);
    let byte = take_u8(bytes, cursor)?;
    let stage = Stage::ALL.get(usize::from(byte)).copied().ok_or(DeltaCodecError::InvalidStage { byte })?;
    let wave = take_u16_le(bytes, cursor)?;
    let phase = Phase::new(stage, wave);
    let file = take_name(bytes, cursor)?;
    let source = ContentId(take_array::<32>(bytes, cursor)?);
    let flags = Flags(take_u8(bytes, cursor)?);
    let findings = take_u32_le(bytes, cursor)?;
    let defines_len = host_count(take_u32_le(bytes, cursor)?, "row defines")?;
    let reads_len = host_count(take_u32_le(bytes, cursor)?, "row reads")?;

    let capacity = section_capacity::<(Cell, ContentId)>(bytes.len(), *cursor, defines_len, DELTA_DEFINE_BYTES)?;
    let mut defines = try_guarded_column::<(Cell, ContentId)>(capacity, alloc)?;
    for _ in 0..defines_len {
        let cell = Cell(take_array::<16>(bytes, cursor)?);
        let digest = ContentId(take_array::<32>(bytes, cursor)?);
        with alloc = alloc {
            defines.try_push((cell, digest)).map_err(|r| r.why)?;
        }
    }
    if defines.as_slice().windows(2).any(|w| matches!(w, [a, b] if a.0 >= b.0)) {
        return Err(DeltaCodecError::UnsortedOrDuplicate { what: "row defines" });
    }

    let capacity = section_capacity::<(CellId, ContentId)>(bytes.len(), *cursor, reads_len, DELTA_READ_BYTES)?;
    let mut reads = try_guarded_column::<(CellId, ContentId)>(capacity, alloc)?;
    for _ in 0..reads_len {
        let cell_id = take_cell_id(bytes, cursor)?;
        let seen = ContentId(take_array::<32>(bytes, cursor)?);
        with alloc = alloc {
            reads.try_push((cell_id, seen)).map_err(|r| r.why)?;
        }
    }

    let by_cell = build_read_index(reads.as_slice(), alloc)?;
    Ok(DeltaRow {
        name,
        key,
        out,
        serial,
        phase,
        file,
        source,
        flags,
        findings,
        defines: LinearGuard::dismiss(defines),
        reads: LinearGuard::dismiss(reads),
        by_cell,
    })
}

#[cfg(test)]
mod tests {
    use super::{
        ABSENT, AnswerCommitMode, CELL_ID_BYTES, CHECKSUM_BYTES, CapVec, Cell, CellDigest, CellId,
        ContentId, DELTA_CHECKSUM_DOMAIN, DELTA_ROW_MIN_BYTES, DeltaAnswerView, DeltaCell, DeltaCodecError,
        DeltaCommitOutcome, DeltaEdit, DeltaJournal, DeltaRecord, DeltaRow, DropWith, Flags,
        FullCommitReason, HEADER_BYTES, Key, Kind, LastAnswer, LastError, LinearGuard, MAX_DELTA_DEPTH,
        NAME_BYTES, Name, Phase, Serial, Stage, guard_column, put_cell_id, take_cell_id,
        try_guarded_column,
    };
    use crate::test_support::Require;
    use blaze_own::testing::heap;
    use crate::engine::{Answer, Gen, Row, by_cell};

    fn test_name(tag: &'static str, i: u32) -> Name {
        Name::new(Kind::BodyCheck, ContentId::of(tag, &i.to_le_bytes()))
    }

    fn test_file(i: u32) -> Name {
        Name::new(Kind::FileItems, ContentId::of("delta_file", &i.to_le_bytes()))
    }

    fn test_cell(i: u32) -> Cell {
        let h = ContentId::of("delta_cell", &i.to_le_bytes()).0;
        let mut raw = [0u8; 16];
        raw.copy_from_slice(&h[..16]);
        Cell(raw)
    }

    #[test]
    fn bed8_cell_ids_use_drive_kind_tags_and_reject_unassigned_bytes() {
        let h = heap();
        let alloc = h.alloc();
        for kind in Kind::ALL {
            let mut bytes = try_guarded_column::<u8>(CELL_ID_BYTES, alloc).require("cell bytes");
            let of = Name::new(kind, ContentId([0x5a; 32]));
            let id = CellId { of, cell: test_cell(17) };
            with alloc = alloc { put_cell_id(&mut bytes, &id); }
            assert_eq!(bytes.as_slice()[0], kind.wire_byte());
            assert_eq!(&bytes.as_slice()[1..NAME_BYTES], &of.subject.0);
            assert_eq!(&bytes.as_slice()[NAME_BYTES..], &id.cell.0);
            let mut cursor = 0;
            assert_eq!(take_cell_id(bytes.as_slice(), &mut cursor), Ok(id));
            assert_eq!(cursor, CELL_ID_BYTES);
            for byte in [0, u8::MAX] {
                bytes.as_mut_slice()[0] = byte;
                let mut cursor = 0;
                assert_eq!(take_cell_id(bytes.as_slice(), &mut cursor), Err(DeltaCodecError::InvalidKind { byte }));
            }
        }
    }

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn bed8_row_counts_reject_overflow_before_allocation() {
        use super::row_counts;

        let max = usize::try_from(u32::MAX).require("64-bit usize");
        assert_eq!(row_counts(max, max), Ok((u32::MAX, u32::MAX)));
        assert_eq!(row_counts(max + 1, 0), Err(DeltaCodecError::CountOverflow { what: "row defines", count: max + 1 }));
        assert_eq!(row_counts(0, max + 1), Err(DeltaCodecError::CountOverflow { what: "row reads", count: max + 1 }));
    }

    fn build_base_answer<'a>(
        row_count: u32,
        shared: blaze_own::SharedAlloc<'a>,
    ) -> Answer<'a> {
        let mut answer = Answer::new_in(shared);
        answer.serial = Gen(10);
        let phase = Phase::new(Stage::Bodies, 0);
        for i in 0..row_count {
            let name = test_name("base_row", i);
            let file = test_file(i % 64);
            let src = ContentId::of("base_src", &i.to_le_bytes());
            let out = ContentId::of("base_out", &i.to_le_bytes());
            let key = Key(ContentId::of("base_key", &i.to_le_bytes()));
            let cell = test_cell(i);
            let cell_id = CellId { of: name, cell };

            let mut defines = blaze_own::Vec::with_capacity_in(1, shared);
            defines.push((cell, out));
            let reads = blaze_own::Vec::new_in(shared);
            let order = by_cell(name, reads.as_slice(), shared).require("valid empty reads");

            answer.cells.insert(cell_id, (out, Gen(10)));
            answer.rows.insert(
                name,
                Row {
                    key,
                    phase,
                    file,
                    source: src,
                    out,
                    serial: Gen(10),
                    defines,
                    reads,
                    by_cell: order,
                    findings: 0,
                    inline: false,
                    failed: false,
                },
            );
        }
        answer
    }

    #[test]
    fn bed8_rejects_retirement_without_tombstone_and_detached_tail() {
        let h = heap();
        let alloc = h.alloc();
        let base = build_base_answer(32, h.shared());
        let mut journal = LinearGuard::new(
            DeltaJournal::new([1; 32], 32, 4096),
            |j: DeltaJournal| j.drop_with(alloc),
        );
        let name = test_name("base_row", 0);
        let mut edit = DeltaEdit::new(Serial(11));
        with alloc = alloc { edit.retired_row_ids.push(name); }
        match journal.commit_delta(edit, alloc) {
            Ok(out) => out.drop_with(alloc),
            Err(error) => panic!("commit failed: {error}"),
        }
        match journal.commit_delta(DeltaEdit::new(Serial(12)), alloc) {
            Ok(out) => out.drop_with(alloc),
            Err(error) => panic!("commit failed: {error}"),
        }
        let view = LinearGuard::new(journal.view(&base, alloc).require("allocate delta view"), |v: DeltaAnswerView<'_, Answer<'_>>| v.drop_with(alloc));
        assert!(matches!(view.refusal(), Some(LastError::Answer(blaze_answer::AnswerError::Unsorted {
            section: "BED8 missing cell tombstone", ..
        }))));
        let id = CellId { of: name, cell: test_cell(0) };
        assert_eq!(view.row(name).err(), view.refusal());
        assert_eq!(view.read_of(name, id).err(), view.refusal());
        assert!(!view.content_eq(id, &base.cell(&id)));
        assert_eq!(view.content(id), ABSENT);
        assert_eq!(view.stands(name), None);
        let tail = LinearGuard::new(
            DeltaAnswerView::open(&base, &journal.deltas()[1..], alloc).require("allocate delta view"),
            |v: DeltaAnswerView<'_, Answer<'_>>| v.drop_with(alloc),
        );
        assert!(matches!(tail.refusal(), Some(LastError::Answer(blaze_answer::AnswerError::Unsorted {
            section: "BED8 chain linkage", ..
        }))));
        assert_eq!(tail.row(name).err(), tail.refusal());
    }

    #[test]
    fn bed8_unmade_plan_has_no_standing_row() -> Result<(), DeltaCodecError> {
        let h = heap();
        let alloc = h.alloc();
        let base = build_base_answer(32, h.shared());
        let mut journal = LinearGuard::new(DeltaJournal::new([1; 32], 32, 4096), |j: DeltaJournal| j.drop_with(alloc));
        let name = test_name("unmade", 0);
        let mut edit = DeltaEdit::new(Serial(11));
        let row = DeltaRow::build(name, Key::default(), ABSENT, Serial(11), Phase::new(Stage::Bodies, 0),
            test_file(0), ContentId([2; 32]), Flags(Flags::UNMADE | Flags::OWED), 0, &[], &[], alloc)?;
        with alloc = alloc { edit.updated_rows.push(row); }
        journal.commit_delta(edit, alloc)?.drop_with(alloc);
        let view = LinearGuard::new(journal.view(&base, alloc)?, |v: DeltaAnswerView<'_, Answer<'_>>| v.drop_with(alloc));
        assert_eq!(view.refusal(), None);
        assert!(view.row(name).require("plan").is_some());
        assert!(view.reads(name).is_none());
        assert!(view.defines(name).is_none());
        assert!(view.seen(name).is_none());
        assert_eq!(view.stands(name), None);
        Ok(())
    }

    #[test]
    fn bed8_torn_or_refused_append_keeps_previous_head() -> Result<(), DeltaCodecError> {
        let fail = blaze_own::testing::FailAt::never(heap().alloc());
        let erased = blaze_own::Erased::new(&fail);
        let alloc = erased.handle();
        let mut journal = LinearGuard::new(DeltaJournal::new([1; 32], 32, 4096), |j: DeltaJournal| j.drop_with(alloc));
        let mut source = LinearGuard::new(DeltaJournal::new([1; 32], 32, 4096), |j: DeltaJournal| j.drop_with(alloc));
        let result = LinearGuard::new(source.commit_delta(DeltaEdit::new(Serial(11)), alloc)?,
            |outcome: DeltaCommitOutcome| outcome.drop_with(alloc));
        let DeltaCommitOutcome::Delta { encoded, .. } = &*result else { panic!("expected delta") };
        for end in 0..encoded.len() {
            match DeltaRecord::decode(&encoded.as_slice()[..end], alloc) {
                Err(DeltaCodecError::Truncated { .. }) => {}
                Err(error) => return Err(error),
                Ok(record) => {
                    record.drop_with(alloc);
                    panic!("accepted torn delta");
                }
            }
        }
        let record = DeltaRecord::decode(encoded.as_slice(), alloc)?;
        let mut zero = [0u8; HEADER_BYTES + CHECKSUM_BYTES];
        zero.copy_from_slice(encoded.as_slice());
        zero[8..16].copy_from_slice(&0u64.to_le_bytes());
        let checksum = ContentId::of(DELTA_CHECKSUM_DOMAIN, &zero[..HEADER_BYTES]);
        zero[HEADER_BYTES..].copy_from_slice(&checksum.0);
        match DeltaRecord::decode(&zero, alloc) {
            Ok(bad) => {
                bad.drop_with(alloc);
                panic!("accepted reserved request generation");
            }
            Err(error) => assert_eq!(error, DeltaCodecError::UnsortedOrDuplicate { what: "chain serials" }),
        }
        fail.fail_at(fail.seen());
        assert!(matches!(journal.push_verified_delta(record, alloc), Err(DeltaCodecError::Allocation(_))));
        assert_eq!(journal.head_digest(), [1; 32]);
        assert_eq!(journal.delta_depth(), 0);
        journal.push_verified_delta(DeltaRecord::decode(encoded.as_slice(), alloc)?, alloc)?;
        assert_eq!(journal.head_digest(), source.head_digest());
        Ok(())
    }

    /// Rule-23 causal test:
    /// 50,000-row BEP9 base + 5-row edit ->
    /// 1. `answer_commit_mode == AnswerCommitMode::Delta`
    /// 2. `delta_bytes_written < 4_096`
    /// 3. `base_bytes_avoided > 500_000`
    /// 4. Exact lookup parity across updated, retired, and unchanged rows through `DeltaAnswerView`
    /// 5. Clean automatic compaction rollup at `delta_depth == 8`.
    #[test]
    fn delta_commit_50k_base_5_row_edit_and_depth_8_rollup() {
        let h = heap();
        let alloc = h.alloc();
        let shared = h.shared();

        const BASE_ROWS: u32 = 50_000;
        const BASE_ROWS_USIZE: usize = 50_000;
        // Realistic compact BEP9 base size for 50,000 rows (~160 B/row = 8 MB).
        const BASE_BYTES: u64 = 8_000_000;
        let base_answer = build_base_answer(BASE_ROWS, shared);
        let base_digest = ContentId::of("bep9 base root", b"50k-base").0;

        let mut journal = LinearGuard::new(
            DeltaJournal::new(base_digest, BASE_ROWS_USIZE, BASE_BYTES),
            |j: DeltaJournal| j.drop_with(alloc),
        );

        // 5-row edit: update rows 10, 20, 30 and retire rows 40, 50.
        let mut edit = DeltaEdit::new(Serial(11));
        let phase = Phase::new(Stage::Bodies, 0);
        let updated_ids = [10u32, 20u32, 30u32];
        let retired_ids = [40u32, 50u32];

        for &idx in &updated_ids {
            let name = test_name("base_row", idx);
            let file = test_file(idx % 64);
            let new_key = Key(ContentId::of("updated_key", &idx.to_le_bytes()));
            let new_src = ContentId::of("updated_src", &idx.to_le_bytes());
            let new_out = ContentId::of("updated_out", &idx.to_le_bytes());
            let cell = test_cell(idx);
            let dep_name = test_name("base_row", idx + 1);
            let dep_cell = CellId { of: dep_name, cell: test_cell(idx + 1) };
            let dep_seen = ContentId::of("base_out", &(idx + 1).to_le_bytes());

            let row = match DeltaRow::build(
                name,
                new_key,
                new_out,
                Serial(11),
                phase,
                file,
                new_src,
                Flags(0),
                1,
                &[(cell, new_out)],
                &[(dep_cell, dep_seen)],
                alloc,
            ) {
                Ok(r) => r,
                Err(err) => panic!("build delta row failed: {err}"),
            };
            with alloc = alloc {
                edit.updated_rows.push(row);
                edit.cell_updates.push(DeltaCell {
                    cell: CellId { of: name, cell },
                    digest: new_out,
                    moved: Serial(11),
                });
            }
        }
        for &idx in &retired_ids {
            let name = test_name("base_row", idx);
            let cell = test_cell(idx);
            with alloc = alloc {
                edit.retired_row_ids.push(name);
                edit.cell_updates.push(DeltaCell {
                    cell: CellId { of: name, cell },
                    digest: ABSENT,
                    moved: Serial(11),
                });
            }
        }

        let committed = match journal.commit_delta(edit, alloc) {
            Ok(out) => out,
            Err(err) => panic!("commit 5-row delta failed: {err}"),
        };
        let outcome = LinearGuard::new(committed, |o: DeltaCommitOutcome| o.drop_with(alloc));

        let (stats, encoded_bytes) = match &*outcome {
            DeltaCommitOutcome::Delta { encoded, stats, .. } => (*stats, encoded.as_slice()),
            DeltaCommitOutcome::RequiresFullRollup { stats, .. } => {
                panic!("expected Delta commit for 5/50,000 edit, got Full: {stats:?}");
            }
        };

        assert_eq!(stats.answer_commit_mode, AnswerCommitMode::Delta);
        assert_eq!(stats.delta_depth, 1);
        assert_eq!(stats.dirty_rows, 5);
        assert!(
            stats.delta_bytes_written < 4_096,
            "causal: 5-row BED8 delta must be < 4096 bytes, got {}",
            stats.delta_bytes_written
        );
        assert!(
            stats.base_bytes_avoided > 500_000,
            "causal: BED8 delta must avoid > 500_000 base bytes, got {}",
            stats.base_bytes_avoided
        );

        // Verify wire round-trip and checksum tamper rejection.
        let decoded_ok = match DeltaRecord::decode(encoded_bytes, alloc) {
            Ok(rec) => rec,
            Err(err) => panic!("decode canonical BED8 failed: {err}"),
        };
        let decoded = LinearGuard::new(decoded_ok, |r: DeltaRecord| r.drop_with(alloc));
        assert_eq!(decoded.fields().delta_depth, 1);
        assert_eq!(decoded.fields().updated_rows.len(), 3);
        assert_eq!(decoded.fields().retired_row_ids.len(), 2);
        let result = with alloc = alloc { decoded.encode() };
        let reencoded = match result {
            Ok(bytes) => guard_column(bytes, alloc),
            Err(err) => panic!("re-encode canonical BED8 failed: {err}"),
        };
        assert_eq!(reencoded.as_slice(), encoded_bytes);

        let mut corrupted = LinearGuard::new(
            with alloc = alloc { CapVec::from_slice(encoded_bytes) },
            |v: CapVec<u8>| v.drop_with(alloc),
        );
        corrupted.as_mut_slice()[HEADER_BYTES] ^= 0xFF;
        match DeltaRecord::decode(corrupted.as_slice(), alloc) {
            Err(err) => assert_eq!(err, DeltaCodecError::ChecksumMismatch),
            Ok(rec) => {
                rec.drop_with(alloc);
                panic!("expected ChecksumMismatch on tampered BED8 bytes");
            }
        }

        // A valid checksum cannot make an unmade, unowed row a standing answer.
        corrupted.as_mut_slice().copy_from_slice(encoded_bytes);
        let flags_at = HEADER_BYTES + retired_ids.len() * NAME_BYTES + DELTA_ROW_MIN_BYTES - 13;
        corrupted.as_mut_slice()[flags_at] = Flags::UNMADE;
        let end = corrupted.len() - CHECKSUM_BYTES;
        let checksum = ContentId::of(DELTA_CHECKSUM_DOMAIN, &corrupted.as_slice()[..end]);
        corrupted.as_mut_slice()[end..].copy_from_slice(&checksum.0);
        match DeltaRecord::decode(corrupted.as_slice(), alloc) {
            Err(err) => assert_eq!(err, DeltaCodecError::InvalidRowFlags { flags: Flags::UNMADE }),
            Ok(rec) => {
                rec.drop_with(alloc);
                panic!("accepted invalid BED8 row flags");
            }
        }

        // Verify exact LastAnswer lookup parity across updated, retired, and unchanged rows.
        {
            let view = LinearGuard::new(
                journal.view(&base_answer, alloc).require("allocate delta view"),
                |v: DeltaAnswerView<'_, Answer<'_>>| v.drop_with(alloc),
            );
            assert_eq!(view.serial(), Serial(11));

            for &idx in &updated_ids {
                let name = test_name("base_row", idx);
                let members = guard_column(with alloc = alloc { view.file_tasks(test_file(idx % 64)) }.require("file members"), alloc);
                assert!(members.as_slice() == [name]);
                let got = view.row(name).require("row lookup").require("updated row present");
                assert_eq!(got.serial, Serial(11));
                assert_eq!(got.out, ContentId::of("updated_out", &idx.to_le_bytes()));
                assert_eq!(got.findings, 1);
                assert_eq!(view.stands(name), Some(true));
                let cell_id = CellId { of: name, cell: test_cell(idx) };
                assert_eq!(view.content(cell_id), ContentId::of("updated_out", &idx.to_le_bytes()));
                assert_eq!(view.moved(cell_id), Serial(11));
            }

            for &idx in &retired_ids {
                let name = test_name("base_row", idx);
                let members = guard_column(with alloc = alloc { view.file_tasks(test_file(idx % 64)) }.require("file members"), alloc);
                assert!(members.is_empty());
                assert_eq!(view.row(name).require("retired lookup"), None);
                assert_eq!(view.stands(name), None);
                let cell_id = CellId { of: name, cell: test_cell(idx) };
                assert_eq!(view.content(cell_id), ABSENT);
                assert_eq!(view.digest(cell_id), CellDigest::ABSENT);
            }

            for unchanged_idx in [0u32, 1u32, 999u32, 49_999u32] {
                let name = test_name("base_row", unchanged_idx);
                let got = view.row(name).require("unchanged lookup").require("unchanged row present");
                assert_eq!(got.serial, Serial(10));
                assert_eq!(got.out, ContentId::of("base_out", &unchanged_idx.to_le_bytes()));
                let cell_id = CellId { of: name, cell: test_cell(unchanged_idx) };
                assert_eq!(view.content(cell_id), ContentId::of("base_out", &unchanged_idx.to_le_bytes()));
            }
        }

        // Chain deltas 2..=8 cleanly, then verify edit #9 triggers automatic full compaction rollup.
        for step in 2u8..=MAX_DELTA_DEPTH {
            let mut step_edit = DeltaEdit::new(Serial(10 + u64::from(step)));
            let idx = 100u32 + u32::from(step);
            let name = test_name("base_row", idx);
            let cell = test_cell(idx);
            let new_out = ContentId::of("chain_out", &[step]);
            let row = match DeltaRow::build(
                name,
                Key(ContentId::of("chain_key", &[step])),
                new_out,
                Serial(10 + u64::from(step)),
                phase,
                test_file(idx % 64),
                ContentId::of("chain_src", &[step]),
                Flags(0),
                0,
                &[(cell, new_out)],
                &[],
                alloc,
            ) {
                Ok(r) => r,
                Err(err) => panic!("build chain row failed: {err}"),
            };
            with alloc = alloc {
                step_edit.updated_rows.push(row);
                step_edit.cell_updates.push(DeltaCell {
                    cell: CellId { of: name, cell },
                    digest: new_out,
                    moved: Serial(10 + u64::from(step)),
                });
            }
            let step_committed = match journal.commit_delta(step_edit, alloc) {
                Ok(out) => out,
                Err(err) => panic!("chain delta commit failed: {err}"),
            };
            let res = LinearGuard::new(step_committed, |o: DeltaCommitOutcome| o.drop_with(alloc));
            assert_eq!(res.stats().answer_commit_mode, AnswerCommitMode::Delta);
            assert_eq!(res.stats().delta_depth, step);
        }
        assert_eq!(journal.delta_depth(), MAX_DELTA_DEPTH);

        // A stale edit must not erase a newer cell movement during compaction.
        let tip = journal.head_digest();
        let mut stale = DeltaEdit::new(Serial(19));
        with alloc = alloc {
            stale.cell_updates.push(DeltaCell {
                cell: CellId { of: test_name("base_row", 10), cell: test_cell(10) },
                digest: ABSENT,
                moved: Serial(11),
            });
        }
        match journal.commit_delta(stale, alloc) {
            Ok(outcome) => {
                outcome.drop_with(alloc);
                panic!("accepted backdated change");
            }
            Err(error) => assert_eq!(error, DeltaCodecError::UnsortedOrDuplicate { what: "stale cell generation" }),
        }
        assert_eq!(journal.head_digest(), tip);

        // Next edit at delta_depth == 8 MUST trigger automatic full rollup with all accumulated edits.
        let mut ninth = DeltaEdit::new(Serial(19));
        let ninth_name = test_name("base_row", 200);
        let ninth_cell = test_cell(200);
        let ninth_out = ContentId::of("ninth_out", b"9");
        let ninth_row = match DeltaRow::build(
            ninth_name,
            Key(ContentId::of("ninth_key", b"9")),
            ninth_out,
            Serial(19),
            phase,
            test_file(200 % 64),
            ContentId::of("ninth_src", b"9"),
            Flags(0),
            0,
            &[(ninth_cell, ninth_out)],
            &[],
            alloc,
        ) {
            Ok(r) => r,
            Err(err) => panic!("build ninth row failed: {err}"),
        };
        with alloc = alloc {
            ninth.updated_rows.push(ninth_row);
            ninth.cell_updates.push(DeltaCell {
                cell: CellId { of: ninth_name, cell: ninth_cell },
                digest: ninth_out,
                moved: Serial(19),
            });
        }
        let ninth_committed = match journal.commit_delta(ninth, alloc) {
            Ok(out) => out,
            Err(err) => panic!("auto-rollup at depth 8 failed: {err}"),
        };
        let rollup = LinearGuard::new(ninth_committed, |o: DeltaCommitOutcome| o.drop_with(alloc));
        match &*rollup {
            DeltaCommitOutcome::RequiresFullRollup { folded, stats } => {
                assert_eq!(stats.answer_commit_mode, AnswerCommitMode::Full);
                assert_eq!(
                    stats.full_reason,
                    Some(FullCommitReason::DepthLimitReached {
                        current_depth: MAX_DELTA_DEPTH,
                        max_depth: MAX_DELTA_DEPTH,
                    })
                );
                assert_eq!(folded.retired_row_ids.len(), 2);
                // 3 from delta 1 + 7 from deltas 2..=8 + 1 from ninth edit = 11 distinct updated rows.
                assert_eq!(folded.updated_rows.len(), 11);
            }
            DeltaCommitOutcome::Delta { stats, .. } => {
                panic!("expected auto-rollup at delta_depth == 8, got Delta: {stats:?}");
            }
        }

        // Applying full rollup resets delta depth to 0 cleanly.
        let new_base = ContentId::of("bep9 rolled-up root", b"v2").0;
        let DeltaCommitOutcome::RequiresFullRollup { folded, .. } = &*rollup else { panic!("expected fold") };
        journal.record_full_rollup(folded, new_base, BASE_ROWS_USIZE - 2, BASE_BYTES, alloc).require("confirm fold");
        assert!(matches!(
            journal.record_full_rollup(folded, [0; 32], 0, 0, alloc),
            Err(DeltaCodecError::ChainParentMismatch { .. })
        ));
        assert_eq!(journal.delta_depth(), 0);
        assert_eq!(journal.head_digest(), new_base);
        for serial in [Serial(18), Serial(19)] {
            match journal.commit_delta(DeltaEdit::new(serial), alloc) {
                Ok(outcome) => {
                    outcome.drop_with(alloc);
                    panic!("accepted stale generation");
                }
                Err(error) => assert_eq!(error, DeltaCodecError::UnsortedOrDuplicate { what: "chain serials" }),
            }
        }
        assert_eq!(journal.head_digest(), new_base);
    }
}
