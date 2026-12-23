//! Denormalized zero-join Parquet serialization for [`CausalGraph`] via `blaze-parquet`.
//!
//! Writes all 25 canonical columns using [`Compression::HOT`] (encoded, uncompressed pages) so
//! incremental builds persist 1,000-row causal graphs in well under a millisecond while remaining
//! directly queryable by DuckDB (`read_parquet('causal.parquet')`) with zero joins.

use core::alloc::Allocator;
use core::fmt;

use blaze_columns::{Batch, Column, ColumnError, Field, Scalar, Texts, Type, Values};
use blaze_int::Int;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, FixedString, LinearGuard, String, Vec, cap};
use blaze_parquet::{Compression, File, Options, ParquetError};

use crate::graph::CausalGraph;
use crate::model::{CAUSAL_SCHEMA, CausalMeta, CausalRow, CauseKind, StageKind};

const META_SCHEMA: &str = "blaze.schema";
const META_TABLE: &str = "blaze.table";
const META_TABLE_VALUE: &str = "causal";
const META_REQUEST_GEN: &str = "blaze.causal.request_gen";
const META_WALL_NS: &str = "blaze.causal.wall_ns";
const META_TOTAL_TASKS: &str = "blaze.causal.total_tasks";
const META_CERTIFIED: &str = "blaze.causal.certified";

/// Canonical column names in exact Parquet schema order (25 denormalized columns).
pub const CAUSAL_COLUMN_NAMES: [&str; 25] = [
    "task_idx",
    "task_id",
    "label",
    "crate_name",
    "stage",
    "wave",
    "cause_kind",
    "parent_idx",
    "definer_label",
    "cell_kind",
    "was_digest",
    "now_digest",
    "root_idx",
    "root_label",
    "depth",
    "identical",
    "cells_moved",
    "fanout_direct",
    "fanout_total",
    "wasted_descendants",
    "start_ns",
    "dur_ns",
    "subtree_dur_ns",
    "worker_id",
    "failed",
];

/// Errors produced while encoding or decoding a causal Parquet file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CausalParquetError {
    /// Underlying Parquet framing, Thrift, page, or codec error.
    Parquet(ParquetError),
    /// Columnar batch construction error.
    Column(ColumnError),
    /// A required footer key-value metadata entry is absent.
    MissingMeta { key: &'static str },
    /// A footer key-value metadata entry failed to parse.
    InvalidMeta { key: &'static str },
    /// Footer `blaze.schema` does not match [`CAUSAL_SCHEMA`] (`"causal.v1"`).
    UnsupportedSchema,
    /// A column's physical/logical Parquet type does not match the `causal.v1` schema.
    ColumnType { column: &'static str },
    /// A non-nullable `causal.v1` column contained a null cell.
    NullValue { column: &'static str, row: usize },
    /// A `stage` or `cause_kind` text cell held an unknown variant name.
    InvalidEnum { column: &'static str, row: usize },
}

impl From<ParquetError> for CausalParquetError {
    fn from(error: ParquetError) -> Self {
        CausalParquetError::Parquet(error)
    }
}

impl From<ColumnError> for CausalParquetError {
    fn from(error: ColumnError) -> Self {
        CausalParquetError::Column(error)
    }
}

impl fmt::Display for CausalParquetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CausalParquetError::Parquet(e) => write!(f, "causal parquet error: {e}"),
            CausalParquetError::Column(e) => write!(f, "causal column error: {e}"),
            CausalParquetError::MissingMeta { key } => {
                write!(f, "causal parquet missing required metadata key `{key}`")
            }
            CausalParquetError::InvalidMeta { key } => {
                write!(f, "causal parquet metadata key `{key}` has an invalid value")
            }
            CausalParquetError::UnsupportedSchema => {
                write!(f, "causal parquet schema does not match `{CAUSAL_SCHEMA}`")
            }
            CausalParquetError::ColumnType { column } => {
                write!(f, "causal parquet column `{column}` has an unexpected type")
            }
            CausalParquetError::NullValue { column, row } => {
                write!(f, "causal parquet column `{column}` has an unexpected null at row {row}")
            }
            CausalParquetError::InvalidEnum { column, row } => {
                write!(f, "causal parquet column `{column}` has an unknown enum variant at row {row}")
            }
        }
    }
}

impl core::error::Error for CausalParquetError {}

fn causal_fields<'a>() -> impl Iterator<Item = Field<Alloc<'a>>> {
    let types: [Scalar; CAUSAL_COLUMN_NAMES.len()] = [
        Scalar::U32, Scalar::U64, Scalar::Text, Scalar::Text, Scalar::Text,
        Scalar::U32, Scalar::Text, Scalar::I32, Scalar::Text, Scalar::Text,
        Scalar::U64, Scalar::U64, Scalar::U32, Scalar::Text, Scalar::U32,
        Scalar::Bool, Scalar::U32, Scalar::U32, Scalar::U32, Scalar::U32,
        Scalar::U64, Scalar::U64, Scalar::U64, Scalar::U32, Scalar::Bool,
    ];
    CAUSAL_COLUMN_NAMES.into_iter().zip(types)
        .map(|(name, scalar)| Field::new(name, Type::One(scalar), false))
}

// Column::texts_of panics when cumulative UTF-8 offsets exceed u32.
fn text_column<'s, 'a>(
    values: impl Iterator<Item = &'s str>,
    alloc: Alloc<'a>,
) -> Result<Column<Alloc<'a>>, ColumnError> {
    let mut texts = Texts::new_in(alloc);
    for value in values {
        texts.try_push(value)?;
    }
    Column::try_new(Values::Text(texts), None)
}

/// Serializes `graph` and `meta` into Parquet bytes using [`Compression::HOT`].
pub fn write_causal_parquet<'a, A: Allocator>(
    graph: &CausalGraph<A>,
    meta: &CausalMeta,
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, CausalParquetError> {
    let options = Options { compression: Compression::HOT, ..Options::DEFAULT };
    with alloc = alloc { encode_checked(graph, meta, options) }
}

/// Serializes `graph` and `meta` into Parquet bytes using caller-specified [`Options`].
pub fn write_causal_parquet_with_options<'a, A: Allocator>(
    graph: &CausalGraph<A>,
    meta: &CausalMeta,
    options: Options,
) -> Result<cap::Vec<u8>, CausalParquetError> using alloc: Alloc<'a> {
    // The codec returns an allocator-owning buffer without a safe ownership transfer.
    // Keep the default CLI path zero-copy and convert only for custom options.
    let bytes = encode_checked(graph, meta, options)?;
    cap::Vec::try_from_slice(bytes.as_slice())
        .map_err(|failure| CausalParquetError::Parquet(allocation_error("parquet output", failure)))
}

fn encode_checked<'a, A: Allocator>(
    graph: &CausalGraph<A>,
    meta: &CausalMeta,
    options: Options,
) -> Result<Vec<u8, Alloc<'a>>, CausalParquetError> using alloc: Alloc<'a> {
    if meta.schema != CAUSAL_SCHEMA {
        return Err(CausalParquetError::UnsupportedSchema);
    }
    if graph.len() > meta.total_tasks.widen_to::<usize>() {
        return Err(CausalParquetError::InvalidMeta { key: META_TOTAL_TASKS });
    }
    if !graph.is_valid() {
        return Err(ParquetError::Corrupt {
            column: blaze_parquet::column_name("task_idx"),
            what: "cannot serialize an invalid causal forest",
        }.into());
    }
    encode_rows(graph, meta, options)
}

#[cfg(test)]
pub(super) fn encode_causal_parquet<'a, A: Allocator>(
    graph: &CausalGraph<A>,
    meta: &CausalMeta,
    options: Options,
) -> Result<Vec<u8, Alloc<'a>>, CausalParquetError> using alloc: Alloc<'a> {
    encode_rows(graph, meta, options)
}

fn encode_rows<'a, A: Allocator>(
    graph: &CausalGraph<A>,
    meta: &CausalMeta,
    options: Options,
) -> Result<Vec<u8, Alloc<'a>>, CausalParquetError> using alloc: Alloc<'a> {
    let rows = graph.rows();

    let fields = Vec::from_iter_in(causal_fields(), alloc);

    let mut columns = Vec::with_capacity_in(CAUSAL_COLUMN_NAMES.len(), alloc);
    columns.push(Column::values(rows.iter().map(|r| r.task_idx), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.task_id), alloc));
    columns.push(text_column(rows.iter().map(|r| r.label.as_str()), alloc)?);
    columns.push(text_column(rows.iter().map(|r| r.crate_name.as_str()), alloc)?);
    columns.push(text_column(rows.iter().map(|r| r.stage.as_str()), alloc)?);
    columns.push(Column::values(rows.iter().map(|r| r.wave), alloc));
    columns.push(text_column(rows.iter().map(|r| r.cause_kind.as_str()), alloc)?);
    columns.push(Column::values(rows.iter().map(|r| r.parent_idx), alloc));
    columns.push(text_column(rows.iter().map(|r| r.definer_label.as_str()), alloc)?);
    columns.push(text_column(rows.iter().map(|r| r.cell_kind.as_str()), alloc)?);
    columns.push(Column::values(rows.iter().map(|r| r.was_digest), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.now_digest), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.root_idx), alloc));
    columns.push(text_column(rows.iter().map(|r| r.root_label.as_str()), alloc)?);
    columns.push(Column::values(rows.iter().map(|r| r.depth), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.identical), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.cells_moved), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.fanout_direct), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.fanout_total), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.wasted_descendants), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.start_ns), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.dur_ns), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.subtree_dur_ns), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.worker_id), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.failed), alloc));

    let batch = Batch::try_new(fields, columns)?;

    // Decimal u64 and u32 metadata fit in 20 and 10 bytes respectively.
    let mut request_gen_s = FixedString::<20>::new();
    let mut wall_ns_s = FixedString::<20>::new();
    let mut total_tasks_s = FixedString::<10>::new();
    blaze_own::text::format_into(&mut request_gen_s, core::format_args!("{}", meta.request_gen));
    blaze_own::text::format_into(&mut wall_ns_s, core::format_args!("{}", meta.wall_ns));
    blaze_own::text::format_into(&mut total_tasks_s, core::format_args!("{}", meta.total_tasks));
    let certified_s = if meta.certified { "true" } else { "false" };

    let metadata = [
        (META_SCHEMA, meta.schema),
        (META_TABLE, META_TABLE_VALUE),
        (META_REQUEST_GEN, request_gen_s.as_str()),
        (META_WALL_NS, wall_ns_s.as_str()),
        (META_TOTAL_TASKS, total_tasks_s.as_str()),
        (META_CERTIFIED, certified_s),
    ];

    // Return the codec's buffer directly without copying the entire file.
    let bytes = blaze_parquet::write(
        batch.fields(),
        core::slice::from_ref(&batch),
        &metadata,
        options,
        alloc,
    )?;
    Ok(bytes)
}

fn require_meta<'a>(file: &'a File<'_, Alloc<'_>>, key: &'static str) -> Result<&'a str, CausalParquetError> {
    let mut entries = file.meta().key_value.iter().filter(|entry| entry.key.as_str() == key);
    let entry = entries.next().ok_or(CausalParquetError::MissingMeta { key })?;
    if entries.next().is_some() {
        return Err(CausalParquetError::InvalidMeta { key });
    }
    entry.value.as_ref().map(|s| s.as_str()).ok_or(CausalParquetError::InvalidMeta { key })
}

fn parse_u64_meta(file: &File<'_, Alloc<'_>>, key: &'static str) -> Result<u64, CausalParquetError> {
    let text = require_meta(file, key)?;
    if !text.bytes().all(|b| b.is_ascii_digit()) || (text.len() > 1 && text.starts_with('0')) {
        return Err(CausalParquetError::InvalidMeta { key });
    }
    text.parse::<u64>().map_err(|_| CausalParquetError::InvalidMeta { key })
}

fn parse_u32_meta(file: &File<'_, Alloc<'_>>, key: &'static str) -> Result<u32, CausalParquetError> {
    parse_u64_meta(file, key)?
        .narrow::<u32>()
        .map_err(|_| CausalParquetError::InvalidMeta { key })
}

fn parse_bool_meta(file: &File<'_, Alloc<'_>>, key: &'static str) -> Result<bool, CausalParquetError> {
    match require_meta(file, key)? {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(CausalParquetError::InvalidMeta { key }),
    }
}

fn allocation_error(column: &str, failure: AllocFailure) -> ParquetError {
    ParquetError::TooLarge {
        column: blaze_parquet::column_name(column),
        what: match failure {
            AllocFailure::CapacityOverflow { .. } => "causal column capacity overflow",
            AllocFailure::Refused { .. } => "allocator refused causal column storage",
        },
    }
}

// Strictly decreasing depth proves acyclicity. Thus each child's stored
// totals can be used in its parent's local equation, even in arbitrary
// topological order. Checking every equation proves the totals by induction.
pub(super) fn validate_forest<A: Allocator, B: Allocator + Copy>(
    rows: &[CausalRow<A>],
    alloc: B,
) -> Result<(), CausalParquetError> {
    let corrupt = |name: &str| ParquetError::Corrupt {
        column: blaze_parquet::column_name(name),
        what: "inconsistent causal forest",
    };
    if rows.len() > u32::MAX.widen_to::<usize>() {
        return Err(corrupt("task_idx").into());
    }
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let mut sums = with alloc = scratch {
        let buffer = cap::Vec::try_with_capacity(rows.len().min(crate::graph::INITIAL_ROWS))
            .map_err(|failure| allocation_error("fanout_total", failure))?;
        LinearGuard::new(buffer, move |v| v.drop_with(scratch))
    };
    let mut total_ns = 0u64;
    for row in rows {
        total_ns = total_ns.checked_add(row.dur_ns).ok_or_else(|| corrupt("dur_ns"))?;
        row.start_ns.checked_add(row.dur_ns).ok_or_else(|| corrupt("start_ns"))?;
        with alloc = scratch { sums.try_push((0u32, 0u32, 0u32, row.dur_ns)) }
            .map_err(|refused| allocation_error("fanout_total", refused.why))?;
    }
    for (i, row) in rows.iter().enumerate() {
        if row.task_idx.widen_to::<usize>() != i {
            return Err(corrupt("task_idx").into());
        }
        if row.parent_idx == -1 {
            if row.depth != 0 {
                return Err(corrupt("depth").into());
            }
            if row.root_idx != row.task_idx {
                return Err(corrupt("root_idx").into());
            }
            if row.root_label != row.label {
                return Err(corrupt("root_label").into());
            }
        } else {
            let p = row.parent_idx.narrow::<usize>().map_err(|_| corrupt("parent_idx"))?;
            let parent = rows.get(p).ok_or_else(|| corrupt("parent_idx"))?;
            if parent.depth.checked_add(1) != Some(row.depth) {
                return Err(corrupt("depth").into());
            }
            if parent.root_idx != row.root_idx {
                return Err(corrupt("root_idx").into());
            }
            if parent.root_label != row.root_label {
                return Err(corrupt("root_label").into());
            }
            let sum = sums.get_mut(p).ok_or_else(|| corrupt("parent_idx"))?;
            sum.0 = sum.0.checked_add(1).ok_or_else(|| corrupt("fanout_direct"))?;
            sum.1 = sum.1.checked_add(row.fanout_total).and_then(|v| v.checked_add(1))
                .ok_or_else(|| corrupt("fanout_total"))?;
            sum.2 = sum.2.checked_add(row.wasted_descendants)
                .and_then(|v| v.checked_add(u32::from(row.identical)))
                .ok_or_else(|| corrupt("wasted_descendants"))?;
            sum.3 = sum.3.checked_add(row.subtree_dur_ns).ok_or_else(|| corrupt("subtree_dur_ns"))?;
        }
    }
    for (row, &(fanout_direct, fanout_total, wasted_descendants, subtree_dur_ns))
        in rows.iter().zip(sums.iter())
    {
        if fanout_direct != row.fanout_direct {
            return Err(corrupt("fanout_direct").into());
        }
        if fanout_total != row.fanout_total {
            return Err(corrupt("fanout_total").into());
        }
        if wasted_descendants != row.wasted_descendants {
            return Err(corrupt("wasted_descendants").into());
        }
        if subtree_dur_ns != row.subtree_dur_ns {
            return Err(corrupt("subtree_dur_ns").into());
        }
    }
    Ok(())
}

/// Deserializes a causal Parquet file written by [`write_causal_parquet`], validating schema
/// metadata and all 25 canonical columns.
pub fn read_causal_parquet<'a>(
    bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<(CausalMeta, CausalGraph<Alloc<'a>>), CausalParquetError> {
    let file = File::open(bytes, alloc)?;

    let schema = require_meta(&file, META_SCHEMA)?;
    if schema != CAUSAL_SCHEMA {
        return Err(CausalParquetError::UnsupportedSchema);
    }
    if require_meta(&file, META_TABLE)? != META_TABLE_VALUE {
        return Err(CausalParquetError::InvalidMeta { key: META_TABLE });
    }
    // Check even files with no row groups. A name projection alone would
    // silently select the first occurrence of a duplicate column.
    if file.fields().len() != CAUSAL_COLUMN_NAMES.len() {
        return Err(CausalParquetError::UnsupportedSchema);
    }
    let mut projection = [0usize; CAUSAL_COLUMN_NAMES.len()];
    for ((field, column), slot) in causal_fields().zip(CAUSAL_COLUMN_NAMES).zip(projection.iter_mut()) {
        let index = file.column(column).ok_or(CausalParquetError::UnsupportedSchema)?;
        if file.fields().get(index) != Some(&field) {
            return Err(CausalParquetError::ColumnType { column });
        }
        *slot = index;
    }

    let request_gen = parse_u64_meta(&file, META_REQUEST_GEN)?;
    let wall_ns = parse_u64_meta(&file, META_WALL_NS)?;
    let total_tasks = parse_u32_meta(&file, META_TOTAL_TASKS)?;
    let certified = parse_bool_meta(&file, META_CERTIFIED)?;
    let meta = CausalMeta::new(request_gen, wall_ns, total_tasks, certified);

    // The codec reserves per-column storage from group.num_rows. Prove
    // counts agree before it allocates, including every required flat leaf.
    let total_rows = file.num_rows().narrow::<u32>()
        .map_err(|_| CausalParquetError::InvalidMeta { key: "num_rows" })?;
    if total_rows > total_tasks {
        return Err(CausalParquetError::InvalidMeta { key: META_TOTAL_TASKS });
    }
    let mut remaining = file.num_rows();
    let mut previous_end = 4i64;
    for group in file.meta().row_groups.iter() {
        if group.columns.len() != CAUSAL_COLUMN_NAMES.len() {
            return Err(CausalParquetError::UnsupportedSchema);
        }
        if group.num_rows <= 0 || group.num_rows > remaining {
            return Err(CausalParquetError::InvalidMeta { key: "num_rows" });
        }
        remaining = remaining.checked_sub(group.num_rows)
            .ok_or(CausalParquetError::InvalidMeta { key: "num_rows" })?;
        let mut compressed = 0i64;
        let mut uncompressed = 0i64;
        for (field, chunk) in file.fields().iter().zip(group.columns.iter()) {
            let name = field.name();
            let chunk_meta = chunk.meta.as_ref().ok_or(CausalParquetError::UnsupportedSchema)?;
            let start = chunk_meta.start();
            if chunk.file_path.is_some()
                || chunk_meta.path.len() != 1 || chunk_meta.path.first().map(|part| part.as_str()) != Some(name)
                || chunk_meta.num_values != group.num_rows
                || start < previous_end
                || chunk_meta.dictionary_page_offset.is_some_and(|offset| offset != start)
                || chunk_meta.total_compressed_size <= 0 || chunk_meta.total_uncompressed_size <= 0
                || chunk_meta.statistics.as_ref().is_some_and(|s| s.null_count.is_some_and(|n| n != 0))
            {
                return Err(ParquetError::Corrupt {
                    column: blaze_parquet::column_name(name),
                    what: "invalid causal chunk location, path, size, or value count",
                }.into());
            }
            previous_end = start.checked_add(chunk_meta.total_compressed_size)
                .ok_or(CausalParquetError::InvalidMeta { key: "chunk_end" })?;
            compressed = compressed.checked_add(chunk_meta.total_compressed_size)
                .ok_or(CausalParquetError::InvalidMeta { key: "total_compressed_size" })?;
            uncompressed = uncompressed.checked_add(chunk_meta.total_uncompressed_size)
                .ok_or(CausalParquetError::InvalidMeta { key: "total_byte_size" })?;
        }
        if group.total_byte_size != uncompressed
            || group.total_compressed_size.is_some_and(|v| v != compressed)
        {
            return Err(CausalParquetError::InvalidMeta { key: "row_group_size" });
        }
    }
    if remaining != 0 {
        return Err(CausalParquetError::InvalidMeta { key: "num_rows" });
    }

    // Reserve only a bounded prefix from metadata and grow fallibly as rows decode.
    let initial = total_rows.widen_to::<usize>().min(crate::graph::INITIAL_ROWS);
    let buffer = with alloc = alloc { cap::Vec::try_with_capacity(initial) }
        .map_err(|failure| allocation_error("task_idx", failure))?;
    let mut rows = LinearGuard::new(buffer, |v| v.drop_with(alloc));

    let copy_text = |value: Option<&str>, column: &'static str, row: usize| {
        let text = value.ok_or(CausalParquetError::NullValue { column, row })?;
        String::try_from_str_in(text, alloc)
            .map_err(|failure| CausalParquetError::Parquet(allocation_error(column, failure)))
    };
    for group in 0..file.row_groups() {
        let batch = file.read_group(group, &projection)?;
        let [
            task_idx_name, task_id_name, label_name, crate_field_name,
            stage_name, wave_name, cause_kind_name, parent_idx_name,
            definer_label_name, cell_kind_name, was_digest_name, now_digest_name,
            root_idx_name, root_label_name, depth_name, identical_name,
            cells_moved_name, fanout_direct_name, fanout_total_name, wasted_descendants_name,
            start_ns_name, dur_ns_name, subtree_dur_ns_name, worker_id_name,
            failed_name,
        ] = CAUSAL_COLUMN_NAMES;
        let [
            task_idx_column, task_id_column, label_column, crate_column,
            stage_column, wave_column, cause_column, parent_column,
            definer_column, cell_kind_column, was_column, now_column,
            root_idx_column, root_label_column, depth_column, identical_column,
            cells_moved_column, fanout_direct_column, fanout_total_column, wasted_column,
            start_ns_column, dur_ns_column, subtree_dur_column, worker_column,
            failed_column,
        ] = batch.columns() else {
            return Err(CausalParquetError::UnsupportedSchema);
        };
        let task_idx_col = task_idx_column.u32s().ok_or(CausalParquetError::ColumnType { column: task_idx_name })?;
        let task_id_col = task_id_column.u64s().ok_or(CausalParquetError::ColumnType { column: task_id_name })?;
        let label_col = label_column.strs().ok_or(CausalParquetError::ColumnType { column: label_name })?;
        let crate_col = crate_column.strs().ok_or(CausalParquetError::ColumnType { column: crate_field_name })?;
        let stage_col = stage_column.strs().ok_or(CausalParquetError::ColumnType { column: stage_name })?;
        let wave_col = wave_column.u32s().ok_or(CausalParquetError::ColumnType { column: wave_name })?;
        let cause_col = cause_column.strs().ok_or(CausalParquetError::ColumnType { column: cause_kind_name })?;
        let parent_col = parent_column.i32s().ok_or(CausalParquetError::ColumnType { column: parent_idx_name })?;
        let definer_col = definer_column.strs().ok_or(CausalParquetError::ColumnType { column: definer_label_name })?;
        let cell_kind_col = cell_kind_column.strs().ok_or(CausalParquetError::ColumnType { column: cell_kind_name })?;
        let was_col = was_column.u64s().ok_or(CausalParquetError::ColumnType { column: was_digest_name })?;
        let now_col = now_column.u64s().ok_or(CausalParquetError::ColumnType { column: now_digest_name })?;
        let root_idx_col = root_idx_column.u32s().ok_or(CausalParquetError::ColumnType { column: root_idx_name })?;
        let root_label_col = root_label_column.strs().ok_or(CausalParquetError::ColumnType { column: root_label_name })?;
        let depth_col = depth_column.u32s().ok_or(CausalParquetError::ColumnType { column: depth_name })?;
        let identical_col = identical_column.bools().ok_or(CausalParquetError::ColumnType { column: identical_name })?;
        let cells_moved_col = cells_moved_column.u32s().ok_or(CausalParquetError::ColumnType { column: cells_moved_name })?;
        let fanout_direct_col = fanout_direct_column.u32s().ok_or(CausalParquetError::ColumnType { column: fanout_direct_name })?;
        let fanout_total_col = fanout_total_column.u32s().ok_or(CausalParquetError::ColumnType { column: fanout_total_name })?;
        let wasted_col = wasted_column.u32s().ok_or(CausalParquetError::ColumnType { column: wasted_descendants_name })?;
        let start_ns_col = start_ns_column.u64s().ok_or(CausalParquetError::ColumnType { column: start_ns_name })?;
        let dur_ns_col = dur_ns_column.u64s().ok_or(CausalParquetError::ColumnType { column: dur_ns_name })?;
        let subtree_dur_col = subtree_dur_column.u64s().ok_or(CausalParquetError::ColumnType { column: subtree_dur_ns_name })?;
        let worker_col = worker_column.u32s().ok_or(CausalParquetError::ColumnType { column: worker_id_name })?;
        let failed_col = failed_column.bools().ok_or(CausalParquetError::ColumnType { column: failed_name })?;

        for r in 0..batch.num_rows() {
            let abs_row = rows.len();
            let stage_str = stage_col.get(r).ok_or(CausalParquetError::NullValue { column: stage_name, row: abs_row })?;
            let stage = StageKind::parse(stage_str).ok_or(CausalParquetError::InvalidEnum { column: stage_name, row: abs_row })?;
            let cause_str = cause_col.get(r).ok_or(CausalParquetError::NullValue { column: cause_kind_name, row: abs_row })?;
            let cause_kind = CauseKind::parse(cause_str).ok_or(CausalParquetError::InvalidEnum { column: cause_kind_name, row: abs_row })?;

            let row = CausalRow {
                task_idx: task_idx_col.get(r).ok_or(CausalParquetError::NullValue { column: task_idx_name, row: abs_row })?,
                task_id: task_id_col.get(r).ok_or(CausalParquetError::NullValue { column: task_id_name, row: abs_row })?,
                label: copy_text(label_col.get(r), label_name, abs_row)?,
                crate_name: copy_text(crate_col.get(r), crate_field_name, abs_row)?,
                stage,
                wave: wave_col.get(r).ok_or(CausalParquetError::NullValue { column: wave_name, row: abs_row })?,
                cause_kind,
                parent_idx: parent_col.get(r).ok_or(CausalParquetError::NullValue { column: parent_idx_name, row: abs_row })?,
                definer_label: copy_text(definer_col.get(r), definer_label_name, abs_row)?,
                cell_kind: copy_text(cell_kind_col.get(r), cell_kind_name, abs_row)?,
                was_digest: was_col.get(r).ok_or(CausalParquetError::NullValue { column: was_digest_name, row: abs_row })?,
                now_digest: now_col.get(r).ok_or(CausalParquetError::NullValue { column: now_digest_name, row: abs_row })?,
                root_idx: root_idx_col.get(r).ok_or(CausalParquetError::NullValue { column: root_idx_name, row: abs_row })?,
                root_label: copy_text(root_label_col.get(r), root_label_name, abs_row)?,
                depth: depth_col.get(r).ok_or(CausalParquetError::NullValue { column: depth_name, row: abs_row })?,
                identical: identical_col.get(r).ok_or(CausalParquetError::NullValue { column: identical_name, row: abs_row })?,
                cells_moved: cells_moved_col.get(r).ok_or(CausalParquetError::NullValue { column: cells_moved_name, row: abs_row })?,
                fanout_direct: fanout_direct_col.get(r).ok_or(CausalParquetError::NullValue { column: fanout_direct_name, row: abs_row })?,
                fanout_total: fanout_total_col.get(r).ok_or(CausalParquetError::NullValue { column: fanout_total_name, row: abs_row })?,
                wasted_descendants: wasted_col.get(r).ok_or(CausalParquetError::NullValue { column: wasted_descendants_name, row: abs_row })?,
                start_ns: start_ns_col.get(r).ok_or(CausalParquetError::NullValue { column: start_ns_name, row: abs_row })?,
                dur_ns: dur_ns_col.get(r).ok_or(CausalParquetError::NullValue { column: dur_ns_name, row: abs_row })?,
                subtree_dur_ns: subtree_dur_col.get(r).ok_or(CausalParquetError::NullValue { column: subtree_dur_ns_name, row: abs_row })?,
                worker_id: worker_col.get(r).ok_or(CausalParquetError::NullValue { column: worker_id_name, row: abs_row })?,
                failed: failed_col.get(r).ok_or(CausalParquetError::NullValue { column: failed_name, row: abs_row })?,
            };
            with alloc = alloc { rows.try_push(row) }
                .map_err(|refused| allocation_error("task_idx", refused.why))?;
        }
    }

    if rows.len() != total_rows.widen_to::<usize>() {
        return Err(CausalParquetError::InvalidMeta { key: "num_rows" });
    }
    validate_forest(rows.as_slice(), alloc)?;
    Ok((meta, CausalGraph::from_validated_rows(LinearGuard::dismiss(rows), alloc)))
}
