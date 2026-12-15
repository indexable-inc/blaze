//! Denormalized zero-join Parquet serialization for [`CausalGraph`] via `blaze-parquet`.
//!
//! Writes all 25 canonical columns using [`Compression::HOT`] (encoded, uncompressed pages) so
//! incremental builds persist 1,000-row causal graphs in well under a millisecond while remaining
//! directly queryable by DuckDB (`read_parquet('causal.parquet')`) with zero joins.

use core::alloc::Allocator;
use core::fmt;

use blaze_columns::{Batch, Column, ColumnError, Field, Scalar, Type};
use blaze_int::Int;
use blaze_own::{Alloc, FixedString, String, Vec, format_into};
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

/// Serializes `graph` and `meta` into Parquet bytes using [`Compression::HOT`].
pub fn write_causal_parquet<'a, A: Allocator>(
    graph: &CausalGraph<A>,
    meta: &CausalMeta,
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, CausalParquetError> {
    let options = Options { compression: Compression::HOT, ..Options::DEFAULT };
    with (alloc = alloc) { write_causal_parquet_with_options(graph, meta, options) }
}

/// Serializes `graph` and `meta` into Parquet bytes using caller-specified [`Options`].
pub fn write_causal_parquet_with_options<'a, A: Allocator>(
    graph: &CausalGraph<A>,
    meta: &CausalMeta,
    options: Options,
) -> Result<Vec<u8, Alloc<'a>>, CausalParquetError> using alloc: Alloc<'a> {
    let rows = graph.rows();

    let mut fields = Vec::with_capacity_in(CAUSAL_COLUMN_NAMES.len(), alloc);
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[0], Type::One(Scalar::U32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[1], Type::One(Scalar::U64), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[2], Type::One(Scalar::Text), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[3], Type::One(Scalar::Text), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[4], Type::One(Scalar::Text), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[5], Type::One(Scalar::U32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[6], Type::One(Scalar::Text), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[7], Type::One(Scalar::I32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[8], Type::One(Scalar::Text), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[9], Type::One(Scalar::Text), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[10], Type::One(Scalar::U64), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[11], Type::One(Scalar::U64), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[12], Type::One(Scalar::U32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[13], Type::One(Scalar::Text), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[14], Type::One(Scalar::U32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[15], Type::One(Scalar::Bool), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[16], Type::One(Scalar::U32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[17], Type::One(Scalar::U32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[18], Type::One(Scalar::U32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[19], Type::One(Scalar::U32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[20], Type::One(Scalar::U64), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[21], Type::One(Scalar::U64), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[22], Type::One(Scalar::U64), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[23], Type::One(Scalar::U32), false));
    fields.push(Field::new(CAUSAL_COLUMN_NAMES[24], Type::One(Scalar::Bool), false));

    let mut columns = Vec::with_capacity_in(CAUSAL_COLUMN_NAMES.len(), alloc);
    columns.push(Column::values(rows.iter().map(|r| r.task_idx), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.task_id), alloc));
    columns.push(Column::texts_of(rows.iter().map(|r| r.label.as_str()), alloc));
    columns.push(Column::texts_of(rows.iter().map(|r| r.crate_name.as_str()), alloc));
    columns.push(Column::texts_of(rows.iter().map(|r| r.stage.as_str()), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.wave), alloc));
    columns.push(Column::texts_of(rows.iter().map(|r| r.cause_kind.as_str()), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.parent_idx), alloc));
    columns.push(Column::texts_of(rows.iter().map(|r| r.definer_label.as_str()), alloc));
    columns.push(Column::texts_of(rows.iter().map(|r| r.cell_kind.as_str()), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.was_digest), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.now_digest), alloc));
    columns.push(Column::values(rows.iter().map(|r| r.root_idx), alloc));
    columns.push(Column::texts_of(rows.iter().map(|r| r.root_label.as_str()), alloc));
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
    format_into!(&mut request_gen_s, "{}", meta.request_gen);
    format_into!(&mut wall_ns_s, "{}", meta.wall_ns);
    format_into!(&mut total_tasks_s, "{}", meta.total_tasks);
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
    file.value(key).ok_or(CausalParquetError::MissingMeta { key })
}

fn parse_u64_meta(file: &File<'_, Alloc<'_>>, key: &'static str) -> Result<u64, CausalParquetError> {
    require_meta(file, key)?
        .parse::<u64>()
        .map_err(|_| CausalParquetError::InvalidMeta { key })
}

fn parse_u32_meta(file: &File<'_, Alloc<'_>>, key: &'static str) -> Result<u32, CausalParquetError> {
    require_meta(file, key)?
        .parse::<u32>()
        .map_err(|_| CausalParquetError::InvalidMeta { key })
}

fn parse_bool_meta(file: &File<'_, Alloc<'_>>, key: &'static str) -> Result<bool, CausalParquetError> {
    match require_meta(file, key)? {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(CausalParquetError::InvalidMeta { key }),
    }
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

    let request_gen = parse_u64_meta(&file, META_REQUEST_GEN)?;
    let wall_ns = parse_u64_meta(&file, META_WALL_NS)?;
    let total_tasks = parse_u32_meta(&file, META_TOTAL_TASKS)?;
    let certified = parse_bool_meta(&file, META_CERTIFIED)?;
    let meta = CausalMeta::new(request_gen, wall_ns, total_tasks, certified);

    let total_rows = match file.num_rows().narrow::<usize>() {
        Ok(n) => n,
        Err(_) => return Err(CausalParquetError::InvalidMeta { key: "num_rows" }),
    };

    let batches = file.read_named(&CAUSAL_COLUMN_NAMES)?;
    let mut rows = Vec::with_capacity_in(total_rows, alloc);
    let mut row_offset = 0usize;

    for batch in batches.iter() {
        let task_idx_col = batch.column(0).u32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[0] })?;
        let task_id_col = batch.column(1).u64s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[1] })?;
        let label_col = batch.column(2).strs().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[2] })?;
        let crate_col = batch.column(3).strs().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[3] })?;
        let stage_col = batch.column(4).strs().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[4] })?;
        let wave_col = batch.column(5).u32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[5] })?;
        let cause_col = batch.column(6).strs().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[6] })?;
        let parent_col = batch.column(7).i32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[7] })?;
        let definer_col = batch.column(8).strs().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[8] })?;
        let cell_kind_col = batch.column(9).strs().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[9] })?;
        let was_col = batch.column(10).u64s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[10] })?;
        let now_col = batch.column(11).u64s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[11] })?;
        let root_idx_col = batch.column(12).u32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[12] })?;
        let root_label_col = batch.column(13).strs().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[13] })?;
        let depth_col = batch.column(14).u32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[14] })?;
        let identical_col = batch.column(15).bools().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[15] })?;
        let cells_moved_col = batch.column(16).u32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[16] })?;
        let fanout_direct_col = batch.column(17).u32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[17] })?;
        let fanout_total_col = batch.column(18).u32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[18] })?;
        let wasted_col = batch.column(19).u32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[19] })?;
        let start_ns_col = batch.column(20).u64s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[20] })?;
        let dur_ns_col = batch.column(21).u64s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[21] })?;
        let subtree_dur_col = batch.column(22).u64s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[22] })?;
        let worker_col = batch.column(23).u32s().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[23] })?;
        let failed_col = batch.column(24).bools().ok_or(CausalParquetError::ColumnType { column: CAUSAL_COLUMN_NAMES[24] })?;

        for r in 0..batch.num_rows() {
            let abs_row = row_offset + r;
            let stage_str = stage_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[4], row: abs_row })?;
            let stage = StageKind::parse(stage_str).ok_or(CausalParquetError::InvalidEnum { column: CAUSAL_COLUMN_NAMES[4], row: abs_row })?;
            let cause_str = cause_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[6], row: abs_row })?;
            let cause_kind = CauseKind::parse(cause_str).ok_or(CausalParquetError::InvalidEnum { column: CAUSAL_COLUMN_NAMES[6], row: abs_row })?;

            rows.push(CausalRow {
                task_idx: task_idx_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[0], row: abs_row })?,
                task_id: task_id_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[1], row: abs_row })?,
                label: String::from_str_in(
                    label_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[2], row: abs_row })?,
                    alloc,
                ),
                crate_name: String::from_str_in(
                    crate_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[3], row: abs_row })?,
                    alloc,
                ),
                stage,
                wave: wave_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[5], row: abs_row })?,
                cause_kind,
                parent_idx: parent_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[7], row: abs_row })?,
                definer_label: String::from_str_in(
                    definer_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[8], row: abs_row })?,
                    alloc,
                ),
                cell_kind: String::from_str_in(
                    cell_kind_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[9], row: abs_row })?,
                    alloc,
                ),
                was_digest: was_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[10], row: abs_row })?,
                now_digest: now_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[11], row: abs_row })?,
                root_idx: root_idx_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[12], row: abs_row })?,
                root_label: String::from_str_in(
                    root_label_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[13], row: abs_row })?,
                    alloc,
                ),
                depth: depth_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[14], row: abs_row })?,
                identical: identical_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[15], row: abs_row })?,
                cells_moved: cells_moved_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[16], row: abs_row })?,
                fanout_direct: fanout_direct_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[17], row: abs_row })?,
                fanout_total: fanout_total_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[18], row: abs_row })?,
                wasted_descendants: wasted_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[19], row: abs_row })?,
                start_ns: start_ns_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[20], row: abs_row })?,
                dur_ns: dur_ns_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[21], row: abs_row })?,
                subtree_dur_ns: subtree_dur_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[22], row: abs_row })?,
                worker_id: worker_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[23], row: abs_row })?,
                failed: failed_col.get(r).ok_or(CausalParquetError::NullValue { column: CAUSAL_COLUMN_NAMES[24], row: abs_row })?,
            });
        }

        row_offset += batch.num_rows();
    }

    Ok((meta, CausalGraph::from_rows(rows)))
}
