//! `blaze-causal`: canonical home for causal rebuild provenance ("why it rebuilt"),
//! `O(E)` causal-forest attribution, DuckDB-queryable Parquet persistence (via `blaze-parquet`),
//! and LLM-first `blaze-tab` queries.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero third-party
//! dependencies, explicit allocators (`blaze_own::Alloc` / `core::alloc::Allocator`).
//!
//! - [`model`]: canonical schema types ([`CauseKind`], [`StageKind`], [`TaskInput`], [`CausalRow`],
//!   [`StageCutoffStats`], [`RootAttribution`], [`OverbroadCell`], [`CausalHop`], [`CausalMeta`]).
//! - [`graph`]: bounded `O(E)` causal-forest attribution ([`attribute_causal_forest`]) with
//!   iterative cycle/invalid-parent breaking, topological bottom-up accumulation, and queries
//!   ([`CausalGraph::top_roots`], [`CausalGraph::stage_cutoffs`], [`CausalGraph::overbroad_cells`],
//!   [`CausalGraph::shortest_path_to`], [`CausalGraph::impact_cone`]).
//! - [`parquet`]: denormalized zero-join Parquet serialization ([`write_causal_parquet`],
//!   [`read_causal_parquet`]) using `blaze-parquet` with `Compression::HOT`.
//! - [`tab`]: LLM-first compact `blaze-tab` formatters ([`render_top_roots_tab`],
//!   [`render_wasted_tab`], [`render_path_tab`], [`render_summary_tab`]).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod graph;
pub mod model;
pub mod parquet;
pub mod tab;

#[cfg(test)]
mod tests;

pub use graph::{CausalGraph, CausalPlant, attribute_causal_forest, attribute_causal_forest_planted};
pub use model::{
    CAUSAL_SCHEMA, CausalHop, CausalMeta, CausalRow, CauseKind, OverbroadCell, RootAttribution, StageCutoffStats,
    StageKind, TaskInput,
};
pub use parquet::{
    CAUSAL_COLUMN_NAMES, CausalParquetError, read_causal_parquet, write_causal_parquet,
    write_causal_parquet_with_options,
};
pub use tab::{
    DEFAULT_SUMMARY_TOP, path_to_value, render_path_tab, render_summary_tab, render_summary_tab_with_limit,
    render_top_roots_tab, render_wasted_tab, summary_to_value, top_roots_to_value, wasted_to_value,
};
