//! `blaze-data::Value` builders and compact `blaze-tab` / `blaze-json` renderers.
//!
//! Every command result converts into a structured `blaze_data::Value` shaped for automatic
//! sparse/homogeneous columnar table compression in `blaze-tab` (`[[col1 col2 ...]; [row1] ...]`).

use core::fmt;

use blaze_data::{Map, ToValue, Value};
use blaze_json::{BytesAs, KeyOrder as JsonKeyOrder, Style as JsonStyle, WriteOptions as JsonWriteOptions};
use blaze_own::{Alloc, String as DataString};
use blaze_tab::{KeyOrder as TabKeyOrder, Style as TabStyle, TableMode, WriteOptions as TabWriteOptions};

use crate::Text;
use crate::search::{
    AreaDoc, AreaExport, AreaNote, AreaReport, OutlineEntry, OutlineReport, SearchHit, SearchResult, SectionHit,
};
use crate::tree::{DomainSummary, IndexStats, KbSummary};

// Map owns allocator-carrying keys. Keep that conversion at the data boundary.
pub(crate) trait DataFields<'a> {
    fn field(&mut self, key: &str, value: Value<Alloc<'a>>, alloc: Alloc<'a>);
}

impl<'a> DataFields<'a> for Map<Alloc<'a>> {
    fn field(&mut self, key: &str, value: Value<Alloc<'a>>, alloc: Alloc<'a>) {
        self.insert(DataString::from_str_in(key, alloc), value);
    }
}

impl<'a> ToValue<Alloc<'a>> for Text<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        self.as_str().to_value(alloc)
    }
}

/// Output encoding requested by the caller.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OutputFormat {
    /// Compact LLM-first `blaze-tab` format (default).
    Tab,
    /// Standard RFC 8259 JSON via `blaze-json`.
    Json,
}

impl OutputFormat {
    pub fn from_label(s: &str) -> Option<Self> {
        match s {
            "tab" | "blaze-tab" => Some(OutputFormat::Tab),
            "json" => Some(OutputFormat::Json),
            _ => None,
        }
    }
}

/// Errors formatting a [`Value`] as `blaze-tab` or JSON.
pub enum FormatError<'a> {
    Tab(blaze_tab::WriteError<Alloc<'a>>),
    Json(blaze_json::WriteError<Alloc<'a>>),
}

impl fmt::Display for FormatError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FormatError::Tab(e) => write!(f, "blaze-tab format error: {e}"),
            FormatError::Json(e) => write!(f, "blaze-json format error: {e}"),
        }
    }
}

impl fmt::Debug for FormatError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FormatError({self})")
    }
}

impl core::error::Error for FormatError<'_> {}

/// Budget probes measure the encoded bytes directly without copying them into index text.
pub(crate) fn render_tab<'a>(
    value: &Value<Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Result<DataString<Alloc<'a>>, blaze_tab::WriteError<Alloc<'a>>> {
    let opts = TabWriteOptions {
        style: TabStyle::Pretty { indent: 2 },
        keys: TabKeyOrder::Insertion,
        tables: TableMode::Auto { min_coverage_pct: 50 },
        most_depth: blaze_tab::Limits::MOST_DEPTH,
    };
    blaze_tab::write_with(value, opts, alloc)
}

/// Renders any [`blaze_data::Value`] as compact tabular `blaze-tab` or pretty `blaze-json`.
pub fn render_value<'a>(
    value: &Value<Alloc<'a>>,
    format: OutputFormat,
    alloc: Alloc<'a>,
) -> Result<Text<'a>, FormatError<'a>> {
    let rendered = match format {
        OutputFormat::Tab => render_tab(value, alloc).map_err(FormatError::Tab),
        OutputFormat::Json => {
            let opts = JsonWriteOptions {
                style: JsonStyle::Pretty { indent: 2 },
                keys: JsonKeyOrder::Insertion,
                bytes: BytesAs::Refuse,
            };
            blaze_json::to_string_in(value, opts, alloc).map_err(FormatError::Json)
        }
    }?;
    Ok(with alloc = alloc { Text::from_str(rendered.as_str()) })
}

/// Converts a [`SearchResult`] into a tabular [`Value`] (`hits` + `sections` union-schema tables).
pub fn search_result_to_value<'a>(res: &SearchResult<'_>, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let mut root = Map::with_capacity_in(8, alloc);
    root.field("query", res.query.as_str().to_value(alloc), alloc);
    root.field("budget_tokens", res.budget_tokens.to_value(alloc), alloc);
    root.field("used_tokens", res.used_tokens.to_value(alloc), alloc);
    root.field("total_candidates", res.total_candidates.to_value(alloc), alloc);
    root.field("omitted", res.omitted.to_value(alloc), alloc);
    root.field("kb_stale_omitted", res.kb_stale_omitted.to_value(alloc), alloc);

    root.field("hits", res.hits.as_slice().to_value(alloc), alloc);

    if !res.sections.is_empty() {
        root.field("sections", res.sections.as_slice().to_value(alloc), alloc);
    }

    Value::Map(root)
}

/// Converts the Level-0 Domain Map into a tabular [`Value`].
pub fn domain_map_to_value<'a>(
    domains: &[DomainSummary<'_>],
    total_crates: usize,
    total_docs: usize,
    total_notes: usize,
    total_edges: usize,
    kb: KbSummary,
    alloc: Alloc<'a>,
) -> Value<Alloc<'a>> {
    let mut root = Map::with_capacity_in(7, alloc);
    root.field("reality_ptr", "agents/LIVE_REALITY.md".to_value(alloc), alloc);
    root.field("crates", total_crates.to_value(alloc), alloc);
    root.field("docs", total_docs.to_value(alloc), alloc);
    root.field("notes", total_notes.to_value(alloc), alloc);
    root.field("edges", total_edges.to_value(alloc), alloc);

    let mut kb_map = Map::with_capacity_in(4, alloc);
    kb_map.field("fresh", kb.fresh.to_value(alloc), alloc);
    kb_map.field("stale", kb.stale.to_value(alloc), alloc);
    kb_map.field("dead_ends", kb.dead_ends.to_value(alloc), alloc);
    kb_map.field("baselines", kb.baselines.to_value(alloc), alloc);
    root.field("kb", Value::Map(kb_map), alloc);

    root.field("domains", domains.to_value(alloc), alloc);
    Value::Map(root)
}

/// Converts a document [`OutlineReport`] into a tabular [`Value`].
pub fn outline_to_value<'a>(report: &OutlineReport<'_>, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let mut root = Map::with_capacity_in(7, alloc);
    root.field("path", report.path.as_str().to_value(alloc), alloc);
    root.field("status", report.status.as_str().to_value(alloc), alloc);
    if let Some(date) = &report.date {
        root.field("date", date.as_str().to_value(alloc), alloc);
    }
    root.field("title", report.title.as_str().to_value(alloc), alloc);
    root.field("summary", report.summary.as_str().to_value(alloc), alloc);
    root.field("lines", report.line_count.to_value(alloc), alloc);

    root.field("headings", report.headings.as_slice().to_value(alloc), alloc);
    Value::Map(root)
}

/// Converts an [`AreaReport`] into a tabular [`Value`].
pub fn area_to_value<'a>(report: &AreaReport<'_>, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let mut root = Map::with_capacity_in(11, alloc);
    root.field("target", report.target.as_str().to_value(alloc), alloc);
    root.field("domain", report.domain.as_str().to_value(alloc), alloc);

    if report.found_crate {
        if let Some(name) = &report.crate_name {
            root.field("crate", name.as_str().to_value(alloc), alloc);
        }
        if let Some(st) = &report.status {
            root.field("status", st.as_str().to_value(alloc), alloc);
        }
        if let Some(ptr) = &report.ptr {
            root.field("ptr", ptr.as_str().to_value(alloc), alloc);
        }
        if let Some(sum) = &report.summary {
            root.field("summary", sum.as_str().to_value(alloc), alloc);
        }
        root.field("deps", report.deps.as_slice().to_value(alloc), alloc);
        root.field("dependents", report.dependents.as_slice().to_value(alloc), alloc);

        root.field("exports", report.exports.as_slice().to_value(alloc), alloc);
    }

    root.field("design_docs", report.design_docs.as_slice().to_value(alloc), alloc);

    root.field("kb", report.kb.as_slice().to_value(alloc), alloc);
    root.field("kb_stale_omitted", report.kb_stale_omitted.to_value(alloc), alloc);

    Value::Map(root)
}

/// Converts [`IndexStats`] plus cache path/size/elapsed timing into a [`Value`].
pub fn index_stats_to_value<'a>(
    stats: IndexStats,
    cache_path: &str,
    cache_bytes: usize,
    elapsed_ms: f64,
    alloc: Alloc<'a>,
) -> Value<Alloc<'a>> {
    let mut root = Map::with_capacity_in(11, alloc);
    root.field("cache", cache_path.to_value(alloc), alloc);
    root.field("cache_bytes", cache_bytes.to_value(alloc), alloc);
    root.field("elapsed_ms", Value::Float(crate::math::round3(elapsed_ms)), alloc);
    root.field("domains", stats.total_domains.to_value(alloc), alloc);
    root.field("crates", stats.total_crates.to_value(alloc), alloc);
    root.field("docs", stats.total_docs.to_value(alloc), alloc);
    root.field("notes", stats.total_notes.to_value(alloc), alloc);
    root.field("edges", stats.total_edges.to_value(alloc), alloc);
    root.field("reused", stats.reused.to_value(alloc), alloc);
    root.field("reindexed", stats.reindexed.to_value(alloc), alloc);
    root.field("removed", stats.removed.to_value(alloc), alloc);
    Value::Map(root)
}

impl<'a> ToValue<Alloc<'a>> for SectionHit<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut row = Map::with_capacity_in(4, alloc);
        row.field("status", self.doc_status.as_str().to_value(alloc), alloc);
        row.field("score", Value::Float(self.score), alloc);
        row.field("heading", self.heading.as_str().to_value(alloc), alloc);
        row.field("ptr", self.ptr.as_str().to_value(alloc), alloc);
        Value::Map(row)
    }
}

impl<'a> ToValue<Alloc<'a>> for SearchHit<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut row = Map::with_capacity_in(9, alloc);
        row.field("rank", self.rank.to_value(alloc), alloc);
        row.field("kind", self.kind.as_str().to_value(alloc), alloc);
        row.field("status", self.status.as_str().to_value(alloc), alloc);
        row.field("score", Value::Float(self.score), alloc);
        row.field("match", self.match_source.as_str().to_value(alloc), alloc);
        row.field("id", self.id.as_str().to_value(alloc), alloc);
        row.field("ptr", self.ptr.as_str().to_value(alloc), alloc);
        row.field("summary", self.summary.as_str().to_value(alloc), alloc);
        if let Some(via) = &self.via {
            row.field("via", via.as_str().to_value(alloc), alloc);
        }
        Value::Map(row)
    }
}

impl<'a> ToValue<Alloc<'a>> for AreaNote<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut row = Map::with_capacity_in(5, alloc);
        row.field("kind", self.kind.as_str().to_value(alloc), alloc);
        row.field("id", self.note_id.as_str().to_value(alloc), alloc);
        row.field("state", self.state.as_str().to_value(alloc), alloc);
        row.field("ptr", self.ptr.as_str().to_value(alloc), alloc);
        row.field("summary", self.summary.as_str().to_value(alloc), alloc);
        Value::Map(row)
    }
}

impl<'a> ToValue<Alloc<'a>> for DomainSummary<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut row = Map::with_capacity_in(10, alloc);
        row.field("domain", self.domain.as_str().to_value(alloc), alloc);
        row.field("crates", self.crate_count.to_value(alloc), alloc);
        row.field("live", self.live_crates.to_value(alloc), alloc);
        row.field("parked", self.parked_crates.to_value(alloc), alloc);
        row.field("exp", self.experimental_crates.to_value(alloc), alloc);
        row.field("docs", self.doc_count.to_value(alloc), alloc);
        row.field("notes", self.note_count.to_value(alloc), alloc);
        row.field("kb_fresh", self.kb_fresh.to_value(alloc), alloc);
        row.field("key_crates", self.key_crates.as_slice().to_value(alloc), alloc);
        row.field("key_docs", self.key_docs.as_slice().to_value(alloc), alloc);
        Value::Map(row)
    }
}

impl<'a> ToValue<Alloc<'a>> for OutlineEntry<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut row = Map::with_capacity_in(4, alloc);
        row.field("level", self.level.to_value(alloc), alloc);
        row.field("heading", self.heading.as_str().to_value(alloc), alloc);
        row.field("ptr", self.ptr.as_str().to_value(alloc), alloc);
        row.field("lines", self.lines.to_value(alloc), alloc);
        Value::Map(row)
    }
}

impl<'a> ToValue<Alloc<'a>> for AreaExport<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut row = Map::with_capacity_in(4, alloc);
        row.field("kind", self.kind.as_str().to_value(alloc), alloc);
        row.field("name", self.name.as_str().to_value(alloc), alloc);
        row.field("signature", self.signature.as_str().to_value(alloc), alloc);
        row.field("ptr", self.ptr.as_str().to_value(alloc), alloc);
        Value::Map(row)
    }
}

impl<'a> ToValue<Alloc<'a>> for AreaDoc<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut row = Map::with_capacity_in(5, alloc);
        row.field("status", self.status.as_str().to_value(alloc), alloc);
        row.field("rel", self.relation.as_str().to_value(alloc), alloc);
        row.field("title", self.title.as_str().to_value(alloc), alloc);
        row.field("ptr", self.ptr.as_str().to_value(alloc), alloc);
        Value::Map(row)
    }
}
