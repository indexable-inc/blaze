//! Typed relational pipeline AST, parser, evaluator, and orthogonal `.blzrepl` session persistence.
//!
//! Enables LLM-first & human-friendly typed relational workflows directly in `blaze repl`,
//! `blaze eval --session <name>`, and `blaze_eval` MCP:
//!
//! ```text
//! crates
//!   .rdeps("blaze-flow")
//!   .where(|c| !c.is_proc_macro)
//!   .build(.{ emit: Precompiled, profile: Release })
//!   .test(.{ filter: "dst" })
//! ```
//!
//! Full Datalog expressive power via `fixpoint(seed, |s| step)`, `reachable_from(seed, edge)`,
//! `.sccs()`, `.cycles()`, `.edges()`, and relational `Table` operations (`.where`, `.sort_by`,
//! `.take`, `.distinct`, `.project`, `.join`), all dispatching `.check`/`.build`/`.test` in **ONE
//! batched parallel invocation** (never N serial calls) and rendering compact `blaze-tab` on
//! non-TTY/MCP or clean aligned human tables on interactive TTY!
//!
//! Orthogonal persistence (`.blzrepl` v1, Rule 51 `outputs-are-records`):
//! - Persists pure values (`CrateSet`, `Table`, `Record`/`BuildSpec`, `Scalar`), interpreted
//!   REPL closures (`Ast { params, body_src, captures, using_caps }`), and relocatable compiled
//!   closures (`Compiled { code_id, env_bytes, base_offset, using_caps }`).
//! - Explicitly types ephemeral runtime handles (`EphemeralHandle`) as non-persistent so they
//!   never corrupt the `.blzrepl` file.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_api::{
    BuildSpec, CfgMatrixMode, CheckSpec, EmitMode, LinkMode, LtoMode, Profile, TestSpec,
};
use blaze_data::{Cursor, Int, Map, ShapeError, Value};
use blaze_json::{
    Limits as JsonLimits, WriteOptions as JsonWriteOptions, read_in, to_string_in,
};
use blaze_own::cap::{BTreeMap, BTreeSet, CompactString, CompactVec};
use blaze_own::{Alloc, DropWith, String as DataString, Vec as DataVec, replace_linear};

use crate::{MAX_PREALLOC, ReplEdition};
use crate::pipeline_data::{
    CellValue, CrateSet, OutputFormat, TableValue, WorkspaceCatalog, canonical_f64, cmp_i64_f64, edges_table,
    fixpoint_crates, glob_match, push_f64, push_i64, push_tab_text, reachable_from_edge,
    tarjan_sccs_table,
};
use crate::runs::{
    AbPairObs, AbRequest, DEFAULT_AB_SEED, KpiLedger, MAX_AB_PAIRS, RunTelemetry,
    analyze_ab_table, detect_changepoints_table, parse_kpis_table, parse_run_last_table,
    parse_run_spans_table, rank_bottlenecks_table,
};
use crate::syntax::{Tok, TokKind, TokenIter};

/// Magic header for versioned `.blzrepl` persistent session snapshots.
pub const SNAPSHOT_MAGIC: &str = "BLZREPL1";
/// Current `.blzrepl` schema version.
pub const SNAPSHOT_VERSION: u32 = 1;

// ---------------------------------------------------------------------------
// Sans-IO Host Seam (capabilities injected at command edge, never ambient)
// ---------------------------------------------------------------------------

/// Result of one batched parallel action (`.check()`, `.build(...)`, or `.test(...)`).
#[blaze::linear]
pub struct ActionExecution {
    pub ok: bool,
    pub exit_code: i32,
    pub summary: CompactString,
    pub wall_ms: u64,
}

impl ActionExecution {
    pub fn ok_in(
        summary: &str,
        wall_ms: u64,
    ) -> Self using alloc: Alloc<'_> {
        Self {
            ok: true,
            exit_code: 0,
            summary: CompactString::from_str(summary),
            wall_ms,
        }
    }

    pub fn err_in(
        exit_code: i32,
        summary: &str,
        wall_ms: u64,
    ) -> Self using alloc: Alloc<'_> {
        Self {
            ok: false,
            exit_code,
            summary: CompactString::from_str(summary),
            wall_ms,
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.summary.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ActionExecution {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Grouping mode for `store.usage(.{ by: ... })` and `blaze store --by ...`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StoreUsageBy {
    /// Top-level `$BLAZE_HOME` buckets (`store`, `bin`, `cache`, `repl`, ...) with `store/`
    /// expanded internally by semantic record kind (`CodeRecord`, `AIR`, `ZIR`, `Checked`, ...)
    /// and reclaimable bytes.
    #[default]
    Hybrid,
    /// Aggregate storage usage by semantic record kind across store segments and home buckets.
    Kind,
    /// Raw filesystem directory/file hierarchy under `$BLAZE_HOME`.
    Path,
    /// Group store, source, and PGO usage by crate or shelf bucket.
    Crate,
}

impl StoreUsageBy {
    /// Canonical lowercase CLI/wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Hybrid => "hybrid",
            Self::Kind => "kind",
            Self::Path => "path",
            Self::Crate => "crate",
        }
    }

    /// Strict parser accepting canonical lowercase or PascalCase variant names.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "hybrid" | "Hybrid" => Some(Self::Hybrid),
            "kind" | "Kind" => Some(Self::Kind),
            "path" | "Path" => Some(Self::Path),
            "crate" | "Crate" => Some(Self::Crate),
            _ => None,
        }
    }
}

/// Typed options for `store.usage(...)` in `blaze repl` / `blaze eval` / `blaze mcp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StoreUsageQuery {
    /// Maximum tree expansion depth (default: 2).
    pub depth: usize,
    /// Maximum visible rows before folding small entries into `(other)` (default: 24).
    pub top: usize,
    /// Grouping mode (default: [`StoreUsageBy::Hybrid`]).
    pub by: StoreUsageBy,
}

impl Default for StoreUsageQuery {
    fn default() -> Self {
        Self { depth: 2, top: 24, by: StoreUsageBy::Hybrid }
    }
}

/// Sans-IO execution host invoked by pipeline `.changed(...)`, `.check(...)`, `.build(...)`,
/// `.test(...)`, and `store.usage(...)`.
pub trait PipelineHost {
    /// Resolve changed workspace-relative file paths (or crate names) since `git_ref` (`None` =
    /// dirty working tree).
    fn changed_files(
        &mut self,
        git_ref: Option<&str>,
    ) -> Result<CompactVec<CompactString>, CompactString> using alloc: Alloc<'_>;

    /// Execute ONE parallel batched `check` covering `spec.packages`.
    fn execute_check(
        &mut self,
        spec: &CheckSpec<Alloc<'_>>,
    ) -> ActionExecution using alloc: Alloc<'_>;

    /// Execute ONE parallel batched `build` covering `spec.packages`.
    fn execute_build(
        &mut self,
        spec: &BuildSpec<Alloc<'_>>,
    ) -> ActionExecution using alloc: Alloc<'_>;

    /// Execute ONE parallel batched `test` covering `spec.packages`.
    fn execute_test(
        &mut self,
        spec: &TestSpec<Alloc<'_>>,
    ) -> ActionExecution using alloc: Alloc<'_>;

    /// Inspect `$BLAZE_HOME` and store disk usage read-only, returning a typed [`TableValue`]
    /// (`path`, `kind`, `bytes`, `human`, `pct`, `records`, `reclaimable_bytes`), optionally
    /// carrying a pre-rendered `dust`-style TTY view when `format == OutputFormat::Tty`.
    fn store_usage(
        &mut self,
        query: &StoreUsageQuery,
        format: OutputFormat,
    ) -> Result<TableValue, CompactString> using alloc: Alloc<'_>;

    /// Load `.blaze/profile.txt`, `.blaze/start.txt`, and logical core count for `runs.last()`
    /// and `runs.spans()`.
    fn load_run_telemetry(
        &mut self,
    ) -> Result<RunTelemetry, CompactString> using alloc: Alloc<'_>;

    /// Load layered `tools/orc/kpis.tab` + `~/.blaze/orc/kpis.tab` for `runs.kpis(...)`.
    fn load_kpi_ledger(
        &mut self,
    ) -> Result<KpiLedger, CompactString> using alloc: Alloc<'_>;

    /// Execute randomized interleaved A/B pairs (`A, B, B, A, ...`) for `runs.ab(...)`, returning
    /// raw paired timing observations for pure sans-IO Bayes Factor `BF10` analysis.
    fn run_ab(
        &mut self,
        req: &AbRequest,
    ) -> Result<CompactVec<AbPairObs>, CompactString> using alloc: Alloc<'_>;
}

// ---------------------------------------------------------------------------
// First-class Pipeline Values & Orthogonal Closure Persistence
// ---------------------------------------------------------------------------

/// One key-value field in a structural record literal (`.{ emit: Precompiled, profile: Release }`).
#[blaze::linear]
pub struct RecordField {
    pub key: CompactString,
    pub value: PipelineValue,
}

impl RecordField {
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        self.clone_at(0)
    }

    fn clone_at(&self, depth: usize) -> Self using alloc: Alloc<'_> {
        Self { key: CompactString::from_str(self.key.as_str()), value: self.value.clone_at(depth) }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.key.free();
        self.value.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for RecordField {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Captured pure value saved alongside a persisted closure.
#[blaze::linear]
pub struct CapturedBinding {
    pub name: CompactString,
    pub value: PipelineValue,
}

impl CapturedBinding {
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        self.clone_at(0)
    }

    fn clone_at(&self, depth: usize) -> Self using alloc: Alloc<'_> {
        Self { name: CompactString::from_str(self.name.as_str()), value: self.value.clone_at(depth) }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.value.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for CapturedBinding {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Relocatable compiled closure image persisted in `.blzrepl` (`CodeId` + base-relative
/// `env_bytes` + `using` capability descriptors kept strictly separate from ephemeral OS handles).
#[blaze::linear]
pub struct CompiledClosureRef {
    /// Content-addressed 32-byte `CodeId` of the compiled closure body in the Blaze store.
    pub code_id: [u8; 32],
    /// Relocatable captured environment bytes (base-relative offsets, zero raw host pointers).
    pub env_bytes: CompactVec<u8>,
    /// Base-relative entry offset within the `CodeId` slice.
    pub base_offset: u64,
    /// Declared `using` capability descriptors (e.g. `"fs:ro"`, `"clock"`) re-bound on resume.
    pub using_caps: CompactVec<CompactString>,
}

impl CompiledClosureRef {
    pub fn new_in(
        code_id: [u8; 32],
        env_bytes: &[u8],
        base_offset: u64,
        using_caps: &[&str],
    ) -> Self using alloc: Alloc<'_> {
        let bytes = CompactVec::from_slice(env_bytes);
        let mut caps = CompactVec::with_capacity(using_caps.len().min(MAX_PREALLOC));
        for &c in using_caps {
            caps.push(CompactString::from_str(c));
        }
        Self { code_id, env_bytes: bytes, base_offset, using_caps: caps }
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        let env_bytes = self.env_bytes.clone_in();
        let mut using_caps = CompactVec::with_capacity(self.using_caps.len().min(MAX_PREALLOC));
        for c in self.using_caps.iter() {
            using_caps.push(CompactString::from_str(c.as_str()));
        }
        Self { code_id: self.code_id, env_bytes, base_offset: self.base_offset, using_caps }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.env_bytes.free();
        self.using_caps.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for CompiledClosureRef {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Persistable closure value: interpreted AST lambda (with captured pure values + `using_caps`)
/// and/or relocatable compiled closure `(CodeId, env_bytes, base_offset, using_caps)`.
#[blaze::linear]
pub struct PersistedClosure {
    pub params: CompactVec<CompactString>,
    pub body_src: CompactString,
    pub captures: CompactVec<CapturedBinding>,
    pub using_caps: CompactVec<CompactString>,
    pub compiled: Option<CompiledClosureRef>,
}

impl PersistedClosure {
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        self.clone_at(0)
    }

    fn clone_at(&self, depth: usize) -> Self using alloc: Alloc<'_> {
        let mut params = CompactVec::with_capacity(self.params.len().min(MAX_PREALLOC));
        for p in self.params.iter() {
            params.push(CompactString::from_str(p.as_str()));
        }
        let mut captures = CompactVec::with_capacity(self.captures.len().min(MAX_PREALLOC));
        for c in self.captures.iter() {
            captures.push(c.clone_at(depth + 1));
        }
        let mut using_caps = CompactVec::with_capacity(self.using_caps.len().min(MAX_PREALLOC));
        for u in self.using_caps.iter() {
            using_caps.push(CompactString::from_str(u.as_str()));
        }
        Self {
            params,
            body_src: CompactString::from_str(self.body_src.as_str()),
            captures,
            using_caps,
            compiled: self.compiled.as_ref().map(|c| c.clone_in()),
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.params.drop_with_alloc_elems(alloc);
        self.body_src.free();
        self.captures.drop_with_alloc_elems(alloc);
        self.using_caps.drop_with_alloc_elems(alloc);
        self.compiled.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for PersistedClosure {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// First-class value inside `PipelineEnv` (zero stored allocator).
#[blaze::linear]
pub enum PipelineValue {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Text(CompactString),
    List(CompactVec<PipelineValue>),
    /// Structural record `.{ k: v, ... }` or typed `BuildSpec`/`TestSpec`/`CheckSpec` map.
    Record {
        type_tag: Option<CompactString>,
        fields: CompactVec<RecordField>,
    },
    /// Selected workspace crate set in deterministic topological order.
    CrateSet(CrateSet),
    /// Structured columnar table (`blaze-tab` / aligned TTY).
    Table(TableValue),
    /// Persistable closure (AST + optional relocatable `CompiledClosureRef`).
    Closure(PersistedClosure),
    /// Explicitly non-persistent live OS/runtime handle (e.g. in-flight build job, socket, fd).
    /// Skipped cleanly when writing `.blzrepl` so ephemeral handles NEVER corrupt persistence.
    EphemeralHandle {
        kind: CompactString,
        label: CompactString,
    },
}

impl PipelineValue {
    /// Whether this value can be orthogonally persisted into `.blzrepl`.
    pub fn is_persistent(&self) -> bool {
        self.persistent_at(0)
    }

    fn persistent_at(&self, depth: usize) -> bool {
        if depth >= MAX_PIPELINE_DEPTH {
            return false;
        }
        match self {
            Self::EphemeralHandle { .. } => false,
            Self::List(items) => items.iter().all(|item| item.persistent_at(depth + 1)),
            Self::Record { fields, .. } => fields.iter().all(|f| f.value.persistent_at(depth + 1)),
            Self::Closure(cl) => cl.captures.iter().all(|c| c.value.persistent_at(depth + 1)),
            // JSON has no non-finite numbers. Skip the whole binding and count it
            // in SnapshotSaveStats instead of restoring a fabricated zero.
            Self::Float(n) => n.is_finite(),
            Self::Table(table) => table.rows.iter().all(|row| {
                row.iter().all(|cell| !matches!(cell, CellValue::Float(n) if !n.is_finite()))
            }),
            Self::Null
            | Self::Bool(_)
            | Self::Int(_)
            | Self::Text(_)
            | Self::CrateSet(_) => true,
        }
    }

    pub fn type_name(&self) -> &'static str {
        match self {
            Self::Null => "Null",
            Self::Bool(_) => "Bool",
            Self::Int(_) => "Int",
            Self::Float(_) => "Float",
            Self::Text(_) => "Text",
            Self::List(_) => "List",
            Self::Record { .. } => "Record",
            Self::CrateSet(_) => "CrateSet",
            Self::Table(_) => "Table",
            Self::Closure(_) => "Closure",
            Self::EphemeralHandle { .. } => "EphemeralHandle",
        }
    }

    /// Host-built values beyond the evaluator's depth limit get a non-persistable marker.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        self.clone_at(0)
    }

    fn clone_at(&self, depth: usize) -> Self using alloc: Alloc<'_> {
        if depth >= MAX_PIPELINE_DEPTH {
            return Self::EphemeralHandle {
                kind: CompactString::from_str("limit"),
                label: CompactString::from_str("pipeline value depth exceeded"),
            };
        }
        match self {
            Self::Null => Self::Null,
            Self::Bool(b) => Self::Bool(*b),
            Self::Int(n) => Self::Int(*n),
            Self::Float(n) => Self::Float(*n),
            Self::Text(s) => Self::Text(CompactString::from_str(s.as_str())),
            Self::List(items) => {
                let mut out = CompactVec::with_capacity(items.len().min(MAX_PREALLOC));
                for item in items.iter() {
                    out.push(item.clone_at(depth + 1));
                }
                Self::List(out)
            }
            Self::Record { type_tag, fields } => {
                let mut out = CompactVec::with_capacity(fields.len().min(MAX_PREALLOC));
                for f in fields.iter() {
                    out.push(f.clone_at(depth + 1));
                }
                Self::Record {
                    type_tag: type_tag.as_ref().map(|t| CompactString::from_str(t.as_str())),
                    fields: out,
                }
            }
            Self::CrateSet(cs) => Self::CrateSet(cs.clone_in()),
            Self::Table(tb) => Self::Table(tb.clone_in()),
            Self::Closure(cl) => Self::Closure(cl.clone_at(depth)),
            Self::EphemeralHandle { kind, label } => Self::EphemeralHandle {
                kind: CompactString::from_str(kind.as_str()),
                label: CompactString::from_str(label.as_str()),
            },
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        // A host can supply an arbitrarily deep tree, even on a rejected binding.
        // Retain at most one unfinished container per level.
        let mut parents = CompactVec::new();
        let mut current = Some(self);
        while let Some(value) = current {
            match value {
                Self::Null | Self::Bool(_) | Self::Int(_) | Self::Float(_) => {}
                Self::Text(s) => s.free(),
                Self::List(mut items) => {
                    if let Some(child) = items.pop() {
                        parents.push(Self::List(items));
                        current = Some(child);
                        continue;
                    }
                    items.free();
                }
                Self::Record { type_tag, mut fields } => {
                    if let Some(field) = fields.pop() {
                        field.key.free();
                        parents.push(Self::Record { type_tag, fields });
                        current = Some(field.value);
                        continue;
                    }
                    type_tag.drop_with(alloc);
                    fields.free();
                }
                Self::CrateSet(cs) => cs.free(),
                Self::Table(tb) => tb.free(),
                Self::Closure(mut cl) => {
                    if let Some(cap) = cl.captures.pop() {
                        cap.name.free();
                        parents.push(Self::Closure(cl));
                        current = Some(cap.value);
                        continue;
                    }
                    cl.free();
                }
                Self::EphemeralHandle { kind, label } => {
                    kind.free();
                    label.free();
                }
            }
            current = parents.pop();
        }
        parents.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for PipelineValue {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// One named binding inside [`PipelineEnv`].
#[blaze::linear]
pub struct PipelineBinding {
    pub name: CompactString,
    pub value: PipelineValue,
}

impl PipelineBinding {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.value.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for PipelineBinding {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

const MAX_PIPELINE_BINDINGS: usize = 1024;
// Leave room for the snapshot envelope, including a full-width turn and fingerprint.
const MAX_PIPELINE_BYTES: usize = crate::MAX_SESSION_FRAME_BYTES - 256;
const MAX_PIPELINE_DEPTH: usize = 24;

fn charge_bytes(remaining: &mut usize, bytes: usize) -> bool {
    if bytes > *remaining {
        return false;
    }
    *remaining -= bytes;
    true
}

// Account for JSON escaping before a persistent binding can make the session
// too large to reload. Ordinary UTF-8 occupies exactly its original byte length.
pub(crate) fn charge_text(s: &str, remaining: &mut usize) -> bool {
    if !charge_bytes(remaining, s.len()) {
        return false;
    }
    for b in s.bytes() {
        let extra = match b {
            b'"' | b'\\' | b'\n' | b'\r' | b'\t' | 8 | 12 => 1,
            0..=31 => 5,
            _ => 0,
        };
        if !charge_bytes(remaining, extra) {
            return false;
        }
    }
    true
}

fn charge_strings(items: &[CompactString], remaining: &mut usize) -> bool {
    items.iter().all(|s| {
        charge_bytes(remaining, core::mem::size_of::<CompactString>())
            && charge_text(s.as_str(), remaining)
    })
}

fn valid_binding_name(name: &str) -> bool {
    !name.is_empty() && !name.chars().any(char::is_control)
}

// Count owned payloads, including captures and tables, before retaining a new binding.
// The depth bound also applies across turns, where shallow syntax can wrap an old value.
fn charge_value(
    value: &PipelineValue,
    depth: usize,
    remaining: &mut usize,
    catalog: &WorkspaceCatalog,
) -> bool using alloc: Alloc<'_> {
    if depth >= MAX_PIPELINE_DEPTH || !charge_bytes(remaining, core::mem::size_of::<PipelineValue>().max(96)) {
        return false;
    }
    match value {
        PipelineValue::Null | PipelineValue::Bool(_) | PipelineValue::Int(_) | PipelineValue::Float(_) => true,
        PipelineValue::Text(s) => charge_text(s.as_str(), remaining),
        PipelineValue::List(items) => items.iter().all(|v| charge_value(v, depth + 1, remaining, catalog)),
        PipelineValue::Record { type_tag, fields } => {
            let mut keys = BTreeSet::new();
            let valid = type_tag.as_ref().map_or(true, |tag| charge_text(tag.as_str(), remaining))
                && fields.iter().all(|f| {
                    charge_bytes(remaining, 24) && charge_text(f.key.as_str(), remaining)
                        && keys.insert(f.key.as_str())
                        && charge_value(&f.value, depth + 1, remaining, catalog)
                });
            keys.free();
            valid
        }
        PipelineValue::CrateSet(cs) => cs.indices().iter().all(|&idx| {
            catalog.get(idx).is_some_and(|krate| {
                charge_bytes(remaining, 8) && charge_text(krate.name.as_str(), remaining)
            })
        }),
        PipelineValue::Table(tb) => {
            // TAB and JSON materialize each column name once per row map.
            let keys = tb.columns.iter().fold(0usize, |n, col| n.saturating_add(col.len()));
            let mut names = BTreeSet::new();
            let valid = charge_bytes(remaining, keys.saturating_mul(tb.rows.len()))
                && charge_strings(tb.columns.as_slice(), remaining)
                && tb.columns.iter().all(|col| names.insert(col.as_str()))
                && charge_strings(tb.plan_steps.as_slice(), remaining)
                && tb.tty_view.as_ref().map_or(true, |s| charge_text(s.as_str(), remaining))
                && tb.rows.iter().all(|row| {
                    row.len() == tb.columns.len()
                        && charge_bytes(remaining, core::mem::size_of::<CompactVec<CellValue>>())
                        && charge_bytes(remaining, row.len().saturating_mul(core::mem::size_of::<CellValue>().max(32)))
                        && row.iter().all(|cell| match cell {
                            CellValue::Null | CellValue::Bool(_) | CellValue::Int(_) | CellValue::Float(_) => true,
                            CellValue::Text(s) => charge_text(s.as_str(), remaining),
                            CellValue::List(items) => charge_strings(items.as_slice(), remaining),
                        })
                });
            names.free();
            valid
        }
        PipelineValue::Closure(cl) => {
            charge_text(cl.body_src.as_str(), remaining)
                && crate::validate_session_code(cl.body_src.as_str()).is_ok()
                && charge_strings(cl.params.as_slice(), remaining)
                && cl.params.iter().all(|p| valid_binding_name(p.as_str()))
                && charge_strings(cl.using_caps.as_slice(), remaining)
                && cl.using_caps.iter().all(|u| valid_binding_name(u.as_str()))
                && cl.compiled.as_ref().map_or(true, |c| {
                    charge_bytes(remaining, 192) && charge_bytes(remaining, c.env_bytes.len().saturating_mul(2))
                        && charge_strings(c.using_caps.as_slice(), remaining)
                        && c.using_caps.iter().all(|u| valid_binding_name(u.as_str()))
                })
                && cl.captures.iter().all(|cap| {
                    charge_bytes(remaining, 24) && charge_text(cap.name.as_str(), remaining)
                        && valid_binding_name(cap.name.as_str())
                        && charge_value(&cap.value, depth + 1, remaining, catalog)
                })
        }
        PipelineValue::EphemeralHandle { kind, label } => {
            charge_bytes(remaining, kind.len()) && charge_bytes(remaining, label.len())
        }
    }
}

fn charge_binding(
    name: &str,
    value: &PipelineValue,
    remaining: &mut usize,
    catalog: &WorkspaceCatalog,
) -> bool using alloc: Alloc<'_> {
    charge_bytes(remaining, 24)
        && charge_text(name, remaining)
        && valid_binding_name(name)
        && charge_value(value, 0, remaining, catalog)
}

/// Stateful cross-turn bindings for relational REPL pipelines (zero stored allocator).
#[blaze::linear]
pub struct PipelineEnv {
    bindings: CompactVec<PipelineBinding>,
}

impl PipelineEnv {
    fn fits_binding(&self, name: &str, value: &PipelineValue, catalog: &WorkspaceCatalog) -> bool using alloc: Alloc<'_> {
        let mut remaining = MAX_PIPELINE_BYTES;
        charge_binding(name, value, &mut remaining, catalog) && self.bindings.iter().all(|b| {
            b.name.as_str() == name || charge_binding(b.name.as_str(), &b.value, &mut remaining, catalog)
        })
    }

    pub const fn new() -> Self {
        Self { bindings: CompactVec::new() }
    }

    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    pub fn bindings(&self) -> &[PipelineBinding] {
        self.bindings.as_slice()
    }

    pub fn get(&self, name: &str) -> Option<&PipelineValue> {
        self.bindings
            .iter()
            .find(|b| b.name.as_str() == name)
            .map(|b| &b.value)
    }

    pub fn set(
        &mut self,
        name: &str,
        value: PipelineValue,
    ) using alloc: Alloc<'_> {
        if let Some(slot) = self.bindings.as_mut_slice().iter_mut().find(|b| b.name.as_str() == name) {
            let entry = PipelineBinding { name: CompactString::from_str(name), value };
            let old = replace_linear(slot, entry);
            old.free();
        } else {
            self.bindings.push(
                PipelineBinding { name: CompactString::from_str(name), value },
            );
        }
    }

    pub fn clear(&mut self) using alloc: Alloc<'_> {
        while let Some(b) = self.bindings.pop() {
            b.free();
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.bindings.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for PipelineEnv {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Typed pipeline error (zero stored allocator).
#[blaze::linear]
pub struct PipelineError {
    pub message: CompactString,
}

impl PipelineError {
    pub fn new_in(msg: &str) -> Self using alloc: Alloc<'_> {
        Self { message: CompactString::from_str(msg) }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.message.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for PipelineError {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

impl fmt::Display for PipelineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message.as_str())
    }
}

impl fmt::Debug for PipelineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PipelineError").field(&self.message.as_str()).finish()
    }
}

/// Outcome of evaluating one pipeline turn.
#[blaze::linear]
pub struct PipelineOutcome {
    pub ok: bool,
    pub rendered: CompactString,
    pub actions_dispatched: u32,
    pub bound_name: Option<CompactString>,
}

impl PipelineOutcome {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.rendered.free();
        self.bound_name.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for PipelineOutcome {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

impl fmt::Debug for PipelineOutcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PipelineOutcome")
            .field("ok", &self.ok)
            .field("rendered", &self.rendered.as_str())
            .field("actions_dispatched", &self.actions_dispatched)
            .field("bound_name", &self.bound_name.as_ref().map(|s| s.as_str()))
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Pipeline detection
// ---------------------------------------------------------------------------

/// Return `true` when `raw` should be evaluated by the typed relational pipeline engine rather
/// than compiled as a standalone Rust JIT cell.
pub fn is_pipeline_snippet(
    raw: &str,
    env: &PipelineEnv,
) -> bool using alloc: Alloc<'_> {
    // Detection runs before staging limits. Inspect only the prefix and keep
    // malformed nested `let` chains off both the stack and the heap.
    let mut toks = TokenIter::new(raw);
    let mut rhs = false;
    while let Some(first) = toks.next() {
        if rhs && first.kind == TokKind::Punct {
            return first.text == "|" || (first.text == "." && toks.next().is_some_and(|t| t.text == "{"));
        }
        if first.kind != TokKind::Ident {
            return false;
        }
        if first.text != "let" {
            return matches!(first.text, "crates" | "edges" | "fixpoint" | "reachable_from")
                || (rhs && matches!(first.text, "BuildSpec" | "TestSpec" | "CheckSpec"))
                || (matches!(first.text, "store" | "runs")
                    && toks.next().is_some_and(|t| t.kind == TokKind::Punct && t.text == "."))
                || env.get(first.text).is_some();
        }
        if !toks.any(|t| t.kind == TokKind::Punct && t.text == "=") {
            return false;
        }
        rhs = true;
    }
    false
}

fn pipeline_tokens<'s>(
    src: &'s str,
) -> Result<CompactVec<Tok<'s>>, PipelineError> using alloc: Alloc<'_> {
    const MAX_TOKENS: usize = 65_536;
    // Closure bodies are captured as source and evaluated later. Reject incomplete
    // input before it can replace a binding or dispatch an earlier action.
    let mut toks = CompactVec::new();
    let mut open = CompactVec::new();
    for tok in TokenIter::new(src) {
        if toks.len() == MAX_TOKENS {
            open.free();
            toks.free();
            return Err(PipelineError::new_in("pipeline token limit exceeded"));
        }
        match tok.kind {
            TokKind::OpenDelim => open.push(tok.text),
            TokKind::CloseDelim => {
                if !matches!(
                    (open.pop(), tok.text),
                    (Some("("), ")") | (Some("["), "]") | (Some("{"), "}")
                ) {
                    open.free();
                    toks.free();
                    return Err(PipelineError::new_in("mismatched pipeline delimiter"));
                }
            }
            TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
        }
        toks.push(tok);
    }
    let complete = open.is_empty();
    open.free();
    if !complete {
        toks.free();
        return Err(PipelineError::new_in("unclosed pipeline delimiter"));
    }
    Ok(toks)
}

// ---------------------------------------------------------------------------
// Token-based recursive-descent pipeline parser & evaluator
// ---------------------------------------------------------------------------

struct Parser<'s, 't> {
    src: &'s str,
    toks: &'t [Tok<'s>],
    pos: usize,
}

impl<'s, 't> Parser<'s, 't> {
    const fn new(src: &'s str, toks: &'t [Tok<'s>]) -> Self {
        Self { src, toks, pos: 0 }
    }

    fn peek(&self) -> Option<Tok<'s>> {
        self.toks.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<Tok<'s>> {
        self.toks.get(self.pos + offset).copied()
    }

    fn bump(&mut self) -> Option<Tok<'s>> {
        let t = self.toks.get(self.pos).copied()?;
        self.pos += 1;
        Some(t)
    }

    fn eat_punct(&mut self, p: &str) -> bool {
        if self.peek().is_some_and(|t| (t.kind == TokKind::Punct || t.kind == TokKind::OpenDelim || t.kind == TokKind::CloseDelim) && t.text == p) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_delim(
        &mut self,
        d: &str,
    ) -> Result<(), PipelineError> using alloc: Alloc<'_> {
        if self.eat_punct(d) {
            Ok(())
        } else {
            let mut msg = CompactString::from_str("expected `");
            msg.push_str(d);
            msg.push('`');
            if let Some(got) = self.peek() {
                msg.push_str(", found `");
                msg.push_str(got.text);
                msg.push('`');
            }
            Err(PipelineError { message: msg })
        }
    }
}

/// Evaluate one typed relational pipeline turn (`let x = ...;` or pipeline expression),
/// dispatching any `.check()` / `.build(...)` / `.test(...)` actions in ONE batched parallel
/// invocation per step and rendering in `format` (`Tab` for non-TTY/MCP, `Tty` for TTY).
pub fn eval_pipeline<H: PipelineHost>(
    raw: &str,
    catalog: &WorkspaceCatalog,
    env: &mut PipelineEnv,
    host: &mut H,
    format: OutputFormat,
) -> Result<PipelineOutcome, PipelineError> using alloc: Alloc<'_> {
    if raw.len() > crate::MAX_SESSION_FRAME_BYTES {
        return Err(PipelineError::new_in("pipeline source size limit exceeded"));
    }
    let trimmed = raw.trim().trim_end_matches(';').trim();
    let toks = pipeline_tokens(trimmed)?;
    if toks.is_empty() {
        toks.free();
        return Ok(PipelineOutcome {
            ok: true,
            rendered: CompactString::new(),
            actions_dispatched: 0,
            bound_name: None,
        });
    }

    let mut parser = Parser::new(trimmed, toks.as_slice());

    // Optional `let [mut] <ident> = <expr>` binding.
    let bind_name: Option<&str> = if parser.peek().is_some_and(|t| t.kind == TokKind::Ident && t.text == "let") {
        let _ = parser.bump();
        if parser.peek().is_some_and(|t| t.kind == TokKind::Ident && t.text == "mut") {
            let _ = parser.bump();
        }
        let Some(id) = parser.bump().filter(|t| t.kind == TokKind::Ident) else {
            toks.free();
            return Err(PipelineError::new_in("expected identifier after `let`"));
        };
        if !parser.eat_punct("=") {
            toks.free();
            return Err(PipelineError::new_in("expected `=` in `let` binding"));
        }
        Some(id.text)
    } else {
        None
    };

    if let Some(name) = bind_name {
        if env.len() >= MAX_PIPELINE_BINDINGS && env.get(name).is_none() {
            toks.free();
            return Err(PipelineError::new_in("pipeline binding count limit exceeded"));
        }
    }
    let mut action_log: CompactVec<ActionLogRow> = CompactVec::new();
    let mut all_actions_ok = true;
    let mut actions_dispatched: u32 = 0;

    let mut ctx = EvalCtx {
        catalog,
        env,
        host,
        format,
        locals: CompactVec::new(),
        action_log: &mut action_log,
        all_actions_ok: &mut all_actions_ok,
        actions_dispatched: &mut actions_dispatched,
        in_pure_callback: false,
        short_circuit_skip: false,
        depth: 0,
        remaining: 64 * 1024 * 1024,
    };

    let val_res = eval_expr(&mut parser, &mut ctx);
    ctx.locals.drop_with_alloc_elems(alloc);

    let trailing = parser.peek();
    let bind_owned = bind_name.filter(|_| all_actions_ok).map(|s| CompactString::from_str(s));
    toks.free();

    let val = match val_res {
        Ok(v) => v,
        Err(err) => {
            bind_owned.drop_with(alloc);
            action_log.drop_with_alloc_elems(alloc);
            return Err(err);
        }
    };

    if let Some(extra) = trailing {
        let mut msg = CompactString::from_str("unexpected trailing token `");
        msg.push_str(extra.text);
        msg.push('`');
        val.free();
        bind_owned.drop_with(alloc);
        action_log.drop_with_alloc_elems(alloc);
        return Err(PipelineError { message: msg });
    }

    if let Some(name) = bind_name.filter(|_| all_actions_ok) {
        if !env.fits_binding(name, &val, catalog) {
            val.free();
            bind_owned.drop_with(alloc);
            action_log.drop_with_alloc_elems(alloc);
            return Err(PipelineError::new_in("pipeline binding size or depth limit exceeded"));
        }
    }

    let rendered = if !action_log.is_empty() {
        let tbl = build_action_report_table(action_log.as_slice());
        let out = tbl.render_in(format);
        tbl.free();
        out
    } else {
        render_pipeline_value(&val, catalog, format)
    };
    action_log.drop_with_alloc_elems(alloc);

    if let Some(ref bname) = bind_owned {
        env.set(bname.as_str(), val);
    } else {
        val.free();
    }

    Ok(PipelineOutcome {
        ok: all_actions_ok,
        rendered,
        actions_dispatched,
        bound_name: bind_owned,
    })
}

#[blaze::linear]
struct ActionLogRow {
    action: CompactString,
    status: CompactString,
    crates_count: i64,
    mode: CompactString,
    wall_ms: u64,
    summary: CompactString,
    exit_code: Option<i32>,
}

impl ActionLogRow {
    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.action.free();
        self.status.free();
        self.mode.free();
        self.summary.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ActionLogRow {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

fn build_action_report_table(
    log: &[ActionLogRow],
) -> TableValue using alloc: Alloc<'_> {
    let cols = ["action", "status", "crates", "mode", "wall_ms", "summary", "exit_code"];
    let mut columns = CompactVec::with_capacity(cols.len().min(MAX_PREALLOC));
    for c in cols {
        columns.push(CompactString::from_str(c));
    }
    let mut rows = CompactVec::with_capacity(log.len().min(MAX_PREALLOC));
    for entry in log {
        let mut row = CompactVec::with_capacity(cols.len().min(MAX_PREALLOC));
        row.push(CellValue::Text(CompactString::from_str(entry.action.as_str())));
        row.push(CellValue::Text(CompactString::from_str(entry.status.as_str())));
        row.push(CellValue::Int(entry.crates_count));
        row.push(CellValue::Text(CompactString::from_str(entry.mode.as_str())));
        row.push(CellValue::Int(i64::try_from(entry.wall_ms).unwrap_or(i64::MAX)));
        row.push(CellValue::Text(CompactString::from_str(entry.summary.as_str())));
        row.push(match entry.exit_code {
            Some(code) => CellValue::Int(i64::from(code)),
            None => CellValue::Null,
        });
        rows.push(row);
    }
    TableValue::new(columns, rows)
}

// Text at the document root may itself be an explicitly rendered .to_json(),
// .to_tab() or .explain() result. Inside a container it must be a single Tab token.
fn render_tab_member(
    value: &PipelineValue,
    catalog: &WorkspaceCatalog,
    depth: usize,
) -> CompactString using alloc: Alloc<'_> {
    if depth >= MAX_PIPELINE_DEPTH {
        return CompactString::from_str("\"pipeline value depth exceeded\"");
    }
    if let PipelineValue::Text(s) = value {
        let mut text = CompactString::new();
        push_tab_text(&mut text, s.as_str());
        return text;
    }
    // A type prefix is display syntax. A nested record occupies one Tab map.
    if let PipelineValue::Record { fields, .. } = value {
        return render_record(None, fields.as_slice(), catalog, depth);
    }
    render_at(value, catalog, OutputFormat::Tab, depth)
}

fn render_record(
    type_tag: Option<&CompactString>,
    fields: &[RecordField],
    catalog: &WorkspaceCatalog,
    depth: usize,
) -> CompactString using alloc: Alloc<'_> {
    let mut out = CompactString::new();
    if let Some(tag) = type_tag {
        out.push_str(tag.as_str());
        out.push(' ');
    }
    out.push('{');
    for (i, f) in fields.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        push_tab_text(&mut out, f.key.as_str());
        out.push_str(": ");
        let vs = render_tab_member(&f.value, catalog, depth + 1);
        out.push_str(vs.as_str());
        vs.free();
    }
    out.push('}');
    out
}

/// Render any [`PipelineValue`] into compact `blaze-tab` (non-TTY/MCP) or aligned TTY table.
pub fn render_pipeline_value(
    val: &PipelineValue,
    catalog: &WorkspaceCatalog,
    format: OutputFormat,
) -> CompactString using alloc: Alloc<'_> {
    render_at(val, catalog, format, 0)
}

fn render_at(
    val: &PipelineValue,
    catalog: &WorkspaceCatalog,
    format: OutputFormat,
    depth: usize,
) -> CompactString using alloc: Alloc<'_> {
    match val {
        PipelineValue::Null => CompactString::from_str("null"),
        PipelineValue::Bool(true) => CompactString::from_str("true"),
        PipelineValue::Bool(false) => CompactString::from_str("false"),
        PipelineValue::Int(n) => {
            let mut s = CompactString::new();
            push_i64(&mut s, *n);
            s
        }
        PipelineValue::Float(n) if format == OutputFormat::Tab => {
            let float: Value<Alloc<'_>> = Value::Float(*n);
            match blaze_tab::write(&float, alloc) {
                Ok(encoded) => CompactString::from_str(encoded.as_str()),
                Err(_) => CompactString::from_str("\"failed to encode Tab float\""),
            }
        }
        PipelineValue::Float(n) => {
            let mut s = CompactString::new();
            push_f64(&mut s, *n);
            s
        }
        PipelineValue::Text(s) => CompactString::from_str(s.as_str()),
        PipelineValue::CrateSet(cs) => {
            let tbl = cs.to_table(catalog);
            let out = tbl.render_in(format);
            tbl.free();
            out
        }
        PipelineValue::Table(tb) => tb.render_in(format),
        PipelineValue::List(items) => {
            let mut out = CompactString::from_str("[");
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                let s = render_tab_member(item, catalog, depth + 1);
                out.push_str(s.as_str());
                s.free();
            }
            out.push(']');
            out
        }
        PipelineValue::Record { type_tag, fields } => {
            render_record(type_tag.as_ref(), fields.as_slice(), catalog, depth)
        }
        PipelineValue::Closure(cl) => {
            let mut out = CompactString::from_str("|");
            for (i, p) in cl.params.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(p.as_str());
            }
            out.push_str("| ");
            out.push_str(cl.body_src.as_str());
            out
        }
        PipelineValue::EphemeralHandle { kind, label } => {
            let mut out = CompactString::from_str("<ephemeral ");
            out.push_str(kind.as_str());
            out.push(':');
            out.push_str(label.as_str());
            out.push('>');
            out
        }
    }
}

#[cfg(test)]
#[test]
fn typed_records_are_single_tab_maps_inside_records_and_lists() {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::Erased;

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = WorkspaceCatalog::empty();
        let mut fields = CompactVec::new();
        fields.push(RecordField {
            key: CompactString::from_str("profile"),
            value: PipelineValue::Text(CompactString::from_str("Release")),
        });
        let spec = PipelineValue::Record {
            type_tag: Some(CompactString::from_str("BuildSpec")),
            fields,
        };
        let root = render_pipeline_value(&spec, &catalog, OutputFormat::Tab);
        assert_eq!(root.as_str(), "BuildSpec {profile: Release}");
        root.free();

        let mut items = CompactVec::new();
        items.push(spec.clone_in());
        let mut fields = CompactVec::new();
        fields.push(RecordField { key: CompactString::from_str("spec"), value: spec });
        fields.push(RecordField {
            key: CompactString::from_str("specs"),
            value: PipelineValue::List(items),
        });
        let record = PipelineValue::Record { type_tag: None, fields };
        let text = render_pipeline_value(&record, &catalog, OutputFormat::Tab);
        let parsed = blaze_tab::read(text.as_str().as_bytes(), blaze_tab::Limits::SHIPPED, alloc)
            .expect("nested records must form valid Tab");
        let specs = parsed.get("specs").unwrap().as_list().unwrap();
        assert_eq!(specs.len(), 1);
        for value in [parsed.get("spec").unwrap(), &specs[0]] {
            assert_eq!(value.get("profile").unwrap().as_str(), Some("Release"));
        }
        text.free();
        record.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[blaze::linear]
enum LocalValue {
    Pipeline(PipelineValue),
    CrateIdx(usize),
    TableRow {
        columns: CompactVec<CompactString>,
        cells: CompactVec<CellValue>,
    },
}

impl LocalValue {
    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::Pipeline(v) => v.free(),
            Self::CrateIdx(_) => {}
            Self::TableRow { columns, cells } => {
                columns.drop_with_alloc_elems(alloc);
                cells.drop_with_alloc_elems(alloc);
            }
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for LocalValue {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

#[blaze::linear]
struct LocalBinding {
    name: CompactString,
    value: LocalValue,
}

impl LocalBinding {
    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.value.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for LocalBinding {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

struct EvalCtx<'a, H: PipelineHost> {
    catalog: &'a WorkspaceCatalog,
    env: &'a PipelineEnv,
    host: &'a mut H,
    format: OutputFormat,
    locals: CompactVec<LocalBinding>,
    action_log: &'a mut CompactVec<ActionLogRow>,
    all_actions_ok: &'a mut bool,
    actions_dispatched: &'a mut u32,
    in_pure_callback: bool,
    short_circuit_skip: bool,
    depth: usize,
    remaining: usize,
}

impl<H: PipelineHost> EvalCtx<'_, H> {
    fn lookup_local(&self, name: &str) -> Option<&LocalValue> {
        self.locals
            .iter()
            .rev()
            .find(|b| b.name.as_str() == name)
            .map(|b| &b.value)
    }

    fn push_local(
        &mut self,
        name: &str,
        value: LocalValue,
    ) using alloc: Alloc<'_> {
        self.locals.push(
            LocalBinding { name: CompactString::from_str(name), value },
        );
    }

    // Captures are immutable across every invocation of one predicate or step.
    fn push_captures(&mut self, cl: &PersistedClosure) -> usize using alloc: Alloc<'_> {
        let base = self.locals.len();
        for cap in cl.captures.iter() {
            self.push_local(cap.name.as_str(), LocalValue::Pipeline(cap.value.clone_in()));
        }
        base
    }

    fn pop_locals(&mut self, target_len: usize) using alloc: Alloc<'_> {
        while self.locals.len() > target_len {
            if let Some(b) = self.locals.pop() {
                b.free();
            }
        }
    }
}

// Precedence ladder: `||` -> `&&` -> equality/comparison -> unary `!` -> postfix (`.`/`(...)`).
fn eval_expr<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    // Callbacks re-enter through this same context, even for a fresh parser.
    if ctx.depth >= MAX_PIPELINE_DEPTH {
        return Err(PipelineError::new_in("pipeline expression depth limit exceeded"));
    }
    ctx.depth += 1;
    let result = eval_or(p, ctx);
    ctx.depth -= 1;
    let value = result?;
    // Charge each child before its parent can retain it in a list, record or argument list.
    if !charge_value(&value, 0, &mut ctx.remaining, ctx.catalog) {
        value.free();
        return Err(PipelineError::new_in("invalid pipeline value or evaluation size or depth limit exceeded"));
    }
    Ok(value)
}

fn eval_or<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let mut lhs = eval_and(p, ctx)?;
    while p.eat_punct("||") {
        let lb = match as_bool(&lhs) {
            Ok(b) => b,
            Err(e) => {
                lhs.free();
                return Err(e);
            }
        };
        let prev_skip = ctx.short_circuit_skip;
        if lb {
            ctx.short_circuit_skip = true;
        }
        let rhs_res = eval_and(p, ctx);
        ctx.short_circuit_skip = prev_skip;
        let rhs = match rhs_res {
            Ok(v) => v,
            Err(e) => {
                lhs.free();
                return Err(e);
            }
        };
        if lb {
            lhs.free();
            rhs.free();
            lhs = PipelineValue::Bool(true);
            continue;
        }
        let rb = match as_bool(&rhs) {
            Ok(b) => b,
            Err(e) => {
                lhs.free();
                rhs.free();
                return Err(e);
            }
        };
        lhs.free();
        rhs.free();
        lhs = PipelineValue::Bool(rb);
    }
    Ok(lhs)
}

fn eval_and<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let mut lhs = eval_cmp(p, ctx)?;
    while p.eat_punct("&&") {
        let lb = match as_bool(&lhs) {
            Ok(b) => b,
            Err(e) => {
                lhs.free();
                return Err(e);
            }
        };
        let prev_skip = ctx.short_circuit_skip;
        if !lb {
            ctx.short_circuit_skip = true;
        }
        let rhs_res = eval_cmp(p, ctx);
        ctx.short_circuit_skip = prev_skip;
        let rhs = match rhs_res {
            Ok(v) => v,
            Err(e) => {
                lhs.free();
                return Err(e);
            }
        };
        if !lb {
            lhs.free();
            rhs.free();
            lhs = PipelineValue::Bool(false);
            continue;
        }
        let rb = match as_bool(&rhs) {
            Ok(b) => b,
            Err(e) => {
                lhs.free();
                rhs.free();
                return Err(e);
            }
        };
        lhs.free();
        rhs.free();
        lhs = PipelineValue::Bool(rb);
    }
    Ok(lhs)
}

fn eval_cmp<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let lhs = eval_unary(p, ctx)?;
    let op = match p.peek() {
        Some(t) if t.kind == TokKind::Punct && matches!(t.text, "==" | "!=" | "<" | "<=" | ">" | ">=") => {
            let _ = p.bump();
            t.text
        }
        Some(_) | None => return Ok(lhs),
    };
    let rhs = match eval_unary(p, ctx) {
        Ok(v) => v,
        Err(e) => {
            lhs.free();
            return Err(e);
        }
    };
    let res = compare_pipeline_values(&lhs, &rhs, op);
    lhs.free();
    rhs.free();
    res.map(PipelineValue::Bool)
}

fn eval_unary<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let start = p.pos;
    while p.eat_punct("!") || p.eat_punct("-") {}
    let ops = p.toks.get(start..p.pos)
        .ok_or_else(|| PipelineError::new_in("invalid unary operator range"))?;
    // The magnitude of i64::MIN is the one decimal integer that only fits
    // when paired with its innermost minus. Outer negations remain checked.
    let min_literal = ops.last().is_some_and(|op| op.text == "-")
        && p.peek().is_some_and(|tok| {
            tok.kind == TokKind::Literal
                && tok.text.bytes().filter(|&b| b != b'_').skip_while(|&b| b == b'0')
                    .eq("9223372036854775808".bytes())
        });
    let mut value = if min_literal {
        let _ = p.bump();
        PipelineValue::Int(i64::MIN)
    } else {
        eval_postfix(p, ctx)?
    };
    for op in ops.iter().rev().skip(usize::from(min_literal)) {
        let result = if op.text == "!" {
            as_bool(&value).map(|b| PipelineValue::Bool(!b))
        } else {
            match &value {
                PipelineValue::Int(n) => n.checked_neg().map(PipelineValue::Int)
                    .ok_or_else(|| PipelineError::new_in("integer negation overflows i64")),
                PipelineValue::Float(f) => Ok(PipelineValue::Float(-*f)),
                PipelineValue::Null | PipelineValue::Bool(_) | PipelineValue::Text(_)
                | PipelineValue::List(_) | PipelineValue::Record { .. } | PipelineValue::CrateSet(_)
                | PipelineValue::Table(_) | PipelineValue::Closure(_) | PipelineValue::EphemeralHandle { .. }
                    => Err(PipelineError::new_in("unary `-` requires Int or Float")),
            }
        };
        value.free();
        value = result?;
    }
    Ok(value)
}

fn eval_postfix<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    // Special case: field/method access directly on a local CrateIdx or TableRow (`c.is_proc_macro`,
    // `c.name.starts_with("blaze-")`, `a.depends_on(b)`).
    if let Some(tok) = p.peek().filter(|t| {
        t.kind == TokKind::Ident
            && p.peek_at(1).is_some_and(|n| n.kind == TokKind::Punct && n.text == ".")
    }) {
        if let Some(local) = ctx.lookup_local(tok.text) {
            match local {
                LocalValue::CrateIdx(idx) => {
                    let crate_idx = *idx;
                    let _ = p.bump(); // ident
                    let _ = p.bump(); // '.'
                    let Some(member) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                        return Err(PipelineError::new_in("expected field or method name after `.`"));
                    };
                    let mut val = if p.peek().is_some_and(|t| t.text == "(") {
                        eval_crate_method(crate_idx, member.text, p, ctx)?
                    } else {
                        eval_crate_field(crate_idx, member.text, ctx.catalog)?
                    };
                    while p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") {
                        val = eval_dot_step(val, p, ctx)?;
                    }
                    return Ok(val);
                }
                LocalValue::TableRow { .. } => {
                    let _ = p.bump(); // ident
                    let _ = p.bump(); // '.'
                    let Some(member) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                        return Err(PipelineError::new_in("expected column name after `.`"));
                    };
                    let mut val = eval_row_field(tok.text, member.text, ctx)?;
                    while p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") {
                        val = eval_dot_step(val, p, ctx)?;
                    }
                    return Ok(val);
                }
                LocalValue::Pipeline(_) => {}
            }
        }
    }

    let mut val = eval_primary(p, ctx)?;
    while p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") {
        val = eval_dot_step(val, p, ctx)?;
    }
    Ok(val)
}

fn eval_primary<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let Some(tok) = p.peek() else {
        return Err(PipelineError::new_in("unexpected end of pipeline expression"));
    };

    // Parenthesized expression.
    if tok.kind == TokKind::OpenDelim && tok.text == "(" {
        let _ = p.bump();
        let inner = eval_expr(p, ctx)?;
        if let Err(e) = p.expect_delim(")") {
            inner.free();
            return Err(e);
        }
        return Ok(inner);
    }

    // Anonymous structural record literal `.{ key: val, ... }`.
    if tok.kind == TokKind::Punct && tok.text == "." && p.peek_at(1).is_some_and(|t| t.text == "{") {
        let _ = p.bump();
        return parse_record_body(None, p, ctx);
    }

    // Leading-dot enum variant shorthand (`.Kind`, `.Path`, `.Hybrid`, `.Crate`, `.Precompiled`,
    // `.Standalone`, `.Standalone(.{ link: .Full, lto: .Full })`, `.Thin`, `.Full`, `.Release`, ...).
    if tok.kind == TokKind::Punct
        && tok.text == "."
        && p.peek_at(1).is_some_and(|t| t.kind == TokKind::Ident)
    {
        let _ = p.bump();
        let variant = p.bump().ok_or_else(|| PipelineError::new_in("expected enum variant"))?;
        if matches!(
            variant.text,
            "Jit"
                | "Precompiled"
                | "Bundle"
                | "Standalone"
                | "Dev"
                | "Release"
                | "Full"
                | "Incremental"
                | "Thin"
                | "Default"
                | "AllCfgs"
        ) {
            return eval_enum_variant(None, variant.text, p, ctx);
        }
        return Ok(PipelineValue::Text(CompactString::from_str(variant.text)));
    }

    // List literal `[a, b, ...]`.
    if tok.kind == TokKind::OpenDelim && tok.text == "[" {
        let _ = p.bump();
        let mut items = CompactVec::new();
        while !p.peek().is_some_and(|t| t.text == "]") {
            let item = match eval_expr(p, ctx) {
                Ok(v) => v,
                Err(e) => {
                    items.drop_with_alloc_elems(alloc);
                    return Err(e);
                }
            };
            items.push(item);
            if !p.eat_punct(",") {
                break;
            }
        }
        if let Err(e) = p.expect_delim("]") {
            items.drop_with_alloc_elems(alloc);
            return Err(e);
        }
        return Ok(PipelineValue::List(items));
    }

    // Closure literal `|c| expr` or `|a, b| expr`.
    if tok.kind == TokKind::Punct && tok.text == "|" {
        return parse_closure_literal(p, ctx);
    }

    // Literals.
    if tok.kind == TokKind::Literal {
        let _ = p.bump();
        if tok.text.starts_with('"') {
            return unescape_str_literal(tok.text).map(PipelineValue::Text);
        }
        let clean = tok.text;
        if clean.contains('.') || clean.contains('e') || clean.contains('E') {
            if let Some(f) = parse_f64_literal(clean) {
                return Ok(PipelineValue::Float(f));
            }
            let mut msg = CompactString::from_str("unsupported float literal `");
            msg.push_str(tok.text);
            msg.push('`');
            return Err(PipelineError { message: msg });
        }
        let mut val: i64 = 0;
        let mut has_digit = false;
        let mut ok = !clean.is_empty();
        let mut overflow = false;
        for b in clean.bytes() {
            if b == b'_' {
                continue;
            }
            if b.is_ascii_digit() {
                has_digit = true;
                match val.checked_mul(10).and_then(|v| v.checked_add(i64::from(b - b'0'))) {
                    Some(next) => val = next,
                    None => {
                        overflow = true;
                        ok = false;
                        break;
                    }
                }
            } else {
                ok = false;
                break;
            }
        }
        if ok && has_digit {
            return Ok(PipelineValue::Int(val));
        }
        let mut msg = CompactString::from_str(
            if overflow { "integer literal overflows i64: `" } else { "unsupported literal `" },
        );
        msg.push_str(tok.text);
        msg.push('`');
        return Err(PipelineError { message: msg });
    }

    // Identifiers, enum paths, top-level Datalog combinators, typed record constructors.
    if tok.kind == TokKind::Ident {
        let _ = p.bump();
        match tok.text {
            "true" => return Ok(PipelineValue::Bool(true)),
            "false" => return Ok(PipelineValue::Bool(false)),
            "null" | "None" => return Ok(PipelineValue::Null),
            "crates" => return Ok(PipelineValue::CrateSet(CrateSet::all(ctx.catalog))),
            "store" if p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") => {
                let _ = p.bump(); // '.'
                let Some(method) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                    return Err(PipelineError::new_in(
                        "expected method name after `store.` (known: `store.usage(...)`)",
                    ));
                };
                if method.text == "usage" {
                    return eval_store_usage_call(p, ctx);
                }
                let mut msg = CompactString::from_str("unknown `store` method `.");
                msg.push_str(method.text);
                msg.push_str(
                    "` (known: `store.usage()`, `store.usage(.{ depth: 2, by: .Kind, top: 24 })`)",
                );
                return Err(PipelineError { message: msg });
            }
            "runs" if p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") => {
                let _ = p.bump(); // '.'
                let Some(method) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                    return Err(PipelineError::new_in(
                        "expected method name after `runs.` (known: `runs.last()`, `runs.spans()`, `runs.kpis(...)`, `runs.ab(...)`)",
                    ));
                };
                return eval_runs_method_call(method.text, p, ctx);
            }
            "edges" => {
                let all = CrateSet::all(ctx.catalog);
                let tbl = edges_table(ctx.catalog, &all);
                all.free();
                return Ok(PipelineValue::Table(tbl));
            }
            "fixpoint" if p.peek().is_some_and(|t| t.text == "(") => {
                return eval_fixpoint_call(None, p, ctx);
            }
            "reachable_from" if p.peek().is_some_and(|t| t.text == "(") => {
                return eval_reachable_from_call(None, p, ctx);
            }
            // Typed struct constructors `BuildSpec { ... }`, `TestSpec { ... }`, `CheckSpec { ... }`.
            "BuildSpec" | "TestSpec" | "CheckSpec" if p.peek().is_some_and(|t| t.text == "{") => {
                return parse_record_body(Some(tok.text), p, ctx);
            }
            // Enum path qualification (`EmitMode::Precompiled`, `Profile::Release`, `LinkMode::Full`, `LtoMode::Thin`, `CfgMatrixMode::AllCfgs`, `StoreUsageBy::Kind`).
            "EmitMode" | "Profile" | "LinkMode" | "LtoMode" | "CfgMatrixMode" | "StoreUsageBy"
                if p.eat_punct("::") =>
            {
                let Some(variant) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                    return Err(PipelineError::new_in("expected enum variant after `::`"));
                };
                if tok.text == "StoreUsageBy" {
                    if let Some(by) = StoreUsageBy::parse(variant.text) {
                        return Ok(PipelineValue::Text(CompactString::from_str(
                            by.as_str(),
                        )));
                    }
                    return Err(PipelineError::new_in(
                        "unknown `StoreUsageBy` variant (valid: `Hybrid`, `Kind`, `Path`, `Crate`)",
                    ));
                }
                return eval_enum_variant(Some(tok.text), variant.text, p, ctx);
            }
            // Unqualified canonical enum variants.
            "Jit" | "Precompiled" | "Bundle" | "Standalone" | "Dev" | "Release" | "Full"
            | "Incremental" | "Thin" | "Default" | "AllCfgs" => {
                return eval_enum_variant(None, tok.text, p, ctx);
            }
            "Hybrid" | "Kind" | "Path" | "Crate" => {
                return Ok(PipelineValue::Text(CompactString::from_str(tok.text)));
            }
            other => {
                let mut remaining = ctx.remaining;
                if let Some(local) = ctx.lookup_local(other) {
                    match local {
                        LocalValue::Pipeline(v) => {
                            if !charge_value(v, 0, &mut remaining, ctx.catalog) {
                                return Err(PipelineError::new_in("pipeline local copy limit exceeded"));
                            }
                            let copy = v.clone_in();
                            ctx.remaining = remaining;
                            return Ok(copy);
                        }
                        LocalValue::CrateIdx(idx) => {
                            let name = ctx
                                .catalog
                                .get(*idx)
                                .map_or("", |c| c.name.as_str());
                            return Ok(PipelineValue::Text(CompactString::from_str(name)));
                        }
                        LocalValue::TableRow { .. } => {
                            return Err(PipelineError::new_in(
                                "table row variable must be accessed via `.column`",
                            ));
                        }
                    }
                }
                if let Some(v) = ctx.env.get(other) {
                    if !charge_value(v, 0, &mut ctx.remaining, ctx.catalog) {
                        return Err(PipelineError::new_in("pipeline binding copy limit exceeded"));
                    }
                    return Ok(v.clone_in());
                }
                let mut msg = CompactString::from_str("unknown identifier `");
                msg.push_str(other);
                msg.push_str(
                    "` (expected `crates`, `edges`, `fixpoint`, `reachable_from`, a bound variable, or an EmitMode/Profile/LinkMode variant)",
                );
                return Err(PipelineError { message: msg });
            }
        }
    }

    let mut msg = CompactString::from_str("unexpected token `");
    msg.push_str(tok.text);
    msg.push('`');
    Err(PipelineError { message: msg })
}

fn eval_enum_variant<H: PipelineHost>(
    qualifier: Option<&str>,
    variant: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    if let Some(q) = qualifier {
        let valid = match q {
            "EmitMode" => matches!(variant, "Jit" | "Precompiled" | "Bundle" | "Standalone"),
            "Profile" => matches!(variant, "Dev" | "Release"),
            "LinkMode" => matches!(variant, "Full" | "Incremental"),
            "LtoMode" => matches!(variant, "Thin" | "Full"),
            "CfgMatrixMode" => matches!(variant, "Default" | "AllCfgs"),
            _ => false,
        };
        if !valid {
            let mut msg = CompactString::from_str("invalid enum variant `");
            msg.push_str(q);
            msg.push_str("::");
            msg.push_str(variant);
            msg.push('`');
            return Err(PipelineError { message: msg });
        }
    }
    match variant {
        "Jit" => Ok(PipelineValue::Text(CompactString::from_str("jit"))),
        "Precompiled" => Ok(PipelineValue::Text(CompactString::from_str("precompiled"))),
        "Bundle" => Ok(PipelineValue::Text(CompactString::from_str("bundle"))),
        "Dev" => Ok(PipelineValue::Text(CompactString::from_str("dev"))),
        "Release" => Ok(PipelineValue::Text(CompactString::from_str("release"))),
        "Full" => Ok(PipelineValue::Text(CompactString::from_str("full"))),
        "Incremental" => Ok(PipelineValue::Text(CompactString::from_str("incremental"))),
        "Thin" => Ok(PipelineValue::Text(CompactString::from_str("thin"))),
        "Default" => Ok(PipelineValue::Text(CompactString::from_str("default"))),
        "AllCfgs" => Ok(PipelineValue::Text(CompactString::from_str("all_cfgs"))),
        "Standalone" => {
            if p.peek().is_some_and(|t| t.text == "{") {
                let rec = parse_record_body(Some("Standalone"), p, ctx)?;
                Ok(rec)
            } else if p.eat_punct("(") {
                let arg_val = eval_expr(p, ctx)?;
                if let Err(e) = p.expect_delim(")") {
                    arg_val.free();
                    return Err(e);
                }
                match arg_val {
                    PipelineValue::Record { type_tag: None, fields } => Ok(PipelineValue::Record {
                        type_tag: Some(CompactString::from_str("Standalone")),
                        fields,
                    }),
                    other @ (PipelineValue::Null | PipelineValue::Bool(_) | PipelineValue::Int(_)
                    | PipelineValue::Float(_) | PipelineValue::Text(_) | PipelineValue::List(_)
                    | PipelineValue::Record { type_tag: Some(_), .. } | PipelineValue::CrateSet(_)
                    | PipelineValue::Table(_) | PipelineValue::Closure(_)
                    | PipelineValue::EphemeralHandle { .. }) => {
                        let mut fields = CompactVec::with_capacity(1);
                        fields.push(
                            RecordField {
                                key: CompactString::from_str("link"),
                                value: other,
                            },
                        );
                        Ok(PipelineValue::Record {
                            type_tag: Some(CompactString::from_str("Standalone")),
                            fields,
                        })
                    }
                }
            } else {
                Ok(PipelineValue::Text(CompactString::from_str("standalone")))
            }
        }
        other => {
            let mut msg = CompactString::from_str("unknown enum variant `");
            msg.push_str(other);
            msg.push_str(
                "` (valid EmitMode: Jit, Precompiled, Bundle, Standalone; Profile: Dev, Release; LinkMode: Full, Incremental; LtoMode: Thin, Full; CfgMatrixMode: Default, AllCfgs)",
            );
            Err(PipelineError { message: msg })
        }
    }
}

fn parse_record_body<H: PipelineHost>(
    type_tag: Option<&str>,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    p.expect_delim("{")?;
    let mut fields: CompactVec<RecordField> = CompactVec::new();
    let mut keys = BTreeSet::new();
    while !p.peek().is_some_and(|t| t.text == "}") {
        let Some(key_tok) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
            keys.free();
            fields.drop_with_alloc_elems(alloc);
            return Err(PipelineError::new_in("expected field name in record literal"));
        };
        if !p.eat_punct(":") {
            keys.free();
            fields.drop_with_alloc_elems(alloc);
            return Err(PipelineError::new_in("expected `:` after record field name"));
        }
        if !keys.insert(key_tok.text) {
            let mut msg = CompactString::from_str("duplicate record field `");
            msg.push_str(key_tok.text);
            msg.push('`');
            keys.free();
            fields.drop_with_alloc_elems(alloc);
            return Err(PipelineError { message: msg });
        }
        let val = match eval_expr(p, ctx) {
            Ok(v) => v,
            Err(e) => {
                keys.free();
                fields.drop_with_alloc_elems(alloc);
                return Err(e);
            }
        };
        fields.push(
            RecordField {
                key: CompactString::from_str(key_tok.text),
                value: val,
            },
        );
        if !p.eat_punct(",") {
            break;
        }
    }
    keys.free();
    if let Err(e) = p.expect_delim("}") {
        fields.drop_with_alloc_elems(alloc);
        return Err(e);
    }
    Ok(PipelineValue::Record {
        type_tag: type_tag.map(|t| CompactString::from_str(t)),
        fields,
    })
}

fn parse_closure_literal<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    p.expect_delim("|")?;
    let mut params = CompactVec::new();
    while !p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == "|") {
        let Some(id) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
            params.drop_with_alloc_elems(alloc);
            return Err(PipelineError::new_in("expected parameter name in closure"));
        };
        params.push(CompactString::from_str(id.text));
        if !p.eat_punct(",") {
            break;
        }
    }
    if let Err(e) = p.expect_delim("|") {
        params.drop_with_alloc_elems(alloc);
        return Err(e);
    }
    // Capture the raw slice of the closure body up to the matching `,` or closing delimiter at depth 0.
    let Some(first_tok) = p.peek() else {
        params.drop_with_alloc_elems(alloc);
        return Err(PipelineError::new_in("expected closure body after `|...|`"));
    };
    let start_tok = p.pos;
    let start_byte = first_tok.start;
    let mut end_byte = start_byte;
    let mut depth = 0usize;
    while let Some(tok) = p.peek() {
        match tok.kind {
            TokKind::OpenDelim => {
                depth += 1;
                end_byte = tok.start + tok.text.len();
                let _ = p.bump();
            }
            TokKind::CloseDelim => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
                end_byte = tok.start + tok.text.len();
                let _ = p.bump();
            }
            TokKind::Punct if depth == 0 && matches!(tok.text, "," | ";") => {
                break;
            }
            TokKind::Ident | TokKind::Literal | TokKind::Punct => {
                end_byte = tok.start + tok.text.len();
                let _ = p.bump();
            }
        }
    }
    let body_slice = p.src.get(start_byte..end_byte).unwrap_or("").trim();
    if body_slice.is_empty() {
        params.drop_with_alloc_elems(alloc);
        return Err(PipelineError::new_in("expected closure body after `|...|`"));
    }
    // Capture by value even for non-persistent bindings. Otherwise rebinding a
    // non-finite value changes the closure and makes it appear serializable.
    let mut captures = CompactVec::new();
    let Some(body_toks) = p.toks.get(start_tok..p.pos) else {
        params.drop_with_alloc_elems(alloc);
        captures.drop_with_alloc_elems(alloc);
        return Err(PipelineError::new_in("invalid closure body range"));
    };
    let mut referenced = BTreeSet::new();
    for param in params.iter() {
        referenced.insert(param.as_str());
    }
    let mut bindings = BTreeMap::new();
    for binding in ctx.env.bindings() {
        let _ = bindings.insert(binding.name.as_str(), &binding.value);
    }
    for (i, bt) in body_toks.iter().enumerate() {
        if bt.kind == TokKind::Ident
            && !i.checked_sub(1).and_then(|j| body_toks.get(j)).is_some_and(|prev| prev.text == ".")
            && referenced.insert(bt.text)
        {
            if let Some(&ev) = bindings.get(bt.text) {
                if !charge_value(ev, 1, &mut ctx.remaining, ctx.catalog) {
                    bindings.free();
                    referenced.free();
                    params.drop_with_alloc_elems(alloc);
                    captures.drop_with_alloc_elems(alloc);
                    return Err(PipelineError::new_in("invalid capture or pipeline capture limit exceeded"));
                }
                captures.push(CapturedBinding {
                    name: CompactString::from_str(bt.text),
                    value: ev.clone_in(),
                });
            }
        }
    }
    bindings.free();
    referenced.free();

    Ok(PipelineValue::Closure(PersistedClosure {
        params,
        body_src: CompactString::from_str(body_slice),
        captures,
        using_caps: CompactVec::new(),
        compiled: None,
    }))
}

fn eval_dot_step<H: PipelineHost>(
    recv: PipelineValue,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    // Postfix chains stay in one eval_expr frame. Account for intermediate
    // tables before another transform can copy their rows and plan history.
    if !charge_value(&recv, 0, &mut ctx.remaining, ctx.catalog) {
        recv.free();
        return Err(PipelineError::new_in("pipeline intermediate value limit exceeded"));
    }
    let _ = p.bump(); // '.'
    let Some(name_tok) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
        recv.free();
        return Err(PipelineError::new_in("expected method or field name after `.`"));
    };
    let name = name_tok.text;

    // Field access on Record (without `(`).
    if !p.peek().is_some_and(|t| t.text == "(") {
        if let PipelineValue::Record { fields, .. } = &recv {
            if let Some(f) = fields.iter().find(|f| f.key.as_str() == name) {
                let out = f.value.clone_in();
                recv.free();
                return Ok(out);
            }
        }
        let mut msg = CompactString::from_str("unknown field `");
        msg.push_str(name);
        msg.push_str("` on ");
        msg.push_str(recv.type_name());
        recv.free();
        return Err(PipelineError { message: msg });
    }

    // Method dispatch.
    match recv {
        PipelineValue::CrateSet(cs) => eval_crate_set_method(cs, name, p, ctx),
        PipelineValue::Table(tb) => eval_table_method(tb, name, p, ctx),
        PipelineValue::Text(s) => eval_text_method(s, name, p, ctx),
        other @ (PipelineValue::Null | PipelineValue::Bool(_) | PipelineValue::Int(_)
        | PipelineValue::Float(_) | PipelineValue::List(_) | PipelineValue::Record { .. }
        | PipelineValue::Closure(_) | PipelineValue::EphemeralHandle { .. }) => {
            let mut msg = CompactString::from_str("no method `.`");
            msg.push_str(name);
            msg.push_str("` on ");
            msg.push_str(other.type_name());
            other.free();
            Err(PipelineError { message: msg })
        }
    }
}

fn parse_call_args<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<CompactVec<PipelineValue>, PipelineError> using alloc: Alloc<'_> {
    p.expect_delim("(")?;
    let mut args = CompactVec::new();
    while !p.peek().is_some_and(|t| t.text == ")") {
        let arg = match eval_expr(p, ctx) {
            Ok(v) => v,
            Err(e) => {
                args.drop_with_alloc_elems(alloc);
                return Err(e);
            }
        };
        args.push(arg);
        if !p.eat_punct(",") {
            break;
        }
    }
    if let Err(e) = p.expect_delim(")") {
        args.drop_with_alloc_elems(alloc);
        return Err(e);
    }
    Ok(args)
}

fn eval_crate_field(
    idx: usize,
    field: &str,
    catalog: &WorkspaceCatalog,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let Some(krate) = catalog.get(idx) else {
        return Err(PipelineError::new_in("crate index out of bounds"));
    };
    match field {
        "name" => Ok(PipelineValue::Text(CompactString::from_str(krate.name.as_str()))),
        "path" => Ok(PipelineValue::Text(CompactString::from_str(krate.path.as_str()))),
        "edition" => Ok(PipelineValue::Text(CompactString::from_str(krate.edition.as_str()))),
        "is_proc_macro" => Ok(PipelineValue::Bool(krate.is_proc_macro)),
        "has_bin" => Ok(PipelineValue::Bool(krate.has_bin)),
        "has_lib" => Ok(PipelineValue::Bool(krate.has_lib)),
        "deps_count" | "deps" => Ok(PipelineValue::Int(i64::try_from(catalog.ws_deps_count(idx)).unwrap_or(i64::MAX))),
        "rdeps_count" | "rdeps" => Ok(PipelineValue::Int(i64::try_from(catalog.ws_rdeps_count(idx)).unwrap_or(i64::MAX))),
        other => {
            let mut msg = CompactString::from_str("unknown crate field `");
            msg.push_str(other);
            msg.push_str(
                "` (known: name, path, edition, is_proc_macro, has_bin, has_lib, deps_count, rdeps_count)",
            );
            Err(PipelineError { message: msg })
        }
    }
}

fn eval_crate_method<H: PipelineHost>(
    idx: usize,
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let args = parse_call_args(p, ctx)?;
    let res = match method {
        "depends_on" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`depends_on` expects 1 argument (crate or name)"))
            } else if let Some(PipelineValue::Text(dep_name)) = args.as_slice().first() {
                let hit = ctx
                    .catalog
                    .get(idx)
                    .is_some_and(|k| k.depends_on(dep_name.as_str()));
                Ok(PipelineValue::Bool(hit))
            } else {
                Err(PipelineError::new_in("`depends_on` expects a crate or crate name string"))
            }
        }
        other => {
            let mut msg = CompactString::from_str("unknown crate method `");
            msg.push_str(other);
            msg.push_str("` (known: depends_on)");
            Err(PipelineError { message: msg })
        }
    };
    args.drop_with_alloc_elems(alloc);
    res
}

fn eval_row_field<H: PipelineHost>(
    var_name: &str,
    col_name: &str,
    ctx: &EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let Some(LocalValue::TableRow { columns, cells }) = ctx.lookup_local(var_name) else {
        return Err(PipelineError::new_in("internal error: missing table row binding"));
    };
    let Some(pos) = columns.iter().position(|c| c.as_str() == col_name) else {
        let mut msg = CompactString::from_str("unknown table column `");
        msg.push_str(col_name);
        msg.push('`');
        return Err(PipelineError { message: msg });
    };
    let cell = cells.as_slice().get(pos);
    Ok(match cell {
        None | Some(CellValue::Null) => PipelineValue::Null,
        Some(CellValue::Bool(b)) => PipelineValue::Bool(*b),
        Some(CellValue::Int(n)) => PipelineValue::Int(*n),
        Some(CellValue::Float(f)) => PipelineValue::Float(*f),
        Some(CellValue::Text(s)) => PipelineValue::Text(CompactString::from_str(s.as_str())),
        Some(CellValue::List(items)) => {
            let mut out = CompactVec::with_capacity(items.len().min(MAX_PREALLOC));
            for item in items.iter() {
                out.push(PipelineValue::Text(CompactString::from_str(item.as_str())));
            }
            PipelineValue::List(out)
        }
    })
}

fn eval_text_method<H: PipelineHost>(
    text: CompactString,
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let args = match parse_call_args(p, ctx) {
        Ok(a) => a,
        Err(e) => {
            text.free();
            return Err(e);
        }
    };
    let res = match method {
        "starts_with" | "ends_with" | "contains" | "matches" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("string predicate expects 1 string argument"))
            } else if let Some(PipelineValue::Text(pat)) = args.as_slice().first() {
                let b = match method {
                    "starts_with" => text.as_str().starts_with(pat.as_str()),
                    "ends_with" => text.as_str().ends_with(pat.as_str()),
                    "contains" => text.as_str().contains(pat.as_str()),
                    _ => glob_match(pat.as_str(), text.as_str()),
                };
                Ok(PipelineValue::Bool(b))
            } else {
                Err(PipelineError::new_in("string predicate expects a string literal argument"))
            }
        }
        "len" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`len()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::Int(i64::try_from(text.len()).unwrap_or(i64::MAX)))
            }
        }
        other => {
            let mut msg = CompactString::from_str("unknown string method `");
            msg.push_str(other);
            msg.push_str("` (known: starts_with, ends_with, contains, matches, len)");
            Err(PipelineError { message: msg })
        }
    };
    text.free();
    args.drop_with_alloc_elems(alloc);
    res
}

fn eval_crate_set_method<H: PipelineHost>(
    cs: CrateSet,
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    if method == "fixpoint" {
        return eval_fixpoint_call(Some(cs), p, ctx);
    }
    if method == "reachable_from" {
        return eval_reachable_from_call(Some(cs), p, ctx);
    }

    let args = match parse_call_args(p, ctx) {
        Ok(a) => a,
        Err(e) => {
            cs.free();
            return Err(e);
        }
    };

    let res: Result<PipelineValue, PipelineError> = match method {
        "named" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`.named(pattern)` expects 1 string glob argument"))
            } else if let Some(PipelineValue::Text(pat)) = args.as_slice().first() {
                Ok(PipelineValue::CrateSet(cs.named(ctx.catalog, pat.as_str())))
            } else {
                Err(PipelineError::new_in("`.named(pattern)` expects a string argument"))
            }
        }
        "package" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`.package(name)` expects 1 string argument"))
            } else if let Some(PipelineValue::Text(name)) = args.as_slice().first() {
                Ok(PipelineValue::CrateSet(cs.package(ctx.catalog, name.as_str())))
            } else {
                Err(PipelineError::new_in("`.package(name)` expects a string argument"))
            }
        }
        "deps" => match args.len() {
            0 => Ok(PipelineValue::CrateSet(cs.deps(ctx.catalog, None))),
            1 => if let Some(PipelineValue::Text(name)) = args.as_slice().first() {
                Ok(PipelineValue::CrateSet(cs.deps(ctx.catalog, Some(name.as_str()))))
            } else {
                Err(PipelineError::new_in("`.deps(name)` expects a string argument"))
            },
            _ => Err(PipelineError::new_in("`.deps([name])` takes 0 or 1 arguments")),
        },
        "rdeps" => match args.len() {
            0 => Ok(PipelineValue::CrateSet(cs.rdeps(ctx.catalog, None))),
            1 => if let Some(PipelineValue::Text(name)) = args.as_slice().first() {
                Ok(PipelineValue::CrateSet(cs.rdeps(ctx.catalog, Some(name.as_str()))))
            } else {
                Err(PipelineError::new_in("`.rdeps(name)` expects a string argument"))
            },
            _ => Err(PipelineError::new_in("`.rdeps([name])` takes 0 or 1 arguments")),
        },
        "direct_deps" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.direct_deps()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::CrateSet(cs.direct_deps(ctx.catalog)))
            }
        }
        "direct_rdeps" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.direct_rdeps()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::CrateSet(cs.direct_rdeps(ctx.catalog)))
            }
        }
        "changed" => {
            let git_ref = match args.len() {
                0 => Ok(None),
                1 => if let Some(PipelineValue::Text(r)) = args.as_slice().first() {
                    Ok(Some(r.as_str()))
                } else {
                    Err(PipelineError::new_in("`.changed([git_ref])` expects a string ref"))
                },
                _ => Err(PipelineError::new_in("`.changed([git_ref])` takes 0 or 1 arguments")),
            };
            match git_ref {
                Err(e) => Err(e),
                Ok(_) if ctx.in_pure_callback => Err(PipelineError::new_in(
                    "`.changed(...)` cannot read workspace changes inside a pure callback",
                )),
                Ok(_) if ctx.short_circuit_skip || !*ctx.all_actions_ok => {
                    Ok(PipelineValue::CrateSet(cs.clone_in()))
                }
                Ok(ref_opt) => match ctx.host.changed_files(ref_opt) {
                    Ok(files) => {
                        let mut slices = CompactVec::with_capacity(files.len().min(MAX_PREALLOC));
                        for f in files.iter() {
                            slices.push(f.as_str());
                        }
                        let matched = ctx.catalog.crates_for_changed_files(slices.as_slice());
                        let scoped = cs.intersect(&matched);
                        matched.free();
                        slices.free();
                        files.drop_with_alloc_elems(alloc);
                        Ok(PipelineValue::CrateSet(scoped))
                    }
                    Err(err_msg) => Err(PipelineError { message: err_msg }),
                },
            }
        }
        "where" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`.where(|c| ...)` expects 1 closure argument"))
            } else if let Some(PipelineValue::Closure(cl)) = args.as_slice().first() {
                eval_crate_where(&cs, cl, ctx).map(PipelineValue::CrateSet)
            } else {
                Err(PipelineError::new_in("`.where(...)` expects a closure `|c| ...`"))
            }
        }
        "union" | "intersect" | "minus" | "diff" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("set combinator expects 1 CrateSet argument"))
            } else if let Some(PipelineValue::CrateSet(other)) = args.as_slice().first() {
                let out = match method {
                    "union" => cs.union(ctx.catalog, other),
                    "intersect" => cs.intersect(other),
                    _ => cs.minus(other),
                };
                Ok(PipelineValue::CrateSet(out))
            } else {
                Err(PipelineError::new_in("set combinator expects a CrateSet argument"))
            }
        }
        "sccs" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.sccs()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::Table(tarjan_sccs_table(ctx.catalog, &cs)))
            }
        }
        "cycles" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.cycles()` takes 0 arguments"))
            } else {
                let all_sccs = tarjan_sccs_table(ctx.catalog, &cs);
                let filtered = filter_cycle_rows(all_sccs);
                Ok(PipelineValue::Table(filtered))
            }
        }
        "edges" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.edges()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::Table(edges_table(ctx.catalog, &cs)))
            }
        }
        "inspect" | "table" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.inspect()` / `.table()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::Table(cs.to_table(ctx.catalog)))
            }
        }
        "count" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.count()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::Int(i64::try_from(cs.len()).unwrap_or(i64::MAX)))
            }
        }
        "names" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.names()` takes 0 arguments"))
            } else {
                let names = cs.names_in(ctx.catalog);
                let mut list = CompactVec::with_capacity(names.len().min(MAX_PREALLOC));
                for n in names.iter() {
                    list.push(PipelineValue::Text(CompactString::from_str(n.as_str())));
                }
                names.drop_with_alloc_elems(alloc);
                Ok(PipelineValue::List(list))
            }
        }
        "check" => {
            let opt_rec = match args.len() {
                0 | 1 => Ok(args.as_slice().first()),
                _ => Err(PipelineError::new_in("`.check([.{ ... }])` takes 0 or 1 arguments")),
            };
            match opt_rec {
                Err(e) => Err(e),
                Ok(rec) => dispatch_check_batch(&cs, rec, ctx)
                    .map(|()| PipelineValue::CrateSet(cs.clone_in())),
            }
        }
        "build" => {
            let opt_rec = match args.len() {
                0 | 1 => Ok(args.as_slice().first()),
                _ => Err(PipelineError::new_in("`.build([.{ ... }])` takes 0 or 1 arguments")),
            };
            match opt_rec {
                Err(e) => Err(e),
                Ok(rec) => dispatch_build_batch(&cs, rec, ctx)
                    .map(|()| PipelineValue::CrateSet(cs.clone_in())),
            }
        }
        "test" => {
            let opt_rec = match args.len() {
                0 | 1 => Ok(args.as_slice().first()),
                _ => Err(PipelineError::new_in("`.test([.{ ... }])` takes 0 or 1 arguments")),
            };
            match opt_rec {
                Err(e) => Err(e),
                Ok(rec) => dispatch_test_batch(&cs, rec, ctx)
                    .map(|()| PipelineValue::CrateSet(cs.clone_in())),
            }
        }
        other => {
            let mut msg = CompactString::from_str("unknown CrateSet method `.");
            msg.push_str(other);
            msg.push_str(
                "` (known: named, package, deps, rdeps, direct_deps, direct_rdeps, changed, where, union, intersect, minus, fixpoint, reachable_from, sccs, cycles, edges, inspect, table, count, names, check, build, test)",
            );
            Err(PipelineError { message: msg })
        }
    };

    cs.free();
    args.drop_with_alloc_elems(alloc);
    res
}

fn filter_cycle_rows(
    table: TableValue,
) -> TableValue using alloc: Alloc<'_> {
    let is_cycle_col = table.col_index("is_cycle");
    let mut columns = CompactVec::with_capacity(table.columns.len().min(MAX_PREALLOC));
    for c in table.columns.iter() {
        columns.push(CompactString::from_str(c.as_str()));
    }
    let mut rows: CompactVec<CompactVec<CellValue>> = CompactVec::new();
    for r in table.rows.iter() {
        let keep = is_cycle_col
            .and_then(|ci| r.as_slice().get(ci))
            .is_some_and(|cell| matches!(cell, CellValue::Bool(true)));
        if keep {
            let mut row = CompactVec::with_capacity(r.len().min(MAX_PREALLOC));
            for cell in r.iter() {
                row.push(cell.clone_in());
            }
            rows.push(row);
        }
    }
    table.free();
    TableValue::new(columns, rows)
}

fn eval_store_usage_call<H: PipelineHost>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`store.usage(...)` cannot be called inside a pure `.where(...)` / `.fixpoint(...)` callback",
        ));
    }
    let args = parse_call_args(p, ctx)?;
    let query_res = if args.is_empty() {
        Ok(StoreUsageQuery::default())
    } else if let [options] = args.as_slice() {
        decode_store_usage_query(options)
    } else {
        Err(PipelineError::new_in(
            "`store.usage(...)` expects 0 or 1 options record (e.g. `store.usage(.{ depth: 2, by: .Kind })`)",
        ))
    };
    args.drop_with_alloc_elems(alloc);
    let query = query_res?;
    if ctx.short_circuit_skip || !*ctx.all_actions_ok {
        return Ok(PipelineValue::Table(TableValue::new(CompactVec::new(), CompactVec::new())));
    }
    ctx.host
        .store_usage(&query, ctx.format)
        .map(PipelineValue::Table)
        .map_err(|message| PipelineError { message })
}

fn decode_store_usage_query(
    val: &PipelineValue,
) -> Result<StoreUsageQuery, PipelineError> using alloc: Alloc<'_> {
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in(
            "`store.usage(...)` expects an options record `.{ depth: 2, by: .Kind, top: 24 }`",
        ));
    };
    if type_tag.as_ref().is_some_and(|tag| tag.as_str() != "StoreUsageQuery") {
        return Err(PipelineError::new_in(
            "`store.usage(...)` expects an untagged record `.{ ... }` or `StoreUsageQuery { ... }`",
        ));
    }
    let mut query = StoreUsageQuery::default();
    for f in fields.iter() {
        match f.key.as_str() {
            "depth" => {
                let invalid = || PipelineError::new_in("`store.usage` `depth` must be an integer in 0..=16");
                let PipelineValue::Int(n @ 0..=16) = f.value else { return Err(invalid()) };
                query.depth = usize::try_from(n).map_err(|_| invalid())?;
            }
            "top" => {
                let invalid = || PipelineError::new_in("`store.usage` `top` must be an integer in 1..=256");
                let PipelineValue::Int(n @ 1..=256) = f.value else { return Err(invalid()) };
                query.top = usize::try_from(n).map_err(|_| invalid())?;
            }
            "by" => {
                let PipelineValue::Text(s) = &f.value else {
                    return Err(PipelineError::new_in(
                        "`store.usage` `by` must be `.Hybrid`, `.Kind`, `.Path`, or `.Crate`",
                    ));
                };
                query.by = StoreUsageBy::parse(s.as_str()).ok_or_else(|| {
                    PipelineError::new_in(
                        "invalid `store.usage` `by` mode (valid: `.Hybrid`, `.Kind`, `.Path`, `.Crate`)",
                    )
                })?;
            }
            unknown => {
                let mut msg = CompactString::from_str("unknown `store.usage` option `");
                msg.push_str(unknown);
                msg.push_str("` (known: depth, top, by)");
                return Err(PipelineError { message: msg });
            }
        }
    }
    Ok(query)
}

fn eval_runs_method_call<H: PipelineHost>(
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`runs.*` cannot be called inside a pure `.where(...)` / `.fixpoint(...)` callback",
        ));
    }
    let args = parse_call_args(p, ctx)?;
    let res = match method {
        "last" | "spans" | "kpis" if ctx.short_circuit_skip || !*ctx.all_actions_ok => {
            Ok(PipelineValue::Table(TableValue::new(CompactVec::new(), CompactVec::new())))
        }
        "last" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`runs.last()` takes 0 arguments"))
            } else {
                match ctx.host.load_run_telemetry() {
                    Ok(telemetry) => {
                        let tbl = parse_run_last_table(&telemetry);
                        telemetry.free();
                        Ok(PipelineValue::Table(tbl))
                    }
                    Err(message) => Err(PipelineError { message }),
                }
            }
        }
        "spans" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`runs.spans()` takes 0 arguments"))
            } else {
                match ctx.host.load_run_telemetry() {
                    Ok(telemetry) => {
                        let tbl = parse_run_spans_table(&telemetry);
                        telemetry.free();
                        Ok(PipelineValue::Table(tbl))
                    }
                    Err(message) => Err(PipelineError { message }),
                }
            }
        }
        "kpis" => {
            let filter_res: Result<Option<&str>, PipelineError> = if args.is_empty() {
                Ok(None)
            } else if args.len() == 1 {
                if let Some(PipelineValue::Text(s)) = args.as_slice().first() {
                    Ok(Some(s.as_str()))
                } else {
                    Err(PipelineError::new_in(
                        "`runs.kpis(crate_name)` expects a crate name string (e.g. `runs.kpis(\"blaze-cli\")`)",
                    ))
                }
            } else {
                Err(PipelineError::new_in(
                    "`runs.kpis(...)` expects 0 or 1 crate name string argument",
                ))
            };
            match filter_res {
                Err(e) => Err(e),
                Ok(crate_filter) => match ctx.host.load_kpi_ledger() {
                    Ok(ledger) => {
                        let out = parse_kpis_table(&ledger, crate_filter)
                            .map(PipelineValue::Table)
                            .map_err(|message| PipelineError { message });
                        ledger.free();
                        out
                    }
                    Err(message) => Err(PipelineError { message }),
                },
            }
        }
        "ab" => {
            if args.len() != 1 {
                Err(PipelineError::new_in(
                    "`runs.ab(...)` expects 1 options record (e.g. `runs.ab(.{ a: \"main\", b: \"HEAD\", cmd: \"blaze check\", pairs: 6 })`)",
                ))
            } else {
                match args.as_slice().first()
                    .ok_or_else(|| PipelineError::new_in("missing runs.ab options"))
                    .and_then(|options| decode_ab_request(options))
                {
                    Err(e) => Err(e),
                    Ok(req) if ctx.short_circuit_skip || !*ctx.all_actions_ok => {
                        req.free();
                        Ok(PipelineValue::Table(TableValue::new(CompactVec::new(), CompactVec::new())))
                    }
                    Ok(req) => match ctx.host.run_ab(&req) {
                        Ok(obs) => {
                            let result = if obs.len() == req.pairs && obs.iter().enumerate().all(|(i, s)| {
                                s.pair_index == i
                                    && s.a_wall_ms.is_finite() && s.a_wall_ms >= 0.0
                                    && s.b_wall_ms.is_finite() && s.b_wall_ms >= 0.0
                            }) {
                                Ok(PipelineValue::Table(analyze_ab_table(&req, obs.as_slice())))
                            } else {
                                Err(PipelineError::new_in("invalid or incomplete runs.ab observations"))
                            };
                            obs.free();
                            req.free();
                            result
                        }
                        Err(message) => {
                            req.free();
                            Err(PipelineError { message })
                        }
                    },
                }
            }
        }
        other => {
            let mut msg = CompactString::from_str("unknown `runs` method `.");
            msg.push_str(other);
            msg.push_str(
                "` (known: `runs.last()`, `runs.spans()`, `runs.kpis(...)`, `runs.ab(.{ a, b, cmd, pairs })`)",
            );
            Err(PipelineError { message: msg })
        }
    };
    args.drop_with_alloc_elems(alloc);
    res
}

fn decode_ab_request(
    val: &PipelineValue,
) -> Result<AbRequest, PipelineError> using alloc: Alloc<'_> {
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in(
            "`runs.ab(...)` expects an options record `.{ a: \"main\", b: \"HEAD\", cmd: \"...\", pairs: 6 }`",
        ));
    };
    if type_tag.as_ref().is_some_and(|tag| tag.as_str() != "AbRequest") {
        return Err(PipelineError::new_in(
            "`runs.ab(...)` expects an untagged record `.{ ... }` or `AbRequest { ... }`",
        ));
    }
    let mut rev_a: Option<&str> = None;
    let mut rev_b: Option<&str> = None;
    let mut cmd: Option<&str> = None;
    let mut pairs: usize = 6;
    let mut seed: u64 = DEFAULT_AB_SEED;

    for f in fields.iter() {
        match f.key.as_str() {
            "a" => {
                let invalid = || PipelineError::new_in("`runs.ab` `a` must be a non-empty revision string");
                let PipelineValue::Text(s) = &f.value else { return Err(invalid()) };
                if s.is_empty() {
                    return Err(invalid());
                }
                rev_a = Some(s.as_str());
            }
            "b" => {
                let invalid = || PipelineError::new_in("`runs.ab` `b` must be a non-empty revision string");
                let PipelineValue::Text(s) = &f.value else { return Err(invalid()) };
                if s.is_empty() {
                    return Err(invalid());
                }
                rev_b = Some(s.as_str());
            }
            "cmd" => {
                let invalid = || PipelineError::new_in("`runs.ab` `cmd` must be a non-empty command string");
                let PipelineValue::Text(s) = &f.value else { return Err(invalid()) };
                if s.is_empty() {
                    return Err(invalid());
                }
                cmd = Some(s.as_str());
            }
            "pairs" => {
                let invalid = || PipelineError::new_in("`runs.ab` `pairs` must be an integer in 1..=64");
                let PipelineValue::Int(n) = f.value else { return Err(invalid()) };
                pairs = usize::try_from(n).map_err(|_| invalid())?;
                if !(1..=MAX_AB_PAIRS).contains(&pairs) {
                    return Err(invalid());
                }
            }
            "seed" => {
                let invalid = || PipelineError::new_in("`runs.ab` `seed` must be a non-negative integer");
                let PipelineValue::Int(n) = f.value else { return Err(invalid()) };
                seed = u64::try_from(n).map_err(|_| invalid())?;
            }
            unknown => {
                let mut msg = CompactString::from_str("unknown `runs.ab` option `");
                msg.push_str(unknown);
                msg.push_str("` (known: a, b, cmd, pairs, seed)");
                return Err(PipelineError { message: msg });
            }
        }
    }

    let Some(a) = rev_a else {
        return Err(PipelineError::new_in("`runs.ab` requires `a` revision string"));
    };
    let Some(b) = rev_b else {
        return Err(PipelineError::new_in("`runs.ab` requires `b` revision string"));
    };
    let Some(c) = cmd else {
        return Err(PipelineError::new_in("`runs.ab` requires `cmd` command string"));
    };
    Ok(AbRequest {
        rev_a: CompactString::from_str(a),
        rev_b: CompactString::from_str(b),
        cmd: CompactString::from_str(c),
        pairs,
        seed,
    })
}

fn eval_fixpoint_call<H: PipelineHost>(
    recv: Option<CrateSet>,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let args = match parse_call_args(p, ctx) {
        Ok(a) => a,
        Err(e) => {
            recv.drop_with(alloc);
            return Err(e);
        }
    };

    // Supports both `fixpoint(seed, |s| step)` AND `seed.fixpoint(|s| step)`.
    let (seed, closure_arg_idx) = match (recv, args.len()) {
        (Some(r), 1) => (r, 0),
        (None, 2) => {
            let Some(PipelineValue::CrateSet(s)) = args.as_slice().first() else {
                args.drop_with_alloc_elems(alloc);
                return Err(PipelineError::new_in(
                    "`fixpoint(seed, |s| ...)` expects a CrateSet as its first argument",
                ));
            };
            (s.clone_in(), 1)
        }
        (Some(r), 2) => {
            r.free();
            let Some(PipelineValue::CrateSet(s)) = args.as_slice().first() else {
                args.drop_with_alloc_elems(alloc);
                return Err(PipelineError::new_in(
                    "`crates.fixpoint(seed, |s| ...)` expects a CrateSet seed",
                ));
            };
            (s.clone_in(), 1)
        }
        (r @ (Some(_) | None), _) => {
            r.drop_with(alloc);
            args.drop_with_alloc_elems(alloc);
            return Err(PipelineError::new_in(
                "`fixpoint` expects `(seed, |s| step)` or `seed.fixpoint(|s| step)`",
            ));
        }
    };

    let Some(PipelineValue::Closure(cl)) = args.as_slice().get(closure_arg_idx) else {
        seed.free();
        args.drop_with_alloc_elems(alloc);
        return Err(PipelineError::new_in(
            "`fixpoint` step must be a 1-argument closure `|s| ...`",
        ));
    };
    let [param] = cl.params.as_slice() else {
        seed.free();
        args.drop_with_alloc_elems(alloc);
        return Err(PipelineError::new_in(
            "`fixpoint` closure must take exactly 1 parameter (`|s| ...`)",
        ));
    };

    let catalog = ctx.catalog;
    let outer = ctx.push_captures(cl);
    let res = fixpoint_crates(
        catalog,
        seed,
        |current| {
            let base = ctx.locals.len();
            ctx.push_local(
                param.as_str(),
                LocalValue::Pipeline(PipelineValue::CrateSet(current.clone_in())),
            );
            let step_val = eval_snippet_expr(cl.body_src.as_str(), ctx);
            ctx.pop_locals(base);
            match step_val? {
                PipelineValue::CrateSet(next) => Ok(next),
                other @ (PipelineValue::Null | PipelineValue::Bool(_) | PipelineValue::Int(_)
                | PipelineValue::Float(_) | PipelineValue::Text(_) | PipelineValue::List(_)
                | PipelineValue::Record { .. } | PipelineValue::Table(_) | PipelineValue::Closure(_)
                | PipelineValue::EphemeralHandle { .. }) => {
                    let ty = other.type_name();
                    other.free();
                    let mut msg = CompactString::from_str("`fixpoint` step must return a CrateSet, got ");
                    msg.push_str(ty);
                    Err(PipelineError { message: msg })
                }
            }
        },
    );
    ctx.pop_locals(outer);
    args.drop_with_alloc_elems(alloc);
    res.map(PipelineValue::CrateSet)
}

fn eval_reachable_from_call<H: PipelineHost>(
    recv: Option<CrateSet>,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let args = match parse_call_args(p, ctx) {
        Ok(a) => a,
        Err(e) => {
            recv.drop_with(alloc);
            return Err(e);
        }
    };

    let (seed, edge_idx) = match (recv, args.len()) {
        (Some(r), 1) => (r, 0),
        (None, 2) => {
            let Some(PipelineValue::CrateSet(s)) = args.as_slice().first() else {
                args.drop_with_alloc_elems(alloc);
                return Err(PipelineError::new_in(
                    "`reachable_from(seed, edge)` expects a CrateSet as its first argument",
                ));
            };
            (s.clone_in(), 1)
        }
        (Some(r), 2) => {
            r.free();
            let Some(PipelineValue::CrateSet(s)) = args.as_slice().first() else {
                args.drop_with_alloc_elems(alloc);
                return Err(PipelineError::new_in(
                    "`crates.reachable_from(seed, edge)` expects a CrateSet seed",
                ));
            };
            (s.clone_in(), 1)
        }
        (r @ (Some(_) | None), _) => {
            r.drop_with(alloc);
            args.drop_with_alloc_elems(alloc);
            return Err(PipelineError::new_in(
                "`reachable_from` expects `(seed, edge)` where edge is \"deps\"|\"rdeps\"|\"both\" or `|a, b| ...`",
            ));
        }
    };

    let catalog = ctx.catalog;
    let Some(edge) = args.as_slice().get(edge_idx) else {
        seed.free();
        args.drop_with_alloc_elems(alloc);
        return Err(PipelineError::new_in("missing reachable_from edge"));
    };
    let res = match edge {
        PipelineValue::Text(mode) => match mode.as_str() {
            "deps" => Ok(seed.reachable_workspace(catalog, true, false)),
            "rdeps" => Ok(seed.reachable_workspace(catalog, false, true)),
            "both" => Ok(seed.reachable_workspace(catalog, true, true)),
            other => {
                let mut msg = CompactString::from_str("unknown edge relation `");
                msg.push_str(other);
                msg.push_str("` (expected \"deps\", \"rdeps\", \"both\", or a closure `|a, b| ...`)");
                Err(PipelineError { message: msg })
            }
        },
        PipelineValue::Closure(cl) => {
            if let [left, right] = cl.params.as_slice() {
                let outer = ctx.push_captures(cl);
                let result = reachable_from_edge(
                    catalog,
                    &seed,
                    |a, b| {
                        let base = ctx.locals.len();
                        ctx.push_local(left.as_str(), LocalValue::CrateIdx(a));
                        ctx.push_local(right.as_str(), LocalValue::CrateIdx(b));
                        let val = eval_snippet_expr(cl.body_src.as_str(), ctx);
                        ctx.pop_locals(base);
                        let v = val?;
                        let keep = as_bool(&v);
                        v.free();
                        keep
                    },
                );
                ctx.pop_locals(outer);
                result
            } else {
                Err(PipelineError::new_in(
                    "`reachable_from` edge closure must take 2 parameters (`|a, b| ...`)",
                ))
            }
        }
        PipelineValue::Null | PipelineValue::Bool(_) | PipelineValue::Int(_) | PipelineValue::Float(_)
        | PipelineValue::List(_) | PipelineValue::CrateSet(_) | PipelineValue::Table(_)
        | PipelineValue::Record { .. } | PipelineValue::EphemeralHandle { .. } => Err(PipelineError::new_in(
            "`reachable_from` edge must be \"deps\", \"rdeps\", \"both\", or a closure `|a, b| ...`",
        )),
    };

    seed.free();
    args.drop_with_alloc_elems(alloc);
    res.map(PipelineValue::CrateSet)
}

fn eval_crate_where<H: PipelineHost>(
    cs: &CrateSet,
    cl: &PersistedClosure,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<CrateSet, PipelineError> using alloc: Alloc<'_> {
    let [param] = cl.params.as_slice() else {
        return Err(PipelineError::new_in("`.where(|c| ...)` closure must take 1 parameter"));
    };
    let param = param.as_str();
    let body = cl.body_src.as_str();
    let outer = ctx.push_captures(cl);
    let mut kept = CompactVec::new();
    for &idx in cs.indices() {
        let base = ctx.locals.len();
        ctx.push_local(param, LocalValue::CrateIdx(idx));
        let res = eval_snippet_expr(body, ctx);
        ctx.pop_locals(base);
        let v = match res {
            Ok(v) => v,
            Err(e) => {
                kept.free();
                ctx.pop_locals(outer);
                return Err(e);
            }
        };
        let pass = match as_bool(&v) {
            Ok(b) => b,
            Err(e) => {
                v.free();
                kept.free();
                ctx.pop_locals(outer);
                return Err(e);
            }
        };
        v.free();
        if pass {
            kept.push(idx);
        }
    }
    ctx.pop_locals(outer);
    Ok(CrateSet::from_indices_topo(ctx.catalog, kept))
}

fn eval_table_method<H: PipelineHost>(
    mut tb: TableValue,
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    let args = match parse_call_args(p, ctx) {
        Ok(a) => a,
        Err(e) => {
            tb.free();
            return Err(e);
        }
    };

    let res: Result<PipelineValue, PipelineError> = match method {
        "where" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`Table.where(|r| ...)` expects 1 closure argument"))
            } else if let Some(PipelineValue::Closure(cl)) = args.as_slice().first() {
                eval_table_where(&tb, cl, ctx).map(PipelineValue::Table)
            } else {
                Err(PipelineError::new_in("`Table.where(...)` expects a closure `|r| ...`"))
            }
        }
        "sort_by" | "sort_by_desc" => {
            let desc = method == "sort_by_desc";
            if args.len() != 1 {
                Err(PipelineError::new_in("`sort_by(col)` expects 1 column name argument"))
            } else if let Some(PipelineValue::Text(col)) = args.as_slice().first() {
                if !tb.sort_by_col(col.as_str(), desc) {
                    let mut msg = CompactString::from_str("unknown table column `");
                    msg.push_str(col.as_str());
                    msg.push('`');
                    Err(PipelineError { message: msg })
                } else {
                    let mut out = tb.clone_rows_in();
                    let mut step = CompactString::from_str("Sort(");
                    step.push_str(col.as_str());
                    step.push_str(if desc { " DESC)" } else { " ASC)" });
                    out.push_plan_step(step.as_str());
                    step.free();
                    Ok(PipelineValue::Table(out))
                }
            } else {
                Err(PipelineError::new_in("`sort_by(col)` expects a column name string"))
            }
        }
        "take" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`take(n)` expects 1 non-negative integer argument"))
            } else if let Some(PipelineValue::Int(n)) = args.as_slice().first() {
                let n = *n;
                match usize::try_from(n) {
                    Ok(count) => {
                        tb.take_rows(count);
                        let mut out = tb.clone_rows_in();
                        let mut step = CompactString::from_str("Limit(");
                        push_i64(&mut step, n);
                        step.push(')');
                        out.push_plan_step(step.as_str());
                        step.free();
                        Ok(PipelineValue::Table(out))
                    }
                    Err(_) => Err(PipelineError::new_in(
                        "`take(n)` expects a non-negative integer within usize range",
                    )),
                }
            } else {
                Err(PipelineError::new_in("`take(n)` expects a non-negative integer"))
            }
        }
        "count" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`count()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::Int(i64::try_from(tb.row_count()).unwrap_or(i64::MAX)))
            }
        }
        "distinct" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`distinct()` takes 0 arguments"))
            } else {
                let mut out = tb.distinct();
                out.copy_plan_from(&tb);
                out.push_plan_step("Distinct()");
                Ok(PipelineValue::Table(out))
            }
        }
        "project" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`project([\"col1\", ...])` expects 1 list argument"))
            } else if let Some(PipelineValue::List(items)) = args.as_slice().first() {
                let mut cols = CompactVec::with_capacity(items.len().min(MAX_PREALLOC));
                let mut ok = true;
                for it in items.iter() {
                    if let PipelineValue::Text(s) = it {
                        cols.push(s.as_str());
                    } else {
                        ok = false;
                        break;
                    }
                }
                let out = if !ok {
                    Err(PipelineError::new_in("`project` expects a list of column name strings"))
                } else if let Some(mut proj) = tb.project(cols.as_slice()) {
                    proj.copy_plan_from(&tb);
                    let mut step = CompactString::from_str("Project([");
                    for (i, &c) in cols.iter().enumerate() {
                        if i > 0 {
                            step.push_str(", ");
                        }
                        step.push_str(c);
                    }
                    step.push_str("])");
                    proj.push_plan_step(step.as_str());
                    step.free();
                    Ok(PipelineValue::Table(proj))
                } else {
                    Err(PipelineError::new_in("`project`: unknown column name"))
                };
                cols.free();
                out
            } else {
                Err(PipelineError::new_in("`project` expects a list of column name strings"))
            }
        }
        "join" => {
            if args.len() != 3 {
                Err(PipelineError::new_in("`join(other, left_col, right_col)` expects 3 arguments"))
            } else if let [
                PipelineValue::Table(other),
                PipelineValue::Text(lcol),
                PipelineValue::Text(rcol),
            ] = args.as_slice()
            {
                match tb.equi_join(other, lcol.as_str(), rcol.as_str()) {
                    Some(mut joined) => {
                        joined.copy_plan_from(&tb);
                        let mut step = CompactString::from_str("HashJoin(");
                        step.push_str(lcol.as_str());
                        step.push_str(" == ");
                        step.push_str(rcol.as_str());
                        step.push(')');
                        joined.push_plan_step(step.as_str());
                        step.free();
                        Ok(PipelineValue::Table(joined))
                    }
                    None => Err(PipelineError::new_in(
                        "`join`: unknown join column name, ambiguous columns, malformed row, or output limit exceeded",
                    )),
                }
            } else {
                Err(PipelineError::new_in(
                    "`join(other, left_col, right_col)` expects `(Table, String, String)`",
                ))
            }
        }
        "bottlenecks" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`bottlenecks()` takes 0 arguments"))
            } else {
                rank_bottlenecks_table(&tb)
                    .map(PipelineValue::Table)
                    .map_err(|message| PipelineError { message })
            }
        }
        "changepoints" => {
            if args.is_empty() {
                detect_changepoints_table(&tb, None)
                    .map(PipelineValue::Table)
                    .map_err(|message| PipelineError { message })
            } else if args.len() == 1 {
                if let Some(PipelineValue::Text(metric)) = args.as_slice().first() {
                    detect_changepoints_table(&tb, Some(metric.as_str()))
                        .map(PipelineValue::Table)
                        .map_err(|message| PipelineError { message })
                } else {
                    Err(PipelineError::new_in(
                        "`changepoints(metric)` expects a metric column name string (default: \"cold_ms\")",
                    ))
                }
            } else {
                Err(PipelineError::new_in(
                    "`changepoints(...)` expects 0 or 1 metric name argument",
                ))
            }
        }
        "explain" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`explain()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::Text(tb.explain_in()))
            }
        }
        "to_tab" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`to_tab()` takes 0 arguments"))
            } else {
                Ok(PipelineValue::Text(tb.render_tab_in()))
            }
        }
        "to_json" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`to_json()` takes 0 arguments"))
            } else {
                let val = tb.to_data_value(alloc);
                match to_string_in(&val, JsonWriteOptions::COMPACT, alloc) {
                    Ok(s) => Ok(PipelineValue::Text(CompactString::from_str(s.as_str()))),
                    Err(_) => Err(PipelineError::new_in("failed to encode table as JSON")),
                }
            }
        }
        other => {
            let mut msg = CompactString::from_str("unknown Table method `.");
            msg.push_str(other);
            msg.push_str(
                "` (known: where, sort_by, sort_by_desc, take, count, distinct, project, join, bottlenecks, changepoints, explain, to_tab, to_json)",
            );
            Err(PipelineError { message: msg })
        }
    };

    tb.free();
    args.drop_with_alloc_elems(alloc);
    res
}

fn eval_table_where<H: PipelineHost>(
    tb: &TableValue,
    cl: &PersistedClosure,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<TableValue, PipelineError> using alloc: Alloc<'_> {
    let [param] = cl.params.as_slice() else {
        return Err(PipelineError::new_in("`Table.where(|r| ...)` closure must take 1 parameter"));
    };
    let param = param.as_str();
    let body = cl.body_src.as_str();
    let outer = ctx.push_captures(cl);

    let mut columns = CompactVec::with_capacity(tb.columns.len().min(MAX_PREALLOC));
    for c in tb.columns.iter() {
        columns.push(CompactString::from_str(c.as_str()));
    }
    let mut rows: CompactVec<CompactVec<CellValue>> = CompactVec::new();

    for r in tb.rows.iter() {
        let mut rcols = CompactVec::with_capacity(tb.columns.len().min(MAX_PREALLOC));
        for c in tb.columns.iter() {
            rcols.push(CompactString::from_str(c.as_str()));
        }
        let mut rcells = CompactVec::with_capacity(r.len().min(MAX_PREALLOC));
        for cell in r.iter() {
            rcells.push(cell.clone_in());
        }
        let base = ctx.locals.len();
        ctx.push_local(param, LocalValue::TableRow { columns: rcols, cells: rcells });
        let res = eval_snippet_expr(body, ctx);
        ctx.pop_locals(base);
        let v = match res {
            Ok(v) => v,
            Err(e) => {
                TableValue::new(columns, rows).free();
                ctx.pop_locals(outer);
                return Err(e);
            }
        };
        let keep = match as_bool(&v) {
            Ok(b) => b,
            Err(e) => {
                v.free();
                TableValue::new(columns, rows).free();
                ctx.pop_locals(outer);
                return Err(e);
            }
        };
        v.free();
        if keep {
            let mut row = CompactVec::with_capacity(r.len().min(MAX_PREALLOC));
            for cell in r.iter() {
                row.push(cell.clone_in());
            }
            rows.push(row);
        }
    }

    ctx.pop_locals(outer);
    let mut out = TableValue::new(columns, rows);
    out.copy_plan_from(tb);
    let mut step = CompactString::from_str("Filter(pure: ");
    step.push_str(body);
    step.push(')');
    out.push_plan_step(step.as_str());
    step.free();
    Ok(out)
}

fn eval_snippet_expr<H: PipelineHost>(
    src: &str,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<PipelineValue, PipelineError> using alloc: Alloc<'_> {
    if ctx.depth >= MAX_PIPELINE_DEPTH || !charge_bytes(&mut ctx.remaining, src.len()) {
        return Err(PipelineError::new_in("pipeline callback size or depth limit exceeded"));
    }
    let toks = pipeline_tokens(src)?;
    let mut p = Parser::new(src, toks.as_slice());
    let prev_pure = ctx.in_pure_callback;
    ctx.in_pure_callback = true;
    let res = eval_expr(&mut p, ctx);
    ctx.in_pure_callback = prev_pure;
    let trailing = p.peek();
    toks.free();
    match res {
        Ok(v) => {
            if let Some(extra) = trailing {
                let mut msg = CompactString::from_str("unexpected token `");
                msg.push_str(extra.text);
                msg.push_str("` inside closure");
                v.free();
                Err(PipelineError { message: msg })
            } else {
                Ok(v)
            }
        }
        Err(e) => Err(e),
    }
}

// ---------------------------------------------------------------------------
// Batched parallel DAG action dispatch (ONE invocation per action!)
// ---------------------------------------------------------------------------

fn dispatch_check_batch<H: PipelineHost>(
    cs: &CrateSet,
    opt_rec: Option<&PipelineValue>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<(), PipelineError> using alloc: Alloc<'_> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`.check(...)` cannot be called inside a pure predicate or fixpoint step",
        ));
    }
    let spec = build_check_spec_from_value(cs, ctx.catalog, opt_rec)?;
    if ctx.short_circuit_skip || !*ctx.all_actions_ok {
        return Ok(());
    }
    if cs.is_empty() {
        ctx.action_log.push(
            ActionLogRow {
                action: CompactString::from_str("check"),
                status: CompactString::from_str("skipped"),
                crates_count: 0,
                mode: CompactString::from_str("empty"),
                wall_ms: 0,
                summary: CompactString::from_str("empty CrateSet (0 crates matched)"),
                exit_code: None,
            },
        );
        return Ok(());
    }
    let crates_count = i64::try_from(spec.packages.len()).unwrap_or(i64::MAX);
    let exec = ctx.host.execute_check(&spec);
    *ctx.actions_dispatched += 1;
    if !exec.ok {
        *ctx.all_actions_ok = false;
    }
    ctx.action_log.push(
        ActionLogRow {
            action: CompactString::from_str("check"),
            status: CompactString::from_str(if exec.ok { "ok" } else { "failed" }),
            crates_count,
            mode: CompactString::from_str("check"),
            wall_ms: exec.wall_ms,
            summary: exec.summary,
            exit_code: Some(exec.exit_code),
        },
    );
    Ok(())
}

fn dispatch_build_batch<H: PipelineHost>(
    cs: &CrateSet,
    opt_rec: Option<&PipelineValue>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<(), PipelineError> using alloc: Alloc<'_> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`.build(...)` cannot be called inside a pure predicate or fixpoint step",
        ));
    }
    let spec = build_spec_from_value(cs, ctx.catalog, opt_rec)?;
    if ctx.short_circuit_skip || !*ctx.all_actions_ok {
        return Ok(());
    }
    if cs.is_empty() {
        ctx.action_log.push(
            ActionLogRow {
                action: CompactString::from_str("build"),
                status: CompactString::from_str("skipped"),
                crates_count: 0,
                mode: CompactString::from_str("empty"),
                wall_ms: 0,
                summary: CompactString::from_str("empty CrateSet (0 crates matched)"),
                exit_code: None,
            },
        );
        return Ok(());
    }
    let crates_count = i64::try_from(spec.packages.len()).unwrap_or(i64::MAX);
    let mode_label = CompactString::from_str(spec.emit.cli_str());
    let exec = ctx.host.execute_build(&spec);
    *ctx.actions_dispatched += 1;
    if !exec.ok {
        *ctx.all_actions_ok = false;
    }
    ctx.action_log.push(
        ActionLogRow {
            action: CompactString::from_str("build"),
            status: CompactString::from_str(if exec.ok { "ok" } else { "failed" }),
            crates_count,
            mode: mode_label,
            wall_ms: exec.wall_ms,
            summary: exec.summary,
            exit_code: Some(exec.exit_code),
        },
    );
    Ok(())
}

fn dispatch_test_batch<H: PipelineHost>(
    cs: &CrateSet,
    opt_rec: Option<&PipelineValue>,
    ctx: &mut EvalCtx<'_, H>,
) -> Result<(), PipelineError> using alloc: Alloc<'_> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`.test(...)` cannot be called inside a pure predicate or fixpoint step",
        ));
    }
    let spec = build_test_spec_from_value(cs, ctx.catalog, opt_rec)?;
    if ctx.short_circuit_skip || !*ctx.all_actions_ok {
        return Ok(());
    }
    if cs.is_empty() {
        ctx.action_log.push(
            ActionLogRow {
                action: CompactString::from_str("test"),
                status: CompactString::from_str("skipped"),
                crates_count: 0,
                mode: CompactString::from_str("empty"),
                wall_ms: 0,
                summary: CompactString::from_str("empty CrateSet (0 crates matched)"),
                exit_code: None,
            },
        );
        return Ok(());
    }
    let crates_count = i64::try_from(spec.packages.len()).unwrap_or(i64::MAX);
    let mode_label = match &spec.filter {
        Some(f) => CompactString::from_str(f.as_str()),
        None => CompactString::from_str("all"),
    };
    let exec = ctx.host.execute_test(&spec);
    *ctx.actions_dispatched += 1;
    if !exec.ok {
        *ctx.all_actions_ok = false;
    }
    ctx.action_log.push(
        ActionLogRow {
            action: CompactString::from_str("test"),
            status: CompactString::from_str(if exec.ok { "ok" } else { "failed" }),
            crates_count,
            mode: mode_label,
            wall_ms: exec.wall_ms,
            summary: exec.summary,
            exit_code: Some(exec.exit_code),
        },
    );
    Ok(())
}

fn worker_count(value: &PipelineValue) -> Result<u32, PipelineError> using alloc: Alloc<'_> {
    let invalid = || PipelineError::new_in("`workers` must be an integer >= 1 within u32 range");
    let PipelineValue::Int(n @ 1..) = value else { return Err(invalid()) };
    u32::try_from(*n).map_err(|_| invalid())
}

fn build_spec_from_value<'a>(
    cs: &CrateSet,
    catalog: &WorkspaceCatalog,
    opt_rec: Option<&PipelineValue>,
) -> Result<BuildSpec<Alloc<'a>>, PipelineError> using alloc: Alloc<'a> {
    let mut spec = BuildSpec::default_in(alloc);
    for &idx in cs.indices() {
        let krate = catalog.get(idx).ok_or_else(|| {
            PipelineError::new_in("stale CrateSet index outside the current workspace")
        })?;
        spec.packages.push(DataString::from_str_in(krate.name.as_str(), alloc));
    }
    let Some(val) = opt_rec else {
        return Ok(spec);
    };
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in(
            "`.build(...)` expects a record `.{ emit: ..., profile: ... }` or `BuildSpec { ... }`",
        ));
    };
    if type_tag.as_ref().is_some_and(|tag| tag.as_str() != "BuildSpec") {
        return Err(PipelineError::new_in(
            "`.build(...)` expects an untagged record `.{ ... }` or `BuildSpec { ... }`",
        ));
    }

    // Pass 1: parse `profile` first so `emit: Standalone` resolves its default `LinkMode`.
    for f in fields.iter() {
        if f.key.as_str() == "profile" {
            let PipelineValue::Text(ref s) = f.value else {
                return Err(PipelineError::new_in("`profile` must be `Dev` or `Release`"));
            };
            spec.profile = Profile::parse(s.as_str()).ok_or_else(|| {
                PipelineError::new_in("invalid `profile` (valid: `Dev`/`\"dev\"`, `Release`/`\"release\"`)")
            })?;
        }
    }

    // Pass 2: validate and apply every field strictly (unknown keys refused!).
    for f in fields.iter() {
        match f.key.as_str() {
            "profile" => {}
            "emit" => {
                spec.emit = decode_emit_from_pipeline_value(&f.value, spec.profile)?;
            }
            "bin" => {
                spec.bin = if let PipelineValue::Text(s) = &f.value {
                    Some(DataString::from_str_in(s.as_str(), alloc))
                } else if matches!(&f.value, PipelineValue::Null) {
                    None
                } else {
                    return Err(PipelineError::new_in("`bin` must be a string"));
                };
            }
            "out" => {
                spec.out = if let PipelineValue::Text(s) = &f.value {
                    Some(DataString::from_str_in(s.as_str(), alloc))
                } else if matches!(&f.value, PipelineValue::Null) {
                    None
                } else {
                    return Err(PipelineError::new_in("`out` must be a string"));
                };
            }
            "out_dir" => {
                spec.out_dir = if let PipelineValue::Text(s) = &f.value {
                    Some(DataString::from_str_in(s.as_str(), alloc))
                } else if matches!(&f.value, PipelineValue::Null) {
                    None
                } else {
                    return Err(PipelineError::new_in("`out_dir` must be a string"));
                };
            }
            "pgo_profile" => {
                spec.pgo_profile = if let PipelineValue::Text(s) = &f.value {
                    Some(DataString::from_str_in(s.as_str(), alloc))
                } else if matches!(&f.value, PipelineValue::Null) {
                    None
                } else {
                    return Err(PipelineError::new_in("`pgo_profile` must be a string"));
                };
            }
            "targets" => {
                let PipelineValue::List(items) = &f.value else {
                    return Err(PipelineError::new_in("`targets` must be a list of target triples"));
                };
                for it in items.iter() {
                    let PipelineValue::Text(s) = it else {
                        return Err(PipelineError::new_in("`targets` entries must be strings"));
                    };
                    spec.targets.push(DataString::from_str_in(s.as_str(), alloc));
                }
            }
            "opt_all" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`opt_all` must be a boolean"));
                };
                spec.opt_all = b;
            }
            "allow_unsafe" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`allow_unsafe` must be a boolean"));
                };
                spec.allow_unsafe = b;
            }
            "workers" => {
                spec.workers = Some(worker_count(&f.value)?);
            }
            "stats" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`stats` must be a boolean"));
                };
                spec.debug.stats = b;
            }
            unknown => {
                let mut msg = CompactString::from_str("unknown BuildSpec field `");
                msg.push_str(unknown);
                msg.push_str(
                    "` (known: emit, profile, bin, targets, out, out_dir, pgo_profile, opt_all, allow_unsafe, workers, stats)",
                );
                return Err(PipelineError { message: msg });
            }
        }
    }

    if let Err(msg) = spec.validate() {
        return Err(PipelineError::new_in(msg));
    }
    Ok(spec)
}

fn decode_emit_from_pipeline_value(
    val: &PipelineValue,
    profile: Profile,
) -> Result<EmitMode, PipelineError> using alloc: Alloc<'_> {
    match val {
        PipelineValue::Text(s) => {
            EmitMode::parse_cli_shorthand(s.as_str(), profile).map_err(|e| PipelineError::new_in(e))
        }
        PipelineValue::Record { type_tag, fields } => {
            let tag_is_standalone = type_tag.as_ref().is_some_and(|t| t.as_str() == "Standalone");
            if type_tag.is_some() && !tag_is_standalone {
                return Err(PipelineError::new_in(
                    "invalid `emit` record tag (expected `Standalone { link: Full | Incremental }`)",
                ));
            }
            let kind_field = fields.iter().find(|f| f.key.as_str() == "kind");
            let kind_is_standalone = match kind_field {
                Some(kf) => matches!(&kf.value, PipelineValue::Text(s) if s.as_str() == "standalone"),
                None => false,
            };
            if kind_field.is_some() && !kind_is_standalone {
                return Err(PipelineError::new_in(
                    "invalid `emit` record `kind` (expected `\"standalone\"`)",
                ));
            }
            if !tag_is_standalone && !kind_is_standalone {
                return Err(PipelineError::new_in(
                    "invalid `emit` record (expected `Jit`, `Precompiled`, `Bundle`, or `Standalone { link: Full | Incremental, lto: Thin | Full }`)",
                ));
            }
            let mut link = LinkMode::default_for_profile(profile);
            let mut lto = LtoMode::Thin;
            for f in fields.iter() {
                match f.key.as_str() {
                    "kind" => {}
                    "link" => {
                        let PipelineValue::Text(ref ls) = f.value else {
                            return Err(PipelineError::new_in("`Standalone.link` must be `Full` or `Incremental`"));
                        };
                        link = LinkMode::parse(ls.as_str()).ok_or_else(|| {
                            PipelineError::new_in("invalid `link` mode (valid: `Full`, `Incremental`)")
                        })?;
                    }
                    "lto" => {
                        let PipelineValue::Text(ref ls) = f.value else {
                            return Err(PipelineError::new_in("`Standalone.lto` must be `Thin` or `Full`"));
                        };
                        lto = LtoMode::parse(ls.as_str()).ok_or_else(|| {
                            PipelineError::new_in("invalid `lto` mode (valid: `Thin`, `Full`)")
                        })?;
                    }
                    unknown => {
                        let mut msg = CompactString::from_str("unknown Standalone field `");
                        msg.push_str(unknown);
                        msg.push_str("` (known: link, lto)");
                        return Err(PipelineError { message: msg });
                    }
                }
            }
            Ok(EmitMode::Standalone { link, lto })
        }
        PipelineValue::Null | PipelineValue::Bool(_) | PipelineValue::Int(_) | PipelineValue::Float(_)
        | PipelineValue::List(_) | PipelineValue::CrateSet(_) | PipelineValue::Table(_)
        | PipelineValue::Closure(_) | PipelineValue::EphemeralHandle { .. } => Err(PipelineError::new_in(
            "`emit` must be `Jit`, `Precompiled`, `Bundle`, or `Standalone { link: Full | Incremental, lto: Thin | Full }`",
        )),
    }
}

fn build_test_spec_from_value<'a>(
    cs: &CrateSet,
    catalog: &WorkspaceCatalog,
    opt_rec: Option<&PipelineValue>,
) -> Result<TestSpec<Alloc<'a>>, PipelineError> using alloc: Alloc<'a> {
    let mut spec = TestSpec::default_in(alloc);
    for &idx in cs.indices() {
        let krate = catalog.get(idx).ok_or_else(|| {
            PipelineError::new_in("stale CrateSet index outside the current workspace")
        })?;
        spec.packages.push(DataString::from_str_in(krate.name.as_str(), alloc));
    }
    let Some(val) = opt_rec else {
        return Ok(spec);
    };
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in(
            "`.test(...)` expects a record `.{ filter: \"...\", workers: ... }` or `TestSpec { ... }`",
        ));
    };
    if type_tag.as_ref().is_some_and(|tag| tag.as_str() != "TestSpec") {
        return Err(PipelineError::new_in(
            "`.test(...)` expects an untagged record `.{ ... }` or `TestSpec { ... }`",
        ));
    }
    for f in fields.iter() {
        match f.key.as_str() {
            "filter" => {
                spec.filter = if let PipelineValue::Text(s) = &f.value {
                    blaze_api::validate_test_filter(s.as_str())
                        .map_err(|msg| PipelineError::new_in(msg))?;
                    Some(DataString::from_str_in(s.as_str(), alloc))
                } else if matches!(&f.value, PipelineValue::Null) {
                    None
                } else {
                    return Err(PipelineError::new_in("`filter` must be a string"));
                };
            }
            "workers" => {
                spec.workers = Some(worker_count(&f.value)?);
            }
            "lib" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`lib` must be a boolean"));
                };
                spec.lib = b;
            }
            "doc" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`doc` must be a boolean"));
                };
                spec.doc = b;
            }
            "fail_fast" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`fail_fast` must be a boolean"));
                };
                spec.fail_fast = Some(b);
            }
            "allow_unsafe" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`allow_unsafe` must be a boolean"));
                };
                spec.allow_unsafe = b;
            }
            "stats" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`stats` must be a boolean"));
                };
                spec.debug.stats = b;
            }
            unknown => {
                let mut msg = CompactString::from_str("unknown TestSpec field `");
                msg.push_str(unknown);
                msg.push_str(
                    "` (known: filter, workers, lib, doc, fail_fast, allow_unsafe, stats)",
                );
                return Err(PipelineError { message: msg });
            }
        }
    }
    Ok(spec)
}

fn build_check_spec_from_value<'a>(
    cs: &CrateSet,
    catalog: &WorkspaceCatalog,
    opt_rec: Option<&PipelineValue>,
) -> Result<CheckSpec<Alloc<'a>>, PipelineError> using alloc: Alloc<'a> {
    let mut spec = CheckSpec::default_in(alloc);
    for &idx in cs.indices() {
        let krate = catalog.get(idx).ok_or_else(|| {
            PipelineError::new_in("stale CrateSet index outside the current workspace")
        })?;
        spec.packages.push(DataString::from_str_in(krate.name.as_str(), alloc));
    }
    let Some(val) = opt_rec else {
        return Ok(spec);
    };
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in("`.check(...)` expects a record `.{ ... }`"));
    };
    if type_tag.as_ref().is_some_and(|tag| tag.as_str() != "CheckSpec") {
        return Err(PipelineError::new_in(
            "`.check(...)` expects an untagged record `.{ ... }` or `CheckSpec { ... }`",
        ));
    }
    for f in fields.iter() {
        match f.key.as_str() {
            "targets" => {
                let PipelineValue::List(items) = &f.value else {
                    return Err(PipelineError::new_in("`targets` must be a list of target triples"));
                };
                for it in items.iter() {
                    let PipelineValue::Text(s) = it else {
                        return Err(PipelineError::new_in("`targets` entries must be strings"));
                    };
                    blaze_api::validate_target_entry(s.as_str())
                        .map_err(|msg| PipelineError::new_in(msg))?;
                    spec.targets.push(DataString::from_str_in(s.as_str(), alloc));
                }
            }
            "verify" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`verify` must be a boolean"));
                };
                spec.verify = Some(b);
            }
            "certify" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`certify` must be a boolean"));
                };
                spec.certify = b;
            }
            "matrix" => {
                let PipelineValue::Text(s) = &f.value else {
                    return Err(PipelineError::new_in(
                        "`matrix` must be `Default` or `AllCfgs`",
                    ));
                };
                spec.matrix = CfgMatrixMode::parse(s.as_str()).ok_or_else(|| {
                    PipelineError::new_in(
                        "invalid `matrix` mode (valid: `Default`/`\"default\"`, `AllCfgs`/`\"all_cfgs\"`)",
                    )
                })?;
            }
            "allow_unsafe" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`allow_unsafe` must be a boolean"));
                };
                spec.allow_unsafe = b;
            }
            "workers" => {
                spec.workers = Some(worker_count(&f.value)?);
            }
            "stats" => {
                let PipelineValue::Bool(b) = f.value else {
                    return Err(PipelineError::new_in("`stats` must be a boolean"));
                };
                spec.debug.stats = b;
            }
            unknown => {
                let mut msg = CompactString::from_str("unknown CheckSpec field `");
                msg.push_str(unknown);
                msg.push_str(
                    "` (known: targets, verify, certify, matrix, allow_unsafe, workers, stats)",
                );
                return Err(PipelineError { message: msg });
            }
        }
    }
    Ok(spec)
}

// ---------------------------------------------------------------------------
// Orthogonal `.blzrepl` v1 session persistence (file-backed first, Rule 51)
// ---------------------------------------------------------------------------

/// Result of restoring a `.blzrepl` persistent session snapshot.
#[blaze::linear]
pub struct RestoredSession {
    pub edition: ReplEdition,
    pub turn: u64,
    pub workspace_fingerprint: [u8; 32],
    pub fingerprint_matched: bool,
    pub env: PipelineEnv,
}

impl RestoredSession {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.env.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for RestoredSession {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Telemetry returned by [`encode_session_snapshot_json`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SnapshotSaveStats {
    pub persisted_bindings: usize,
    /// Whole bindings omitted because they cannot be restored, including stale or oversized values.
    pub skipped_ephemeral: usize,
}

/// Serialize persistent bindings (`CrateSet`, `Table`, `Record`, `Scalar`, `Closure::Ast`, and
/// relocatable `CompiledClosureRef`) to a deterministic `BLZREPL1` JSON snapshot.
///
/// Explicitly skips [`PipelineValue::EphemeralHandle`] bindings (reporting the skipped count) so
/// non-persistent OS/runtime handles NEVER corrupt the `.blzrepl` file.
pub fn encode_session_snapshot_json(
    env: &PipelineEnv,
    catalog: &WorkspaceCatalog,
    edition: ReplEdition,
    turn: u64,
) -> (CompactString, SnapshotSaveStats) using alloc: Alloc<'_> {
    let mut root = Map::new_in(alloc);
    put_str(&mut root, "magic", SNAPSHOT_MAGIC, &alloc);
    root.insert(
        DataString::from_str_in("version", alloc),
        Value::Int(Int::from_u64(u64::from(SNAPSHOT_VERSION))),
    );
    put_str(&mut root, "edition", edition.as_str(), &alloc);
    root.insert(DataString::from_str_in("turn", alloc), Value::Int(Int::from_u64(turn)));
    let fp = catalog.fingerprint();
    let fp_hex = blaze_hex::encode_array::<32, 64>(&fp);
    if let Ok(fp_str) = core::str::from_utf8(&fp_hex) {
        put_str(&mut root, "workspace_fingerprint", fp_str, &alloc);
    }

    let mut persisted_bindings = 0usize;
    let mut skipped_ephemeral = 0usize;
    let mut binding_list = DataVec::new_in(alloc);
    let mut remaining = MAX_PIPELINE_BYTES;
    for b in env.bindings() {
        // Public PipelineEnv::set also accepts host values. Check depth before
        // recursive persistence checks and commit the budget only on success.
        let mut next = remaining;
        if persisted_bindings >= MAX_PIPELINE_BINDINGS
            || !charge_binding(b.name.as_str(), &b.value, &mut next, catalog)
            || !b.value.is_persistent()
        {
            skipped_ephemeral += 1;
            continue;
        }
        let Some(encoded) = encode_pipeline_value(&b.value, catalog, 0) else {
            skipped_ephemeral += 1;
            continue;
        };
        remaining = next;
        let mut bm = Map::with_capacity_in(2, alloc);
        put_str(&mut bm, "name", b.name.as_str(), &alloc);
        bm.insert(
            DataString::from_str_in("value", alloc),
            encoded,
        );
        binding_list.push(Value::Map(bm));
        persisted_bindings += 1;
    }
    root.insert(DataString::from_str_in("bindings", alloc), Value::List(binding_list));

    let text = match to_string_in(&Value::Map(root), JsonWriteOptions::COMPACT, alloc) {
        Ok(s) => CompactString::from_str(s.as_str()),
        Err(_) => {
            // Never report a successful save or emit a restorable partial snapshot.
            persisted_bindings = 0;
            skipped_ephemeral = env.bindings().len();
            CompactString::from_str(r#"{"error":"failed to encode BLZREPL1 snapshot"}"#)
        }
    };
    (text, SnapshotSaveStats { persisted_bindings, skipped_ephemeral })
}

/// Strictly decode a `BLZREPL1` `.blzrepl` snapshot against the current `catalog`, re-resolving
/// `CrateSet` package names into deterministic topological order and restoring all pure values
/// and relocatable closures.
pub fn decode_session_snapshot_json(
    json: &str,
    catalog: &WorkspaceCatalog,
) -> Result<RestoredSession, PipelineError> using alloc: Alloc<'_> {
    if json.len() > crate::MAX_SESSION_FRAME_BYTES {
        return Err(PipelineError::new_in("session snapshot exceeds 4 MiB"));
    }
    let val = read_in(json.as_bytes(), JsonLimits::SHIPPED, alloc).map_err(|err| {
        let message = blaze_own::format_in!(alloc, "corrupt `.blzrepl` snapshot: {err}");
        PipelineError::new_in(message.as_str())
    })?;
    let cursor = Cursor::root(&val, alloc);

    let mut built_snapshot: Option<(ReplEdition, u64, [u8; 32], PipelineEnv)> = None;
    let parsed: Result<(), ShapeError<Alloc<'_>>> = cursor.fields(|f| {
        let magic: DataString<Alloc<'_>> = f.take("magic")?;
        if magic.as_str() != SNAPSHOT_MAGIC {
            return Err(f.cursor("magic")?.invalid("BLZREPL1.magic", &"unsupported snapshot magic"));
        }
        let version: u32 = f.take("version")?;
        if version != SNAPSHOT_VERSION {
            return Err(
                f.cursor("version")?.invalid("BLZREPL1.version", &"unsupported snapshot version"),
            );
        }
        let edition: ReplEdition = f.take("edition")?;
        let turn: u64 = f.take("turn")?;
        let fp_str: DataString<Alloc<'_>> = f.take("workspace_fingerprint")?;
        let fp = decode_hex_32(fp_str.as_str()).ok_or_else(|| {
            cursor.invalid("workspace_fingerprint", &"expected 64 lowercase hex chars")
        })?;

        let b_cursor = f.cursor("bindings")?;
        let items = b_cursor.list()?;
        if items.len() > MAX_PIPELINE_BINDINGS {
            return Err(b_cursor.invalid("bindings", &"too many pipeline bindings"));
        }
        let mut remaining = MAX_PIPELINE_BYTES;
        let mut env = PipelineEnv::new();
        let mut names = BTreeSet::new();
        for item_val in items.iter() {
            let ic = Cursor::root(item_val, alloc);
            let mut built_entry: Option<(&str, PipelineValue)> = None;
            let entry_res: Result<(), ShapeError<Alloc<'_>>> = ic.fields(|ef| {
                let name = ef.cursor("name")?.text()?;
                let vc = ef.cursor("value")?;
                let pv = decode_pipeline_value(&vc, catalog, 0)?;
                if let Some((_, old_pv)) = replace_linear(&mut built_entry, Some((name, pv))) {
                    old_pv.free();
                }
                Ok(())
            });
            match entry_res {
                Ok(()) => {
                    let Some((name, pv)) = built_entry else {
                        names.free();
                        env.free();
                        return Err(ic.invalid("bindings", &"missing binding entry"));
                    };
                    if !charge_binding(name, &pv, &mut remaining, catalog) {
                        pv.free();
                        names.free();
                        env.free();
                        return Err(ic.invalid(
                            "bindings",
                            &"invalid binding name or closure source, or pipeline value size or depth limit exceeded",
                        ));
                    }
                    if !names.insert(name) {
                        pv.free();
                        names.free();
                        env.free();
                        return Err(ic.invalid("bindings", &"duplicate binding name in snapshot"));
                    }
                    env.bindings.push(PipelineBinding {
                        name: CompactString::from_str(name),
                        value: pv,
                    });
                }
                Err(err) => {
                    if let Some((_, pv)) = built_entry {
                        pv.free();
                    }
                    names.free();
                    env.free();
                    return Err(err);
                }
            }
        }
        names.free();
        if let Some((_, _, _, old_env)) =
            replace_linear(&mut built_snapshot, Some((edition, turn, fp, env)))
        {
            old_env.free();
        }
        Ok(())
    });

    match parsed {
        Ok(()) => {
            let (edition, turn, workspace_fingerprint, env) = built_snapshot
                .ok_or_else(|| PipelineError::new_in("missing session snapshot"))?;
            Ok(RestoredSession {
                edition,
                turn,
                workspace_fingerprint,
                fingerprint_matched: workspace_fingerprint == catalog.fingerprint(),
                env,
            })
        }
        Err(err) => {
            if let Some((_, _, _, env)) = built_snapshot {
                env.free();
            }
            let mut msg = CompactString::from_str("invalid `.blzrepl` snapshot: ");
            let rendered = blaze_own::format_in!(alloc, "{err}");
            msg.push_str(rendered.as_str());
            Err(PipelineError { message: msg })
        }
    }
}

fn encode_pipeline_value<'a>(
    val: &PipelineValue,
    catalog: &WorkspaceCatalog,
    depth: usize,
) -> Option<Value<Alloc<'a>>> using alloc: Alloc<'a> {
    if depth >= MAX_PIPELINE_DEPTH {
        return None;
    }
    let mut m = Map::new_in(alloc.clone());
    match val {
        PipelineValue::Null => {
            put_str(&mut m, "kind", "null", &alloc);
        }
        PipelineValue::Bool(b) => {
            put_str(&mut m, "kind", "bool", &alloc);
            m.insert(DataString::from_str_in("v", alloc), Value::Bool(*b));
        }
        PipelineValue::Int(n) => {
            put_str(&mut m, "kind", "int", &alloc);
            m.insert(DataString::from_str_in("v", alloc), Value::Int(Int::from_i64(*n)));
        }
        PipelineValue::Float(n) => {
            put_str(&mut m, "kind", "float", &alloc);
            m.insert(
                DataString::from_str_in("v", alloc),
                Value::Float(*n),
            );
        }
        PipelineValue::Text(s) => {
            put_str(&mut m, "kind", "text", &alloc);
            put_str(&mut m, "v", s.as_str(), &alloc);
        }
        PipelineValue::List(items) => {
            put_str(&mut m, "kind", "list", &alloc);
            let mut list = DataVec::with_capacity_in(items.len().min(MAX_PREALLOC), alloc.clone());
            for item in items.iter() {
                list.push(encode_pipeline_value(item, catalog, depth + 1)?);
            }
            m.insert(DataString::from_str_in("items", alloc), Value::List(list));
        }
        PipelineValue::Record { type_tag, fields } => {
            put_str(&mut m, "kind", "record", &alloc);
            if let Some(tag) = type_tag {
                put_str(&mut m, "type_tag", tag.as_str(), &alloc);
            }
            let mut flist = DataVec::with_capacity_in(fields.len().min(MAX_PREALLOC), alloc.clone());
            for f in fields.iter() {
                let mut fm = Map::with_capacity_in(2, alloc.clone());
                put_str(&mut fm, "k", f.key.as_str(), &alloc);
                fm.insert(
                    DataString::from_str_in("v", alloc.clone()),
                    encode_pipeline_value(&f.value, catalog, depth + 1)?,
                );
                flist.push(Value::Map(fm));
            }
            m.insert(DataString::from_str_in("fields", alloc), Value::List(flist));
        }
        PipelineValue::CrateSet(cs) => {
            put_str(&mut m, "kind", "crate_set", &alloc);
            let mut names = DataVec::with_capacity_in(cs.len().min(MAX_PREALLOC), alloc.clone());
            for &idx in cs.indices() {
                let krate = catalog.get(idx)?;
                names.push(Value::Text(DataString::from_str_in(krate.name.as_str(), alloc.clone())));
            }
            m.insert(DataString::from_str_in("packages", alloc), Value::List(names));
        }
        PipelineValue::Table(tb) => {
            put_str(&mut m, "kind", "table", &alloc);
            let mut cols = DataVec::with_capacity_in(tb.columns.len().min(MAX_PREALLOC), alloc.clone());
            for c in tb.columns.iter() {
                cols.push(Value::Text(DataString::from_str_in(c.as_str(), alloc.clone())));
            }
            m.insert(DataString::from_str_in("columns", alloc.clone()), Value::List(cols));
            let mut rows = DataVec::with_capacity_in(tb.rows.len().min(MAX_PREALLOC), alloc.clone());
            for r in tb.rows.iter() {
                let mut row_vals = DataVec::with_capacity_in(r.len().min(MAX_PREALLOC), alloc.clone());
                for cell in r.iter() {
                    row_vals.push(cell.to_data_value(alloc.clone()));
                }
                rows.push(Value::List(row_vals));
            }
            m.insert(DataString::from_str_in("rows", alloc), Value::List(rows));
        }
        PipelineValue::Closure(cl) => {
            // Hosts can insert closures without parsing them. Skip the whole
            // binding if any nested body would prevent restoring the snapshot.
            match pipeline_tokens(cl.body_src.as_str()) {
                Ok(toks) => toks.free(),
                Err(err) => {
                    err.free();
                    return None;
                }
            }
            put_str(&mut m, "kind", "closure", &alloc);
            let mut params = DataVec::with_capacity_in(cl.params.len().min(MAX_PREALLOC), alloc.clone());
            for p in cl.params.iter() {
                params.push(Value::Text(DataString::from_str_in(p.as_str(), alloc.clone())));
            }
            m.insert(DataString::from_str_in("params", alloc.clone()), Value::List(params));
            put_str(&mut m, "body_src", cl.body_src.as_str(), &alloc);
            let mut caps = DataVec::with_capacity_in(cl.captures.len().min(MAX_PREALLOC), alloc.clone());
            for cap in cl.captures.iter() {
                let mut cm = Map::with_capacity_in(2, alloc.clone());
                put_str(&mut cm, "name", cap.name.as_str(), &alloc);
                cm.insert(
                    DataString::from_str_in("value", alloc.clone()),
                    encode_pipeline_value(&cap.value, catalog, depth + 1)?,
                );
                caps.push(Value::Map(cm));
            }
            m.insert(DataString::from_str_in("captures", alloc.clone()), Value::List(caps));
            let mut ucaps = DataVec::with_capacity_in(cl.using_caps.len().min(MAX_PREALLOC), alloc.clone());
            for u in cl.using_caps.iter() {
                ucaps.push(Value::Text(DataString::from_str_in(u.as_str(), alloc.clone())));
            }
            m.insert(DataString::from_str_in("using_caps", alloc.clone()), Value::List(ucaps));
            if let Some(comp) = &cl.compiled {
                let mut cm = Map::new_in(alloc.clone());
                let cid_hex = blaze_hex::encode_array::<32, 64>(&comp.code_id);
                if let Ok(cid_str) = core::str::from_utf8(&cid_hex) {
                    put_str(&mut cm, "code_id", cid_str, &alloc);
                }
                let env_hex = encode_hex_bytes(comp.env_bytes.as_slice(), alloc.clone())?;
                cm.insert(DataString::from_str_in("env_hex", alloc.clone()), Value::Text(env_hex));
                cm.insert(
                    DataString::from_str_in("base_offset", alloc.clone()),
                    Value::Int(Int::from_u64(comp.base_offset)),
                );
                let mut cucaps = DataVec::with_capacity_in(comp.using_caps.len().min(MAX_PREALLOC), alloc.clone());
                for u in comp.using_caps.iter() {
                    cucaps.push(Value::Text(DataString::from_str_in(u.as_str(), alloc.clone())));
                }
                cm.insert(DataString::from_str_in("using_caps", alloc.clone()), Value::List(cucaps));
                m.insert(DataString::from_str_in("compiled", alloc), Value::Map(cm));
            }
        }
        PipelineValue::EphemeralHandle { .. } => return None,
    }
    Some(Value::Map(m))
}

fn decode_pipeline_value<'a>(
    c: &Cursor<'_, '_, Alloc<'a>>,
    catalog: &WorkspaceCatalog,
    depth: usize,
) -> Result<PipelineValue, ShapeError<Alloc<'a>>> using alloc: Alloc<'a> {
    if depth >= MAX_PIPELINE_DEPTH {
        return Err(c.invalid("bindings", &"pipeline value depth limit exceeded"));
    }
    let mut built: Option<PipelineValue> = None;
    let res: Result<(), ShapeError<Alloc<'_>>> = c.fields(|f| {
        let val = match f.cursor("kind")?.one_of(&[
            "null",
            "bool",
            "int",
            "text",
            "list",
            "record",
            "crate_set",
            "table",
            "closure",
            "float",
        ])? {
            0 => PipelineValue::Null,
            1 => PipelineValue::Bool(f.cursor("v")?.bool()?),
            2 => PipelineValue::Int(f.take("v")?),
            9 => PipelineValue::Float(f.cursor("v")?.f64_or_int()?),
            3 => {
                let s: DataString<Alloc<'_>> = f.take("v")?;
                PipelineValue::Text(CompactString::from_str(s.as_str()))
            }
            4 => {
                let items = f.cursor("items")?.list()?;
                let mut out = CompactVec::with_capacity(items.len().min(MAX_PREALLOC));
                for item in items {
                    let ic = Cursor::root(item, alloc);
                    match decode_pipeline_value(&ic, catalog, depth + 1) {
                        Ok(v) => out.push(v),
                        Err(e) => {
                            out.drop_with_alloc_elems(alloc);
                            return Err(e);
                        }
                    }
                }
                PipelineValue::List(out)
            }
            5 => {
                let type_tag: Option<DataString<Alloc<'_>>> = f.take_opt("type_tag")?;
                let flist = f.cursor("fields")?.list()?;
                let mut fields: CompactVec<RecordField> =
                    CompactVec::with_capacity(flist.len().min(MAX_PREALLOC));
                let mut keys = BTreeSet::new();
                for item in flist {
                    let ic = Cursor::root(item, alloc);
                    let mut built_pair: Option<(&str, PipelineValue)> = None;
                    let pair = ic.fields(|ff| {
                        let k = ff.cursor("k")?.text()?;
                        let vc = ff.cursor("v")?;
                        let v = decode_pipeline_value(&vc, catalog, depth + 1)?;
                        if let Some((_, old_v)) = replace_linear(&mut built_pair, Some((k, v))) {
                            old_v.free();
                        }
                        Ok::<(), ShapeError<Alloc<'_>>>(())
                    });
                    match pair {
                        Ok(()) => {
                            let Some((k, v)) = built_pair else {
                                keys.free();
                                fields.drop_with_alloc_elems(alloc);
                                return Err(ic.invalid("record.fields", &"missing record field"));
                            };
                            if !keys.insert(k) {
                                v.free();
                                keys.free();
                                fields.drop_with_alloc_elems(alloc);
                                return Err(ic.invalid("record.fields", &"duplicate record field key"));
                            }
                            fields.push(
                                RecordField {
                                    key: CompactString::from_str(k),
                                    value: v,
                                },
                            );
                        }
                        Err(e) => {
                            if let Some((_, v)) = built_pair {
                                v.free();
                            }
                            keys.free();
                            fields.drop_with_alloc_elems(alloc);
                            return Err(e);
                        }
                    }
                }
                keys.free();
                PipelineValue::Record {
                    type_tag: type_tag.map(|t| CompactString::from_str(t.as_str())),
                    fields,
                }
            }
            6 => {
                let pkgs: DataVec<DataString<Alloc<'_>>, Alloc<'_>> = f.take("packages")?;
                if pkgs.len() > catalog.len() {
                    return Err(c.invalid("packages", &"unknown or duplicate crate in snapshot"));
                }
                let mut refs = CompactVec::with_capacity(pkgs.len().min(MAX_PREALLOC));
                for p in pkgs.iter() {
                    refs.push(p.as_str());
                }
                let cs = CrateSet::from_names(catalog, refs.as_slice());
                refs.free();
                if cs.len() != pkgs.len() {
                    cs.free();
                    return Err(c.invalid("packages", &"unknown or duplicate crate in snapshot"));
                }
                PipelineValue::CrateSet(cs)
            }
            7 => {
                // Validate and borrow all cursors BEFORE allocating linear columns/rows!
                let cols_v: DataVec<DataString<Alloc<'_>>, Alloc<'_>> = f.take("columns")?;
                let rows_v = f.cursor("rows")?.list()?;
                let mut names = BTreeSet::new();
                for col in cols_v.iter() {
                    if !names.insert(col.as_str()) {
                        names.free();
                        return Err(c.invalid("table.columns", &"duplicate column name"));
                    }
                }
                names.free();
                let mut columns = CompactVec::with_capacity(cols_v.len().min(MAX_PREALLOC));
                for col in cols_v.iter() {
                    columns.push(CompactString::from_str(col.as_str()));
                }
                let mut rows: CompactVec<CompactVec<CellValue>> =
                    CompactVec::with_capacity(rows_v.len().min(MAX_PREALLOC));
                for r in rows_v {
                    let Value::List(cells_v) = r else {
                        TableValue::new(columns, rows).free();
                        return Err(c.invalid("table.rows", &"each row must be a list"));
                    };
                    if cells_v.len() != columns.len() {
                        TableValue::new(columns, rows).free();
                        return Err(c.invalid("table.rows", &"row width must match column count"));
                    }
                    let mut row = CompactVec::with_capacity(cells_v.len().min(MAX_PREALLOC));
                    for cv in cells_v.iter() {
                        match value_to_cell(cv) {
                            Ok(cell) => row.push(cell),
                            Err(msg) => {
                                row.drop_with_alloc_elems(alloc);
                                TableValue::new(columns, rows).free();
                                return Err(c.invalid("table.rows", &msg));
                            }
                        }
                    }
                    rows.push(row);
                }
                PipelineValue::Table(TableValue::new(columns, rows))
            }
            8 => {
                // Validate all field cursors BEFORE allocating linear buffers (zero leak on `?`).
                let params_v: DataVec<DataString<Alloc<'_>>, Alloc<'_>> = f.take("params")?;
                let body_s: DataString<Alloc<'_>> = f.take("body_src")?;
                match pipeline_tokens(body_s.as_str()) {
                    Ok(toks) => toks.free(),
                    Err(err) => {
                        let cause = c.invalid("closure.body_src", &err);
                        err.free();
                        return Err(cause);
                    }
                }
                let cap_list_opt = match f.cursor_opt("captures")? {
                    Some(cc) => Some(cc.list()?),
                    None => None,
                };
                let using_v: DataVec<DataString<Alloc<'_>>, Alloc<'_>> = match f.cursor_opt("using_caps")? {
                    Some(uc) => uc.get()?,
                    None => DataVec::new_in(alloc),
                };
                let comp_cursor = f.cursor_opt("compiled")?;

                let mut params = CompactVec::with_capacity(params_v.len().min(MAX_PREALLOC));
                for p in params_v.iter() {
                    params.push(CompactString::from_str(p.as_str()));
                }
                let mut captures = CompactVec::new();
                if let Some(cap_list) = cap_list_opt {
                    for cap in cap_list {
                        let ic = Cursor::root(cap, alloc);
                        let mut built_cap: Option<(DataString<Alloc<'_>>, PipelineValue)> = None;
                        let pair = ic.fields(|cf| {
                            let name: DataString<Alloc<'_>> = cf.take("name")?;
                            let vc = cf.cursor("value")?;
                            let v = decode_pipeline_value(&vc, catalog, depth + 1)?;
                            if let Some((_, old_v)) =
                                replace_linear(&mut built_cap, Some((name, v)))
                            {
                                old_v.free();
                            }
                            Ok::<(), ShapeError<Alloc<'_>>>(())
                        });
                        match pair {
                            Ok(()) => {
                                let Some((name, value)) = built_cap else {
                                    params.drop_with_alloc_elems(alloc);
                                    captures.drop_with_alloc_elems(alloc);
                                    return Err(ic.invalid("captures", &"missing closure capture"));
                                };
                                captures.push(
                                    CapturedBinding {
                                        name: CompactString::from_str(name.as_str()),
                                        value,
                                    },
                                );
                            }
                            Err(e) => {
                                if let Some((_, v)) = built_cap {
                                    v.free();
                                }
                                params.drop_with_alloc_elems(alloc);
                                captures.drop_with_alloc_elems(alloc);
                                return Err(e);
                            }
                        }
                    }
                }
                let mut using_caps = CompactVec::with_capacity(using_v.len().min(MAX_PREALLOC));
                for u in using_v.iter() {
                    using_caps.push(CompactString::from_str(u.as_str()));
                }
                let compiled = if let Some(comp_c) = comp_cursor {
                    let mut built_comp: Option<CompiledClosureRef> = None;
                    let parsed_comp = comp_c.fields(|cf| {
                        let cid_s: DataString<Alloc<'_>> = cf.take("code_id")?;
                        let code_id = decode_hex_32(cid_s.as_str()).ok_or_else(|| {
                            comp_c.invalid("compiled.code_id", &"expected 64 hex chars")
                        })?;
                        let env_hex: DataString<Alloc<'_>> = cf.take("env_hex")?;
                        let base_offset: u64 = cf.take("base_offset")?;
                        let ulist: DataVec<DataString<Alloc<'_>>, Alloc<'_>> = cf.take("using_caps")?;
                        let Some(env_bytes) = decode_hex_bytes(env_hex.as_str()) else {
                            return Err(comp_c.invalid(
                                "compiled.env_hex",
                                &"expected even-length hex string",
                            ));
                        };
                        let mut cucaps = CompactVec::with_capacity(ulist.len().min(MAX_PREALLOC));
                        for u in ulist.iter() {
                            cucaps.push(CompactString::from_str(u.as_str()));
                        }
                        if let Some(old_comp) = replace_linear(
                            &mut built_comp,
                            Some(CompiledClosureRef {
                                code_id,
                                env_bytes,
                                base_offset,
                                using_caps: cucaps,
                            }),
                        ) {
                            old_comp.free();
                        }
                        Ok::<(), ShapeError<Alloc<'_>>>(())
                    });
                    match parsed_comp {
                        Ok(()) => {
                            let Some(comp) = built_comp else {
                                params.drop_with_alloc_elems(alloc);
                                captures.drop_with_alloc_elems(alloc);
                                using_caps.drop_with_alloc_elems(alloc);
                                return Err(comp_c.invalid("compiled", &"missing compiled closure"));
                            };
                            Some(comp)
                        }
                        Err(e) => {
                            if let Some(comp) = built_comp {
                                comp.free();
                            }
                            params.drop_with_alloc_elems(alloc);
                            captures.drop_with_alloc_elems(alloc);
                            using_caps.drop_with_alloc_elems(alloc);
                            return Err(e);
                        }
                    }
                } else {
                    None
                };
                PipelineValue::Closure(PersistedClosure {
                    params,
                    body_src: CompactString::from_str(body_s.as_str()),
                    captures,
                    using_caps,
                    compiled,
                })
            }
            _ => return Err(c.invalid("kind", &"unknown pipeline value kind")),
        };
        if let Some(old_val) = replace_linear(&mut built, Some(val)) {
            old_val.free();
        }
        Ok(())
    });
    match res {
        Ok(()) => built.ok_or_else(|| c.invalid("bindings", &"missing pipeline value")),
        Err(err) => {
            if let Some(v) = built {
                v.free();
            }
            Err(err)
        }
    }
}

fn value_to_cell<B: Allocator>(
    v: &Value<B>,
) -> Result<CellValue, &'static str> using alloc: Alloc<'_> {
    match v {
        Value::Null => Ok(CellValue::Null),
        Value::Bool(b) => Ok(CellValue::Bool(*b)),
        Value::Int(n) => match n.as_i64() {
            Some(i) => Ok(CellValue::Int(i)),
            None => Err("table cell integer out of i64 range"),
        },
        Value::Float(f) => Ok(CellValue::Float(*f)),
        Value::Text(s) => Ok(CellValue::Text(CompactString::from_str(s.as_str()))),
        Value::List(items) => {
            let mut out = CompactVec::with_capacity(items.len().min(MAX_PREALLOC));
            for it in items.iter() {
                if let Value::Text(s) = it {
                    out.push(CompactString::from_str(s.as_str()));
                } else {
                    out.drop_with_alloc_elems(alloc);
                    return Err("table cell list elements must be strings");
                }
            }
            Ok(CellValue::List(out))
        }
        Value::Map(_) | Value::Bytes(_) => Err("unsupported table cell value kind"),
    }
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn as_bool(
    v: &PipelineValue,
) -> Result<bool, PipelineError> using alloc: Alloc<'_> {
    let PipelineValue::Bool(b) = v else {
        let mut msg = CompactString::from_str("expected Bool, found ");
        msg.push_str(v.type_name());
        return Err(PipelineError { message: msg });
    };
    Ok(*b)
}

fn compare_pipeline_values(
    lhs: &PipelineValue,
    rhs: &PipelineValue,
    op: &str,
) -> Result<bool, PipelineError> using alloc: Alloc<'_> {
    match (lhs, rhs) {
        (PipelineValue::Bool(a), PipelineValue::Bool(b)) => match op {
            "==" => Ok(a == b),
            "!=" => Ok(a != b),
            _ => Err(PipelineError::new_in("ordered comparison not valid on Bool")),
        },
        (PipelineValue::Int(a), PipelineValue::Int(b)) => cmp_ord_op(a.cmp(b), op),
        (PipelineValue::Float(a), PipelineValue::Float(b)) => {
            cmp_ord_op(canonical_f64(*a).total_cmp(&canonical_f64(*b)), op)
        }
        (PipelineValue::Float(a), PipelineValue::Int(b)) => {
            cmp_ord_op(cmp_i64_f64(*b, canonical_f64(*a)).reverse(), op)
        }
        (PipelineValue::Int(a), PipelineValue::Float(b)) => {
            cmp_ord_op(cmp_i64_f64(*a, canonical_f64(*b)), op)
        }
        (PipelineValue::Text(a), PipelineValue::Text(b)) => cmp_ord_op(a.as_str().cmp(b.as_str()), op),
        (PipelineValue::Null, PipelineValue::Null) => match op {
            "==" => Ok(true),
            "!=" => Ok(false),
            _ => Err(PipelineError::new_in("ordered comparison not valid on Null")),
        },
        (
            PipelineValue::Null | PipelineValue::Bool(_) | PipelineValue::Int(_) | PipelineValue::Float(_)
            | PipelineValue::Text(_) | PipelineValue::List(_) | PipelineValue::Record { .. }
            | PipelineValue::CrateSet(_) | PipelineValue::Table(_) | PipelineValue::Closure(_)
            | PipelineValue::EphemeralHandle { .. },
            PipelineValue::Null | PipelineValue::Bool(_) | PipelineValue::Int(_) | PipelineValue::Float(_)
            | PipelineValue::Text(_) | PipelineValue::List(_) | PipelineValue::Record { .. }
            | PipelineValue::CrateSet(_) | PipelineValue::Table(_) | PipelineValue::Closure(_)
            | PipelineValue::EphemeralHandle { .. },
        ) => {
            if matches!(op, "==" | "!=")
                && (matches!(lhs, PipelineValue::Null) || matches!(rhs, PipelineValue::Null))
            {
                return Ok(op == "!=");
            }
            let mut msg = CompactString::from_str("cannot compare ");
            msg.push_str(lhs.type_name());
            msg.push_str(" and ");
            msg.push_str(rhs.type_name());
            Err(PipelineError { message: msg })
        }
    }
}

fn cmp_ord_op(ord: core::cmp::Ordering, op: &str) -> Result<bool, PipelineError> using alloc: Alloc<'_> {
    Ok(match op {
        "==" => ord == core::cmp::Ordering::Equal,
        "!=" => ord != core::cmp::Ordering::Equal,
        "<" => ord == core::cmp::Ordering::Less,
        "<=" => ord != core::cmp::Ordering::Greater,
        ">" => ord == core::cmp::Ordering::Greater,
        ">=" => ord != core::cmp::Ordering::Less,
        _ => return Err(PipelineError::new_in("invalid comparison operator")),
    })
}

fn parse_f64_literal(s: &str) -> Option<f64> using alloc: Alloc<'_> {
    let parsed = if s.contains('_') {
        let mut clean = CompactString::new();
        for ch in s.chars() {
            if ch != '_' {
                clean.push(ch);
            }
        }
        let parsed = clean.as_str().parse::<f64>();
        clean.free();
        parsed
    } else {
        s.parse::<f64>()
    };
    match parsed {
        Ok(value) if value.is_finite() => Some(value),
        Ok(_) | Err(_) => None,
    }
}

fn unescape_str_literal(
    lit: &str,
) -> Result<CompactString, PipelineError> using alloc: Alloc<'_> {
    let inner = lit.strip_prefix('"').and_then(|s| s.strip_suffix('"'))
        .ok_or_else(|| PipelineError::new_in("unterminated string literal"))?;
    let mut out = CompactString::new();
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => {
                    out.free();
                    return Err(PipelineError::new_in("unterminated string literal"));
                }
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

fn put_str<B: Allocator + Clone>(map: &mut Map<B>, key: &str, val: &str, alloc: &B) {
    map.insert(
        DataString::from_str_in(key, alloc.clone()),
        Value::Text(DataString::from_str_in(val, alloc.clone())),
    );
}

fn encode_hex_bytes<B: Allocator>(bytes: &[u8], alloc: B) -> Option<DataString<B>> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let len = bytes.len().checked_mul(2)?;
    if len > MAX_PIPELINE_BYTES {
        return None;
    }
    let mut out = DataString::with_capacity_in(len.min(MAX_PREALLOC), alloc);
    for &b in bytes {
        out.push(char::from(*HEX.get(usize::from(b >> 4))?));
        out.push(char::from(*HEX.get(usize::from(b & 0x0f))?));
    }
    Some(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn decode_hex_32(s: &str) -> Option<[u8; 32]> {
    let bytes = s.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (slot, pair) in out.iter_mut().zip(bytes.chunks_exact(2)) {
        let hi = hex_nibble(*pair.first()?)?;
        let lo = hex_nibble(*pair.last()?)?;
        *slot = (hi << 4) | lo;
    }
    Some(out)
}

fn decode_hex_bytes(
    s: &str,
) -> Option<CompactVec<u8>> using alloc: Alloc<'_> {
    let bytes = s.as_bytes();
    if bytes.len() % 2 != 0 {
        return None;
    }
    let mut out = CompactVec::with_capacity((bytes.len() / 2).min(MAX_PREALLOC));
    for chunk in bytes.chunks_exact(2) {
        let Some(hi) = chunk.first().copied().and_then(hex_nibble) else {
            out.free();
            return None;
        };
        let Some(lo) = chunk.last().copied().and_then(hex_nibble) else {
            out.free();
            return None;
        };
        out.push((hi << 4) | lo);
    }
    Some(out)
}
