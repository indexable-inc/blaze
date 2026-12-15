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
use core::marker::PhantomData;

use blaze_api::{
    BuildSpec, CfgMatrixMode, CheckSpec, EmitMode, LinkMode, LtoMode, Profile, TestSpec,
};
use blaze_data::{Cursor, Int, Map, ShapeError, Value};
use blaze_json::{
    Limits as JsonLimits, WriteOptions as JsonWriteOptions, read_in, to_string_in,
};
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, String, UnmanagedString, UnmanagedVec, Vec, replace_linear,
};

use crate::ReplEdition;
use crate::pipeline_data::{
    CellValue, CrateSet, OutputFormat, TableValue, WorkspaceCatalog, cmp_i64_f64, edges_table,
    fixpoint_crates, glob_match, push_f64, push_i64, reachable_from_edge, tarjan_sccs_table,
};
use crate::runs::{
    AbPairObs, AbRequest, DEFAULT_AB_SEED, KpiLedger, MAX_AB_PAIRS, RunTelemetry,
    analyze_ab_table, detect_changepoints_table, parse_kpis_table, parse_run_last_table,
    parse_run_spans_table, rank_bottlenecks_table,
};
use crate::syntax::{Tok, TokKind, tokenize};

/// Magic header for versioned `.blzrepl` persistent session snapshots.
pub const SNAPSHOT_MAGIC: &str = "BLZREPL1";
/// Current `.blzrepl` schema version.
pub const SNAPSHOT_VERSION: u32 = 1;

// ---------------------------------------------------------------------------
// Sans-IO Host Seam (capabilities injected at command edge, never ambient)
// ---------------------------------------------------------------------------

/// Result of one batched parallel action (`.check()`, `.build(...)`, or `.test(...)`).
#[blaze::linear]
pub struct ActionExecution<'id> {
    pub ok: bool,
    pub exit_code: i32,
    pub summary: UnmanagedString<'id>,
    pub wall_ms: u64,
}

impl<'id> ActionExecution<'id> {
    pub fn ok_in<A: Allocator>(
        summary: &str,
        wall_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        Self {
            ok: true,
            exit_code: 0,
            summary: UnmanagedString::from_str_in(alloc, summary),
            wall_ms,
        }
    }

    pub fn err_in<A: Allocator>(
        exit_code: i32,
        summary: &str,
        wall_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        Self {
            ok: false,
            exit_code,
            summary: UnmanagedString::from_str_in(alloc, summary),
            wall_ms,
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.summary.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ActionExecution<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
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
pub trait PipelineHost<'id, A: Allocator> {
    /// Resolve changed workspace-relative file paths (or crate names) since `git_ref` (`None` =
    /// dirty working tree).
    fn changed_files(
        &mut self,
        git_ref: Option<&str>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, UnmanagedString<'id>>, UnmanagedString<'id>>;

    /// Execute ONE parallel batched `check` covering `spec.packages`.
    fn execute_check(
        &mut self,
        spec: &CheckSpec<Alloc<'_>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> ActionExecution<'id>;

    /// Execute ONE parallel batched `build` covering `spec.packages`.
    fn execute_build(
        &mut self,
        spec: &BuildSpec<Alloc<'_>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> ActionExecution<'id>;

    /// Execute ONE parallel batched `test` covering `spec.packages`.
    fn execute_test(
        &mut self,
        spec: &TestSpec<Alloc<'_>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> ActionExecution<'id>;

    /// Inspect `$BLAZE_HOME` and store disk usage read-only, returning a typed [`TableValue`]
    /// (`path`, `kind`, `bytes`, `human`, `pct`, `records`, `reclaimable_bytes`), optionally
    /// carrying a pre-rendered `dust`-style TTY view when `format == OutputFormat::Tty`.
    fn store_usage(
        &mut self,
        query: &StoreUsageQuery,
        format: OutputFormat,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TableValue<'id>, UnmanagedString<'id>>;

    /// Load `.blaze/profile.txt`, `.blaze/start.txt`, and logical core count for `runs.last()`
    /// and `runs.spans()`.
    fn load_run_telemetry(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<RunTelemetry<'id>, UnmanagedString<'id>>;

    /// Load layered `tools/orc/kpis.tab` + `~/.blaze/orc/kpis.tab` for `runs.kpis(...)`.
    fn load_kpi_ledger(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<KpiLedger<'id>, UnmanagedString<'id>>;

    /// Execute randomized interleaved A/B pairs (`A, B, B, A, ...`) for `runs.ab(...)`, returning
    /// raw paired timing observations for pure sans-IO Bayes Factor `BF10` analysis.
    fn run_ab(
        &mut self,
        req: &AbRequest<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, AbPairObs>, UnmanagedString<'id>>;
}

// ---------------------------------------------------------------------------
// First-class Pipeline Values & Orthogonal Closure Persistence
// ---------------------------------------------------------------------------

/// One key-value field in a structural record literal (`.{ emit: Precompiled, profile: Release }`).
#[blaze::linear]
pub struct RecordField<'id> {
    pub key: UnmanagedString<'id>,
    pub value: PipelineValue<'id>,
}

impl<'id> RecordField<'id> {
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self { key: self.key.clone_in(alloc), value: self.value.clone_in(alloc) }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.key.free(alloc);
        self.value.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RecordField<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Captured pure value saved alongside a persisted closure.
#[blaze::linear]
pub struct CapturedBinding<'id> {
    pub name: UnmanagedString<'id>,
    pub value: PipelineValue<'id>,
}

impl<'id> CapturedBinding<'id> {
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self { name: self.name.clone_in(alloc), value: self.value.clone_in(alloc) }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.value.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CapturedBinding<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Relocatable compiled closure image persisted in `.blzrepl` (`CodeId` + base-relative
/// `env_bytes` + `using` capability descriptors kept strictly separate from ephemeral OS handles).
#[blaze::linear]
pub struct CompiledClosureRef<'id> {
    /// Content-addressed 32-byte `CodeId` of the compiled closure body in the Blaze store.
    pub code_id: [u8; 32],
    /// Relocatable captured environment bytes (base-relative offsets, zero raw host pointers).
    pub env_bytes: UnmanagedVec<'id, u8>,
    /// Base-relative entry offset within the `CodeId` slice.
    pub base_offset: u64,
    /// Declared `using` capability descriptors (e.g. `"fs:ro"`, `"clock"`) re-bound on resume.
    pub using_caps: UnmanagedVec<'id, UnmanagedString<'id>>,
}

impl<'id> CompiledClosureRef<'id> {
    pub fn new_in<A: Allocator>(
        code_id: [u8; 32],
        env_bytes: &[u8],
        base_offset: u64,
        using_caps: &[&str],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut bytes = UnmanagedVec::with_capacity_in(alloc, env_bytes.len());
        for &b in env_bytes {
            bytes.push(alloc, b);
        }
        let mut caps = UnmanagedVec::with_capacity_in(alloc, using_caps.len());
        for &c in using_caps {
            caps.push(alloc, UnmanagedString::from_str_in(alloc, c));
        }
        Self { code_id, env_bytes: bytes, base_offset, using_caps: caps }
    }

    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut env_bytes = UnmanagedVec::with_capacity_in(alloc, self.env_bytes.len());
        for &b in self.env_bytes.iter() {
            env_bytes.push(alloc, b);
        }
        let mut using_caps = UnmanagedVec::with_capacity_in(alloc, self.using_caps.len());
        for c in self.using_caps.iter() {
            using_caps.push(alloc, c.clone_in(alloc));
        }
        Self { code_id: self.code_id, env_bytes, base_offset: self.base_offset, using_caps }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.env_bytes.free(alloc);
        self.using_caps.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CompiledClosureRef<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Persistable closure value: interpreted AST lambda (with captured pure values + `using_caps`)
/// and/or relocatable compiled closure `(CodeId, env_bytes, base_offset, using_caps)`.
#[blaze::linear]
pub struct PersistedClosure<'id> {
    pub params: UnmanagedVec<'id, UnmanagedString<'id>>,
    pub body_src: UnmanagedString<'id>,
    pub captures: UnmanagedVec<'id, CapturedBinding<'id>>,
    pub using_caps: UnmanagedVec<'id, UnmanagedString<'id>>,
    pub compiled: Option<CompiledClosureRef<'id>>,
}

impl<'id> PersistedClosure<'id> {
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut params = UnmanagedVec::with_capacity_in(alloc, self.params.len());
        for p in self.params.iter() {
            params.push(alloc, p.clone_in(alloc));
        }
        let mut captures = UnmanagedVec::with_capacity_in(alloc, self.captures.len());
        for c in self.captures.iter() {
            captures.push(alloc, c.clone_in(alloc));
        }
        let mut using_caps = UnmanagedVec::with_capacity_in(alloc, self.using_caps.len());
        for u in self.using_caps.iter() {
            using_caps.push(alloc, u.clone_in(alloc));
        }
        Self {
            params,
            body_src: self.body_src.clone_in(alloc),
            captures,
            using_caps,
            compiled: self.compiled.as_ref().map(|c| c.clone_in(alloc)),
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.params.free_elements_with(alloc);
        self.body_src.free(alloc);
        self.captures.free_elements_with(alloc);
        self.using_caps.free_elements_with(alloc);
        self.compiled.drop_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PersistedClosure<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// First-class value inside `PipelineEnv` (zero stored allocator).
#[blaze::linear]
pub enum PipelineValue<'id> {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Text(UnmanagedString<'id>),
    List(UnmanagedVec<'id, PipelineValue<'id>>),
    /// Structural record `.{ k: v, ... }` or typed `BuildSpec`/`TestSpec`/`CheckSpec` map.
    Record {
        type_tag: Option<UnmanagedString<'id>>,
        fields: UnmanagedVec<'id, RecordField<'id>>,
    },
    /// Selected workspace crate set in deterministic topological order.
    CrateSet(CrateSet<'id>),
    /// Structured columnar table (`blaze-tab` / aligned TTY).
    Table(TableValue<'id>),
    /// Persistable closure (AST + optional relocatable `CompiledClosureRef`).
    Closure(PersistedClosure<'id>),
    /// Explicitly non-persistent live OS/runtime handle (e.g. in-flight build job, socket, fd).
    /// Skipped cleanly when writing `.blzrepl` so ephemeral handles NEVER corrupt persistence.
    EphemeralHandle {
        kind: UnmanagedString<'id>,
        label: UnmanagedString<'id>,
    },
}

impl<'id> PipelineValue<'id> {
    /// Whether this value can be orthogonally persisted into `.blzrepl`.
    pub fn is_persistent(&self) -> bool {
        match self {
            Self::EphemeralHandle { .. } => false,
            Self::List(items) => items.iter().all(Self::is_persistent),
            Self::Record { fields, .. } => fields.iter().all(|f| f.value.is_persistent()),
            Self::Closure(cl) => cl.captures.iter().all(|c| c.value.is_persistent()),
            Self::Null
            | Self::Bool(_)
            | Self::Int(_)
            | Self::Float(_)
            | Self::Text(_)
            | Self::CrateSet(_)
            | Self::Table(_) => true,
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

    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        match self {
            Self::Null => Self::Null,
            Self::Bool(b) => Self::Bool(*b),
            Self::Int(n) => Self::Int(*n),
            Self::Float(n) => Self::Float(*n),
            Self::Text(s) => Self::Text(s.clone_in(alloc)),
            Self::List(items) => {
                let mut out = UnmanagedVec::with_capacity_in(alloc, items.len());
                for item in items.iter() {
                    out.push(alloc, item.clone_in(alloc));
                }
                Self::List(out)
            }
            Self::Record { type_tag, fields } => {
                let mut out = UnmanagedVec::with_capacity_in(alloc, fields.len());
                for f in fields.iter() {
                    out.push(alloc, f.clone_in(alloc));
                }
                Self::Record {
                    type_tag: type_tag.as_ref().map(|t| t.clone_in(alloc)),
                    fields: out,
                }
            }
            Self::CrateSet(cs) => Self::CrateSet(cs.clone_in(alloc)),
            Self::Table(tb) => Self::Table(tb.clone_in(alloc)),
            Self::Closure(cl) => Self::Closure(cl.clone_in(alloc)),
            Self::EphemeralHandle { kind, label } => Self::EphemeralHandle {
                kind: kind.clone_in(alloc),
                label: label.clone_in(alloc),
            },
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::Null | Self::Bool(_) | Self::Int(_) | Self::Float(_) => {}
            Self::Text(s) => s.free(alloc),
            Self::List(items) => items.free_elements_with(alloc),
            Self::Record { type_tag, fields } => {
                type_tag.drop_with(alloc);
                fields.free_elements_with(alloc);
            }
            Self::CrateSet(cs) => cs.free(alloc),
            Self::Table(tb) => tb.free(alloc),
            Self::Closure(cl) => cl.free(alloc),
            Self::EphemeralHandle { kind, label } => {
                kind.free(alloc);
                label.free(alloc);
            }
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PipelineValue<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// One named binding inside [`PipelineEnv`].
#[blaze::linear]
pub struct PipelineBinding<'id> {
    pub name: UnmanagedString<'id>,
    pub value: PipelineValue<'id>,
}

impl<'id> PipelineBinding<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.value.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PipelineBinding<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Stateful cross-turn bindings for relational REPL pipelines (zero stored allocator).
#[blaze::linear]
pub struct PipelineEnv<'id> {
    bindings: UnmanagedVec<'id, PipelineBinding<'id>>,
}

impl<'id> PipelineEnv<'id> {
    pub const fn new() -> Self {
        Self { bindings: UnmanagedVec::new() }
    }

    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    pub fn bindings(&self) -> &[PipelineBinding<'id>] {
        self.bindings.as_slice()
    }

    pub fn get(&self, name: &str) -> Option<&PipelineValue<'id>> {
        self.bindings
            .iter()
            .find(|b| b.name.as_str() == name)
            .map(|b| &b.value)
    }

    pub fn set<A: Allocator>(
        &mut self,
        name: &str,
        value: PipelineValue<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        if let Some(pos) = self.bindings.iter().position(|b| b.name.as_str() == name) {
            let entry = PipelineBinding { name: UnmanagedString::from_str_in(alloc, name), value };
            let old = replace_linear(&mut self.bindings[pos], entry);
            old.free(alloc);
        } else {
            self.bindings.push(
                alloc,
                PipelineBinding { name: UnmanagedString::from_str_in(alloc, name), value },
            );
        }
    }

    pub fn clear<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) {
        while let Some(b) = self.bindings.pop() {
            b.free(alloc);
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.bindings.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PipelineEnv<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Typed pipeline error (zero stored allocator).
#[blaze::linear]
pub struct PipelineError<'id> {
    pub message: UnmanagedString<'id>,
}

impl<'id> PipelineError<'id> {
    pub fn new_in<A: Allocator>(msg: &str, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self { message: UnmanagedString::from_str_in(alloc, msg) }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.message.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PipelineError<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Display for PipelineError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message.as_str())
    }
}

impl fmt::Debug for PipelineError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PipelineError").field(&self.message.as_str()).finish()
    }
}

/// Outcome of evaluating one pipeline turn.
#[blaze::linear]
pub struct PipelineOutcome<'id> {
    pub ok: bool,
    pub rendered: UnmanagedString<'id>,
    pub actions_dispatched: u32,
    pub bound_name: Option<UnmanagedString<'id>>,
}

impl<'id> PipelineOutcome<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.rendered.free(alloc);
        self.bound_name.drop_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PipelineOutcome<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Debug for PipelineOutcome<'_> {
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
pub fn is_pipeline_snippet<A: Allocator>(
    raw: &str,
    env: &PipelineEnv<'_>,
    alloc: &BrandedAlloc<'_, A>,
) -> bool {
    let trimmed = raw.trim();
    if trimmed.is_empty() || (trimmed.starts_with(':') && !trimmed.starts_with("::")) {
        return false;
    }
    let toks = tokenize(trimmed, alloc);
    if toks.is_empty() {
        toks.free(alloc);
        return false;
    }
    let result = is_pipeline_tokens(toks.as_slice(), env);
    toks.free(alloc);
    result
}

fn is_pipeline_tokens(toks: &[Tok<'_>], env: &PipelineEnv<'_>) -> bool {
    let first = toks[0];
    if first.kind == TokKind::Ident {
        if matches!(first.text, "crates" | "edges" | "fixpoint" | "reachable_from") {
            return true;
        }
        if matches!(first.text, "store" | "runs")
            && toks.get(1).is_some_and(|t| t.kind == TokKind::Punct && t.text == ".")
        {
            return true;
        }
        if first.text == "let" {
            // `let <name> = <rhs>` where `<rhs>` starts with a pipeline root, `.{`, `|`, or
            // `BuildSpec`/`TestSpec`/`CheckSpec` or an existing pipeline variable.
            if let Some(eq_pos) = toks.iter().position(|t| t.kind == TokKind::Punct && t.text == "=")
                && eq_pos + 1 < toks.len()
            {
                let rhs = &toks[eq_pos + 1..];
                if rhs[0].kind == TokKind::Punct && rhs[0].text == "." && rhs.get(1).is_some_and(|t| t.text == "{") {
                    return true;
                }
                if rhs[0].kind == TokKind::Punct && rhs[0].text == "|" {
                    return true;
                }
                if rhs[0].kind == TokKind::Ident
                    && matches!(rhs[0].text, "BuildSpec" | "TestSpec" | "CheckSpec")
                {
                    return true;
                }
                return is_pipeline_tokens(rhs, env);
            }
            return false;
        }
        if env.get(first.text).is_some() {
            return true;
        }
    }
    false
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

    fn expect_delim<'id, A: Allocator>(
        &mut self,
        d: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), PipelineError<'id>> {
        if self.eat_punct(d) {
            Ok(())
        } else {
            let mut msg = UnmanagedString::from_str_in(alloc, "expected `");
            msg.push_str(alloc, d);
            msg.push(alloc, '`');
            if let Some(got) = self.peek() {
                msg.push_str(alloc, ", found `");
                msg.push_str(alloc, got.text);
                msg.push(alloc, '`');
            }
            Err(PipelineError { message: msg })
        }
    }
}

/// Evaluate one typed relational pipeline turn (`let x = ...;` or pipeline expression),
/// dispatching any `.check()` / `.build(...)` / `.test(...)` actions in ONE batched parallel
/// invocation per step and rendering in `format` (`Tab` for non-TTY/MCP, `Tty` for TTY).
pub fn eval_pipeline<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    raw: &str,
    catalog: &WorkspaceCatalog<'id>,
    env: &mut PipelineEnv<'id>,
    host: &mut H,
    format: OutputFormat,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineOutcome<'id>, PipelineError<'id>> {
    let trimmed = raw.trim().trim_end_matches(';').trim();
    let toks = tokenize(trimmed, alloc);
    if toks.is_empty() {
        toks.free(alloc);
        return Ok(PipelineOutcome {
            ok: true,
            rendered: UnmanagedString::new(),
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
            toks.free(alloc);
            return Err(PipelineError::new_in("expected identifier after `let`", alloc));
        };
        if !parser.eat_punct("=") {
            toks.free(alloc);
            return Err(PipelineError::new_in("expected `=` in `let` binding", alloc));
        }
        Some(id.text)
    } else {
        None
    };

    let mut action_log: UnmanagedVec<'id, ActionLogRow<'id>> = UnmanagedVec::new();
    let mut all_actions_ok = true;
    let mut actions_dispatched: u32 = 0;

    let mut ctx = EvalCtx {
        catalog,
        env,
        host,
        format,
        locals: UnmanagedVec::new(),
        action_log: &mut action_log,
        all_actions_ok: &mut all_actions_ok,
        actions_dispatched: &mut actions_dispatched,
        in_pure_callback: false,
        short_circuit_skip: false,
        _alloc: PhantomData,
    };

    let val_res = eval_expr(&mut parser, &mut ctx, alloc);
    ctx.locals.free_elements_with(alloc);

    let trailing = parser.peek();
    let bind_owned = bind_name.map(|s| UnmanagedString::from_str_in(alloc, s));
    toks.free(alloc);

    let val = match val_res {
        Ok(v) => v,
        Err(err) => {
            bind_owned.drop_with(alloc);
            action_log.free_elements_with(alloc);
            return Err(err);
        }
    };

    if let Some(extra) = trailing {
        let mut msg = UnmanagedString::from_str_in(alloc, "unexpected trailing token `");
        msg.push_str(alloc, extra.text);
        msg.push(alloc, '`');
        val.free(alloc);
        bind_owned.drop_with(alloc);
        action_log.free_elements_with(alloc);
        return Err(PipelineError { message: msg });
    }

    let rendered = if !action_log.is_empty() {
        let tbl = build_action_report_table(action_log.as_slice(), alloc);
        let out = tbl.render_in(format, alloc);
        tbl.free(alloc);
        out
    } else {
        render_pipeline_value(&val, catalog, format, alloc)
    };
    action_log.free_elements_with(alloc);

    if let Some(ref bname) = bind_owned {
        env.set(bname.as_str(), val, alloc);
    } else {
        val.free(alloc);
    }

    Ok(PipelineOutcome {
        ok: all_actions_ok,
        rendered,
        actions_dispatched,
        bound_name: bind_owned,
    })
}

#[blaze::linear]
struct ActionLogRow<'id> {
    action: UnmanagedString<'id>,
    status: UnmanagedString<'id>,
    crates_count: i64,
    mode: UnmanagedString<'id>,
    wall_ms: i64,
    summary: UnmanagedString<'id>,
}

impl<'id> ActionLogRow<'id> {
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.action.free(alloc);
        self.status.free(alloc);
        self.mode.free(alloc);
        self.summary.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ActionLogRow<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

fn build_action_report_table<'id, A: Allocator>(
    log: &[ActionLogRow<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> TableValue<'id> {
    let cols = ["action", "status", "crates", "mode", "wall_ms", "summary"];
    let mut columns = UnmanagedVec::with_capacity_in(alloc, cols.len());
    for c in cols {
        columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
    }
    let mut rows = UnmanagedVec::with_capacity_in(alloc, log.len());
    for entry in log {
        let mut row = UnmanagedVec::with_capacity_in(alloc, 6);
        row.push(alloc, CellValue::Text(entry.action.clone_in(alloc)));
        row.push(alloc, CellValue::Text(entry.status.clone_in(alloc)));
        row.push(alloc, CellValue::Int(entry.crates_count));
        row.push(alloc, CellValue::Text(entry.mode.clone_in(alloc)));
        row.push(alloc, CellValue::Int(entry.wall_ms));
        row.push(alloc, CellValue::Text(entry.summary.clone_in(alloc)));
        rows.push(alloc, row);
    }
    TableValue::new(columns, rows)
}

/// Render any [`PipelineValue`] into compact `blaze-tab` (non-TTY/MCP) or aligned TTY table.
pub fn render_pipeline_value<'id, A: Allocator + Clone>(
    val: &PipelineValue<'id>,
    catalog: &WorkspaceCatalog<'id>,
    format: OutputFormat,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    match val {
        PipelineValue::Null => UnmanagedString::from_str_in(alloc, "null"),
        PipelineValue::Bool(true) => UnmanagedString::from_str_in(alloc, "true"),
        PipelineValue::Bool(false) => UnmanagedString::from_str_in(alloc, "false"),
        PipelineValue::Int(n) => {
            let mut s = UnmanagedString::new();
            push_i64(&mut s, alloc, *n);
            s
        }
        PipelineValue::Float(n) => {
            let mut s = UnmanagedString::new();
            push_f64(&mut s, alloc, *n);
            s
        }
        PipelineValue::Text(s) => s.clone_in(alloc),
        PipelineValue::CrateSet(cs) => {
            let tbl = cs.to_table(catalog, alloc);
            let out = tbl.render_in(format, alloc);
            tbl.free(alloc);
            out
        }
        PipelineValue::Table(tb) => tb.render_in(format, alloc),
        PipelineValue::List(items) => {
            let mut out = UnmanagedString::from_str_in(alloc, "[");
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(alloc, ' ');
                }
                let s = render_pipeline_value(item, catalog, OutputFormat::Tab, alloc);
                out.push_str(alloc, s.as_str());
                s.free(alloc);
            }
            out.push(alloc, ']');
            out
        }
        PipelineValue::Record { type_tag, fields } => {
            let mut out = UnmanagedString::new();
            if let Some(tag) = type_tag {
                out.push_str(alloc, tag.as_str());
                out.push(alloc, ' ');
            }
            out.push(alloc, '{');
            for (i, f) in fields.iter().enumerate() {
                if i > 0 {
                    out.push(alloc, ' ');
                }
                out.push_str(alloc, f.key.as_str());
                out.push_str(alloc, ": ");
                let vs = render_pipeline_value(&f.value, catalog, OutputFormat::Tab, alloc);
                out.push_str(alloc, vs.as_str());
                vs.free(alloc);
            }
            out.push(alloc, '}');
            out
        }
        PipelineValue::Closure(cl) => {
            let mut out = UnmanagedString::from_str_in(alloc, "|");
            for (i, p) in cl.params.iter().enumerate() {
                if i > 0 {
                    out.push_str(alloc, ", ");
                }
                out.push_str(alloc, p.as_str());
            }
            out.push_str(alloc, "| ");
            out.push_str(alloc, cl.body_src.as_str());
            out
        }
        PipelineValue::EphemeralHandle { kind, label } => {
            let mut out = UnmanagedString::from_str_in(alloc, "<ephemeral ");
            out.push_str(alloc, kind.as_str());
            out.push(alloc, ':');
            out.push_str(alloc, label.as_str());
            out.push(alloc, '>');
            out
        }
    }
}

#[blaze::linear]
enum LocalValue<'id> {
    Pipeline(PipelineValue<'id>),
    CrateIdx(usize),
    TableRow {
        columns: UnmanagedVec<'id, UnmanagedString<'id>>,
        cells: UnmanagedVec<'id, CellValue<'id>>,
    },
}

impl<'id> LocalValue<'id> {
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::Pipeline(v) => v.free(alloc),
            Self::CrateIdx(_) => {}
            Self::TableRow { columns, cells } => {
                columns.free_elements_with(alloc);
                cells.free_elements_with(alloc);
            }
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for LocalValue<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

#[blaze::linear]
struct LocalBinding<'id> {
    name: UnmanagedString<'id>,
    value: LocalValue<'id>,
}

impl<'id> LocalBinding<'id> {
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.value.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for LocalBinding<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

struct EvalCtx<'a, 'id, A: Allocator, H: PipelineHost<'id, A>> {
    catalog: &'a WorkspaceCatalog<'id>,
    env: &'a PipelineEnv<'id>,
    host: &'a mut H,
    format: OutputFormat,
    locals: UnmanagedVec<'id, LocalBinding<'id>>,
    action_log: &'a mut UnmanagedVec<'id, ActionLogRow<'id>>,
    all_actions_ok: &'a mut bool,
    actions_dispatched: &'a mut u32,
    in_pure_callback: bool,
    short_circuit_skip: bool,
    _alloc: PhantomData<A>,
}

impl<'id, A: Allocator, H: PipelineHost<'id, A>> EvalCtx<'_, 'id, A, H> {
    fn lookup_local(&self, name: &str) -> Option<&LocalValue<'id>> {
        self.locals
            .iter()
            .rev()
            .find(|b| b.name.as_str() == name)
            .map(|b| &b.value)
    }

    fn push_local(
        &mut self,
        name: &str,
        value: LocalValue<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        self.locals.push(
            alloc,
            LocalBinding { name: UnmanagedString::from_str_in(alloc, name), value },
        );
    }

    fn pop_locals(&mut self, target_len: usize, alloc: &BrandedAlloc<'id, A>) {
        while self.locals.len() > target_len {
            if let Some(b) = self.locals.pop() {
                b.free(alloc);
            }
        }
    }
}

// Precedence ladder: `||` -> `&&` -> equality/comparison -> unary `!` -> postfix (`.`/`(...)`).
fn eval_expr<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    eval_or(p, ctx, alloc)
}

fn eval_or<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let mut lhs = eval_and(p, ctx, alloc)?;
    while p.eat_punct("||") {
        let lb = match as_bool(&lhs, alloc) {
            Ok(b) => b,
            Err(e) => {
                lhs.free(alloc);
                return Err(e);
            }
        };
        let prev_skip = ctx.short_circuit_skip;
        if lb {
            ctx.short_circuit_skip = true;
        }
        let rhs_res = eval_and(p, ctx, alloc);
        ctx.short_circuit_skip = prev_skip;
        let rhs = match rhs_res {
            Ok(v) => v,
            Err(e) => {
                lhs.free(alloc);
                return Err(e);
            }
        };
        if lb {
            lhs.free(alloc);
            rhs.free(alloc);
            lhs = PipelineValue::Bool(true);
            continue;
        }
        let rb = match as_bool(&rhs, alloc) {
            Ok(b) => b,
            Err(e) => {
                lhs.free(alloc);
                rhs.free(alloc);
                return Err(e);
            }
        };
        lhs.free(alloc);
        rhs.free(alloc);
        lhs = PipelineValue::Bool(rb);
    }
    Ok(lhs)
}

fn eval_and<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let mut lhs = eval_cmp(p, ctx, alloc)?;
    while p.eat_punct("&&") {
        let lb = match as_bool(&lhs, alloc) {
            Ok(b) => b,
            Err(e) => {
                lhs.free(alloc);
                return Err(e);
            }
        };
        let prev_skip = ctx.short_circuit_skip;
        if !lb {
            ctx.short_circuit_skip = true;
        }
        let rhs_res = eval_cmp(p, ctx, alloc);
        ctx.short_circuit_skip = prev_skip;
        let rhs = match rhs_res {
            Ok(v) => v,
            Err(e) => {
                lhs.free(alloc);
                return Err(e);
            }
        };
        if !lb {
            lhs.free(alloc);
            rhs.free(alloc);
            lhs = PipelineValue::Bool(false);
            continue;
        }
        let rb = match as_bool(&rhs, alloc) {
            Ok(b) => b,
            Err(e) => {
                lhs.free(alloc);
                rhs.free(alloc);
                return Err(e);
            }
        };
        lhs.free(alloc);
        rhs.free(alloc);
        lhs = PipelineValue::Bool(rb);
    }
    Ok(lhs)
}

fn eval_cmp<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let lhs = eval_unary(p, ctx, alloc)?;
    let op = match p.peek() {
        Some(t) if t.kind == TokKind::Punct && matches!(t.text, "==" | "!=" | "<" | "<=" | ">" | ">=") => {
            let _ = p.bump();
            t.text
        }
        _ => return Ok(lhs),
    };
    let rhs = match eval_unary(p, ctx, alloc) {
        Ok(v) => v,
        Err(e) => {
            lhs.free(alloc);
            return Err(e);
        }
    };
    let res = compare_pipeline_values(&lhs, &rhs, op, alloc);
    lhs.free(alloc);
    rhs.free(alloc);
    res.map(PipelineValue::Bool)
}

fn eval_unary<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    if p.eat_punct("!") {
        let v = eval_unary(p, ctx, alloc)?;
        let b = match as_bool(&v, alloc) {
            Ok(b) => b,
            Err(e) => {
                v.free(alloc);
                return Err(e);
            }
        };
        v.free(alloc);
        return Ok(PipelineValue::Bool(!b));
    }
    if p.eat_punct("-") {
        let v = eval_unary(p, ctx, alloc)?;
        let out = match &v {
            PipelineValue::Int(n) => Ok(PipelineValue::Int(n.saturating_neg())),
            PipelineValue::Float(f) => Ok(PipelineValue::Float(-*f)),
            _ => Err(PipelineError::new_in("unary `-` requires Int or Float", alloc)),
        };
        v.free(alloc);
        return out;
    }
    eval_postfix(p, ctx, alloc)
}

fn eval_postfix<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    // Special case: field/method access directly on a local CrateIdx or TableRow (`c.is_proc_macro`,
    // `c.name.starts_with("blaze-")`, `a.depends_on(b)`).
    if let Some(tok) = p.peek()
        && tok.kind == TokKind::Ident
        && p.peek_at(1).is_some_and(|n| n.kind == TokKind::Punct && n.text == ".")
    {
        if let Some(local) = ctx.lookup_local(tok.text) {
            match local {
                LocalValue::CrateIdx(idx) => {
                    let crate_idx = *idx;
                    let _ = p.bump(); // ident
                    let _ = p.bump(); // '.'
                    let Some(member) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                        return Err(PipelineError::new_in("expected field or method name after `.`", alloc));
                    };
                    let mut val = if p.peek().is_some_and(|t| t.text == "(") {
                        eval_crate_method(crate_idx, member.text, p, ctx, alloc)?
                    } else {
                        eval_crate_field(crate_idx, member.text, ctx.catalog, alloc)?
                    };
                    while p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") {
                        val = eval_dot_step(val, p, ctx, alloc)?;
                    }
                    return Ok(val);
                }
                LocalValue::TableRow { .. } => {
                    let _ = p.bump(); // ident
                    let _ = p.bump(); // '.'
                    let Some(member) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                        return Err(PipelineError::new_in("expected column name after `.`", alloc));
                    };
                    let mut val = eval_row_field(tok.text, member.text, ctx, alloc)?;
                    while p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") {
                        val = eval_dot_step(val, p, ctx, alloc)?;
                    }
                    return Ok(val);
                }
                LocalValue::Pipeline(_) => {}
            }
        }
    }

    let mut val = eval_primary(p, ctx, alloc)?;
    while p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") {
        val = eval_dot_step(val, p, ctx, alloc)?;
    }
    Ok(val)
}

fn eval_primary<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let Some(tok) = p.peek() else {
        return Err(PipelineError::new_in("unexpected end of pipeline expression", alloc));
    };

    // Parenthesized expression.
    if tok.kind == TokKind::OpenDelim && tok.text == "(" {
        let _ = p.bump();
        let inner = eval_expr(p, ctx, alloc)?;
        if let Err(e) = p.expect_delim(")", alloc) {
            inner.free(alloc);
            return Err(e);
        }
        return Ok(inner);
    }

    // Anonymous structural record literal `.{ key: val, ... }`.
    if tok.kind == TokKind::Punct && tok.text == "." && p.peek_at(1).is_some_and(|t| t.text == "{") {
        let _ = p.bump();
        return parse_record_body(None, p, ctx, alloc);
    }

    // Leading-dot enum variant shorthand (`.Kind`, `.Path`, `.Hybrid`, `.Crate`, `.Precompiled`,
    // `.Standalone`, `.Standalone(.{ link: .Full, lto: .Full })`, `.Thin`, `.Full`, `.Release`, ...).
    if tok.kind == TokKind::Punct
        && tok.text == "."
        && p.peek_at(1).is_some_and(|t| t.kind == TokKind::Ident)
    {
        let _ = p.bump();
        let variant = p.bump().expect("peeked enum variant ident");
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
            return eval_enum_variant(None, variant.text, p, ctx, alloc);
        }
        return Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, variant.text)));
    }

    // List literal `[a, b, ...]`.
    if tok.kind == TokKind::OpenDelim && tok.text == "[" {
        let _ = p.bump();
        let mut items = UnmanagedVec::new();
        while !p.peek().is_some_and(|t| t.text == "]") {
            let item = match eval_expr(p, ctx, alloc) {
                Ok(v) => v,
                Err(e) => {
                    items.free_elements_with(alloc);
                    return Err(e);
                }
            };
            items.push(alloc, item);
            if !p.eat_punct(",") {
                break;
            }
        }
        if let Err(e) = p.expect_delim("]", alloc) {
            items.free_elements_with(alloc);
            return Err(e);
        }
        return Ok(PipelineValue::List(items));
    }

    // Closure literal `|c| expr` or `|a, b| expr`.
    if tok.kind == TokKind::Punct && tok.text == "|" {
        return parse_closure_literal(p, ctx, alloc);
    }

    // Literals.
    if tok.kind == TokKind::Literal {
        let _ = p.bump();
        if tok.text.starts_with('"') {
            return Ok(PipelineValue::Text(unescape_str_literal(tok.text, alloc)));
        }
        let clean = tok.text;
        if clean.contains('.') {
            if let Some(f) = parse_f64_literal(clean) {
                return Ok(PipelineValue::Float(f));
            }
            let mut msg = UnmanagedString::from_str_in(alloc, "unsupported float literal `");
            msg.push_str(alloc, tok.text);
            msg.push(alloc, '`');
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
        let mut msg = UnmanagedString::from_str_in(
            alloc,
            if overflow { "integer literal overflows i64: `" } else { "unsupported literal `" },
        );
        msg.push_str(alloc, tok.text);
        msg.push(alloc, '`');
        return Err(PipelineError { message: msg });
    }

    // Identifiers, enum paths, top-level Datalog combinators, typed record constructors.
    if tok.kind == TokKind::Ident {
        let _ = p.bump();
        match tok.text {
            "true" => return Ok(PipelineValue::Bool(true)),
            "false" => return Ok(PipelineValue::Bool(false)),
            "null" | "None" => return Ok(PipelineValue::Null),
            "crates" => return Ok(PipelineValue::CrateSet(CrateSet::all(ctx.catalog, alloc))),
            "store" if p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") => {
                let _ = p.bump(); // '.'
                let Some(method) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                    return Err(PipelineError::new_in(
                        "expected method name after `store.` (known: `store.usage(...)`)",
                        alloc,
                    ));
                };
                if method.text == "usage" {
                    return eval_store_usage_call(p, ctx, alloc);
                }
                let mut msg = UnmanagedString::from_str_in(alloc, "unknown `store` method `.");
                msg.push_str(alloc, method.text);
                msg.push_str(
                    alloc,
                    "` (known: `store.usage()`, `store.usage(.{ depth: 2, by: .Kind, top: 24 })`)",
                );
                return Err(PipelineError { message: msg });
            }
            "runs" if p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == ".") => {
                let _ = p.bump(); // '.'
                let Some(method) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                    return Err(PipelineError::new_in(
                        "expected method name after `runs.` (known: `runs.last()`, `runs.spans()`, `runs.kpis(...)`, `runs.ab(...)`)",
                        alloc,
                    ));
                };
                return eval_runs_method_call(method.text, p, ctx, alloc);
            }
            "edges" => {
                let all = CrateSet::all(ctx.catalog, alloc);
                let tbl = edges_table(ctx.catalog, &all, alloc);
                all.free(alloc);
                return Ok(PipelineValue::Table(tbl));
            }
            "fixpoint" if p.peek().is_some_and(|t| t.text == "(") => {
                return eval_fixpoint_call(None, p, ctx, alloc);
            }
            "reachable_from" if p.peek().is_some_and(|t| t.text == "(") => {
                return eval_reachable_from_call(None, p, ctx, alloc);
            }
            // Typed struct constructors `BuildSpec { ... }`, `TestSpec { ... }`, `CheckSpec { ... }`.
            "BuildSpec" | "TestSpec" | "CheckSpec" if p.peek().is_some_and(|t| t.text == "{") => {
                return parse_record_body(Some(tok.text), p, ctx, alloc);
            }
            // Enum path qualification (`EmitMode::Precompiled`, `Profile::Release`, `LinkMode::Full`, `LtoMode::Thin`, `CfgMatrixMode::AllCfgs`, `StoreUsageBy::Kind`).
            "EmitMode" | "Profile" | "LinkMode" | "LtoMode" | "CfgMatrixMode" | "StoreUsageBy"
                if p.eat_punct("::") =>
            {
                let Some(variant) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
                    return Err(PipelineError::new_in("expected enum variant after `::`", alloc));
                };
                if tok.text == "StoreUsageBy" {
                    if let Some(by) = StoreUsageBy::parse(variant.text) {
                        return Ok(PipelineValue::Text(UnmanagedString::from_str_in(
                            alloc,
                            by.as_str(),
                        )));
                    }
                    return Err(PipelineError::new_in(
                        "unknown `StoreUsageBy` variant (valid: `Hybrid`, `Kind`, `Path`, `Crate`)",
                        alloc,
                    ));
                }
                return eval_enum_variant(Some(tok.text), variant.text, p, ctx, alloc);
            }
            // Unqualified canonical enum variants.
            "Jit" | "Precompiled" | "Bundle" | "Standalone" | "Dev" | "Release" | "Full"
            | "Incremental" | "Thin" | "Default" | "AllCfgs" => {
                return eval_enum_variant(None, tok.text, p, ctx, alloc);
            }
            "Hybrid" | "Kind" | "Path" | "Crate" => {
                return Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, tok.text)));
            }
            other => {
                if let Some(local) = ctx.lookup_local(other) {
                    match local {
                        LocalValue::Pipeline(v) => return Ok(v.clone_in(alloc)),
                        LocalValue::CrateIdx(idx) => {
                            let name = ctx
                                .catalog
                                .get(*idx)
                                .map_or("", |c| c.name.as_str());
                            return Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, name)));
                        }
                        LocalValue::TableRow { .. } => {
                            return Err(PipelineError::new_in(
                                "table row variable must be accessed via `.column`",
                                alloc,
                            ));
                        }
                    }
                }
                if let Some(v) = ctx.env.get(other) {
                    return Ok(v.clone_in(alloc));
                }
                let mut msg = UnmanagedString::from_str_in(alloc, "unknown identifier `");
                msg.push_str(alloc, other);
                msg.push_str(
                    alloc,
                    "` (expected `crates`, `edges`, `fixpoint`, `reachable_from`, a bound variable, or an EmitMode/Profile/LinkMode variant)",
                );
                return Err(PipelineError { message: msg });
            }
        }
    }

    let mut msg = UnmanagedString::from_str_in(alloc, "unexpected token `");
    msg.push_str(alloc, tok.text);
    msg.push(alloc, '`');
    Err(PipelineError { message: msg })
}

fn eval_enum_variant<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    qualifier: Option<&str>,
    variant: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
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
            let mut msg = UnmanagedString::from_str_in(alloc, "invalid enum variant `");
            msg.push_str(alloc, q);
            msg.push_str(alloc, "::");
            msg.push_str(alloc, variant);
            msg.push(alloc, '`');
            return Err(PipelineError { message: msg });
        }
    }
    match variant {
        "Jit" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "jit"))),
        "Precompiled" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "precompiled"))),
        "Bundle" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "bundle"))),
        "Dev" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "dev"))),
        "Release" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "release"))),
        "Full" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "full"))),
        "Incremental" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "incremental"))),
        "Thin" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "thin"))),
        "Default" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "default"))),
        "AllCfgs" => Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "all_cfgs"))),
        "Standalone" => {
            if p.peek().is_some_and(|t| t.text == "{") {
                let rec = parse_record_body(Some("Standalone"), p, ctx, alloc)?;
                Ok(rec)
            } else if p.eat_punct("(") {
                let arg_val = eval_expr(p, ctx, alloc)?;
                if let Err(e) = p.expect_delim(")", alloc) {
                    arg_val.free(alloc);
                    return Err(e);
                }
                match arg_val {
                    PipelineValue::Record { type_tag: None, fields } => Ok(PipelineValue::Record {
                        type_tag: Some(UnmanagedString::from_str_in(alloc, "Standalone")),
                        fields,
                    }),
                    other => {
                        let mut fields = UnmanagedVec::with_capacity_in(alloc, 1);
                        fields.push(
                            alloc,
                            RecordField {
                                key: UnmanagedString::from_str_in(alloc, "link"),
                                value: other,
                            },
                        );
                        Ok(PipelineValue::Record {
                            type_tag: Some(UnmanagedString::from_str_in(alloc, "Standalone")),
                            fields,
                        })
                    }
                }
            } else {
                Ok(PipelineValue::Text(UnmanagedString::from_str_in(alloc, "standalone")))
            }
        }
        other => {
            let mut msg = UnmanagedString::from_str_in(alloc, "unknown enum variant `");
            msg.push_str(alloc, other);
            msg.push_str(
                alloc,
                "` (valid EmitMode: Jit, Precompiled, Bundle, Standalone; Profile: Dev, Release; LinkMode: Full, Incremental; LtoMode: Thin, Full; CfgMatrixMode: Default, AllCfgs)",
            );
            Err(PipelineError { message: msg })
        }
    }
}

fn parse_record_body<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    type_tag: Option<&str>,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    p.expect_delim("{", alloc)?;
    let mut fields: UnmanagedVec<'id, RecordField<'id>> = UnmanagedVec::new();
    while !p.peek().is_some_and(|t| t.text == "}") {
        let Some(key_tok) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
            fields.free_elements_with(alloc);
            return Err(PipelineError::new_in("expected field name in record literal", alloc));
        };
        if !p.eat_punct(":") {
            fields.free_elements_with(alloc);
            return Err(PipelineError::new_in("expected `:` after record field name", alloc));
        }
        if fields.iter().any(|existing: &RecordField<'id>| existing.key.as_str() == key_tok.text) {
            let mut msg = UnmanagedString::from_str_in(alloc, "duplicate record field `");
            msg.push_str(alloc, key_tok.text);
            msg.push(alloc, '`');
            fields.free_elements_with(alloc);
            return Err(PipelineError { message: msg });
        }
        let val = match eval_expr(p, ctx, alloc) {
            Ok(v) => v,
            Err(e) => {
                fields.free_elements_with(alloc);
                return Err(e);
            }
        };
        fields.push(
            alloc,
            RecordField {
                key: UnmanagedString::from_str_in(alloc, key_tok.text),
                value: val,
            },
        );
        if !p.eat_punct(",") {
            break;
        }
    }
    if let Err(e) = p.expect_delim("}", alloc) {
        fields.free_elements_with(alloc);
        return Err(e);
    }
    Ok(PipelineValue::Record {
        type_tag: type_tag.map(|t| UnmanagedString::from_str_in(alloc, t)),
        fields,
    })
}

fn parse_closure_literal<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    p.expect_delim("|", alloc)?;
    let mut params = UnmanagedVec::new();
    while !p.peek().is_some_and(|t| t.kind == TokKind::Punct && t.text == "|") {
        let Some(id) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
            params.free_elements_with(alloc);
            return Err(PipelineError::new_in("expected parameter name in closure", alloc));
        };
        params.push(alloc, UnmanagedString::from_str_in(alloc, id.text));
        if !p.eat_punct(",") {
            break;
        }
    }
    if let Err(e) = p.expect_delim("|", alloc) {
        params.free_elements_with(alloc);
        return Err(e);
    }
    // Capture the raw slice of the closure body up to the matching `,` or closing delimiter at depth 0.
    let Some(first_tok) = p.peek() else {
        params.free_elements_with(alloc);
        return Err(PipelineError::new_in("expected closure body after `|...|`", alloc));
    };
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
            _ => {
                end_byte = tok.start + tok.text.len();
                let _ = p.bump();
            }
        }
    }
    let body_slice = p.src.get(start_byte..end_byte).unwrap_or("").trim();
    // Snapshot any persistent env bindings referenced by free variables in `body_slice`.
    let mut captures = UnmanagedVec::new();
    let body_toks = tokenize(body_slice, alloc);
    for bt in body_toks.iter() {
        if bt.kind != TokKind::Ident {
            continue;
        }
        if params.iter().any(|pm| pm.as_str() == bt.text) {
            continue;
        }
        if captures.iter().any(|c: &CapturedBinding<'id>| c.name.as_str() == bt.text) {
            continue;
        }
        if let Some(ev) = ctx.env.get(bt.text) && ev.is_persistent() {
            captures.push(
                alloc,
                CapturedBinding {
                    name: UnmanagedString::from_str_in(alloc, bt.text),
                    value: ev.clone_in(alloc),
                },
            );
        }
    }
    body_toks.free(alloc);

    Ok(PipelineValue::Closure(PersistedClosure {
        params,
        body_src: UnmanagedString::from_str_in(alloc, body_slice),
        captures,
        using_caps: UnmanagedVec::new(),
        compiled: None,
    }))
}

fn eval_dot_step<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    recv: PipelineValue<'id>,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let _ = p.bump(); // '.'
    let Some(name_tok) = p.bump().filter(|t| t.kind == TokKind::Ident) else {
        recv.free(alloc);
        return Err(PipelineError::new_in("expected method or field name after `.`", alloc));
    };
    let name = name_tok.text;

    // Field access on Record (without `(`).
    if !p.peek().is_some_and(|t| t.text == "(") {
        if let PipelineValue::Record { fields, .. } = &recv {
            if let Some(f) = fields.iter().find(|f| f.key.as_str() == name) {
                let out = f.value.clone_in(alloc);
                recv.free(alloc);
                return Ok(out);
            }
        }
        let mut msg = UnmanagedString::from_str_in(alloc, "unknown field `");
        msg.push_str(alloc, name);
        msg.push_str(alloc, "` on ");
        msg.push_str(alloc, recv.type_name());
        recv.free(alloc);
        return Err(PipelineError { message: msg });
    }

    // Method dispatch.
    match recv {
        PipelineValue::CrateSet(cs) => eval_crate_set_method(cs, name, p, ctx, alloc),
        PipelineValue::Table(tb) => eval_table_method(tb, name, p, ctx, alloc),
        PipelineValue::Text(s) => eval_text_method(s, name, p, ctx, alloc),
        other => {
            let mut msg = UnmanagedString::from_str_in(alloc, "no method `.`");
            msg.push_str(alloc, name);
            msg.push_str(alloc, "` on ");
            msg.push_str(alloc, other.type_name());
            other.free(alloc);
            Err(PipelineError { message: msg })
        }
    }
}

fn parse_call_args<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, PipelineValue<'id>>, PipelineError<'id>> {
    p.expect_delim("(", alloc)?;
    let mut args = UnmanagedVec::new();
    while !p.peek().is_some_and(|t| t.text == ")") {
        let arg = match eval_expr(p, ctx, alloc) {
            Ok(v) => v,
            Err(e) => {
                args.free_elements_with(alloc);
                return Err(e);
            }
        };
        args.push(alloc, arg);
        if !p.eat_punct(",") {
            break;
        }
    }
    if let Err(e) = p.expect_delim(")", alloc) {
        args.free_elements_with(alloc);
        return Err(e);
    }
    Ok(args)
}

fn eval_crate_field<'id, A: Allocator>(
    idx: usize,
    field: &str,
    catalog: &WorkspaceCatalog<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let Some(krate) = catalog.get(idx) else {
        return Err(PipelineError::new_in("crate index out of bounds", alloc));
    };
    match field {
        "name" => Ok(PipelineValue::Text(krate.name.clone_in(alloc))),
        "path" => Ok(PipelineValue::Text(krate.path.clone_in(alloc))),
        "edition" => Ok(PipelineValue::Text(krate.edition.clone_in(alloc))),
        "is_proc_macro" => Ok(PipelineValue::Bool(krate.is_proc_macro)),
        "has_bin" => Ok(PipelineValue::Bool(krate.has_bin)),
        "has_lib" => Ok(PipelineValue::Bool(krate.has_lib)),
        "deps_count" | "deps" => Ok(PipelineValue::Int(catalog.ws_deps_count(idx) as i64)),
        "rdeps_count" | "rdeps" => Ok(PipelineValue::Int(catalog.ws_rdeps_count(idx) as i64)),
        other => {
            let mut msg = UnmanagedString::from_str_in(alloc, "unknown crate field `");
            msg.push_str(alloc, other);
            msg.push_str(
                alloc,
                "` (known: name, path, edition, is_proc_macro, has_bin, has_lib, deps_count, rdeps_count)",
            );
            Err(PipelineError { message: msg })
        }
    }
}

fn eval_crate_method<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    idx: usize,
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let args = parse_call_args(p, ctx, alloc)?;
    let res = match method {
        "depends_on" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`depends_on` expects 1 argument (crate or name)", alloc))
            } else if let PipelineValue::Text(ref dep_name) = args[0] {
                let hit = ctx
                    .catalog
                    .get(idx)
                    .is_some_and(|k| k.depends_on(dep_name.as_str()));
                Ok(PipelineValue::Bool(hit))
            } else {
                Err(PipelineError::new_in("`depends_on` expects a crate or crate name string", alloc))
            }
        }
        other => {
            let mut msg = UnmanagedString::from_str_in(alloc, "unknown crate method `");
            msg.push_str(alloc, other);
            msg.push_str(alloc, "` (known: depends_on)");
            Err(PipelineError { message: msg })
        }
    };
    args.free_elements_with(alloc);
    res
}

fn eval_row_field<'id, A: Allocator, H: PipelineHost<'id, A>>(
    var_name: &str,
    col_name: &str,
    ctx: &EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let Some(LocalValue::TableRow { columns, cells }) = ctx.lookup_local(var_name) else {
        return Err(PipelineError::new_in("internal error: missing table row binding", alloc));
    };
    let Some(pos) = columns.iter().position(|c| c.as_str() == col_name) else {
        let mut msg = UnmanagedString::from_str_in(alloc, "unknown table column `");
        msg.push_str(alloc, col_name);
        msg.push(alloc, '`');
        return Err(PipelineError { message: msg });
    };
    let cell = cells.as_slice().get(pos);
    Ok(match cell {
        None | Some(CellValue::Null) => PipelineValue::Null,
        Some(CellValue::Bool(b)) => PipelineValue::Bool(*b),
        Some(CellValue::Int(n)) => PipelineValue::Int(*n),
        Some(CellValue::Float(f)) => PipelineValue::Float(*f),
        Some(CellValue::Text(s)) => PipelineValue::Text(s.clone_in(alloc)),
        Some(CellValue::List(items)) => {
            let mut out = UnmanagedVec::with_capacity_in(alloc, items.len());
            for item in items.iter() {
                out.push(alloc, PipelineValue::Text(item.clone_in(alloc)));
            }
            PipelineValue::List(out)
        }
    })
}

fn eval_text_method<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    text: UnmanagedString<'id>,
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let args = match parse_call_args(p, ctx, alloc) {
        Ok(a) => a,
        Err(e) => {
            text.free(alloc);
            return Err(e);
        }
    };
    let res = match method {
        "starts_with" | "ends_with" | "contains" | "matches" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("string predicate expects 1 string argument", alloc))
            } else if let PipelineValue::Text(ref pat) = args[0] {
                let b = match method {
                    "starts_with" => text.as_str().starts_with(pat.as_str()),
                    "ends_with" => text.as_str().ends_with(pat.as_str()),
                    "contains" => text.as_str().contains(pat.as_str()),
                    "matches" => glob_match(pat.as_str(), text.as_str()),
                    _ => unreachable!(),
                };
                Ok(PipelineValue::Bool(b))
            } else {
                Err(PipelineError::new_in("string predicate expects a string literal argument", alloc))
            }
        }
        "len" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`len()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::Int(text.len() as i64))
            }
        }
        other => {
            let mut msg = UnmanagedString::from_str_in(alloc, "unknown string method `");
            msg.push_str(alloc, other);
            msg.push_str(alloc, "` (known: starts_with, ends_with, contains, matches, len)");
            Err(PipelineError { message: msg })
        }
    };
    text.free(alloc);
    args.free_elements_with(alloc);
    res
}

fn eval_crate_set_method<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    cs: CrateSet<'id>,
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    if method == "fixpoint" {
        return eval_fixpoint_call(Some(cs), p, ctx, alloc);
    }
    if method == "reachable_from" {
        return eval_reachable_from_call(Some(cs), p, ctx, alloc);
    }

    let args = match parse_call_args(p, ctx, alloc) {
        Ok(a) => a,
        Err(e) => {
            cs.free(alloc);
            return Err(e);
        }
    };

    let res: Result<PipelineValue<'id>, PipelineError<'id>> = match method {
        "named" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`.named(pattern)` expects 1 string glob argument", alloc))
            } else if let PipelineValue::Text(ref pat) = args[0] {
                Ok(PipelineValue::CrateSet(cs.named(ctx.catalog, pat.as_str(), alloc)))
            } else {
                Err(PipelineError::new_in("`.named(pattern)` expects a string argument", alloc))
            }
        }
        "package" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`.package(name)` expects 1 string argument", alloc))
            } else if let PipelineValue::Text(ref name) = args[0] {
                Ok(PipelineValue::CrateSet(cs.package(ctx.catalog, name.as_str(), alloc)))
            } else {
                Err(PipelineError::new_in("`.package(name)` expects a string argument", alloc))
            }
        }
        "deps" => match args.len() {
            0 => Ok(PipelineValue::CrateSet(cs.deps(ctx.catalog, None, alloc))),
            1 => match &args[0] {
                PipelineValue::Text(name) => {
                    Ok(PipelineValue::CrateSet(cs.deps(ctx.catalog, Some(name.as_str()), alloc)))
                }
                _ => Err(PipelineError::new_in("`.deps(name)` expects a string argument", alloc)),
            },
            _ => Err(PipelineError::new_in("`.deps([name])` takes 0 or 1 arguments", alloc)),
        },
        "rdeps" => match args.len() {
            0 => Ok(PipelineValue::CrateSet(cs.rdeps(ctx.catalog, None, alloc))),
            1 => match &args[0] {
                PipelineValue::Text(name) => {
                    Ok(PipelineValue::CrateSet(cs.rdeps(ctx.catalog, Some(name.as_str()), alloc)))
                }
                _ => Err(PipelineError::new_in("`.rdeps(name)` expects a string argument", alloc)),
            },
            _ => Err(PipelineError::new_in("`.rdeps([name])` takes 0 or 1 arguments", alloc)),
        },
        "direct_deps" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.direct_deps()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::CrateSet(cs.direct_deps(ctx.catalog, alloc)))
            }
        }
        "direct_rdeps" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.direct_rdeps()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::CrateSet(cs.direct_rdeps(ctx.catalog, alloc)))
            }
        }
        "changed" => {
            let git_ref = match args.len() {
                0 => Ok(None),
                1 => match &args[0] {
                    PipelineValue::Text(r) => Ok(Some(r.as_str())),
                    _ => Err(PipelineError::new_in("`.changed([git_ref])` expects a string ref", alloc)),
                },
                _ => Err(PipelineError::new_in("`.changed([git_ref])` takes 0 or 1 arguments", alloc)),
            };
            match git_ref {
                Err(e) => Err(e),
                Ok(ref_opt) => match ctx.host.changed_files(ref_opt, alloc) {
                    Ok(files) => {
                        let mut slices = UnmanagedVec::with_capacity_in(alloc, files.len());
                        for f in files.iter() {
                            slices.push(alloc, f.as_str());
                        }
                        let matched = ctx.catalog.crates_for_changed_files(slices.as_slice(), alloc);
                        let scoped = cs.intersect(&matched, alloc);
                        matched.free(alloc);
                        slices.free(alloc);
                        files.free_elements_with(alloc);
                        Ok(PipelineValue::CrateSet(scoped))
                    }
                    Err(err_msg) => Err(PipelineError { message: err_msg }),
                },
            }
        }
        "where" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`.where(|c| ...)` expects 1 closure argument", alloc))
            } else if let PipelineValue::Closure(ref cl) = args[0] {
                eval_crate_where(&cs, cl, ctx, alloc).map(PipelineValue::CrateSet)
            } else {
                Err(PipelineError::new_in("`.where(...)` expects a closure `|c| ...`", alloc))
            }
        }
        "union" | "intersect" | "minus" | "diff" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("set combinator expects 1 CrateSet argument", alloc))
            } else if let PipelineValue::CrateSet(ref other) = args[0] {
                let out = match method {
                    "union" => cs.union(ctx.catalog, other, alloc),
                    "intersect" => cs.intersect(other, alloc),
                    "minus" | "diff" => cs.minus(other, alloc),
                    _ => unreachable!(),
                };
                Ok(PipelineValue::CrateSet(out))
            } else {
                Err(PipelineError::new_in("set combinator expects a CrateSet argument", alloc))
            }
        }
        "sccs" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.sccs()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::Table(tarjan_sccs_table(ctx.catalog, &cs, alloc)))
            }
        }
        "cycles" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.cycles()` takes 0 arguments", alloc))
            } else {
                let all_sccs = tarjan_sccs_table(ctx.catalog, &cs, alloc);
                let filtered = filter_cycle_rows(all_sccs, alloc);
                Ok(PipelineValue::Table(filtered))
            }
        }
        "edges" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.edges()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::Table(edges_table(ctx.catalog, &cs, alloc)))
            }
        }
        "inspect" | "table" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.inspect()` / `.table()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::Table(cs.to_table(ctx.catalog, alloc)))
            }
        }
        "count" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.count()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::Int(cs.len() as i64))
            }
        }
        "names" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`.names()` takes 0 arguments", alloc))
            } else {
                let names = cs.names_in(ctx.catalog, alloc);
                let mut list = UnmanagedVec::with_capacity_in(alloc, names.len());
                for n in names.iter() {
                    list.push(alloc, PipelineValue::Text(n.clone_in(alloc)));
                }
                names.free_elements_with(alloc);
                Ok(PipelineValue::List(list))
            }
        }
        "check" => {
            let opt_rec = match args.len() {
                0 => Ok(None),
                1 => Ok(Some(&args[0])),
                _ => Err(PipelineError::new_in("`.check([.{ ... }])` takes 0 or 1 arguments", alloc)),
            };
            match opt_rec {
                Err(e) => Err(e),
                Ok(rec) => dispatch_check_batch(&cs, rec, ctx, alloc)
                    .map(|()| PipelineValue::CrateSet(cs.clone_in(alloc))),
            }
        }
        "build" => {
            let opt_rec = match args.len() {
                0 => Ok(None),
                1 => Ok(Some(&args[0])),
                _ => Err(PipelineError::new_in("`.build([.{ ... }])` takes 0 or 1 arguments", alloc)),
            };
            match opt_rec {
                Err(e) => Err(e),
                Ok(rec) => dispatch_build_batch(&cs, rec, ctx, alloc)
                    .map(|()| PipelineValue::CrateSet(cs.clone_in(alloc))),
            }
        }
        "test" => {
            let opt_rec = match args.len() {
                0 => Ok(None),
                1 => Ok(Some(&args[0])),
                _ => Err(PipelineError::new_in("`.test([.{ ... }])` takes 0 or 1 arguments", alloc)),
            };
            match opt_rec {
                Err(e) => Err(e),
                Ok(rec) => dispatch_test_batch(&cs, rec, ctx, alloc)
                    .map(|()| PipelineValue::CrateSet(cs.clone_in(alloc))),
            }
        }
        other => {
            let mut msg = UnmanagedString::from_str_in(alloc, "unknown CrateSet method `.");
            msg.push_str(alloc, other);
            msg.push_str(
                alloc,
                "` (known: named, package, deps, rdeps, direct_deps, direct_rdeps, changed, where, union, intersect, minus, fixpoint, reachable_from, sccs, cycles, edges, inspect, table, count, names, check, build, test)",
            );
            Err(PipelineError { message: msg })
        }
    };

    cs.free(alloc);
    args.free_elements_with(alloc);
    res
}

fn filter_cycle_rows<'id, A: Allocator>(
    table: TableValue<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> TableValue<'id> {
    let is_cycle_col = table.col_index("is_cycle");
    let mut columns = UnmanagedVec::with_capacity_in(alloc, table.columns.len());
    for c in table.columns.iter() {
        columns.push(alloc, c.clone_in(alloc));
    }
    let mut rows: UnmanagedVec<'id, UnmanagedVec<'id, CellValue<'id>>> = UnmanagedVec::new();
    for r in table.rows.iter() {
        let keep = is_cycle_col
            .and_then(|ci| r.as_slice().get(ci))
            .is_some_and(|cell| matches!(cell, CellValue::Bool(true)));
        if keep {
            let mut row = UnmanagedVec::with_capacity_in(alloc, r.len());
            for cell in r.iter() {
                row.push(alloc, cell.clone_in(alloc));
            }
            rows.push(alloc, row);
        }
    }
    table.free(alloc);
    TableValue::new(columns, rows)
}

fn eval_store_usage_call<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`store.usage(...)` cannot be called inside a pure `.where(...)` / `.fixpoint(...)` callback",
            alloc,
        ));
    }
    let args = parse_call_args(p, ctx, alloc)?;
    let query_res = if args.is_empty() {
        Ok(StoreUsageQuery::default())
    } else if args.len() == 1 {
        decode_store_usage_query(&args[0], alloc)
    } else {
        Err(PipelineError::new_in(
            "`store.usage(...)` expects 0 or 1 options record (e.g. `store.usage(.{ depth: 2, by: .Kind })`)",
            alloc,
        ))
    };
    args.free_elements_with(alloc);
    let query = query_res?;
    ctx.host
        .store_usage(&query, ctx.format, alloc)
        .map(PipelineValue::Table)
        .map_err(|message| PipelineError { message })
}

fn decode_store_usage_query<'id, A: Allocator>(
    val: &PipelineValue<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<StoreUsageQuery, PipelineError<'id>> {
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in(
            "`store.usage(...)` expects an options record `.{ depth: 2, by: .Kind, top: 24 }`",
            alloc,
        ));
    };
    if let Some(tag) = type_tag
        && tag.as_str() != "StoreUsageQuery"
    {
        return Err(PipelineError::new_in(
            "`store.usage(...)` expects an untagged record `.{ ... }` or `StoreUsageQuery { ... }`",
            alloc,
        ));
    }
    let mut query = StoreUsageQuery::default();
    for f in fields.iter() {
        match f.key.as_str() {
            "depth" => match f.value {
                PipelineValue::Int(n) if (0..=16).contains(&n) => query.depth = n as usize,
                _ => {
                    return Err(PipelineError::new_in(
                        "`store.usage` `depth` must be an integer in 0..=16",
                        alloc,
                    ));
                }
            },
            "top" => match f.value {
                PipelineValue::Int(n) if (1..=256).contains(&n) => query.top = n as usize,
                _ => {
                    return Err(PipelineError::new_in(
                        "`store.usage` `top` must be an integer in 1..=256",
                        alloc,
                    ));
                }
            },
            "by" => match &f.value {
                PipelineValue::Text(s) => match StoreUsageBy::parse(s.as_str()) {
                    Some(by) => query.by = by,
                    None => {
                        return Err(PipelineError::new_in(
                            "invalid `store.usage` `by` mode (valid: `.Hybrid`, `.Kind`, `.Path`, `.Crate`)",
                            alloc,
                        ));
                    }
                },
                _ => {
                    return Err(PipelineError::new_in(
                        "`store.usage` `by` must be `.Hybrid`, `.Kind`, `.Path`, or `.Crate`",
                        alloc,
                    ));
                }
            },
            unknown => {
                let mut msg = UnmanagedString::from_str_in(alloc, "unknown `store.usage` option `");
                msg.push_str(alloc, unknown);
                msg.push_str(alloc, "` (known: depth, top, by)");
                return Err(PipelineError { message: msg });
            }
        }
    }
    Ok(query)
}

fn eval_runs_method_call<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`runs.*` cannot be called inside a pure `.where(...)` / `.fixpoint(...)` callback",
            alloc,
        ));
    }
    let args = parse_call_args(p, ctx, alloc)?;
    let res = match method {
        "last" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`runs.last()` takes 0 arguments", alloc))
            } else {
                match ctx.host.load_run_telemetry(alloc) {
                    Ok(telemetry) => {
                        let tbl = parse_run_last_table(&telemetry, alloc);
                        telemetry.free(alloc);
                        Ok(PipelineValue::Table(tbl))
                    }
                    Err(message) => Err(PipelineError { message }),
                }
            }
        }
        "spans" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`runs.spans()` takes 0 arguments", alloc))
            } else {
                match ctx.host.load_run_telemetry(alloc) {
                    Ok(telemetry) => {
                        let tbl = parse_run_spans_table(&telemetry, alloc);
                        telemetry.free(alloc);
                        Ok(PipelineValue::Table(tbl))
                    }
                    Err(message) => Err(PipelineError { message }),
                }
            }
        }
        "kpis" => {
            let filter_res: Result<Option<&str>, PipelineError<'id>> = if args.is_empty() {
                Ok(None)
            } else if args.len() == 1 {
                if let PipelineValue::Text(ref s) = args[0] {
                    Ok(Some(s.as_str()))
                } else {
                    Err(PipelineError::new_in(
                        "`runs.kpis(crate_name)` expects a crate name string (e.g. `runs.kpis(\"blaze-cli\")`)",
                        alloc,
                    ))
                }
            } else {
                Err(PipelineError::new_in(
                    "`runs.kpis(...)` expects 0 or 1 crate name string argument",
                    alloc,
                ))
            };
            match filter_res {
                Err(e) => Err(e),
                Ok(crate_filter) => match ctx.host.load_kpi_ledger(alloc) {
                    Ok(ledger) => {
                        let out = parse_kpis_table(&ledger, crate_filter, alloc)
                            .map(PipelineValue::Table)
                            .map_err(|message| PipelineError { message });
                        ledger.free(alloc);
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
                    alloc,
                ))
            } else {
                match decode_ab_request(&args[0], alloc) {
                    Err(e) => Err(e),
                    Ok(req) => match ctx.host.run_ab(&req, alloc) {
                        Ok(obs) => {
                            let tbl = analyze_ab_table(&req, obs.as_slice(), alloc);
                            obs.free(alloc);
                            req.free(alloc);
                            Ok(PipelineValue::Table(tbl))
                        }
                        Err(message) => {
                            req.free(alloc);
                            Err(PipelineError { message })
                        }
                    },
                }
            }
        }
        other => {
            let mut msg = UnmanagedString::from_str_in(alloc, "unknown `runs` method `.");
            msg.push_str(alloc, other);
            msg.push_str(
                alloc,
                "` (known: `runs.last()`, `runs.spans()`, `runs.kpis(...)`, `runs.ab(.{ a, b, cmd, pairs })`)",
            );
            Err(PipelineError { message: msg })
        }
    };
    args.free_elements_with(alloc);
    res
}

fn decode_ab_request<'id, A: Allocator>(
    val: &PipelineValue<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<AbRequest<'id>, PipelineError<'id>> {
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in(
            "`runs.ab(...)` expects an options record `.{ a: \"main\", b: \"HEAD\", cmd: \"...\", pairs: 6 }`",
            alloc,
        ));
    };
    if let Some(tag) = type_tag
        && tag.as_str() != "AbRequest"
    {
        return Err(PipelineError::new_in(
            "`runs.ab(...)` expects an untagged record `.{ ... }` or `AbRequest { ... }`",
            alloc,
        ));
    }
    let mut rev_a: Option<&str> = None;
    let mut rev_b: Option<&str> = None;
    let mut cmd: Option<&str> = None;
    let mut pairs: usize = 6;
    let mut seed: u64 = DEFAULT_AB_SEED;

    for f in fields.iter() {
        match f.key.as_str() {
            "a" => match &f.value {
                PipelineValue::Text(s) if !s.is_empty() => rev_a = Some(s.as_str()),
                _ => {
                    return Err(PipelineError::new_in(
                        "`runs.ab` `a` must be a non-empty revision string",
                        alloc,
                    ));
                }
            },
            "b" => match &f.value {
                PipelineValue::Text(s) if !s.is_empty() => rev_b = Some(s.as_str()),
                _ => {
                    return Err(PipelineError::new_in(
                        "`runs.ab` `b` must be a non-empty revision string",
                        alloc,
                    ));
                }
            },
            "cmd" => match &f.value {
                PipelineValue::Text(s) if !s.is_empty() => cmd = Some(s.as_str()),
                _ => {
                    return Err(PipelineError::new_in(
                        "`runs.ab` `cmd` must be a non-empty command string",
                        alloc,
                    ));
                }
            },
            "pairs" => match f.value {
                PipelineValue::Int(n) if n >= 1 && (n as usize) <= MAX_AB_PAIRS => {
                    pairs = n as usize;
                }
                _ => {
                    return Err(PipelineError::new_in(
                        "`runs.ab` `pairs` must be an integer in 1..=64",
                        alloc,
                    ));
                }
            },
            "seed" => match f.value {
                PipelineValue::Int(n) if n >= 0 => seed = n as u64,
                _ => {
                    return Err(PipelineError::new_in(
                        "`runs.ab` `seed` must be a non-negative integer",
                        alloc,
                    ));
                }
            },
            unknown => {
                let mut msg = UnmanagedString::from_str_in(alloc, "unknown `runs.ab` option `");
                msg.push_str(alloc, unknown);
                msg.push_str(alloc, "` (known: a, b, cmd, pairs, seed)");
                return Err(PipelineError { message: msg });
            }
        }
    }

    let Some(a) = rev_a else {
        return Err(PipelineError::new_in("`runs.ab` requires `a` revision string", alloc));
    };
    let Some(b) = rev_b else {
        return Err(PipelineError::new_in("`runs.ab` requires `b` revision string", alloc));
    };
    let Some(c) = cmd else {
        return Err(PipelineError::new_in("`runs.ab` requires `cmd` command string", alloc));
    };
    Ok(AbRequest {
        rev_a: UnmanagedString::from_str_in(alloc, a),
        rev_b: UnmanagedString::from_str_in(alloc, b),
        cmd: UnmanagedString::from_str_in(alloc, c),
        pairs,
        seed,
    })
}

fn eval_fixpoint_call<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    recv: Option<CrateSet<'id>>,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let args = match parse_call_args(p, ctx, alloc) {
        Ok(a) => a,
        Err(e) => {
            recv.drop_with(alloc);
            return Err(e);
        }
    };

    // Supports both `fixpoint(seed, |s| step)` AND `seed.fixpoint(|s| step)`.
    let (seed, closure_arg_idx) = match (recv, args.len()) {
        (Some(r), 1) => (r, 0),
        (None, 2) => match &args[0] {
            PipelineValue::CrateSet(s) => (s.clone_in(alloc), 1),
            _ => {
                args.free_elements_with(alloc);
                return Err(PipelineError::new_in(
                    "`fixpoint(seed, |s| ...)` expects a CrateSet as its first argument",
                    alloc,
                ));
            }
        },
        (Some(r), 2) => {
            r.free(alloc);
            match &args[0] {
                PipelineValue::CrateSet(s) => (s.clone_in(alloc), 1),
                _ => {
                    args.free_elements_with(alloc);
                    return Err(PipelineError::new_in(
                        "`crates.fixpoint(seed, |s| ...)` expects a CrateSet seed",
                        alloc,
                    ));
                }
            }
        }
        (r, _) => {
            r.drop_with(alloc);
            args.free_elements_with(alloc);
            return Err(PipelineError::new_in(
                "`fixpoint` expects `(seed, |s| step)` or `seed.fixpoint(|s| step)`",
                alloc,
            ));
        }
    };

    let PipelineValue::Closure(ref cl) = args[closure_arg_idx] else {
        seed.free(alloc);
        args.free_elements_with(alloc);
        return Err(PipelineError::new_in(
            "`fixpoint` step must be a 1-argument closure `|s| ...`",
            alloc,
        ));
    };
    if cl.params.len() != 1 {
        seed.free(alloc);
        args.free_elements_with(alloc);
        return Err(PipelineError::new_in(
            "`fixpoint` closure must take exactly 1 parameter (`|s| ...`)",
            alloc,
        ));
    }

    let param_name = cl.params[0].clone_in(alloc);
    let body_src = cl.body_src.clone_in(alloc);
    let captures = clone_captures(&cl.captures, alloc);
    args.free_elements_with(alloc);

    let catalog = ctx.catalog;
    let res = fixpoint_crates(
        catalog,
        seed,
        |current| {
            let base = ctx.locals.len();
            for cap in captures.iter() {
                ctx.push_local(cap.name.as_str(), LocalValue::Pipeline(cap.value.clone_in(alloc)), alloc);
            }
            ctx.push_local(param_name.as_str(), LocalValue::Pipeline(PipelineValue::CrateSet(current.clone_in(alloc))), alloc);
            let step_val = eval_snippet_expr(body_src.as_str(), ctx, alloc);
            ctx.pop_locals(base, alloc);
            match step_val? {
                PipelineValue::CrateSet(next) => Ok(next),
                other => {
                    let ty = other.type_name();
                    other.free(alloc);
                    let mut msg = UnmanagedString::from_str_in(alloc, "`fixpoint` step must return a CrateSet, got ");
                    msg.push_str(alloc, ty);
                    Err(PipelineError { message: msg })
                }
            }
        },
        alloc,
    );

    param_name.free(alloc);
    body_src.free(alloc);
    captures.free_elements_with(alloc);
    res.map(PipelineValue::CrateSet)
}

fn eval_reachable_from_call<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    recv: Option<CrateSet<'id>>,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let args = match parse_call_args(p, ctx, alloc) {
        Ok(a) => a,
        Err(e) => {
            recv.drop_with(alloc);
            return Err(e);
        }
    };

    let (seed, edge_idx) = match (recv, args.len()) {
        (Some(r), 1) => (r, 0),
        (None, 2) => match &args[0] {
            PipelineValue::CrateSet(s) => (s.clone_in(alloc), 1),
            _ => {
                args.free_elements_with(alloc);
                return Err(PipelineError::new_in(
                    "`reachable_from(seed, edge)` expects a CrateSet as its first argument",
                    alloc,
                ));
            }
        },
        (Some(r), 2) => {
            r.free(alloc);
            match &args[0] {
                PipelineValue::CrateSet(s) => (s.clone_in(alloc), 1),
                _ => {
                    args.free_elements_with(alloc);
                    return Err(PipelineError::new_in(
                        "`crates.reachable_from(seed, edge)` expects a CrateSet seed",
                        alloc,
                    ));
                }
            }
        }
        (r, _) => {
            r.drop_with(alloc);
            args.free_elements_with(alloc);
            return Err(PipelineError::new_in(
                "`reachable_from` expects `(seed, edge)` where edge is \"deps\"|\"rdeps\"|\"both\" or `|a, b| ...`",
                alloc,
            ));
        }
    };

    let catalog = ctx.catalog;
    let res = match &args[edge_idx] {
        PipelineValue::Text(mode) => match mode.as_str() {
            "deps" => reachable_from_edge(
                catalog,
                &seed,
                |a, b| {
                    Ok(catalog.get(a).is_some_and(|ka| {
                        catalog.get(b).is_some_and(|kb| ka.depends_on(kb.name.as_str()))
                    }))
                },
                alloc,
            ),
            "rdeps" => reachable_from_edge(
                catalog,
                &seed,
                |a, b| {
                    Ok(catalog.get(b).is_some_and(|kb| {
                        catalog.get(a).is_some_and(|ka| kb.depends_on(ka.name.as_str()))
                    }))
                },
                alloc,
            ),
            "both" => reachable_from_edge(
                catalog,
                &seed,
                |a, b| {
                    let ab = catalog.get(a).is_some_and(|ka| {
                        catalog.get(b).is_some_and(|kb| ka.depends_on(kb.name.as_str()))
                    });
                    let ba = catalog.get(b).is_some_and(|kb| {
                        catalog.get(a).is_some_and(|ka| kb.depends_on(ka.name.as_str()))
                    });
                    Ok(ab || ba)
                },
                alloc,
            ),
            other => {
                let mut msg = UnmanagedString::from_str_in(alloc, "unknown edge relation `");
                msg.push_str(alloc, other);
                msg.push_str(alloc, "` (expected \"deps\", \"rdeps\", \"both\", or a closure `|a, b| ...`)");
                Err(PipelineError { message: msg })
            }
        },
        PipelineValue::Closure(cl) => {
            if cl.params.len() != 2 {
                Err(PipelineError::new_in(
                    "`reachable_from` edge closure must take 2 parameters (`|a, b| ...`)",
                    alloc,
                ))
            } else {
                let pa = cl.params[0].clone_in(alloc);
                let pb = cl.params[1].clone_in(alloc);
                let body = cl.body_src.clone_in(alloc);
                let caps = clone_captures(&cl.captures, alloc);
                let r = reachable_from_edge(
                    catalog,
                    &seed,
                    |a, b| {
                        let base = ctx.locals.len();
                        for cap in caps.iter() {
                            ctx.push_local(cap.name.as_str(), LocalValue::Pipeline(cap.value.clone_in(alloc)), alloc);
                        }
                        ctx.push_local(pa.as_str(), LocalValue::CrateIdx(a), alloc);
                        ctx.push_local(pb.as_str(), LocalValue::CrateIdx(b), alloc);
                        let val = eval_snippet_expr(body.as_str(), ctx, alloc);
                        ctx.pop_locals(base, alloc);
                        let v = val?;
                        let keep = as_bool(&v, alloc);
                        v.free(alloc);
                        keep
                    },
                    alloc,
                );
                pa.free(alloc);
                pb.free(alloc);
                body.free(alloc);
                caps.free_elements_with(alloc);
                r
            }
        }
        _ => Err(PipelineError::new_in(
            "`reachable_from` edge must be \"deps\", \"rdeps\", \"both\", or a closure `|a, b| ...`",
            alloc,
        )),
    };

    seed.free(alloc);
    args.free_elements_with(alloc);
    res.map(PipelineValue::CrateSet)
}

fn eval_crate_where<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    cs: &CrateSet<'id>,
    cl: &PersistedClosure<'id>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CrateSet<'id>, PipelineError<'id>> {
    if cl.params.len() != 1 {
        return Err(PipelineError::new_in("`.where(|c| ...)` closure must take 1 parameter", alloc));
    }
    let param = cl.params[0].as_str();
    let body = cl.body_src.as_str();
    let mut kept = UnmanagedVec::new();
    for &idx in cs.indices() {
        let base = ctx.locals.len();
        for cap in cl.captures.iter() {
            ctx.push_local(cap.name.as_str(), LocalValue::Pipeline(cap.value.clone_in(alloc)), alloc);
        }
        ctx.push_local(param, LocalValue::CrateIdx(idx), alloc);
        let res = eval_snippet_expr(body, ctx, alloc);
        ctx.pop_locals(base, alloc);
        let v = match res {
            Ok(v) => v,
            Err(e) => {
                kept.free(alloc);
                return Err(e);
            }
        };
        let pass = match as_bool(&v, alloc) {
            Ok(b) => b,
            Err(e) => {
                v.free(alloc);
                kept.free(alloc);
                return Err(e);
            }
        };
        v.free(alloc);
        if pass {
            kept.push(alloc, idx);
        }
    }
    Ok(CrateSet::from_indices_topo(ctx.catalog, kept, alloc))
}

fn eval_table_method<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    mut tb: TableValue<'id>,
    method: &str,
    p: &mut Parser<'_, '_>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let args = match parse_call_args(p, ctx, alloc) {
        Ok(a) => a,
        Err(e) => {
            tb.free(alloc);
            return Err(e);
        }
    };

    let res: Result<PipelineValue<'id>, PipelineError<'id>> = match method {
        "where" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`Table.where(|r| ...)` expects 1 closure argument", alloc))
            } else if let PipelineValue::Closure(ref cl) = args[0] {
                eval_table_where(&tb, cl, ctx, alloc).map(PipelineValue::Table)
            } else {
                Err(PipelineError::new_in("`Table.where(...)` expects a closure `|r| ...`", alloc))
            }
        }
        "sort_by" | "sort_by_desc" => {
            let desc = method == "sort_by_desc";
            if args.len() != 1 {
                Err(PipelineError::new_in("`sort_by(col)` expects 1 column name argument", alloc))
            } else if let PipelineValue::Text(ref col) = args[0] {
                if !tb.sort_by_col(col.as_str(), desc) {
                    let mut msg = UnmanagedString::from_str_in(alloc, "unknown table column `");
                    msg.push_str(alloc, col.as_str());
                    msg.push(alloc, '`');
                    Err(PipelineError { message: msg })
                } else {
                    let mut out = tb.clone_rows_in(alloc);
                    let mut step = UnmanagedString::from_str_in(alloc, "Sort(");
                    step.push_str(alloc, col.as_str());
                    step.push_str(alloc, if desc { " DESC)" } else { " ASC)" });
                    out.push_plan_step(step.as_str(), alloc);
                    step.free(alloc);
                    Ok(PipelineValue::Table(out))
                }
            } else {
                Err(PipelineError::new_in("`sort_by(col)` expects a column name string", alloc))
            }
        }
        "take" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`take(n)` expects 1 non-negative integer argument", alloc))
            } else if let PipelineValue::Int(n) = args[0] {
                match usize::try_from(n) {
                    Ok(count) => {
                        tb.take_rows(count, alloc);
                        let mut out = tb.clone_rows_in(alloc);
                        let mut step = UnmanagedString::from_str_in(alloc, "Limit(");
                        push_i64(&mut step, alloc, n);
                        step.push(alloc, ')');
                        out.push_plan_step(step.as_str(), alloc);
                        step.free(alloc);
                        Ok(PipelineValue::Table(out))
                    }
                    Err(_) => Err(PipelineError::new_in(
                        "`take(n)` expects a non-negative integer within usize range",
                        alloc,
                    )),
                }
            } else {
                Err(PipelineError::new_in("`take(n)` expects a non-negative integer", alloc))
            }
        }
        "count" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`count()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::Int(tb.row_count() as i64))
            }
        }
        "distinct" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`distinct()` takes 0 arguments", alloc))
            } else {
                let mut out = tb.distinct(alloc);
                out.copy_plan_from(&tb, alloc);
                out.push_plan_step("Distinct()", alloc);
                Ok(PipelineValue::Table(out))
            }
        }
        "project" => {
            if args.len() != 1 {
                Err(PipelineError::new_in("`project([\"col1\", ...])` expects 1 list argument", alloc))
            } else if let PipelineValue::List(ref items) = args[0] {
                let mut cols = UnmanagedVec::with_capacity_in(alloc, items.len());
                let mut ok = true;
                for it in items.iter() {
                    if let PipelineValue::Text(s) = it {
                        cols.push(alloc, s.as_str());
                    } else {
                        ok = false;
                        break;
                    }
                }
                let out = if !ok {
                    Err(PipelineError::new_in("`project` expects a list of column name strings", alloc))
                } else if let Some(mut proj) = tb.project(cols.as_slice(), alloc) {
                    proj.copy_plan_from(&tb, alloc);
                    let mut step = UnmanagedString::from_str_in(alloc, "Project([");
                    for (i, &c) in cols.iter().enumerate() {
                        if i > 0 {
                            step.push_str(alloc, ", ");
                        }
                        step.push_str(alloc, c);
                    }
                    step.push_str(alloc, "])");
                    proj.push_plan_step(step.as_str(), alloc);
                    step.free(alloc);
                    Ok(PipelineValue::Table(proj))
                } else {
                    Err(PipelineError::new_in("`project`: unknown column name", alloc))
                };
                cols.free(alloc);
                out
            } else {
                Err(PipelineError::new_in("`project` expects a list of column name strings", alloc))
            }
        }
        "join" => {
            if args.len() != 3 {
                Err(PipelineError::new_in("`join(other, left_col, right_col)` expects 3 arguments", alloc))
            } else if let (
                PipelineValue::Table(other),
                PipelineValue::Text(lcol),
                PipelineValue::Text(rcol),
            ) = (&args[0], &args[1], &args[2])
            {
                match tb.equi_join(other, lcol.as_str(), rcol.as_str(), alloc) {
                    Some(mut joined) => {
                        joined.copy_plan_from(&tb, alloc);
                        let mut step = UnmanagedString::from_str_in(alloc, "HashJoin(");
                        step.push_str(alloc, lcol.as_str());
                        step.push_str(alloc, " == ");
                        step.push_str(alloc, rcol.as_str());
                        step.push(alloc, ')');
                        joined.push_plan_step(step.as_str(), alloc);
                        step.free(alloc);
                        Ok(PipelineValue::Table(joined))
                    }
                    None => Err(PipelineError::new_in("`join`: unknown join column name", alloc)),
                }
            } else {
                Err(PipelineError::new_in(
                    "`join(other, left_col, right_col)` expects `(Table, String, String)`",
                    alloc,
                ))
            }
        }
        "bottlenecks" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`bottlenecks()` takes 0 arguments", alloc))
            } else {
                rank_bottlenecks_table(&tb, alloc)
                    .map(PipelineValue::Table)
                    .map_err(|message| PipelineError { message })
            }
        }
        "changepoints" => {
            if args.is_empty() {
                detect_changepoints_table(&tb, None, alloc)
                    .map(PipelineValue::Table)
                    .map_err(|message| PipelineError { message })
            } else if args.len() == 1 {
                if let PipelineValue::Text(ref metric) = args[0] {
                    detect_changepoints_table(&tb, Some(metric.as_str()), alloc)
                        .map(PipelineValue::Table)
                        .map_err(|message| PipelineError { message })
                } else {
                    Err(PipelineError::new_in(
                        "`changepoints(metric)` expects a metric column name string (default: \"cold_ms\")",
                        alloc,
                    ))
                }
            } else {
                Err(PipelineError::new_in(
                    "`changepoints(...)` expects 0 or 1 metric name argument",
                    alloc,
                ))
            }
        }
        "explain" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`explain()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::Text(tb.explain_in(alloc)))
            }
        }
        "to_tab" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`to_tab()` takes 0 arguments", alloc))
            } else {
                Ok(PipelineValue::Text(tb.render_tab_in(alloc)))
            }
        }
        "to_json" => {
            if !args.is_empty() {
                Err(PipelineError::new_in("`to_json()` takes 0 arguments", alloc))
            } else {
                let raw_alloc = alloc.alloc().clone();
                let val = tb.to_data_value(raw_alloc.clone());
                let text = match to_string_in(&val, JsonWriteOptions::COMPACT, raw_alloc) {
                    Ok(s) => UnmanagedString::from_str_in(alloc, s.as_str()),
                    Err(_) => UnmanagedString::from_str_in(alloc, "[]"),
                };
                Ok(PipelineValue::Text(text))
            }
        }
        other => {
            let mut msg = UnmanagedString::from_str_in(alloc, "unknown Table method `.");
            msg.push_str(alloc, other);
            msg.push_str(
                alloc,
                "` (known: where, sort_by, sort_by_desc, take, count, distinct, project, join, bottlenecks, changepoints, explain, to_tab, to_json)",
            );
            Err(PipelineError { message: msg })
        }
    };

    tb.free(alloc);
    args.free_elements_with(alloc);
    res
}

fn eval_table_where<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    tb: &TableValue<'id>,
    cl: &PersistedClosure<'id>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<TableValue<'id>, PipelineError<'id>> {
    if cl.params.len() != 1 {
        return Err(PipelineError::new_in("`Table.where(|r| ...)` closure must take 1 parameter", alloc));
    }
    let param = cl.params[0].as_str();
    let body = cl.body_src.as_str();

    let mut columns = UnmanagedVec::with_capacity_in(alloc, tb.columns.len());
    for c in tb.columns.iter() {
        columns.push(alloc, c.clone_in(alloc));
    }
    let mut rows: UnmanagedVec<'id, UnmanagedVec<'id, CellValue<'id>>> = UnmanagedVec::new();

    for r in tb.rows.iter() {
        let mut rcols = UnmanagedVec::with_capacity_in(alloc, tb.columns.len());
        for c in tb.columns.iter() {
            rcols.push(alloc, c.clone_in(alloc));
        }
        let mut rcells = UnmanagedVec::with_capacity_in(alloc, r.len());
        for cell in r.iter() {
            rcells.push(alloc, cell.clone_in(alloc));
        }
        let base = ctx.locals.len();
        for cap in cl.captures.iter() {
            ctx.push_local(cap.name.as_str(), LocalValue::Pipeline(cap.value.clone_in(alloc)), alloc);
        }
        ctx.push_local(param, LocalValue::TableRow { columns: rcols, cells: rcells }, alloc);
        let res = eval_snippet_expr(body, ctx, alloc);
        ctx.pop_locals(base, alloc);
        let v = match res {
            Ok(v) => v,
            Err(e) => {
                columns.free_elements_with(alloc);
                let mut rows_drop = rows;
                while let Some(row) = rows_drop.pop() {
                    row.free_elements_with(alloc);
                }
                rows_drop.free(alloc);
                return Err(e);
            }
        };
        let keep = match as_bool(&v, alloc) {
            Ok(b) => b,
            Err(e) => {
                v.free(alloc);
                columns.free_elements_with(alloc);
                let mut rows_drop = rows;
                while let Some(row) = rows_drop.pop() {
                    row.free_elements_with(alloc);
                }
                rows_drop.free(alloc);
                return Err(e);
            }
        };
        v.free(alloc);
        if keep {
            let mut row = UnmanagedVec::with_capacity_in(alloc, r.len());
            for cell in r.iter() {
                row.push(alloc, cell.clone_in(alloc));
            }
            rows.push(alloc, row);
        }
    }

    let mut out = TableValue::new(columns, rows);
    out.copy_plan_from(tb, alloc);
    let mut step = UnmanagedString::from_str_in(alloc, "Filter(pure: ");
    step.push_str(alloc, body);
    step.push(alloc, ')');
    out.push_plan_step(step.as_str(), alloc);
    step.free(alloc);
    Ok(out)
}

fn eval_snippet_expr<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    src: &str,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, PipelineError<'id>> {
    let toks = tokenize(src, alloc);
    let mut p = Parser::new(src, toks.as_slice());
    let prev_pure = ctx.in_pure_callback;
    ctx.in_pure_callback = true;
    let res = eval_expr(&mut p, ctx, alloc);
    ctx.in_pure_callback = prev_pure;
    let trailing = p.peek();
    toks.free(alloc);
    match res {
        Ok(v) => {
            if let Some(extra) = trailing {
                let mut msg = UnmanagedString::from_str_in(alloc, "unexpected token `");
                msg.push_str(alloc, extra.text);
                msg.push_str(alloc, "` inside closure");
                v.free(alloc);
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

fn dispatch_check_batch<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    cs: &CrateSet<'id>,
    opt_rec: Option<&PipelineValue<'id>>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), PipelineError<'id>> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`.check(...)` cannot be called inside a pure predicate or fixpoint step",
            alloc,
        ));
    }
    let raw_alloc = alloc.alloc().clone();
    let erased = blaze_own::Erased::new(&raw_alloc);
    let spec_alloc: Alloc<'_> = erased.handle();
    let spec = build_check_spec_from_value(cs, ctx.catalog, opt_rec, spec_alloc, alloc)?;
    if ctx.short_circuit_skip || !*ctx.all_actions_ok {
        return Ok(());
    }
    if cs.is_empty() {
        ctx.action_log.push(
            alloc,
            ActionLogRow {
                action: UnmanagedString::from_str_in(alloc, "check"),
                status: UnmanagedString::from_str_in(alloc, "skipped"),
                crates_count: 0,
                mode: UnmanagedString::from_str_in(alloc, "empty"),
                wall_ms: 0,
                summary: UnmanagedString::from_str_in(alloc, "empty CrateSet (0 crates matched)"),
            },
        );
        return Ok(());
    }
    let crates_count = spec.packages.len() as i64;
    let exec = ctx.host.execute_check(&spec, alloc);
    *ctx.actions_dispatched += 1;
    if !exec.ok {
        *ctx.all_actions_ok = false;
    }
    ctx.action_log.push(
        alloc,
        ActionLogRow {
            action: UnmanagedString::from_str_in(alloc, "check"),
            status: UnmanagedString::from_str_in(alloc, if exec.ok { "ok" } else { "failed" }),
            crates_count,
            mode: UnmanagedString::from_str_in(alloc, "check"),
            wall_ms: exec.wall_ms as i64,
            summary: exec.summary,
        },
    );
    Ok(())
}

fn dispatch_build_batch<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    cs: &CrateSet<'id>,
    opt_rec: Option<&PipelineValue<'id>>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), PipelineError<'id>> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`.build(...)` cannot be called inside a pure predicate or fixpoint step",
            alloc,
        ));
    }
    let raw_alloc = alloc.alloc().clone();
    let erased = blaze_own::Erased::new(&raw_alloc);
    let spec_alloc: Alloc<'_> = erased.handle();
    let spec = build_spec_from_value(cs, ctx.catalog, opt_rec, spec_alloc, alloc)?;
    if ctx.short_circuit_skip || !*ctx.all_actions_ok {
        return Ok(());
    }
    if cs.is_empty() {
        ctx.action_log.push(
            alloc,
            ActionLogRow {
                action: UnmanagedString::from_str_in(alloc, "build"),
                status: UnmanagedString::from_str_in(alloc, "skipped"),
                crates_count: 0,
                mode: UnmanagedString::from_str_in(alloc, "empty"),
                wall_ms: 0,
                summary: UnmanagedString::from_str_in(alloc, "empty CrateSet (0 crates matched)"),
            },
        );
        return Ok(());
    }
    let crates_count = spec.packages.len() as i64;
    let mode_label = UnmanagedString::from_str_in(alloc, spec.emit.cli_str());
    let exec = ctx.host.execute_build(&spec, alloc);
    *ctx.actions_dispatched += 1;
    if !exec.ok {
        *ctx.all_actions_ok = false;
    }
    ctx.action_log.push(
        alloc,
        ActionLogRow {
            action: UnmanagedString::from_str_in(alloc, "build"),
            status: UnmanagedString::from_str_in(alloc, if exec.ok { "ok" } else { "failed" }),
            crates_count,
            mode: mode_label,
            wall_ms: exec.wall_ms as i64,
            summary: exec.summary,
        },
    );
    Ok(())
}

fn dispatch_test_batch<'id, A: Allocator + Clone, H: PipelineHost<'id, A>>(
    cs: &CrateSet<'id>,
    opt_rec: Option<&PipelineValue<'id>>,
    ctx: &mut EvalCtx<'_, 'id, A, H>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), PipelineError<'id>> {
    if ctx.in_pure_callback {
        return Err(PipelineError::new_in(
            "`.test(...)` cannot be called inside a pure predicate or fixpoint step",
            alloc,
        ));
    }
    let raw_alloc = alloc.alloc().clone();
    let erased = blaze_own::Erased::new(&raw_alloc);
    let spec_alloc: Alloc<'_> = erased.handle();
    let spec = build_test_spec_from_value(cs, ctx.catalog, opt_rec, spec_alloc, alloc)?;
    if ctx.short_circuit_skip || !*ctx.all_actions_ok {
        return Ok(());
    }
    if cs.is_empty() {
        ctx.action_log.push(
            alloc,
            ActionLogRow {
                action: UnmanagedString::from_str_in(alloc, "test"),
                status: UnmanagedString::from_str_in(alloc, "skipped"),
                crates_count: 0,
                mode: UnmanagedString::from_str_in(alloc, "empty"),
                wall_ms: 0,
                summary: UnmanagedString::from_str_in(alloc, "empty CrateSet (0 crates matched)"),
            },
        );
        return Ok(());
    }
    let crates_count = spec.packages.len() as i64;
    let mode_label = match &spec.filter {
        Some(f) => UnmanagedString::from_str_in(alloc, f.as_str()),
        None => UnmanagedString::from_str_in(alloc, "all"),
    };
    let exec = ctx.host.execute_test(&spec, alloc);
    *ctx.actions_dispatched += 1;
    if !exec.ok {
        *ctx.all_actions_ok = false;
    }
    ctx.action_log.push(
        alloc,
        ActionLogRow {
            action: UnmanagedString::from_str_in(alloc, "test"),
            status: UnmanagedString::from_str_in(alloc, if exec.ok { "ok" } else { "failed" }),
            crates_count,
            mode: mode_label,
            wall_ms: exec.wall_ms as i64,
            summary: exec.summary,
        },
    );
    Ok(())
}

fn build_spec_from_value<'a, 'id, A: Allocator>(
    cs: &CrateSet<'id>,
    catalog: &WorkspaceCatalog<'id>,
    opt_rec: Option<&PipelineValue<'id>>,
    spec_alloc: Alloc<'a>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<BuildSpec<Alloc<'a>>, PipelineError<'id>> {
    let mut spec = BuildSpec::default_in(spec_alloc);
    for &idx in cs.indices() {
        if let Some(krate) = catalog.get(idx) {
            spec.packages.push(String::from_str_in(krate.name.as_str(), spec_alloc));
        }
    }
    let Some(val) = opt_rec else {
        return Ok(spec);
    };
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in(
            "`.build(...)` expects a record `.{ emit: ..., profile: ... }` or `BuildSpec { ... }`",
            alloc,
        ));
    };
    if let Some(tag) = type_tag
        && tag.as_str() != "BuildSpec"
    {
        return Err(PipelineError::new_in(
            "`.build(...)` expects an untagged record `.{ ... }` or `BuildSpec { ... }`",
            alloc,
        ));
    }

    // Pass 1: parse `profile` first so `emit: Standalone` resolves its default `LinkMode`.
    for f in fields.iter() {
        if f.key.as_str() == "profile" {
            let PipelineValue::Text(ref s) = f.value else {
                return Err(PipelineError::new_in("`profile` must be `Dev` or `Release`", alloc));
            };
            spec.profile = Profile::parse(s.as_str()).ok_or_else(|| {
                PipelineError::new_in("invalid `profile` (valid: `Dev`/`\"dev\"`, `Release`/`\"release\"`)", alloc)
            })?;
        }
    }

    // Pass 2: validate and apply every field strictly (unknown keys refused!).
    for f in fields.iter() {
        match f.key.as_str() {
            "profile" => {}
            "emit" => {
                spec.emit = decode_emit_from_pipeline_value(&f.value, spec.profile, alloc)?;
            }
            "bin" => match &f.value {
                PipelineValue::Text(s) => spec.bin = Some(String::from_str_in(s.as_str(), spec_alloc)),
                PipelineValue::Null => spec.bin = None,
                _ => return Err(PipelineError::new_in("`bin` must be a string", alloc)),
            },
            "out" => match &f.value {
                PipelineValue::Text(s) => spec.out = Some(String::from_str_in(s.as_str(), spec_alloc)),
                PipelineValue::Null => spec.out = None,
                _ => return Err(PipelineError::new_in("`out` must be a string", alloc)),
            },
            "out_dir" => match &f.value {
                PipelineValue::Text(s) => spec.out_dir = Some(String::from_str_in(s.as_str(), spec_alloc)),
                PipelineValue::Null => spec.out_dir = None,
                _ => return Err(PipelineError::new_in("`out_dir` must be a string", alloc)),
            },
            "pgo_profile" => match &f.value {
                PipelineValue::Text(s) => {
                    spec.pgo_profile = Some(String::from_str_in(s.as_str(), spec_alloc))
                }
                PipelineValue::Null => spec.pgo_profile = None,
                _ => return Err(PipelineError::new_in("`pgo_profile` must be a string", alloc)),
            },
            "targets" => match &f.value {
                PipelineValue::List(items) => {
                    for it in items.iter() {
                        if let PipelineValue::Text(s) = it {
                            spec.targets.push(String::from_str_in(s.as_str(), spec_alloc));
                        } else {
                            return Err(PipelineError::new_in("`targets` entries must be strings", alloc));
                        }
                    }
                }
                _ => return Err(PipelineError::new_in("`targets` must be a list of target triples", alloc)),
            },
            "opt_all" => match f.value {
                PipelineValue::Bool(b) => spec.opt_all = b,
                _ => return Err(PipelineError::new_in("`opt_all` must be a boolean", alloc)),
            },
            "allow_unsafe" => match f.value {
                PipelineValue::Bool(b) => spec.allow_unsafe = b,
                _ => return Err(PipelineError::new_in("`allow_unsafe` must be a boolean", alloc)),
            },
            "workers" => match f.value {
                PipelineValue::Int(n) if n >= 1 && n <= i64::from(u32::MAX) => {
                    spec.workers = Some(n as u32)
                }
                _ => return Err(PipelineError::new_in("`workers` must be an integer >= 1", alloc)),
            },
            "stats" => match f.value {
                PipelineValue::Bool(b) => spec.debug.stats = b,
                _ => return Err(PipelineError::new_in("`stats` must be a boolean", alloc)),
            },
            unknown => {
                let mut msg = UnmanagedString::from_str_in(alloc, "unknown BuildSpec field `");
                msg.push_str(alloc, unknown);
                msg.push_str(
                    alloc,
                    "` (known: emit, profile, bin, targets, out, out_dir, pgo_profile, opt_all, allow_unsafe, workers, stats)",
                );
                return Err(PipelineError { message: msg });
            }
        }
    }

    if let Err(msg) = spec.validate() {
        return Err(PipelineError::new_in(msg, alloc));
    }
    Ok(spec)
}

fn decode_emit_from_pipeline_value<'id, A: Allocator>(
    val: &PipelineValue<'id>,
    profile: Profile,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<EmitMode, PipelineError<'id>> {
    match val {
        PipelineValue::Text(s) => {
            EmitMode::parse_cli_shorthand(s.as_str(), profile).map_err(|e| PipelineError::new_in(e, alloc))
        }
        PipelineValue::Record { type_tag, fields } => {
            let tag_is_standalone = type_tag.as_ref().is_some_and(|t| t.as_str() == "Standalone");
            if let Some(tag) = type_tag
                && !tag_is_standalone
            {
                return Err(PipelineError::new_in(
                    "invalid `emit` record tag (expected `Standalone { link: Full | Incremental }`)",
                    alloc,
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
                    alloc,
                ));
            }
            if !tag_is_standalone && !kind_is_standalone {
                return Err(PipelineError::new_in(
                    "invalid `emit` record (expected `Jit`, `Precompiled`, `Bundle`, or `Standalone { link: Full | Incremental, lto: Thin | Full }`)",
                    alloc,
                ));
            }
            let mut link = LinkMode::default_for_profile(profile);
            let mut lto = LtoMode::Thin;
            for f in fields.iter() {
                match f.key.as_str() {
                    "kind" => {}
                    "link" => {
                        let PipelineValue::Text(ref ls) = f.value else {
                            return Err(PipelineError::new_in("`Standalone.link` must be `Full` or `Incremental`", alloc));
                        };
                        link = LinkMode::parse(ls.as_str()).ok_or_else(|| {
                            PipelineError::new_in("invalid `link` mode (valid: `Full`, `Incremental`)", alloc)
                        })?;
                    }
                    "lto" => {
                        let PipelineValue::Text(ref ls) = f.value else {
                            return Err(PipelineError::new_in("`Standalone.lto` must be `Thin` or `Full`", alloc));
                        };
                        lto = LtoMode::parse(ls.as_str()).ok_or_else(|| {
                            PipelineError::new_in("invalid `lto` mode (valid: `Thin`, `Full`)", alloc)
                        })?;
                    }
                    unknown => {
                        let mut msg = UnmanagedString::from_str_in(alloc, "unknown Standalone field `");
                        msg.push_str(alloc, unknown);
                        msg.push_str(alloc, "` (known: link, lto)");
                        return Err(PipelineError { message: msg });
                    }
                }
            }
            Ok(EmitMode::Standalone { link, lto })
        }
        _ => Err(PipelineError::new_in(
            "`emit` must be `Jit`, `Precompiled`, `Bundle`, or `Standalone { link: Full | Incremental, lto: Thin | Full }`",
            alloc,
        )),
    }
}

fn build_test_spec_from_value<'a, 'id, A: Allocator>(
    cs: &CrateSet<'id>,
    catalog: &WorkspaceCatalog<'id>,
    opt_rec: Option<&PipelineValue<'id>>,
    spec_alloc: Alloc<'a>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<TestSpec<Alloc<'a>>, PipelineError<'id>> {
    let mut spec = TestSpec::default_in(spec_alloc);
    for &idx in cs.indices() {
        if let Some(krate) = catalog.get(idx) {
            spec.packages.push(String::from_str_in(krate.name.as_str(), spec_alloc));
        }
    }
    let Some(val) = opt_rec else {
        return Ok(spec);
    };
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in(
            "`.test(...)` expects a record `.{ filter: \"...\", workers: ... }` or `TestSpec { ... }`",
            alloc,
        ));
    };
    if let Some(tag) = type_tag
        && tag.as_str() != "TestSpec"
    {
        return Err(PipelineError::new_in(
            "`.test(...)` expects an untagged record `.{ ... }` or `TestSpec { ... }`",
            alloc,
        ));
    }
    for f in fields.iter() {
        match f.key.as_str() {
            "filter" => match &f.value {
                PipelineValue::Text(s) => {
                    spec.filter = Some(String::from_str_in(s.as_str(), spec_alloc))
                }
                PipelineValue::Null => spec.filter = None,
                _ => return Err(PipelineError::new_in("`filter` must be a string", alloc)),
            },
            "workers" => match f.value {
                PipelineValue::Int(n) if n >= 1 && n <= i64::from(u32::MAX) => {
                    spec.workers = Some(n as u32)
                }
                _ => return Err(PipelineError::new_in("`workers` must be an integer >= 1", alloc)),
            },
            "lib" => match f.value {
                PipelineValue::Bool(b) => spec.lib = b,
                _ => return Err(PipelineError::new_in("`lib` must be a boolean", alloc)),
            },
            "doc" => match f.value {
                PipelineValue::Bool(b) => spec.doc = b,
                _ => return Err(PipelineError::new_in("`doc` must be a boolean", alloc)),
            },
            "fail_fast" => match f.value {
                PipelineValue::Bool(b) => spec.fail_fast = Some(b),
                _ => return Err(PipelineError::new_in("`fail_fast` must be a boolean", alloc)),
            },
            "allow_unsafe" => match f.value {
                PipelineValue::Bool(b) => spec.allow_unsafe = b,
                _ => return Err(PipelineError::new_in("`allow_unsafe` must be a boolean", alloc)),
            },
            "stats" => match f.value {
                PipelineValue::Bool(b) => spec.debug.stats = b,
                _ => return Err(PipelineError::new_in("`stats` must be a boolean", alloc)),
            },
            unknown => {
                let mut msg = UnmanagedString::from_str_in(alloc, "unknown TestSpec field `");
                msg.push_str(alloc, unknown);
                msg.push_str(
                    alloc,
                    "` (known: filter, workers, lib, doc, fail_fast, allow_unsafe, stats)",
                );
                return Err(PipelineError { message: msg });
            }
        }
    }
    Ok(spec)
}

fn build_check_spec_from_value<'a, 'id, A: Allocator>(
    cs: &CrateSet<'id>,
    catalog: &WorkspaceCatalog<'id>,
    opt_rec: Option<&PipelineValue<'id>>,
    spec_alloc: Alloc<'a>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CheckSpec<Alloc<'a>>, PipelineError<'id>> {
    let mut spec = CheckSpec::default_in(spec_alloc);
    for &idx in cs.indices() {
        if let Some(krate) = catalog.get(idx) {
            spec.packages.push(String::from_str_in(krate.name.as_str(), spec_alloc));
        }
    }
    let Some(val) = opt_rec else {
        return Ok(spec);
    };
    let PipelineValue::Record { type_tag, fields } = val else {
        return Err(PipelineError::new_in("`.check(...)` expects a record `.{ ... }`", alloc));
    };
    if let Some(tag) = type_tag
        && tag.as_str() != "CheckSpec"
    {
        return Err(PipelineError::new_in(
            "`.check(...)` expects an untagged record `.{ ... }` or `CheckSpec { ... }`",
            alloc,
        ));
    }
    for f in fields.iter() {
        match f.key.as_str() {
            "targets" => match &f.value {
                PipelineValue::List(items) => {
                    for it in items.iter() {
                        if let PipelineValue::Text(s) = it {
                            spec.targets.push(String::from_str_in(s.as_str(), spec_alloc));
                        } else {
                            return Err(PipelineError::new_in("`targets` entries must be strings", alloc));
                        }
                    }
                }
                _ => return Err(PipelineError::new_in("`targets` must be a list of target triples", alloc)),
            },
            "verify" => match f.value {
                PipelineValue::Bool(b) => spec.verify = Some(b),
                _ => return Err(PipelineError::new_in("`verify` must be a boolean", alloc)),
            },
            "certify" => match f.value {
                PipelineValue::Bool(b) => spec.certify = b,
                _ => return Err(PipelineError::new_in("`certify` must be a boolean", alloc)),
            },
            "matrix" => match &f.value {
                PipelineValue::Text(s) => {
                    spec.matrix = CfgMatrixMode::parse(s.as_str()).ok_or_else(|| {
                        PipelineError::new_in(
                            "invalid `matrix` mode (valid: `Default`/`\"default\"`, `AllCfgs`/`\"all_cfgs\"`)",
                            alloc,
                        )
                    })?;
                }
                _ => {
                    return Err(PipelineError::new_in(
                        "`matrix` must be `Default` or `AllCfgs`",
                        alloc,
                    ));
                }
            },
            "allow_unsafe" => match f.value {
                PipelineValue::Bool(b) => spec.allow_unsafe = b,
                _ => return Err(PipelineError::new_in("`allow_unsafe` must be a boolean", alloc)),
            },
            "workers" => match f.value {
                PipelineValue::Int(n) if n >= 1 && n <= i64::from(u32::MAX) => {
                    spec.workers = Some(n as u32)
                }
                _ => return Err(PipelineError::new_in("`workers` must be an integer >= 1", alloc)),
            },
            "stats" => match f.value {
                PipelineValue::Bool(b) => spec.debug.stats = b,
                _ => return Err(PipelineError::new_in("`stats` must be a boolean", alloc)),
            },
            unknown => {
                let mut msg = UnmanagedString::from_str_in(alloc, "unknown CheckSpec field `");
                msg.push_str(alloc, unknown);
                msg.push_str(
                    alloc,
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
pub struct RestoredSession<'id> {
    pub edition: ReplEdition,
    pub turn: u64,
    pub workspace_fingerprint: [u8; 32],
    pub fingerprint_matched: bool,
    pub env: PipelineEnv<'id>,
}

impl<'id> RestoredSession<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.env.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RestoredSession<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Telemetry returned by [`encode_session_snapshot_json`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SnapshotSaveStats {
    pub persisted_bindings: usize,
    pub skipped_ephemeral: usize,
}

/// Serialize persistent bindings (`CrateSet`, `Table`, `Record`, `Scalar`, `Closure::Ast`, and
/// relocatable `CompiledClosureRef`) to a deterministic `BLZREPL1` JSON snapshot.
///
/// Explicitly skips [`PipelineValue::EphemeralHandle`] bindings (reporting the skipped count) so
/// non-persistent OS/runtime handles NEVER corrupt the `.blzrepl` file.
pub fn encode_session_snapshot_json<'id, A: Allocator + Clone>(
    env: &PipelineEnv<'id>,
    catalog: &WorkspaceCatalog<'id>,
    edition: ReplEdition,
    turn: u64,
    alloc: &BrandedAlloc<'id, A>,
) -> (UnmanagedString<'id>, SnapshotSaveStats) {
    let raw_alloc = alloc.alloc().clone();
    let mut root = Map::new_in(raw_alloc.clone());
    put_str(&mut root, "magic", SNAPSHOT_MAGIC, &raw_alloc);
    root.insert(
        String::from_str_in("version", raw_alloc.clone()),
        Value::Int(Int::from_u64(u64::from(SNAPSHOT_VERSION))),
    );
    put_str(&mut root, "edition", edition.as_str(), &raw_alloc);
    root.insert(String::from_str_in("turn", raw_alloc.clone()), Value::Int(Int::from_u64(turn)));
    let fp = catalog.fingerprint();
    let fp_hex = blaze_hex::encode_array::<32, 64>(&fp);
    if let Ok(fp_str) = core::str::from_utf8(&fp_hex) {
        put_str(&mut root, "workspace_fingerprint", fp_str, &raw_alloc);
    }

    let mut persisted_bindings = 0usize;
    let mut skipped_ephemeral = 0usize;
    let mut binding_list = Vec::new_in(raw_alloc.clone());
    for b in env.bindings() {
        if !b.value.is_persistent() {
            skipped_ephemeral += 1;
            continue;
        }
        let mut bm = Map::with_capacity_in(2, raw_alloc.clone());
        put_str(&mut bm, "name", b.name.as_str(), &raw_alloc);
        bm.insert(
            String::from_str_in("value", raw_alloc.clone()),
            encode_pipeline_value(&b.value, catalog, raw_alloc.clone()),
        );
        binding_list.push(Value::Map(bm));
        persisted_bindings += 1;
    }
    root.insert(String::from_str_in("bindings", raw_alloc.clone()), Value::List(binding_list));

    let text = match to_string_in(&Value::Map(root), JsonWriteOptions::COMPACT, raw_alloc) {
        Ok(s) => UnmanagedString::from_str_in(alloc, s.as_str()),
        Err(_) => unreachable!("BLZREPL1 snapshot contains only JSON-safe values"),
    };
    (text, SnapshotSaveStats { persisted_bindings, skipped_ephemeral })
}

/// Strictly decode a `BLZREPL1` `.blzrepl` snapshot against the current `catalog`, re-resolving
/// `CrateSet` package names into deterministic topological order and restoring all pure values
/// and relocatable closures.
pub fn decode_session_snapshot_json<'id, A: Allocator + Clone>(
    json: &str,
    catalog: &WorkspaceCatalog<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<RestoredSession<'id>, PipelineError<'id>> {
    let raw_alloc = alloc.alloc().clone();
    let val = read_in(json.as_bytes(), JsonLimits::SHIPPED, raw_alloc.clone()).map_err(|_| {
        PipelineError::new_in("corrupt `.blzrepl` snapshot: invalid JSON syntax", alloc)
    })?;
    let cursor = Cursor::root(&val, raw_alloc.clone());

    let mut built_snapshot: Option<(ReplEdition, u64, [u8; 32], PipelineEnv<'id>)> = None;
    let parsed: Result<(), ShapeError<A>> = cursor.fields(|f| {
        let magic: String<A> = f.take("magic")?;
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
        let fp_str: String<A> = f.take("workspace_fingerprint")?;
        let fp = decode_hex_32(fp_str.as_str()).ok_or_else(|| {
            cursor.invalid("workspace_fingerprint", &"expected 64 lowercase hex chars")
        })?;

        let b_cursor = f.cursor("bindings")?;
        let items = b_cursor.list()?;
        let mut env = PipelineEnv::new();
        for item_val in items.iter() {
            let ic = Cursor::root(item_val, raw_alloc.clone());
            let mut built_entry: Option<(String<A>, PipelineValue<'id>)> = None;
            let entry_res: Result<(), ShapeError<A>> = ic.fields(|ef| {
                let name: String<A> = ef.take("name")?;
                let vc = ef.cursor("value")?;
                let pv = decode_pipeline_value(&vc, catalog, alloc)?;
                if let Some((_, old_pv)) = replace_linear(&mut built_entry, Some((name, pv))) {
                    old_pv.free(alloc);
                }
                Ok(())
            });
            match entry_res {
                Ok(()) => {
                    let (name, pv) = built_entry.expect("binding entry populated");
                    if env.get(name.as_str()).is_some() {
                        pv.free(alloc);
                        env.free(alloc);
                        return Err(ic.invalid("bindings", &"duplicate binding name in snapshot"));
                    }
                    env.set(name.as_str(), pv, alloc);
                }
                Err(err) => {
                    if let Some((_, pv)) = built_entry {
                        pv.free(alloc);
                    }
                    env.free(alloc);
                    return Err(err);
                }
            }
        }
        if let Some((_, _, _, old_env)) =
            replace_linear(&mut built_snapshot, Some((edition, turn, fp, env)))
        {
            old_env.free(alloc);
        }
        Ok(())
    });

    match parsed {
        Ok(()) => {
            let (edition, turn, workspace_fingerprint, env) =
                built_snapshot.expect("snapshot populated");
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
                env.free(alloc);
            }
            let mut msg = UnmanagedString::from_str_in(alloc, "invalid `.blzrepl` snapshot: ");
            let rendered = blaze_own::format_in!(raw_alloc, "{err}");
            msg.push_str(alloc, rendered.as_str());
            Err(PipelineError { message: msg })
        }
    }
}

fn encode_pipeline_value<B: Allocator + Clone>(
    val: &PipelineValue<'_>,
    catalog: &WorkspaceCatalog<'_>,
    alloc: B,
) -> Value<B> {
    let mut m = Map::new_in(alloc.clone());
    match val {
        PipelineValue::Null => {
            put_str(&mut m, "kind", "null", &alloc);
        }
        PipelineValue::Bool(b) => {
            put_str(&mut m, "kind", "bool", &alloc);
            m.insert(String::from_str_in("v", alloc), Value::Bool(*b));
        }
        PipelineValue::Int(n) => {
            put_str(&mut m, "kind", "int", &alloc);
            m.insert(String::from_str_in("v", alloc), Value::Int(Int::from_i64(*n)));
        }
        PipelineValue::Float(n) => {
            put_str(&mut m, "kind", "float", &alloc);
            m.insert(
                String::from_str_in("v", alloc),
                Value::Float(if n.is_finite() { *n } else { 0.0 }),
            );
        }
        PipelineValue::Text(s) => {
            put_str(&mut m, "kind", "text", &alloc);
            put_str(&mut m, "v", s.as_str(), &alloc);
        }
        PipelineValue::List(items) => {
            put_str(&mut m, "kind", "list", &alloc);
            let mut list = Vec::with_capacity_in(items.len(), alloc.clone());
            for item in items.iter() {
                list.push(encode_pipeline_value(item, catalog, alloc.clone()));
            }
            m.insert(String::from_str_in("items", alloc), Value::List(list));
        }
        PipelineValue::Record { type_tag, fields } => {
            put_str(&mut m, "kind", "record", &alloc);
            if let Some(tag) = type_tag {
                put_str(&mut m, "type_tag", tag.as_str(), &alloc);
            }
            let mut flist = Vec::with_capacity_in(fields.len(), alloc.clone());
            for f in fields.iter() {
                let mut fm = Map::with_capacity_in(2, alloc.clone());
                put_str(&mut fm, "k", f.key.as_str(), &alloc);
                fm.insert(
                    String::from_str_in("v", alloc.clone()),
                    encode_pipeline_value(&f.value, catalog, alloc.clone()),
                );
                flist.push(Value::Map(fm));
            }
            m.insert(String::from_str_in("fields", alloc), Value::List(flist));
        }
        PipelineValue::CrateSet(cs) => {
            put_str(&mut m, "kind", "crate_set", &alloc);
            let mut names = Vec::with_capacity_in(cs.len(), alloc.clone());
            for &idx in cs.indices() {
                if let Some(krate) = catalog.get(idx) {
                    names.push(Value::Text(String::from_str_in(krate.name.as_str(), alloc.clone())));
                }
            }
            m.insert(String::from_str_in("packages", alloc), Value::List(names));
        }
        PipelineValue::Table(tb) => {
            put_str(&mut m, "kind", "table", &alloc);
            let mut cols = Vec::with_capacity_in(tb.columns.len(), alloc.clone());
            for c in tb.columns.iter() {
                cols.push(Value::Text(String::from_str_in(c.as_str(), alloc.clone())));
            }
            m.insert(String::from_str_in("columns", alloc.clone()), Value::List(cols));
            let mut rows = Vec::with_capacity_in(tb.rows.len(), alloc.clone());
            for r in tb.rows.iter() {
                let mut row_vals = Vec::with_capacity_in(r.len(), alloc.clone());
                for cell in r.iter() {
                    row_vals.push(cell.to_data_value(alloc.clone()));
                }
                rows.push(Value::List(row_vals));
            }
            m.insert(String::from_str_in("rows", alloc), Value::List(rows));
        }
        PipelineValue::Closure(cl) => {
            put_str(&mut m, "kind", "closure", &alloc);
            let mut params = Vec::with_capacity_in(cl.params.len(), alloc.clone());
            for p in cl.params.iter() {
                params.push(Value::Text(String::from_str_in(p.as_str(), alloc.clone())));
            }
            m.insert(String::from_str_in("params", alloc.clone()), Value::List(params));
            put_str(&mut m, "body_src", cl.body_src.as_str(), &alloc);
            let mut caps = Vec::with_capacity_in(cl.captures.len(), alloc.clone());
            for cap in cl.captures.iter() {
                let mut cm = Map::with_capacity_in(2, alloc.clone());
                put_str(&mut cm, "name", cap.name.as_str(), &alloc);
                cm.insert(
                    String::from_str_in("value", alloc.clone()),
                    encode_pipeline_value(&cap.value, catalog, alloc.clone()),
                );
                caps.push(Value::Map(cm));
            }
            m.insert(String::from_str_in("captures", alloc.clone()), Value::List(caps));
            let mut ucaps = Vec::with_capacity_in(cl.using_caps.len(), alloc.clone());
            for u in cl.using_caps.iter() {
                ucaps.push(Value::Text(String::from_str_in(u.as_str(), alloc.clone())));
            }
            m.insert(String::from_str_in("using_caps", alloc.clone()), Value::List(ucaps));
            if let Some(comp) = &cl.compiled {
                let mut cm = Map::new_in(alloc.clone());
                let cid_hex = blaze_hex::encode_array::<32, 64>(&comp.code_id);
                if let Ok(cid_str) = core::str::from_utf8(&cid_hex) {
                    put_str(&mut cm, "code_id", cid_str, &alloc);
                }
                let env_hex = encode_hex_bytes(comp.env_bytes.as_slice(), alloc.clone());
                cm.insert(String::from_str_in("env_hex", alloc.clone()), Value::Text(env_hex));
                cm.insert(
                    String::from_str_in("base_offset", alloc.clone()),
                    Value::Int(Int::from_u64(comp.base_offset)),
                );
                let mut cucaps = Vec::with_capacity_in(comp.using_caps.len(), alloc.clone());
                for u in comp.using_caps.iter() {
                    cucaps.push(Value::Text(String::from_str_in(u.as_str(), alloc.clone())));
                }
                cm.insert(String::from_str_in("using_caps", alloc.clone()), Value::List(cucaps));
                m.insert(String::from_str_in("compiled", alloc), Value::Map(cm));
            }
        }
        PipelineValue::EphemeralHandle { .. } => {
            unreachable!("non-persistent EphemeralHandle must be filtered before encoding")
        }
    }
    Value::Map(m)
}

fn decode_pipeline_value<'id, A: Allocator + Clone>(
    c: &Cursor<'_, '_, A>,
    catalog: &WorkspaceCatalog<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PipelineValue<'id>, ShapeError<A>> {
    let raw_alloc = alloc.alloc().clone();
    let mut built: Option<PipelineValue<'id>> = None;
    let res: Result<(), ShapeError<A>> = c.fields(|f| {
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
                let s: String<A> = f.take("v")?;
                PipelineValue::Text(UnmanagedString::from_str_in(alloc, s.as_str()))
            }
            4 => {
                let items = f.cursor("items")?.list()?;
                let mut out = UnmanagedVec::with_capacity_in(alloc, items.len());
                for item in items {
                    let ic = Cursor::root(item, raw_alloc.clone());
                    match decode_pipeline_value(&ic, catalog, alloc) {
                        Ok(v) => out.push(alloc, v),
                        Err(e) => {
                            out.free_elements_with(alloc);
                            return Err(e);
                        }
                    }
                }
                PipelineValue::List(out)
            }
            5 => {
                let type_tag: Option<String<A>> = f.take_opt("type_tag")?;
                let flist = f.cursor("fields")?.list()?;
                let mut fields: UnmanagedVec<'id, RecordField<'id>> =
                    UnmanagedVec::with_capacity_in(alloc, flist.len());
                for item in flist {
                    let ic = Cursor::root(item, raw_alloc.clone());
                    let mut built_pair: Option<(String<A>, PipelineValue<'id>)> = None;
                    let pair = ic.fields(|ff| {
                        let k: String<A> = ff.take("k")?;
                        let vc = ff.cursor("v")?;
                        let v = decode_pipeline_value(&vc, catalog, alloc)?;
                        if let Some((_, old_v)) = replace_linear(&mut built_pair, Some((k, v))) {
                            old_v.free(alloc);
                        }
                        Ok::<(), ShapeError<A>>(())
                    });
                    match pair {
                        Ok(()) => {
                            let (k, v) = built_pair.expect("record field populated");
                            if fields
                                .iter()
                                .any(|existing: &RecordField<'id>| existing.key.as_str() == k.as_str())
                            {
                                v.free(alloc);
                                fields.free_elements_with(alloc);
                                return Err(ic.invalid("record.fields", &"duplicate record field key"));
                            }
                            fields.push(
                                alloc,
                                RecordField {
                                    key: UnmanagedString::from_str_in(alloc, k.as_str()),
                                    value: v,
                                },
                            );
                        }
                        Err(e) => {
                            if let Some((_, v)) = built_pair {
                                v.free(alloc);
                            }
                            fields.free_elements_with(alloc);
                            return Err(e);
                        }
                    }
                }
                PipelineValue::Record {
                    type_tag: type_tag.map(|t| UnmanagedString::from_str_in(alloc, t.as_str())),
                    fields,
                }
            }
            6 => {
                let pkgs: Vec<String<A>, A> = f.take("packages")?;
                let mut refs = UnmanagedVec::with_capacity_in(alloc, pkgs.len());
                for p in pkgs.iter() {
                    refs.push(alloc, p.as_str());
                }
                let cs = CrateSet::from_names(catalog, refs.as_slice(), alloc);
                refs.free(alloc);
                PipelineValue::CrateSet(cs)
            }
            7 => {
                // Validate and borrow all cursors BEFORE allocating unmanaged columns/rows!
                let cols_v: Vec<String<A>, A> = f.take("columns")?;
                let rows_v = f.cursor("rows")?.list()?;
                let mut columns = UnmanagedVec::with_capacity_in(alloc, cols_v.len());
                for col in cols_v.iter() {
                    columns.push(alloc, UnmanagedString::from_str_in(alloc, col.as_str()));
                }
                let mut rows: UnmanagedVec<'id, UnmanagedVec<'id, CellValue<'id>>> =
                    UnmanagedVec::with_capacity_in(alloc, rows_v.len());
                for r in rows_v {
                    let Value::List(cells_v) = r else {
                        columns.free_elements_with(alloc);
                        let mut rd = rows;
                        while let Some(row) = rd.pop() {
                            row.free_elements_with(alloc);
                        }
                        rd.free(alloc);
                        return Err(c.invalid("table.rows", &"each row must be a list"));
                    };
                    if cells_v.len() != columns.len() {
                        columns.free_elements_with(alloc);
                        let mut rd = rows;
                        while let Some(row) = rd.pop() {
                            row.free_elements_with(alloc);
                        }
                        rd.free(alloc);
                        return Err(c.invalid("table.rows", &"row width must match column count"));
                    }
                    let mut row = UnmanagedVec::with_capacity_in(alloc, cells_v.len());
                    for cv in cells_v.iter() {
                        match value_to_cell(cv, alloc) {
                            Ok(cell) => row.push(alloc, cell),
                            Err(msg) => {
                                row.free_elements_with(alloc);
                                columns.free_elements_with(alloc);
                                let mut rd = rows;
                                while let Some(prev_row) = rd.pop() {
                                    prev_row.free_elements_with(alloc);
                                }
                                rd.free(alloc);
                                return Err(c.invalid("table.rows", &msg));
                            }
                        }
                    }
                    rows.push(alloc, row);
                }
                PipelineValue::Table(TableValue::new(columns, rows))
            }
            8 => {
                // Validate all field cursors BEFORE allocating unmanaged buffers (zero leak on `?`).
                let params_v: Vec<String<A>, A> = f.take("params")?;
                let body_s: String<A> = f.take("body_src")?;
                let cap_list_opt = match f.cursor_opt("captures")? {
                    Some(cc) => Some(cc.list()?),
                    None => None,
                };
                let using_v: Vec<String<A>, A> = match f.cursor_opt("using_caps")? {
                    Some(uc) => uc.get()?,
                    None => Vec::new_in(raw_alloc.clone()),
                };
                let comp_cursor = f.cursor_opt("compiled")?;

                let mut params = UnmanagedVec::with_capacity_in(alloc, params_v.len());
                for p in params_v.iter() {
                    params.push(alloc, UnmanagedString::from_str_in(alloc, p.as_str()));
                }
                let mut captures = UnmanagedVec::new();
                if let Some(cap_list) = cap_list_opt {
                    for cap in cap_list {
                        let ic = Cursor::root(cap, raw_alloc.clone());
                        let mut built_cap: Option<(String<A>, PipelineValue<'id>)> = None;
                        let pair = ic.fields(|cf| {
                            let name: String<A> = cf.take("name")?;
                            let vc = cf.cursor("value")?;
                            let v = decode_pipeline_value(&vc, catalog, alloc)?;
                            if let Some((_, old_v)) =
                                replace_linear(&mut built_cap, Some((name, v)))
                            {
                                old_v.free(alloc);
                            }
                            Ok::<(), ShapeError<A>>(())
                        });
                        match pair {
                            Ok(()) => {
                                let (name, value) = built_cap.expect("capture populated");
                                captures.push(
                                    alloc,
                                    CapturedBinding {
                                        name: UnmanagedString::from_str_in(alloc, name.as_str()),
                                        value,
                                    },
                                );
                            }
                            Err(e) => {
                                if let Some((_, v)) = built_cap {
                                    v.free(alloc);
                                }
                                params.free_elements_with(alloc);
                                captures.free_elements_with(alloc);
                                return Err(e);
                            }
                        }
                    }
                }
                let mut using_caps = UnmanagedVec::with_capacity_in(alloc, using_v.len());
                for u in using_v.iter() {
                    using_caps.push(alloc, UnmanagedString::from_str_in(alloc, u.as_str()));
                }
                let compiled = if let Some(comp_c) = comp_cursor {
                    let mut built_comp: Option<CompiledClosureRef<'id>> = None;
                    let parsed_comp = comp_c.fields(|cf| {
                        let cid_s: String<A> = cf.take("code_id")?;
                        let code_id = decode_hex_32(cid_s.as_str()).ok_or_else(|| {
                            comp_c.invalid("compiled.code_id", &"expected 64 hex chars")
                        })?;
                        let env_hex: String<A> = cf.take("env_hex")?;
                        let base_offset: u64 = cf.take("base_offset")?;
                        let ulist: Vec<String<A>, A> = cf.take("using_caps")?;
                        let Some(env_bytes) = decode_hex_bytes(env_hex.as_str(), alloc) else {
                            return Err(comp_c.invalid(
                                "compiled.env_hex",
                                &"expected even-length hex string",
                            ));
                        };
                        let mut cucaps = UnmanagedVec::with_capacity_in(alloc, ulist.len());
                        for u in ulist.iter() {
                            cucaps.push(alloc, UnmanagedString::from_str_in(alloc, u.as_str()));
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
                            old_comp.free(alloc);
                        }
                        Ok::<(), ShapeError<A>>(())
                    });
                    match parsed_comp {
                        Ok(()) => Some(built_comp.expect("compiled closure populated")),
                        Err(e) => {
                            if let Some(comp) = built_comp {
                                comp.free(alloc);
                            }
                            params.free_elements_with(alloc);
                            captures.free_elements_with(alloc);
                            using_caps.free_elements_with(alloc);
                            return Err(e);
                        }
                    }
                } else {
                    None
                };
                PipelineValue::Closure(PersistedClosure {
                    params,
                    body_src: UnmanagedString::from_str_in(alloc, body_s.as_str()),
                    captures,
                    using_caps,
                    compiled,
                })
            }
            _ => unreachable!("`one_of` returns an index into the 9-element slice"),
        };
        if let Some(old_val) = replace_linear(&mut built, Some(val)) {
            old_val.free(alloc);
        }
        Ok(())
    });
    match res {
        Ok(()) => Ok(built.expect("pipeline value populated")),
        Err(err) => {
            if let Some(v) = built {
                v.free(alloc);
            }
            Err(err)
        }
    }
}

fn value_to_cell<'id, A: Allocator, B: Allocator>(
    v: &Value<B>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CellValue<'id>, &'static str> {
    match v {
        Value::Null => Ok(CellValue::Null),
        Value::Bool(b) => Ok(CellValue::Bool(*b)),
        Value::Int(n) => match n.as_i64() {
            Some(i) => Ok(CellValue::Int(i)),
            None => Err("table cell integer out of i64 range"),
        },
        Value::Float(f) => Ok(CellValue::Float(*f)),
        Value::Text(s) => Ok(CellValue::Text(UnmanagedString::from_str_in(alloc, s.as_str()))),
        Value::List(items) => {
            let mut out = UnmanagedVec::with_capacity_in(alloc, items.len());
            for it in items.iter() {
                if let Value::Text(s) = it {
                    out.push(alloc, UnmanagedString::from_str_in(alloc, s.as_str()));
                } else {
                    out.free_elements_with(alloc);
                    return Err("table cell list elements must be strings");
                }
            }
            Ok(CellValue::List(out))
        }
        _ => Err("unsupported table cell value kind"),
    }
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn clone_captures<'id, A: Allocator>(
    src: &UnmanagedVec<'id, CapturedBinding<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, CapturedBinding<'id>> {
    let mut out = UnmanagedVec::with_capacity_in(alloc, src.len());
    for c in src.iter() {
        out.push(alloc, c.clone_in(alloc));
    }
    out
}

fn as_bool<'id, A: Allocator>(
    v: &PipelineValue<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, PipelineError<'id>> {
    match *v {
        PipelineValue::Bool(b) => Ok(b),
        _ => {
            let mut msg = UnmanagedString::from_str_in(alloc, "expected Bool, found ");
            msg.push_str(alloc, v.type_name());
            Err(PipelineError { message: msg })
        }
    }
}

fn compare_pipeline_values<'id, A: Allocator>(
    lhs: &PipelineValue<'id>,
    rhs: &PipelineValue<'id>,
    op: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, PipelineError<'id>> {
    match (lhs, rhs) {
        (PipelineValue::Bool(a), PipelineValue::Bool(b)) => match op {
            "==" => Ok(a == b),
            "!=" => Ok(a != b),
            _ => Err(PipelineError::new_in("ordered comparison not valid on Bool", alloc)),
        },
        (PipelineValue::Int(a), PipelineValue::Int(b)) => Ok(match op {
            "==" => a == b,
            "!=" => a != b,
            "<" => a < b,
            "<=" => a <= b,
            ">" => a > b,
            ">=" => a >= b,
            _ => unreachable!(),
        }),
        (PipelineValue::Float(a), PipelineValue::Float(b)) => Ok(cmp_f64_op(*a, *b, op)),
        (PipelineValue::Float(a), PipelineValue::Int(b)) => {
            Ok(cmp_ord_op(cmp_i64_f64(*b, if *a == 0.0 { 0.0 } else { *a }).reverse(), op))
        }
        (PipelineValue::Int(a), PipelineValue::Float(b)) => {
            Ok(cmp_ord_op(cmp_i64_f64(*a, if *b == 0.0 { 0.0 } else { *b }), op))
        }
        (PipelineValue::Text(a), PipelineValue::Text(b)) => Ok(match op {
            "==" => a.as_str() == b.as_str(),
            "!=" => a.as_str() != b.as_str(),
            "<" => a.as_str() < b.as_str(),
            "<=" => a.as_str() <= b.as_str(),
            ">" => a.as_str() > b.as_str(),
            ">=" => a.as_str() >= b.as_str(),
            _ => unreachable!(),
        }),
        (PipelineValue::Null, PipelineValue::Null) => match op {
            "==" => Ok(true),
            "!=" => Ok(false),
            _ => Err(PipelineError::new_in("ordered comparison not valid on Null", alloc)),
        },
        (PipelineValue::Null, _) | (_, PipelineValue::Null) if matches!(op, "==" | "!=") => {
            Ok(op == "!=")
        }
        _ => {
            let mut msg = UnmanagedString::from_str_in(alloc, "cannot compare ");
            msg.push_str(alloc, lhs.type_name());
            msg.push_str(alloc, " and ");
            msg.push_str(alloc, rhs.type_name());
            Err(PipelineError { message: msg })
        }
    }
}

fn cmp_f64_op(a: f64, b: f64, op: &str) -> bool {
    let na = if a == 0.0 { 0.0 } else { a };
    let nb = if b == 0.0 { 0.0 } else { b };
    cmp_ord_op(na.total_cmp(&nb), op)
}

fn cmp_ord_op(ord: core::cmp::Ordering, op: &str) -> bool {
    match op {
        "==" => ord == core::cmp::Ordering::Equal,
        "!=" => ord != core::cmp::Ordering::Equal,
        "<" => ord == core::cmp::Ordering::Less,
        "<=" => ord != core::cmp::Ordering::Greater,
        ">" => ord == core::cmp::Ordering::Greater,
        ">=" => ord != core::cmp::Ordering::Less,
        _ => unreachable!(),
    }
}

fn parse_f64_literal(s: &str) -> Option<f64> {
    let mut int_part = 0.0_f64;
    let mut frac_part = 0.0_f64;
    let mut frac_div = 1.0_f64;
    let mut in_frac = false;
    let mut has_digit = false;
    for b in s.bytes() {
        if b == b'_' {
            continue;
        }
        if b == b'.' && !in_frac {
            in_frac = true;
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        has_digit = true;
        let d = f64::from(b - b'0');
        if in_frac {
            frac_div *= 10.0;
            frac_part += d / frac_div;
        } else {
            int_part = int_part * 10.0 + d;
        }
    }
    has_digit.then_some(int_part + frac_part)
}

fn unescape_str_literal<'id, A: Allocator>(
    lit: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let inner = lit.strip_prefix('"').and_then(|s| s.strip_suffix('"')).unwrap_or(lit);
    let mut out = UnmanagedString::new();
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push(alloc, '\n'),
                Some('r') => out.push(alloc, '\r'),
                Some('t') => out.push(alloc, '\t'),
                Some('"') => out.push(alloc, '"'),
                Some('\\') => out.push(alloc, '\\'),
                Some(other) => {
                    out.push(alloc, '\\');
                    out.push(alloc, other);
                }
                None => out.push(alloc, '\\'),
            }
        } else {
            out.push(alloc, c);
        }
    }
    out
}

fn put_str<B: Allocator + Clone>(map: &mut Map<B>, key: &str, val: &str, alloc: &B) {
    map.insert(
        String::from_str_in(key, alloc.clone()),
        Value::Text(String::from_str_in(val, alloc.clone())),
    );
}

fn encode_hex_bytes<B: Allocator>(bytes: &[u8], alloc: B) -> String<B> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity_in(bytes.len() * 2, alloc);
    for &b in bytes {
        out.push(char::from(HEX[usize::from(b >> 4)]));
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
    }
    out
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
    for (i, slot) in out.iter_mut().enumerate() {
        let hi = hex_nibble(bytes[i * 2])?;
        let lo = hex_nibble(bytes[i * 2 + 1])?;
        *slot = (hi << 4) | lo;
    }
    Some(out)
}

fn decode_hex_bytes<'id, A: Allocator>(
    s: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Option<UnmanagedVec<'id, u8>> {
    let bytes = s.as_bytes();
    if bytes.len() % 2 != 0 {
        return None;
    }
    let mut out = UnmanagedVec::with_capacity_in(alloc, bytes.len() / 2);
    for chunk in bytes.chunks_exact(2) {
        let Some(hi) = hex_nibble(chunk[0]) else {
            out.free(alloc);
            return None;
        };
        let Some(lo) = hex_nibble(chunk[1]) else {
            out.free(alloc);
            return None;
        };
        out.push(alloc, (hi << 4) | lo);
    }
    Some(out)
}
