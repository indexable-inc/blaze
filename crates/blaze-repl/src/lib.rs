//! Sans-IO PL-first persistent Rust JIT REPL core (`blaze-repl`).
//!
//! Design principles:
//! - **Zero stored allocators**: all persistent structs use Blaze's hardware-floor branded
//!   unmanaged containers (`UnmanagedString<'id>`, `UnmanagedVec<'id, T>`, `BrandedAlloc<'id, A>`,
//!   `DropWith`), keeping headers at 16 B per collection with `NonNull` niches preserved.
//! - **Live cross-turn state in RAM (0 re-execution, 0 `Serialize`)**: persistent bindings live in
//!   a type-erased [`ReplStateTable`] guarded by transitive 32-byte BLAKE3 `layout_hash`es. Handles
//!   like `CodeDb` or `GpuBuf` stay alive across turns and are borrowed (`&T` / `&mut T`) or moved
//!   (`T`) directly into each incrementally compiled `cell_<N>(&mut ReplState)`.
//! - **Layout-safe stale-type eviction**: redefining a `struct`, `enum`, or `type` recomputes
//!   transitive `layout_hash`es and evicts every invalidated live variable with its original
//!   `(ptr, drop_fn)` so no stale pointer is ever accessed under a new layout.
//! - **Transactional turns**: [`ReplSession::stage`] never mutates committed state; compile errors
//!   or `catch_unwind` panics call [`ReplSession::rollback`] and leave the session 100% untouched.
//! - **Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`**: zero third-party deps.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_api::{Diagnostic, DiagnosticSeverity};
use blaze_data::{Cursor, FromValue, Map, ShapeError, ToValue, Value};
use blaze_json::{
    FromJsonError, Limits as JsonLimits, WriteOptions as JsonWriteOptions, read_in,
    to_string_in,
};
use blaze_own::{
    BrandedAlloc, DropWith, String, UnmanagedString, UnmanagedVec, Vec, replace_linear,
};

pub mod pipeline;
pub mod pipeline_data;
pub mod runs;
pub mod session_wire;

mod session;
mod state;
mod syntax;

#[cfg(test)]
mod tests;

pub use pipeline::{
    ActionExecution, CapturedBinding, CompiledClosureRef, PersistedClosure, PipelineBinding,
    PipelineEnv, PipelineError, PipelineHost, PipelineOutcome, PipelineValue, RecordField,
    RestoredSession, SNAPSHOT_MAGIC, SNAPSHOT_VERSION, SnapshotSaveStats, StoreUsageBy,
    StoreUsageQuery, decode_session_snapshot_json, encode_session_snapshot_json, eval_pipeline,
    is_pipeline_snippet, render_pipeline_value,
};
pub use pipeline_data::{
    CellValue, CrateRecord, CrateSet, MAX_CATALOG_CRATES, MAX_FIXPOINT_ITERS, OutputFormat,
    TableValue, WorkspaceCatalog, edges_table, fixpoint_crates, glob_match,
    parse_cargo_toml_crate_record, parse_workspace_edition, reachable_from_edge, tarjan_sccs_table,
};
pub use runs::{
    AbPairObs, AbRequest, BOCPD_ALERT_THRESHOLD, DEFAULT_AB_SEED, KpiLedger, MAX_AB_PAIRS,
    RunTelemetry, analyze_ab_table, detect_changepoints_table, interleaved_schedule_in,
    parse_kpis_table, parse_run_last_table, parse_run_spans_table, rank_bottlenecks_table,
};
pub use session::{
    CellVarUse, CommitOutcome, ItemEntry, RenderOpts, RenderedCell, ReplSession, StagedBinding,
    StagedCell, compute_type_layout_hash, render_cell, render_session_main_rs, split_repl_output,
};
pub use session_wire::{
    MAX_SESSION_FRAME_BYTES, MAX_SESSION_NAME_LEN, REPL_SESSION_FOLDER, SESSION_IDLE_TIMEOUT_SECS,
    SessionReply, SessionRequest, WORKSPACE_HASH_HEX_LEN, decode_session_reply,
    decode_session_request, encode_session_reply, encode_session_request, session_snapshot_rel,
    session_socket_rel, validate_session_name, workspace_hash_hex,
};
pub use state::{
    DropFnAddr, EvictReason, EvictedSlot, ReplStateTable, SlotAddr, StateError, StateSlot,
    VarAccess, VarBinding,
};
pub use syntax::{
    ItemKind, MetaCommand, ReplDefKey, Snippet, VarUseIndex, classify_snippet, infer_rhs_type_hint,
    infer_var_accesses, split_snippet_units,
};

/// Edition used when compiling REPL session cells.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum ReplEdition {
    /// Blaze 2026.11 edition: automatically injects `bstd` with zero `Cargo.toml` boilerplate.
    #[default]
    Blaze2026_11,
    /// Standard Rust 2024 edition.
    Rust2024,
}

impl ReplEdition {
    /// Canonical wire and `Cargo.toml` spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Blaze2026_11 => "blaze-2026.11",
            Self::Rust2024 => "2024",
        }
    }

    /// Strict parser accepting only canonical edition spellings.
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "blaze-2026.11" => Some(Self::Blaze2026_11),
            "2024" => Some(Self::Rust2024),
            _ => None,
        }
    }
}

impl fmt::Display for ReplEdition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl<A: Allocator + Clone> FromValue<A> for ReplEdition {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        match c.one_of(&["blaze-2026.11", "2024"])? {
            0 => Ok(Self::Blaze2026_11),
            1 => Ok(Self::Rust2024),
            _ => unreachable!("`one_of` returns an index into the 2-element slice"),
        }
    }
}

impl<B: Allocator + Clone> ToValue<B> for ReplEdition {
    fn to_value(&self, alloc: B) -> Value<B> {
        Value::Text(String::from_str_in(self.as_str(), alloc))
    }
}

/// Typed staging error returned by [`ReplSession::stage`] (zero stored allocator).
#[blaze::linear]
pub enum ReplError<'id> {
    /// Unknown or malformed `:...` meta-command.
    UnknownMetaCommand(UnmanagedString<'id>),
}

impl<'id> ReplError<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::UnknownMetaCommand(cmd) => cmd.free(alloc),
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ReplError<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Display for ReplError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownMetaCommand(cmd) => write!(
                f,
                "unknown REPL meta-command `{}` (expected :help, :reset, :items, :bindings, :edition <blaze-2026.11|2024>, :quit)",
                cmd.as_str()
            ),
        }
    }
}

impl fmt::Debug for ReplError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownMetaCommand(cmd) => {
                f.debug_tuple("UnknownMetaCommand").field(&cmd.as_str()).finish()
            }
        }
    }
}

/// Zero-stored-allocator diagnostic record matching [`blaze_api::Diagnostic`] wire schema byte-for-byte.
#[blaze::linear]
pub struct EvalDiagnostic<'id> {
    pub severity: DiagnosticSeverity,
    pub code: Option<UnmanagedString<'id>>,
    pub message: UnmanagedString<'id>,
    pub file: Option<UnmanagedString<'id>>,
    pub line: Option<u32>,
    pub column: Option<u32>,
}

impl<'id> EvalDiagnostic<'id> {
    /// Convert from a [`blaze_api::Diagnostic`] into branded unmanaged storage.
    pub fn from_api<A: Allocator, B: Allocator>(
        diag: &Diagnostic<B>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        Self {
            severity: diag.severity,
            code: diag.code.as_ref().map(|s| UnmanagedString::from_str_in(alloc, s.as_str())),
            message: UnmanagedString::from_str_in(alloc, diag.message.as_str()),
            file: diag.file.as_ref().map(|s| UnmanagedString::from_str_in(alloc, s.as_str())),
            line: diag.line,
            column: diag.column,
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.code.drop_with(alloc);
        self.message.free(alloc);
        self.file.drop_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for EvalDiagnostic<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<EvalDiagnostic<'_>> for EvalDiagnostic<'_> {
    fn eq(&self, other: &EvalDiagnostic<'_>) -> bool {
        opt_ustr_eq(&self.code, &other.code)
            && opt_ustr_eq(&self.file, &other.file)
            && self.severity == other.severity
            && self.message.as_str() == other.message.as_str()
            && self.line == other.line
            && self.column == other.column
    }
}

impl Eq for EvalDiagnostic<'_> {}

impl fmt::Debug for EvalDiagnostic<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EvalDiagnostic")
            .field("severity", &self.severity)
            .field("code", &self.code.as_ref().map(|s| s.as_str()))
            .field("message", &self.message.as_str())
            .field("file", &self.file.as_ref().map(|s| s.as_str()))
            .field("line", &self.line)
            .field("column", &self.column)
            .finish()
    }
}

impl<B: Allocator + Clone> ToValue<B> for EvalDiagnostic<'_> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "severity", &self.severity, &alloc);
        put(&mut map, "message", self.message.as_str(), &alloc);
        if let Some(code) = &self.code {
            put(&mut map, "code", code.as_str(), &alloc);
        }
        if let Some(file) = &self.file {
            put(&mut map, "file", file.as_str(), &alloc);
        }
        if let Some(line) = &self.line {
            put(&mut map, "line", line, &alloc);
        }
        if let Some(column) = &self.column {
            put(&mut map, "column", column, &alloc);
        }
        Value::Map(map)
    }
}

/// Structured evaluation response shared by interactive TTY, `blaze repl -e --json`, and `blaze mcp`.
///
/// Stores **zero allocators** (`UnmanagedString<'id>` + `UnmanagedVec<'id, EvalDiagnostic<'id>>`).
#[blaze::linear]
pub struct EvalResponse<'id> {
    pub ok: bool,
    pub turn: u64,
    pub value: Option<UnmanagedString<'id>>,
    pub stdout: UnmanagedString<'id>,
    pub stderr: UnmanagedString<'id>,
    pub diagnostics: UnmanagedVec<'id, EvalDiagnostic<'id>>,
    pub wall_ms: u64,
}

impl<'id> EvalResponse<'id> {
    /// Construct a successful response with no diagnostics.
    pub const fn ok(
        turn: u64,
        value: Option<UnmanagedString<'id>>,
        stdout: UnmanagedString<'id>,
        stderr: UnmanagedString<'id>,
        wall_ms: u64,
    ) -> Self {
        Self { ok: true, turn, value, stdout, stderr, diagnostics: UnmanagedVec::new(), wall_ms }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.value.drop_with(alloc);
        self.stdout.free(alloc);
        self.stderr.free(alloc);
        self.diagnostics.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for EvalResponse<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<EvalResponse<'_>> for EvalResponse<'_> {
    fn eq(&self, other: &EvalResponse<'_>) -> bool {
        self.ok == other.ok
            && self.turn == other.turn
            && opt_ustr_eq(&self.value, &other.value)
            && self.stdout.as_str() == other.stdout.as_str()
            && self.stderr.as_str() == other.stderr.as_str()
            && self.diagnostics.len() == other.diagnostics.len()
            && self
                .diagnostics
                .iter()
                .zip(other.diagnostics.iter())
                .all(|(a, b)| a == b)
            && self.wall_ms == other.wall_ms
    }
}

impl Eq for EvalResponse<'_> {}

impl fmt::Debug for EvalResponse<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EvalResponse")
            .field("ok", &self.ok)
            .field("turn", &self.turn)
            .field("value", &self.value.as_ref().map(|s| s.as_str()))
            .field("stdout", &self.stdout.as_str())
            .field("stderr", &self.stderr.as_str())
            .field("diagnostics", &self.diagnostics.as_slice())
            .field("wall_ms", &self.wall_ms)
            .finish()
    }
}

impl<B: Allocator + Clone> ToValue<B> for EvalResponse<'_> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "ok", &self.ok, &alloc);
        put(&mut map, "turn", &self.turn, &alloc);
        if let Some(val) = &self.value {
            put(&mut map, "value", val.as_str(), &alloc);
        }
        put(&mut map, "stdout", self.stdout.as_str(), &alloc);
        put(&mut map, "stderr", self.stderr.as_str(), &alloc);

        let mut diags = Vec::with_capacity_in(self.diagnostics.len(), alloc.clone());
        for d in self.diagnostics.iter() {
            diags.push(d.to_value(alloc.clone()));
        }
        map.insert(String::from_str_in("diagnostics", alloc.clone()), Value::List(diags));
        put(&mut map, "wall_ms", &self.wall_ms, &alloc);
        Value::Map(map)
    }
}

/// Strictly decode an [`EvalResponse`] from canonical JSON into branded unmanaged storage.
///
/// Refuses unknown keys, missing required fields, wrong JSON types, and duplicate keys via
/// [`blaze_data::Cursor`].
pub fn decode_eval_response_json<'id, A: Allocator + Clone>(
    json: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<EvalResponse<'id>, FromJsonError<A>> {
    let raw_alloc = alloc.alloc().clone();
    let val = read_in(json.as_bytes(), JsonLimits::SHIPPED, raw_alloc.clone())?;
    let cursor = Cursor::root(&val, raw_alloc.clone());
    let mut built: Option<EvalResponse<'id>> = None;
    let parsed = cursor.fields(|f| {
        let ok: bool = f.take("ok")?;
        let turn: u64 = f.take("turn")?;
        let value_opt: Option<String<A>> = f.take_opt("value")?;
        let stdout_s: String<A> = f.take("stdout")?;
        let stderr_s: String<A> = f.take("stderr")?;
        let api_diags: Vec<Diagnostic<A>, A> = match f.cursor_opt("diagnostics")? {
            Some(dc) => dc.get::<Vec<Diagnostic<A>, A>>()?,
            None => Vec::new_in(raw_alloc.clone()),
        };
        let wall_ms: u64 = f.take("wall_ms")?;

        let mut diagnostics = UnmanagedVec::with_capacity_in(alloc, api_diags.len());
        for d in api_diags.iter() {
            diagnostics.push(alloc, EvalDiagnostic::from_api(d, alloc));
        }

        if let Some(old) = replace_linear(
            &mut built,
            Some(EvalResponse {
                ok,
                turn,
                value: value_opt.map(|s| UnmanagedString::from_str_in(alloc, s.as_str())),
                stdout: UnmanagedString::from_str_in(alloc, stdout_s.as_str()),
                stderr: UnmanagedString::from_str_in(alloc, stderr_s.as_str()),
                diagnostics,
                wall_ms,
            }),
        ) {
            old.free(alloc);
        }
        Ok::<(), ShapeError<A>>(())
    });
    match parsed {
        Ok(()) => Ok(built.expect("fields callback populated EvalResponse")),
        Err(err) => {
            if let Some(resp) = built {
                resp.free(alloc);
            }
            Err(FromJsonError::Shape(err))
        }
    }
}

/// Encode an [`EvalResponse`] as deterministic compact JSON (sorted keys) into `UnmanagedString`.
pub fn encode_eval_response_json<'id, A: Allocator + Clone>(
    response: &EvalResponse<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let raw_alloc = alloc.alloc().clone();
    let val = response.to_value(raw_alloc.clone());
    match to_string_in(&val, JsonWriteOptions::COMPACT, raw_alloc) {
        Ok(text) => UnmanagedString::from_str_in(alloc, text.as_str()),
        Err(_) => unreachable!("EvalResponse contains no Value::Bytes or non-finite floats"),
    }
}

fn opt_ustr_eq(a: &Option<UnmanagedString<'_>>, b: &Option<UnmanagedString<'_>>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x.as_str() == y.as_str(),
        (None, None) => true,
        (Some(_), None) | (None, Some(_)) => false,
    }
}

fn put<B: Allocator + Clone, T: ToValue<B> + ?Sized>(
    map: &mut Map<B>,
    key: &str,
    value: &T,
    alloc: &B,
) {
    map.insert(String::from_str_in(key, alloc.clone()), value.to_value(alloc.clone()));
}
