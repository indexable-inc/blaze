//! Sans-IO PL-first persistent Rust JIT REPL core (`blaze-repl`).
//!
//! Design principles:
//! - **Zero stored allocators**: compact strings and vectors use the caller's allocator for
//!   growth and teardown, keeping 16-byte headers on 64-bit targets.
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
use blaze_json::{FromJsonError, WriteOptions as JsonWriteOptions, to_string_in};
use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, String as WireString, Vec as WireVec};

pub mod pipeline;
pub mod pipeline_data;
pub mod runs;
pub mod session_wire;

mod session;
mod state;
mod syntax;

#[cfg(test)]
mod tests;

// Bound initial reservations from input sizes without truncating accepted data.
const MAX_PREALLOC: usize = 1024;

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
    session_socket_rel, validate_session_code, validate_session_name, workspace_hash_hex,
};
pub use state::{
    DropFnAddr, EvictReason, EvictedSlot, ReplStateTable, SlotAddr, StateError, StateSlot,
    VarAccess, VarBinding,
};
pub use syntax::{
    ItemKind, MetaCommand, ReplDefKey, Snippet, VarUseIndex, classify_snippet, infer_rhs_type_hint,
    infer_var_accesses, needs_continuation, split_snippet_units,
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
            _ => Err(c.invalid("edition", &"unknown REPL edition")),
        }
    }
}

impl<B: Allocator + Clone> ToValue<B> for ReplEdition {
    fn to_value(&self, alloc: B) -> Value<B> {
        Value::Text(WireString::from_str_in(self.as_str(), alloc))
    }
}

/// Typed staging error returned by [`ReplSession::stage`] (zero stored allocator).
#[blaze::linear]
pub enum ReplError {
    /// A multi-line cell still needs input before it can be staged.
    Incomplete,
    /// The cell or the accumulated session exceeded a staging limit.
    SessionLimit,
    /// Unknown or malformed `:...` meta-command.
    UnknownMetaCommand(CompactString),
}

impl ReplError {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::Incomplete | Self::SessionLimit => {}
            Self::UnknownMetaCommand(cmd) => cmd.free(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for ReplError {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

impl fmt::Display for ReplError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Incomplete => f.write_str("incomplete REPL cell, continue on the next line"),
            Self::SessionLimit => f.write_str("REPL input or session limit exceeded"),
            Self::UnknownMetaCommand(cmd) => write!(
                f,
                "unknown REPL meta-command `{}` (expected :help, :reset, :items, :bindings, :edition <blaze-2026.11|2024>, :quit)",
                cmd.as_str()
            ),
        }
    }
}

impl fmt::Debug for ReplError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Incomplete => f.write_str("Incomplete"),
            Self::SessionLimit => f.write_str("SessionLimit"),
            Self::UnknownMetaCommand(cmd) => {
                f.debug_tuple("UnknownMetaCommand").field(&cmd.as_str()).finish()
            }
        }
    }
}

/// Zero-stored-allocator diagnostic record matching [`blaze_api::Diagnostic`] wire schema byte-for-byte.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct EvalDiagnostic {
    pub severity: DiagnosticSeverity,
    pub code: Option<CompactString>,
    pub message: CompactString,
    pub file: Option<CompactString>,
    pub line: Option<u32>,
    pub column: Option<u32>,
}

impl EvalDiagnostic {
    /// Convert from a [`blaze_api::Diagnostic`] into compact storage.
    pub fn from_api<B: Allocator>(diag: &Diagnostic<B>) -> Self using alloc: Alloc<'_> {
        // Keep all completed strings under one owner if a later allocation unwinds.
        let mut out = LinearGuard::new(Self {
            severity: diag.severity,
            code: None,
            message: CompactString::from_str(diag.message.as_str()),
            file: None,
            line: diag.line,
            column: diag.column,
        }, |diag| diag.drop_with(alloc));
        if let Some(code) = &diag.code {
            out.code.get_or_insert_with(|| CompactString::from_str(code.as_str()));
        }
        if let Some(file) = &diag.file {
            out.file.get_or_insert_with(|| CompactString::from_str(file.as_str()));
        }
        LinearGuard::dismiss(out)
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.code.drop_with(alloc);
        self.message.free();
        self.file.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for EvalDiagnostic {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

impl fmt::Debug for EvalDiagnostic {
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

impl<B: Allocator + Clone> ToValue<B> for EvalDiagnostic {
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
/// Stores **zero allocators** (`CompactString` + `CompactVec<EvalDiagnostic>`).
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct EvalResponse {
    pub ok: bool,
    pub turn: u64,
    pub value: Option<CompactString>,
    pub stdout: CompactString,
    pub stderr: CompactString,
    pub diagnostics: CompactVec<EvalDiagnostic>,
    pub wall_ms: u64,
}

impl EvalResponse {
    /// Construct a successful response with no diagnostics.
    pub const fn ok(
        turn: u64,
        value: Option<CompactString>,
        stdout: CompactString,
        stderr: CompactString,
        wall_ms: u64,
    ) -> Self {
        Self { ok: true, turn, value, stdout, stderr, diagnostics: CompactVec::new(), wall_ms }
    }

    /// The MCP tool still supplies a branded allocator at this boundary.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'_, A>) {
        self.drop_with(Erased::new(alloc.alloc()).handle());
    }
}

impl<'a> DropWith<Alloc<'a>> for EvalResponse {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.value.drop_with(alloc);
        self.stdout.drop_with(alloc);
        self.stderr.drop_with(alloc);
        self.diagnostics.drop_with_alloc_elems(alloc);
    }
}

impl fmt::Debug for EvalResponse {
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

impl<B: Allocator + Clone> ToValue<B> for EvalResponse {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "ok", &self.ok, &alloc);
        put(&mut map, "turn", &self.turn, &alloc);
        if let Some(val) = &self.value {
            put(&mut map, "value", val.as_str(), &alloc);
        }
        put(&mut map, "stdout", self.stdout.as_str(), &alloc);
        put(&mut map, "stderr", self.stderr.as_str(), &alloc);

        let mut diags = WireVec::with_capacity_in(self.diagnostics.len().min(MAX_PREALLOC), alloc.clone());
        for d in self.diagnostics.iter() {
            diags.push(d.to_value(alloc.clone()));
        }
        map.insert(WireString::from_str_in("diagnostics", alloc.clone()), Value::List(diags));
        put(&mut map, "wall_ms", &self.wall_ms, &alloc);
        Value::Map(map)
    }
}

/// Strictly decode an [`EvalResponse`] from canonical JSON into compact storage.
///
/// Refuses unknown keys, missing required fields, wrong JSON types, and duplicate keys via
/// [`blaze_data::Cursor`].
pub fn decode_eval_response_json<'a>(
    json: &str,
) -> Result<EvalResponse, FromJsonError<Alloc<'a>>> using alloc: Alloc<'a> {
    let val = session_wire::read_frame(json.as_bytes(), 3)?;
    Ok(decode_eval_response(&Cursor::root(&val, alloc))?)
}

fn decode_eval_response<'a>(
    cursor: &Cursor<'_, '_, Alloc<'a>>,
) -> Result<EvalResponse, ShapeError<Alloc<'a>>> using alloc: Alloc<'a> {
    // Unknown fields can still invalidate the response after the callback.
    let mut diagnostics = LinearGuard::new(CompactVec::<EvalDiagnostic>::new(), |v| {
        v.drop_with_alloc_elems(alloc)
    });
    let (ok, turn, value, stdout, stderr, wall_ms) = cursor.fields(|f| {
        let ok: bool = f.take("ok")?;
        let turn: u64 = f.take("turn")?;
        let value = match f.cursor_opt("value")? {
            Some(c) if !c.is_null() => Some(c.text()?),
            Some(_) | None => None,
        };
        let stdout = f.cursor("stdout")?.text()?;
        let stderr = f.cursor("stderr")?.text()?;
        if let Some(dc) = f.cursor_opt("diagnostics")? {
            diagnostics.reserve(dc.list()?.len().min(MAX_PREALLOC));
            dc.each(|item| {
                let diag: Diagnostic<Alloc<'a>> = item.get()?;
                diagnostics.push(EvalDiagnostic::from_api(&diag));
                Ok::<(), ShapeError<Alloc<'a>>>(())
            })?;
        }
        let wall_ms: u64 = f.take("wall_ms")?;
        Ok::<_, ShapeError<Alloc<'a>>>((ok, turn, value, stdout, stderr, wall_ms))
    })?;
    Ok(EvalResponse {
        ok,
        turn,
        value: value.map(|s| CompactString::from_str(s)),
        stdout: CompactString::from_str(stdout),
        stderr: CompactString::from_str(stderr),
        diagnostics: LinearGuard::dismiss(diagnostics),
        wall_ms,
    })
}

/// Encode an [`EvalResponse`] as deterministic compact JSON (sorted keys).
pub fn encode_eval_response_json(response: &EvalResponse) -> CompactString using alloc: Alloc<'_> {
    let val = response.to_value(alloc);
    match to_string_in(&val, JsonWriteOptions::COMPACT, alloc) {
        Ok(text) => CompactString::from_str(text.as_str()),
        Err(err) => {
            // The infallible wire API must still return a decodable failure for this turn.
            let reason = match err.what {
                blaze_json::Unwritable::Bytes => "raw bytes",
                blaze_json::Unwritable::NonFinite(_) => "a non-finite number",
            };
            let failure = blaze_own::text::format(
                alloc,
                core::format_args!(
                    r#"{{"diagnostics":[],"ok":false,"stderr":"cannot encode {reason} in evaluation JSON","stdout":"","turn":{},"wall_ms":{}}}"#,
                    response.turn,
                    response.wall_ms,
                ),
            );
            CompactString::from_str(failure.as_str())
        }
    }
}

fn put<B: Allocator + Clone, T: ToValue<B> + ?Sized>(
    map: &mut Map<B>,
    key: &str,
    value: &T,
    alloc: &B,
) {
    map.insert(WireString::from_str_in(key, alloc.clone()), value.to_value(alloc.clone()));
}
