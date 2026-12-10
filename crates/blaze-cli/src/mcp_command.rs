//! Native `blaze mcp` subcommand: thin stdio MCP JSON-RPC 2.0 driver over `blaze-mcp`,
//! `blaze-repl`, and Blaze's in-process command engine.
//!
//! Absorbs the former standalone `tools/blaze-mcp` sidecar directly into `blaze`:
//! - `blaze_rpc` executes directly in-process via [`crate::rpc_execute_request`] (zero subprocess
//!   spawning, zero `Command::new("blaze")`).
//! - `blaze_eval` drives [`blaze_repl::ReplSession`] in an ephemeral `.blaze/mcp-sessions/s-<id>`
//!   workspace under `fs.root()` and runs incremental JIT turns directly in-process via
//!   [`crate::engine_start::command`] (zero subprocess spawning).
//! - Only single-line compact JSON-RPC 2.0 replies are written to `stdout`.
//! - Input frames are strictly bounded to [`blaze_mcp::MAX_MESSAGE_BYTES`] (4 MiB, Rule 18).

use blaze_api::{DiagnosticSeverity, Response};
use blaze_data::ToValue;
use blaze_drive::Command;
use blaze_mcp::{
    MAX_MESSAGE_BYTES, McpCore, Step, encode_tool_result_in, format_eval_summary_in,
    format_rpc_summary_in, parse_blaze_diagnostics,
};
use blaze_own::{
    Alloc, BrandedAlloc, Heap, LinearGuard, String as OwnString, UnmanagedString, UnmanagedVec,
    Vec as OwnVec, replace_linear, with_brand,
};
use blaze_repl::{
    EvalDiagnostic, EvalResponse, EvictReason, MetaCommand, OutputFormat, PipelineEnv, RenderOpts,
    ReplEdition, ReplSession, RestoredSession, Snippet, VarAccess, WorkspaceCatalog,
    is_pipeline_snippet, render_session_main_rs, split_repl_output, split_snippet_units,
};
use blaze_zir::Edition;
use bstd::args::Args;
use bstd::clock::{Clock, Instant};
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Fs, FsKind, ReadWrite, RemoveAllOpts, Unsynced, WalkLimits};
use bstd::host::Host;
use bstd::net::Net;
use bstd::out::Out;
use bstd::path::Path;
use bstd::rng::Rng;
use bstd::Cx;
use std::sync::Arc;

use crate::phases::Phases;
use crate::source_tree::{ActiveSourceTreeGuard, RustFile, SourceTree};
#[cfg(test)]
use crate::source_tree::LtHash;
use crate::{CapturePair, CliError, engine_start, rpc_execute_request};

const TURN_MARKER: &str = "__BLAZE_REPL_TURN_START_7F3A9C__";
const VALUE_MARKER: &str = "__BLAZE_REPL_VALUE_7F3A9C__:";

#[derive(Clone, Copy)]
enum Ignore {
    CleanupCell,
    CleanupSessionDir,
    SaidInEval,
    LoadWorkspaceCatalog,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::CleanupCell => {
                "mcp-cleanup-cell: best-effort removal of an ephemeral REPL cell file during rollback or reset"
            }
            Ignore::CleanupSessionDir => {
                "mcp-cleanup-session-dir: best-effort removal of ephemeral `.blaze/mcp-sessions/s-*` on MCP exit"
            }
            Ignore::SaidInEval => {
                "mcp-said-in-eval: CLI error already formatted and returned inside the JSON-RPC `blaze_eval` EvalResponse"
            }
            Ignore::LoadWorkspaceCatalog => {
                "mcp-load-workspace-catalog: best-effort workspace catalog scan for MCP pipeline eval; falls back to empty catalog"
            }
        }
    }
}

struct CommittedCell<'a> {
    turn: u64,
    bound_var: Option<OwnString<Alloc<'a>>>,
    used_vars: OwnVec<OwnString<Alloc<'a>>, Alloc<'a>>,
    pure_binding: bool,
}

impl<'a> CommittedCell<'a> {
    fn clone_in(&self, alloc: Alloc<'a>) -> Self {
        let bound_var = self.bound_var.as_ref().map(|s| OwnString::from_str_in(s.as_str(), alloc));
        let mut used_vars = OwnVec::with_capacity_in(self.used_vars.len(), alloc);
        for u in self.used_vars.iter() {
            used_vars.push(OwnString::from_str_in(u.as_str(), alloc));
        }
        Self { turn: self.turn, bound_var, used_vars, pure_binding: self.pure_binding }
    }
}

struct CachedFiles<'a> {
    cargo_toml: OwnString<Alloc<'a>>,
    defs_rs: OwnString<Alloc<'a>>,
    state_rt_rs: OwnString<Alloc<'a>>,
}

impl<'a> CachedFiles<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            cargo_toml: OwnString::new_in(alloc),
            defs_rs: OwnString::new_in(alloc),
            state_rt_rs: OwnString::new_in(alloc),
        }
    }

    fn clear(&mut self) {
        self.cargo_toml.clear();
        self.defs_rs.clear();
        self.state_rt_rs.clear();
    }
}

struct WrittenCell<'a> {
    path: crate::guarded::Guarded<'a, blaze_own::cap::String>,
    turn: u64,
}

pub(crate) struct ReplDriver<'id, 'a> {
    session: ReplSession<'id>,
    pipeline_env: PipelineEnv<'id>,
    workspace_catalog: Option<WorkspaceCatalog<'id>>,
    pipeline_turns: u64,
    committed_cells: OwnVec<CommittedCell<'a>, Alloc<'a>>,
    cached_files: CachedFiles<'a>,
    session_rel: crate::guarded::Guarded<'a, blaze_own::cap::String>,
    dir_initialized: bool,
    source_tree: Arc<SourceTree>,
    #[cfg(test)]
    last_lthash: LtHash,
    #[cfg(test)]
    last_delta_files: usize,
    #[cfg(test)]
    last_delta_items: usize,
    #[cfg(test)]
    overlay_delta_hits: u64,
}

impl<'id, 'a> ReplDriver<'id, 'a> {
    pub(crate) fn new(session_rel: crate::guarded::Guarded<'a, blaze_own::cap::String>, raw_alloc: Alloc<'a>, heap: &'static Heap) -> Self {
        Self {
            session: ReplSession::new(ReplEdition::Rust2024),
            pipeline_env: PipelineEnv::new(),
            workspace_catalog: None,
            pipeline_turns: 0,
            committed_cells: OwnVec::new_in(raw_alloc),
            cached_files: CachedFiles::new_in(raw_alloc),
            session_rel,
            dir_initialized: false,
            source_tree: Arc::new(SourceTree::new_virtual(heap)),
            #[cfg(test)]
            last_lthash: LtHash::zero(),
            #[cfg(test)]
            last_delta_files: 0,
            #[cfg(test)]
            last_delta_items: 0,
            #[cfg(test)]
            overlay_delta_hits: 0,
        }
    }

    pub(crate) fn free(self, alloc: &BrandedAlloc<'id, Alloc<'a>>) {
        self.session.free(alloc);
        self.pipeline_env.free(alloc);
        if let Some(cat) = self.workspace_catalog {
            cat.free(alloc);
        }
    }

    pub(crate) fn edition(&self) -> ReplEdition {
        self.session.edition()
    }

    pub(crate) fn set_edition(&mut self, ed: ReplEdition) {
        self.session.set_edition(ed);
    }

    pub(crate) fn turn(&self) -> u64 {
        self.session.turn() + self.pipeline_turns
    }

    pub(crate) fn total_bindings(&self) -> usize {
        self.session.vars().len() + self.pipeline_env.len()
    }

    pub(crate) fn items_count(&self) -> usize {
        self.session.items().len()
    }

    pub(crate) fn pipeline_env(&self) -> &PipelineEnv<'id> {
        &self.pipeline_env
    }

    pub(crate) fn workspace_catalog(&self) -> Option<&WorkspaceCatalog<'id>> {
        self.workspace_catalog.as_ref()
    }

    pub(crate) fn set_workspace_catalog(
        &mut self,
        catalog: WorkspaceCatalog<'id>,
        alloc: &BrandedAlloc<'id, Alloc<'a>>,
    ) {
        if let Some(old) = replace_linear(&mut self.workspace_catalog, Some(catalog)) {
            old.free(alloc);
        }
    }

    pub(crate) fn restore_pipeline_state(
        &mut self,
        restored: RestoredSession<'id>,
        alloc: &BrandedAlloc<'id, Alloc<'a>>,
    ) {
        self.session.set_edition(restored.edition);
        self.pipeline_turns = restored.turn;
        let old = replace_linear(&mut self.pipeline_env, restored.env);
        old.free(alloc);
    }

    pub(crate) fn reset_all(&mut self, cx: &Cx, fs: &Fs, alloc: &BrandedAlloc<'id, Alloc<'a>>) {
        self.reset_state(cx, fs, alloc);
    }

    pub(crate) fn cleanup_scratch(&mut self, cx: &Cx, fs: &Fs, raw_alloc: Alloc<'a>) {
        if !self.dir_initialized {
            return;
        }
        self.clear_generated_cells(cx, fs, raw_alloc);
        let root = fs.root();
        let base = self.session_rel.0.as_str();
        for tail in ["Cargo.toml", "src/main.rs", "src/defs.rs", "src/state_rt.rs"] {
            let rel = join_rel(base, tail, raw_alloc);
            if let Ok(path) = Path::new(rel.0.as_str()) {
                let _ = root.remove_unsynced(cx, &path, Unsynced::No);
            }
        }
        let src_dir = join_rel(base, "src", raw_alloc);
        if let Ok(path) = Path::new(src_dir.0.as_str()) {
            let _ = root.remove_dir_unsynced(cx, &path, Unsynced::No);
        }
        if let Ok(path) = Path::new(base) {
            let _ = root.remove_dir_unsynced(cx, &path, Unsynced::No);
        }
        self.dir_initialized = false;
    }

    fn clear_generated_cells(&mut self, cx: &Cx, fs: &Fs, alloc: Alloc<'a>) {
        if self.dir_initialized {
            let root = fs.root();
            for cell in self.committed_cells.iter() {
                remove_cell_file(
                    cx, &root, &self.source_tree, self.session_rel.0.as_str(), cell.turn, alloc,
                );
            }
        }
        self.committed_cells.clear();
        self.cached_files.clear();
    }

    fn reset_state(&mut self, cx: &Cx, fs: &Fs, alloc: &BrandedAlloc<'id, Alloc<'a>>) {
        let evicted = self.session.reset(alloc);
        evicted.free_elements_with(alloc);
        self.pipeline_env.clear(alloc);
        self.pipeline_turns = 0;
        self.clear_generated_cells(cx, fs, *alloc.alloc());
    }

    fn drain_overlay(&mut self) {
        #[cfg(test)]
        {
            let mut items = 0;
            self.last_delta_files = self.source_tree.drain_deltas(|delta| items += delta.items.len());
            self.last_delta_items = items;
            self.last_lthash = self.source_tree.workspace_lthash();
            self.overlay_delta_hits = self.source_tree.overlay_stats().overlay_delta_hits;
        }
        #[cfg(not(test))]
        self.source_tree.drain_deltas(|_| {});
    }

    fn ensure_workspace(
        &mut self,
        cx: &Cx,
        fs: &Fs,
        raw_alloc: Alloc<'a>,
    ) -> Result<Dir<ReadWrite>, OwnString<Alloc<'a>>> {
        let root = fs.root();
        if !self.dir_initialized {
            let src_rel = join_rel(self.session_rel.0.as_str(), "src", raw_alloc);
            ensure_dirs(cx, &root, src_rel.0.as_str(), raw_alloc)?;
            self.dir_initialized = true;
        }
        let session_path = Path::new(self.session_rel.0.as_str())
            .map_err(|_| OwnString::from_str_in("invalid MCP session path", raw_alloc))?;
        Ok(root.subdir(&session_path))
    }

    #[expect(clippy::too_many_arguments, reason = "in-process REPL turn driver: explicit capabilities")]
    fn eval(
        &mut self,
        cx: &Cx,
        code: &str,
        reset: bool,
        edition: Option<ReplEdition>,
        fs: &Fs,
        env: Option<&Env>,
        net: Option<&Net>,
        host: &Host,
        clock: &Clock,
        rng: &mut Rng,
        phases: &mut Phases,
        heap: &'static Heap,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> EvalResponse<'id>
    where
        'a: 'static,
    {
        self.eval_formatted(
            cx,
            code,
            reset,
            edition,
            OutputFormat::Tab,
            fs,
            env,
            net,
            host,
            clock,
            rng,
            phases,
            heap,
            alloc,
        )
    }

    #[expect(clippy::too_many_arguments, reason = "unified REPL/pipeline turn driver: explicit capabilities")]
    pub(crate) fn eval_formatted(
        &mut self,
        cx: &Cx,
        code: &str,
        reset: bool,
        edition: Option<ReplEdition>,
        format: OutputFormat,
        fs: &Fs,
        env: Option<&Env>,
        net: Option<&Net>,
        host: &Host,
        clock: &Clock,
        rng: &mut Rng,
        phases: &mut Phases,
        heap: &'static Heap,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> EvalResponse<'id>
    where
        'a: 'static,
    {
        if reset {
            self.reset_state(cx, fs, alloc);
        }
        if let Some(ed) = edition {
            self.session.set_edition(ed);
        }

        if is_pipeline_snippet(code, &self.pipeline_env, alloc) {
            if self.workspace_catalog.is_none() {
                let cat = match crate::repl_command::load_workspace_catalog(cx, &fs.root(), heap, alloc) {
                    Ok(cat) => cat,
                    Err(err) => {
                        bstd::error::ignored(err, Ignore::LoadWorkspaceCatalog);
                        WorkspaceCatalog::empty()
                    }
                };
                self.workspace_catalog = Some(cat);
            }
            let Some(catalog) = self.workspace_catalog.as_ref() else {
                unreachable!("workspace_catalog initialized above");
            };
            let next_turn = self.turn() + 1;
            let resp = crate::repl_command::eval_pipeline_in_process(
                cx,
                code,
                next_turn,
                catalog,
                &mut self.pipeline_env,
                format,
                fs,
                env,
                net,
                host,
                clock,
                rng,
                phases,
                heap,
                alloc,
            );
            if resp.ok {
                self.pipeline_turns += 1;
            }
            return resp;
        }

        self.eval_with_runner(
            cx, code, false, None, fs, phases, heap, alloc,
            |session, phases, out, err| {
                let argv = ["blaze", "run", "--quiet", session];
                let arg_list = bstd::args::ArgList::from_slices_in(&argv, heap.shared());
                let args = Args::from_list(arg_list);
                engine_start::command(
                    cx, &args, fs, env, net, host, clock, rng, out, err, phases, heap, Command::Run,
                )
            },
        )
    }

    #[expect(clippy::too_many_arguments, reason = "generated workspace turn with its execution capability")]
    fn eval_with_runner(
        &mut self,
        cx: &Cx,
        code: &str,
        reset: bool,
        edition: Option<ReplEdition>,
        fs: &Fs,
        phases: &mut Phases,
        heap: &'static Heap,
        alloc: &BrandedAlloc<'id, Alloc<'a>>,
        run: impl FnOnce(&str, &mut Phases, &Out, &Out) -> Result<Status, CliError>,
    ) -> EvalResponse<'id> {
        let response = self.eval_turn(cx, code, reset, edition, fs, phases, heap, alloc, run);
        self.drain_overlay();
        response
    }

    #[expect(clippy::too_many_arguments, reason = "generated workspace turn with its execution capability")]
    fn eval_turn(
        &mut self,
        cx: &Cx,
        code: &str,
        reset: bool,
        edition: Option<ReplEdition>,
        fs: &Fs,
        phases: &mut Phases,
        heap: &'static Heap,
        alloc: &BrandedAlloc<'id, Alloc<'a>>,
        run: impl FnOnce(&str, &mut Phases, &Out, &Out) -> Result<Status, CliError>,
    ) -> EvalResponse<'id> {
        let raw_alloc = *alloc.alloc();
        let started = phases.now();

        if reset {
            self.reset_state(cx, fs, alloc);
        }
        if let Some(ed) = edition {
            self.session.set_edition(ed);
        }

        let units = split_snippet_units(code, alloc);
        if units.is_empty() {
            units.free_elements_with(alloc);
            return EvalResponse::ok(
                self.session.turn(),
                None,
                UnmanagedString::new(),
                UnmanagedString::new(),
                elapsed_ms(phases, started),
            );
        }

        if units.len() == 1
            && units[0].as_str().starts_with(':')
            && !units[0].as_str().starts_with("::")
        {
            let cmd_text = units[0].clone_in(alloc);
            units.free_elements_with(alloc);
            let resp = self.eval_meta_command(cx, cmd_text.as_str(), fs, phases, started, alloc);
            cmd_text.free(alloc);
            return resp;
        }

        let session_dir = match self.ensure_workspace(cx, fs, raw_alloc) {
            Ok(d) => d,
            Err(msg) => {
                units.free_elements_with(alloc);
                return error_eval_response(
                    self.session.turn(),
                    msg.as_str(),
                    "",
                    "",
                    elapsed_ms(phases, started),
                    alloc,
                );
            }
        };

        let mut candidate = self.session.clone_in(alloc);
        let mut cand_committed = OwnVec::with_capacity_in(self.committed_cells.len(), raw_alloc);
        for c in self.committed_cells.iter() {
            cand_committed.push(c.clone_in(raw_alloc));
        }
        let (mut active_turns, mut written_cells) = with alloc = raw_alloc {
            (crate::guarded::Scratch::new(), crate::guarded::Scratch::new())
        };
        let mut last_cargo_toml: Option<OwnString<Alloc<'a>>> = None;
        let mut last_defs_rs: Option<OwnString<Alloc<'a>>> = None;
        let mut last_state_rt_rs: Option<OwnString<Alloc<'a>>> = None;

        for unit in units.iter() {
            let staged = match candidate.stage(unit.as_str(), RenderOpts::default(), alloc) {
                Ok(s) => s,
                Err(err) => {
                    let msg = bstd::mem::format_in!(cx.frame(), "{err}");
                    err.free(alloc);
                    candidate.free(alloc);
                    units.free_elements_with(alloc);
                    cleanup_written_cells(cx, &session_dir, &self.source_tree, &written_cells);
                    return error_eval_response(
                        self.session.turn(),
                        msg.as_str(),
                        "",
                        "",
                        elapsed_ms(phases, started),
                        alloc,
                    );
                }
            };

            let is_binding = matches!(staged.snippet, Snippet::Binding { .. });
            let is_stmts = matches!(staged.snippet, Snippet::Stmts { .. });
            let mutates_any = staged
                .var_uses
                .iter()
                .any(|u| matches!(u.access, VarAccess::BorrowMut | VarAccess::Move));
            let is_stateful = is_binding || is_stmts || mutates_any;
            let bound_var = staged
                .new_binding
                .as_ref()
                .map(|b| OwnString::from_str_in(b.name.as_str(), raw_alloc));
            let mut used_vars = OwnVec::with_capacity_in(staged.var_uses.len(), raw_alloc);
            for u in staged.var_uses.iter() {
                used_vars.push(OwnString::from_str_in(u.name.as_str(), raw_alloc));
            }

            if let Some(ref rc) = staged.rendered {
                let turn = rc.turn;
                let cell_rel = format_cell_rel(turn, raw_alloc);
                let cell_write = write_file(
                    cx, &session_dir, &self.source_tree, cell_rel.0.as_str(), rc.cell_rs.as_str(), raw_alloc,
                );
                with alloc = raw_alloc {
                    written_cells.push(WrittenCell { path: cell_rel, turn });
                }
                if let Err(msg) = cell_write {
                    staged.free(alloc);
                    candidate.free(alloc);
                    units.free_elements_with(alloc);
                    cleanup_written_cells(cx, &session_dir, &self.source_tree, &written_cells);
                    return error_eval_response(
                        self.session.turn(),
                        msg.as_str(),
                        "",
                        "",
                        elapsed_ms(phases, started),
                        alloc,
                    );
                }
                with alloc = raw_alloc {
                    active_turns.push(turn);
                }
                last_cargo_toml = Some(OwnString::from_str_in(rc.cargo_toml.as_str(), raw_alloc));
                last_defs_rs = Some(OwnString::from_str_in(rc.defs_rs.as_str(), raw_alloc));
                last_state_rt_rs = Some(OwnString::from_str_in(rc.state_rt_rs.as_str(), raw_alloc));
            }

            let outcome = candidate.commit(staged, alloc);
            for ev in outcome.evicted_slots.iter() {
                if ev.reason == EvictReason::StaleType {
                    let evicted_name = ev.name.as_str();
                    cand_committed.retain(|c| {
                        c.bound_var.as_deref() != Some(evicted_name)
                            && !c.used_vars.iter().any(|u| u.as_str() == evicted_name)
                    });
                }
            }
            if is_stateful {
                let Some(&turn) = active_turns.as_slice().last() else {
                    outcome.free(alloc);
                    continue;
                };
                let pure_binding = is_binding && !mutates_any;
                if pure_binding
                    && let Some(ref bv) = bound_var
                {
                    cand_committed.retain(|c| {
                        !(c.pure_binding && c.bound_var.as_deref() == Some(bv.as_str()))
                    });
                }
                cand_committed.push(CommittedCell { turn, bound_var, used_vars, pure_binding });
            }
            outcome.free(alloc);
        }
        units.free_elements_with(alloc);

        let replay_turns = with alloc = raw_alloc {
            let mut turns = crate::guarded::Scratch::new();
            for old in self.committed_cells.iter() {
                if cand_committed.iter().any(|c| c.turn == old.turn) {
                    turns.push(old.turn);
                }
            }
            turns
        };

        if let Some(ref toml) = last_cargo_toml
            && let Err(msg) =
                write_if_changed(cx, &session_dir, &self.source_tree, "Cargo.toml", toml.as_str(), &mut self.cached_files.cargo_toml, raw_alloc)
        {
            candidate.free(alloc);
            cleanup_written_cells(cx, &session_dir, &self.source_tree, &written_cells);
            return error_eval_response(self.session.turn(), msg.as_str(), "", "", elapsed_ms(phases, started), alloc);
        }
        if let Some(ref rt) = last_state_rt_rs
            && let Err(msg) =
                write_if_changed(cx, &session_dir, &self.source_tree, "src/state_rt.rs", rt.as_str(), &mut self.cached_files.state_rt_rs, raw_alloc)
        {
            candidate.free(alloc);
            cleanup_written_cells(cx, &session_dir, &self.source_tree, &written_cells);
            return error_eval_response(self.session.turn(), msg.as_str(), "", "", elapsed_ms(phases, started), alloc);
        }
        let defs_changed = match last_defs_rs {
            Some(ref defs) => {
                let changed = self.cached_files.defs_rs.as_str() != defs.as_str();
                if let Err(msg) =
                    write_if_changed(cx, &session_dir, &self.source_tree, "src/defs.rs", defs.as_str(), &mut self.cached_files.defs_rs, raw_alloc)
                {
                    candidate.free(alloc);
                    cleanup_written_cells(cx, &session_dir, &self.source_tree, &written_cells);
                    return error_eval_response(
                        self.session.turn(),
                        msg.as_str(),
                        "",
                        "",
                        elapsed_ms(phases, started),
                        alloc,
                    );
                }
                changed
            }
            None => false,
        };

        let main_rs = render_session_main_rs(
            replay_turns.as_slice(),
            active_turns.as_slice(),
            TURN_MARKER,
            VALUE_MARKER,
            alloc,
        );
        let main_write = write_file(cx, &session_dir, &self.source_tree, "src/main.rs", main_rs.as_str(), raw_alloc);
        main_rs.free(alloc);
        if let Err(msg) = main_write {
            candidate.free(alloc);
            cleanup_written_cells(cx, &session_dir, &self.source_tree, &written_cells);
            return error_eval_response(self.session.turn(), msg.as_str(), "", "", elapsed_ms(phases, started), alloc);
        }

        self.drain_overlay();
        let capture = CapturePair::new(heap);
        let run_res = {
            let _guard = ActiveSourceTreeGuard::enter_generated(
                Arc::clone(&self.source_tree),
                session_dir.name(),
            );
            run(self.session_rel.0.as_str(), phases, &capture.out, &capture.err)
        };
        let wall_ms = elapsed_ms(phases, started);
        let (run_stdout, run_stderr) = capture.take_strings(raw_alloc);

        let exit_code = match run_res {
            Ok(status) => i32::from(status.0),
            Err(error) => {
                candidate.free(alloc);
                cleanup_written_cells(cx, &session_dir, &self.source_tree, &written_cells);
                if defs_changed {
                    self.cached_files.defs_rs.clear();
                }
                let msg = bstd::mem::format_in!(cx.frame(), "{error}");
                bstd::error::ignored(error, Ignore::SaidInEval);
                return error_eval_response(
                    self.session.turn(),
                    msg.as_str(),
                    run_stdout.as_str(),
                    run_stderr.as_str(),
                    wall_ms,
                    alloc,
                );
            }
        };

        if exit_code != 0 {
            candidate.free(alloc);
            cleanup_written_cells(cx, &session_dir, &self.source_tree, &written_cells);
            if defs_changed {
                self.cached_files.defs_rs.clear();
            }
            let (clean_stdout, _) = split_repl_output(run_stdout.as_str(), TURN_MARKER, VALUE_MARKER);
            let mut diags = parse_blaze_diagnostics(run_stderr.as_str(), alloc);
            if diags.is_empty() && !clean_stdout.is_empty() {
                let extra = parse_blaze_diagnostics(clean_stdout, alloc);
                diags.free_elements_with(alloc);
                diags = extra;
            }
            if diags.is_empty() {
                let detail = run_stderr.as_str().trim();
                let fallback_msg = if exit_code == 101 {
                    OwnString::from_str_in(
                        "REPL cell panicked at runtime (exit 101); session state rolled back",
                        raw_alloc,
                    )
                } else if detail.is_empty() {
                    let s = bstd::mem::format_in!(
                        cx.frame(),
                        "blaze run exited with code {exit_code}; session state rolled back"
                    );
                    OwnString::from_str_in(s.as_str(), raw_alloc)
                } else {
                    OwnString::from_str_in(detail, raw_alloc)
                };
                diags.push(
                    alloc,
                    EvalDiagnostic {
                        severity: DiagnosticSeverity::Error,
                        code: None,
                        message: UnmanagedString::from_str_in(alloc, fallback_msg.as_str()),
                        file: None,
                        line: None,
                        column: None,
                    },
                );
            }
            return EvalResponse {
                ok: false,
                turn: self.turn(),
                value: None,
                stdout: UnmanagedString::from_str_in(alloc, clean_stdout),
                stderr: UnmanagedString::from_str_in(alloc, run_stderr.as_str()),
                diagnostics: diags,
                wall_ms,
            };
        }

        for written in written_cells.iter() {
            if !cand_committed.iter().any(|cell| cell.turn == written.turn)
                && remove_rel_file(cx, &session_dir, written.path.0.as_str())
            {
                self.source_tree.mark_deleted(written.path.0.as_str());
            }
        }
        let root = fs.root();
        for old in self.committed_cells.iter() {
            if !cand_committed.iter().any(|c| c.turn == old.turn) {
                remove_cell_file(
                    cx, &root, &self.source_tree, self.session_rel.0.as_str(), old.turn, raw_alloc,
                );
            }
        }

        let old_session = replace_linear(&mut self.session, candidate);
        old_session.free(alloc);
        self.committed_cells = cand_committed;

        let (turn_stdout, value_opt) =
            split_repl_output(run_stdout.as_str(), TURN_MARKER, VALUE_MARKER);
        EvalResponse::ok(
            self.turn(),
            value_opt.map(|v| UnmanagedString::from_str_in(alloc, v)),
            UnmanagedString::from_str_in(alloc, turn_stdout),
            UnmanagedString::from_str_in(alloc, run_stderr.as_str()),
            wall_ms,
        )
    }

    fn eval_meta_command(
        &mut self,
        cx: &Cx,
        cmd_text: &str,
        fs: &Fs,
        phases: &Phases,
        started: Instant,
        alloc: &BrandedAlloc<'id, Alloc<'a>>,
    ) -> EvalResponse<'id> {
        let raw_alloc = *alloc.alloc();
        let staged = match self.session.stage(cmd_text, RenderOpts::default(), alloc) {
            Ok(s) => s,
            Err(err) => {
                let msg = bstd::mem::format_in!(cx.frame(), "{err}");
                err.free(alloc);
                return error_eval_response(
                    self.session.turn(),
                    msg.as_str(),
                    "",
                    "",
                    elapsed_ms(phases, started),
                    alloc,
                );
            }
        };

        let reply_text = match &staged.snippet {
            Snippet::Meta(MetaCommand::Help) => OwnString::from_str_in(
                "REPL meta-commands: :help, :reset, :items, :bindings, :edition <blaze-2026.11|2024>, :quit",
                raw_alloc,
            ),
            Snippet::Meta(MetaCommand::Reset) => {
                self.pipeline_env.clear(alloc);
                self.pipeline_turns = 0;
                self.clear_generated_cells(cx, fs, raw_alloc);
                OwnString::from_str_in("session reset", raw_alloc)
            }
            Snippet::Meta(MetaCommand::Items) => {
                if self.session.items().is_empty() {
                    OwnString::from_str_in("(no persistent items)", raw_alloc)
                } else {
                    let mut buf = OwnString::new_in(raw_alloc);
                    for (i, it) in self.session.items().iter().enumerate() {
                        if i > 0 {
                            buf.push('\n');
                        }
                        buf.push_str(it.key.kind.as_str());
                        buf.push(' ');
                        buf.push_str(it.key.name.as_str());
                    }
                    buf
                }
            }
            Snippet::Meta(MetaCommand::Bindings) => {
                if self.session.vars().is_empty() && self.pipeline_env.is_empty() {
                    OwnString::from_str_in("(no persistent bindings)", raw_alloc)
                } else {
                    let mut buf = OwnString::new_in(raw_alloc);
                    let mut count = 0usize;
                    for b in self.pipeline_env.bindings() {
                        if count > 0 {
                            buf.push('\n');
                        }
                        buf.push_str(b.name.as_str());
                        buf.push_str(": ");
                        buf.push_str(b.value.type_name());
                        if !b.value.is_persistent() {
                            buf.push_str(" (ephemeral)");
                        }
                        count += 1;
                    }
                    for v in self.session.vars().iter() {
                        if count > 0 {
                            buf.push('\n');
                        }
                        if v.mutable {
                            buf.push_str("mut ");
                        }
                        buf.push_str(v.name.as_str());
                        buf.push_str(": ");
                        buf.push_str(v.ty_text.as_str());
                        count += 1;
                    }
                    buf
                }
            }
            Snippet::Meta(MetaCommand::Edition(ed)) => {
                let mut buf = OwnString::from_str_in("edition set to ", raw_alloc);
                buf.push_str(ed.as_str());
                buf
            }
            Snippet::Meta(MetaCommand::Quit) => OwnString::from_str_in("quit acknowledged", raw_alloc),
            _ => OwnString::new_in(raw_alloc),
        };

        let outcome = self.session.commit(staged, alloc);
        outcome.free(alloc);

        EvalResponse::ok(
            self.turn(),
            Some(UnmanagedString::from_str_in(alloc, reply_text.as_str())),
            UnmanagedString::new(),
            UnmanagedString::new(),
            elapsed_ms(phases, started),
        )
    }
}

fn elapsed_ms(phases: &Phases, started: Instant) -> u64 {
    phases.since(started) / 1_000_000
}

fn join_rel<'a>(base: &str, tail: &str, alloc: Alloc<'a>) -> crate::guarded::Guarded<'a, blaze_own::cap::String> {
    crate::guarded::format_scratch(alloc, format_args!("{base}/{tail}"))
}

fn format_cell_rel<'a>(turn: u64, alloc: Alloc<'a>) -> crate::guarded::Guarded<'a, blaze_own::cap::String> {
    crate::guarded::format_scratch(alloc, format_args!("src/cell_{turn}.rs"))
}

fn ensure_dirs<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    rel: &str,
    alloc: Alloc<'a>,
) -> Result<(), OwnString<Alloc<'a>>> {
    let mut prefix = with alloc = alloc {
        crate::guarded::guard(blaze_own::cap::String::with_capacity(rel.len()), alloc)
    };
    for seg in rel.split('/') {
        if seg.is_empty() {
            continue;
        }
        with alloc = alloc {
            if !prefix.0.is_empty() {
                prefix.0.push('/');
            }
            prefix.0.push_str(seg);
        }
        let seg_path = Path::new(prefix.0.as_str())
            .map_err(|_| OwnString::from_str_in("invalid MCP directory path", alloc))?;
        match root.make_dir_unsynced(cx, &seg_path, Unsynced::No) {
            Ok(_) => {}
            Err(e) if e.kind == FsKind::Exists => {}
            Err(e) => {
                let msg = bstd::mem::format_in!(cx.frame(), "failed to create MCP dir `{}`: {e}", prefix.0.as_str());
                return Err(OwnString::from_str_in(msg.as_str(), alloc));
            }
        }
    }
    Ok(())
}

fn write_file<'a>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    source_tree: &SourceTree,
    rel: &str,
    content: &str,
    alloc: Alloc<'a>,
) -> Result<(), OwnString<Alloc<'a>>> {
    let path = Path::new(rel)
        .map_err(|_| OwnString::from_str_in("invalid MCP file path", alloc))?;
    // Both REPL editions parse with Rust 2024 syntax. The manifest selects the Blaze prelude.
    let rust = rel.ends_with(".rs").then_some(RustFile {
        crate_name: "blaze_repl_session",
        edition: Edition::CURRENT,
    });
    source_tree.apply_edit(rel, content.as_bytes(), rust, None).map_err(|e| {
        let msg = bstd::mem::format_in!(cx.frame(), "failed indexing `{rel}`: {e}");
        OwnString::from_str_in(msg.as_str(), alloc)
    })?;
    let Err(error) =
        dir.publish_unsynced(cx, &path, Content::bytes(content.as_bytes()), Unsynced::No)
    else {
        return Ok(());
    };

    // Recover the published version only on the failed-write path.
    let mut previous = bstd::mem::Bytes::new_in(cx.frame(), "previous generated REPL source");
    let restored = match dir.read_all(cx, &path, &mut previous) {
        Ok(_) => source_tree.apply_edit(rel, previous.as_slice(), rust, None).map(|_| ()),
        Err(e) if e.kind == FsKind::NotFound => source_tree.try_mark_deleted(rel),
        Err(e) => {
            let msg = bstd::mem::format_in!(
                cx.frame(), "failed writing `{rel}`: {error}; could not read previous source: {e}"
            );
            return Err(OwnString::from_str_in(msg.as_str(), alloc));
        }
    };
    let msg = match restored {
        Ok(()) => bstd::mem::format_in!(cx.frame(), "failed writing `{rel}`: {error}"),
        Err(e) => bstd::mem::format_in!(
            cx.frame(), "failed writing `{rel}`: {error}; could not index previous source: {e}"
        ),
    };
    Err(OwnString::from_str_in(msg.as_str(), alloc))
}

fn write_if_changed<'a>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    source_tree: &SourceTree,
    rel: &str,
    content: &str,
    cache: &mut OwnString<Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Result<(), OwnString<Alloc<'a>>> {
    if cache.as_str() == content {
        return Ok(());
    }
    write_file(cx, dir, source_tree, rel, content, alloc)?;
    cache.clear();
    cache.push_str(content);
    Ok(())
}

fn remove_rel_file(cx: &Cx, dir: &Dir<ReadWrite>, rel: &str) -> bool {
    let path = match Path::new(rel) {
        Ok(path) => path,
        Err(e) => {
            bstd::error::ignored(e, Ignore::CleanupCell);
            return false;
        }
    };
    match dir.remove_unsynced(cx, &path, Unsynced::No) {
        Ok(()) => true,
        Err(e) => {
            let absent = e.kind == FsKind::NotFound;
            bstd::error::ignored(e, Ignore::CleanupCell);
            absent
        }
    }
}

fn remove_cell_file(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    source_tree: &SourceTree,
    session_rel: &str,
    turn: u64,
    alloc: Alloc<'_>,
) {
    let cell_rel = format_cell_rel(turn, alloc);
    let full_rel = join_rel(session_rel, cell_rel.0.as_str(), alloc);
    if remove_rel_file(cx, root, full_rel.0.as_str()) {
        source_tree.mark_deleted(cell_rel.0.as_str());
    }
}

fn cleanup_written_cells(
    cx: &Cx,
    session_dir: &Dir<ReadWrite>,
    source_tree: &SourceTree,
    written: &[WrittenCell<'_>],
) {
    for cell in written {
        if remove_rel_file(cx, session_dir, cell.path.0.as_str()) {
            source_tree.mark_deleted(cell.path.0.as_str());
        }
    }
}

fn error_eval_response<'id, 'a>(
    turn: u64,
    message: &str,
    stdout: &str,
    stderr: &str,
    wall_ms: u64,
    alloc: &BrandedAlloc<'id, Alloc<'a>>,
) -> EvalResponse<'id> {
    let mut diagnostics = UnmanagedVec::with_capacity_in(alloc, 1);
    diagnostics.push(
        alloc,
        EvalDiagnostic {
            severity: DiagnosticSeverity::Error,
            code: None,
            message: UnmanagedString::from_str_in(alloc, message),
            file: None,
            line: None,
            column: None,
        },
    );
    EvalResponse {
        ok: false,
        turn,
        value: None,
        stdout: UnmanagedString::from_str_in(alloc, stdout),
        stderr: UnmanagedString::from_str_in(alloc, stderr),
        diagnostics,
        wall_ms,
    }
}

/// Reads one newline-delimited frame from `reader`, bounded to `MAX_MESSAGE_BYTES + 1`.
/// Returns `Ok(false)` on clean EOF.
fn read_bounded_line<R: std::io::BufRead>(
    reader: &mut R,
    out: &mut blaze_own::cap::Vec<u8>,
) -> std::io::Result<bool> using alloc: Alloc<'_> {
    out.clear();
    let max_keep = MAX_MESSAGE_BYTES + 1;
    let mut saw_any = false;
    loop {
        let available = match reader.fill_buf() {
            Ok(b) => b,
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        };
        if available.is_empty() {
            return Ok(saw_any);
        }
        saw_any = true;
        if let Some(nl_pos) = available.iter().position(|&b| b == b'\n') {
            let chunk = &available[..=nl_pos];
            if out.len() < max_keep {
                let take = chunk.len().min(max_keep - out.len());
                out.extend_from_slice(&chunk[..take]);
            }
            reader.consume(nl_pos + 1);
            return Ok(true);
        }
        let len = available.len();
        if out.len() < max_keep {
            let take = len.min(max_keep - out.len());
            out.extend_from_slice(&available[..take]);
        }
        reader.consume(len);
    }
}

/// Top-level `blaze mcp` entrypoint: runs the stdio MCP JSON-RPC 2.0 loop over `stdin`/`stdout`
/// driving `blaze_eval` and `blaze_rpc` completely in-process.
#[expect(clippy::too_many_arguments, reason = "top-level mcp command: each argument one specific capability")]
pub(crate) fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&Net>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let mut argv = OwnVec::with_capacity_in(args.len(), cx.frame());
    argv.extend(args.each());
    match bstd::cli::parse_in(
        &blaze_cli_spec::blaze_app::BLAZE_APP,
        argv.as_slice().get(1..).unwrap_or(&[]),
        raw_alloc,
    ) {
        Ok(bstd::cli::ParseOutcome::Matched(_)) => {}
        Ok(bstd::cli::ParseOutcome::Help { .. } | bstd::cli::ParseOutcome::Version { .. }) => {
            return Ok(Status::OK);
        }
        Err(error) => {
            return Err(crate::parse_error_to_cli(error));
        }
    }

    let stdin = std::io::stdin();
    let mut reader = std::io::BufReader::new(stdin.lock());
    run_over_reader(cx, &mut reader, fs, env, net, host, clock, rng, out, err, phases, heap)
}

#[expect(clippy::too_many_arguments, reason = "testable mcp stdio loop over any BufRead")]
fn run_over_reader<R: std::io::BufRead>(
    cx: &Cx,
    reader: &mut R,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&Net>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let session_id = rng.next_u64();
    let session_rel = crate::guarded::format_scratch(raw_alloc, format_args!(".blaze/mcp-sessions/s-{session_id}"));

    let outcome = with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let mut core = McpCore::new();
        let mut repl = LinearGuard::new(
            ReplDriver::new(with alloc = raw_alloc {
                crate::guarded::guard(blaze_own::cap::String::from_str(session_rel.0.as_str()), raw_alloc)
            }, raw_alloc, heap),
            |r| r.free(&alloc),
        );
        let mut line_buf = with alloc = raw_alloc { crate::guarded::Scratch::with_capacity(4096) };

        loop {
            let read = with alloc = raw_alloc { read_bounded_line(reader, &mut line_buf) };
            match read {
                Ok(false) => break Ok(Status::OK),
                Ok(true) => {}
                Err(io_err) => {
                    let msg = bstd::mem::format_in!(cx.frame(), "blaze mcp: stdin read error: {io_err}");
                    err.line(cx, msg.as_str())?;
                    break Ok(Status::FAILED);
                }
            }

            if line_buf.iter().all(u8::is_ascii_whitespace) {
                continue;
            }

            match core.step(line_buf.as_slice(), &alloc) {
                no @ Step::NoReply => no.free(&alloc),
                Step::Reply(reply) => {
                    let res = out.line(cx, reply.as_str());
                    reply.free(&alloc);
                    res?;
                }
                Step::CallEval { id, code, reset, edition } => {
                    let eval_resp = repl.eval(
                        cx,
                        code.as_str(),
                        reset,
                        edition,
                        fs,
                        env,
                        net,
                        host,
                        clock,
                        rng,
                        phases,
                        heap,
                        &alloc,
                    );
                    let is_error = !eval_resp.ok;
                    let summary = format_eval_summary_in(&eval_resp, &alloc);
                    let structured = eval_resp.to_value(raw_alloc);
                    let reply = encode_tool_result_in(
                        &id,
                        summary.as_str(),
                        &structured,
                        is_error,
                        &alloc,
                    );
                    let res = out.line(cx, reply.as_str());
                    reply.free(&alloc);
                    summary.free(&alloc);
                    eval_resp.free(&alloc);
                    code.free(&alloc);
                    id.free(&alloc);
                    res?;
                }
                Step::CallRpc { id, request } => {
                    let (_status, rpc_resp) = rpc_execute_request(
                        cx,
                        &request,
                        fs,
                        env,
                        net,
                        host,
                        clock,
                        rng,
                        phases,
                        heap,
                        raw_alloc,
                    );
                    let is_error = match &rpc_resp {
                        Response::Err { .. } => true,
                        Response::Ok { exit_code, .. } => *exit_code != 0,
                    };
                    let summary = format_rpc_summary_in(&rpc_resp, &alloc);
                    let structured = rpc_resp.to_value(raw_alloc);
                    let reply = encode_tool_result_in(
                        &id,
                        summary.as_str(),
                        &structured,
                        is_error,
                        &alloc,
                    );
                    let res = out.line(cx, reply.as_str());
                    reply.free(&alloc);
                    summary.free(&alloc);
                    id.free(&alloc);
                    drop(request);
                    res?;
                }
            }
        }
    });

    match Path::new(session_rel.0.as_str()) {
        Ok(path) => {
            if let Err(e) = fs.root().remove_dir_all_unsynced(
                cx,
                &path,
                RemoveAllOpts {
                    limits: WalkLimits { folders: 2048, entries: 16384, depth: 32 },
                    frame: cx.frame(),
                },
                Unsynced::No,
            ) {
                bstd::error::ignored(e, Ignore::CleanupSessionDir);
            }
        }
        Err(e) => bstd::error::ignored(e, Ignore::CleanupSessionDir),
    }

    outcome
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cold_session_hash(cx: &Cx, dir: &Dir<ReadWrite>) -> [u8; 2048] {
        use bstd::fs::EntryKind;

        let frame = cx.frame();
        let mut hash = LtHash::zero();
        let mut bytes = bstd::mem::Bytes::new_in(frame, "cold generated REPL source");
        dir.walk(
            cx,
            None,
            WalkLimits { folders: 16, entries: 1024, depth: 8 },
            frame,
            |entries, enter| -> Result<(), CliError> {
                for (idx, (_, kind)) in entries.iter().enumerate() {
                    match kind {
                        EntryKind::Dir => enter.enter(idx),
                        EntryKind::File => {
                            let path = entries.path(idx)?;
                            bytes.clear();
                            dir.read_all(cx, &path, &mut bytes)?;
                            hash.add(&crate::source_tree::file_contribution(
                                path.as_str(), bytes.as_slice(), path.as_str().ends_with(".rs"),
                            ));
                        }
                        other => panic!("unexpected generated fixture entry: {other:?}"),
                    }
                }
                Ok(())
            },
        )
        .expect("walk disk fixture");
        hash.to_bytes()
    }

    fn repl_edit_work(extra_files: usize) -> [(usize, usize, u64); 6] {
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::mem::TASK_FRAME;
        use bstd::test::BUDGET;

        let io = Io::simulated(SimWorld::new(72, Limits::USUAL));
        let fs = io.need_fs().expect("fs");
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let mut phases = Phases::new(io.need_clock().expect("clock"));
        let heap = blaze_own::testing::heap();
        let raw_alloc = heap.alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(raw_alloc, brand);
            let mut repl = LinearGuard::new(
                ReplDriver::new(crate::guarded::format_scratch(raw_alloc, format_args!("repl")), raw_alloc, heap),
                |driver| driver.free(&alloc),
            );
            let session_dir = repl.ensure_workspace(&cx, &fs, raw_alloc).expect("workspace");
            for idx in 0..extra_files {
                let path = std::format!("src/unrelated_{idx}.rs");
                write_file(&cx, &session_dir, &repl.source_tree, &path, "fn unused() {}", raw_alloc)
                    .expect("seed unrelated file");
            }
            repl.drain_overlay();

            let mut work = [(0, 0, 0); 6];
            let turns = [
                ("fn helper() -> u32 { 1 }", false, Some("{ 1 }")),
                ("fn helper() -> u32 { 2 }", false, Some("{ 2 }")),
                ("let x: u32 = 1;", false, Some("{ 2 }")),
                ("let x: u32 = 2;", false, Some("{ 2 }")),
                ("let rejected: u32 = 3;", true, Some("{ 2 }")),
                (":reset", false, None),
            ];
            for (idx, (code, reject, expected_defs)) in turns.into_iter().enumerate() {
                let hits_before = repl.overlay_delta_hits;
                let mut ran = false;
                let response = repl.eval_with_runner(
                    &cx, code, false, None, &fs, &mut phases, heap, &alloc,
                    |_, _, _, _| {
                        ran = true;
                        let local = SourceTree::open_local(&session_dir, heap);
                        let _local_guard = ActiveSourceTreeGuard::enter(Some(Arc::new(local)));
                        let source = crate::source_tree::active_source_tree().expect("bound REPL tree");
                        assert!(!source.has_disk_backing());
                        // The simulated root lacks these generated paths. The engine's source
                        // reader must resolve them through the binding.
                        let mut bytes = bstd::mem::Bytes::new_in(cx.frame(), "live REPL definitions");
                        assert!(
                            crate::sweep::read_checkout_file(&cx, &fs.root(), "src/defs.rs", &mut bytes)
                                .is_ok()
                        );
                        let defs = core::str::from_utf8(bytes.as_slice()).expect("Rust definitions");
                        assert!(defs.contains(expected_defs.expect("executable turn")));
                        Ok(if reject { Status::FAILED } else { Status::OK })
                    },
                );
                let ok = response.ok;
                response.free(&alloc);
                assert_eq!(ok, !reject);
                assert_eq!(ran, expected_defs.is_some());
                assert!(repl.overlay_delta_hits > hits_before);
                assert!(repl.last_delta_files > 0);
                assert!(repl.last_delta_items > 0);
                assert!(repl.last_lthash.to_bytes() == cold_session_hash(&cx, &session_dir));
                work[idx] = (
                    repl.last_delta_files,
                    repl.last_delta_items,
                    repl.overlay_delta_hits - hits_before,
                );
            }
            assert!(repl.committed_cells.is_empty());
            let src = session_dir.subdir(&Path::new("src").expect("src"));
            assert!(
                src.own_entries(&cx)
                    .expect("list after reset")
                    .iter()
                    .all(|(name, _)| !name.starts_with("cell_"))
            );
            work
        })
    }

    #[test]
    fn repl_overlay_tracks_redefinition_rollback_and_reset_at_constant_delta_work() {
        bstd::test::assert_eq!(repl_edit_work(8), repl_edit_work(128));
    }

    #[test]
    fn mcp_initialize_tools_list_and_eval_meta_run_in_process() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut cursor = std::io::Cursor::new(
            concat!(
                r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26","capabilities":{},"clientInfo":{"name":"test","version":"0"}}}"#,
                "\n",
                r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#,
                "\n",
                r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#,
                "\n",
                r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"blaze_eval","arguments":{"code":":help"}}}"#,
                "\n",
            )
            .as_bytes(),
        );
        let (mut line, mut replies) = with alloc = alloc {
            (crate::guarded::Scratch::new(), crate::guarded::Scratch::new())
        };
        with_brand(|brand| {
            let balloc = BrandedAlloc::new(alloc, brand);
            let mut core = McpCore::new();
            loop {
                let read = with alloc = alloc { read_bounded_line(&mut cursor, &mut line) };
                if !read.expect("read") {
                    break;
                }
                match core.step(line.as_slice(), &balloc) {
                    no @ Step::NoReply => no.free(&balloc),
                    Step::Reply(r) => {
                        with alloc = alloc {
                            let text = blaze_own::cap::String::from_str(r.as_str());
                            replies.push(crate::guarded::guard(text, alloc));
                        }
                        r.free(&balloc);
                    }
                    Step::CallEval { id, code, .. } => {
                        bstd::test::assert_eq!(code.as_str(), ":help");
                        id.free(&balloc);
                        code.free(&balloc);
                    }
                    Step::CallRpc { id, request } => {
                        id.free(&balloc);
                        drop(request);
                        panic!("unexpected rpc step");
                    }
                }
            }
        });
        bstd::test::assert_eq!(replies.len(), 2);
        assert!(replies[0].0.as_str().contains("\"protocolVersion\":\"2025-03-26\""));
        assert!(replies[1].0.as_str().contains("\"blaze_eval\""));
        assert!(replies[1].0.as_str().contains("\"blaze_rpc\""));
    }
}
