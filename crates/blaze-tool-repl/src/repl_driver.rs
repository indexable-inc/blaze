//! Shared REPL turn driver over `blaze-repl`, `bstd::fs`, and sibling core `blaze`.
//!
//! Used by both `blaze-repl` (`blaze repl`, `blaze eval`) and `blaze-mcp` (`blaze_eval`):
//! - Stages Rust cells, `src/defs.rs`, `src/state_rt.rs`, `src/main.rs`, and `Cargo.toml` in
//!   an isolated `.blaze/{repl,mcp}-sessions/<id>` directory under `fs.root()`.
//! - Executes incremental JIT turns via the sibling core `blaze` binary (`blaze run --quiet <dir>`).

use blaze_api::DiagnosticSeverity;
use blaze_mcp::parse_blaze_diagnostics;
use blaze_own::cap::{BTreeMap, CompactString, CompactVec, String, Vec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, Heap, LinearGuard, replace_linear};
use blaze_repl::{
    EvalDiagnostic, EvalResponse, EvictReason, MetaCommand, OutputFormat, PipelineEnv, RenderOpts,
    ReplEdition, ReplSession, RestoredSession, Snippet, VarAccess, WorkspaceCatalog,
    is_pipeline_snippet, render_session_main_rs, split_repl_output, split_snippet_units,
};
use bstd::Cx;
use bstd::clock::{Clock, Instant};
use bstd::env::Env;
use bstd::fs::{Content, Dir, Fs, FsKind, ReadWrite, Unsynced};
use bstd::host::Host;
use bstd::net::Net;
use bstd::path::Path;
use bstd::rng::Rng;

use crate::Phases;
use crate::guarded::{Guarded, Scratch, guard};

const TURN_MARKER: &str = "__BLAZE_REPL_TURN_START_7F3A9C__";
const VALUE_MARKER: &str = "__BLAZE_REPL_VALUE_7F3A9C__:";

#[derive(Clone, Copy)]
enum Ignore {
    CleanupCell,
    LoadWorkspaceCatalog,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::CleanupCell => {
                "mcp-cleanup-cell: best-effort removal of an ephemeral REPL cell file during rollback or reset"
            }
            Ignore::LoadWorkspaceCatalog => {
                "mcp-load-workspace-catalog: best-effort workspace catalog scan for MCP pipeline eval; falls back to empty catalog"
            }
        }
    }
}

#[blaze::linear]
struct CommittedCell {
    turn: u64,
    bound_var: Option<String>,
    used_vars: Vec<String>,
    pure_binding: bool,
}

impl<'a> DropWith<Alloc<'a>> for CommittedCell {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.bound_var.drop_with(alloc);
        self.used_vars.drop_with_alloc_elems(alloc);
    }
}

#[blaze::linear]
struct CachedFiles {
    cargo_toml: String,
    defs_rs: String,
    state_rt_rs: String,
}

impl CachedFiles {
    fn new() -> Self {
        Self { cargo_toml: String::new(), defs_rs: String::new(), state_rt_rs: String::new() }
    }

    fn clear(&mut self) {
        self.cargo_toml.clear();
        self.defs_rs.clear();
        self.state_rt_rs.clear();
    }
}

struct WrittenCell<'a> {
    path: Guarded<'a, String>,
    turn: u64,
}

#[blaze::linear]
pub struct ReplDriver<'id, 'a> {
    session: ReplSession,
    pipeline_env: PipelineEnv,
    workspace_catalog: Option<WorkspaceCatalog>,
    pipeline_turns: u64,
    committed_cells: Vec<CommittedCell>,
    cached_files: CachedFiles,
    // Preserve the MCP caller's invariant brand until its own migration.
    _brand: core::marker::PhantomData<fn(&'id ()) -> &'id ()>,
    session_rel: Guarded<'a, String>,
    dir_initialized: bool,
}

impl<'id, 'a> DropWith<Alloc<'a>> for ReplDriver<'id, 'a> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.session.drop_with(alloc);
        self.pipeline_env.drop_with(alloc);
        self.workspace_catalog.drop_with(alloc);
        self.committed_cells.drop_with_alloc_elems(alloc);
        let CachedFiles { cargo_toml, defs_rs, state_rt_rs } = self.cached_files;
        cargo_toml.drop_with(alloc);
        defs_rs.drop_with(alloc);
        state_rt_rs.drop_with(alloc);
    }
}

impl<'id, 'a> ReplDriver<'id, 'a> {
    pub fn new(session_rel: Guarded<'a, String>, _raw_alloc: Alloc<'a>) -> Self {
        Self {
            session: ReplSession::new(ReplEdition::Rust2024),
            pipeline_env: PipelineEnv::new(),
            workspace_catalog: None,
            pipeline_turns: 0,
            committed_cells: Vec::new(),
            cached_files: CachedFiles::new(),
            _brand: core::marker::PhantomData,
            session_rel,
            dir_initialized: false,
        }
    }

    #[blaze::consumes]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'a>>) {
        self.drop_with(*alloc.alloc());
    }

    pub fn edition(&self) -> ReplEdition {
        self.session.edition()
    }

    pub fn set_edition(&mut self, ed: ReplEdition) {
        self.session.set_edition(ed);
    }

    pub fn turn(&self) -> u64 {
        self.session.turn() + self.pipeline_turns
    }

    pub fn total_bindings(&self) -> usize {
        self.session.vars().len() + self.pipeline_env.len()
    }

    pub fn items_count(&self) -> usize {
        self.session.items().len()
    }

    pub fn pipeline_env(&self) -> &PipelineEnv {
        &self.pipeline_env
    }

    pub fn workspace_catalog(&self) -> Option<&WorkspaceCatalog> {
        self.workspace_catalog.as_ref()
    }

    pub fn set_workspace_catalog(
        &mut self,
        catalog: WorkspaceCatalog,
    ) using alloc: Alloc<'a> {
        if let Some(old) = replace_linear(&mut self.workspace_catalog, Some(catalog)) {
            old.free();
        }
    }

    pub fn restore_pipeline_state(
        &mut self,
        restored: RestoredSession,
    ) using alloc: Alloc<'a> {
        self.session.set_edition(restored.edition);
        self.pipeline_turns = restored.turn;
        let old = replace_linear(&mut self.pipeline_env, restored.env);
        old.free();
    }

    pub fn reset_all(&mut self, cx: &Cx, fs: &Fs) using alloc: Alloc<'a> {
        self.reset_state(cx, fs);
    }

    pub fn cleanup_scratch(&mut self, cx: &Cx, fs: &Fs, raw_alloc: Alloc<'a>) {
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
                remove_cell_file(cx, &root, self.session_rel.0.as_str(), cell.turn, alloc);
            }
        }
        while let Some(cell) = self.committed_cells.pop() {
            cell.drop_with(alloc);
        }
        self.cached_files.clear();
    }

    fn reset_state(&mut self, cx: &Cx, fs: &Fs) using alloc: Alloc<'a> {
        self.session.reset().drop_with_alloc_elems(alloc);
        self.pipeline_env.clear();
        self.pipeline_turns = 0;
        self.clear_generated_cells(cx, fs, alloc);
    }

    fn ensure_workspace(
        &mut self,
        cx: &Cx,
        fs: &Fs,
    ) -> Result<Dir<ReadWrite>, Guarded<'a, String>> using alloc: Alloc<'a> {
        let root = fs.root();
        if !self.dir_initialized {
            let src_rel = join_rel(self.session_rel.0.as_str(), "src", alloc);
            ensure_dirs(cx, &root, src_rel.0.as_str())?;
            self.dir_initialized = true;
        }
        let session_path = Path::new(self.session_rel.0.as_str())
            .map_err(|_| guard(String::from_str("invalid MCP session path"), alloc))?;
        Ok(root.subdir(&session_path))
    }

    #[expect(clippy::too_many_arguments, reason = "REPL turn driver: explicit capabilities")]
    pub fn eval(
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
    ) -> EvalResponse
    where
        'a: 'static,
    {
        with alloc = *alloc.alloc() {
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
            )
        }
    }

    #[expect(clippy::too_many_arguments, reason = "unified REPL/pipeline turn driver: explicit capabilities")]
    pub fn eval_formatted(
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
    ) -> EvalResponse
    using alloc: Alloc<'static>
    where
        'a: 'static,
    {
        if reset {
            self.reset_state(cx, fs);
        }
        if let Some(ed) = edition {
            self.session.set_edition(ed);
        }

        if is_pipeline_snippet(code, &self.pipeline_env) {
            if self.workspace_catalog.is_none() {
                let cat = match crate::repl_command::load_workspace_catalog(cx, &fs.root()) {
                    Ok(cat) => cat,
                    Err(err) => {
                        bstd::error::ignored(err, Ignore::LoadWorkspaceCatalog);
                        WorkspaceCatalog::empty()
                    }
                };
                self.set_workspace_catalog(cat);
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
            );
            if resp.ok {
                self.pipeline_turns += 1;
            }
            return resp;
        }

        let raw_alloc = heap.alloc();
        self.eval_with_runner(
            cx,
            code,
            fs,
            phases,
            |session, _phases| {
                let out = crate::host::run_sibling_blaze_capture(
                    env,
                    &["run", "--quiet", session],
                    None,
                    raw_alloc,
                )?;
                Ok((out.exit_code, out.stdout, out.stderr))
            },
        )
    }

    fn eval_with_runner<S: AsRef<str>>(
        &mut self,
        cx: &Cx,
        code: &str,
        fs: &Fs,
        phases: &mut Phases,
        run: impl FnOnce(&str, &mut Phases) -> Result<(i32, S, S), S>,
    ) -> EvalResponse using alloc: Alloc<'a> {
        let started = phases.now();
        let units = LinearGuard::new(split_snippet_units(code), |units: CompactVec<CompactString>| {
            units.drop_with_alloc_elems(alloc);
        });
        if units.is_empty() {
            return EvalResponse::ok(
                self.session.turn(),
                None,
                CompactString::new(),
                CompactString::new(),
                elapsed_ms(phases, started),
            );
        }

        if units.len() == 1
            && units[0].as_str().starts_with(':')
            && !units[0].as_str().starts_with("::")
        {
            return self.eval_meta_command(cx, units[0].as_str(), fs, phases, started);
        }

        let session_dir = match self.ensure_workspace(cx, fs) {
            Ok(d) => d,
            Err(msg) => {
                return error_eval_response(
                    self.session.turn(),
                    msg.0.as_str(),
                    "",
                    "",
                    elapsed_ms(phases, started),
                );
            }
        };

        let mut candidate = LinearGuard::new(self.session.clone_in(), |session: ReplSession| {
            session.drop_with(alloc);
        });
        let mut pending = LinearGuard::new(Vec::<CommittedCell>::new(), |cells: Vec<CommittedCell>| {
            cells.drop_with_alloc_elems(alloc);
        });
        let mut stale = Scratch::new();
        let mut active_turns = Scratch::new();
        let mut written_cells = Scratch::new();
        let mut last_cargo_toml = None;
        let mut last_defs_rs = None;
        let mut last_state_rt_rs = None;

        for unit in units.iter() {
            let staged = match candidate.stage(unit.as_str(), RenderOpts::default()) {
                Ok(s) => s,
                Err(err) => {
                    let msg = bstd::mem::format_in!(cx.frame(), "{err}");
                    err.free();
                    cleanup_written_cells(cx, &session_dir, &written_cells);
                    return error_eval_response(
                        self.session.turn(),
                        msg.as_str(),
                        "",
                        "",
                        elapsed_ms(phases, started),
                    );
                }
            };

            let is_binding = matches!(&staged.snippet, Snippet::Binding { .. });
            let is_stmts = matches!(&staged.snippet, Snippet::Stmts { .. });
            let mutates_any = staged
                .var_uses
                .iter()
                .any(|u| matches!(u.access, VarAccess::BorrowMut | VarAccess::Move));
            let is_stateful = is_binding || is_stmts || mutates_any;
            if let Some(ref rc) = staged.rendered {
                let turn = rc.turn;
                let cell_rel = format_cell_rel(turn, alloc);
                let cell_write = write_file(
                    cx, &session_dir, cell_rel.0.as_str(), rc.cell_rs.as_str(),
                );
                written_cells.push(WrittenCell { path: cell_rel, turn });
                if let Err(msg) = cell_write {
                    staged.free();
                    cleanup_written_cells(cx, &session_dir, &written_cells);
                    return error_eval_response(
                        self.session.turn(),
                        msg.0.as_str(),
                        "",
                        "",
                        elapsed_ms(phases, started),
                    );
                }
                active_turns.push(turn);
                last_cargo_toml = Some(guard(String::from_str(rc.cargo_toml.as_str()), alloc));
                last_defs_rs = Some(guard(String::from_str(rc.defs_rs.as_str()), alloc));
                last_state_rt_rs = Some(guard(String::from_str(rc.state_rt_rs.as_str()), alloc));
            }

            // Cutoffs refer to the original order, before any turn is evicted.
            let cutoff = self.committed_cells.len() + pending.len();
            if is_stateful && let Some(&turn) = active_turns.as_slice().last() {
                let bound_var = staged.new_binding.as_ref().map(|b| String::from_str(b.name.as_str()));
                let mut used_vars = Vec::with_capacity(staged.var_uses.len());
                for u in staged.var_uses.iter() {
                    used_vars.push(String::from_str(u.name.as_str()));
                }
                pending.push(CommittedCell {
                    turn, bound_var, used_vars, pure_binding: is_binding && !mutates_any,
                });
            }
            let outcome = candidate.commit(staged);
            for ev in outcome.evicted_slots.iter() {
                if ev.reason == EvictReason::StaleType {
                    stale.push((guard(String::from_str(ev.name.as_str()), alloc), cutoff));
                }
            }
            outcome.free();
        }
        drop(units);

        // Resolve each cell once. Keeping the old list intact until the runner
        // succeeds also avoids copying its owned strings for rollback.
        let mut replay_turns = Scratch::new();
        let mut retained = Scratch::new();
        let mut retained_turns = Scratch::new();
        {
            let mut stale_before = BTreeMap::new();
            for (name, cutoff) in stale.iter() {
                let _ = stale_before.insert(name.0.as_str(), *cutoff);
            }
            let mut replaced_before = BTreeMap::new();
            for (i, cell) in pending.iter().enumerate() {
                if cell.pure_binding && let Some(name) = &cell.bound_var {
                    let _ = replaced_before.insert(name.as_str(), self.committed_cells.len() + i);
                }
            }
            for (i, cell) in self.committed_cells.iter().chain(pending.iter()).enumerate() {
                let stale_name = |name: &String| {
                    stale_before.get(name.as_str()).is_some_and(|&end| i < end)
                };
                let replaced = cell.pure_binding && cell.bound_var.as_ref().is_some_and(|name| {
                    replaced_before.get(name.as_str()).is_some_and(|&end| i < end)
                });
                let keep = !replaced
                    && !cell.bound_var.as_ref().is_some_and(stale_name)
                    && !cell.used_vars.iter().any(stale_name);
                retained.push(keep);
                if keep {
                    retained_turns.push(cell.turn);
                    if i < self.committed_cells.len() {
                        replay_turns.push(cell.turn);
                    }
                }
            }
            replaced_before.free();
            stale_before.free();
        }

        if let Some(ref toml) = last_cargo_toml
            && let Err(msg) =
                write_if_changed(cx, &session_dir, "Cargo.toml", toml.0.as_str(), &mut self.cached_files.cargo_toml)
        {
            cleanup_written_cells(cx, &session_dir, &written_cells);
            return error_eval_response(self.session.turn(), msg.0.as_str(), "", "", elapsed_ms(phases, started));
        }
        if let Some(ref rt) = last_state_rt_rs
            && let Err(msg) =
                write_if_changed(cx, &session_dir, "src/state_rt.rs", rt.0.as_str(), &mut self.cached_files.state_rt_rs)
        {
            cleanup_written_cells(cx, &session_dir, &written_cells);
            return error_eval_response(self.session.turn(), msg.0.as_str(), "", "", elapsed_ms(phases, started));
        }
        let defs_changed = match last_defs_rs {
            Some(ref defs) => {
                let changed = self.cached_files.defs_rs.as_str() != defs.0.as_str();
                if let Err(msg) =
                    write_if_changed(cx, &session_dir, "src/defs.rs", defs.0.as_str(), &mut self.cached_files.defs_rs)
                {
                    cleanup_written_cells(cx, &session_dir, &written_cells);
                    return error_eval_response(
                        self.session.turn(),
                        msg.0.as_str(),
                        "",
                        "",
                        elapsed_ms(phases, started),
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
        );
        let main_write = write_file(cx, &session_dir, "src/main.rs", main_rs.as_str());
        main_rs.free();
        if let Err(msg) = main_write {
            cleanup_written_cells(cx, &session_dir, &written_cells);
            return error_eval_response(self.session.turn(), msg.0.as_str(), "", "", elapsed_ms(phases, started));
        }

        let run_res = run(self.session_rel.0.as_str(), phases);
        let wall_ms = elapsed_ms(phases, started);

        let (exit_code, run_stdout, run_stderr) = match run_res {
            Ok(tuple) => tuple,
            Err(msg) => {
                cleanup_written_cells(cx, &session_dir, &written_cells);
                if defs_changed {
                    self.cached_files.defs_rs.clear();
                }
                return error_eval_response(
                    self.session.turn(),
                    msg.as_ref(),
                    "",
                    "",
                    wall_ms,
                );
            }
        };

        if exit_code != 0 {
            cleanup_written_cells(cx, &session_dir, &written_cells);
            if defs_changed {
                self.cached_files.defs_rs.clear();
            }
            let (clean_stdout, _) = split_repl_output(run_stdout.as_ref(), TURN_MARKER, VALUE_MARKER);
            let mut diags = parse_blaze_diagnostics(run_stderr.as_ref());
            if diags.is_empty() && !clean_stdout.is_empty() {
                let extra = parse_blaze_diagnostics(clean_stdout);
                diags.drop_with_alloc_elems(alloc);
                diags = extra;
            }
            if diags.is_empty() {
                let detail = run_stderr.as_ref().trim();
                let fallback_msg = if exit_code == 101 {
                    CompactString::from_str(
                        "REPL cell panicked at runtime (exit 101); session state rolled back",
                    )
                } else if detail.is_empty() {
                    let s = bstd::mem::format_in!(
                        cx.frame(),
                        "blaze run exited with code {exit_code}; session state rolled back"
                    );
                    CompactString::from_str(s.as_str())
                } else {
                    CompactString::from_str(detail)
                };
                diags.push(
                    EvalDiagnostic {
                        severity: DiagnosticSeverity::Error,
                        code: None,
                        message: fallback_msg,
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
                stdout: CompactString::from_str(clean_stdout),
                stderr: CompactString::from_str(run_stderr.as_ref()),
                diagnostics: diags,
                wall_ms,
            };
        }

        for written in written_cells.iter() {
            if retained_turns.binary_search(&written.turn).is_err() {
                let _ = remove_rel_file(cx, &session_dir, written.path.0.as_str());
            }
        }
        let root = fs.root();
        for old in self.committed_cells.iter() {
            if retained_turns.binary_search(&old.turn).is_err() {
                remove_cell_file(cx, &root, self.session_rel.0.as_str(), old.turn, alloc);
            }
        }

        let old_session = replace_linear(&mut self.session, LinearGuard::dismiss(candidate));
        old_session.free();
        append_retained(&mut self.committed_cells, &mut pending, &retained);

        let (turn_stdout, value_opt) =
            split_repl_output(run_stdout.as_ref(), TURN_MARKER, VALUE_MARKER);
        EvalResponse::ok(
            self.turn(),
            value_opt.map(|v| CompactString::from_str(v)),
            CompactString::from_str(turn_stdout),
            CompactString::from_str(run_stderr.as_ref()),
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
    ) -> EvalResponse using alloc: Alloc<'a> {
        let staged = match self.session.stage(cmd_text, RenderOpts::default()) {
            Ok(s) => s,
            Err(err) => {
                let msg = bstd::mem::format_in!(cx.frame(), "{err}");
                err.free();
                return error_eval_response(
                    self.session.turn(),
                    msg.as_str(),
                    "",
                    "",
                    elapsed_ms(phases, started),
                );
            }
        };

        let reply_text = match &staged.snippet {
            Snippet::Meta(MetaCommand::Help) => CompactString::from_str(
                "REPL meta-commands: :help, :reset, :items, :bindings, :edition <blaze-2026.11|2024>, :quit",
            ),
            Snippet::Meta(MetaCommand::Reset) => {
                self.pipeline_env.clear();
                self.pipeline_turns = 0;
                self.clear_generated_cells(cx, fs, alloc);
                CompactString::from_str("session reset")
            }
            Snippet::Meta(MetaCommand::Items) => {
                if self.session.items().is_empty() {
                    CompactString::from_str("(no persistent items)")
                } else {
                    let mut buf = CompactString::new();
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
                    CompactString::from_str("(no persistent bindings)")
                } else {
                    let mut buf = CompactString::new();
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
                let mut buf = CompactString::from_str("edition set to ");
                buf.push_str(ed.as_str());
                buf
            }
            Snippet::Meta(MetaCommand::Quit) => CompactString::from_str("quit acknowledged"),
            Snippet::Meta(MetaCommand::Unknown(_))
            | Snippet::Empty
            | Snippet::Item { .. }
            | Snippet::Binding { .. }
            | Snippet::Expr { .. }
            | Snippet::Stmts { .. } => CompactString::new(),
        };

        let outcome = self.session.commit(staged);
        outcome.free();

        EvalResponse::ok(
            self.turn(),
            Some(reply_text),
            CompactString::new(),
            CompactString::new(),
            elapsed_ms(phases, started),
        )
    }
}

/// Stable compaction preserves replay order and consumes every rejected cell once.
fn append_retained<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] committed: &mut Vec<T>,
    #[blaze::consumes] pending: &mut Vec<T>,
    retained: &[bool],
) using alloc: Alloc<'a> {
    pending.as_mut_slice().reverse();
    while let Some(cell) = pending.pop() {
        committed.push(cell);
    }
    let mut kept = 0;
    for (i, &keep) in retained.iter().enumerate() {
        if keep {
            committed.as_mut_slice().swap(kept, i);
            kept += 1;
        }
    }
    while committed.len() > kept {
        committed.pop().expect("nonempty rejected tail").drop_with(alloc);
    }
}

fn elapsed_ms(phases: &Phases, started: Instant) -> u64 {
    phases.since(started) / 1_000_000
}

fn join_rel<'a>(base: &str, tail: &str, alloc: Alloc<'a>) -> Guarded<'a, String> {
    crate::guarded::format_scratch(alloc, format_args!("{base}/{tail}"))
}

fn format_cell_rel<'a>(turn: u64, alloc: Alloc<'a>) -> Guarded<'a, String> {
    crate::guarded::format_scratch(alloc, format_args!("src/cell_{turn}.rs"))
}

fn ensure_dirs<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    rel: &str,
) -> Result<(), Guarded<'a, String>> using alloc: Alloc<'a> {
    let mut prefix = guard(String::with_capacity(rel.len()), alloc);
    for seg in rel.split('/') {
        if seg.is_empty() {
            continue;
        }
        if !prefix.0.is_empty() {
            prefix.0.push('/');
        }
        prefix.0.push_str(seg);
        let seg_path = Path::new(prefix.0.as_str())
            .map_err(|_| guard(String::from_str("invalid MCP directory path"), alloc))?;
        match root.make_dir_unsynced(cx, &seg_path, Unsynced::No) {
            Ok(_) => {}
            Err(e) if e.kind == FsKind::Exists => {}
            Err(e) => {
                let msg = bstd::mem::format_in!(cx.frame(), "failed to create MCP dir `{}`: {e}", prefix.0.as_str());
                return Err(guard(String::from_str(msg.as_str()), alloc));
            }
        }
    }
    Ok(())
}

fn write_file<'a>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    rel: &str,
    content: &str,
) -> Result<(), Guarded<'a, String>> using alloc: Alloc<'a> {
    let path = Path::new(rel)
        .map_err(|_| guard(String::from_str("invalid REPL session file path"), alloc))?;
    if let Err(error) = dir.publish_unsynced(cx, &path, Content::bytes(content.as_bytes()), Unsynced::No) {
        let msg = bstd::mem::format_in!(cx.frame(), "failed writing `{rel}`: {error}");
        return Err(guard(String::from_str(msg.as_str()), alloc));
    }
    Ok(())
}

fn write_if_changed<'a>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    rel: &str,
    content: &str,
    cache: &mut String,
) -> Result<(), Guarded<'a, String>> using alloc: Alloc<'a> {
    if cache.as_str() == content {
        return Ok(());
    }
    write_file(cx, dir, rel, content)?;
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
    session_rel: &str,
    turn: u64,
    alloc: Alloc<'_>,
) {
    let cell_rel = format_cell_rel(turn, alloc);
    let full_rel = join_rel(session_rel, cell_rel.0.as_str(), alloc);
    let _ = remove_rel_file(cx, root, full_rel.0.as_str());
}

fn cleanup_written_cells(
    cx: &Cx,
    session_dir: &Dir<ReadWrite>,
    written: &[WrittenCell<'_>],
) {
    for cell in written {
        let _ = remove_rel_file(cx, session_dir, cell.path.0.as_str());
    }
}

fn error_eval_response(
    turn: u64,
    message: &str,
    stdout: &str,
    stderr: &str,
    wall_ms: u64,
) -> EvalResponse using alloc: Alloc<'_> {
    let mut diagnostics = CompactVec::with_capacity(1);
    diagnostics.push(
        EvalDiagnostic {
            severity: DiagnosticSeverity::Error,
            code: None,
            message: CompactString::from_str(message),
            file: None,
            line: None,
            column: None,
        },
    );
    EvalResponse {
        ok: false,
        turn,
        value: None,
        stdout: CompactString::from_str(stdout),
        stderr: CompactString::from_str(stderr),
        diagnostics,
        wall_ms,
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::with_brand;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::*;

    #[test]
    fn repl_driver_stages_redefinition_rollback_and_reset_cleanly() {
        let io = Io::simulated(SimWorld::new(72, Limits::USUAL));
        let fs = io.need_fs().expect("fs");
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let mut phases = Phases::new(io.need_clock().expect("clock"));
        let heap = blaze_own::testing::heap();
        let raw_alloc = heap.alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(raw_alloc, brand);
            let mut repl = LinearGuard::new(
                ReplDriver::new(
                    crate::guarded::format_scratch(raw_alloc, format_args!("repl")),
                    raw_alloc,
                ),
                |driver| driver.free(&alloc),
            );
            let workspace = with alloc = raw_alloc { repl.ensure_workspace(&cx, &fs) };
            let session_dir = match workspace {
                Ok(dir) => dir,
                Err(msg) => panic!("workspace creation failed: {}", msg.0.as_str()),
            };

            let turns = [
                ("fn helper() -> u32 { 1 }", false, Some("{ 1 }"), 0),
                ("fn helper() -> u32 { 2 }", false, Some("{ 2 }"), 0),
                ("let x: u32 = 1;", false, Some("{ 2 }"), 1),
                ("let x: u32 = 2;", false, Some("{ 2 }"), 1),
                ("let rejected: u32 = 3;", true, Some("{ 2 }"), 1),
                (":reset", false, None, 0),
            ];
            for (code, reject, expected_defs, expected_cells) in turns {
                let mut ran = false;
                let response = with alloc = raw_alloc {
                    repl.eval_with_runner(
                        &cx,
                        code,
                        &fs,
                        &mut phases,
                        |_, _| {
                            ran = true;
                            let mut bytes = bstd::mem::Bytes::new_in(cx.frame(), "live REPL definitions");
                            session_dir
                                .read_all(&cx, &Path::new("src/defs.rs").expect("defs"), &mut bytes)
                                .expect("read defs.rs");
                            let defs = core::str::from_utf8(bytes.as_slice()).expect("utf8");
                            assert!(defs.contains(expected_defs.expect("executable turn")));
                            Ok((if reject { 1 } else { 0 }, "", ""))
                        },
                    )
                };
                let ok = response.ok;
                response.free(&alloc);
                assert_eq!(ok, !reject);
                assert_eq!(repl.committed_cells.len(), expected_cells);
                assert_eq!(ran, expected_defs.is_some());
            }
            assert!(repl.committed_cells.is_empty());
            let src = session_dir.subdir(&Path::new("src").expect("src"));
            assert!(
                src.own_entries(&cx)
                    .expect("list after reset")
                    .iter()
                    .all(|(name, _)| !name.starts_with("cell_"))
            );
        });
    }
}
