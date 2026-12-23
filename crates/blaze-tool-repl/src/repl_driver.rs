//! Shared REPL turn driver over `blaze-repl`, `bstd::fs`, and sibling core `blaze`.
//!
//! Used by both `blaze-repl` (`blaze repl`, `blaze eval`) and `blaze-mcp` (`blaze_eval`):
//! - Stages Rust cells, `src/defs.rs`, `src/state_rt.rs`, `src/main.rs`, and `Cargo.toml` in
//!   an isolated `.blaze/{repl,mcp}-sessions/<id>` directory under `fs.root()`.
//! - Executes incremental JIT turns via the sibling core `blaze` binary (`blaze run --quiet <dir>`).

use blaze_api::DiagnosticSeverity;
use blaze_mcp::parse_blaze_diagnostics;
use blaze_own::cap::{BTreeMap, CompactString, CompactVec, String, Vec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, Heap, LinearGuard, replace_linear, swap_linear};
use blaze_repl::{
    EvalDiagnostic, EvalResponse, EvictReason, MetaCommand, OutputFormat, PipelineEnv, RenderOpts,
    ReplEdition, ReplSession, RestoredSession, Snippet, VarAccess, WorkspaceCatalog,
    is_pipeline_snippet, render_session_main_rs, split_repl_output, split_snippet_units,
};
use bstd::Cx;
use bstd::clock::{Clock, Instant};
use bstd::env::Env;
use bstd::fs::{Dir, FileLock, Fs, FsKind, ReadWrite, Unsynced};
use bstd::host::Host;
use bstd::net::Net;
use bstd::path::Path;
use bstd::rng::Rng;

use crate::Phases;
use crate::guarded::{Guarded, Scratch, guard};

#[derive(Clone, Copy)]
enum Ignore {
    CleanupCell,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::CleanupCell => {
                "mcp-cleanup-cell: best-effort removal of an ephemeral REPL cell file during rollback or reset"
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
    // Keep branded evaluation and teardown in the same allocator scope.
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
        self.session.turn().saturating_add(self.pipeline_turns)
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
        mut restored: RestoredSession,
    ) using alloc: Alloc<'a> {
        self.session.set_edition(restored.edition);
        self.pipeline_turns = restored.turn;
        swap_linear(&mut self.pipeline_env, &mut restored.env);
        restored.free();
    }

    pub fn reset_all(&mut self, cx: &Cx, fs: &Fs) using alloc: Alloc<'a> {
        self.reset_state(cx, fs);
    }

    /// Only an exclusively created session directory belongs to this driver.
    pub fn owns_workspace(&self) -> bool {
        self.dir_initialized
    }

    pub fn cleanup_scratch(&mut self, cx: &Cx, fs: &Fs, raw_alloc: Alloc<'a>) {
        if !self.dir_initialized {
            return;
        }
        if let Err(err) = self.check_workspace(cx, fs) {
            bstd::error::ignored(err, Ignore::CleanupCell);
            return;
        }
        self.clear_generated_cells(cx, fs, raw_alloc);
        let root = fs.root();
        let base = self.session_rel.0.as_str();
        for tail in [".stage.lock", "Cargo.toml", "src/main.rs", "src/defs.rs", "src/state_rt.rs"] {
            let rel = join_rel(base, tail, raw_alloc);
            remove_rel_file(cx, &root, rel.0.as_str());
        }
        let src_dir = join_rel(base, "src", raw_alloc);
        for rel in [src_dir.0.as_str(), base] {
            match Path::new(rel) {
                Ok(path) => {
                    if let Err(err) = root.remove_dir_unsynced(cx, &path, Unsynced::No) {
                        bstd::error::ignored(err, Ignore::CleanupCell);
                    }
                }
                Err(err) => bstd::error::ignored(err, Ignore::CleanupCell),
            }
        }
        self.dir_initialized = false;
    }

    fn clear_generated_cells(&mut self, cx: &Cx, fs: &Fs, alloc: Alloc<'a>) {
        if self.dir_initialized {
            match self.check_workspace(cx, fs) {
                Ok(()) => {
                    let root = fs.root();
                    for cell in self.committed_cells.iter() {
                        remove_cell_file(cx, &root, self.session_rel.0.as_str(), cell.turn, alloc);
                    }
                }
                Err(err) => bstd::error::ignored(err, Ignore::CleanupCell),
            }
        }
        while let Some(cell) = self.committed_cells.pop() {
            cell.drop_with(alloc);
        }
    }

    // A previous run can change the workspace. Check each component without
    // following the leaf before any path-based cleanup or reuse.
    fn check_workspace(&self, cx: &Cx, fs: &Fs) -> Result<(), crate::CliError> {
        let root = fs.root();
        let base = Path::new(self.session_rel.0.as_str())?;
        let src = base.join(&Path::new("src")?);
        let entries = root.entries_confined(cx, &src)?
            .ok_or(crate::CliError::Usage("REPL source directory missing"))?;
        // Previously committed cells can be reused without a write.
        if entries.iter().any(|(name, kind)| name.ends_with(".rs") && kind != bstd::fs::EntryKind::File) {
            return Err(crate::CliError::Usage("expected regular REPL source files"));
        }
        let manifest = root.look(cx, &base.join(&Path::new("Cargo.toml")?))?;
        if !matches!(manifest.look.kind, bstd::fs::EntryKind::File | bstd::fs::EntryKind::Gone) {
            return Err(crate::CliError::Usage("expected a regular REPL manifest"));
        }
        Ok(())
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
        let base = self.session_rel.0.as_str();
        let session_path = Path::new(base)
            .map_err(|e| crate::guarded::format_scratch(alloc, format_args!("invalid REPL directory: {e}")))?;
        if base.starts_with('-') {
            return Err(guard(String::from_str("REPL directory cannot be a command option"), alloc));
        }
        if !self.dir_initialized {
            if let Some(parent) = session_path.parent_str() {
                ensure_dirs(cx, &root, parent)?;
            }
            let src = Path::new("src")
                .map_err(|e| crate::guarded::format_scratch(alloc, format_args!("invalid source path: {e}")))?;
            let session = root.make_dir_unsynced(cx, &session_path, Unsynced::No)
                .map_err(|err| crate::guarded::format_scratch(alloc, format_args!("creating REPL workspace: {err}")))?;
            if let Err(err) = session.make_dir_unsynced(cx, &src, Unsynced::No) {
                if let Err(cleanup) = root.remove_dir_unsynced(cx, &session_path, Unsynced::No) {
                    bstd::error::ignored(cleanup, Ignore::CleanupCell);
                }
                return Err(crate::guarded::format_scratch(alloc, format_args!("creating REPL source directory: {err}")));
            }
            self.dir_initialized = true;
        }
        self.check_workspace(cx, fs)
            .map_err(|err| crate::guarded::format_scratch(alloc, format_args!("checking REPL workspace: {err}")))?;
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
        if code.len() > blaze_repl::MAX_SESSION_FRAME_BYTES {
            return error_eval_response(self.turn(), "REPL input exceeds the session frame limit", "", "", 0);
        }
        if let Err(message) = blaze_repl::validate_session_code(code) {
            return error_eval_response(self.turn(), message, "", "", 0);
        }
        if reset {
            self.reset_state(cx, fs);
        }
        if let Some(ed) = edition {
            self.session.set_edition(ed);
        }

        if is_pipeline_snippet(code, &self.pipeline_env) {
            let Some(next_turn) = self.turn().checked_add(1) else {
                return error_eval_response(self.turn(), "REPL turn counter exhausted", "", "", 0);
            };
            if self.workspace_catalog.is_none() {
                let cat = match crate::repl_command::load_workspace_catalog(cx, &fs.root()) {
                    Ok(cat) => cat,
                    Err(err) => {
                        let msg = crate::guarded::format_scratch(alloc, format_args!("loading REPL workspace: {err}"));
                        return error_eval_response(self.turn(), msg.as_str(), "", "", 0);
                    }
                };
                self.set_workspace_catalog(cat);
            }
            let Some(catalog) = self.workspace_catalog.as_ref() else {
                return error_eval_response(self.turn(), "REPL workspace catalog unavailable", "", "", 0);
            };
            let mut resp = crate::repl_command::eval_pipeline_in_process(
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
                self.pipeline_turns = next_turn - self.session.turn();
            } else {
                // Failed pipelines leave the snapshot and the committed turn unchanged.
                resp.turn = self.turn();
            }
            return resp;
        }

        self.eval_with_runner(
            cx,
            code,
            fs,
            phases,
            rng.next_u64(),
            |session, _phases| {
                let out = crate::host::run_sibling_blaze_capture(
                    host,
                    env,
                    &["run", "--quiet", session],
                    None,
                    heap.shared(),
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
        nonce: u64,
        run: impl FnOnce(&str, &mut Phases) -> Result<(i32, S, S), S>,
    ) -> EvalResponse using alloc: Alloc<'a> {
        let started = phases.now();
        let units = LinearGuard::new(split_snippet_units(code), |units: CompactVec<CompactString>| {
            units.drop_with_alloc_elems(alloc);
        });
        // Bound file creation even for batches of read-only expressions, which
        // can otherwise bypass the stateful turn limit in ReplSession::stage.
        if units.len() > 4096 {
            return error_eval_response(self.turn(), "REPL batch exceeds 4096 units", "", "", 0);
        }
        if units.is_empty() {
            return EvalResponse::ok(
                self.turn(),
                None,
                CompactString::new(),
                CompactString::new(),
                elapsed_ms(phases, started),
            );
        }

        if let [unit] = units.as_slice() {
            let text = unit.as_str();
            if text.starts_with(':') && !text.starts_with("::") {
                return self.eval_meta_command(cx, text, fs, phases, started);
            }
        }
        if u64::try_from(units.len()).map_or(true, |n| self.turn().checked_add(n).is_none()) {
            return error_eval_response(self.turn(), "REPL turn counter exhausted", "", "", 0);
        }

        let session_dir = match self.ensure_workspace(cx, fs) {
            Ok(d) => d,
            Err(msg) => {
                return error_eval_response(
                    self.turn(),
                    msg.0.as_str(),
                    "",
                    "",
                    elapsed_ms(phases, started),
                );
            }
        };

        let stage_path = match Path::new(".stage.lock") {
            Ok(path) => path,
            Err(err) => {
                let msg = crate::guarded::format_scratch(alloc, format_args!("invalid stage lock path: {err}"));
                return error_eval_response(self.turn(), msg.as_str(), "", "", elapsed_ms(phases, started));
            }
        };
        let stage = match session_dir.lock_exclusive(cx, &stage_path) {
            Ok(lock) => lock,
            Err(err) => {
                let msg = crate::guarded::format_scratch(alloc, format_args!("locking REPL workspace: {err}"));
                return error_eval_response(self.turn(), msg.as_str(), "", "", elapsed_ms(phases, started));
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
            if unit.as_str().starts_with(':') && !unit.as_str().starts_with("::") {
                cleanup_written_cells(cx, &session_dir, &written_cells);
                return error_eval_response(
                    self.turn(), "submit REPL commands separately from Rust cells", "", "",
                    elapsed_ms(phases, started),
                );
            }
            let staged = match candidate.stage(unit.as_str(), RenderOpts::default()) {
                Ok(s) => s,
                Err(err) => {
                    let msg = crate::guarded::format_scratch(alloc, format_args!("{err}"));
                    err.free();
                    cleanup_written_cells(cx, &session_dir, &written_cells);
                    return error_eval_response(
                        self.turn(),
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
                // The renderer trims the RHS and puts the closing brace on
                // that same line. A final line comment would consume it.
                let source = rc.cell_rs.as_str();
                let separated = if (is_binding || matches!(&staged.snippet, Snippet::Expr { .. }))
                    && unit.as_str().contains("//")
                {
                    source.rsplit_once(" };\n").map(|(prefix, tail)| {
                        crate::guarded::format_scratch(alloc, format_args!("{prefix}\n }};\n{tail}"))
                    })
                } else {
                    None
                };
                let cell_write = write_file(
                    cx, &stage, cell_rel.0.as_str(),
                    separated.as_ref().map_or(source, |text| text.as_str()),
                );
                if let Err(msg) = cell_write {
                    staged.free();
                    cleanup_written_cells(cx, &session_dir, &written_cells);
                    return error_eval_response(
                        self.turn(),
                        msg.0.as_str(),
                        "",
                        "",
                        elapsed_ms(phases, started),
                    );
                }
                written_cells.push(WrittenCell { path: cell_rel, turn });
                active_turns.push(turn);
                last_cargo_toml = Some(guard(String::from_str(rc.cargo_toml.as_str()), alloc));
                last_defs_rs = Some(guard(String::from_str(rc.defs_rs.as_str()), alloc));
                last_state_rt_rs = Some(guard(String::from_str(rc.state_rt_rs.as_str()), alloc));
            }

            // Cutoffs refer to the original order, before any turn is evicted.
            let cutoff = self.committed_cells.len() + pending.len();
            if let Some(rc) = staged.rendered.as_ref().filter(|_| is_stateful) {
                let turn = rc.turn;
                let bound_var = staged.new_binding.as_ref().map(|b| String::from_str(b.name.as_str()));
                let mut used_vars = Vec::new();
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
                let _previous = stale_before.insert(name.0.as_str(), *cutoff);
            }
            // Prune a shadowed binding only if no retained cell needs its
            // value first (including the RHS of the replacement itself).
            let mut shadowed = BTreeMap::new();
            let mut end = self.committed_cells.len() + pending.len();
            for cell in self.committed_cells.iter().chain(pending.iter()).rev() {
                end -= 1;
                let stale_name = |name: &String| {
                    stale_before.get(name.as_str()).is_some_and(|&cutoff| end < cutoff)
                };
                // All active units run, even if their results won't persist.
                // Defer pruning across multi-unit requests until the next turn.
                let replaced = active_turns.len() == 1
                    && cell.pure_binding
                    && cell.bound_var.as_ref().is_some_and(|name| {
                        shadowed.get(name.as_str()) == Some(&true)
                    });
                let keep = !replaced
                    && !cell.bound_var.as_ref().is_some_and(stale_name)
                    && !cell.used_vars.iter().any(stale_name);
                retained.push(keep);
                if keep {
                    retained_turns.push(cell.turn);
                    if end < self.committed_cells.len() {
                        replay_turns.push(cell.turn);
                    }
                    if let Some(name) = &cell.bound_var {
                        let _previous = shadowed.insert(name.as_str(), cell.pure_binding);
                    }
                    for used in cell.used_vars.iter() {
                        let _previous = shadowed.insert(used.as_str(), false);
                    }
                }
            }
            retained.as_mut_slice().reverse();
            retained_turns.as_mut_slice().reverse();
            replay_turns.as_mut_slice().reverse();
            shadowed.free();
            stale_before.free();
        }

        // A changed layout can also invalidate a cell producing a different,
        // still-live type. Never publish a binding without its replay cell.
        if !stale.is_empty() {
            if let Some(var) = candidate.vars().iter().find(|var| {
                retained_turns.binary_search(&var.defined_turn).is_err()
            }) {
                cleanup_written_cells(cx, &session_dir, &written_cells);
                let msg = crate::guarded::format_scratch(alloc, format_args!(
                    "type change would invalidate binding `{}`; reset the session first",
                    var.name.as_str(),
                ));
                return error_eval_response(
                    self.turn(), msg.as_str(), "", "", elapsed_ms(phases, started),
                );
            }
        }

        // A previous run can remove or rewrite regular files. Republish the generated inputs.
        for (path, source) in [
            ("Cargo.toml", last_cargo_toml.as_ref()),
            ("src/state_rt.rs", last_state_rt_rs.as_ref()),
            ("src/defs.rs", last_defs_rs.as_ref()),
        ] {
            if let Some(text) = source {
                if let Err(msg) = write_file(cx, &stage, path, text.0.as_str()) {
                    cleanup_written_cells(cx, &session_dir, &written_cells);
                    return error_eval_response(
                        self.turn(), msg.0.as_str(), "", "", elapsed_ms(phases, started),
                    );
                }
            }
        }

        let turn_marker = crate::guarded::format_scratch(alloc, format_args!("__BLAZE_TURN_{nonce:x}__"));
        let value_marker = crate::guarded::format_scratch(alloc, format_args!("__BLAZE_VALUE_{nonce:x}__"));
        let end_marker = crate::guarded::format_scratch(alloc, format_args!("__BLAZE_END_{nonce:x}__"));
        let mut main_rs = render_session_main_rs(
            replay_turns.as_slice(),
            active_turns.as_slice(),
            turn_marker.as_str(),
            value_marker.as_str(),
        );
        // An early process::exit(0) must not commit cells that never finished.
        // A Drop implementation can print. Drain state before the value
        // marker so destructor output cannot become part of the result.
        let Some((body, result)) = main_rs.as_str().strip_suffix("}\n")
            .and_then(|text| text.rsplit_once("    match res {\n"))
        else {
            main_rs.free();
            cleanup_written_cells(cx, &session_dir, &written_cells);
            return error_eval_response(
                self.turn(), "unexpected REPL entry point layout", "", "", elapsed_ms(phases, started),
            );
        };
        let body_len = body.len();
        let result = guard(String::from_str(result), alloc);
        main_rs.truncate(body_len);
        main_rs.push_str("    core::mem::drop(state);\n    match res {\n");
        main_rs.push_str(result.as_str());
        main_rs.push_str("    print!(\"");
        main_rs.push_str(end_marker.as_str());
        main_rs.push_str("\");\n}\n");
        let main_write = write_file(cx, &stage, "src/main.rs", main_rs.as_str());
        main_rs.free();
        if let Err(msg) = main_write {
            cleanup_written_cells(cx, &session_dir, &written_cells);
            return error_eval_response(self.turn(), msg.0.as_str(), "", "", elapsed_ms(phases, started));
        }

        if let Err(err) = stage.unlock(cx) {
            cleanup_written_cells(cx, &session_dir, &written_cells);
            let msg = crate::guarded::format_scratch(alloc, format_args!("unlocking REPL workspace: {err}"));
            return error_eval_response(self.turn(), msg.as_str(), "", "", elapsed_ms(phases, started));
        }
        let run_res = run(self.session_rel.0.as_str(), phases);
        let wall_ms = elapsed_ms(phases, started);
        if let Err(err) = self.check_workspace(cx, fs) {
            let msg = crate::guarded::format_scratch(alloc, format_args!("checking REPL workspace after execution: {err}"));
            return error_eval_response(self.turn(), msg.as_str(), "", "", wall_ms);
        }

        let (exit_code, run_stdout, run_stderr) = match run_res {
            Ok(tuple) => tuple,
            Err(msg) => {
                cleanup_written_cells(cx, &session_dir, &written_cells);
                return error_eval_response(
                    self.turn(),
                    msg.as_ref(),
                    "",
                    "",
                    wall_ms,
                );
            }
        };

        if exit_code != 0 {
            cleanup_written_cells(cx, &session_dir, &written_cells);
            let (clean_stdout, _) = split_repl_output(run_stdout.as_ref(), turn_marker.as_str(), value_marker.as_str());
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
                    let s = crate::guarded::format_scratch(alloc, format_args!(
                        "blaze run exited with code {exit_code}; session state rolled back"
                    ));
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

        let Some(framed) = run_stdout.as_ref().strip_suffix(end_marker.as_str())
            .filter(|text| text.contains(turn_marker.as_str()))
        else {
            cleanup_written_cells(cx, &session_dir, &written_cells);
            return error_eval_response(
                self.turn(), "incomplete REPL turn output; session state rolled back",
                run_stdout.as_ref(), run_stderr.as_ref(), wall_ms,
            );
        };

        for written in written_cells.iter() {
            if retained_turns.binary_search(&written.turn).is_err() {
                remove_rel_file(cx, &session_dir, written.path.0.as_str());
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
            split_repl_output(framed, turn_marker.as_str(), value_marker.as_str());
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
        // ReplSession stages meta-commands without advancing the turn counter.
        let staged = match self.session.stage(cmd_text, RenderOpts::default()) {
            Ok(s) => s,
            Err(err) => {
                let msg = crate::guarded::format_scratch(alloc, format_args!("{err}"));
                err.free();
                return error_eval_response(
                    self.turn(),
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
    for (i, &keep) in retained.iter().take(committed.len()).enumerate() {
        if keep {
            committed.as_mut_slice().swap(kept, i);
            kept += 1;
        }
    }
    while committed.len() > kept {
        let Some(rejected) = committed.pop() else { break };
        rejected.drop_with(alloc);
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
    let mut prefix = guard(String::new(), alloc);
    for seg in rel.split('/') {
        if seg.is_empty() {
            continue;
        }
        if !prefix.0.is_empty() {
            prefix.0.push('/');
        }
        prefix.0.push_str(seg);
        let seg_path = Path::new(prefix.0.as_str())
            .map_err(|err| crate::guarded::format_scratch(alloc, format_args!("invalid MCP directory path: {err}")))?;
        match root.make_dir_unsynced(cx, &seg_path, Unsynced::No) {
            Ok(_) => {}
            Err(e) if e.kind == FsKind::Exists => {
                let found = root.look(cx, &seg_path).map_err(|err| {
                    crate::guarded::format_scratch(alloc, format_args!("inspecting REPL directory: {err}"))
                })?;
                if found.look.kind != bstd::fs::EntryKind::Dir {
                    return Err(crate::guarded::format_scratch(
                        alloc, format_args!("expected real directory at `{}`", prefix.0.as_str()),
                    ));
                }
            }
            Err(e) => {
                return Err(crate::guarded::format_scratch(alloc, format_args!("failed to create MCP dir `{}`: {e}", prefix.0.as_str())));
            }
        }
    }
    Ok(())
}

fn write_file<'a>(
    cx: &Cx,
    stage: &FileLock,
    rel: &str,
    content: &str,
) -> Result<(), Guarded<'a, String>> using alloc: Alloc<'a> {
    let path = Path::new(rel)
        .map_err(|err| crate::guarded::format_scratch(alloc, format_args!("invalid REPL session file path: {err}")))?;
    if let Err(error) = stage.publish_unsynced(cx, &path, content.as_bytes()) {
        return Err(crate::guarded::format_scratch(alloc, format_args!("failed writing `{rel}`: {error}")));
    }
    Ok(())
}

fn remove_rel_file(cx: &Cx, dir: &Dir<ReadWrite>, rel: &str) {
    let path = match Path::new(rel) {
        Ok(path) => path,
        Err(e) => {
            bstd::error::ignored(e, Ignore::CleanupCell);
            return;
        }
    };
    match dir.remove_unsynced(cx, &path, Unsynced::No) {
        Ok(()) => {}
        Err(e) if e.kind == FsKind::NotFound => {}
        Err(e) => bstd::error::ignored(e, Ignore::CleanupCell),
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
    remove_rel_file(cx, root, full_rel.0.as_str());
}

fn cleanup_written_cells(
    cx: &Cx,
    session_dir: &Dir<ReadWrite>,
    written: &[WrittenCell<'_>],
) {
    for cell in written {
        remove_rel_file(cx, session_dir, cell.path.0.as_str());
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
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::{BrandedAlloc, LinearGuard, Path, Phases, ReplDriver, Unsynced};

    #[test]
    fn repl_driver_stages_redefinition_rollback_and_reset_cleanly() {
        let io = Io::simulated(SimWorld::new(72, Limits::USUAL));
        let Ok(fs) = io.need_fs() else { panic!("fs") };
        let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("cx") };
        let Ok(clock) = io.need_clock() else { panic!("clock") };
        let mut phases = Phases::new(clock);
        let heap = blaze_own::testing::heap();
        let raw_alloc = heap.alloc();
        BrandedAlloc::scope(raw_alloc, |branded| {
            let mut repl = LinearGuard::new(
                ReplDriver::new(
                    crate::guarded::format_scratch(raw_alloc, format_args!("repl")),
                    raw_alloc,
                ),
                |driver| driver.free(branded),
            );
            let workspace = with alloc = raw_alloc { repl.ensure_workspace(&cx, &fs) };
            let session_dir = match workspace {
                Ok(dir) => dir,
                Err(msg) => panic!("workspace creation failed: {}", msg.0.as_str()),
            };
            assert!(repl.owns_workspace());
            let mut collision = LinearGuard::new(
                ReplDriver::new(
                    crate::guarded::format_scratch(raw_alloc, format_args!("repl")),
                    raw_alloc,
                ),
                |driver| driver.free(branded),
            );
            let rejected = with alloc = raw_alloc { collision.ensure_workspace(&cx, &fs) };
            assert!(rejected.is_err());
            assert!(!collision.owns_workspace());
            collision.cleanup_scratch(&cx, &fs, raw_alloc);

            let turns = [
                ("fn helper() -> u32 { 1 }", false, Some("{ 1 }"), 0),
                ("fn helper() -> u32 { 2 }", false, Some("{ 2 }"), 0),
                ("let x: u32 = 1;", false, Some("{ 2 }"), 1),
                ("let x: u32 = 2;", false, Some("{ 2 }"), 1),
                ("let rejected: u32 = 3;", true, Some("{ 2 }"), 1),
                ("let incomplete: u32 = 4;", true, Some("{ 2 }"), 1),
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
                        7,
                        |_, _| {
                            ran = true;
                            let mut bytes = bstd::mem::Bytes::new_in(cx.frame(), "live REPL definitions");
                            let Ok(defs_path) = Path::new("src/defs.rs") else { panic!("defs") };
                            assert!(session_dir.read_all(&cx, &defs_path, &mut bytes).is_ok(), "read defs.rs");
                            let Ok(defs) = core::str::from_utf8(bytes.as_slice()) else { panic!("utf8") };
                            assert!(expected_defs.is_some_and(|needle| defs.contains(needle)));
                            // A later turn must restore even unchanged definitions.
                            assert!(session_dir.remove_unsynced(&cx, &defs_path, Unsynced::No).is_ok(),
                                "remove generated definitions");
                            let mut main = bstd::mem::Bytes::new_in(cx.frame(), "REPL entry point");
                            let Ok(main_path) = Path::new("src/main.rs") else { panic!("main") };
                            assert!(session_dir.read_all(&cx, &main_path, &mut main).is_ok(), "read main.rs");
                            let Ok(source) = core::str::from_utf8(main.as_slice()) else { panic!("utf8") };
                            let Some((_, after_drop)) = source.split_once("core::mem::drop(state);") else { panic!("drop") };
                            let Some((_, after_value)) = after_drop.split_once("__BLAZE_VALUE_7__") else { panic!("value") };
                            assert!(after_value.contains("__BLAZE_END_7__"));
                            if code.starts_with("let incomplete") {
                                Ok((0, "__BLAZE_TURN_7__", ""))
                            } else {
                                Ok((if reject { 1 } else { 0 }, "__BLAZE_TURN_7____BLAZE_END_7__", ""))
                            }
                        },
                    )
                };
                let ok = response.ok;
                response.free(branded);
                assert_eq!(ok, !reject);
                assert_eq!(repl.committed_cells.len(), expected_cells);
                assert_eq!(ran, expected_defs.is_some());
            }
            assert!(repl.committed_cells.is_empty());
            let Ok(src_path) = Path::new("src") else { panic!("src") };
            let src = session_dir.subdir(&src_path);
            let Ok(entries) = src.own_entries(&cx) else { panic!("list after reset") };
            assert!(entries.iter().all(|(name, _)| !name.starts_with("cell_")));
        });
    }
}
