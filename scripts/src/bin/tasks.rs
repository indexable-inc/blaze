//! tasks: pure-Blaze Kahn DAG task-queue CLI for `agents/tasks.json` (and optional remote
//! Git-attested task coordinator endpoint).
//!
//! Replaces the deleted Python `tools/tasks.py` under Rule 101 (`no-python-dogfood-blaze`) and
//! follows Rule 42 (`scripts-take-typed-input`): one strict typed JSON object in, deterministic
//! structured JSON (default) or human text out.
//!
//!     blaze run -q -p scripts --bin tasks -- '{"command": "check"}'
//!     blaze run -q -p scripts --bin tasks -- '{"command": "ready", "include_staged_deps": false}'
//!     blaze run -q -p scripts --bin tasks -- '{"command": "pop", "max": 4, "owner": "lane-1", "branch": "feat/x"}'
//!     blaze run -q -p scripts --bin tasks -- '{"command": "add", "id": "my-task", "title": "...", "priority": 1, "deps": [], "touches": ["crates/x/"]}'
//!     blaze run -q -p scripts --bin tasks -- '{"command": "stage", "id": "my-task", "branch": "feat/x", "commit": "abc1234567"}'
//!     blaze run -q -p scripts --bin tasks -- '{"command": "done", "id": "my-task", "pr": 3055}'
//!     blaze run -q -p scripts --bin tasks -- '{"command": "status"}'
//!     blaze run -q -p scripts --bin tasks -- converge --resume --sync-tasks --format tab
//!     blaze run -q -p scripts --bin tasks -- selftest
//!
//! Optional remote coordinator mode: pass `"endpoint": "https://tasks.ix.dev"` in the JSON
//! request or set `BLAZE_TASKS_URL` (read once in `main` into `DriverConfig`) to forward the
//! typed JSON command to the live Cloudflare Worker + Durable Object coordinator with a bounded
//! wall-clock deadline.

#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

use std::{
    io::Write as _,
    path::{Path, PathBuf},
    time::Duration,
};

use blaze_mem::{Frame, Tag};
use blaze_own::{Alloc, DropWith, cap, replace_linear};
use blaze_script::{
    Value, exit,
    input::{self, Fields, Input, InputError},
    json::{self, Int, Put as _},
    run_within,
};
use blaze_text::{PutDisplay as _, Writes as _, frame_text_in};

// Use the same manifest resolution, checker, checkpoint and report schema as
// changed. The task-file transaction is local.
#[path = "changed.rs"]
pub mod changed;
use changed::{atomic, converge::{Options, execute}};
#[path = "thirdparty/lock.rs"]
mod lock;

const SCRIPT: &str = "tasks";
const REMOTE_TIMEOUT_SECS: u64 = 20;
const REMOTE_CURL_MAX_TIME_ARG: &str = "15";

const DOC: &str = r#"scripts/src/bin/tasks.rs: pure-Blaze Kahn DAG task-queue CLI for agents/tasks.json.

    blaze run -q -p scripts --bin tasks -- '{"command": "check"}'
    blaze run -q -p scripts --bin tasks -- '{"command": "ready", "include_staged_deps": false}'
    blaze run -q -p scripts --bin tasks -- '{"command": "pop", "max": 4, "owner": "lane-1", "branch": "feat/x"}'
    blaze run -q -p scripts --bin tasks -- '{"command": "add", "id": "x", "title": "...", "priority": 1, "deps": [], "touches": []}'
    blaze run -q -p scripts --bin tasks -- '{"command": "stage", "id": "x", "branch": "feat/x", "commit": "abc1234"}'
    blaze run -q -p scripts --bin tasks -- '{"command": "done", "id": "x", "pr": 3055}'
    blaze run -q -p scripts --bin tasks -- '{"command": "status"}'
    blaze run -q -p scripts --bin tasks -- '{"command":"converge","plan_only":true,"format":"tab"}'
    tasks converge [--resume] [--plan-only] [--root DIR] [--queue PATH] [--checkpoint PATH]
                   [--format json|tab|text] [--tab-out PATH] [--max-parallel N] [--layer N]
                   [--blaze-bin PATH] [--sync-tasks] [--file PATH]
    blaze run -q -p scripts --bin tasks -- selftest

Converge runs locally. JSON accepts root, queue, checkpoint, format, tab_out, max_parallel,
max_layer (inclusive), blaze_bin, resume, plan_only, sync_tasks and file. A halted run exits
with code 1 after publishing the queue. Sync updates an existing task file only. It reserves
converge-l<layer>-... IDs, retires obsolete pending tasks in checked layers and leaves active
workers alone. A failure that returns after completion gets a new generation (-g2, -g3, ...).

The input is one strict JSON object (unknown fields refused, Rule 42):

    command              check | ready | pop | add | stage | done | status | converge
    root                 checkout root (default ".")
    file                 explicit path to tasks.json (default "<root>/agents/tasks.json")
    endpoint             optional remote coordinator URL (e.g. "https://tasks.ix.dev";
                         overrides BLAZE_TASKS_URL env var read once in main)
    format               "json" (default) | "text" | "tab" (converge only)
    include_staged_deps  bool (ready, pop; default false)
    max                  non-negative integer or null (pop)
    id                   unique kebab-case task id (add, stage, done)
    title                non-empty task title (add)
    status               pending | in_progress | staged | done | blocked (add; default pending)
    priority             non-negative integer (add; default 1)
    deps                 list of dependency task ids (add; default [])
    touches              list of path prefixes touched (add; default [])
    owner                optional owner agent/lane id (pop, add)
    branch               branch name (required for stage; optional for pop, add)
    commit               commit SHA (required for stage; optional for add, done)
    pr                   optional non-negative PR number (add, done)
    notes                optional notes string (add, stage, done)
"#;

/// Output presentation format (LLM-first JSON default; optional human text view).
#[derive(Clone, Copy, PartialEq, Eq)]
enum OutputFormat {
    Json,
    Text,
}

/// Pure `#![blaze::sans_io]` Kahn DAG engine, schema validator, file-conflict planner,
/// canonical JSON serializer, and `blaze_text` formatter.
///
/// Uses capability containers backed by the caller's frame, zero `core::fmt`,
/// zero `as` casts, zero `unsafe`, and zero OS IO.
mod dag {
    #![blaze::sans_io]

    use blaze_own::{
        Alloc, DropWith, LinearGuard, replace_linear, take_option,
        cap::{BTreeSet, FlatMap, FlatSet, String, Vec},
    };
    use blaze_script::{
        Map, Value,
        json::{self, Int, Put as _},
    };
    use blaze_text::{Put as TextPut, PutDisplay as _, Show, Writes as _, frame_text_in};

    use super::OutputFormat;
    use super::changed::converge::norm_path_slice;
    pub(super) use super::changed::converge::paths_conflict;

    pub(super) const VALID_STATUS_NAMES: [&str; 5] = [
        "pending",
        "in_progress",
        "staged",
        "done",
        "blocked",
    ];

    const STATUS_ORDER: [Status; 5] = [
        Status::InProgress,
        Status::Staged,
        Status::Pending,
        Status::Blocked,
        Status::Done,
    ];

    const ALL_STATUSES: [Status; 5] = [
        Status::Pending,
        Status::InProgress,
        Status::Staged,
        Status::Done,
        Status::Blocked,
    ];

    const REQUIRED_FIELDS: [&str; 6] = [
        "id",
        "title",
        "status",
        "priority",
        "deps",
        "touches",
    ];

    const ALLOWED_FIELDS: [&str; 11] = [
        "id",
        "title",
        "status",
        "priority",
        "deps",
        "touches",
        "owner",
        "branch",
        "commit",
        "pr",
        "notes",
    ];

    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(super) enum Status {
        Pending,
        InProgress,
        Staged,
        Done,
        Blocked,
    }

    impl Status {
        pub(super) const fn as_str(self) -> &'static str {
            match self {
                Status::Pending => "pending",
                Status::InProgress => "in_progress",
                Status::Staged => "staged",
                Status::Done => "done",
                Status::Blocked => "blocked",
            }
        }

        pub(super) const fn upper_str(self) -> &'static str {
            match self {
                Status::Pending => "PENDING",
                Status::InProgress => "IN_PROGRESS",
                Status::Staged => "STAGED",
                Status::Done => "DONE",
                Status::Blocked => "BLOCKED",
            }
        }

        pub(super) fn parse(raw: &str) -> Option<Status> {
            match raw {
                "pending" => Some(Status::Pending),
                "in_progress" => Some(Status::InProgress),
                "staged" => Some(Status::Staged),
                "done" => Some(Status::Done),
                "blocked" => Some(Status::Blocked),
                _ => None,
            }
        }
    }

    /// Typed refusal naming the exact schema or DAG invariant violated.
    pub(super) struct DagError {
        pub(super) message: String,
    }

    impl DagError {
        pub(super) fn of(message: String) -> Self {
            Self { message }
        }
    }

    impl Show for DagError {
        fn show<P: TextPut + ?Sized>(&self, out: &mut P) {
            out.str(self.message.as_str());
        }
    }

    /// One task node in `agents/tasks.json`. Zero stored allocators.
    pub(super) struct Task {
        pub(super) id: String,
        pub(super) title: String,
        pub(super) status: Status,
        pub(super) priority: u64,
        pub(super) deps: Vec<String>,
        pub(super) touches: Vec<String>,
        pub(super) owner: Option<String>,
        pub(super) branch: Option<String>,
        pub(super) commit: Option<String>,
        pub(super) pr: Option<u64>,
        pub(super) notes: Option<String>,
    }

    impl<'a> DropWith<Alloc<'a>> for Task {
        #[blaze::consumes]
        fn drop_with(self, alloc: Alloc<'a>) {
            self.id.drop_with(alloc);
            self.title.drop_with(alloc);
            self.deps.drop_with_alloc_elems(alloc);
            self.touches.drop_with_alloc_elems(alloc);
            self.owner.drop_with(alloc);
            self.branch.drop_with(alloc);
            self.commit.drop_with(alloc);
            self.notes.drop_with(alloc);
        }
    }

    impl Task {
        pub(super) fn clone_in(&self) -> Task using alloc: Alloc<'_> {
            let mut deps = Vec::new();
            for dep in self.deps.iter() {
                deps.push(String::from_str(dep.as_str()));
            }
            let mut touches = Vec::new();
            for path in self.touches.iter() {
                touches.push(String::from_str(path.as_str()));
            }
            Task {
                id: String::from_str(self.id.as_str()),
                title: String::from_str(self.title.as_str()),
                status: self.status,
                priority: self.priority,
                deps,
                touches,
                owner: self.owner.as_ref().map(|s| String::from_str(s.as_str())),
                branch: self.branch.as_ref().map(|s| String::from_str(s.as_str())),
                commit: self.commit.as_ref().map(|s| String::from_str(s.as_str())),
                pr: self.pr,
                notes: self.notes.as_ref().map(|s| String::from_str(s.as_str())),
            }
        }
    }

    /// Parsed and validated representation of `agents/tasks.json`.
    pub(super) struct TaskFile {
        pub(super) version: u64,
        pub(super) tasks: Vec<Task>,
    }

    impl<'a> DropWith<Alloc<'a>> for TaskFile {
        #[blaze::consumes]
        fn drop_with(self, alloc: Alloc<'a>) {
            self.tasks.drop_with_alloc_elems(alloc);
        }
    }

    /// Ready task deferred because its `touches` overlap an active or already-chosen task.
    pub(super) struct DeferredTask {
        pub(super) task: Task,
        pub(super) conflicts_with: Vec<String>,
    }

    /// Computed ready set, maximal mutually file-disjoint parallel wave, and conflicts.
    pub(super) struct ReadyReport {
        pub(super) include_staged_deps: bool,
        pub(super) ready: Vec<Task>,
        pub(super) parallel_wave: Vec<Task>,
        pub(super) deferred_by_conflict: Vec<DeferredTask>,
    }

    impl<'a> DropWith<Alloc<'a>> for ReadyReport {
        #[blaze::consumes]
        fn drop_with(self, alloc: Alloc<'a>) {
            self.ready.drop_with_alloc_elems(alloc);
            self.parallel_wave.drop_with_alloc_elems(alloc);
            self.deferred_by_conflict.drop_with_fn(alloc, |entry| {
                entry.task.drop_with(alloc);
                entry.conflicts_with.drop_with_alloc_elems(alloc);
            });
        }
    }

    /// Result of executing one pure DAG command: optional canonical file bytes to persist
    /// atomically plus the rendered stdout payload.
    pub(super) struct CommandOutput {
        pub(super) updated_file: Option<String>,
        pub(super) stdout: String,
    }

    /// Non-empty kebab-case task ID: `^[a-z0-9][a-z0-9-]*$`.
    fn is_valid_id(id: &str) -> bool {
        let bytes = id.as_bytes();
        let Some(&first) = bytes.first() else {
            return false;
        };
        if !(first.is_ascii_lowercase() || first.is_ascii_digit()) {
            return false;
        }
        bytes
            .iter()
            .all(|&b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
    }

    /// Returns `true` if two tasks have any overlapping `touches` entry.
    fn tasks_conflict(a: &Task, b: &Task) -> bool {
        for pa in a.touches.iter() {
            if norm_path_slice(pa.as_str()) == "*" {
                return true;
            }
        }
        for pb in b.touches.iter() {
            if norm_path_slice(pb.as_str()) == "*" {
                return true;
            }
        }
        for pa in a.touches.iter() {
            for pb in b.touches.iter() {
                if paths_conflict(pa.as_str(), pb.as_str()) {
                    return true;
                }
            }
        }
        false
    }

    fn err_text(
        write: impl for<'o, 's, 'a> FnOnce(
            &'o mut blaze_text::put::TextSink<'s, 'a>,
        ) -> &'o mut blaze_text::put::TextSink<'s, 'a>,
    ) -> DagError using alloc: Alloc<'_> {
        DagError::of(frame_text_in(write))
    }

    /// Strictly parses and validates a JSON document into a [`TaskFile`].
    pub(super) fn parse_task_file(
        raw_json: &str,
        file_label: &str,
    ) -> Result<TaskFile, DagError> using alloc: Alloc<'_> {
        let root = json::parse(raw_json).map_err(|err| {
            err_text(|out| {
                out.str("invalid JSON in ")
                    .str(file_label)
                    .str(": ")
                    .put_display(&err)
            })
        })?;
        parse_task_value(&root)
    }

    fn parse_task_value(root: &Value) -> Result<TaskFile, DagError> using alloc: Alloc<'_> {
        let Value::Map(top) = root else {
            return Err(err_text(|out| {
                out.str("top-level JSON value must be an object")
            }));
        };

        let mut unknown_top = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
        for (key, _) in top.iter() {
            if key != "version" && key != "tasks" {
                unknown_top.push(String::from_str(key));
            }
        }
        if !unknown_top.is_empty() {
            sort_by(unknown_top.as_mut_slice(), |a, b| a.as_str() < b.as_str());
            return Err(err_text(|out| {
                out.str("unknown top-level field(s): ");
                join_strings(out, unknown_top.as_slice(), ", ");
                out
            }));
        }

        let version = match top.get("version").and_then(Value::as_u64) {
            Some(1) => 1u64,
            None | Some(_) => {
                return Err(err_text(|out| {
                    out.str("unsupported or missing version (expected 1)")
                }));
            }
        };

        let Some(Value::List(raw_tasks)) = top.get("tasks") else {
            return Err(err_text(|out| out.str("'tasks' must be a list")));
        };

        let mut file = LinearGuard::new(TaskFile { version, tasks: Vec::new() }, |file| file.drop_with(alloc));
        for (idx, raw_task) in raw_tasks.iter().enumerate() {
            file.tasks.push(parse_one_task(raw_task, idx)?);
        }
        // Validation already indexes and rejects duplicate IDs.
        validate_dag(&file)?.drop_with_alloc_elems(alloc);
        Ok(LinearGuard::dismiss(file))
    }

    fn parse_one_task(
        raw: &Value,
        idx: usize,
    ) -> Result<Task, DagError> using alloc: Alloc<'_> {
        let Value::Map(obj) = raw else {
            return Err(err_text(|out| {
                out.str("tasks[").int(idx).str("] must be an object")
            }));
        };

        let tid_hint = LinearGuard::new(if let Some(Value::Text(s)) = obj.get("id") {
            String::from_str(s.as_str())
        } else {
            frame_text_in(|out| out.str("index ").int(idx))
        }, |s| s.drop_with(alloc));

        let mut unknown = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
        for (key, _) in obj.iter() {
            if !ALLOWED_FIELDS.contains(&key) {
                unknown.push(String::from_str(key));
            }
        }
        if !unknown.is_empty() {
            sort_by(unknown.as_mut_slice(), |a, b| a.as_str() < b.as_str());
            return Err(err_text(|out| {
                out.str("task '")
                    .str(tid_hint.as_str())
                    .str("' has unknown field(s): ");
                join_strings(out, unknown.as_slice(), ", ");
                out
            }));
        }

        let mut missing = LinearGuard::new(Vec::<&str>::new(), |v| v.drop_with(alloc));
        for &req in REQUIRED_FIELDS.iter() {
            if !obj.contains_key(req) {
                missing.push(req);
            }
        }
        if !missing.is_empty() {
            return Err(err_text(|out| {
                out.str("task '")
                    .str(tid_hint.as_str())
                    .str("' is missing required field(s): ");
                for (i, &field) in missing.iter().enumerate() {
                    if i > 0 {
                        out.str(", ");
                    }
                    out.str(field);
                }
                out
            }));
        }

        let id = match obj.get("id").and_then(Value::as_str) {
            Some(s) if is_valid_id(s) => s,
            None | Some(_) => {
                return Err(err_text(|out| {
                    out.str("tasks[")
                        .int(idx)
                        .str("].id must be non-empty kebab-case")
                }));
            }
        };

        let title = match obj.get("title").and_then(Value::as_str) {
            Some(s) if !s.trim().is_empty() => s,
            None | Some(_) => {
                return Err(err_text(|out| {
                    out.str("task '")
                        .str(id)
                        .str("': 'title' must be a non-empty string")
                }));
            }
        };

        let status = match obj.get("status").and_then(Value::as_str) {
            Some(s) => match Status::parse(s) {
                Some(st) => st,
                None => {
                    return Err(err_text(|out| {
                        out.str("task '")
                            .str(id)
                            .str("': invalid status '")
                            .str(s)
                            .str("' (expected one of pending, in_progress, staged, done, blocked)")
                    }));
                }
            },
            None => {
                return Err(err_text(|out| {
                    out.str("task '")
                        .str(id)
                        .str("': 'status' must be a valid status string")
                }));
            }
        };

        let priority = match obj.get("priority").and_then(Value::as_u64) {
            Some(p) => p,
            None => {
                return Err(err_text(|out| {
                    out.str("task '")
                        .str(id)
                        .str("': 'priority' must be a non-negative integer")
                }));
            }
        };

        let pr = match obj.get("pr") {
            None | Some(Value::Null) => None,
            Some(Value::Int(n)) => match n.as_u64() {
                Some(v) => Some(v),
                None => {
                    return Err(err_text(|out| {
                        out.str("task '")
                            .str(id)
                            .str("': 'pr' must be a non-negative integer")
                    }));
                }
            },
            Some(
                Value::Bool(_)
                | Value::Float(_)
                | Value::Text(_)
                | Value::Bytes(_)
                | Value::List(_)
                | Value::Map(_)
            ) => {
                return Err(err_text(|out| {
                    out.str("task '")
                        .str(id)
                        .str("': 'pr' must be a non-negative integer")
                }));
            }
        };

        let deps = parse_deps_list(obj.get("deps"), id)?;
        let mut task = LinearGuard::new(Task {
            id: String::from_str(id),
            title: String::from_str(title),
            status,
            priority,
            deps,
            touches: Vec::new(),
            owner: None,
            branch: None,
            commit: None,
            pr,
            notes: None,
        }, |task| task.drop_with(alloc));
        let touches = parse_touches_list(obj.get("touches"), id)?;
        replace_linear(&mut task.touches, touches).drop_with_alloc_elems(alloc);
        replace_linear(&mut task.owner, parse_opt_str(obj.get("owner"), id, "owner", false)?).drop_with(alloc);
        replace_linear(&mut task.branch, parse_opt_str(obj.get("branch"), id, "branch", false)?).drop_with(alloc);
        replace_linear(&mut task.commit, parse_opt_str(obj.get("commit"), id, "commit", false)?).drop_with(alloc);
        replace_linear(&mut task.notes, parse_opt_str(obj.get("notes"), id, "notes", true)?).drop_with(alloc);
        Ok(LinearGuard::dismiss(task))
    }

    fn parse_deps_list(
        val: Option<&Value>,
        tid: &str,
    ) -> Result<Vec<String>, DagError> using alloc: Alloc<'_> {
        let Some(Value::List(items)) = val else {
            return Err(err_text(|out| {
                out.str("task '")
                    .str(tid)
                    .str("': 'deps' must be a list of non-empty strings")
            }));
        };
        let mut out = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
        for item in items.iter() {
            let Value::Text(s) = item else {
                return Err(err_text(|out| {
                    out.str("task '")
                        .str(tid)
                        .str("': 'deps' must be a list of non-empty strings")
                }));
            };
            if s.as_str().is_empty() {
                return Err(err_text(|out| {
                    out.str("task '")
                        .str(tid)
                        .str("': 'deps' must be a list of non-empty strings")
                }));
            }
            out.push(String::from_str(s.as_str()));
        }
        Ok(LinearGuard::dismiss(out))
    }

    fn parse_touches_list(
        val: Option<&Value>,
        tid: &str,
    ) -> Result<Vec<String>, DagError> using alloc: Alloc<'_> {
        let Some(Value::List(items)) = val else {
            return Err(err_text(|out| {
                out.str("task '")
                    .str(tid)
                    .str("': 'touches' must be a list of non-empty path strings")
            }));
        };
        let mut out = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
        for item in items.iter() {
            let Value::Text(s) = item else {
                return Err(err_text(|out| {
                    out.str("task '")
                        .str(tid)
                        .str("': 'touches' must be a list of non-empty path strings")
                }));
            };
            out.push(String::from_str(s.as_str()));
        }
        Ok(LinearGuard::dismiss(out))
    }

    fn parse_opt_str(
        val: Option<&Value>,
        tid: &str,
        field: &str,
        allow_empty: bool,
    ) -> Result<Option<String>, DagError> using alloc: Alloc<'_> {
        match val {
            None | Some(Value::Null) => Ok(None),
            Some(Value::Text(s)) => {
                if !allow_empty && s.as_str().trim().is_empty() {
                    return Err(err_text(|out| {
                        out.str("task '")
                            .str(tid)
                            .str("': '")
                            .str(field)
                            .str("' must not be empty")
                    }));
                }
                Ok(Some(String::from_str(s.as_str())))
            }
            Some(
                Value::Bool(_)
                | Value::Int(_)
                | Value::Float(_)
                | Value::Bytes(_)
                | Value::List(_)
                | Value::Map(_)
            ) => Err(err_text(|out| {
                out.str("task '")
                    .str(tid)
                    .str("': '")
                    .str(field)
                    .str("' must be a string")
            })),
        }
    }

    /// Validates unique IDs, non-dangling deps, and Kahn topological acyclicity.
    /// Returns the deterministic lexicographical topological order of task IDs on success,
    /// or a [`DagError`] naming the exact cycle or dangling dependency.
    pub(super) fn validate_dag(
        file: &TaskFile,
    ) -> Result<Vec<String>, DagError> using alloc: Alloc<'_> {
        if file.version != 1 {
            return Err(err_text(|out| {
                out.str("unsupported version ")
                    .int(file.version)
                    .str(" (expected 1)")
            }));
        }

        let n = file.tasks.len();
        let mut id_to_idx = LinearGuard::new(FlatMap::<&str, usize>::new(), |v| v.drop_with(alloc));

        for (idx, task) in file.tasks.iter().enumerate() {
            if !is_valid_id(task.id.as_str()) {
                return Err(err_text(|out| {
                    out.str("task id must be non-empty kebab-case, got '")
                        .str(task.id.as_str())
                        .byte(b'\'')
                }));
            }
            if task.title.as_str().trim().is_empty() {
                return Err(err_text(|out| {
                    out.str("task '")
                        .str(task.id.as_str())
                        .str("': 'title' must be a non-empty string")
                }));
            }
            // Both parsed and newly submitted tasks must still be readable after canonicalization.
            for path in task.touches.iter() {
                if norm_path_slice(path.as_str()).is_empty() {
                    return Err(err_text(|out| {
                        out.str("task '")
                            .str(task.id.as_str())
                            .str("': 'touches' must not contain empty paths")
                    }));
                }
            }
            for (field, value) in [("owner", &task.owner), ("branch", &task.branch), ("commit", &task.commit)] {
                if value.as_ref().is_some_and(|s| !s.is_empty() && s.as_str().trim().is_empty()) {
                    return Err(err_text(|out| {
                        out.str("task '").str(task.id.as_str()).str("': '").str(field).str("' must not be blank")
                    }));
                }
            }
            if id_to_idx.contains_key(task.id.as_str()) {
                return Err(err_text(|out| {
                    out.str("duplicate task id: '").str(task.id.as_str()).byte(b'\'')
                }));
            }
            id_to_idx.insert(task.id.as_str(), idx);
        }

        let mut in_degree = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(alloc));
        let mut dependents = LinearGuard::new(Vec::<Vec<usize>>::new(), |v| v.drop_with_alloc_elems(alloc));
        for _ in 0..n {
            dependents.push(Vec::new());
        }

        for (idx, task) in file.tasks.iter().enumerate() {
            let mut seen_deps = LinearGuard::new(FlatSet::<&str>::new(), |v| v.drop_with(alloc));
            for dep in task.deps.iter() {
                if !seen_deps.insert(dep.as_str()) {
                    return Err(err_text(|out| {
                        out.str("task '")
                            .str(task.id.as_str())
                            .str("': 'deps' contains duplicate entries")
                    }));
                }
                if dep.as_str() == task.id.as_str() {
                    return Err(err_text(|out| {
                        out.str("cycle detected (self-dependency): ")
                            .str(task.id.as_str())
                            .str(" -> ")
                            .str(task.id.as_str())
                    }));
                }
                let Some(&dep_i) = id_to_idx.get(dep.as_str()) else {
                    return Err(err_text(|out| {
                        out.str("task '")
                            .str(task.id.as_str())
                            .str("' has dangling dependency '")
                            .str(dep.as_str())
                            .byte(b'\'')
                    }));
                };
                let incoming = dependents.as_mut_slice().get_mut(dep_i).ok_or_else(|| {
                    err_text(|out| out.str("missing dependency bucket for ").str(dep.as_str()))
                })?;
                incoming.push(idx);
            }
            in_degree.push(task.deps.len());
        }

        // Kahn topological sort with deterministic lexicographical tie-breaking by task id.
        let mut ready = LinearGuard::new(BTreeSet::<(&str, usize)>::new(), |v| v.drop_with(alloc));
        for (idx, task) in file.tasks.iter().enumerate() {
            if task.deps.is_empty() {
                ready.insert((task.id.as_str(), idx));
            }
        }

        let mut topo = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
        while let Some((id, node)) = ready.pop_first() {
            topo.push(String::from_str(id));
            let incoming = dependents.as_slice().get(node).ok_or_else(|| {
                err_text(|out| out.str("missing dependency bucket for ").str(id))
            })?;
            for &nxt in incoming.iter() {
                let task = file.tasks.as_slice().get(nxt).ok_or_else(|| {
                    err_text(|out| out.str("missing dependent of ").str(id))
                })?;
                let name = task.id.as_str();
                let degree = in_degree.as_mut_slice().get_mut(nxt).ok_or_else(|| {
                    err_text(|out| out.str("missing dependency count for ").str(name))
                })?;
                *degree = degree.checked_sub(1).ok_or_else(|| {
                    err_text(|out| out.str("inconsistent dependency count for ").str(name))
                })?;
                if *degree == 0 {
                    ready.insert((name, nxt));
                }
            }
        }

        if topo.len() != n {
            let cycle = LinearGuard::new(find_cycle(file, in_degree.as_slice(), &id_to_idx)?, |ids| {
                ids.drop_with_alloc_elems(alloc);
            });
            return Err(err_text(|out| {
                out.str("cycle detected in task DAG: ");
                join_strings(out, cycle.as_slice(), " -> ");
                out
            }));
        }

        Ok(LinearGuard::dismiss(topo))
    }

    /// Every remaining node has at least one remaining dependency. Following the
    /// lexicographically first one must revisit a node, so no backtracking is needed.
    fn find_cycle(
        file: &TaskFile,
        in_degree: &[usize],
        id_to_idx: &FlatMap<&str, usize>,
    ) -> Result<Vec<String>, DagError> using alloc: Alloc<'_> {
        let mut current = file.tasks.iter().zip(in_degree.iter()).enumerate()
            .filter_map(|(idx, (task, &degree))| (degree > 0).then_some((task.id.as_str(), idx)))
            .min()
            .ok_or_else(|| err_text(|out| out.str("incomplete DAG traversal without remaining nodes")))?;
        let mut positions = LinearGuard::new(Vec::<Option<usize>>::new(), |v| v.drop_with(alloc));
        for _ in in_degree {
            positions.push(None);
        }
        let mut path = LinearGuard::new(Vec::<&str>::new(), |v| v.drop_with(alloc));
        loop {
            let (id, idx) = current;
            let position = positions.as_mut_slice().get_mut(idx).ok_or_else(|| {
                err_text(|out| out.str("missing cycle position for ").str(id))
            })?;
            if let Some(cut) = *position {
                let mut cycle = Vec::new();
                for &name in path.iter().skip(cut) {
                    cycle.push(String::from_str(name));
                }
                cycle.push(String::from_str(id));
                return Ok(cycle);
            }
            *position = Some(path.len());
            path.push(id);
            let task = file.tasks.as_slice().get(idx).ok_or_else(|| {
                err_text(|out| out.str("missing dependencies for ").str(id))
            })?;
            let mut next: Option<(&str, usize)> = None;
            for dependency in task.deps.iter() {
                let name = dependency.as_str();
                let &dep = id_to_idx.get(name).ok_or_else(|| {
                    err_text(|out| out.str("missing dependency index for ").str(name))
                })?;
                let degree = in_degree.get(dep).ok_or_else(|| {
                    err_text(|out| out.str("missing dependency count for ").str(name))
                })?;
                if *degree > 0 && next.map_or(true, |(best, _)| name < best) {
                    next = Some((name, dep));
                }
            }
            current = next.ok_or_else(|| {
                err_text(|out| out.str("no remaining dependency for ").str(id))
            })?;
        }
    }

    /// Sorts tasks by `id`, sorts/dedups `deps` and normalized `touches`, and strips empty optional strings.
    pub(super) fn canonicalize(file: &mut TaskFile) using alloc: Alloc<'_> {
        canonicalize_matching(file, |_| true);
    }

    pub(super) fn canonicalize_matching(
        file: &mut TaskFile,
        include: impl Fn(Status) -> bool,
    ) using alloc: Alloc<'_> {
        file.version = 1;
        for task in file.tasks.as_mut_slice().iter_mut() {
            if !include(task.status) { continue; }
            sort_by(task.deps.as_mut_slice(), |a, b| a.as_str() < b.as_str());
            task.deps.dedup_with(|duplicate| duplicate.drop_with(alloc));

            for path in task.touches.as_mut_slice() {
                let normalized = norm_path_slice(path.as_str());
                if normalized != path.as_str() {
                    let replacement = String::from_str(normalized);
                    replace_linear(path, replacement).drop_with(alloc);
                }
            }
            sort_by(task.touches.as_mut_slice(), |a, b| a.as_str() < b.as_str());
            task.touches.dedup_with(|duplicate| duplicate.drop_with(alloc));

            for field in [&mut task.owner, &mut task.branch, &mut task.commit, &mut task.notes] {
                if field.as_ref().is_some_and(|s| s.is_empty()) {
                    take_option(field).drop_with(alloc);
                }
            }
        }
        sort_by(file.tasks.as_mut_slice(), |a, b| a.id.as_str() < b.id.as_str());
    }

    /// Computes ready tasks, maximal mutually file-disjoint parallel wave, and conflicts.
    pub(super) fn compute_ready(
        tasks: &[Task],
        include_staged_deps: bool,
    ) -> ReadyReport using alloc: Alloc<'_> {
        let mut status_by_id: FlatMap<&str, Status> = FlatMap::new();
        for task in tasks {
            status_by_id.insert(task.id.as_str(), task.status);
        }

        let mut in_progress: Vec<Task> = Vec::new();
        let mut ready: Vec<Task> = Vec::new();

        for task in tasks {
            if task.status == Status::InProgress {
                in_progress.push(task.clone_in());
            } else if task.status == Status::Pending {
                let all_satisfied = task.deps.iter().all(|dep| {
                    match status_by_id.get(dep.as_str()) {
                        Some(Status::Done) => true,
                        Some(Status::Staged) => include_staged_deps,
                        None | Some(Status::Pending | Status::Blocked | Status::InProgress) => false,
                    }
                });
                if all_satisfied {
                    ready.push(task.clone_in());
                }
            }
        }

        sort_tasks_by_priority_id(in_progress.as_mut_slice());
        sort_tasks_by_priority_id(ready.as_mut_slice());

        let mut parallel_wave: Vec<Task> = Vec::new();
        let mut deferred_by_conflict: Vec<DeferredTask> = Vec::new();

        for cand in ready.iter() {
            let mut conflicts: Vec<String> = Vec::new();
            for active in in_progress.iter() {
                if tasks_conflict(cand, active) {
                    conflicts.push(String::from_str(active.id.as_str()));
                }
            }
            for chosen in parallel_wave.iter() {
                if tasks_conflict(cand, chosen) {
                    conflicts.push(String::from_str(chosen.id.as_str()));
                }
            }
            if conflicts.is_empty() {
                parallel_wave.push(cand.clone_in());
            } else {
                deferred_by_conflict.push(DeferredTask { task: cand.clone_in(), conflicts_with: conflicts });
            }
        }

        in_progress.drop_with_alloc_elems(alloc);
        status_by_id.drop_with(alloc);
        ReadyReport {
            include_staged_deps,
            ready,
            parallel_wave,
            deferred_by_conflict,
        }
    }

    // Heap sort keeps every linear value in the slice, including during comparisons.
    pub(super) fn sort_by<#[blaze::linear] T>(slice: &mut [T], less: impl Fn(&T, &T) -> bool) {
        let sift = |items: &mut [T], mut root: usize, end: usize| {
            while root < end / 2 {
                let mut child = root * 2 + 1;
                if child + 1 < end && items.get(child).zip(items.get(child + 1))
                    .is_some_and(|(left, right)| less(left, right))
                {
                    child += 1;
                }
                if !items.get(root).zip(items.get(child)).is_some_and(|(a, b)| less(a, b)) {
                    break;
                }
                items.swap(root, child);
                root = child;
            }
        };
        let len = slice.len();
        for root in (0..len / 2).rev() {
            sift(slice, root, len);
        }
        for end in (1..len).rev() {
            slice.swap(0, end);
            sift(slice, 0, end);
        }
    }

    fn sort_tasks_by_priority_id(slice: &mut [Task]) {
        sort_by(slice, |a, b| {
            (a.priority, a.id.as_str()) < (b.priority, b.id.as_str())
        });
    }

    /// Serializes a task into a canonical [`Value`] with exact field order matching `agents/tasks.json`.
    fn task_to_value(task: &Task) -> Value {
        let mut obj = json::map();
        obj.put("id", json::text(task.id.as_str()));
        obj.put("title", json::text(task.title.as_str()));
        obj.put("status", json::text(task.status.as_str()));
        obj.put("priority", Value::Int(Int::from_u64(task.priority)));
        obj.put(
            "deps",
            json::list(task.deps.iter().map(|s| json::text(s.as_str()))),
        );
        obj.put(
            "touches",
            json::list(task.touches.iter().map(|s| json::text(s.as_str()))),
        );
        if let Some(owner) = task.owner.as_deref().filter(|s| !s.is_empty()) {
            obj.put("owner", json::text(owner));
        }
        if let Some(branch) = task.branch.as_deref().filter(|s| !s.is_empty()) {
            obj.put("branch", json::text(branch));
        }
        if let Some(commit) = task.commit.as_deref().filter(|s| !s.is_empty()) {
            obj.put("commit", json::text(commit));
        }
        if let Some(pr) = task.pr {
            obj.put("pr", Value::Int(Int::from_u64(pr)));
        }
        if let Some(notes) = task.notes.as_deref().filter(|s| !s.is_empty()) {
            obj.put("notes", json::text(notes));
        }
        Value::Map(obj)
    }

    /// Serializes a canonicalized [`TaskFile`] into exact 2-space pretty JSON with trailing `\n`.
    pub(super) fn task_file_to_json(file: &TaskFile) -> String using alloc: Alloc<'_> {
        let mut root = json::map();
        root.put("version", Value::Int(Int::from_u64(file.version)));
        root.put(
            "tasks",
            json::list(file.tasks.iter().map(task_to_value)),
        );
        let rendered = json::to_string_pretty(&Value::Map(root));
        frame_text_in(|out| out.str(rendered.as_str()).byte(b'\n'))
    }

    fn pretty_json_line(value: &Value) -> String using alloc: Alloc<'_> {
        let rendered = json::to_string_pretty(value);
        frame_text_in(|out| out.str(rendered.as_str()).byte(b'\n'))
    }

    fn usize_to_u64(n: usize) -> u64 {
        u64::try_from(n).unwrap_or(u64::MAX)
    }

    fn deferred_to_value(item: &DeferredTask) -> Value {
        let mut obj = json::map();
        obj.put("task", task_to_value(&item.task));
        obj.put(
            "conflicts_with",
            json::list(item.conflicts_with.iter().map(|s| json::text(s.as_str()))),
        );
        Value::Map(obj)
    }

    fn join_strings<P: TextPut + ?Sized>(
        out: &mut P,
        items: &[String],
        sep: &str,
    ) {
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                out.str(sep);
            }
            out.str(item.as_str());
        }
    }

    fn write_task_line<P: TextPut + ?Sized>(
        out: &mut P,
        task: &Task,
        extra: Option<&str>,
    ) {
        out.str("  - [P")
            .int(task.priority)
            .str("] ")
            .str(task.id.as_str());

        let has_meta = task.owner.is_some()
            || task.branch.is_some()
            || task.commit.is_some()
            || task.pr.is_some();
        if has_meta {
            out.str(" (");
            let mut wrote = false;
            if let Some(ref owner) = task.owner {
                out.str("owner=").str(owner.as_str());
                wrote = true;
            }
            if let Some(ref branch) = task.branch {
                if wrote {
                    out.str(", ");
                }
                out.str("branch=").str(branch.as_str());
                wrote = true;
            }
            if let Some(ref commit) = task.commit {
                if wrote {
                    out.str(", ");
                }
                let short = short_commit(commit.as_str());
                out.str("commit=").str(short);
                wrote = true;
            }
            if let Some(pr) = task.pr {
                if wrote {
                    out.str(", ");
                }
                out.str("pr=#").int(pr);
            }
            out.byte(b')');
        }

        out.str(": ").str(task.title.as_str());
        if let Some(extra_text) = extra.filter(|s| !s.is_empty()) {
            out.str(" [").str(extra_text).byte(b']');
        }
        out.byte(b'\n');
    }

    fn short_commit(commit: &str) -> &str {
        commit.char_indices().nth(10)
            .and_then(|(end, _)| commit.get(..end))
            .unwrap_or(commit)
    }

    pub(super) fn exec_check(
        file: &TaskFile,
        file_label: &str,
        format: OutputFormat,
    ) -> Result<CommandOutput, DagError> using alloc: Alloc<'_> {
        let topo = validate_dag(file)?;
        let count_for = |st: Status| file.tasks.iter().filter(|task| task.status == st).count();

        let stdout = match format {
            OutputFormat::Json => {
                let mut counts_map: Map = json::map();
                for st in ALL_STATUSES {
                    counts_map.put(st.as_str(), Value::Int(Int::from_u64(usize_to_u64(count_for(st)))));
                }
                let mut res = json::map();
                res.put("ok", Value::Bool(true));
                res.put("file", json::text(file_label));
                res.put("task_count", Value::Int(Int::from_u64(usize_to_u64(file.tasks.len()))));
                res.put("counts", Value::Map(counts_map));
                res.put(
                    "topological_order",
                    json::list(topo.iter().map(|s| json::text(s.as_str()))),
                );
                pretty_json_line(&Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(|out| {
                out.str("OK: ")
                    .int(file.tasks.len())
                    .str(" tasks, acyclic DAG (");
                let mut first = true;
                for st in STATUS_ORDER {
                    let count = count_for(st);
                    if count > 0 {
                        if !first {
                            out.str(", ");
                        }
                        out.str(st.as_str()).byte(b'=').int(count);
                        first = false;
                    }
                }
                out.str(")\n")
            }),
        };

        Ok(CommandOutput { updated_file: None, stdout })
    }

    pub(super) fn exec_ready(
        file: &TaskFile,
        include_staged_deps: bool,
        format: OutputFormat,
    ) -> CommandOutput using alloc: Alloc<'_> {
        let info = compute_ready(file.tasks.as_slice(), include_staged_deps);
        let stdout = match format {
            OutputFormat::Json => {
                let mut res = json::map();
                res.put("include_staged_deps", Value::Bool(info.include_staged_deps));
                res.put(
                    "ready",
                    json::list(info.ready.iter().map(task_to_value)),
                );
                res.put(
                    "parallel_wave",
                    json::list(info.parallel_wave.iter().map(task_to_value)),
                );
                res.put(
                    "deferred_by_conflict",
                    json::list(info.deferred_by_conflict.iter().map(deferred_to_value)),
                );
                pretty_json_line(&Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(|out| {
                let mode = if info.include_staged_deps {
                    "done|staged deps"
                } else {
                    "done deps"
                };
                out.str("Ready tasks (")
                    .str(mode)
                    .str("): ")
                    .int(info.ready.len())
                    .str(" total, ")
                    .int(info.parallel_wave.len())
                    .str(" in maximal disjoint wave\n");
                if info.parallel_wave.is_empty() {
                    out.str("Parallel wave: (none)\n");
                } else {
                    out.str("Parallel wave (mutually file-disjoint & clear of in_progress):\n");
                    for task in info.parallel_wave.iter() {
                        let extra = frame_text_in(|e| {
                            e.str("touches: ");
                            if task.touches.is_empty() {
                                e.str("(none)")
                            } else {
                                join_strings(e, task.touches.as_slice(), ", ");
                                e
                            }
                        });
                        write_task_line(out, task, Some(extra.as_str()));
                        extra.drop_with(alloc);
                    }
                }
                if !info.deferred_by_conflict.is_empty() {
                    out.str("Deferred by touches conflict:\n");
                    for item in info.deferred_by_conflict.iter() {
                        let extra = frame_text_in(|e| {
                            e.str("conflicts with: ");
                            join_strings(e, item.conflicts_with.as_slice(), ", ");
                            e
                        });
                        write_task_line(out, &item.task, Some(extra.as_str()));
                        extra.drop_with(alloc);
                    }
                }
                out
            }),
        };

        CommandOutput { updated_file: None, stdout }
    }

    pub(super) fn exec_pop(
        file: &mut TaskFile,
        max: Option<u64>,
        owner: Option<&str>,
        branch: Option<&str>,
        include_staged_deps: bool,
        format: OutputFormat,
    ) -> Result<CommandOutput, DagError> using alloc: Alloc<'_> {
        let info = compute_ready(file.tasks.as_slice(), include_staged_deps);
        let limit = match max {
            Some(m) => usize::try_from(m).unwrap_or(usize::MAX),
            None => info.parallel_wave.len(),
        };
        let take_n = limit.min(info.parallel_wave.len());

        let mut popped_ids: Vec<String> = Vec::new();
        for item in info.parallel_wave.as_slice().iter().take(take_n) {
            popped_ids.push(String::from_str(item.id.as_str()));
        }

        for popped_id in popped_ids.iter() {
            if let Some(task) = file
                .tasks
                .as_mut_slice()
                .iter_mut()
                .find(|t| t.id.as_str() == popped_id.as_str())
            {
                task.status = Status::InProgress;
                if let Some(o) = owner.filter(|s| !s.is_empty()) {
                    replace_linear(&mut task.owner, Some(String::from_str(o))).drop_with(alloc);
                }
                if let Some(b) = branch.filter(|s| !s.is_empty()) {
                    replace_linear(&mut task.branch, Some(String::from_str(b))).drop_with(alloc);
                }
            }
        }

        canonicalize(file);
        let _topo = validate_dag(file)?;
        let updated_file = task_file_to_json(file);

        let mut popped_canon: Vec<Task> = Vec::new();
        for popped_id in popped_ids.iter() {
            if let Some(task) = file
                .tasks
                .iter()
                .find(|t| t.id.as_str() == popped_id.as_str())
            {
                popped_canon.push(task.clone_in());
            }
        }

        let stdout = match format {
            OutputFormat::Json => {
                let mut res = json::map();
                res.put(
                    "popped",
                    json::list(popped_canon.iter().map(task_to_value)),
                );
                res.put(
                    "count",
                    Value::Int(Int::from_u64(usize_to_u64(popped_canon.len()))),
                );
                pretty_json_line(&Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(|out| {
                if popped_canon.is_empty() {
                    out.str("Popped 0 tasks (no file-disjoint ready tasks available).\n")
                } else {
                    out.str("Popped ")
                        .int(popped_canon.len())
                        .str(" task(s) -> in_progress:\n");
                    for task in popped_canon.iter() {
                        write_task_line(out, task, None);
                    }
                    out
                }
            }),
        };

        Ok(CommandOutput { updated_file: Some(updated_file), stdout })
    }

    pub(super) fn exec_add(
        file: &mut TaskFile,
        new_task: Task,
        format: OutputFormat,
    ) -> Result<CommandOutput, DagError> using alloc: Alloc<'_> {
        for dep in new_task.deps.iter() {
            if dep.as_str().is_empty() {
                return Err(err_text(|out| {
                    out.str("task '")
                        .str(new_task.id.as_str())
                        .str("': 'deps' must not contain empty strings")
                }));
            }
        }
        let added_id = String::from_str(new_task.id.as_str());
        file.tasks.push(new_task);
        let _topo = validate_dag(file)?;
        canonicalize(file);
        let updated_file = task_file_to_json(file);

        let Some(added) = file
            .tasks
            .iter()
            .find(|t| t.id.as_str() == added_id.as_str())
        else {
            return Err(err_text(|out| {
                out.str("internal error: added task missing after canonicalize")
            }));
        };

        let stdout = match format {
            OutputFormat::Json => {
                let mut res = json::map();
                res.put("added", task_to_value(added));
                pretty_json_line(&Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(|out| {
                out.str("Added task:\n");
                write_task_line(out, added, None);
                out
            }),
        };

        Ok(CommandOutput { updated_file: Some(updated_file), stdout })
    }

    pub(super) fn exec_stage(
        file: &mut TaskFile,
        id: &str,
        branch: &str,
        commit: &str,
        notes: Option<&str>,
        format: OutputFormat,
    ) -> Result<CommandOutput, DagError> using alloc: Alloc<'_> {
        if branch.trim().is_empty() {
            return Err(err_text(|out| {
                out.str("'branch' must not be empty for stage")
            }));
        }
        if commit.trim().is_empty() {
            return Err(err_text(|out| {
                out.str("'commit' must not be empty for stage")
            }));
        }

        let before_report = compute_ready(file.tasks.as_slice(), true);
        let mut before_ready: FlatSet<&str> = FlatSet::new();
        for task in before_report.ready.iter() {
            before_ready.insert(task.id.as_str());
        }

        let Some(task) = file
            .tasks
            .as_mut_slice()
            .iter_mut()
            .find(|t| t.id.as_str() == id)
        else {
            return Err(err_text(|out| {
                out.str("unknown task id: '").str(id).byte(b'\'')
            }));
        };

        task.status = Status::Staged;
        replace_linear(&mut task.branch, Some(String::from_str(branch))).drop_with(alloc);
        replace_linear(&mut task.commit, Some(String::from_str(commit))).drop_with(alloc);
        if let Some(n) = notes {
            replace_linear(&mut task.notes, Some(String::from_str(n))).drop_with(alloc);
        }

        canonicalize(file);
        let _topo = validate_dag(file)?;
        let updated_file = task_file_to_json(file);

        let after_info = compute_ready(file.tasks.as_slice(), true);
        let mut newly_unlocked: Vec<Task> = Vec::new();
        for item in after_info.ready.iter() {
            if !before_ready.contains(item.id.as_str()) {
                newly_unlocked.push(item.clone_in());
            }
        }

        let Some(staged_task) = file.tasks.iter().find(|t| t.id.as_str() == id) else {
            return Err(err_text(|out| {
                out.str("unknown task id: '").str(id).byte(b'\'')
            }));
        };

        let stdout = match format {
            OutputFormat::Json => {
                let mut res = json::map();
                res.put("staged", task_to_value(staged_task));
                res.put(
                    "newly_unlocked_with_staged_deps",
                    json::list(newly_unlocked.iter().map(task_to_value)),
                );
                res.put(
                    "parallel_wave_with_staged_deps",
                    json::list(after_info.parallel_wave.iter().map(task_to_value)),
                );
                pretty_json_line(&Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(|out| {
                out.str("Staged task:\n");
                write_task_line(out, staged_task, None);
                if newly_unlocked.is_empty() {
                    out.str("Newly unlocked (with include_staged_deps): (none)\n");
                } else {
                    out.str("Newly unlocked (with include_staged_deps):\n");
                    for item in newly_unlocked.iter() {
                        write_task_line(out, item, None);
                    }
                }
                out
            }),
        };

        Ok(CommandOutput { updated_file: Some(updated_file), stdout })
    }

    pub(super) fn exec_done(
        file: &mut TaskFile,
        id: &str,
        pr: Option<u64>,
        commit: Option<&str>,
        notes: Option<&str>,
        format: OutputFormat,
    ) -> Result<CommandOutput, DagError> using alloc: Alloc<'_> {
        let before_report = compute_ready(file.tasks.as_slice(), false);
        let mut before_ready: FlatSet<&str> = FlatSet::new();
        for task in before_report.ready.iter() {
            before_ready.insert(task.id.as_str());
        }

        let Some(task) = file
            .tasks
            .as_mut_slice()
            .iter_mut()
            .find(|t| t.id.as_str() == id)
        else {
            return Err(err_text(|out| {
                out.str("unknown task id: '").str(id).byte(b'\'')
            }));
        };

        task.status = Status::Done;
        if let Some(pr_num) = pr {
            task.pr = Some(pr_num);
        }
        if let Some(c) = commit.filter(|s| !s.trim().is_empty()) {
            replace_linear(&mut task.commit, Some(String::from_str(c))).drop_with(alloc);
        }
        if let Some(n) = notes {
            replace_linear(&mut task.notes, Some(String::from_str(n))).drop_with(alloc);
        }

        canonicalize(file);
        let _topo = validate_dag(file)?;
        let updated_file = task_file_to_json(file);

        let after_info = compute_ready(file.tasks.as_slice(), false);
        let mut newly_unlocked: Vec<Task> = Vec::new();
        for item in after_info.ready.iter() {
            if !before_ready.contains(item.id.as_str()) {
                newly_unlocked.push(item.clone_in());
            }
        }

        let Some(done_task) = file.tasks.iter().find(|t| t.id.as_str() == id) else {
            return Err(err_text(|out| {
                out.str("unknown task id: '").str(id).byte(b'\'')
            }));
        };

        let stdout = match format {
            OutputFormat::Json => {
                let mut res = json::map();
                res.put("done", task_to_value(done_task));
                res.put(
                    "newly_unlocked",
                    json::list(newly_unlocked.iter().map(task_to_value)),
                );
                res.put(
                    "parallel_wave",
                    json::list(after_info.parallel_wave.iter().map(task_to_value)),
                );
                pretty_json_line(&Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(|out| {
                out.str("Completed task:\n");
                write_task_line(out, done_task, None);
                if newly_unlocked.is_empty() {
                    out.str("Kahn forward-wake (newly unlocked ready tasks): (none)\n");
                } else {
                    out.str("Kahn forward-wake (newly unlocked ready tasks):\n");
                    for item in newly_unlocked.iter() {
                        write_task_line(out, item, None);
                    }
                }
                out
            }),
        };

        Ok(CommandOutput { updated_file: Some(updated_file), stdout })
    }

    pub(super) fn exec_status(
        file: &TaskFile,
        file_label: &str,
        format: OutputFormat,
    ) -> CommandOutput using alloc: Alloc<'_> {
        let mut status_by_id: FlatMap<&str, Status> = FlatMap::new();
        for task in file.tasks.iter() {
            status_by_id.insert(task.id.as_str(), task.status);
        }

        let mut grouped = Vec::new();
        for st in STATUS_ORDER {
            let mut bucket = Vec::new();
            for task in file.tasks.iter().filter(|task| task.status == st) {
                bucket.push(task.clone_in());
            }
            sort_tasks_by_priority_id(bucket.as_mut_slice());
            grouped.push((st, bucket));
        }

        let ready_strict = compute_ready(file.tasks.as_slice(), false);
        let ready_staged = compute_ready(file.tasks.as_slice(), true);

        let stdout = match format {
            OutputFormat::Json => {
                let mut counts_map = json::map();
                let mut by_status_map = json::map();
                for (st, items) in grouped.iter() {
                    counts_map.put(st.as_str(), Value::Int(Int::from_u64(usize_to_u64(items.len()))));
                    by_status_map.put(
                        st.as_str(),
                        json::list(items.iter().map(task_to_value)),
                    );
                }
                let mut res = json::map();
                res.put("file", json::text(file_label));
                res.put(
                    "total",
                    Value::Int(Int::from_u64(usize_to_u64(file.tasks.len()))),
                );
                res.put("counts", Value::Map(counts_map));
                res.put("by_status", Value::Map(by_status_map));
                res.put(
                    "ready",
                    json::list(ready_strict.ready.iter().map(task_to_value)),
                );
                res.put(
                    "parallel_wave",
                    json::list(ready_strict.parallel_wave.iter().map(task_to_value)),
                );
                res.put(
                    "deferred_by_conflict",
                    json::list(ready_strict.deferred_by_conflict.iter().map(deferred_to_value)),
                );
                res.put(
                    "parallel_wave_with_staged_deps",
                    json::list(ready_staged.parallel_wave.iter().map(task_to_value)),
                );
                pretty_json_line(&Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(|out| {
                out.str("DAG Task Queue (")
                    .int(file.tasks.len())
                    .str(" total) - ");
                for (i, (st, items)) in grouped.iter().enumerate() {
                    if i > 0 {
                        out.str(" | ");
                    }
                    out.str(st.as_str())
                        .str(": ")
                        .int(items.len());
                }
                out.byte(b'\n');

                for (st, items) in grouped.iter() {
                    if items.is_empty() {
                        continue;
                    }
                    out.byte(b'\n')
                        .str(st.upper_str())
                        .str(" (")
                        .int(items.len())
                        .str("):\n");
                    for task in items.iter() {
                        if *st == Status::Pending && !task.deps.is_empty() {
                            let mut unmet: Vec<String> = Vec::new();
                            for dep in task.deps.iter() {
                                if status_by_id.get(dep.as_str()) != Some(&Status::Done) {
                                    unmet.push(String::from_str(dep.as_str()));
                                }
                            }
                            if unmet.is_empty() {
                                write_task_line(out, task, Some("READY"));
                            } else {
                                let extra = frame_text_in(|e| {
                                    e.str("waiting on: ");
                                    join_strings(e, unmet.as_slice(), ", ");
                                    e
                                });
                                write_task_line(out, task, Some(extra.as_str()));
                                extra.drop_with(alloc);
                            }
                            unmet.drop_with_alloc_elems(alloc);
                        } else {
                            write_task_line(out, task, None);
                        }
                    }
                }

                out.str("\nNEXT READY WAVE (done deps): ")
                    .int(ready_strict.parallel_wave.len())
                    .str(" task(s)\n");
                for task in ready_strict.parallel_wave.iter() {
                    write_task_line(out, task, None);
                }
                if ready_strict.parallel_wave.is_empty() && !ready_staged.parallel_wave.is_empty() {
                    out.str("NEXT READY WAVE (with include_staged_deps): ")
                        .int(ready_staged.parallel_wave.len())
                        .str(" task(s)\n");
                    for task in ready_staged.parallel_wave.iter() {
                        write_task_line(out, task, None);
                    }
                }
                out
            }),
        };

        ready_staged.drop_with(alloc);
        ready_strict.drop_with(alloc);
        grouped.drop_with_fn(alloc, |(_, bucket)| {
            bucket.drop_with_alloc_elems(alloc);
        });
        status_by_id.drop_with(alloc);
        CommandOutput { updated_file: None, stdout }
    }

    /// Formats a typed JSON error reply for `--format json` or stderr text.
    pub(super) fn render_error(
        message: &str,
        format: OutputFormat,
    ) -> String using alloc: Alloc<'_> {
        match format {
            OutputFormat::Json => {
                let mut res = json::map();
                res.put("ok", Value::Bool(false));
                res.put("error", json::text(message));
                pretty_json_line(&Value::Map(res))
            }
            OutputFormat::Text => {
                frame_text_in(|out| out.str("tasks: ").str(message).byte(b'\n'))
            }
        }
    }

    /// Validates and builds the RPC URL `<endpoint>/v1/tasks/rpc` for remote coordinator mode.
    pub(super) fn remote_rpc_url(
        endpoint: &str,
    ) -> Result<String, DagError> using alloc: Alloc<'_> {
        let trimmed = endpoint.trim();
        let valid_scheme = trimmed.starts_with("https://") || trimmed.starts_with("http://");
        if !valid_scheme {
            return Err(err_text(|out| {
                out.str("invalid endpoint '")
                    .str(trimmed)
                    .str("': expected http:// or https:// URL")
            }));
        }
        let base = trimmed.trim_end_matches('/');
        if base == "https:" || base == "http:" || base == "https:/" || base == "http:/" {
            return Err(err_text(|out| {
                out.str("invalid endpoint '")
                    .str(trimmed)
                    .str("': missing host")
            }));
        }
        Ok(frame_text_in(|out| out.str(base).str("/v1/tasks/rpc")))
    }
}

/// Turn a file-disjoint wave into DAG nodes. Keep ownership, dependencies and
/// progress when the same checkpoint produces the same batch again.
mod converge {
    #![blaze::sans_io]

    use blaze_own::{Alloc, DropWith, cap::{BTreeSet, FlatMap, FlatSet, String, Vec}, replace_linear};
    use blaze_text::{PutDisplay as _, Writes as _, frame_text_in};

    use super::changed::converge::Batch;
    use super::dag::{self, DagError, Status, Task, TaskFile};

    const TITLE: &str = "Fix blaze check for ";

    fn task_crates(task: &Task) -> Option<&str> {
        let (layer, slug) = task.id.as_str().strip_prefix("converge-l")?.split_once('-')?;
        if slug.is_empty() || layer.parse::<u64>().is_err() { return None; }
        // Generated titles preserve original crate names. Older singleton IDs used the name directly.
        Some(task.title.as_str().strip_prefix(TITLE).unwrap_or(slug))
    }

    // Match the complete length-delimited base first. A crate name can itself end in "-g2".
    fn generation(id: &str, base: &str) -> Option<u64> {
        if id == base { return Some(1); }
        let suffix = id.strip_prefix(base)?.strip_prefix("-g")?;
        let Ok(n) = suffix.parse::<u64>() else { return None };
        (n >= 2).then_some(n)
    }

    fn record(
        file: &mut TaskFile,
        batch: &Batch,
        priority: u64,
    ) -> Result<usize, DagError> using alloc: Alloc<'_> {
        let base = batch.batch_id.as_str();
        let mut title = String::from_str(TITLE);
        for (index, name) in batch.crates.iter().enumerate() {
            if index != 0 {
                title.push_str(", ");
            }
            title.push_str(name);
        }
        let metadata = || {
            let mut touches = Vec::new();
            for path in &batch.ownership_paths {
                touches.push(String::from_str(path));
            }
            let mut details = String::from_str(&batch.verify_cmd);
            for path in &batch.affected_files {
                details.push_str("\nAffected: ");
                details.push_str(path);
            }
            (touches, Some(details))
        };
        let latest = file.tasks.as_mut_slice().iter_mut().enumerate()
            .filter_map(|(index, task)| {
                generation(task.id.as_str(), base).map(|n| (n, index, task))
            })
            .max_by_key(|(n, _, _)| *n);
        let id = if let Some((n, index, task)) = latest {
            if task.title.as_str() != title.as_str() {
                title.drop_with(alloc);
                return Err(DagError::of(frame_text_in(|out| {
                    out.str("converge task id already used by another task: ").str(task.id.as_str())
                })));
            }
            if task.status == Status::Pending {
                title.drop_with(alloc);
                let (touches, notes) = metadata();
                replace_linear(&mut task.touches, touches).drop_with_alloc_elems(alloc);
                replace_linear(&mut task.notes, notes).drop_with(alloc);
                task.priority = priority;
                return Ok(index);
            }
            if task.status != Status::Done {
                title.drop_with(alloc);
                return Ok(index);
            }
            let Some(next) = n.checked_add(1) else {
                title.drop_with(alloc);
                return Err(DagError::of(frame_text_in(|out| out.str("generation overflow for ").str(base))));
            };
            frame_text_in(|out| out.str(base).str("-g").int(next))
        } else {
            String::from_str(base)
        };
        let (touches, notes) = metadata();
        let index = file.tasks.len();
        file.tasks.push(Task {
            id,
            title,
            status: Status::Pending,
            priority,
            deps: Vec::new(),
            touches,
            notes,
            owner: None,
            branch: None,
            commit: None,
            pr: None,
        });
        Ok(index)
    }

    fn reconcile<'a>(
        file: &mut TaskFile,
        green_crates: impl IntoIterator<Item = &'a str>,
        batches: &[Batch],
    ) -> Result<(), DagError> using alloc: Alloc<'_> {
        let mut current = FlatMap::<usize, &Batch>::new();
        for (index, batch) in batches.iter().enumerate() {
            let slot = match u64::try_from(index)
                .map_err(|err| DagError::of(frame_text_in(|out| {
                    out.str("batch priority overflow: ").put_display(&err)
                })))
                .and_then(|priority| record(file, batch, priority))
            {
                Ok(slot) => slot,
                Err(err) => {
                    current.drop_with(alloc);
                    return Err(err);
                }
            };
            current.insert(slot, batch);
        }
        let mut green = BTreeSet::<&str>::new();
        for name in green_crates {
            green.insert(name);
        }
        // Borrow the actual generation IDs only after record has finished growing the file.
        let mut failing = FlatMap::<&str, (usize, &str)>::new();
        for (index, task) in file.tasks.iter().enumerate() {
            if let Some(batch) = current.get(&index) {
                for name in &batch.crates {
                    failing.insert(name.as_str(), (index, task.id.as_str()));
                }
            }
        }
        let mut done = FlatSet::new();
        let mut redirects = FlatMap::<&str, &str>::new();
        for (index, task) in file.tasks.iter().enumerate() {
            if task.status != Status::Pending || current.contains_key(&index) { continue; }
            let Some(names) = task_crates(task) else { continue };
            if !names.split(", ").all(|name| failing.contains_key(name) || green.contains(name)) {
                continue;
            }
            if names.split(", ").any(|name| failing.contains_key(name)) {
                redirects.insert(task.id.as_str(), names);
            } else {
                done.insert(index);
            }
        }
        current.drop_with(alloc);
        green.drop_with(alloc);

        // Expand each end of an edge independently. Internal edges of a merged batch vanish.
        let mut removed = FlatSet::new();
        let mut rewritten = FlatSet::new();
        let mut edges = Vec::new();
        if !redirects.is_empty() {
            for (index, task) in file.tasks.iter().enumerate() {
                let superseded = redirects.get(task.id.as_str());
                if superseded.is_some() {
                    removed.insert(index);
                } else if task.deps.iter().any(|dep| redirects.contains_key(dep.as_str())) {
                    rewritten.insert(index);
                } else {
                    continue;
                }
                let mut transfer = |slot: usize, target: &str| {
                    for dep in task.deps.iter() {
                        if let Some(names) = redirects.get(dep.as_str()) {
                            for &(_, next) in names.split(", ").filter_map(|name| failing.get(name)) {
                                if superseded.is_none() || target != next {
                                    edges.push((slot, String::from_str(next)));
                                }
                            }
                        } else if superseded.is_none() || target != dep.as_str() {
                            edges.push((slot, String::from_str(dep.as_str())));
                        }
                    }
                };
                if let Some(names) = superseded {
                    for &(slot, target) in names.split(", ").filter_map(|name| failing.get(name)) {
                        transfer(slot, target);
                    }
                } else {
                    transfer(index, task.id.as_str());
                }
            }
        }
        redirects.drop_with(alloc);
        failing.drop_with(alloc);
        // Refuse both incoming prerequisites and redirected dependencies before applying the plan.
        let active = rewritten.iter().chain(edges.iter().map(|(slot, _)| slot))
            .filter_map(|slot| file.tasks.as_slice().get(*slot))
            .find(|task| task.status == Status::InProgress);
        if let Some(task) = active {
            edges.drop_with_fn(alloc, |(_, dep)| dep.drop_with(alloc));
            rewritten.drop_with(alloc);
            removed.drop_with(alloc);
            done.drop_with(alloc);
            return Err(DagError::of(frame_text_in(|out| {
                out.str("cannot modify dependencies of InProgress task ").str(task.id.as_str())
            })));
        }
        for (index, task) in file.tasks.as_mut_slice().iter_mut().enumerate() {
            if done.contains(&index) {
                task.status = Status::Done;
                let notes = task.notes.get_or_insert_with(String::new);
                if !notes.is_empty() { notes.push_str("\n"); }
                notes.push_str("All crates passed convergence checks.");
            }
        }
        done.drop_with(alloc);
        if !removed.is_empty() {
            // Descending original slots keep the plan valid as tasks move out.
            dag::sort_by(edges.as_mut_slice(), |a, b| a.0 < b.0);
            let mut old_tasks = replace_linear(&mut file.tasks, Vec::new());
            while let Some(mut task) = old_tasks.pop() {
                let index = old_tasks.len();
                if removed.contains(&index) {
                    task.drop_with(alloc);
                    continue;
                }
                if rewritten.contains(&index) {
                    replace_linear(&mut task.deps, Vec::new()).drop_with_alloc_elems(alloc);
                }
                while edges.as_slice().last().is_some_and(|(slot, _)| *slot == index) {
                    if let Some((_, dep)) = edges.pop() {
                        task.deps.push(dep);
                    }
                }
                file.tasks.push(task);
            }
            old_tasks.drop_with(alloc);
        }
        edges.drop_with_fn(alloc, |(_, dep)| dep.drop_with(alloc));
        rewritten.drop_with(alloc);
        removed.drop_with(alloc);
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn reconciliation_releases_owned_fields_and_scratch() {
        use blaze_own::{Erased, testing::{Counting, heap}};

        fn exercise() using alloc: Alloc<'_> {
            let mut file = TaskFile { version: 1, tasks: Vec::new() };
            let mut old = super::make_test_task("converge-l1-a", Status::Pending, 1, &["setup"], &["a/"]);
            replace_linear(&mut old.owner, Some(String::from_str("owner"))).drop_with(alloc);
            replace_linear(&mut old.branch, Some(String::from_str("branch"))).drop_with(alloc);
            replace_linear(&mut old.commit, Some(String::from_str("commit"))).drop_with(alloc);
            replace_linear(&mut old.notes, Some(String::from_str("notes"))).drop_with(alloc);
            file.tasks.push(old);
            file.tasks.push(super::make_test_task("setup", Status::Pending, 1, &[], &[]));
            let mut batch = Batch::default();
            batch.batch_id = "converge-l1-1-a".to_owned();
            batch.crates.push("a".to_owned());
            batch.ownership_paths.push("a/".to_owned());
            batch.verify_cmd = "check a".to_owned();
            for _ in 0..2 {
                let json = materialize(&mut file, [], std::slice::from_ref(&batch))
                    .unwrap_or_else(|err| blaze_script::fail(super::SCRIPT, err.message.as_str()));
                let parsed = dag::parse_task_file(json.as_str(), "sync")
                    .unwrap_or_else(|err| blaze_script::fail(super::SCRIPT, err.message.as_str()));
                json.drop_with(alloc);
                parsed.drop_with(alloc);
            }
            assert_eq!(file.tasks.len(), 2);
            let mut collision = Batch::default();
            collision.batch_id = "setup".to_owned();
            super::check_rejection(
                materialize(&mut file, [], &[batch, collision]),
                None,
                "expected task ID collision",
            );
            file.drop_with(alloc);
        }

        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        with alloc = Alloc::of(&erased) {
            exercise();
        }
        counting.assert_empty();
    }

    pub(super) fn materialize<'a>(
        file: &mut TaskFile,
        green_crates: impl IntoIterator<Item = &'a str>,
        batches: &[Batch],
    ) -> Result<String, DagError> using alloc: Alloc<'_> {
        reconcile(file, green_crates, batches)?;
        dag::canonicalize_matching(file, |status| status != Status::InProgress);
        dag::validate_dag(file)?.drop_with_alloc_elems(alloc);
        Ok(dag::task_file_to_json(file))
    }
}

/// Typed CLI input (Rule 42: single strict JSON object, unknown fields refused).
struct RequestArgs {
    command: String,
    root: String,
    file: Option<String>,
    endpoint: Option<String>,
    format: OutputFormat,
    include_staged_deps: bool,
    max: Option<u64>,
    id: Option<String>,
    title: Option<String>,
    status: Option<String>,
    priority: Option<u64>,
    deps: Vec<String>,
    touches: Vec<String>,
    owner: Option<String>,
    branch: Option<String>,
    commit: Option<String>,
    pr: Option<u64>,
    notes: Option<String>,
}

fn opt_u64_field(f: &Fields<'_>, name: &str) -> Result<Option<u64>, InputError> {
    match f.get(name) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Int(n)) => match n.as_u64() {
            Some(v) => Ok(Some(v)),
            None => {
                let mut msg = f.at(name);
                msg.push_str(" must be a non-negative integer");
                Err(InputError(msg))
            }
        },
        Some(
            Value::Bool(_)
            | Value::Float(_)
            | Value::Text(_)
            | Value::Bytes(_)
            | Value::List(_)
            | Value::Map(_)
        ) => {
            let mut msg = f.at(name);
            msg.push_str(" must be a non-negative integer or null");
            Err(InputError(msg))
        }
    }
}

impl Input for RequestArgs {
    const FIELDS: &'static [&'static str] = &[
        "command",
        "root",
        "file",
        "endpoint",
        "format",
        "include_staged_deps",
        "max",
        "id",
        "title",
        "status",
        "priority",
        "deps",
        "touches",
        "owner",
        "branch",
        "commit",
        "pr",
        "notes",
    ];

    fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
        let command = f.one_of(
            "command",
            &["check", "ready", "pop", "add", "stage", "done", "status"],
            None,
        )?;
        let root = f.str("root", Some("."))?;
        let file = f.str_or_null("file")?;
        let endpoint = f.str_or_null("endpoint")?;
        let format_str = f.one_of("format", &["json", "text"], Some("json"))?;
        let format = if format_str == "text" {
            OutputFormat::Text
        } else {
            OutputFormat::Json
        };
        let include_staged_deps = f.bool("include_staged_deps", Some(false))?;
        let max = opt_u64_field(f, "max")?;
        let id = f.str_or_null("id")?;
        let title = f.str_or_null("title")?;
        let status = f.one_of_or_null("status", &dag::VALID_STATUS_NAMES)?;
        let priority = opt_u64_field(f, "priority")?;
        let deps = f.strs("deps")?;
        let touches = f.strs("touches")?;
        let owner = f.str_or_null("owner")?;
        let branch = f.str_or_null("branch")?;
        let commit = f.str_or_null("commit")?;
        let pr = opt_u64_field(f, "pr")?;
        let notes = f.str_or_null("notes")?;

        Ok(Self {
            command,
            root,
            file,
            endpoint,
            format,
            include_staged_deps,
            max,
            id,
            title,
            status,
            priority,
            deps,
            touches,
            owner,
            branch,
            commit,
            pr,
            notes,
        })
    }
}

/// Ambient environment captured once in `main` (Rule 75: `nothing-ambient`).
struct DriverConfig {
    env_endpoint: Option<String>,
}

fn write_stdout(bytes: &[u8]) {
    let mut out = std::io::stdout().lock();
    if let Err(e) = out.write_all(bytes).and_then(|()| out.flush()) { blaze_script::fail(SCRIPT, &format!("stdout: {e}")); }
}

fn write_stderr(bytes: &[u8]) {
    let mut err = std::io::stderr().lock();
    if err.write_all(bytes).and_then(|()| err.flush()).is_err() { exit(1); }
}

fn resolve_tasks_path(root: &str, file: Option<&str>) -> PathBuf {
    if let Some(explicit) = file {
        return PathBuf::from(explicit);
    }
    Path::new(root).join("agents").join("tasks.json")
}

/// Atomic file write: sibling temp file + `sync_all` + `rename` (cleans up temp on error).
fn save_atomic(
    path: &Path,
    payload: &str,
) -> Result<(), dag::DagError> using alloc: Alloc<'_> {
    // The caller holds the directory lock and has read this exact file.
    atomic::write(path, payload.as_bytes()).map_err(|err| {
        dag::DagError::of(frame_text_in(|out| {
            out.str("cannot write ").str(&path.to_string_lossy()).str(": ").put_display(&err)
        }))
    })
}

fn build_remote_payload(args: &RequestArgs) -> String {
    let mut obj = json::map();
    obj.put("command", json::text(&args.command));
    obj.put(
        "format",
        json::text(match args.format {
            OutputFormat::Json => "json",
            OutputFormat::Text => "text",
        }),
    );
    if args.include_staged_deps {
        obj.put("include_staged_deps", Value::Bool(true));
    }
    if let Some(m) = args.max {
        obj.put("max", Value::Int(Int::from_u64(m)));
    }
    if let Some(ref id) = args.id {
        obj.put("id", json::text(id));
    }
    if let Some(ref title) = args.title {
        obj.put("title", json::text(title));
    }
    if let Some(ref status) = args.status {
        obj.put("status", json::text(status));
    }
    if let Some(priority) = args.priority {
        obj.put("priority", Value::Int(Int::from_u64(priority)));
    }
    if !args.deps.is_empty() {
        obj.put("deps", json::list(args.deps.iter().map(|s| json::text(s))));
    }
    if !args.touches.is_empty() {
        obj.put(
            "touches",
            json::list(args.touches.iter().map(|s| json::text(s))),
        );
    }
    if let Some(ref owner) = args.owner {
        obj.put("owner", json::text(owner));
    }
    if let Some(ref branch) = args.branch {
        obj.put("branch", json::text(branch));
    }
    if let Some(ref commit) = args.commit {
        obj.put("commit", json::text(commit));
    }
    if let Some(pr) = args.pr {
        obj.put("pr", Value::Int(Int::from_u64(pr)));
    }
    if let Some(ref notes) = args.notes {
        obj.put("notes", json::text(notes));
    }
    json::to_string(&Value::Map(obj))
}

/// Forwards one typed JSON command to the remote coordinator (Cloudflare Worker + Durable Object)
/// with a strict bounded deadline and zero silent local fallback (Rule 3, Rule 18).
fn run_remote(
    endpoint: &str,
    args: &RequestArgs,
) -> Result<cap::String, dag::DagError> using alloc: Alloc<'_> {
    let url = dag::remote_rpc_url(endpoint)?;
    let body = build_remote_payload(args);
    let argv = [
        "curl",
        "-q",
        "--globoff",
        "-sS",
        "--fail-with-body",
        "--max-time",
        REMOTE_CURL_MAX_TIME_ARG,
        "-X",
        "POST",
        "-H",
        "Content-Type: application/json",
        "-H",
        "Accept: application/json",
        "-d",
        body.as_str(),
        url.as_str(),
    ];
    let ran_opt = run_within(&argv, Path::new("."), Duration::from_secs(REMOTE_TIMEOUT_SECS))
        .map_err(|err| {
            dag::DagError::of(frame_text_in(|out| {
                out.str("remote coordinator request to ")
                    .str(url.as_str())
                    .str(" failed to start: ")
                    .str(&err)
            }))
        })?;
    let Some(ran) = ran_opt else {
        return Err(dag::DagError::of(frame_text_in(|out| {
            out.str("remote coordinator request to ")
                .str(url.as_str())
                .str(" timed out after ")
                .int(REMOTE_TIMEOUT_SECS)
                .str("s")
        })));
    };
    let stdout_text = ran.out();
    let stderr_text = ran.err();
    if ran.status != 0 {
        return Err(dag::DagError::of(frame_text_in(|out| {
            out.str("remote coordinator ")
                .str(url.as_str())
                .str(" failed (exit ")
                .int(ran.status)
                .str("): ");
            let detail = if !stderr_text.trim().is_empty() {
                stderr_text.trim()
            } else {
                stdout_text.trim()
            };
            out.str(detail)
        })));
    }
    Ok(frame_text_in(|out| {
        out.str(stdout_text.as_str());
        if !stdout_text.ends_with('\n') {
            out.byte(b'\n');
        }
        out
    }))
}

fn require_arg<'s>(
    val: Option<&'s str>,
    field: &str,
    command: &str,
) -> Result<&'s str, dag::DagError> using alloc: Alloc<'_> {
    match val {
        Some(s) if !s.trim().is_empty() => Ok(s),
        None | Some(_) => Err(dag::DagError::of(frame_text_in(|out| {
            out.str("field '")
                .str(field)
                .str("' is required for command '")
                .str(command)
                .byte(b'\'')
        }))),
    }
}

fn lock_tasks(path: &Path) -> Result<std::fs::File, dag::DagError> using alloc: Alloc<'_> {
    lock::directory(path.parent().unwrap_or_else(|| Path::new("."))).map_err(|err| {
        dag::DagError::of(frame_text_in(|out| {
            out.str("cannot lock directory for ").str(&path.to_string_lossy()).str(": ").put_display(&err)
        }))
    })
}

fn read_regular_string(path: &Path) -> std::io::Result<String> {
    #[cfg(unix)]
    let mut file = lock::open_read(path)?;
    #[cfg(unix)]
    let regular = file.metadata()?.is_file();
    #[cfg(not(unix))]
    let regular = path.metadata()?.is_file();
    if !regular {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "expected a regular file"));
    }
    #[cfg(not(unix))]
    let mut file = std::fs::File::open(path)?;
    let mut raw = String::new();
    std::io::Read::read_to_string(&mut file, &mut raw)?;
    Ok(raw)
}

fn read_tasks(path: &Path) -> Result<dag::TaskFile, dag::DagError> using alloc: Alloc<'_> {
    let path_label = path.to_string_lossy();
    let raw = read_regular_string(path).map_err(|err| {
        dag::DagError::of(frame_text_in(|out| {
            if err.kind() == std::io::ErrorKind::NotFound {
                out.str("task file not found: ").str(&path_label)
            } else {
                out.str("cannot read task file ")
                    .str(&path_label)
                    .str(": ")
                    .put_display(&err)
            }
        }))
    })?;
    dag::parse_task_file(&raw, &path_label)
}

fn sync_batches<'a>(
    path: &Path,
    green_crates: impl IntoIterator<Item = &'a str>,
    batches: &[changed::converge::Batch],
) -> Result<(), dag::DagError> using alloc: Alloc<'_> {
    if !path.try_exists().map_err(|err| {
        dag::DagError::of(frame_text_in(|out| {
            out.str("cannot inspect ").str(&path.to_string_lossy()).str(": ").put_display(&err)
        }))
    })? {
        return Ok(());
    }
    // Take the same lock as pop/add/stage/done only after the check processes finish.
    let _guard = lock_tasks(path)?;
    let mut file = read_tasks(path)?;
    let result = converge::materialize(&mut file, green_crates, batches);
    file.drop_with(alloc);
    let payload = result?;
    let saved = save_atomic(path, payload.as_str());
    payload.drop_with(alloc);
    saved
}

fn execute_and_sync(
    args: &Options,
    run: impl FnOnce(&Options) -> Result<changed::converge::Report, String>,
) -> changed::converge::Report {
    let report = run(args).unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err));
    if args.sync_tasks && !args.plan_only {
        let path = resolve_tasks_path(&args.root, args.file.as_deref());
        let frame = Frame::new(Tag::Other)
            .unwrap_or_else(|err| blaze_script::fail(SCRIPT, &format!("frame allocation failed: {err}")));
        with alloc = Alloc::of(&frame) {
            sync_batches(&path, report.green_crates(), &report.batches)
                .unwrap_or_else(|err| blaze_script::fail(SCRIPT, err.message.as_str()));
        }
    }
    report
}

fn run_converge(parsed: Result<Options, InputError>) {
    let args = parsed.unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err.0));
    let report = execute_and_sync(&args, execute);
    let output = report.render(&args.format);
    write_stdout(output.as_bytes());
    if !output.ends_with('\n') {
        write_stdout(b"\n");
    }
    if report.halted() {
        exit(1);
    }
}

fn run_local(
    path: &Path,
    args: &RequestArgs,
) -> Result<cap::String, dag::DagError> using alloc: Alloc<'_> {
    let path_label = path.to_string_lossy();
    let _guard = if matches!(args.command.as_str(), "pop" | "add" | "stage" | "done") {
        Some(lock_tasks(path)?)
    } else {
        None
    };
    let mut file = read_tasks(path)?;

    let outcome = match args.command.as_str() {
        "check" => dag::exec_check(&file, &path_label, args.format)?,
        "ready" => dag::exec_ready(&file, args.include_staged_deps, args.format),
        "pop" => dag::exec_pop(
            &mut file,
            args.max,
            args.owner.as_deref(),
            args.branch.as_deref(),
            args.include_staged_deps,
            args.format,
        )?,
        "add" => {
            let id = require_arg(args.id.as_deref(), "id", "add")?;
            let title = require_arg(args.title.as_deref(), "title", "add")?;
            let status = match args.status.as_deref() {
                Some(raw_st) => dag::Status::parse(raw_st).ok_or_else(|| {
                    dag::DagError::of(frame_text_in(|out| {
                        out.str("invalid status '").str(raw_st).byte(b'\'')
                    }))
                })?,
                None => dag::Status::Pending,
            };
            let priority = args.priority.unwrap_or(1);
            let mut deps = cap::Vec::new();
            for d in &args.deps {
                deps.push(cap::String::from_str(d.as_str()));
            }
            let mut touches = cap::Vec::new();
            for p in &args.touches {
                touches.push(cap::String::from_str(p.as_str()));
            }
            let new_task = dag::Task {
                id: cap::String::from_str(id),
                title: cap::String::from_str(title),
                status,
                priority,
                deps,
                touches,
                owner: args
                    .owner
                    .as_deref()
                    .map(|s| cap::String::from_str(s)),
                branch: args
                    .branch
                    .as_deref()
                    .map(|s| cap::String::from_str(s)),
                commit: args
                    .commit
                    .as_deref()
                    .map(|s| cap::String::from_str(s)),
                pr: args.pr,
                notes: args
                    .notes
                    .as_deref()
                    .map(|s| cap::String::from_str(s)),
            };
            dag::exec_add(&mut file, new_task, args.format)?
        }
        "stage" => {
            let id = require_arg(args.id.as_deref(), "id", "stage")?;
            let branch = require_arg(args.branch.as_deref(), "branch", "stage")?;
            let commit = require_arg(args.commit.as_deref(), "commit", "stage")?;
            dag::exec_stage(
                &mut file,
                id,
                branch,
                commit,
                args.notes.as_deref(),
                args.format,
            )?
        }
        "done" => {
            let id = require_arg(args.id.as_deref(), "id", "done")?;
            dag::exec_done(
                &mut file,
                id,
                args.pr,
                args.commit.as_deref(),
                args.notes.as_deref(),
                args.format,
            )?
        }
        "status" => dag::exec_status(&file, &path_label, args.format),
        other => {
            return Err(dag::DagError::of(frame_text_in(|out| {
                out.str("unknown command '").str(other).byte(b'\'')
            })));
        }
    };

    if let Some(ref updated) = outcome.updated_file {
        save_atomic(path, updated.as_str())?;
    }

    Ok(outcome.stdout)
}

fn dispatch(args: &RequestArgs, config: &DriverConfig) -> i32 {
    let frame = match Frame::new(Tag::Other) {
        Ok(f) => f,
        Err(err) => {
            let mut err_buf = blaze_own::FixedString::<256>::new();
            err_buf
                .str("tasks: failed to allocate frame: ")
                .put_display(&err)
                .byte(b'\n');
            write_stderr(err_buf.as_str().as_bytes());
            return 1;
        }
    };
    with alloc = Alloc::of(&frame) {
        let effective_endpoint = args
            .endpoint
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| {
                config
                    .env_endpoint
                    .as_deref()
                    .filter(|s| !s.trim().is_empty())
            });

        let result = match effective_endpoint {
            Some(endpoint) => run_remote(endpoint, args),
            None => {
                let path = resolve_tasks_path(&args.root, args.file.as_deref());
                run_local(&path, args)
            }
        };

        match result {
            Ok(stdout) => {
                write_stdout(stdout.as_bytes());
                0
            }
            Err(err) => {
                let rendered = dag::render_error(err.message.as_str(), args.format);
                match args.format {
                    OutputFormat::Json => write_stdout(rendered.as_bytes()),
                    OutputFormat::Text => write_stderr(rendered.as_bytes()),
                }
                1
            }
        }
    }
}

/// Runs the full self-test suite (invoked both by `selftest` and `#[cfg(test)]`).
fn run_all_checks() {
    check_lexicographic_topological_order();
    check_cycle_detection_reports_exact_cycle();
    check_self_dependency_cycle_rejected();
    check_dangling_dependency_rejected();
    check_duplicate_id_and_unknown_field_rejected();
    check_paths_conflict_prefix_star_and_boundaries();
    check_touches_conflict_exclusion_between_popped_and_in_progress();
    check_kahn_forward_wake_and_round_trip();
    check_add_cycle_rejected_without_mutating_file();
    check_canonical_round_trip_serialization();
    check_typed_input_and_endpoint_validation();
    check_converge();
}

fn check_converge() {
    fn has(file: &dag::TaskFile, id: &str, status: dag::Status) -> bool {
        file.tasks.iter().any(|task| task.id.as_str() == id && task.status == status)
    }

    fn reconcile<'a>(
        file: &mut dag::TaskFile,
        green: impl IntoIterator<Item = &'a str>,
        batches: &[changed::converge::Batch],
    ) using alloc: Alloc<'_> {
        converge::materialize(file, green, batches)
            .unwrap_or_else(|err| blaze_script::fail(SCRIPT, err.message.as_str()))
            .drop_with(alloc);
    }

    changed::selftest_converge()
        .unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err));
    let cli = [
        "converge", "--resume", "--plan-only", "--sync-tasks", "--format", "tab",
        "--root", "checkout", "--file", "local.json", "--layer", "1",
    ].map(str::to_owned);
    let from_flags = Options::cli(&cli, true)
        .unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err.0));
    let from_json = input::read(r#"{"command":"converge","resume":true,"plan_only":true,
        "sync_tasks":true,"format":"tab","root":"checkout","file":"local.json","max_layer":1}"#)
        .and_then(|value| Options::json(&value, true))
        .unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err.0));
    for options in [&from_flags, &from_json] {
        check_ok(options.resume && options.plan_only && options.sync_tasks, "converge flags");
        check_ok(options.format == "tab" && options.root == "checkout", "converge presentation");
        check_ok(options.file.as_deref() == Some("local.json"), "explicit task file");
    }
    let unknown = input::read(r#"{"command":"converge","sync_task":true}"#)
        .and_then(|value| Options::json(&value, true));
    check_ok(unknown.is_err(), "converge rejects unknown fields");

    let tmp = blaze_script::TempDir::new("bz-tasks-converge-")
        .unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err.to_string()));
    let path = tmp.path().join("tasks.json");
    let mut batch = changed::converge::Batch::default();
    batch.batch_id = "converge-l0-1-a-1-b".to_owned();
    batch.crates = vec!["a".to_owned(), "b".to_owned()];
    batch.verify_cmd = "blaze check -p a -p b".to_owned();
    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        sync_batches(&path, [], std::slice::from_ref(&batch))
            .unwrap_or_else(|err| blaze_script::fail(SCRIPT, err.message.as_str()));
        check_ok(!path.exists(), "missing task file is optional");
        let mut file = dag::TaskFile { version: 1, tasks: cap::Vec::new() };
        file.tasks.push(make_test_task("other", dag::Status::InProgress, 1, &[], &["other/"]));
        let seed = dag::task_file_to_json(&file);
        std::fs::write(&path, seed.as_bytes())
            .unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err.to_string()));
        for source in ["old.rs", "shared.rs"] {
            batch.affected_files = vec![source.to_owned()];
            batch.ownership_paths = vec!["a".to_owned(), "b".to_owned(), source.to_owned()];
            sync_batches(&path, [], std::slice::from_ref(&batch))
                .unwrap_or_else(|err| blaze_script::fail(SCRIPT, err.message.as_str()));
        }
        let saved = read_tasks(&path).unwrap_or_else(|err| blaze_script::fail(SCRIPT, err.message.as_str()));
        check_ok(saved.tasks.len() == 2, "sync is idempotent");
        check_ok(saved.tasks.first().is_some_and(|task| {
            task.id.as_str() == batch.batch_id.as_str() && task.status == dag::Status::Pending
                && task.notes.as_ref().is_some_and(|s| {
                    s.as_str().contains(batch.verify_cmd.as_str()) && s.as_str().contains("shared.rs")
                })
                && task.touches.iter().map(|s| s.as_str()).eq(["a", "b", "shared.rs"])
        }), "canonical fix entry owns the latest files and verification command");
        let mut collision = changed::converge::Batch::default();
        collision.batch_id = "other".to_owned();
        match sync_batches(&path, [], &[collision]) {
            Err(err) => err.message.drop_with(alloc),
            Ok(()) => blaze_script::fail(SCRIPT, "sync overwrote unrelated work"),
        }
        let unchanged = std::fs::read_to_string(&path)
            .unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err.to_string()));
        check_ok(unchanged == dag::task_file_to_json(&saved).as_str(), "failed sync preserves the file");

        // A successful layer 0 leaves the dependent crate unchecked and the report planned.
        let root = tmp.path();
        let fixture = || -> std::io::Result<()> {
            std::fs::write(root.join("Cargo.toml"), "[workspace]\nmembers = ['a', 'b', 'c']\n")?;
            for (name, deps) in [("a", ""), ("b", ""), ("c", "[dependencies]\na = { path = '../a' }\n")] {
                let dir = root.join(name);
                std::fs::create_dir(&dir)?;
                std::fs::write(dir.join("Cargo.toml"), format!("[package]\nname = '{name}'\n{deps}"))?;
            }
            Ok(())
        };
        if let Err(err) = fixture() {
            blaze_script::fail(SCRIPT, &err.to_string());
        }
        let flags = [
            "converge", "--layer", "0", "--sync-tasks",
            "--root", &root.to_string_lossy(), "--file", &path.to_string_lossy(),
        ].map(str::to_owned);
        let bounded = match Options::cli(&flags, true) {
            Ok(options) => options,
            Err(err) => blaze_script::fail(SCRIPT, &err.0),
        };
        let report = execute_and_sync(&bounded, changed::converge::execute_all_green);
        check_ok(report.status() == "planned" && report.green_crates().eq(["a", "b"]),
            "bounded sync checks only layer zero");
        let mut green = read_tasks(&path)
            .unwrap_or_else(|err| blaze_script::fail(SCRIPT, err.message.as_str()));
        check_ok(has(&green, &batch.batch_id, dag::Status::Done), "bounded sync retires checked green fixes");
        check_ok(has(&green, "other", dag::Status::InProgress), "green keeps unrelated work");
        let merged = std::slice::from_ref(&batch);
        for _ in 0..2 {
            reconcile(&mut green, [], merged);
        }
        check_ok(green.tasks.len() == 3 && has(&green, "converge-l0-1-a-1-b-g2", dag::Status::Pending),
            "recurrence after completion creates exactly one new generation");

        let split = ["a", "b"].map(|name| {
            let mut single = changed::converge::Batch::default();
            single.batch_id = format!("converge-l0-1-{name}");
            single.crates = vec![name.to_owned()];
            single.ownership_paths = vec![name.to_owned()];
            single.verify_cmd = format!("blaze check -p {name}");
            single
        });
        green.tasks.push(make_test_task("after-both", dag::Status::Pending, 1,
            &["converge-l0-1-a-1-b-g2"], &["later/"]));
        reconcile(&mut green, [], &split);
        check_ok(!green.tasks.iter().any(|t| t.id.as_str() == "converge-l0-1-a-1-b-g2")
            && green.tasks.iter().any(|t| t.id.as_str() == "after-both"
                && t.deps.iter().map(|s| s.as_str()).eq(["converge-l0-1-a", "converge-l0-1-b"]))
            && split.iter().all(|b| has(&green, &b.batch_id, dag::Status::Pending)),
            "split redirects dependents to both pending tasks");
        for task in green.tasks.as_mut_slice() {
            if task.id.as_str() == "converge-l0-1-a" {
                task.status = dag::Status::InProgress;
                replace_linear(&mut task.owner, Some(cap::String::from_str("worker"))).drop_with(alloc);
            }
        }
        reconcile(&mut green, [], merged);
        check_ok(!green.tasks.iter().any(|t| t.id.as_str() == "converge-l0-1-b")
            && has(&green, "converge-l0-1-a-1-b-g2", dag::Status::Pending)
            && green.tasks.iter().any(|t| t.id.as_str() == "after-both"
                && t.deps.iter().map(|s| s.as_str()).eq(["converge-l0-1-a", "converge-l0-1-a-1-b-g2"])),
            "merge redirects only obsolete pending work to the current generation");
        check_ok(green.tasks.iter().any(|task| {
            task.id.as_str() == "converge-l0-1-a" && task.status == dag::Status::InProgress
                && task.owner.as_deref() == Some("worker")
                && task.touches.iter().map(|s| s.as_str()).eq(["a"])
        }), "merge preserves worker ownership");
        let ready = dag::compute_ready(green.tasks.as_slice(), false);
        check_ok(ready.deferred_by_conflict.iter().any(|entry| {
            entry.task.id.as_str() == "converge-l0-1-a-1-b-g2"
        }), "merged task waits for the active worker");
        green.tasks.push(make_test_task("converge-l2-1-d", dag::Status::Pending, 1, &[], &["d"]));
        let mut later = changed::converge::Batch::default();
        later.batch_id = "converge-l1-1-c".to_owned();
        later.layer = 1;
        later.crates = vec!["c".to_owned()];
        later.ownership_paths = vec!["c".to_owned()];
        later.verify_cmd = "blaze check -p c".to_owned();
        reconcile(&mut green, ["a", "b"], &[later]);
        check_ok(has(&green, "converge-l0-1-a-1-b-g2", dag::Status::Done)
            && has(&green, "converge-l0-1-a", dag::Status::InProgress)
            && has(&green, "converge-l1-1-c", dag::Status::Pending)
            && has(&green, "converge-l2-1-d", dag::Status::Pending),
            "later halt retires only checked pending work");

        let mut chain = dag::TaskFile { version: 1, tasks: cap::Vec::new() };
        chain.tasks.push(make_test_task("setup", dag::Status::Pending, 1, &[], &[]));
        let mut old = make_test_task("converge-l1-a", dag::Status::Pending, 1, &["setup"], &["a/"]);
        replace_linear(&mut old.owner, Some(cap::String::from_str("worker"))).drop_with(alloc);
        replace_linear(&mut old.branch, Some(cap::String::from_str("work"))).drop_with(alloc);
        replace_linear(&mut old.commit, Some(cap::String::from_str("abc"))).drop_with(alloc);
        replace_linear(&mut old.notes, Some(cap::String::from_str("obsolete"))).drop_with(alloc);
        chain.tasks.push(old);
        chain.tasks.push(make_test_task("converge-l1-b", dag::Status::Pending, 1,
            &["setup", "converge-l1-a"], &["b/"]));
        chain.tasks.push(make_test_task("after-a", dag::Status::Pending, 1, &["converge-l1-a"], &[]));
        chain.tasks.push(make_test_task("after-both", dag::Status::Pending, 1,
            &["converge-l1-a", "converge-l1-b"], &[]));
        batch.layer = 1;
        batch.batch_id = "converge-l1-1-a-1-b".to_owned();
        reconcile(&mut chain, [], std::slice::from_ref(&batch));
        for id in ["after-a", "after-both"] {
            check_ok(chain.tasks.iter().any(|t| t.id.as_str() == id
                && t.deps.iter().map(|s| s.as_str()).eq([batch.batch_id.as_str()])),
                "merge redirects and deduplicates downstream dependencies");
        }
        check_ok(chain.tasks.len() == 4 && chain.tasks.iter().any(|task| {
            task.id.as_str() == batch.batch_id.as_str()
                && task.deps.iter().map(|s| s.as_str()).eq(["setup"])
        }), "merged task inherits setup once and drops internal edges");
        let blocked = dag::compute_ready(chain.tasks.as_slice(), false);
        check_ok(blocked.ready.iter().map(|t| t.id.as_str()).eq(["setup"]),
            "setup blocks both the replacement and its dependents");
        for task in chain.tasks.as_mut_slice() {
            if task.id.as_str() == "setup" { task.status = dag::Status::Done; }
        }
        let waiting = dag::compute_ready(chain.tasks.as_slice(), false);
        check_ok(waiting.ready.iter().map(|t| t.id.as_str()).eq([batch.batch_id.as_str()]),
            "after-a waits for the merged batch");
        reconcile(&mut chain, ["a", "b"], &[]);
        let released = dag::compute_ready(chain.tasks.as_slice(), false);
        check_ok(released.ready.iter().map(|t| t.id.as_str()).eq(["after-a", "after-both"]),
            "completed merged batch releases dependents");

        let mut fork = dag::TaskFile { version: 1, tasks: cap::Vec::new() };
        fork.tasks.push(make_test_task("setup", dag::Status::Pending, 1, &[], &[]));
        reconcile(&mut fork, [], std::slice::from_ref(&batch));
        for task in fork.tasks.as_mut_slice() {
            if task.id.as_str() == batch.batch_id.as_str() {
                task.deps.push(cap::String::from_str("setup"));
            }
        }
        reconcile(&mut fork, [], &split);
        check_ok(split.iter().all(|part| fork.tasks.iter().any(|task| {
            task.id.as_str() == part.batch_id.as_str()
                && task.deps.iter().map(|s| s.as_str()).eq(["setup"])
        })), "every split batch inherits setup");

        for active_target in [true, false] {
            let mut busy = dag::TaskFile { version: 1, tasks: cap::Vec::new() };
            busy.tasks.push(make_test_task("setup", dag::Status::Done, 1, &[], &[]));
            let batches = std::slice::from_ref(&batch);
            reconcile(&mut busy, [], batches);
            busy.tasks.push(make_test_task("converge-l1-a", dag::Status::Pending, 1, &["setup"], &[]));
            let active_id = if active_target {
                for task in busy.tasks.as_mut_slice() {
                    if task.id.as_str() == batch.batch_id.as_str() {
                        task.status = dag::Status::InProgress;
                    }
                }
                batch.batch_id.as_str()
            } else {
                busy.tasks.push(make_test_task("worker", dag::Status::InProgress, 1,
                    &["converge-l1-a"], &[]));
                "worker"
            };
            let before = dag::task_file_to_json(&busy);
            let err = match converge::materialize(&mut busy, [], batches) {
                Err(err) => err,
                Ok(output) => {
                    output.drop_with(alloc);
                    blaze_script::fail(SCRIPT, "supersession changed an active task");
                }
            };
            check_ok(err.message.as_str().contains(active_id), "refusal names the active task");
            let after = dag::task_file_to_json(&busy);
            check_ok(before.as_str() == after.as_str(), "refusal preserves active tasks and prerequisites");
            before.drop_with(alloc);
            after.drop_with(alloc);
            err.message.drop_with(alloc);
            busy.drop_with(alloc);
        }

        let mut cycle = dag::TaskFile { version: 1, tasks: cap::Vec::new() };
        reconcile(&mut cycle, [], std::slice::from_ref(&batch));
        cycle.tasks.push(make_test_task("converge-l1-a", dag::Status::Pending, 1, &[], &[]));
        for task in cycle.tasks.as_mut_slice() {
            if task.id.as_str() == batch.batch_id.as_str() {
                task.deps.push(cap::String::from_str("converge-l1-a"));
            }
        }
        check_rejection(
            converge::materialize(&mut cycle, [], std::slice::from_ref(&batch)),
            None,
            "redirecting a prerequisite to its own dependent must fail DAG validation",
        );
    }
}

fn check_ok(cond: bool, msg: &str) {
    blaze_script::expect(SCRIPT, cond, msg);
}

fn check_rejection(
    result: Result<cap::String, dag::DagError>,
    expected: Option<&str>,
    msg: &str,
) using alloc: Alloc<'_> {
    let rejected = match result {
        Ok(output) => {
            output.drop_with(alloc);
            false
        }
        Err(err) => {
            let correct = expected.is_none_or(|text| text == err.message.as_str());
            err.message.drop_with(alloc);
            correct
        }
    };
    check_ok(rejected, msg);
}

fn make_frame() -> Frame {
    Frame::new(Tag::Other).unwrap_or_else(|_| blaze_script::fail(SCRIPT, "frame allocation failed"))
}

fn make_test_task(
    id: &str,
    status: dag::Status,
    priority: u64,
    deps: &[&str],
    touches: &[&str],
) -> dag::Task using alloc: Alloc<'_> {
    let mut dep_vec = cap::Vec::new();
    for &d in deps {
        dep_vec.push(cap::String::from_str(d));
    }
    let mut touch_vec = cap::Vec::new();
    for &t in touches {
        touch_vec.push(cap::String::from_str(t));
    }
    let title = frame_text_in(|out| out.str("Task ").str(id));
    dag::Task {
        id: cap::String::from_str(id),
        title,
        status,
        priority,
        deps: dep_vec,
        touches: touch_vec,
        owner: None,
        branch: None,
        commit: None,
        pr: None,
        notes: None,
    }
}

fn check_lexicographic_topological_order() {
    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let mut tasks = cap::Vec::new();
        tasks.push(make_test_task("zeta", dag::Status::Pending, 1, &[], &[]));
        tasks.push(make_test_task("alpha", dag::Status::Pending, 1, &["beta"], &[]));
        tasks.push(make_test_task("beta", dag::Status::Pending, 1, &[], &[]));
        let file = dag::TaskFile { version: 1, tasks };
        let order = dag::validate_dag(&file)
            .unwrap_or_else(|err| blaze_script::fail(SCRIPT, err.message.as_str()));
        check_ok(
            order.iter().map(|id| id.as_str()).eq(["beta", "alpha", "zeta"]),
            "newly ready alpha precedes already ready zeta",
        );
    }
}

fn validation_error(file: &dag::TaskFile, msg: &str) -> dag::DagError using alloc: Alloc<'_> {
    match dag::validate_dag(file) {
        Err(err) => err,
        Ok(topo) => {
            topo.drop_with_alloc_elems(alloc);
            blaze_script::fail(SCRIPT, msg);
        }
    }
}

fn check_cycle_detection_reports_exact_cycle() {
    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let mut tasks = cap::Vec::new();
        tasks.push(make_test_task("alpha", dag::Status::Pending, 1, &["gamma"], &["crates/a/"]));
        tasks.push(make_test_task("beta", dag::Status::Pending, 1, &["alpha"], &["crates/b/"]));
        tasks.push(make_test_task("gamma", dag::Status::Pending, 1, &["beta"], &["crates/c/"]));
        tasks.push(make_test_task("root", dag::Status::Pending, 0, &[], &["crates/r/"]));
        let file = dag::TaskFile { version: 1, tasks };

        let err = validation_error(&file, "expected 3-node cycle to be rejected");
        check_ok(
            err.message.as_str() == "cycle detected in task DAG: alpha -> gamma -> beta -> alpha",
            "cycle error follows dependency edges and closes the cycle",
        );
        err.message.drop_with(alloc);
    }
}

fn check_self_dependency_cycle_rejected() {
    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let mut tasks = cap::Vec::new();
        tasks.push(make_test_task("self-loop", dag::Status::Pending, 1, &["self-loop"], &["crates/s/"]));
        let file = dag::TaskFile { version: 1, tasks };
        let err = validation_error(&file, "expected self-loop to be rejected");
        check_ok(
            err.message.as_str().contains("self-loop -> self-loop"),
            "self-dependency error names self-loop -> self-loop",
        );
        err.message.drop_with(alloc);
    }
}

fn check_dangling_dependency_rejected() {
    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let mut tasks = cap::Vec::new();
        tasks.push(make_test_task("child", dag::Status::Pending, 1, &["does-not-exist"], &["crates/c/"]));
        let file = dag::TaskFile { version: 1, tasks };
        let err = validation_error(&file, "expected dangling dep to be rejected");
        let msg = err.message.as_str();
        check_ok(
            msg.contains("dangling dependency") && msg.contains("does-not-exist"),
            "dangling dep error names missing dependency",
        );
        err.message.drop_with(alloc);
    }
}

fn check_duplicate_id_and_unknown_field_rejected() {
    fn check_invalid(json: &str, msg: &str) using alloc: Alloc<'_> {
        match dag::parse_task_file(json, "mem") {
            Err(err) => err.message.drop_with(alloc),
            Ok(file) => {
                file.drop_with(alloc);
                blaze_script::fail(SCRIPT, msg);
            }
        }
    }

    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let dup_json = r#"{
  "version": 1,
  "tasks": [
    {"id": "dup", "title": "A", "status": "pending", "priority": 1, "deps": [], "touches": ["a/"]},
    {"id": "dup", "title": "B", "status": "pending", "priority": 1, "deps": [], "touches": ["b/"]}
  ]
}"#;
        check_invalid(dup_json, "duplicate task id accepted");

        let unknown_field_json = r#"{
  "version": 1,
  "tasks": [
    {"id": "ok", "title": "A", "status": "pending", "priority": 1, "deps": [], "touches": ["a/"], "bogus": 123}
  ]
}"#;
        check_invalid(unknown_field_json, "unknown task field accepted");

        let unknown_top_json = r#"{"version": 1, "tasks": [], "extra": true}"#;
        check_invalid(unknown_top_json, "unknown top-level field accepted");

        let bad_id_json = r#"{
  "version": 1,
  "tasks": [
    {"id": "Not_Kebab", "title": "A", "status": "pending", "priority": 1, "deps": [], "touches": []}
  ]
}"#;
        check_invalid(bad_id_json, "non-kebab-case id accepted");
    }
}

fn check_paths_conflict_prefix_star_and_boundaries() {
    let stem = "crates/foo_";
    let member = "crates/foo_bar";
    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let tasks = [
            make_test_task("active", dag::Status::InProgress, 0, &[], &[stem]),
            make_test_task("candidate", dag::Status::Pending, 1, &[], &[member]),
        ];
        let report = dag::compute_ready(&tasks, false);
        check_ok(
            changed::converge::paths_conflict(stem, member)
                && report.parallel_wave.is_empty()
                && matches!(report.deferred_by_conflict.as_slice(), [entry]
                    if entry.task.id.as_str() == "candidate"
                        && entry.conflicts_with.iter().map(|id| id.as_str()).eq(["active"])),
            "the DAG defers an underscore stem conflict with the active task",
        );
        let [active, candidate] = tasks;
        active.drop_with(alloc);
        candidate.drop_with(alloc);
    }
    check_ok(dag::paths_conflict("*", "crates/foo/src/lib.rs"), "wildcard conflicts");
    check_ok(
        dag::paths_conflict("crates/blaze-cli/", "crates/blaze-cli/src/main.rs"),
        "dir prefix conflicts with child file",
    );
    check_ok(
        dag::paths_conflict("crates/blaze-cli/src/engine_", "crates/blaze-cli/src/engine_start.rs"),
        "underscore stem prefix conflicts",
    );
    check_ok(
        dag::paths_conflict("crates/blaze-cli/src/", "crates/blaze-cli/src/engine_"),
        "dir conflicts with nested stem",
    );
    check_ok(
        !dag::paths_conflict("scripts/", "scripts-release/"),
        "scripts/ does not conflict with scripts-release/",
    );
    check_ok(
        !dag::paths_conflict("crates/blaze-cli", "crates/blaze-cli-spec/src/lib.rs"),
        "blaze-cli does not conflict with blaze-cli-spec",
    );
    check_ok(
        !dag::paths_conflict("crates/a.rs", "crates/a.rs.bak"),
        "a.rs does not conflict with a.rs.bak",
    );
}

fn check_touches_conflict_exclusion_between_popped_and_in_progress() {
    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let mut tasks = cap::Vec::new();
        let mut active = make_test_task(
            "active-worker",
            dag::Status::InProgress,
            0,
            &[],
            &["crates/blaze-cli/src/build/"],
        );
        replace_linear(&mut active.owner, Some(cap::String::from_str("agent-1"))).drop_with(alloc);
        tasks.push(active);
        tasks.push(
            make_test_task(
                "blocked-by-active",
                dag::Status::Pending,
                0,
                &[],
                &["crates/blaze-cli/src/build/lto.rs"],
            ),
        );
        tasks.push(make_test_task("win-a", dag::Status::Pending, 0, &[], &["crates/blaze-fetch/src/"]));
        tasks.push(
            make_test_task(
                "conflict-with-win-a",
                dag::Status::Pending,
                1,
                &[],
                &["crates/blaze-fetch/src/remote_cas.rs"],
            ),
        );
        tasks.push(make_test_task("win-b", dag::Status::Pending, 1, &[], &["crates/blaze-emit/src/"]));
        tasks.push(make_test_task("star-barrier", dag::Status::Pending, 2, &[], &["*"]));

        let mut file = dag::TaskFile { version: 1, tasks };
        let ready = dag::compute_ready(file.tasks.as_slice(), false);
        let [first, second] = ready.parallel_wave.as_slice() else {
            blaze_script::fail(SCRIPT, "parallel wave picks exactly 2 disjoint tasks");
        };
        check_ok(first.id.as_str() == "win-a", "first wave task is win-a");
        check_ok(second.id.as_str() == "win-b", "second wave task is win-b");
        check_ok(ready.deferred_by_conflict.len() == 3, "3 tasks deferred by conflict");

        let popped1 = dag::exec_pop(
            &mut file,
            None,
            Some("wave-1"),
            None,
            false,
            OutputFormat::Json,
        )
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
        let parsed1 = json::parse(popped1.stdout.as_str())
            .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "pop1 stdout is valid JSON"));
        let Value::Map(ref m1) = parsed1 else {
            blaze_script::fail(SCRIPT, "pop1 stdout is a JSON object");
        };
        check_ok(
            matches!(m1.get("count"), Some(Value::Int(n)) if n.as_u64() == Some(2)),
            "first pop claims 2 tasks",
        );

        let popped2 = dag::exec_pop(&mut file, None, None, None, false, OutputFormat::Json)
            .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
        let parsed2 = json::parse(popped2.stdout.as_str())
            .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "pop2 stdout is valid JSON"));
        let Value::Map(ref m2) = parsed2 else {
            blaze_script::fail(SCRIPT, "pop2 stdout is a JSON object");
        };
        check_ok(
            matches!(m2.get("count"), Some(Value::Int(n)) if n.as_u64() == Some(0)),
            "second pop claims 0 tasks because remaining tasks conflict",
        );
    }
}

fn check_kahn_forward_wake_and_round_trip() {
    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let mut tasks = cap::Vec::new();
        tasks.push(make_test_task("step-1", dag::Status::Pending, 0, &[], &["crates/a/"]));
        let mut file = dag::TaskFile { version: 1, tasks };

        let _ = dag::exec_add(
            &mut file,
            make_test_task("step-2", dag::Status::Pending, 0, &["step-1"], &["crates/b/"]),
            OutputFormat::Json,
        )
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
        let _ = dag::exec_add(
            &mut file,
            make_test_task("step-3", dag::Status::Pending, 1, &["step-2"], &["crates/c/"]),
            OutputFormat::Json,
        )
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));

        let _ = dag::exec_pop(
            &mut file,
            Some(1),
            Some("lane-1"),
            Some("feat/step-1"),
            false,
            OutputFormat::Json,
        )
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));

        // Stage step-1 -> unlocks step-2 only with include_staged_deps = true.
        let staged = dag::exec_stage(
            &mut file,
            "step-1",
            "feat/step-1",
            "abc1234567",
            Some("unit tests green"),
            OutputFormat::Json,
        )
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
        let parsed_stage = json::parse(staged.stdout.as_str())
            .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "stage stdout valid JSON"));
        let Some(Value::List(unlocked)) = parsed_stage.get("newly_unlocked_with_staged_deps") else {
            blaze_script::fail(SCRIPT, "stage stdout has newly_unlocked_with_staged_deps list");
        };
        check_ok(
            matches!(unlocked.as_slice(), [Value::Map(item)]
                if item.get("id").and_then(Value::as_str) == Some("step-2")),
            "staging step-1 unlocks only step-2 under staged deps",
        );

        let strict_ready = dag::compute_ready(file.tasks.as_slice(), false);
        check_ok(strict_ready.ready.is_empty(), "strict ready empty while step-1 is only staged");

        let staged_ready = dag::compute_ready(file.tasks.as_slice(), true);
        check_ok(
            matches!(staged_ready.parallel_wave.as_slice(), [task] if task.id.as_str() == "step-2"),
            "staged ready includes step-2",
        );

        // Done step-1 -> Kahn forward-wakes step-2 and NOT step-3.
        let done = dag::exec_done(
            &mut file,
            "step-1",
            Some(3055),
            None,
            None,
            OutputFormat::Json,
        )
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
        let parsed_done = json::parse(done.stdout.as_str())
            .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "done stdout valid JSON"));
        let Value::Map(ref dm) = parsed_done else {
            blaze_script::fail(SCRIPT, "done stdout is JSON object");
        };
        let Some(Value::List(unlocked)) = dm.get("newly_unlocked") else {
            blaze_script::fail(SCRIPT, "done stdout has newly_unlocked list");
        };
        check_ok(unlocked.len() == 1, "done step-1 unlocks exactly 1 task");
        if let [Value::Map(item)] = unlocked.as_slice() {
            check_ok(
                matches!(item.get("id"), Some(Value::Text(s)) if s.as_str() == "step-2"),
                "done step-1 wakes step-2 (not step-3)",
            );
        } else {
            blaze_script::fail(SCRIPT, "newly_unlocked[0] is object");
        }

        let check_out = dag::exec_check(&file, "mem", OutputFormat::Text)
            .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
        check_ok(check_out.stdout.as_str().starts_with("OK: 3 tasks"), "check text summary");

        let status_out = dag::exec_status(&file, "mem", OutputFormat::Text);
        check_ok(
            status_out.stdout.as_str().contains("DAG Task Queue (3 total)"),
            "status text summary",
        );
    }
}

fn check_add_cycle_rejected_without_mutating_file() {
    let tmp = blaze_script::TempDir::new("tasks-selftest-")
        .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "temp dir failed"));
    let path = tmp.path().join("tasks.json");
    let initial = "{\n  \"version\": 1,\n  \"tasks\": [\n    {\n      \"id\": \"base\",\n      \"title\": \"Base\",\n      \"status\": \"pending\",\n      \"priority\": 1,\n      \"deps\": [],\n      \"touches\": [\n        \"crates/base/\"\n      ]\n    }\n  ]\n}\n";
    std::fs::write(&path, initial)
        .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "write temp tasks.json"));

    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let mut bad_req = RequestArgs {
            command: String::from("add"),
            root: String::from("."),
            file: Some(path.to_string_lossy().into_owned()),
            endpoint: None,
            format: OutputFormat::Json,
            include_staged_deps: false,
            max: None,
            id: Some(String::from("bad-self")),
            title: Some(String::from("Self cycle")),
            status: None,
            priority: Some(1),
            deps: vec![String::from("bad-self")],
            touches: vec![String::from("crates/bad/")],
            owner: None,
            branch: None,
            commit: None,
            pr: None,
            notes: None,
        };
        check_rejection(
            run_local(&path, &bad_req),
            Some("cycle detected (self-dependency): bad-self -> bad-self"),
            "adding self-cycle task reports the cycle",
        );
        bad_req.deps.clear();
        bad_req.touches = vec![String::from("././")];
        check_rejection(
            run_local(&path, &bad_req),
            Some("task 'bad-self': 'touches' must not contain empty paths"),
            "a path that normalizes to empty is rejected",
        );
        bad_req.touches.clear();
        bad_req.owner = Some(String::from("  "));
        check_rejection(
            run_local(&path, &bad_req),
            Some("task 'bad-self': 'owner' must not be blank"),
            "a blank owner cannot corrupt the next read",
        );
        let after = std::fs::read_to_string(&path)
            .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "read temp tasks.json"));
        check_ok(after == initial, "rejected add leaves file untouched byte-for-byte");
    }
}

fn check_canonical_round_trip_serialization() {
    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let messy = r#"{
  "version": 1,
  "tasks": [
    {
      "id": "zeta",
      "title": "Second",
      "status": "pending",
      "priority": 1,
      "deps": ["alpha"],
      "touches": ["./crates/z/", "crates/a/", "crates/z/"],
      "notes": ""
    },
    {
      "id": "alpha",
      "title": "First",
      "status": "done",
      "priority": 0,
      "deps": [],
      "touches": ["./crates/a/"],
      "pr": 42
    }
  ]
}"#;
        let mut parsed = dag::parse_task_file(messy, "messy")
            .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
        dag::canonicalize(&mut parsed);
        let canon1 = dag::task_file_to_json(&parsed);
        let mut reparsed = dag::parse_task_file(canon1.as_str(), "canon1")
            .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
        dag::canonicalize(&mut reparsed);
        let canon2 = dag::task_file_to_json(&reparsed);
        check_ok(canon1.as_str() == canon2.as_str(), "canonical JSON round-trips byte-identically");
        let [first, second] = reparsed.tasks.as_slice() else {
            blaze_script::fail(SCRIPT, "expected two canonical tasks");
        };
        check_ok(first.id.as_str() == "alpha", "tasks sorted by id");
        check_ok(second.notes.is_none(), "empty notes stripped on canonicalize");
        check_ok(
            matches!(second.touches.as_slice(), [a, z] if a.as_str() == "crates/a/" && z.as_str() == "crates/z/"),
            "touches normalized, sorted, and deduplicated",
        );
    }
}

fn check_typed_input_and_endpoint_validation() {
    let parsed_check = input::read(r#"{"command": "check"}"#)
        .and_then(|v| input::of::<RequestArgs>(&v, ""));
    check_ok(parsed_check.is_ok(), "minimal check input parses");

    let parsed_ep = input::read(r#"{"command": "status", "endpoint": "https://tasks.ix.dev"}"#)
        .and_then(|v| input::of::<RequestArgs>(&v, ""));
    check_ok(
        parsed_ep
            .as_ref()
            .is_ok_and(|a| a.endpoint.as_deref() == Some("https://tasks.ix.dev")),
        "endpoint field parses cleanly",
    );

    let refused = input::read(r#"{"command": "check", "unknown_flag": 1}"#)
        .and_then(|v| input::of::<RequestArgs>(&v, ""));
    check_ok(refused.is_err(), "unknown input field refused");

    let frame = make_frame();
    with alloc = Alloc::of(&frame) {
        let url = dag::remote_rpc_url("https://tasks.ix.dev/")
            .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
        check_ok(
            url.as_str() == "https://tasks.ix.dev/v1/tasks/rpc",
            "remote RPC URL trims trailing slash cleanly",
        );
        check_rejection(
            dag::remote_rpc_url("ftp://tasks.ix.dev"),
            None,
            "non-http(s) endpoint refused",
        );
    }
}

fn main() {
    // Capture ambient BLAZE_TASKS_URL once at the process boundary (Rule 75).
    let config = DriverConfig {
        env_endpoint: match std::env::var("BLAZE_TASKS_URL") {
            Ok(value) => (!value.trim().is_empty()).then_some(value),
            Err(std::env::VarError::NotPresent) => None,
            Err(std::env::VarError::NotUnicode(_)) => blaze_script::fail(SCRIPT, "BLAZE_TASKS_URL is not UTF-8"),
        },
    };

    let raw_args: Vec<String> = std::env::args_os().skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}"))))
        .collect();
    match raw_args.as_slice() {
        [one] if one == "selftest" => {
            run_all_checks();
            write_stdout(b"tasks selftest: ok\n");
        }
        [one] if one == "-h" || one == "--help" => {
            write_stdout(DOC.as_bytes());
        }
        [cmd, ..] if cmd == "converge" => run_converge(Options::cli(&raw_args, true)),
        [one] => {
            let value = input::read(one).unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err.0));
            if value.get("command").and_then(Value::as_str) == Some("converge") {
                return run_converge(Options::json(&value, true));
            }
            let parsed = input::of::<RequestArgs>(&value, "")
                .unwrap_or_else(|err| blaze_script::fail(SCRIPT, &err.0));
            let code = dispatch(&parsed, &config);
            if code != 0 {
                exit(code);
            }
        }
        _ => {
            write_stderr(b"usage: scripts/src/bin/tasks.rs '<json>' | selftest\n\n");
            write_stderr(DOC.as_bytes());
            exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, check_add_cycle_rejected_without_mutating_file, check_canonical_round_trip_serialization,
        check_cycle_detection_reports_exact_cycle, check_dangling_dependency_rejected,
        check_duplicate_id_and_unknown_field_rejected, check_kahn_forward_wake_and_round_trip,
        check_paths_conflict_prefix_star_and_boundaries, check_self_dependency_cycle_rejected,
        check_touches_conflict_exclusion_between_popped_and_in_progress, check_typed_input_and_endpoint_validation,
        dag, make_frame,
    };

    #[test]
    fn convergence_and_task_sync() {
        super::check_converge();
    }

    #[test]
    fn lexicographic_topological_order() {
        super::check_lexicographic_topological_order();
    }

    #[test]
    fn cycle_detection_reports_exact_cycle() {
        check_cycle_detection_reports_exact_cycle();
    }

    #[test]
    fn self_dependency_cycle_rejected() {
        check_self_dependency_cycle_rejected();
    }

    #[test]
    fn dangling_dependency_rejected() {
        check_dangling_dependency_rejected();
    }

    #[test]
    fn duplicate_id_and_unknown_field_rejected() {
        check_duplicate_id_and_unknown_field_rejected();
    }

    #[test]
    fn paths_conflict_prefix_star_and_boundaries() {
        check_paths_conflict_prefix_star_and_boundaries();
    }

    #[test]
    fn touches_conflict_exclusion_between_popped_and_in_progress() {
        check_touches_conflict_exclusion_between_popped_and_in_progress();
    }

    #[test]
    fn kahn_forward_wake_and_round_trip() {
        check_kahn_forward_wake_and_round_trip();
    }

    #[test]
    fn add_cycle_rejected_without_mutating_file() {
        check_add_cycle_rejected_without_mutating_file();
    }

    #[test]
    fn canonical_round_trip_serialization() {
        check_canonical_round_trip_serialization();
    }

    #[test]
    fn typed_input_and_endpoint_validation() {
        check_typed_input_and_endpoint_validation();
    }

    #[test]
    fn repo_live_tasks_json_is_valid_and_canonical() {
        let live = blaze_script::repo_root().join("agents").join("tasks.json");
        let raw = match std::fs::read_to_string(&live) {
            Ok(raw) => raw,
            Err(error) => panic!("cannot read {}: {error}", live.display()),
        };
        let frame = make_frame();
        with alloc = Alloc::of(&frame) {
            let mut parsed = dag::parse_task_file(&raw, "agents/tasks.json")
                .unwrap_or_else(|e| panic!("live agents/tasks.json invalid: {}", e.message.as_str()));
            dag::canonicalize(&mut parsed);
            let canon = dag::task_file_to_json(&parsed);
            assert_eq!(raw, canon.as_str(), "agents/tasks.json must be stored in canonical sorted JSON");
        }
    }
}
