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
    fs::OpenOptions,
    io::Write as _,
    path::{Path, PathBuf},
    time::Duration,
};

use blaze_mem::{Frame, Tag};
use blaze_own::{Arena, FrameString};
use blaze_script::{
    Value, exit,
    input::{self, Fields, Input, InputError},
    json::{self, Int, Put as _},
    run_within,
};
use blaze_text::{PutDisplay as _, Writes as _, frame_text_in};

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
    blaze run -q -p scripts --bin tasks -- selftest

The input is one strict JSON object (unknown fields refused, Rule 42):

    command              check | ready | pop | add | stage | done | status
    root                 checkout root (default ".")
    file                 explicit path to tasks.json (default "<root>/agents/tasks.json")
    endpoint             optional remote coordinator URL (e.g. "https://tasks.ix.dev";
                         overrides BLAZE_TASKS_URL env var read once in main)
    format               "json" (default) | "text"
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
/// Uses zero-stored-allocator `Frame*` containers over `&Arena<'a>`, zero `core::fmt`,
/// zero `as` casts, zero `unsafe`, and zero OS IO.
mod dag {
    #![blaze::sans_io]

    use blaze_own::{
        Arena, FrameDeque, FrameSortedMap, FrameSortedSet, FrameString, FrameVec,
    };
    use blaze_script::{
        Map, Value,
        json::{self, Int, Put as _},
    };
    use blaze_text::{Put as TextPut, PutDisplay as _, Show, Writes as _, frame_text_in};

    use super::OutputFormat;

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

        const fn index(self) -> usize {
            match self {
                Status::Pending => 0,
                Status::InProgress => 1,
                Status::Staged => 2,
                Status::Done => 3,
                Status::Blocked => 4,
            }
        }
    }

    /// Typed refusal naming the exact schema or DAG invariant violated.
    pub(super) struct DagError<'a> {
        pub(super) message: FrameString<'a>,
    }

    impl<'a> DagError<'a> {
        pub(super) fn of(message: FrameString<'a>) -> Self {
            Self { message }
        }
    }

    impl Show for DagError<'_> {
        fn show<P: TextPut + ?Sized>(&self, out: &mut P) {
            out.str(self.message.as_str());
        }
    }

    /// One task node in `agents/tasks.json`. Zero stored allocators.
    pub(super) struct Task<'a> {
        pub(super) id: FrameString<'a>,
        pub(super) title: FrameString<'a>,
        pub(super) status: Status,
        pub(super) priority: u64,
        pub(super) deps: FrameVec<'a, FrameString<'a>>,
        pub(super) touches: FrameVec<'a, FrameString<'a>>,
        pub(super) owner: Option<FrameString<'a>>,
        pub(super) branch: Option<FrameString<'a>>,
        pub(super) commit: Option<FrameString<'a>>,
        pub(super) pr: Option<u64>,
        pub(super) notes: Option<FrameString<'a>>,
    }

    impl<'a> Task<'a> {
        pub(super) fn clone_in(&self, arena: &Arena<'a>) -> Task<'a> {
            let mut deps = FrameVec::with_capacity_in(arena, self.deps.len());
            for dep in self.deps.iter() {
                deps.push(arena, FrameString::from_str_in(arena, dep.as_str()));
            }
            let mut touches = FrameVec::with_capacity_in(arena, self.touches.len());
            for path in self.touches.iter() {
                touches.push(arena, FrameString::from_str_in(arena, path.as_str()));
            }
            Task {
                id: FrameString::from_str_in(arena, self.id.as_str()),
                title: FrameString::from_str_in(arena, self.title.as_str()),
                status: self.status,
                priority: self.priority,
                deps,
                touches,
                owner: self.owner.as_ref().map(|s| FrameString::from_str_in(arena, s.as_str())),
                branch: self.branch.as_ref().map(|s| FrameString::from_str_in(arena, s.as_str())),
                commit: self.commit.as_ref().map(|s| FrameString::from_str_in(arena, s.as_str())),
                pr: self.pr,
                notes: self.notes.as_ref().map(|s| FrameString::from_str_in(arena, s.as_str())),
            }
        }
    }

    /// Parsed and validated representation of `agents/tasks.json`.
    pub(super) struct TaskFile<'a> {
        pub(super) version: u64,
        pub(super) tasks: FrameVec<'a, Task<'a>>,
    }

    /// Ready task deferred because its `touches` overlap an active or already-chosen task.
    pub(super) struct DeferredTask<'a> {
        pub(super) task: Task<'a>,
        pub(super) conflicts_with: FrameVec<'a, FrameString<'a>>,
    }

    /// Computed ready set, maximal mutually file-disjoint parallel wave, and conflicts.
    pub(super) struct ReadyReport<'a> {
        pub(super) include_staged_deps: bool,
        pub(super) ready: FrameVec<'a, Task<'a>>,
        pub(super) parallel_wave: FrameVec<'a, Task<'a>>,
        pub(super) deferred_by_conflict: FrameVec<'a, DeferredTask<'a>>,
    }

    /// Result of executing one pure DAG command: optional canonical file bytes to persist
    /// atomically plus the rendered stdout payload.
    pub(super) struct CommandOutput<'a> {
        pub(super) updated_file: Option<FrameString<'a>>,
        pub(super) stdout: FrameString<'a>,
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

    /// Normalizes a `touches` path slice without allocating: trims whitespace and strips leading `./`.
    fn norm_path_slice(raw: &str) -> &str {
        let mut cleaned = raw.trim();
        while let Some(rest) = cleaned.strip_prefix("./") {
            cleaned = rest;
        }
        cleaned
    }

    fn prefix_matches(prefix: &str, target: &str) -> bool {
        if let Some(stem) = prefix.strip_suffix('*') {
            return target.starts_with(stem);
        }
        if let Some(dir) = prefix.strip_suffix('/') {
            return target.starts_with(prefix) || target == dir;
        }
        if prefix.ends_with('_') {
            return target.starts_with(prefix);
        }
        target.len() > prefix.len()
            && target.starts_with(prefix)
            && target.as_bytes()[prefix.len()] == b'/'
    }

    /// Returns `true` if two `touches` path prefixes can overlap on any file.
    pub(super) fn paths_conflict(a: &str, b: &str) -> bool {
        let na = norm_path_slice(a);
        let nb = norm_path_slice(b);
        if na == "*" || nb == "*" || na == nb {
            return true;
        }
        prefix_matches(na, nb) || prefix_matches(nb, na)
    }

    /// Returns `true` if two tasks have any overlapping `touches` entry.
    fn tasks_conflict(a: &Task<'_>, b: &Task<'_>) -> bool {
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

    fn err_text<'a>(
        arena: &Arena<'a>,
        write: impl for<'o, 's> FnOnce(
            &'o mut blaze_own::FrameSink<'s, 'a>,
        ) -> &'o mut blaze_own::FrameSink<'s, 'a>,
    ) -> DagError<'a> {
        DagError::of(frame_text_in(arena, write))
    }

    /// Strictly parses and validates a JSON document into a [`TaskFile`].
    pub(super) fn parse_task_file<'a>(
        arena: &Arena<'a>,
        raw_json: &str,
        file_label: &str,
    ) -> Result<TaskFile<'a>, DagError<'a>> {
        let root = json::parse(raw_json).map_err(|err| {
            err_text(arena, |out| {
                out.str("invalid JSON in ")
                    .str(file_label)
                    .str(": ")
                    .put_display(&err)
            })
        })?;
        parse_task_value(arena, &root)
    }

    fn parse_task_value<'a>(
        arena: &Arena<'a>,
        root: &Value,
    ) -> Result<TaskFile<'a>, DagError<'a>> {
        let Value::Map(top) = root else {
            return Err(err_text(arena, |out| {
                out.str("top-level JSON value must be an object")
            }));
        };

        let mut unknown_top: FrameVec<'a, FrameString<'a>> = FrameVec::new();
        for (key, _) in top.iter() {
            if key != "version" && key != "tasks" {
                unknown_top.push(arena, FrameString::from_str_in(arena, key));
            }
        }
        if !unknown_top.is_empty() {
            unknown_top.as_mut_slice().sort_unstable();
            return Err(err_text(arena, |out| {
                out.str("unknown top-level field(s): ");
                join_frame_strings(out, unknown_top.as_slice(), ", ");
                out
            }));
        }

        let version = match top.get("version") {
            Some(Value::Int(n)) if n.as_u64() == Some(1) => 1u64,
            _ => {
                return Err(err_text(arena, |out| {
                    out.str("unsupported or missing version (expected 1)")
                }));
            }
        };

        let Some(Value::List(raw_tasks)) = top.get("tasks") else {
            return Err(err_text(arena, |out| out.str("'tasks' must be a list")));
        };

        let mut tasks = FrameVec::with_capacity_in(arena, raw_tasks.len());
        let mut seen_ids: FrameSortedSet<'a, FrameString<'a>> = FrameSortedSet::new();

        for (idx, raw_task) in raw_tasks.iter().enumerate() {
            let task = parse_one_task(arena, raw_task, idx)?;
            if !seen_ids.insert(arena, FrameString::from_str_in(arena, task.id.as_str())) {
                return Err(err_text(arena, |out| {
                    out.str("duplicate task id: '").str(task.id.as_str()).byte(b'\'')
                }));
            }
            tasks.push(arena, task);
        }

        let file = TaskFile { version, tasks };
        let _topo = validate_dag(arena, &file)?;
        Ok(file)
    }

    fn parse_one_task<'a>(
        arena: &Arena<'a>,
        raw: &Value,
        idx: usize,
    ) -> Result<Task<'a>, DagError<'a>> {
        let Value::Map(obj) = raw else {
            return Err(err_text(arena, |out| {
                out.str("tasks[").int(idx).str("] must be an object")
            }));
        };

        let tid_hint = match obj.get("id") {
            Some(Value::Text(s)) => FrameString::from_str_in(arena, s.as_str()),
            _ => frame_text_in(arena, |out| out.str("index ").int(idx)),
        };

        let mut unknown: FrameVec<'a, FrameString<'a>> = FrameVec::new();
        for (key, _) in obj.iter() {
            if !ALLOWED_FIELDS.contains(&key) {
                unknown.push(arena, FrameString::from_str_in(arena, key));
            }
        }
        if !unknown.is_empty() {
            unknown.as_mut_slice().sort_unstable();
            return Err(err_text(arena, |out| {
                out.str("task '")
                    .str(tid_hint.as_str())
                    .str("' has unknown field(s): ");
                join_frame_strings(out, unknown.as_slice(), ", ");
                out
            }));
        }

        let mut missing: FrameVec<'a, &'static str> = FrameVec::new();
        for &req in REQUIRED_FIELDS.iter() {
            if !obj.contains_key(req) {
                missing.push(arena, req);
            }
        }
        if !missing.is_empty() {
            return Err(err_text(arena, |out| {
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

        let id = match obj.get("id") {
            Some(Value::Text(s)) if is_valid_id(s.as_str()) => {
                FrameString::from_str_in(arena, s.as_str())
            }
            _ => {
                return Err(err_text(arena, |out| {
                    out.str("tasks[")
                        .int(idx)
                        .str("].id must be non-empty kebab-case")
                }));
            }
        };

        let title = match obj.get("title") {
            Some(Value::Text(s)) if !s.as_str().trim().is_empty() => {
                FrameString::from_str_in(arena, s.as_str())
            }
            _ => {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(id.as_str())
                        .str("': 'title' must be a non-empty string")
                }));
            }
        };

        let status = match obj.get("status") {
            Some(Value::Text(s)) => match Status::parse(s.as_str()) {
                Some(st) => st,
                None => {
                    return Err(err_text(arena, |out| {
                        out.str("task '")
                            .str(id.as_str())
                            .str("': invalid status '")
                            .str(s.as_str())
                            .str("' (expected one of pending, in_progress, staged, done, blocked)")
                    }));
                }
            },
            _ => {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(id.as_str())
                        .str("': 'status' must be a valid status string")
                }));
            }
        };

        let priority = match obj.get("priority") {
            Some(Value::Int(n)) => match n.as_u64() {
                Some(p) => p,
                None => {
                    return Err(err_text(arena, |out| {
                        out.str("task '")
                            .str(id.as_str())
                            .str("': 'priority' must be a non-negative integer")
                    }));
                }
            },
            _ => {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(id.as_str())
                        .str("': 'priority' must be a non-negative integer")
                }));
            }
        };

        let deps = parse_deps_list(arena, obj.get("deps"), id.as_str())?;
        let touches = parse_touches_list(arena, obj.get("touches"), id.as_str())?;

        let owner = parse_opt_str(arena, obj.get("owner"), id.as_str(), "owner", false)?;
        let branch = parse_opt_str(arena, obj.get("branch"), id.as_str(), "branch", false)?;
        let commit = parse_opt_str(arena, obj.get("commit"), id.as_str(), "commit", false)?;
        let notes = parse_opt_str(arena, obj.get("notes"), id.as_str(), "notes", true)?;

        let pr = match obj.get("pr") {
            None | Some(Value::Null) => None,
            Some(Value::Int(n)) => match n.as_u64() {
                Some(v) => Some(v),
                None => {
                    return Err(err_text(arena, |out| {
                        out.str("task '")
                            .str(id.as_str())
                            .str("': 'pr' must be a non-negative integer")
                    }));
                }
            },
            Some(_) => {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(id.as_str())
                        .str("': 'pr' must be a non-negative integer")
                }));
            }
        };

        Ok(Task {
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

    fn parse_deps_list<'a>(
        arena: &Arena<'a>,
        val: Option<&Value>,
        tid: &str,
    ) -> Result<FrameVec<'a, FrameString<'a>>, DagError<'a>> {
        let Some(Value::List(items)) = val else {
            return Err(err_text(arena, |out| {
                out.str("task '")
                    .str(tid)
                    .str("': 'deps' must be a list of non-empty strings")
            }));
        };
        let mut out = FrameVec::with_capacity_in(arena, items.len());
        let mut seen: FrameSortedSet<'a, FrameString<'a>> = FrameSortedSet::new();
        for item in items.iter() {
            let Value::Text(s) = item else {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(tid)
                        .str("': 'deps' must be a list of non-empty strings")
                }));
            };
            if s.as_str().is_empty() {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(tid)
                        .str("': 'deps' must be a list of non-empty strings")
                }));
            }
            if !seen.insert(arena, FrameString::from_str_in(arena, s.as_str())) {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(tid)
                        .str("': 'deps' contains duplicate entries")
                }));
            }
            out.push(arena, FrameString::from_str_in(arena, s.as_str()));
        }
        Ok(out)
    }

    fn parse_touches_list<'a>(
        arena: &Arena<'a>,
        val: Option<&Value>,
        tid: &str,
    ) -> Result<FrameVec<'a, FrameString<'a>>, DagError<'a>> {
        let Some(Value::List(items)) = val else {
            return Err(err_text(arena, |out| {
                out.str("task '")
                    .str(tid)
                    .str("': 'touches' must be a list of non-empty path strings")
            }));
        };
        let mut out = FrameVec::with_capacity_in(arena, items.len());
        for item in items.iter() {
            let Value::Text(s) = item else {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(tid)
                        .str("': 'touches' must be a list of non-empty path strings")
                }));
            };
            if s.as_str().trim().is_empty() {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(tid)
                        .str("': 'touches' must be a list of non-empty path strings")
                }));
            }
            out.push(arena, FrameString::from_str_in(arena, s.as_str()));
        }
        Ok(out)
    }

    fn parse_opt_str<'a>(
        arena: &Arena<'a>,
        val: Option<&Value>,
        tid: &str,
        field: &str,
        allow_empty: bool,
    ) -> Result<Option<FrameString<'a>>, DagError<'a>> {
        match val {
            None | Some(Value::Null) => Ok(None),
            Some(Value::Text(s)) => {
                if !allow_empty && s.as_str().trim().is_empty() {
                    return Err(err_text(arena, |out| {
                        out.str("task '")
                            .str(tid)
                            .str("': '")
                            .str(field)
                            .str("' must not be empty")
                    }));
                }
                Ok(Some(FrameString::from_str_in(arena, s.as_str())))
            }
            Some(_) => Err(err_text(arena, |out| {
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
    pub(super) fn validate_dag<'a>(
        arena: &Arena<'a>,
        file: &TaskFile<'a>,
    ) -> Result<FrameVec<'a, FrameString<'a>>, DagError<'a>> {
        if file.version != 1 {
            return Err(err_text(arena, |out| {
                out.str("unsupported version ")
                    .int(file.version)
                    .str(" (expected 1)")
            }));
        }

        let n = file.tasks.len();
        let mut id_to_idx: FrameSortedMap<'a, FrameString<'a>, usize> = FrameSortedMap::new();

        for (idx, task) in file.tasks.iter().enumerate() {
            if !is_valid_id(task.id.as_str()) {
                return Err(err_text(arena, |out| {
                    out.str("task id must be non-empty kebab-case, got '")
                        .str(task.id.as_str())
                        .byte(b'\'')
                }));
            }
            if task.title.as_str().trim().is_empty() {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(task.id.as_str())
                        .str("': 'title' must be a non-empty string")
                }));
            }
            if id_to_idx.contains_key(task.id.as_str()) {
                return Err(err_text(arena, |out| {
                    out.str("duplicate task id: '").str(task.id.as_str()).byte(b'\'')
                }));
            }
            id_to_idx.insert(arena, FrameString::from_str_in(arena, task.id.as_str()), idx);
        }

        let mut in_degree: FrameVec<'a, usize> = FrameVec::with_capacity_in(arena, n);
        let mut dependents: FrameVec<'a, FrameVec<'a, usize>> =
            FrameVec::with_capacity_in(arena, n);
        let mut deps_idx: FrameVec<'a, FrameVec<'a, usize>> = FrameVec::with_capacity_in(arena, n);
        for _ in 0..n {
            in_degree.push(arena, 0);
            dependents.push(arena, FrameVec::new());
            deps_idx.push(arena, FrameVec::new());
        }

        for (idx, task) in file.tasks.iter().enumerate() {
            let mut seen_deps: FrameSortedSet<'a, FrameString<'a>> = FrameSortedSet::new();
            for dep in task.deps.iter() {
                if !seen_deps.insert(arena, FrameString::from_str_in(arena, dep.as_str())) {
                    return Err(err_text(arena, |out| {
                        out.str("task '")
                            .str(task.id.as_str())
                            .str("': 'deps' contains duplicate entries")
                    }));
                }
                if dep.as_str() == task.id.as_str() {
                    return Err(err_text(arena, |out| {
                        out.str("cycle detected (self-dependency): ")
                            .str(task.id.as_str())
                            .str(" -> ")
                            .str(task.id.as_str())
                    }));
                }
                let Some(&dep_i) = id_to_idx.get(dep.as_str()) else {
                    return Err(err_text(arena, |out| {
                        out.str("task '")
                            .str(task.id.as_str())
                            .str("' has dangling dependency '")
                            .str(dep.as_str())
                            .byte(b'\'')
                    }));
                };
                in_degree[idx] += 1;
                dependents[dep_i].push(arena, idx);
                deps_idx[idx].push(arena, dep_i);
            }
        }

        // Kahn topological sort with deterministic lexicographical tie-breaking by task id.
        let mut initial_zero: FrameVec<'a, usize> = FrameVec::new();
        for (idx, &deg) in in_degree.iter().enumerate() {
            if deg == 0 {
                initial_zero.push(arena, idx);
            }
        }
        initial_zero
            .as_mut_slice()
            .sort_unstable_by(|&a, &b| file.tasks[a].id.as_str().cmp(file.tasks[b].id.as_str()));

        let mut queue: FrameDeque<'a, usize> = FrameDeque::with_capacity_in(arena, n);
        for &idx in initial_zero.iter() {
            queue.push_back(arena, idx);
        }

        let mut topo: FrameVec<'a, FrameString<'a>> = FrameVec::with_capacity_in(arena, n);
        while let Some(node) = queue.pop_front() {
            topo.push(arena, FrameString::from_str_in(arena, file.tasks[node].id.as_str()));
            let mut newly_zero: FrameVec<'a, usize> = FrameVec::new();
            for &nxt in dependents[node].iter() {
                in_degree[nxt] -= 1;
                if in_degree[nxt] == 0 {
                    newly_zero.push(arena, nxt);
                }
            }
            newly_zero.as_mut_slice().sort_unstable_by(|&a, &b| {
                file.tasks[a].id.as_str().cmp(file.tasks[b].id.as_str())
            });
            for &nxt in newly_zero.iter() {
                queue.push_back(arena, nxt);
            }
        }

        if topo.len() != n {
            let cycle = find_cycle(arena, file, &in_degree, &deps_idx);
            return Err(err_text(arena, |out| {
                out.str("cycle detected in task DAG: ");
                join_frame_strings(out, cycle.as_slice(), " -> ");
                out
            }));
        }

        Ok(topo)
    }

    /// Finds a deterministic directed cycle `[a, b, ..., a]` among nodes with `in_degree > 0`.
    fn find_cycle<'a>(
        arena: &Arena<'a>,
        file: &TaskFile<'a>,
        in_degree: &[usize],
        deps_idx: &[FrameVec<'a, usize>],
    ) -> FrameVec<'a, FrameString<'a>> {
        let n = file.tasks.len();
        let mut remaining: FrameVec<'a, usize> = FrameVec::new();
        for (i, &deg) in in_degree.iter().enumerate() {
            if deg > 0 {
                remaining.push(arena, i);
            }
        }
        remaining
            .as_mut_slice()
            .sort_unstable_by(|&a, &b| file.tasks[a].id.as_str().cmp(file.tasks[b].id.as_str()));

        // 0 = unvisited, 1 = visiting, 2 = done
        let mut state: FrameVec<'a, u8> = FrameVec::with_capacity_in(arena, n);
        let mut pos_in_stack: FrameVec<'a, usize> = FrameVec::with_capacity_in(arena, n);
        for _ in 0..n {
            state.push(arena, 0);
            pos_in_stack.push(arena, 0);
        }

        struct FrameStep<'a> {
            node: usize,
            neighbors: FrameVec<'a, usize>,
            next_i: usize,
        }

        for &start in remaining.iter() {
            if state[start] != 0 {
                continue;
            }
            let mut dfs_stack: FrameVec<'a, FrameStep<'a>> = FrameVec::new();
            let mut path: FrameVec<'a, usize> = FrameVec::new();

            state[start] = 1;
            pos_in_stack[start] = 0;
            path.push(arena, start);
            dfs_stack.push(
                arena,
                FrameStep {
                    node: start,
                    neighbors: sorted_remaining_deps(arena, file, in_degree, &deps_idx[start]),
                    next_i: 0,
                },
            );

            while let Some(top) = dfs_stack.as_mut_slice().last_mut() {
                if top.next_i < top.neighbors.len() {
                    let nxt = top.neighbors[top.next_i];
                    top.next_i += 1;
                    if state[nxt] == 1 {
                        let cut = pos_in_stack[nxt];
                        let mut cycle = FrameVec::new();
                        for &node_i in &path.as_slice()[cut..] {
                            cycle.push(
                                arena,
                                FrameString::from_str_in(arena, file.tasks[node_i].id.as_str()),
                            );
                        }
                        cycle.push(
                            arena,
                            FrameString::from_str_in(arena, file.tasks[nxt].id.as_str()),
                        );
                        return cycle;
                    }
                    if state[nxt] == 0 {
                        state[nxt] = 1;
                        pos_in_stack[nxt] = path.len();
                        path.push(arena, nxt);
                        let neighbors =
                            sorted_remaining_deps(arena, file, in_degree, &deps_idx[nxt]);
                        dfs_stack.push(
                            arena,
                            FrameStep { node: nxt, neighbors, next_i: 0 },
                        );
                    }
                } else {
                    let finished = top.node;
                    let _ = dfs_stack.pop();
                    let _ = path.pop();
                    state[finished] = 2;
                }
            }
        }

        let mut fallback = FrameVec::with_capacity_in(arena, remaining.len());
        for &node_i in remaining.iter() {
            fallback.push(arena, FrameString::from_str_in(arena, file.tasks[node_i].id.as_str()));
        }
        fallback
    }

    fn sorted_remaining_deps<'a>(
        arena: &Arena<'a>,
        file: &TaskFile<'a>,
        in_degree: &[usize],
        deps: &[usize],
    ) -> FrameVec<'a, usize> {
        let mut out = FrameVec::new();
        for &d in deps {
            if in_degree[d] > 0 {
                out.push(arena, d);
            }
        }
        out.as_mut_slice()
            .sort_unstable_by(|&a, &b| file.tasks[a].id.as_str().cmp(file.tasks[b].id.as_str()));
        out
    }

    /// Sorts tasks by `id`, sorts/dedups `deps` and normalized `touches`, and strips empty optional strings.
    pub(super) fn canonicalize<'a>(arena: &Arena<'a>, file: &mut TaskFile<'a>) {
        file.version = 1;
        for task in file.tasks.as_mut_slice().iter_mut() {
            task.deps.as_mut_slice().sort_unstable();
            task.deps.dedup();

            let mut norm_touches = FrameVec::with_capacity_in(arena, task.touches.len());
            for path in task.touches.iter() {
                norm_touches.push(
                    arena,
                    FrameString::from_str_in(arena, norm_path_slice(path.as_str())),
                );
            }
            norm_touches.as_mut_slice().sort_unstable();
            norm_touches.dedup();
            task.touches = norm_touches;

            if task.owner.as_ref().is_some_and(|s| s.is_empty()) {
                task.owner = None;
            }
            if task.branch.as_ref().is_some_and(|s| s.is_empty()) {
                task.branch = None;
            }
            if task.commit.as_ref().is_some_and(|s| s.is_empty()) {
                task.commit = None;
            }
            if task.notes.as_ref().is_some_and(|s| s.is_empty()) {
                task.notes = None;
            }
        }
        file.tasks
            .as_mut_slice()
            .sort_unstable_by(|a, b| a.id.as_str().cmp(b.id.as_str()));
    }

    /// Computes ready tasks, maximal mutually file-disjoint parallel wave, and conflicts.
    pub(super) fn compute_ready<'a>(
        arena: &Arena<'a>,
        tasks: &[Task<'a>],
        include_staged_deps: bool,
    ) -> ReadyReport<'a> {
        let mut status_by_id: FrameSortedMap<'a, FrameString<'a>, Status> = FrameSortedMap::new();
        for task in tasks {
            status_by_id.insert(
                arena,
                FrameString::from_str_in(arena, task.id.as_str()),
                task.status,
            );
        }

        let mut in_progress: FrameVec<'a, Task<'a>> = FrameVec::new();
        let mut ready: FrameVec<'a, Task<'a>> = FrameVec::new();

        for task in tasks {
            if task.status == Status::InProgress {
                in_progress.push(arena, task.clone_in(arena));
            } else if task.status == Status::Pending {
                let all_satisfied = task.deps.iter().all(|dep| {
                    match status_by_id.get(dep.as_str()) {
                        Some(Status::Done) => true,
                        Some(Status::Staged) => include_staged_deps,
                        _ => false,
                    }
                });
                if all_satisfied {
                    ready.push(arena, task.clone_in(arena));
                }
            }
        }

        sort_tasks_by_priority_id(in_progress.as_mut_slice());
        sort_tasks_by_priority_id(ready.as_mut_slice());

        let mut parallel_wave: FrameVec<'a, Task<'a>> = FrameVec::new();
        let mut deferred_by_conflict: FrameVec<'a, DeferredTask<'a>> = FrameVec::new();

        for cand in ready.iter() {
            let mut conflicts: FrameVec<'a, FrameString<'a>> = FrameVec::new();
            for active in in_progress.iter() {
                if tasks_conflict(cand, active) {
                    conflicts.push(arena, FrameString::from_str_in(arena, active.id.as_str()));
                }
            }
            for chosen in parallel_wave.iter() {
                if tasks_conflict(cand, chosen) {
                    conflicts.push(arena, FrameString::from_str_in(arena, chosen.id.as_str()));
                }
            }
            if conflicts.is_empty() {
                parallel_wave.push(arena, cand.clone_in(arena));
            } else {
                deferred_by_conflict.push(
                    arena,
                    DeferredTask { task: cand.clone_in(arena), conflicts_with: conflicts },
                );
            }
        }

        ReadyReport {
            include_staged_deps,
            ready,
            parallel_wave,
            deferred_by_conflict,
        }
    }

    fn sort_tasks_by_priority_id(slice: &mut [Task<'_>]) {
        slice.sort_unstable_by(|a, b| {
            a.priority
                .cmp(&b.priority)
                .then_with(|| a.id.as_str().cmp(b.id.as_str()))
        });
    }

    /// Serializes a task into a canonical [`Value`] with exact field order matching `agents/tasks.json`.
    fn task_to_value(task: &Task<'_>) -> Value {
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
    pub(super) fn task_file_to_json<'a>(arena: &Arena<'a>, file: &TaskFile<'a>) -> FrameString<'a> {
        let mut root = json::map();
        root.put("version", Value::Int(Int::from_u64(file.version)));
        root.put(
            "tasks",
            json::list(file.tasks.iter().map(task_to_value)),
        );
        let rendered = json::to_string_pretty(&Value::Map(root));
        frame_text_in(arena, |out| out.str(rendered.as_str()).byte(b'\n'))
    }

    fn pretty_json_line<'a>(arena: &Arena<'a>, value: &Value) -> FrameString<'a> {
        let rendered = json::to_string_pretty(value);
        frame_text_in(arena, |out| out.str(rendered.as_str()).byte(b'\n'))
    }

    fn usize_to_u64(n: usize) -> u64 {
        u64::try_from(n).unwrap_or(u64::MAX)
    }

    fn deferred_to_value(item: &DeferredTask<'_>) -> Value {
        let mut obj = json::map();
        obj.put("task", task_to_value(&item.task));
        obj.put(
            "conflicts_with",
            json::list(item.conflicts_with.iter().map(|s| json::text(s.as_str()))),
        );
        Value::Map(obj)
    }

    fn join_frame_strings<P: TextPut + ?Sized>(
        out: &mut P,
        items: &[FrameString<'_>],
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
        task: &Task<'_>,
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
        match commit.char_indices().nth(10) {
            Some((end, _)) => &commit[..end],
            None => commit,
        }
    }

    pub(super) fn exec_check<'a>(
        arena: &Arena<'a>,
        file: &TaskFile<'a>,
        file_label: &str,
        format: OutputFormat,
    ) -> Result<CommandOutput<'a>, DagError<'a>> {
        let topo = validate_dag(arena, file)?;
        let mut counts = [0usize; 5];
        for task in file.tasks.iter() {
            counts[task.status.index()] += 1;
        }

        let stdout = match format {
            OutputFormat::Json => {
                let mut counts_map: Map = json::map();
                for st in ALL_STATUSES {
                    counts_map.put(st.as_str(), Value::Int(Int::from_u64(usize_to_u64(counts[st.index()]))));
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
                pretty_json_line(arena, &Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(arena, |out| {
                out.str("OK: ")
                    .int(file.tasks.len())
                    .str(" tasks, acyclic DAG (");
                let mut first = true;
                for st in STATUS_ORDER {
                    let count = counts[st.index()];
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

    pub(super) fn exec_ready<'a>(
        arena: &Arena<'a>,
        file: &TaskFile<'a>,
        include_staged_deps: bool,
        format: OutputFormat,
    ) -> CommandOutput<'a> {
        let info = compute_ready(arena, file.tasks.as_slice(), include_staged_deps);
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
                pretty_json_line(arena, &Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(arena, |out| {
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
                        let extra = frame_text_in(arena, |e| {
                            e.str("touches: ");
                            if task.touches.is_empty() {
                                e.str("(none)")
                            } else {
                                join_frame_strings(e, task.touches.as_slice(), ", ");
                                e
                            }
                        });
                        write_task_line(out, task, Some(extra.as_str()));
                    }
                }
                if !info.deferred_by_conflict.is_empty() {
                    out.str("Deferred by touches conflict:\n");
                    for item in info.deferred_by_conflict.iter() {
                        let extra = frame_text_in(arena, |e| {
                            e.str("conflicts with: ");
                            join_frame_strings(e, item.conflicts_with.as_slice(), ", ");
                            e
                        });
                        write_task_line(out, &item.task, Some(extra.as_str()));
                    }
                }
                out
            }),
        };

        CommandOutput { updated_file: None, stdout }
    }

    pub(super) fn exec_pop<'a>(
        arena: &Arena<'a>,
        file: &mut TaskFile<'a>,
        max: Option<u64>,
        owner: Option<&str>,
        branch: Option<&str>,
        include_staged_deps: bool,
        format: OutputFormat,
    ) -> Result<CommandOutput<'a>, DagError<'a>> {
        let info = compute_ready(arena, file.tasks.as_slice(), include_staged_deps);
        let limit = match max {
            Some(m) => usize::try_from(m).unwrap_or(usize::MAX),
            None => info.parallel_wave.len(),
        };
        let take_n = limit.min(info.parallel_wave.len());

        let mut popped_ids: FrameVec<'a, FrameString<'a>> = FrameVec::with_capacity_in(arena, take_n);
        for item in info.parallel_wave.as_slice().iter().take(take_n) {
            popped_ids.push(arena, FrameString::from_str_in(arena, item.id.as_str()));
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
                    task.owner = Some(FrameString::from_str_in(arena, o));
                }
                if let Some(b) = branch.filter(|s| !s.is_empty()) {
                    task.branch = Some(FrameString::from_str_in(arena, b));
                }
            }
        }

        canonicalize(arena, file);
        let _topo = validate_dag(arena, file)?;
        let updated_file = task_file_to_json(arena, file);

        let mut popped_canon: FrameVec<'a, Task<'a>> = FrameVec::with_capacity_in(arena, take_n);
        for popped_id in popped_ids.iter() {
            if let Some(task) = file
                .tasks
                .iter()
                .find(|t| t.id.as_str() == popped_id.as_str())
            {
                popped_canon.push(arena, task.clone_in(arena));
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
                pretty_json_line(arena, &Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(arena, |out| {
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

    pub(super) fn exec_add<'a>(
        arena: &Arena<'a>,
        file: &mut TaskFile<'a>,
        new_task: Task<'a>,
        format: OutputFormat,
    ) -> Result<CommandOutput<'a>, DagError<'a>> {
        for dep in new_task.deps.iter() {
            if dep.as_str().is_empty() {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(new_task.id.as_str())
                        .str("': 'deps' must not contain empty strings")
                }));
            }
        }
        for path in new_task.touches.iter() {
            if path.as_str().trim().is_empty() {
                return Err(err_text(arena, |out| {
                    out.str("task '")
                        .str(new_task.id.as_str())
                        .str("': 'touches' must not contain empty paths")
                }));
            }
        }
        let added_id = FrameString::from_str_in(arena, new_task.id.as_str());
        file.tasks.push(arena, new_task);
        let _topo = validate_dag(arena, file)?;
        canonicalize(arena, file);
        let updated_file = task_file_to_json(arena, file);

        let Some(added) = file
            .tasks
            .iter()
            .find(|t| t.id.as_str() == added_id.as_str())
        else {
            return Err(err_text(arena, |out| {
                out.str("internal error: added task missing after canonicalize")
            }));
        };

        let stdout = match format {
            OutputFormat::Json => {
                let mut res = json::map();
                res.put("added", task_to_value(added));
                pretty_json_line(arena, &Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(arena, |out| {
                out.str("Added task:\n");
                write_task_line(out, added, None);
                out
            }),
        };

        Ok(CommandOutput { updated_file: Some(updated_file), stdout })
    }

    pub(super) fn exec_stage<'a>(
        arena: &Arena<'a>,
        file: &mut TaskFile<'a>,
        id: &str,
        branch: &str,
        commit: &str,
        notes: Option<&str>,
        format: OutputFormat,
    ) -> Result<CommandOutput<'a>, DagError<'a>> {
        if branch.trim().is_empty() {
            return Err(err_text(arena, |out| {
                out.str("'branch' must not be empty for stage")
            }));
        }
        if commit.trim().is_empty() {
            return Err(err_text(arena, |out| {
                out.str("'commit' must not be empty for stage")
            }));
        }

        let before_report = compute_ready(arena, file.tasks.as_slice(), true);
        let mut before_ready: FrameSortedSet<'a, FrameString<'a>> = FrameSortedSet::new();
        for task in before_report.ready.iter() {
            before_ready.insert(arena, FrameString::from_str_in(arena, task.id.as_str()));
        }

        let Some(task) = file
            .tasks
            .as_mut_slice()
            .iter_mut()
            .find(|t| t.id.as_str() == id)
        else {
            return Err(err_text(arena, |out| {
                out.str("unknown task id: '").str(id).byte(b'\'')
            }));
        };

        task.status = Status::Staged;
        task.branch = Some(FrameString::from_str_in(arena, branch));
        task.commit = Some(FrameString::from_str_in(arena, commit));
        if let Some(n) = notes {
            task.notes = Some(FrameString::from_str_in(arena, n));
        }

        canonicalize(arena, file);
        let _topo = validate_dag(arena, file)?;
        let updated_file = task_file_to_json(arena, file);

        let after_info = compute_ready(arena, file.tasks.as_slice(), true);
        let mut newly_unlocked: FrameVec<'a, Task<'a>> = FrameVec::new();
        for item in after_info.ready.iter() {
            if !before_ready.contains(item.id.as_str()) {
                newly_unlocked.push(arena, item.clone_in(arena));
            }
        }

        let Some(staged_task) = file.tasks.iter().find(|t| t.id.as_str() == id) else {
            return Err(err_text(arena, |out| {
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
                pretty_json_line(arena, &Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(arena, |out| {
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

    pub(super) fn exec_done<'a>(
        arena: &Arena<'a>,
        file: &mut TaskFile<'a>,
        id: &str,
        pr: Option<u64>,
        commit: Option<&str>,
        notes: Option<&str>,
        format: OutputFormat,
    ) -> Result<CommandOutput<'a>, DagError<'a>> {
        let before_report = compute_ready(arena, file.tasks.as_slice(), false);
        let mut before_ready: FrameSortedSet<'a, FrameString<'a>> = FrameSortedSet::new();
        for task in before_report.ready.iter() {
            before_ready.insert(arena, FrameString::from_str_in(arena, task.id.as_str()));
        }

        let Some(task) = file
            .tasks
            .as_mut_slice()
            .iter_mut()
            .find(|t| t.id.as_str() == id)
        else {
            return Err(err_text(arena, |out| {
                out.str("unknown task id: '").str(id).byte(b'\'')
            }));
        };

        task.status = Status::Done;
        if let Some(pr_num) = pr {
            task.pr = Some(pr_num);
        }
        if let Some(c) = commit.filter(|s| !s.trim().is_empty()) {
            task.commit = Some(FrameString::from_str_in(arena, c));
        }
        if let Some(n) = notes {
            task.notes = Some(FrameString::from_str_in(arena, n));
        }

        canonicalize(arena, file);
        let _topo = validate_dag(arena, file)?;
        let updated_file = task_file_to_json(arena, file);

        let after_info = compute_ready(arena, file.tasks.as_slice(), false);
        let mut newly_unlocked: FrameVec<'a, Task<'a>> = FrameVec::new();
        for item in after_info.ready.iter() {
            if !before_ready.contains(item.id.as_str()) {
                newly_unlocked.push(arena, item.clone_in(arena));
            }
        }

        let Some(done_task) = file.tasks.iter().find(|t| t.id.as_str() == id) else {
            return Err(err_text(arena, |out| {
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
                pretty_json_line(arena, &Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(arena, |out| {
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

    pub(super) fn exec_status<'a>(
        arena: &Arena<'a>,
        file: &TaskFile<'a>,
        file_label: &str,
        format: OutputFormat,
    ) -> CommandOutput<'a> {
        let mut status_by_id: FrameSortedMap<'a, FrameString<'a>, Status> = FrameSortedMap::new();
        for task in file.tasks.iter() {
            status_by_id.insert(
                arena,
                FrameString::from_str_in(arena, task.id.as_str()),
                task.status,
            );
        }

        let mut grouped: [FrameVec<'a, Task<'a>>; 5] = [
            FrameVec::new(),
            FrameVec::new(),
            FrameVec::new(),
            FrameVec::new(),
            FrameVec::new(),
        ];
        for task in file.tasks.iter() {
            grouped[task.status.index()].push(arena, task.clone_in(arena));
        }
        for bucket in &mut grouped {
            sort_tasks_by_priority_id(bucket.as_mut_slice());
        }

        let ready_strict = compute_ready(arena, file.tasks.as_slice(), false);
        let ready_staged = compute_ready(arena, file.tasks.as_slice(), true);

        let stdout = match format {
            OutputFormat::Json => {
                let mut counts_map = json::map();
                let mut by_status_map = json::map();
                for st in STATUS_ORDER {
                    let items = &grouped[st.index()];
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
                pretty_json_line(arena, &Value::Map(res))
            }
            OutputFormat::Text => frame_text_in(arena, |out| {
                out.str("DAG Task Queue (")
                    .int(file.tasks.len())
                    .str(" total) - ");
                for (i, st) in STATUS_ORDER.iter().enumerate() {
                    if i > 0 {
                        out.str(" | ");
                    }
                    out.str(st.as_str())
                        .str(": ")
                        .int(grouped[st.index()].len());
                }
                out.byte(b'\n');

                for st in STATUS_ORDER {
                    let items = &grouped[st.index()];
                    if items.is_empty() {
                        continue;
                    }
                    out.byte(b'\n')
                        .str(st.upper_str())
                        .str(" (")
                        .int(items.len())
                        .str("):\n");
                    for task in items.iter() {
                        if st == Status::Pending && !task.deps.is_empty() {
                            let mut unmet: FrameVec<'a, FrameString<'a>> = FrameVec::new();
                            for dep in task.deps.iter() {
                                if status_by_id.get(dep.as_str()) != Some(&Status::Done) {
                                    unmet.push(arena, FrameString::from_str_in(arena, dep.as_str()));
                                }
                            }
                            if unmet.is_empty() {
                                write_task_line(out, task, Some("READY"));
                            } else {
                                let extra = frame_text_in(arena, |e| {
                                    e.str("waiting on: ");
                                    join_frame_strings(e, unmet.as_slice(), ", ");
                                    e
                                });
                                write_task_line(out, task, Some(extra.as_str()));
                            }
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

        CommandOutput { updated_file: None, stdout }
    }

    /// Formats a typed JSON error reply for `--format json` or stderr text.
    pub(super) fn render_error<'a>(
        arena: &Arena<'a>,
        message: &str,
        format: OutputFormat,
    ) -> FrameString<'a> {
        match format {
            OutputFormat::Json => {
                let mut res = json::map();
                res.put("ok", Value::Bool(false));
                res.put("error", json::text(message));
                pretty_json_line(arena, &Value::Map(res))
            }
            OutputFormat::Text => {
                frame_text_in(arena, |out| out.str("tasks: ").str(message).byte(b'\n'))
            }
        }
    }

    /// Validates and builds the RPC URL `<endpoint>/v1/tasks/rpc` for remote coordinator mode.
    pub(super) fn remote_rpc_url<'a>(
        arena: &Arena<'a>,
        endpoint: &str,
    ) -> Result<FrameString<'a>, DagError<'a>> {
        let trimmed = endpoint.trim();
        let valid_scheme = trimmed.starts_with("https://") || trimmed.starts_with("http://");
        if !valid_scheme {
            return Err(err_text(arena, |out| {
                out.str("invalid endpoint '")
                    .str(trimmed)
                    .str("': expected http:// or https:// URL")
            }));
        }
        let base = trimmed.trim_end_matches('/');
        if base == "https:" || base == "http:" || base == "https:/" || base == "http:/" {
            return Err(err_text(arena, |out| {
                out.str("invalid endpoint '")
                    .str(trimmed)
                    .str("': missing host")
            }));
        }
        Ok(frame_text_in(arena, |out| out.str(base).str("/v1/tasks/rpc")))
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
        Some(_) => {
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
    let _ = out.write_all(bytes);
}

fn write_stderr(bytes: &[u8]) {
    let mut err = std::io::stderr().lock();
    let _ = err.write_all(bytes);
}

fn resolve_tasks_path(args: &RequestArgs) -> PathBuf {
    if let Some(ref explicit) = args.file {
        return PathBuf::from(explicit);
    }
    Path::new(&args.root).join("agents").join("tasks.json")
}

/// Atomic file write: sibling temp file + `sync_all` + `rename` (cleans up temp on error).
fn save_atomic<'a>(
    arena: &Arena<'a>,
    path: &Path,
    payload: &str,
) -> Result<(), dag::DagError<'a>> {
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    if let Err(err) = std::fs::create_dir_all(parent) {
        return Err(dag::DagError::of(frame_text_in(arena, |out| {
            out.str("cannot create directory for ")
                .str(&path.to_string_lossy())
                .str(": ")
                .put_display(&err)
        })));
    }

    let pid = std::process::id();
    let mut chosen_tmp: Option<(PathBuf, std::fs::File)> = None;
    for attempt in 0u32..64 {
        let name = frame_text_in(arena, |out| {
            out.str(".tasks.")
                .int(pid)
                .byte(b'.')
                .int(attempt)
                .str(".tmp")
        });
        let candidate = parent.join(name.as_str());
        match OpenOptions::new().write(true).create_new(true).open(&candidate) {
            Ok(file) => {
                chosen_tmp = Some((candidate, file));
                break;
            }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(err) => {
                return Err(dag::DagError::of(frame_text_in(arena, |out| {
                    out.str("cannot create temp file ")
                        .str(&candidate.to_string_lossy())
                        .str(": ")
                        .put_display(&err)
                })));
            }
        }
    }

    let Some((tmp_path, mut tmp_file)) = chosen_tmp else {
        return Err(dag::DagError::of(frame_text_in(arena, |out| {
            out.str("exhausted temp file names next to ")
                .str(&path.to_string_lossy())
        })));
    };

    let write_res = tmp_file
        .write_all(payload.as_bytes())
        .and_then(|()| tmp_file.sync_all());
    drop(tmp_file);

    if let Err(err) = write_res {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(dag::DagError::of(frame_text_in(arena, |out| {
            out.str("cannot write temp file ")
                .str(&tmp_path.to_string_lossy())
                .str(": ")
                .put_display(&err)
        })));
    }

    if let Err(err) = std::fs::rename(&tmp_path, path) {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(dag::DagError::of(frame_text_in(arena, |out| {
            out.str("cannot rename ")
                .str(&tmp_path.to_string_lossy())
                .str(" -> ")
                .str(&path.to_string_lossy())
                .str(": ")
                .put_display(&err)
        })));
    }

    Ok(())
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
fn run_remote<'a>(
    arena: &Arena<'a>,
    endpoint: &str,
    args: &RequestArgs,
) -> Result<FrameString<'a>, dag::DagError<'a>> {
    let url = dag::remote_rpc_url(arena, endpoint)?;
    let body = build_remote_payload(args);
    let argv = [
        "curl",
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
            dag::DagError::of(frame_text_in(arena, |out| {
                out.str("remote coordinator request to ")
                    .str(url.as_str())
                    .str(" failed to start: ")
                    .str(&err)
            }))
        })?;
    let Some(ran) = ran_opt else {
        return Err(dag::DagError::of(frame_text_in(arena, |out| {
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
        return Err(dag::DagError::of(frame_text_in(arena, |out| {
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
    Ok(frame_text_in(arena, |out| {
        out.str(stdout_text.as_str());
        if !stdout_text.ends_with('\n') {
            out.byte(b'\n');
        }
        out
    }))
}

fn require_arg<'a, 's>(
    arena: &Arena<'a>,
    val: Option<&'s str>,
    field: &str,
    command: &str,
) -> Result<&'s str, dag::DagError<'a>> {
    match val {
        Some(s) if !s.trim().is_empty() => Ok(s),
        _ => Err(dag::DagError::of(frame_text_in(arena, |out| {
            out.str("field '")
                .str(field)
                .str("' is required for command '")
                .str(command)
                .byte(b'\'')
        }))),
    }
}

fn run_local<'a>(
    arena: &Arena<'a>,
    path: &Path,
    args: &RequestArgs,
) -> Result<FrameString<'a>, dag::DagError<'a>> {
    let path_label = path.to_string_lossy();
    let raw = std::fs::read_to_string(path).map_err(|err| {
        dag::DagError::of(frame_text_in(arena, |out| {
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

    let mut file = dag::parse_task_file(arena, &raw, &path_label)?;

    let outcome = match args.command.as_str() {
        "check" => dag::exec_check(arena, &file, &path_label, args.format)?,
        "ready" => dag::exec_ready(arena, &file, args.include_staged_deps, args.format),
        "pop" => dag::exec_pop(
            arena,
            &mut file,
            args.max,
            args.owner.as_deref(),
            args.branch.as_deref(),
            args.include_staged_deps,
            args.format,
        )?,
        "add" => {
            let id = require_arg(arena, args.id.as_deref(), "id", "add")?;
            let title = require_arg(arena, args.title.as_deref(), "title", "add")?;
            let status = match args.status.as_deref() {
                Some(raw_st) => dag::Status::parse(raw_st).ok_or_else(|| {
                    dag::DagError::of(frame_text_in(arena, |out| {
                        out.str("invalid status '").str(raw_st).byte(b'\'')
                    }))
                })?,
                None => dag::Status::Pending,
            };
            let priority = args.priority.unwrap_or(1);
            let mut deps = blaze_own::FrameVec::with_capacity_in(arena, args.deps.len());
            for d in &args.deps {
                deps.push(arena, FrameString::from_str_in(arena, d.as_str()));
            }
            let mut touches = blaze_own::FrameVec::with_capacity_in(arena, args.touches.len());
            for p in &args.touches {
                touches.push(arena, FrameString::from_str_in(arena, p.as_str()));
            }
            let new_task = dag::Task {
                id: FrameString::from_str_in(arena, id),
                title: FrameString::from_str_in(arena, title),
                status,
                priority,
                deps,
                touches,
                owner: args
                    .owner
                    .as_deref()
                    .map(|s| FrameString::from_str_in(arena, s)),
                branch: args
                    .branch
                    .as_deref()
                    .map(|s| FrameString::from_str_in(arena, s)),
                commit: args
                    .commit
                    .as_deref()
                    .map(|s| FrameString::from_str_in(arena, s)),
                pr: args.pr,
                notes: args
                    .notes
                    .as_deref()
                    .map(|s| FrameString::from_str_in(arena, s)),
            };
            dag::exec_add(arena, &mut file, new_task, args.format)?
        }
        "stage" => {
            let id = require_arg(arena, args.id.as_deref(), "id", "stage")?;
            let branch = require_arg(arena, args.branch.as_deref(), "branch", "stage")?;
            let commit = require_arg(arena, args.commit.as_deref(), "commit", "stage")?;
            dag::exec_stage(
                arena,
                &mut file,
                id,
                branch,
                commit,
                args.notes.as_deref(),
                args.format,
            )?
        }
        "done" => {
            let id = require_arg(arena, args.id.as_deref(), "id", "done")?;
            dag::exec_done(
                arena,
                &mut file,
                id,
                args.pr,
                args.commit.as_deref(),
                args.notes.as_deref(),
                args.format,
            )?
        }
        "status" => dag::exec_status(arena, &file, &path_label, args.format),
        other => {
            return Err(dag::DagError::of(frame_text_in(arena, |out| {
                out.str("unknown command '").str(other).byte(b'\'')
            })));
        }
    };

    if let Some(ref updated) = outcome.updated_file {
        save_atomic(arena, path, updated.as_str())?;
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
    let arena = frame.arena();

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
        Some(endpoint) => run_remote(&arena, endpoint, args),
        None => {
            let path = resolve_tasks_path(args);
            run_local(&arena, &path, args)
        }
    };

    match result {
        Ok(stdout) => {
            write_stdout(stdout.as_bytes());
            0
        }
        Err(err) => {
            let rendered = dag::render_error(&arena, err.message.as_str(), args.format);
            match args.format {
                OutputFormat::Json => write_stdout(rendered.as_bytes()),
                OutputFormat::Text => write_stderr(rendered.as_bytes()),
            }
            1
        }
    }
}

/// Runs the full self-test suite (invoked both by `selftest` and `#[cfg(test)]`).
fn run_all_checks() {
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
}

fn check_ok(cond: bool, msg: &str) {
    blaze_script::expect(SCRIPT, cond, msg);
}

fn make_frame() -> Frame {
    Frame::new(Tag::Other).unwrap_or_else(|_| blaze_script::fail(SCRIPT, "frame allocation failed"))
}

fn make_test_task<'a>(
    arena: &Arena<'a>,
    id: &str,
    status: dag::Status,
    priority: u64,
    deps: &[&str],
    touches: &[&str],
) -> dag::Task<'a> {
    let mut dep_vec = blaze_own::FrameVec::new();
    for &d in deps {
        dep_vec.push(arena, FrameString::from_str_in(arena, d));
    }
    let mut touch_vec = blaze_own::FrameVec::new();
    for &t in touches {
        touch_vec.push(arena, FrameString::from_str_in(arena, t));
    }
    let title = frame_text_in(arena, |out| out.str("Task ").str(id));
    dag::Task {
        id: FrameString::from_str_in(arena, id),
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

fn check_cycle_detection_reports_exact_cycle() {
    let frame = make_frame();
    let arena = frame.arena();
    let mut tasks = blaze_own::FrameVec::new();
    tasks.push(&arena, make_test_task(&arena, "alpha", dag::Status::Pending, 1, &["gamma"], &["crates/a/"]));
    tasks.push(&arena, make_test_task(&arena, "beta", dag::Status::Pending, 1, &["alpha"], &["crates/b/"]));
    tasks.push(&arena, make_test_task(&arena, "gamma", dag::Status::Pending, 1, &["beta"], &["crates/c/"]));
    tasks.push(&arena, make_test_task(&arena, "root", dag::Status::Pending, 0, &[], &["crates/r/"]));
    let file = dag::TaskFile { version: 1, tasks };

    let err = match dag::validate_dag(&arena, &file) {
        Err(e) => e,
        Ok(_) => blaze_script::fail(SCRIPT, "expected 3-node cycle to be rejected"),
    };
    let msg = err.message.as_str();
    check_ok(msg.contains("cycle detected"), "cycle error mentions cycle detected");
    check_ok(
        msg.contains("alpha") && msg.contains("beta") && msg.contains("gamma"),
        "cycle error names all cycle nodes",
    );
}

fn check_self_dependency_cycle_rejected() {
    let frame = make_frame();
    let arena = frame.arena();
    let mut tasks = blaze_own::FrameVec::new();
    tasks.push(
        &arena,
        make_test_task(&arena, "self-loop", dag::Status::Pending, 1, &["self-loop"], &["crates/s/"]),
    );
    let file = dag::TaskFile { version: 1, tasks };
    let err = match dag::validate_dag(&arena, &file) {
        Err(e) => e,
        Ok(_) => blaze_script::fail(SCRIPT, "expected self-loop to be rejected"),
    };
    check_ok(
        err.message.as_str().contains("self-loop -> self-loop"),
        "self-dependency error names self-loop -> self-loop",
    );
}

fn check_dangling_dependency_rejected() {
    let frame = make_frame();
    let arena = frame.arena();
    let mut tasks = blaze_own::FrameVec::new();
    tasks.push(
        &arena,
        make_test_task(&arena, "child", dag::Status::Pending, 1, &["does-not-exist"], &["crates/c/"]),
    );
    let file = dag::TaskFile { version: 1, tasks };
    let err = match dag::validate_dag(&arena, &file) {
        Err(e) => e,
        Ok(_) => blaze_script::fail(SCRIPT, "expected dangling dep to be rejected"),
    };
    let msg = err.message.as_str();
    check_ok(
        msg.contains("dangling dependency") && msg.contains("does-not-exist"),
        "dangling dep error names missing dependency",
    );
}

fn check_duplicate_id_and_unknown_field_rejected() {
    let frame = make_frame();
    let arena = frame.arena();
    let dup_json = r#"{
  "version": 1,
  "tasks": [
    {"id": "dup", "title": "A", "status": "pending", "priority": 1, "deps": [], "touches": ["a/"]},
    {"id": "dup", "title": "B", "status": "pending", "priority": 1, "deps": [], "touches": ["b/"]}
  ]
}"#;
    let dup_err = dag::parse_task_file(&arena, dup_json, "mem");
    check_ok(dup_err.is_err(), "duplicate task id rejected");

    let unknown_field_json = r#"{
  "version": 1,
  "tasks": [
    {"id": "ok", "title": "A", "status": "pending", "priority": 1, "deps": [], "touches": ["a/"], "bogus": 123}
  ]
}"#;
    let unknown_err = dag::parse_task_file(&arena, unknown_field_json, "mem");
    check_ok(unknown_err.is_err(), "unknown task field rejected");

    let unknown_top_json = r#"{"version": 1, "tasks": [], "extra": true}"#;
    check_ok(
        dag::parse_task_file(&arena, unknown_top_json, "mem").is_err(),
        "unknown top-level field rejected",
    );

    let bad_id_json = r#"{
  "version": 1,
  "tasks": [
    {"id": "Not_Kebab", "title": "A", "status": "pending", "priority": 1, "deps": [], "touches": []}
  ]
}"#;
    check_ok(
        dag::parse_task_file(&arena, bad_id_json, "mem").is_err(),
        "non-kebab-case id rejected",
    );
}

fn check_paths_conflict_prefix_star_and_boundaries() {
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
    let arena = frame.arena();
    let mut tasks = blaze_own::FrameVec::new();
    let mut active = make_test_task(
        &arena,
        "active-worker",
        dag::Status::InProgress,
        0,
        &[],
        &["crates/blaze-cli/src/build/"],
    );
    active.owner = Some(FrameString::from_str_in(&arena, "agent-1"));
    tasks.push(&arena, active);
    tasks.push(
        &arena,
        make_test_task(
            &arena,
            "blocked-by-active",
            dag::Status::Pending,
            0,
            &[],
            &["crates/blaze-cli/src/build/lto.rs"],
        ),
    );
    tasks.push(
        &arena,
        make_test_task(&arena, "win-a", dag::Status::Pending, 0, &[], &["crates/blaze-fetch/src/"]),
    );
    tasks.push(
        &arena,
        make_test_task(
            &arena,
            "conflict-with-win-a",
            dag::Status::Pending,
            1,
            &[],
            &["crates/blaze-fetch/src/remote_cas.rs"],
        ),
    );
    tasks.push(
        &arena,
        make_test_task(&arena, "win-b", dag::Status::Pending, 1, &[], &["crates/blaze-emit/src/"]),
    );
    tasks.push(
        &arena,
        make_test_task(&arena, "star-barrier", dag::Status::Pending, 2, &[], &["*"]),
    );

    let mut file = dag::TaskFile { version: 1, tasks };
    let ready = dag::compute_ready(&arena, file.tasks.as_slice(), false);
    check_ok(ready.parallel_wave.len() == 2, "parallel wave picks exactly 2 disjoint tasks");
    check_ok(ready.parallel_wave[0].id.as_str() == "win-a", "first wave task is win-a");
    check_ok(ready.parallel_wave[1].id.as_str() == "win-b", "second wave task is win-b");
    check_ok(ready.deferred_by_conflict.len() == 3, "3 tasks deferred by conflict");

    let popped1 = dag::exec_pop(
        &arena,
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

    let popped2 = dag::exec_pop(&arena, &mut file, None, None, None, false, OutputFormat::Json)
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

fn check_kahn_forward_wake_and_round_trip() {
    let frame = make_frame();
    let arena = frame.arena();
    let mut tasks = blaze_own::FrameVec::new();
    tasks.push(
        &arena,
        make_test_task(&arena, "step-1", dag::Status::Pending, 0, &[], &["crates/a/"]),
    );
    let mut file = dag::TaskFile { version: 1, tasks };

    let _ = dag::exec_add(
        &arena,
        &mut file,
        make_test_task(&arena, "step-2", dag::Status::Pending, 0, &["step-1"], &["crates/b/"]),
        OutputFormat::Json,
    )
    .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
    let _ = dag::exec_add(
        &arena,
        &mut file,
        make_test_task(&arena, "step-3", dag::Status::Pending, 1, &["step-2"], &["crates/c/"]),
        OutputFormat::Json,
    )
    .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));

    let _ = dag::exec_pop(
        &arena,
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
        &arena,
        &mut file,
        "step-1",
        "feat/step-1",
        "abc1234567",
        Some("unit tests green"),
        OutputFormat::Json,
    )
    .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
    check_ok(
        staged.stdout.as_str().contains("\"step-2\""),
        "staging step-1 unlocks step-2 under staged deps",
    );

    let strict_ready = dag::compute_ready(&arena, file.tasks.as_slice(), false);
    check_ok(strict_ready.ready.is_empty(), "strict ready empty while step-1 is only staged");

    let staged_ready = dag::compute_ready(&arena, file.tasks.as_slice(), true);
    check_ok(
        staged_ready.parallel_wave.len() == 1 && staged_ready.parallel_wave[0].id.as_str() == "step-2",
        "staged ready includes step-2",
    );

    // Done step-1 -> Kahn forward-wakes step-2 and NOT step-3.
    let done = dag::exec_done(
        &arena,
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
    if let Value::Map(ref item) = unlocked[0] {
        check_ok(
            matches!(item.get("id"), Some(Value::Text(s)) if s.as_str() == "step-2"),
            "done step-1 wakes step-2 (not step-3)",
        );
    } else {
        blaze_script::fail(SCRIPT, "newly_unlocked[0] is object");
    }

    let check_out = dag::exec_check(&arena, &file, "mem", OutputFormat::Text)
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
    check_ok(check_out.stdout.as_str().starts_with("OK: 3 tasks"), "check text summary");

    let status_out = dag::exec_status(&arena, &file, "mem", OutputFormat::Text);
    check_ok(
        status_out.stdout.as_str().contains("DAG Task Queue (3 total)"),
        "status text summary",
    );
}

fn check_add_cycle_rejected_without_mutating_file() {
    let tmp = blaze_script::TempDir::new("tasks-selftest-")
        .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "temp dir failed"));
    let path = tmp.path().join("tasks.json");
    let initial = "{\n  \"version\": 1,\n  \"tasks\": [\n    {\n      \"id\": \"base\",\n      \"title\": \"Base\",\n      \"status\": \"pending\",\n      \"priority\": 1,\n      \"deps\": [],\n      \"touches\": [\n        \"crates/base/\"\n      ]\n    }\n  ]\n}\n";
    std::fs::write(&path, initial)
        .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "write temp tasks.json"));

    let frame = make_frame();
    let arena = frame.arena();
    let bad_req = RequestArgs {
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
    let res = run_local(&arena, &path, &bad_req);
    check_ok(res.is_err(), "adding self-cycle task fails");
    let after = std::fs::read_to_string(&path)
        .unwrap_or_else(|_| blaze_script::fail(SCRIPT, "read temp tasks.json"));
    check_ok(after == initial, "rejected add leaves file untouched byte-for-byte");
}

fn check_canonical_round_trip_serialization() {
    let frame = make_frame();
    let arena = frame.arena();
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
    let mut parsed = dag::parse_task_file(&arena, messy, "messy")
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
    dag::canonicalize(&arena, &mut parsed);
    let canon1 = dag::task_file_to_json(&arena, &parsed);
    let mut reparsed = dag::parse_task_file(&arena, canon1.as_str(), "canon1")
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
    dag::canonicalize(&arena, &mut reparsed);
    let canon2 = dag::task_file_to_json(&arena, &reparsed);
    check_ok(canon1.as_str() == canon2.as_str(), "canonical JSON round-trips byte-identically");
    check_ok(reparsed.tasks[0].id.as_str() == "alpha", "tasks sorted by id");
    check_ok(reparsed.tasks[1].notes.is_none(), "empty notes stripped on canonicalize");
    check_ok(
        reparsed.tasks[1].touches.len() == 2
            && reparsed.tasks[1].touches[0].as_str() == "crates/a/"
            && reparsed.tasks[1].touches[1].as_str() == "crates/z/",
        "touches normalized, sorted, and deduplicated",
    );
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
    let arena = frame.arena();
    let url = dag::remote_rpc_url(&arena, "https://tasks.ix.dev/")
        .unwrap_or_else(|e| blaze_script::fail(SCRIPT, e.message.as_str()));
    check_ok(
        url.as_str() == "https://tasks.ix.dev/v1/tasks/rpc",
        "remote RPC URL trims trailing slash cleanly",
    );
    check_ok(
        dag::remote_rpc_url(&arena, "ftp://tasks.ix.dev").is_err(),
        "non-http(s) endpoint refused",
    );
}

fn main() {
    // Capture ambient BLAZE_TASKS_URL once at the process boundary (Rule 75).
    let config = DriverConfig {
        env_endpoint: std::env::var("BLAZE_TASKS_URL").ok().filter(|v| !v.trim().is_empty()),
    };

    let raw_args: Vec<String> = std::env::args().skip(1).collect();
    match raw_args.as_slice() {
        [one] if one == "selftest" => {
            run_all_checks();
            write_stdout(b"tasks selftest: ok\n");
        }
        [one] if one == "-h" || one == "--help" => {
            write_stdout(DOC.as_bytes());
        }
        [one] => {
            let parsed = input::parse::<RequestArgs>(one, SCRIPT);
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
    use super::*;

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
        let raw = std::fs::read_to_string(&live).expect("agents/tasks.json exists");
        let frame = make_frame();
        let arena = frame.arena();
        let mut parsed = dag::parse_task_file(&arena, &raw, "agents/tasks.json")
            .unwrap_or_else(|e| panic!("live agents/tasks.json invalid: {}", e.message.as_str()));
        dag::canonicalize(&arena, &mut parsed);
        let canon = dag::task_file_to_json(&arena, &parsed);
        assert_eq!(raw, canon.as_str(), "agents/tasks.json must be stored in canonical sorted JSON");
    }
}
