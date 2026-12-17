//! End-to-end sans-IO tests and `blaze-sim` property tests for `blaze-sh`.

#![cfg(test)]

use alloc::collections::BTreeMap;
use alloc::string::String as StdString;
use alloc::vec::Vec as StdVec;

use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
use blaze_sim::{Broken, Config, check};

use crate::{
    Answer, Bytes, DateTime, DirEntry, EngineState, ErrorKind, EvalOutcome, ExternalMode, ExternalResult,
    FileKind, FsOp, Machine, Nanos, ProcEntry, Request, RustEvalResult, Scoped, ShellError, Span, Step,
    StreamChunk, SysSnapshot, Value, highlight, is_incomplete,
};

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

#[track_caller]
fn ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("unexpected error: {error:?}"),
    }
}

#[track_caller]
fn err<T: core::fmt::Debug, E>(result: Result<T, E>) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("unexpected success: {value:?}"),
    }
}

#[track_caller]
fn some<T>(option: Option<T>) -> T {
    let Some(value) = option else { panic!("expected Some, got None") };
    value
}

#[test]
fn rust_raw_string_delimiters_keep_braces_inside_cell() {
    let hashes = "#".repeat(66);
    let src = alloc::format!("rust {{ r{hashes}\"a\" }}; echo hidden \"{hashes} }}");
    let tokens = ok(crate::lex::tokenize(&src, alloc()));
    let tokens = tokens.as_slice();
    assert_eq!(tokens.len(), 2);
    assert!(matches!(&tokens[0].kind, crate::lex::TokKind::RustCell(_)));
    assert_eq!(tokens[0].span.slice(&src), src.as_str());
}

#[test]
fn invalid_unicode_escape_has_whole_scalar_spans() {
    let src = r#""\🦀ok""#;
    let err = err(crate::lex::tokenize(src, alloc()));
    assert_eq!(err.span, Span::new(1, 6));
    let spans = highlight(src, alloc());
    let spans = spans.as_slice();
    assert_eq!(spans[1].kind, crate::lex::HighlightKind::Error);
    assert_eq!(spans[1].span, err.span);
    assert_eq!(spans[2].span.slice(src), "ok\"");
}

#[test]
fn unquoted_c1_control_has_a_whole_scalar_span() {
    let src = "echo \u{9b}31m";
    let err = err(crate::lex::tokenize(src, alloc()));
    assert_eq!(err.kind, ErrorKind::Lex);
    assert_eq!(err.span, Span::new(5, 7));
    assert!(highlight(src, alloc()).as_slice().iter().any(|s| {
        s.kind == crate::lex::HighlightKind::Error && s.span == err.span
    }));
}

#[test]
fn interpolation_shares_submission_budget() {
    use crate::lex::tokenize_with_limit;
    let src = r#""(1)(2)""#;
    assert!(tokenize_with_limit(src, 5, alloc()).is_ok());
    assert_eq!(err(tokenize_with_limit(src, 4, alloc())).kind, ErrorKind::Budget);
    assert_eq!(err(tokenize_with_limit(r#""()()""#, 2, alloc())).kind, ErrorKind::Budget);
}

#[test]
fn chained_path_highlights_stop_at_token_budget() {
    let path = ".x".repeat(crate::lex::MAX_TOKENS / 2 + 1);
    assert_eq!(highlight(&path, alloc()).as_slice().len(), crate::lex::MAX_TOKENS);
    let mut file = StdString::from("data.json");
    file.push_str(&path);
    assert_eq!(highlight(&file, alloc()).as_slice().len(), crate::lex::MAX_TOKENS);
}

#[test]
fn floating_unit_rejects_two_to_the_63rd() {
    let err = err(crate::lex::tokenize("9223372036854775808.0ns", alloc()));
    assert_eq!(err.kind, ErrorKind::Overflow);
    assert!(crate::lex::tokenize("9223372036854775807ns", alloc()).is_ok());
}

#[test]
fn nested_shell_owners_release_on_error_clone_and_cancellation() {
    let counting = blaze_own::testing::Counting::new(alloc());
    let erased = blaze_own::Erased::new(&counting);
    let a = erased.handle();
    {
        let block = ok(crate::parse("1 + 2 * 3", a));
        let mut copy = block.clone();
        copy.stmts.inner_mut().clear();
        assert_eq!(block.stmts.as_slice().len(), 1);
        assert!(crate::parse("let x = [1 2 3", a).is_err());
        let err = ShellError::new(ErrorKind::User, Span::ZERO, "failed", a)
            .with_help("first", a)
            .with_help("second", a);
        assert_eq!(some(err.help.as_ref()).as_str(), "second");

        let mut machine = Machine::new("open hello.txt", EngineState::new("/work", &[], a));
        assert!(matches!(machine.step(), Step::Need(_)));
        let bytes = with alloc = a { Vec::from_slice(b"hello") };
        machine.answer(Answer::FileBytes(Scoped::new(bytes, a)));
        // Cancel before the next step consumes the buffered answer.
    }
    counting.assert_empty();
}

/// Scripted in-memory host for testing every sans-IO request without touching real OS IO.
struct FakeHost {
    files: BTreeMap<StdString, StdVec<u8>>,
    dirs: BTreeMap<StdString, StdVec<(StdString, FileKind, i64)>>,
    now: DateTime,
    streams: StdVec<StdString>,
    rust_calls: StdVec<(StdVec<StdString>, StdString, StdString)>,
    rm_ops: StdVec<(StdString, bool, bool, bool)>,
    fork_count: usize,
    /// Each `Request::SpawnExternal`'s program and mode, in the order asked.
    spawns: StdVec<(StdString, ExternalMode)>,
}

impl FakeHost {
    fn new() -> Self {
        let mut files = BTreeMap::new();
        files.insert(
            "/work/data.json".into(),
            br#"[{"name":"alpha","n":10},{"name":"beta","n":25},{"name":"gamma","n":5}]"#.to_vec(),
        );
        files.insert(
            "/work/Cargo.toml".into(),
            b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\n".to_vec(),
        );
        files.insert(
            "/work/items.csv".into(),
            b"name,qty,price\napple,3,1.5\nbanana,10,0.5\ncherry,2,4.0\n".to_vec(),
        );
        files.insert("/work/hello.txt".into(), b"line1\nline2\nline3\n".to_vec());

        let mut dirs = BTreeMap::new();
        dirs.insert(
            "/work".into(),
            alloc::vec![
                ("Cargo.toml".into(), FileKind::File, 45),
                ("big.bin".into(), FileKind::File, 2_500_000),
                ("data.json".into(), FileKind::File, 74),
                ("src".into(), FileKind::Dir, 128),
                (".hidden".into(), FileKind::File, 12),
            ],
        );
        dirs.insert(
            "/work/src".into(),
            alloc::vec![("main.rs".into(), FileKind::File, 4096)],
        );

        Self {
            files,
            dirs,
            now: DateTime { utc_ns: 1_732_500_000_000_000_000, offset_secs: 0 },
            streams: StdVec::new(),
            rust_calls: StdVec::new(),
            rm_ops: StdVec::new(),
            fork_count: 0,
            spawns: StdVec::new(),
        }
    }

    fn answer(&mut self, req: Request<'static>) -> Answer<'static> using alloc: Alloc<'static> {
        match req {
            Request::ReadDir { path, show_hidden } => {
                let p = path.as_str();
                if let Some(entries) = self.dirs.get(p) {
                    let mut out = Scoped::new(Vec::new(), alloc);
                    for (name, kind, size) in entries {
                        if !show_hidden && name.starts_with('.') {
                            continue;
                        }
                        out.inner_mut().push(DirEntry {
                            name: Scoped::new(String::from_str(name), alloc),
                            kind: *kind,
                            analysis: None,
                            size: Bytes(*size),
                            modified: self.now,
                            readonly: false,
                        });
                    }
                    Answer::DirEntries(out)
                } else {
                    Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, "directory not found", alloc))
                }
            }
            Request::Stat { path } => {
                let p = path.as_str();
                if let Some(bytes) = self.files.get(p) {
                    Answer::Stat(DirEntry {
                        name: Scoped::new(String::from_str(p), alloc),
                        kind: FileKind::File,
                        analysis: None,
                        size: Bytes(ok(i64::try_from(bytes.len()))),
                        modified: self.now,
                        readonly: false,
                    })
                } else if self.dirs.contains_key(p) {
                    Answer::Stat(DirEntry {
                        name: Scoped::new(String::from_str(p), alloc),
                        kind: FileKind::Dir,
                        analysis: None,
                        size: Bytes(0),
                        modified: self.now,
                        readonly: false,
                    })
                } else {
                    Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, "path not found", alloc))
                }
            }
            Request::ReadFile { path } => {
                if let Some(bytes) = self.files.get(path.as_str()) {
                    Answer::FileBytes(Scoped::new(Vec::from_slice(bytes), alloc))
                } else {
                    Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, "file not found", alloc))
                }
            }
            Request::WriteFile { path, bytes, append } => {
                let entry = self.files.entry(StdString::from(path.as_str())).or_default();
                if !append {
                    entry.clear();
                }
                entry.extend_from_slice(bytes.as_slice());
                Answer::Ok
            }
            Request::FsOp(op) => {
                match op {
                    FsOp::Mkdir { path, .. } => {
                        self.dirs.entry(StdString::from(path.as_str())).or_default();
                    }
                    FsOp::Touch { path } => {
                        self.files.entry(StdString::from(path.as_str())).or_default();
                    }
                    FsOp::Rm { path, recursive, force, permanent } => {
                        self.rm_ops.push((
                            StdString::from(path.as_str()),
                            recursive,
                            force,
                            permanent,
                        ));
                        let existed = self.files.remove(path.as_str()).is_some()
                            || self.dirs.remove(path.as_str()).is_some();
                        if !existed && !force {
                            return Answer::Err(ShellError::new(
                                ErrorKind::Io,
                                Span::ZERO,
                                "cannot remove missing path",
                                alloc,
                            ));
                        }
                    }
                    FsOp::Cp { src, dst, .. } => {
                        if let Some(bytes) = self.files.get(src.as_str()).cloned() {
                            self.files.insert(StdString::from(dst.as_str()), bytes);
                        } else {
                            return Answer::Err(ShellError::new(
                                ErrorKind::Io,
                                Span::ZERO,
                                "copy source missing",
                                alloc,
                            ));
                        }
                    }
                    FsOp::Mv { src, dst } => {
                        if let Some(bytes) = self.files.remove(src.as_str()) {
                            self.files.insert(StdString::from(dst.as_str()), bytes);
                        } else {
                            return Answer::Err(ShellError::new(
                                ErrorKind::Io,
                                Span::ZERO,
                                "move source missing",
                                alloc,
                            ));
                        }
                    }
                }
                Answer::Ok
            }
            Request::ChangeDir { path } => {
                if self.dirs.contains_key(path.as_str()) {
                    Answer::ChangedDir(path)
                } else {
                    Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, "no such directory", alloc))
                }
            }
            Request::Which { name } => {
                if name.as_str() == "git" {
                    Answer::FoundPath(Some(Scoped::new(String::from_str("/usr/bin/git"), alloc)))
                } else {
                    Answer::FoundPath(None)
                }
            }
            Request::Now => Answer::Now(self.now),
            Request::Sleep { duration } => {
                self.now.utc_ns = self.now.utc_ns.saturating_add(duration.0);
                Answer::Ok
            }
            Request::SysInfo => Answer::Sys(SysSnapshot {
                host: Scoped::new(String::from_str("blaze-mac"), alloc),
                os: Scoped::new(String::from_str("macos"), alloc),
                arch: Scoped::new(String::from_str("aarch64"), alloc),
                cpu_count: 16,
                mem_total: Bytes(64 << 30),
                mem_used: Bytes(16 << 30),
                uptime_ns: 3_600_000_000_000,
            }),
            Request::ProcessList => {
                let mut procs = Scoped::new(Vec::new(), alloc);
                procs.inner_mut().push(ProcEntry {
                    pid: 100,
                    ppid: 1,
                    name: Scoped::new(String::from_str("blaze-shell"), alloc),
                    status: Scoped::new(String::from_str("running"), alloc),
                    cpu_pct: 1.5,
                    mem: Bytes(48 << 20),
                });
                Answer::Processes(procs)
            }
            Request::SpawnExternal { program, args, stdin, mode, .. } => {
                self.spawns.push((StdString::from(program.as_str()), mode));
                let mut out = Scoped::new(Vec::new(), alloc);
                if program.as_str() == "upper" {
                    if let Some(data) = stdin {
                        for &b in data.as_slice() {
                            out.inner_mut().push(b.to_ascii_uppercase());
                        }
                    }
                } else {
                    out.inner_mut().extend_from_slice(program.as_str().as_bytes());
                    for arg in &args {
                        out.inner_mut().push(b' ');
                        out.inner_mut().extend_from_slice(arg.as_str().as_bytes());
                    }
                }
                Answer::External(ExternalResult {
                    exit_code: 0,
                    duration_ns: 1_250_000,
                    stdout: out,
                    stderr: Scoped::new(Vec::new(), alloc),
                    chunks: Scoped::new(Vec::new(), alloc),
                    interactive: matches!(mode, ExternalMode::Interactive),
                })
            }
            Request::EvalRust { prior_cells, code, input_json, .. } => {
                let priors: StdVec<StdString> =
                    prior_cells.as_slice().iter().map(|c| StdString::from(c.as_ref())).collect();
                self.rust_calls.push((
                    priors,
                    StdString::from(code.as_str()),
                    StdString::from(input_json.as_str()),
                ));
                let json = if code.as_str().contains("table") {
                    r#"[{"k":"x","v":1},{"k":"y","v":2}]"#
                } else {
                    "42"
                };
                Answer::Rust(RustEvalResult {
                    ok: true,
                    output_json: Some(Scoped::new(String::from_str(json), alloc)),
                    stdout: Scoped::new(String::new(), alloc),
                    stderr: Scoped::new(String::new(), alloc),
                    compile_ms: 8,
                    run_ms: 1,
                })
            }
            Request::ForkSession { label } => {
                self.fork_count += 1;
                let name = match label {
                    Some(l) => l,
                    None => Scoped::new(String::from_str("fork-1"), alloc),
                };
                Answer::Forked(name)
            }
        }
    }

    fn run(&mut self, src: &str, state: EngineState<'static>) -> EvalOutcome<'static> {
        let a = state.alloc();
        let mut m = Machine::new(src, state);
        loop {
            match m.step() {
                Step::Done(out) => return out,
                Step::Need(req) => {
                    let ans = with alloc = a { self.answer(req) };
                    m.answer(ans);
                }
                Step::Stream(chunk) => match chunk {
                    StreamChunk::Text { text, .. } => {
                        self.streams.push(StdString::from(text.as_str()));
                    }
                    StreamChunk::Value(v) => {
                        self.streams.push(StdString::from(v.to_display_string(a).as_str()));
                    }
                },
            }
        }
    }
}

fn base_state() -> EngineState<'static> {
    EngineState::new(
        "/work",
        &[("HOME", "/work"), ("USER", "blaze"), ("PATH", "/usr/bin")],
        alloc(),
    )
}

#[test]
fn diagnostics_round_interior_offsets_to_the_scalar_start() {
    let pos = crate::line_col("a\nb🦀!", 5);
    assert_eq!((pos.line, pos.col, pos.line_start, pos.line_end), (2, 2, 2, 8));
}

#[test]
fn explicit_returns_stop_defs_and_closures() {
    let mut host = FakeHost::new();
    for src in [
        "def answer [] { 1; return 42; 2 }; answer",
        "[42] | each {|x| 1; return $x; 2 } | math sum",
    ] {
        assert_eq!(host.run(src, base_state()).value, Value::Int(42));
    }
}

#[test]
fn json_lines_never_returns_a_partial_success() {
    let mut host = FakeHost::new();
    let bad = b"1\n{\n3\n";
    host.files.insert("/work/bad.jsonl".into(), bad.to_vec());
    let out = host.run("open bad.jsonl", base_state());
    assert!(matches!(out.value, Value::Error(ref e)
        if e.kind == ErrorKind::Format && e.message.as_str().contains("line 2")));
    assert!(crate::builtins::parse_open_preview("bad.jsonl", bad, alloc()).is_none());
    host.files.insert("/work/good.jsonl".into(), b"1\r\n2".to_vec());
    assert_eq!(host.run("open good.jsonl | length", base_state()).value, Value::Int(2));
}

#[test]
fn repeated_streams_share_a_replay_budget() {
    let mut machine = Machine::new_with_fuel("loop { print 1 }", base_state(), 1024);
    let mut streams = 0;
    loop {
        match machine.step() {
            Step::Stream(_) => {
                streams += 1;
                assert!(streams < 1024);
            }
            Step::Need(_) => panic!("print should not request IO"),
            Step::Done(out) => {
                assert!(streams > 0);
                assert!(matches!(out.value, Value::Error(ref e)
                    if e.kind == ErrorKind::Budget && e.message.as_str().contains("replay")));
                break;
            }
        }
    }
}

#[test]
fn completed_machine_releases_replay_buffers_and_ignores_late_answers() {
    let counting = blaze_own::testing::Counting::new(alloc());
    let erased = blaze_own::Erased::new(&counting);
    let a = erased.handle();
    for omit_answer in [false, true] {
        let mut machine = Machine::new("open hello.txt", EngineState::new("/work", &[], a));
        let before = counting.live_bytes();
        assert!(matches!(machine.step(), Step::Need(_)));
        if !omit_answer {
            let bytes = with alloc = a { Vec::from_slice(b"hello") };
            machine.answer(Answer::FileBytes(Scoped::new(bytes, a)));
        }
        assert!(matches!(machine.step(), Step::Done(_)));
        machine.answer(Answer::Ok);
        assert_eq!(counting.live_bytes(), before);
    }
    counting.assert_empty();
}

#[test]
fn host_requests_see_line_local_cwd_and_path_until_catch_rolls_back() {
    let mut machine = Machine::new(
        "try { cd src; $env.PATH = '/custom'; ^missing } catch {|e| which example }",
        base_state(),
    );
    let Step::Need(Request::ChangeDir { path }) = machine.step() else {
        panic!("expected cd");
    };
    assert_eq!(path.as_str(), "/work/src");
    machine.answer(Answer::ChangedDir(path));
    assert!(matches!(machine.step(), Step::Need(Request::SpawnExternal { .. })));
    assert_eq!(machine.request_state().get_env("PATH"), Some("/custom"));
    assert_eq!(machine.request_state().get_env("PWD"), Some("/work/src"));
    machine.answer_error(ShellError::new(ErrorKind::External, Span::ZERO, "missing", alloc()), 127);
    assert!(matches!(machine.step(), Step::Need(Request::Which { .. })));
    assert_eq!(machine.request_state().get_env("PATH"), Some("/usr/bin"));
    assert_eq!(machine.request_state().get_env("PWD"), Some("/work"));
    machine.answer(Answer::FoundPath(None));
    let Step::Done(out) = machine.step() else { panic!("expected catch to finish") };
    assert_eq!((out.exit_code, out.state.last_exit), (0, 0));
}

#[test]
fn invalid_host_paths_and_wrong_lookup_replies_fail_the_line() {
    let a = alloc();
    for invalid in ["", "/work/\0src"] {
        let mut cd = Machine::new("cd src", base_state());
        assert!(matches!(cd.step(), Step::Need(Request::ChangeDir { .. })));
        let path = Scoped::new(with alloc = a { String::from_str(invalid) }, a);
        cd.answer(Answer::ChangedDir(path));
        let Step::Done(out) = cd.step() else { panic!("expected cd failure") };
        assert!(matches!(out.value, Value::Error(e) if e.kind == ErrorKind::Io));
        assert_eq!(out.state.get_env("PWD"), Some("/work"));
        assert_eq!(out.state.get_env("OLDPWD"), None);

        let mut which = Machine::new("which example", base_state());
        assert!(matches!(which.step(), Step::Need(Request::Which { .. })));
        let path = Scoped::new(with alloc = a { String::from_str(invalid) }, a);
        which.answer(Answer::FoundPath(Some(path)));
        let Step::Done(out) = which.step() else { panic!("expected lookup failure") };
        assert!(matches!(out.value, Value::Error(e) if e.kind == ErrorKind::Io));
    }
    let mut which = Machine::new("which example", base_state());
    assert!(matches!(which.step(), Step::Need(Request::Which { .. })));
    which.answer(Answer::Ok);
    let Step::Done(out) = which.step() else { panic!("expected lookup failure") };
    assert!(matches!(out.value, Value::Error(e) if e.kind == ErrorKind::Io));
}

#[test]
fn host_error_status_survives_rollback_and_is_visible_in_the_next_line() {
    let state = EngineState::new("/work", &[("PWD", "/stale"), ("LAST_EXIT", "stale")], alloc());
    let mut machine = Machine::new("$env.X = 3; ^missing", state.fork());
    assert!(matches!(machine.step(), Step::Need(Request::SpawnExternal { .. })));
    let status = crate::ExternalOutcome::SpawnFailed { errno: 2 }.exit_code();
    machine.answer_error(ShellError::new(ErrorKind::External, Span::ZERO, "missing", alloc()), status);
    let Step::Done(out) = machine.step() else { panic!("expected error") };
    assert!(matches!(&out.value, Value::Error(e) if e.kind == ErrorKind::External));
    assert_eq!((out.exit_code, out.state.last_exit), (127, 127));
    assert_eq!(out.state.get_env("X"), None);
    assert_eq!(out.state.get_env("PWD"), Some("/work"));
    assert_eq!(state.last_exit, 0);
    let mut host = FakeHost::new();
    assert_eq!(host.run("$env.LAST_EXIT", out.state).value, Value::Int(127));
    for src in ["$env.PWD = '/stale'", "$env.LAST_EXIT = 9"] {
        assert!(matches!(host.run(src, state.fork()).value, Value::Error(e) if e.kind == ErrorKind::Immutable));
    }
}

#[test]
fn caught_failure_restores_exit_tracking_with_the_state() {
    let mut host = FakeHost::new();
    let mut state = base_state();
    state.last_exit = 17;
    let out = host.run("try { ^upper; 1 / 0 } catch {|e| 42 }", state);
    assert_eq!(host.spawns.len(), 1);
    assert_eq!(out.value, Value::Int(42));
    assert_eq!((out.exit_code, out.state.last_exit), (0, 0));
}

#[test]
fn recursive_defaults_consume_the_evaluation_depth_budget() {
    let mut host = FakeHost::new();
    let out = host.run("def recurse [x = (recurse)] { $x }; recurse", base_state());
    assert!(matches!(out.value, Value::Error(ref e) if e.kind == ErrorKind::Budget));
}

#[test]
fn copied_payloads_consume_fuel_even_for_short_expressions() {
    let mut state = base_state();
    state.set_var("s", Value::string(&"x".repeat(1024), alloc()), false);
    state.set_var("b", Value::binary(&[0; 1024], alloc()), false);
    for src in ["$s + $s", "$s ++ $s", "$b ++ $b", "$s * 2", r#""($s)($s)""#, "$env.X = $s"] {
        let mut machine = Machine::new_with_fuel(src, state.fork(), 12);
        let Step::Done(out) = machine.step() else { panic!("unexpected effect") };
        assert!(matches!(out.value, Value::Error(ref e) if e.kind == ErrorKind::Budget));
        assert_eq!(out.state.get_env("X"), None);
    }
}

#[test]
fn unit_division_and_range_membership_cover_signed_extremes() {
    let mut host = FakeHost::new();
    assert_eq!(host.run("(-3ns) // 2", base_state()).value, Value::Duration(Nanos(-2)));
    let mut state = base_state();
    state.set_var("divisor", Value::Int(-1), false);
    state.set_var("factor", Value::Float(1.0), false);
    state.set_var("unit", Value::Size(Bytes(i64::MAX)), false);
    assert_eq!(host.run("$unit * $factor", state.fork()).value, Value::Size(Bytes(i64::MAX)));
    for unit in [Value::Size(Bytes(i64::MIN)), Value::Duration(Nanos(i64::MIN))] {
        state.set_var("unit", unit, false);
        state.set_var("factor", Value::Float(-1.0), false);
        for src in ["$unit / $divisor", "$unit // $divisor", "$unit * $factor", "$unit / $factor"] {
            let out = host.run(src, state.fork());
            assert!(matches!(out.value, Value::Error(ref e) if e.kind == ErrorKind::Overflow));
        }
    }
    for (start, step, n) in [(i64::MIN, 1, i64::MAX), (0, i64::MIN, i64::MIN)] {
        state.set_var("r", Value::Range(crate::RangeVal { start, step, end: None, inclusive: false }), false);
        state.set_var("n", Value::Int(n), false);
        assert_eq!(host.run("$n in $r", state.fork()).value, Value::Bool(true));
    }
}

#[test]
fn arithmetic_precedence_and_units() {
    let mut host = FakeHost::new();
    let st = base_state();

    assert_eq!(host.run("1 + 2 * 3", st.fork()).value, Value::Int(7));
    assert_eq!(host.run("(1 + 2) * 3", st.fork()).value, Value::Int(9));
    assert_eq!(host.run("2 ** 3 ** 2", st.fork()).value, Value::Int(512));
    assert_eq!(host.run("10 // 3", st.fork()).value, Value::Int(3));
    assert_eq!(host.run("10 mod 3", st.fork()).value, Value::Int(1));
    assert_eq!(host.run("1mb + 500kb", st.fork()).value, Value::Size(Bytes(1_500_000)));
    assert_eq!(host.run("2sec + 500ms", st.fork()).value, Value::Duration(Nanos(2_500_000_000)));
    assert_eq!(host.run("1.5mb > 1mb", st.fork()).value, Value::Bool(true));
}

#[test]
fn strings_interpolation_and_raw() {
    let mut host = FakeHost::new();
    let st = base_state();
    let out = host.run(r#"let who = "blaze"; "hello ($who) (1 + 2)!""#, st);
    assert_eq!(out.value, Value::string("hello blaze 3!", alloc()));
    assert_eq!(
        host.run(r#"'no ($interp) here'"#, base_state()).value,
        Value::string("no ($interp) here", alloc())
    );
    assert_eq!(
        host.run(r##"r#'raw "quotes"'#"##, base_state()).value,
        Value::string(r#"raw "quotes""#, alloc())
    );
}

#[test]
fn cow_fork_and_transactional_rollback() {
    let mut host = FakeHost::new();
    let st0 = base_state();
    let r1 = host.run("let x = 10; mut y = 20; $y += 5", st0);
    assert_eq!(r1.exit_code, 0);

    // Fork at r1's state: two independent branches mutate `$y` and `cwd`.
    let branch_a = host.run("$y = 100; cd src; $y", r1.state.fork());
    let branch_b = host.run("$y = 999; $y", r1.state.fork());
    assert_eq!(branch_a.value, Value::Int(100));
    assert_eq!(branch_a.state.cwd.as_ref(), "/work/src");
    assert_eq!(branch_b.value, Value::Int(999));
    assert_eq!(branch_b.state.cwd.as_ref(), "/work");
    // Original snapshot untouched!
    assert_eq!(some(r1.state.get_var("y")).value, Value::Int(25));
    assert_eq!(r1.state.cwd.as_ref(), "/work");

    // Immutability check + transactional rollback on error.
    let err = host.run("$y = 777; $x = 5", r1.state.fork());
    assert_ne!(err.exit_code, 0);
    assert!(matches!(err.value, Value::Error(ref e) if e.kind == ErrorKind::Immutable));
    // `$y` rolled back to 25 because the line failed!
    assert_eq!(some(err.state.get_var("y")).value, Value::Int(25));
}

#[test]
fn uniq_checks_numeric_collisions_in_input_order() {
    let mut host = FakeHost::new();
    let mut state = base_state();
    let mut items = crate::PVec::new(alloc());
    let n = 1i64 << 53;
    for v in [
        Value::Int(n), Value::Int(n + 1), Value::Float(9_007_199_254_740_992.0),
        Value::Float(-0.0), Value::Int(0), Value::Float(f64::NAN), Value::Float(f64::NAN),
    ] {
        items.push(v);
    }
    state.set_var("items", Value::List(items), false);
    let result = host.run("$items | uniq --count", state);
    let Value::Table(table) = result.value else { panic!("expected uniq counts") };
    assert_eq!(table.nrows(), 5);
    for (i, count) in [2, 1, 2, 1, 1].into_iter().enumerate() {
        assert_eq!(table.cell(i, 1), Some(&Value::Int(count)));
    }
}

#[test]
fn pipelines_tables_ls_where_sort_open() {
    let mut host = FakeHost::new();
    let st = base_state();

    // `ls | where size > 1mb | get name`
    let r = host.run("ls | where size > 1mb | get name", st.fork());
    assert_eq!(r.exit_code, 0, "got {:?}", r.value);
    match r.value {
        Value::List(l) => {
            assert_eq!(l.len(), 1);
            assert_eq!(l.get(0), Some(&Value::string("big.bin", alloc())));
        }
        other => panic!("expected list, got {other:?}"),
    }

    // `open data.json | where n >= 10 | sort-by n -r | get name`
    let r2 = host.run("open data.json | where n >= 10 | sort-by n -r | get name", st.fork());
    assert_eq!(r2.exit_code, 0, "got {:?}", r2.value);
    match r2.value {
        Value::List(l) => {
            assert_eq!(l.len(), 2);
            assert_eq!(l.get(0), Some(&Value::string("beta", alloc())));
            assert_eq!(l.get(1), Some(&Value::string("alpha", alloc())));
        }
        other => panic!("expected list, got {other:?}"),
    }

    // `open Cargo.toml | get package.name`
    let r3 = host.run("open Cargo.toml | get package.name", st.fork());
    assert_eq!(r3.value, Value::string("demo", alloc()));

    // `open items.csv | select name qty | length`
    let r4 = host.run("open items.csv | select name qty | length", st.fork());
    assert_eq!(r4.value, Value::Int(3));
}

#[test]
fn closures_control_flow_defs_and_try_catch() {
    let mut host = FakeHost::new();
    let st = base_state();

    let r = host.run("[1 2 3 4 5] | each {|x| $x * $x } | math sum", st.fork());
    assert_eq!(r.value, Value::Int(55));

    let r2 = host.run("[1 2 3 4] | reduce -f 10 {|it, acc| $acc + $it }", st.fork());
    assert_eq!(r2.value, Value::Int(20));

    let r3 = host.run(
        "def double [n: int, --add(-a): int = 0] { $n * 2 + $add }; double 7 -a 3",
        st.fork(),
    );
    assert_eq!(r3.value, Value::Int(17));

    let r4 = host.run(
        r#"try { open does-not-exist.txt } catch {|e| "caught: ($e.kind)" }"#,
        st.fork(),
    );
    assert_eq!(r4.value, Value::string("caught: io", alloc()));

    let r5 = host.run("match 5 { 1..=3 => 'low', 4..=10 => 'mid', _ => 'high' }", st.fork());
    assert_eq!(r5.value, Value::string("mid", alloc()));

    let r6 = host.run("mut s = 0; for i in 1..=5 { $s += $i }; $s", st.fork());
    assert_eq!(r6.value, Value::Int(15));
}

#[test]
fn direct_data_conversion_obeys_the_reader_depth_limit() {
    let mut data = blaze_data::Value::Null;
    for _ in 0..=blaze_json::Limits::SHIPPED.most_depth {
        let mut items = blaze_own::Vec::with_capacity_in(1, alloc());
        items.push(data);
        data = blaze_data::Value::List(items);
    }
    assert!(matches!(Value::from_blaze_data(&data, alloc()), Value::Error(e) if e.kind == ErrorKind::Budget));
}

#[test]
fn outbound_lists_obey_the_reader_depth_limit() {
    let mut value = Value::Nothing;
    for _ in 0..blaze_json::Limits::SHIPPED.most_depth {
        let mut items = crate::PVec::new(alloc());
        items.push(value);
        value = Value::List(items);
    }
    assert!(value.try_to_blaze_data(Span::ZERO, alloc()).is_ok());
    let mut items = crate::PVec::new(alloc());
    items.push(value);
    let too_deep = Value::List(items);
    assert!(matches!(too_deep.try_to_blaze_data(Span::ZERO, alloc()),
        Err(e) if e.kind == ErrorKind::Budget));
    assert!(matches!(crate::builtins::to_json_string(&too_deep, true, Span::ZERO, alloc()),
        Err(e) if e.kind == ErrorKind::Budget));
}

#[test]
fn repeated_assignments_cannot_build_unbounded_lists() {
    let mut host = FakeHost::new();
    let out = host.run("mut x = []; for i in 1..=10000 { $x = [$x] }; $x", base_state());
    assert!(matches!(out.value, Value::Error(ref e) if e.kind == ErrorKind::Budget));
}

#[test]
fn mixed_numbers_compare_without_rounding_large_integers() {
    use core::cmp::Ordering;
    let n = Value::Int(i64::MAX);
    let rounded = Value::Float(9_223_372_036_854_775_808.0);
    assert_ne!(n, rounded);
    assert_eq!(n.compare(&rounded), Some(Ordering::Less));
    assert_eq!(rounded.compare(&n), Some(Ordering::Greater));
    assert_eq!(Value::Int(0).compare(&Value::Float(-0.5)), Some(Ordering::Greater));
    assert_eq!(n.compare(&Value::Float(f64::NAN)), None);

    let data = blaze_data::Value::Int(blaze_data::Int::from_u64(u64::MAX));
    assert!(matches!(Value::from_blaze_data(&data, alloc()), Value::Error(e) if e.kind == ErrorKind::Overflow));
}

#[test]
fn automatic_tables_bound_padding_and_preserve_column_order() {
    let mut rows = crate::PVec::new(alloc());
    assert!(crate::Table::try_from_list(&rows, alloc()).is_none());
    for i in 0..17 {
        let mut row = crate::Record::new(alloc());
        row.insert_str(&alloc::format!("k{i}"), Value::Int(i));
        rows.push(Value::Record(row));
        if i == 1 {
            let table = some(crate::Table::try_from_list(&rows, alloc()));
            assert_eq!(table.cell(0, 1), Some(&Value::Nothing));
            assert_eq!(table.cell(1, 1), Some(&Value::Int(1)));
        }
    }
    assert!(crate::Table::try_from_list(&rows, alloc()).is_none());
}

#[test]
fn output_cell_decodes_utf8_across_reads() {
    let mut chunks = crate::PVec::new(alloc());
    for byte in "é".bytes() {
        chunks.push(crate::OutputChunk {
            at: Nanos(0),
            stream: crate::OutputStream::Stdout,
            bytes: blaze_own::Rc::from_slice_in(&[byte], alloc()),
        });
    }
    let output = crate::CommandOutput { exit_code: 0, duration: Nanos(0), chunks };
    let value = Value::Output(blaze_own::Rc::new_in(output, alloc()));
    assert_eq!(value.to_display_string(alloc()).as_str(), "é");
}

#[test]
fn strings_parse_formats_and_builtins() {
    let mut host = FakeHost::new();
    let st = base_state();

    assert_eq!(
        host.run(r#""  hello world  " | str trim | str upcase"#, st.fork()).value,
        Value::string("HELLO WORLD", alloc())
    );
    let parsed = host.run(r#""alice 42" | parse "{user} {age}""#, st.fork());
    assert_eq!(parsed.exit_code, 0, "got {:?}", parsed.value);
    assert!(matches!(parsed.value, Value::Table(ref t) if t.nrows() == 1 && t.ncols() == 2));

    let table_lit = host.run("[[a b]; [1 2] [3 4]] | get b | math avg", st.fork());
    assert_eq!(table_lit.value, Value::Float(3.0));

    let roundtrip = host.run("{a: 1, b: [2 3]} | to json | from json | get b.1", st.fork());
    assert_eq!(roundtrip.value, Value::Int(3));

    let help_tbl = host.run("help", st.fork());
    assert!(matches!(help_tbl.value, Value::Table(ref t) if t.nrows() > 20));
}

#[test]
fn rust_operators_reach_the_host_as_one_cell() {
    let mut host = FakeHost::new();
    for code in [
        "x |> f(_, 2) |> g",
        "x |> f.match { Some(v) => v, None => 0 }",
        "x.match { a => a } |> g",
        "x\n  |> f\n  |> g",
        "(x |> Some)\n  .match { Some(n) => n, None => 0 }",
        "(x |> f(_, 2)).match\n {\n v => v,\n }",
        "x |> // first stage\n match\n { v => v }",
        "x.match { a => a.match { v => v } };",
        r##"r#" } |> .match "# |> f"##,
        r"('\\', '{', '\'', '}') /* { /* |> */ } */ |> f",
        "x |> f(\n [1, 2], // )\n 3)",
        "comptime fn Partial(comptime T: Type)\n -> Type // body follows\n { T }",
        "comptime // modifier\n fn Partial(T: Type) -> Type\n { T }",
        "comptime\n // modifier\n /* nested /* note */ */ fn Id(T: type) -> type\n { T }",
        "pub comptime /* type */ fn Identity(\n T: type\n) -> type\n { T }",
    ] {
        for (prefix, suffix) in [("rust { ", " }"), (":rs ", "")] {
            let mut src = StdString::from(prefix);
            src.push_str(code);
            src.push_str(suffix);
            assert!(!is_incomplete(&src), "{src}");
            let before = host.rust_calls.len();
            let result = host.run(&src, base_state());
            assert_eq!(result.exit_code, 0, "{src}: {:?}", result.value);
            assert_eq!(host.rust_calls.len(), before + 1);
            assert_eq!(some(host.rust_calls.last()).1, code);
            assert!(highlight(&src, alloc()).as_slice().iter().any(|part| {
                part.kind == crate::lex::HighlightKind::RustCode && part.span.slice(&src).trim() == code
            }), "{src}");
        }
    }
}

#[test]
fn comptime_header_waits_for_body_without_swallowing_the_next_command() {
    use crate::lex::TokKind;

    for src in [
        ":rs comptime fn", ":rs comptime fn Partial(", ":rs comptime fn(T: type)",
        ":rs comptime fn Partial(T: Type) ->", ":rs comptime fn Partial(T: Type) -> Type /* { */",
        ":rs comptime fn Partial(T: Type) -> Type\n { T |> f.match { x =>",
    ] {
        assert!(is_incomplete(src), "{src}");
        assert_eq!(err(crate::lex::tokenize(src, alloc())).kind, ErrorKind::Lex);
    }
    for src in [":rs comptime fn_name()", ":rs notcomptime fn", ":rs \"comptime fn\"", ":rs // comptime fn"] {
        assert!(!is_incomplete(src), "{src}");
    }
    let src = ":rs comptime fn Partial(T: Type) -> Type\r\n { T }\r\necho 1";
    let tokens = ok(crate::lex::tokenize(src, alloc()));
    assert!(matches!(&tokens.as_slice()[0].kind, TokKind::RustCell(code)
        if code.as_str() == "comptime fn Partial(T: Type) -> Type\r\n { T }"));
    assert!(matches!(&tokens.as_slice()[1].kind, TokKind::Newline));
    let tokens = ok(crate::lex::tokenize(":rs comptime\n //bin/echo hello", alloc()));
    assert!(matches!(&tokens.as_slice()[0].kind, TokKind::RustCell(code)
        if code.as_str() == "comptime"));
    assert!(matches!(&tokens.as_slice()[1].kind, TokKind::Newline));
}

#[test]
fn malformed_rust_reply_preserves_history_and_next_cell_recovers() {
    let mut host = FakeHost::new();
    let prior = host.run(":rs first()", base_state());
    let a = prior.state.alloc();
    let mut machine = Machine::new("$env.X = 3; :rs broken()", prior.state);
    assert!(matches!(machine.step(), Step::Need(Request::EvalRust { .. })));
    machine.answer(Answer::Rust(RustEvalResult {
        ok: true,
        output_json: Some(Scoped::new(with alloc = a { String::from_str("[1,") }, a)),
        stdout: Scoped::new(String::new(), a),
        stderr: Scoped::new(String::new(), a),
        compile_ms: 0,
        run_ms: 0,
    }));
    let Step::Done(out) = machine.step() else { panic!("expected invalid JSON failure") };
    assert!(matches!(out.value, Value::Error(e) if e.kind == ErrorKind::Format));
    assert_eq!(out.state.get_env("X"), None);
    assert_eq!(out.state.rust_cells.len(), 1);
    assert_eq!(out.state.last_exit, 1);
    let next = host.run(":rs next()", out.state);
    assert_eq!((next.exit_code, next.state.last_exit), (0, 0));
    assert_eq!(next.state.rust_cells.len(), 2);
    assert_eq!(host.rust_calls[1].0.len(), 1);
    assert_eq!(host.rust_calls[1].0[0], "first()");
}

#[test]
fn shorthand_continuation_stops_before_the_next_shell_command() {
    use crate::lex::TokKind;

    for src in [":rs x |>", ":rs x |> /* ... */", ":rs x |> match", ":rs x.match", ":rs x.match {"] {
        assert!(is_incomplete(src), "{src}");
    }
    for src in [
        r#":rs "|>""#, ":rs x // |>", ":rs |x| x > 0", ":rs x.matches()",
        ":rs x.match_foo()", ":rs x /* .match */", ":rs x | y > 0",
    ] {
        assert!(!is_incomplete(src), "{src}");
    }
    for src in [":rs [x)", ":rs x }", "rust { (x }", "rust { [x) }"] {
        assert!(!is_incomplete(src), "{src}");
        let err = err(crate::lex::tokenize(src, alloc()));
        assert_eq!(err.kind, ErrorKind::Lex);
        let spans = highlight(src, alloc());
        assert!(spans.as_slice().windows(2).any(|pair| {
            pair[0].kind == crate::lex::HighlightKind::RustCode
                && pair[0].span.slice(src).contains('x')
                && pair[1].kind == crate::lex::HighlightKind::Error
                && pair[1].span == err.span
        }), "{src}");
    }
    for (prefix, opener, accepted) in [
        (":rs ", "(", 256), ("rust { ", "(", 255),
        (":rs ", "/*", 256), ("rust { ", "/*", 256),
    ] {
        let mut src = StdString::from(prefix);
        src.push_str(&opener.repeat(accepted));
        let at = src.len();
        src.push_str(opener);
        src.push_str("trailing text");
        let err = err(crate::lex::tokenize(&src, alloc()));
        assert_eq!(err.kind, ErrorKind::Budget);
        assert_eq!(err.span, Span::from_usize(at, at + opener.len()));
        let spans = highlight(&src, alloc());
        assert!(spans.as_slice().windows(2).any(|pair| {
            pair[0].kind == crate::lex::HighlightKind::RustCode
                && pair[0].span.end == err.span.start
                && pair[1].kind == crate::lex::HighlightKind::Error
                && pair[1].span == err.span
        }), "{src}");
    }
    for src in [":rs x // |>\recho 1", ":rs x\n.match.name", ":rs x\n.match_foo"] {
        let tokens = ok(crate::lex::tokenize(src, alloc()));
        assert!(matches!(&tokens.as_slice()[1].kind, TokKind::Newline), "{src}");
    }
    let src = ":rs x |>\n f\necho 1 | where $it > 0";
    let tokens = ok(crate::lex::tokenize(src, alloc()));
    let tokens = tokens.as_slice();
    assert!(matches!(&tokens[0].kind, TokKind::RustCell(code) if code.as_str() == "x |>\n f"));
    assert!(matches!(&tokens[1].kind, TokKind::Newline));
    assert_eq!(tokens.iter().filter(|t| matches!(&t.kind, TokKind::Pipe)).count(), 1);
    assert_eq!(tokens.iter().filter(|t| matches!(&t.kind, TokKind::Gt)).count(), 1);
}

#[test]
fn rust_cell_and_fork_preserve_session_history() {
    let mut host = FakeHost::new();
    let st = base_state();

    let r1 = host.run("rust { fn helper(x: i64) -> i64 { x + 1 } }", st);
    assert_eq!(r1.exit_code, 0, "got {:?}", r1.value);
    assert_eq!(r1.state.rust_cells.len(), 1);

    // Fork and run a second cell: it sees prior cell #1, while a parallel fork does not see #2.
    let r2 = host.run(":rs table()", r1.state.fork());
    assert_eq!(r2.exit_code, 0, "got {:?}", r2.value);
    assert!(matches!(r2.value, Value::Table(ref t) if t.nrows() == 2));
    assert_eq!(r2.state.rust_cells.len(), 2);
    assert_eq!(r1.state.rust_cells.len(), 1);
    assert_eq!(host.rust_calls.len(), 2);
    assert_eq!(host.rust_calls[1].0.len(), 1);

    let r3 = host.run("fork exp-1", r2.state);
    assert_eq!(r3.value, Value::string("exp-1", alloc()));
    assert_eq!(host.fork_count, 1);
}

#[test]
fn highlight_and_incomplete_detection() {
    let a = alloc();
    let spans = highlight(r#"ls -la | where size > 1mb # comment"#, a);
    assert!(!spans.as_slice().is_empty());
    assert!(is_incomplete("if true {"));
    assert!(is_incomplete("ls |"));
    assert!(is_incomplete("rust { fn f() {"));
    assert!(!is_incomplete("ls | take 5"));
    assert!(!is_incomplete("rust { 1 + 2 }"));
}

/// Property test (`blaze-sim`): random/hostile UTF-8 snippets never panic in `highlight`,
/// `is_incomplete`, `parse`, or `Machine` (and always stay within fuel).
#[test]
fn hostile_input_never_panics_and_stays_bounded() {
    const TOKENS: &[&str] = &[
        "let ", "mut ", "def ", "if ", "else ", "match ", "for ", "in ", "while ", "try ",
        "catch ", "rust { ", ":rs ", "| ", "; ", "\n", "{", "}", "[", "]", "(", ")", "\"", "'",
        "r#'", "'#", "$x", "$in", ".a", "?.0", "123", "1.5mb", "50ms", "==", "=~", "++", "..<",
        "->", "=>", "# hi\n", "where ", "ls ", "-a ", "--raw ", "??", "^git ",
    ];
    check(Config::cases(256), |tape| {
        let len = tape.int_in(1..=16usize, "pieces");
        let mut src = StdString::new();
        for _ in 0..len {
            let idx = tape.index(TOKENS.len(), "tok");
            src.push_str(TOKENS[idx]);
        }
        let a = alloc();
        if highlight(&src, a).as_slice().len() > crate::lex::MAX_TOKENS {
            return Err(Broken::Oracle("highlight exceeded the token budget"));
        }
        is_incomplete(&src);
        let mut host = FakeHost::new();
        let st = base_state();
        let mut m = Machine::new_with_fuel(&src, st, 2_000);
        let mut steps = 0usize;
        loop {
            steps += 1;
            if steps > 64 {
                return Err(Broken::Oracle("machine exceeded 64 host steps on small snippet"));
            }
            match m.step() {
                Step::Done(_) => break,
                Step::Need(req) => {
                    let ans = with alloc = a { host.answer(req) };
                    m.answer(ans);
                }
                Step::Stream(_) => {}
            }
        }
        Ok(())
    });
}

#[test]
fn sleep_builtin_and_nushell_duration_units() {
    let mut host = FakeHost::new();
    let st = base_state();
    let before = host.now.utc_ns;
    let out = host.run("sleep 15sec", st.fork());
    assert_eq!(out.value, Value::Nothing);
    assert_eq!(host.now.utc_ns - before, 15_000_000_000);

    let out2 = host.run("sleep 250ms", st.fork());
    assert_eq!(out2.value, Value::Nothing);
    assert_eq!(host.now.utc_ns - before, 15_250_000_000);

    // Format durations cleanly without spaces (`15sec`, `500ms`).
    assert_eq!(
        host.run("15sec", st.fork()).value.to_display_string(alloc()).as_str(),
        "15sec"
    );
    assert_eq!(
        host.run("2m + 30secs", st.fork()).value,
        Value::Duration(Nanos(150_000_000_000))
    );
}

#[test]
fn external_command_returns_structured_timed_output() {
    let mut host = FakeHost::new();
    let st = base_state();
    let res = host.run("(\"hello\" | upper).stdout", st.fork());
    assert_eq!(res.value, Value::string("HELLO", alloc()));
    let code = host.run("(\"hello\" | upper).exit_code", st.fork());
    assert_eq!(code.value, Value::Int(0));
    let events = host.run("(\"hello\" | upper).events", st.fork());
    match events.value {
        Value::Table(t) => {
            assert_eq!(t.nrows(), 1);
            assert_eq!(t.col_index("at"), Some(0));
            assert_eq!(t.col_index("stream"), Some(1));
            assert_eq!(t.col_index("text"), Some(2));
        }
        other => panic!("expected events table, got {other:?}"),
    }
    let piped = host.run("\"hi\" | upper | str downcase", st.fork());
    assert_eq!(piped.value, Value::string("hi", alloc()));
}

#[test]
fn csv_validates_attached_and_separate_separators() {
    let mut host = FakeHost::new();
    for src in ["'a;b' | from csv -s ';'", "'a;b' | from csv --separator=';'"] {
        let out = host.run(src, base_state());
        assert!(matches!(out.value, Value::Table(t) if t.ncols() == 2), "{src}");
    }
    for src in ["'a;b' | from csv -s", "'a;b' | from csv --separator ';;'"] {
        let out = host.run(src, base_state());
        assert!(matches!(out.value, Value::Error(e) if e.kind == ErrorKind::Type), "{src}");
    }
}

#[test]
fn regex_parses_escaped_class_members_and_validates_every_branch() {
    let mut host = FakeHost::new();
    for src in [r"']' =~ '^[a\]|]$'", r"'|' =~ '^[a\]|]$'", r"'a|b' =~ '^a\|b$'"] {
        assert_eq!(host.run(src, base_state()).value, Value::Bool(true), "{src}");
    }
    for src in ["'a' =~ 'a|['", "'a' !~ 'a|[z-a]'", r"'a' =~ 'a|\'"] {
        let out = host.run(src, base_state());
        assert!(matches!(out.value, Value::Error(e) if e.kind == ErrorKind::Format), "{src}");
    }
}

#[test]
fn external_argv_preserves_attached_flag_values_and_separate_words() {
    let mut machine = Machine::new(
        "^tool --format='one 二' -f='' --output 'a b' ./dest -- --literal=ok",
        base_state(),
    );
    let Step::Need(Request::SpawnExternal { args, .. }) = machine.step() else {
        panic!("expected external command");
    };
    let argv: StdVec<&str> = args.as_slice().iter().map(|arg| arg.as_str()).collect();
    assert_eq!(argv, ["--format=one 二", "-f=", "--output", "a b", "./dest", "--", "--literal=ok"]);
}

#[test]
fn external_argv_rejects_adjacent_fragments_and_embedded_nul_before_spawn() {
    for src in ["^tool 'path'--flag", "^tool prefix'path'"] {
        assert_eq!(err(crate::parse(src, alloc())).kind, ErrorKind::Parse);
    }
    let mut machine = Machine::new(r#"^tool "a\0b""#, base_state());
    let Step::Done(out) = machine.step() else { panic!("unexpected host effect") };
    assert!(matches!(out.value, Value::Error(e) if e.kind == ErrorKind::Format));
}

#[test]
fn piped_nothing_delivers_eof_even_to_a_foreground_external() {
    let mut machine = Machine::new("sleep 1sec | ^cat", base_state());
    assert!(matches!(machine.step(), Step::Need(Request::Sleep { .. })));
    machine.answer(Answer::Ok);
    let Step::Need(Request::SpawnExternal { stdin: Some(bytes), mode, .. }) = machine.step() else {
        panic!("expected an explicit pipe after sleep");
    };
    assert!(bytes.as_slice().is_empty());
    assert_eq!(mode, ExternalMode::Capture);
}

#[test]
fn foreground_pipeline_keeps_stdin_instead_of_attaching_a_pty() {
    let mut host = FakeHost::new();
    for (src, expected) in [("'hi' | upper", "HI"), ("'' | upper", "")] {
        let out = host.run(src, base_state());
        assert!(!out.terminal_passthrough);
        let Value::Output(output) = out.value else { panic!("expected captured pipeline output") };
        assert_eq!(output.stdout_bytes(alloc()).as_slice(), expected.as_bytes());
    }
    assert_eq!(host.spawns.len(), 2);
    assert!(host.spawns.iter().all(|(_, mode)| *mode == ExternalMode::Capture));
}

#[test]
fn external_only_the_last_statement_of_a_line_is_in_the_foreground() {
    let mut host = FakeHost::new();
    let st = base_state();
    host.run("make; ./a.out", st.fork());
    assert_eq!(
        host.spawns,
        alloc::vec![
            (StdString::from("make"), ExternalMode::Capture),
            (StdString::from("./a.out"), ExternalMode::Interactive),
        ]
    );

    // A one-statement line keeps its program in the foreground.
    host.spawns.clear();
    host.run("make", st.fork());
    assert_eq!(host.spawns, alloc::vec![(StdString::from("make"), ExternalMode::Interactive)]);
}

#[test]
fn rm_defaults_to_trash_and_parses_permanent_flag() {
    let mut host = FakeHost::new();
    let st = base_state();

    let r1 = host.run("rm hello.txt", st.fork());
    assert_eq!(r1.exit_code, 0, "got {:?}", r1.value);
    assert_eq!(
        host.rm_ops.last(),
        Some(&(StdString::from("/work/hello.txt"), false, false, false))
    );

    let r2 = host.run("rm --permanent data.json", st.fork());
    assert_eq!(r2.exit_code, 0, "got {:?}", r2.value);
    assert_eq!(
        host.rm_ops.last(),
        Some(&(StdString::from("/work/data.json"), false, false, true))
    );

    let r3 = host.run("rm -P Cargo.toml", st.fork());
    assert_eq!(r3.exit_code, 0, "got {:?}", r3.value);
    assert_eq!(
        host.rm_ops.last(),
        Some(&(StdString::from("/work/Cargo.toml"), false, false, true))
    );

    let r4 = host.run("rm -rfP src", st.fork());
    assert_eq!(r4.exit_code, 0, "got {:?}", r4.value);
    assert_eq!(
        host.rm_ops.last(),
        Some(&(StdString::from("/work/src"), true, true, true))
    );

    // Spec documents `-P` and `--permanent`.
    let Some(spec) = crate::builtins::find_spec("rm") else { panic!("missing rm spec") };
    assert!(spec.flags.contains(&"-P"));
    assert!(spec.flags.contains(&"--permanent"));
}

#[test]
fn tree_builtin_builds_hierarchical_dataframe() {
    let mut host = FakeHost::new();
    // Extend FakeHost with a nested directory under `/work/src/sub` to test 3 levels and connectors.
    host.dirs.insert(
        "/work/src".into(),
        alloc::vec![
            ("main.rs".into(), FileKind::File, 4096),
            ("sub".into(), FileKind::Dir, 64),
        ],
    );
    host.dirs.insert(
        "/work/src/sub".into(),
        alloc::vec![("deep.rs".into(), FileKind::File, 512)],
    );
    let st = base_state();

    // Spec registered with all documented flags.
    let Some(spec) = crate::builtins::find_spec("tree") else { panic!("missing tree spec") };
    assert!(spec.flags.contains(&"-L"));
    assert!(spec.flags.contains(&"--depth"));
    assert!(spec.flags.contains(&"-a"));
    assert!(spec.flags.contains(&"--all"));
    assert!(spec.flags.contains(&"-d"));
    assert!(spec.flags.contains(&"--dirs-only"));

    // Default `tree` (depth 3, dotfiles skipped):
    // /work -> src (dir), big.bin, Cargo.toml, data.json
    // /work/src -> sub (dir), main.rs
    // /work/src/sub -> deep.rs
    let res = host.run("tree", st.fork());
    assert_eq!(res.exit_code, 0, "got {:?}", res.value);
    let Value::Table(tbl) = res.value else {
        panic!("expected table from `tree`, got {:?}", res.value);
    };
    assert!(!tbl.default_grid);
    let col_names: StdVec<&str> = tbl.columns.iter().map(|name| name.as_ref()).collect();
    assert_eq!(
        col_names,
        alloc::vec!["name", "size", "modified", "type", "path", "tree_prefix", "depth"]
    );
    assert_eq!(tbl.col_display(0), crate::ColDisplay::TreeEntry);
    assert_eq!(tbl.col_display(1), crate::ColDisplay::FileSize);
    assert_eq!(tbl.col_display(2), crate::ColDisplay::HumanTime);
    assert!(!tbl.is_col_hidden(0));
    assert!(!tbl.is_col_hidden(1));
    assert!(!tbl.is_col_hidden(2));
    assert!(tbl.is_col_hidden(3)); // type
    assert!(tbl.is_col_hidden(4)); // path
    assert!(tbl.is_col_hidden(5)); // tree_prefix
    assert!(tbl.is_col_hidden(6)); // depth

    let rows: StdVec<(&str, &str, &str, i64)> = (0..tbl.nrows())
        .map(|r| {
            let name = some(tbl.get_by_name(r, "name").and_then(Value::as_str));
            let path = some(tbl.get_by_name(r, "path").and_then(Value::as_str));
            let prefix = some(tbl.get_by_name(r, "tree_prefix").and_then(Value::as_str));
            let depth = match tbl.get_by_name(r, "depth") {
                Some(Value::Int(d)) => *d,
                other => panic!("expected int depth, got {other:?}"),
            };
            (name, path, prefix, depth)
        })
        .collect();
    assert_eq!(
        rows,
        alloc::vec![
            ("src", "src", "├── ", 0),
            ("sub", "src/sub", "│   ├── ", 1),
            ("deep.rs", "src/sub/deep.rs", "│   │   └── ", 2),
            ("main.rs", "src/main.rs", "│   └── ", 1),
            ("big.bin", "big.bin", "├── ", 0),
            ("Cargo.toml", "Cargo.toml", "├── ", 0),
            ("data.json", "data.json", "└── ", 0),
        ]
    );

    // `tree -L 1` limits traversal to depth 0 entries only.
    let res_l1 = host.run("tree -L 1", st.fork());
    assert_eq!(res_l1.exit_code, 0, "got {:?}", res_l1.value);
    let Value::Table(tbl_l1) = res_l1.value else {
        panic!("expected table from `tree -L 1`, got {:?}", res_l1.value);
    };
    assert_eq!(tbl_l1.nrows(), 4);
    assert_eq!(tbl_l1.get_by_name(0, "name").and_then(Value::as_str), Some("src"));
    assert_eq!(tbl_l1.get_by_name(0, "tree_prefix").and_then(Value::as_str), Some("├── "));
    assert_eq!(tbl_l1.get_by_name(3, "name").and_then(Value::as_str), Some("data.json"));
    assert_eq!(tbl_l1.get_by_name(3, "tree_prefix").and_then(Value::as_str), Some("└── "));

    // `tree -d` returns directories only with proper last-child connectors (`└── `, `    └── `).
    let res_d = host.run("tree -d", st.fork());
    assert_eq!(res_d.exit_code, 0, "got {:?}", res_d.value);
    let Value::Table(tbl_d) = res_d.value else {
        panic!("expected table from `tree -d`, got {:?}", res_d.value);
    };
    assert_eq!(tbl_d.nrows(), 2);
    assert_eq!(tbl_d.get_by_name(0, "name").and_then(Value::as_str), Some("src"));
    assert_eq!(tbl_d.get_by_name(0, "tree_prefix").and_then(Value::as_str), Some("└── "));
    assert_eq!(tbl_d.get_by_name(1, "name").and_then(Value::as_str), Some("sub"));
    assert_eq!(tbl_d.get_by_name(1, "path").and_then(Value::as_str), Some("src/sub"));
    assert_eq!(tbl_d.get_by_name(1, "tree_prefix").and_then(Value::as_str), Some("    └── "));

    // `tree -a -L 1` includes dotfiles (`.hidden`).
    let res_all = host.run("tree -a -L 1", st.fork());
    assert_eq!(res_all.exit_code, 0, "got {:?}", res_all.value);
    let Value::Table(tbl_all) = res_all.value else {
        panic!("expected table from `tree -a -L 1`, got {:?}", res_all.value);
    };
    assert_eq!(tbl_all.nrows(), 5);
    assert_eq!(tbl_all.get_by_name(1, "name").and_then(Value::as_str), Some(".hidden"));

    // Positional path argument (`tree src --depth 1`).
    let res_sub = host.run("tree src --depth 1", st.fork());
    assert_eq!(res_sub.exit_code, 0, "got {:?}", res_sub.value);
    let Value::Table(tbl_sub) = res_sub.value else {
        panic!("expected table from `tree src --depth 1`, got {:?}", res_sub.value);
    };
    assert_eq!(tbl_sub.nrows(), 2);
    assert_eq!(tbl_sub.get_by_name(0, "path").and_then(Value::as_str), Some("sub"));
    assert_eq!(tbl_sub.get_by_name(1, "path").and_then(Value::as_str), Some("main.rs"));

    // Pipeline composability: `tree | where depth == 0` and `tree | sort-by size -r`.
    let pipe_depth = host.run("tree | where depth == 0 | get name", st.fork());
    assert_eq!(pipe_depth.exit_code, 0, "got {:?}", pipe_depth.value);
    match pipe_depth.value {
        Value::List(l) => {
            assert_eq!(l.len(), 4);
            assert_eq!(l.get(0), Some(&Value::string("src", alloc())));
            assert_eq!(l.get(3), Some(&Value::string("data.json", alloc())));
        }
        other => panic!("expected list from `tree | where depth == 0 | get name`, got {other:?}"),
    }

    let pipe_sort = host.run("tree | sort-by size -r | first | get name", st.fork());
    assert_eq!(pipe_sort.exit_code, 0, "got {:?}", pipe_sort.value);
    assert_eq!(pipe_sort.value, Value::string("big.bin", alloc()));
}

#[test]
fn dot_subject_queries_previous_output_pipeline_and_rows() {
    use blaze_own::Share as _;
    let mut host = FakeHost::new();
    let mut st = EngineState::new("/work", &[], alloc());

    // 1. Seed `$_` with a Cargo.toml-like nested record and query `.package.version` directly!
    let r0 = host.run(
        r#"{ package: { name: "hello-world", version: "0.1.0", edition: "blaze-2026.11" } }"#,
        st.fork(),
    );
    assert_eq!(r0.exit_code, 0);
    st.set_var("_", r0.value.share(), false);

    let r1 = host.run(".package.version", st.fork());
    assert_eq!(r1.exit_code, 0, "got {:?}", r1.value);
    assert_eq!(r1.value, Value::string("0.1.0", alloc()));

    let r2 = host.run(".package | keys | length", st.fork());
    assert_eq!(r2.exit_code, 0, "got {:?}", r2.value);
    assert_eq!(r2.value, Value::Int(3));

    let r3 = host.run(".", st.fork());
    assert_eq!(r3.exit_code, 0);
    assert_eq!(r3.value, r0.value);

    // 2. Works inside pipelines (`| .package.name`) and expressions (`.package.name ++ "@" ++ .package.version`).
    let r4 = host.run(r#"{ package: { name: "blaze", version: "2.0.0" } } | .package.name"#, st.fork());
    assert_eq!(r4.exit_code, 0, "got {:?}", r4.value);
    assert_eq!(r4.value, Value::string("blaze", alloc()));

    let r5 = host.run(r#".package.name ++ "@" ++ .package.version"#, st.fork());
    assert_eq!(r5.exit_code, 0, "got {:?}", r5.value);
    assert_eq!(r5.value, Value::string("hello-world@0.1.0", alloc()));

    // 3. Works inside `where` predicates (`.v > 10`) and optional access (`?.missing?`).
    let r6 = host.run("[{v: 5}, {v: 20}, {v: 30}] | where .v > 10 | length", st.fork());
    assert_eq!(r6.exit_code, 0, "got {:?}", r6.value);
    assert_eq!(r6.value, Value::Int(2));

    let r7 = host.run(".package?.missing?", st.fork());
    assert_eq!(r7.exit_code, 0, "got {:?}", r7.value);
    assert_eq!(r7.value, Value::Nothing);
}

#[test]
fn schema_infers_nested_lockfile_types_patterns_and_histograms() {
    use blaze_own::Share as _;
    let mut host = FakeHost::new();
    let mut st = EngineState::new("/work", &[], alloc());

    let lock_expr = r#"{
        version: 4,
        package: [
            { name: "adler2", version: "2.0.1", source: "registry+https://github.com/rust-lang/crates.io-index", size: 10 },
            { name: "ahash", version: "0.8.12", source: "registry+https://github.com/rust-lang/crates.io-index", size: 25 },
            { name: "blaze-core", version: "0.0.0", source: null, size: 100 },
            { name: "blaze-sh", version: "0.0.0", source: null, size: 200 }
        ]
    }"#;
    let seed = host.run(lock_expr, st.fork());
    assert_eq!(seed.exit_code, 0, "got {:?}", seed.value);
    st.set_var("_", seed.value.share(), false);

    // Bare `schema` inspects `$_` automatically!
    let res = host.run("schema", st.fork());
    assert_eq!(res.exit_code, 0, "got {:?}", res.value);
    let Value::Record(rec) = res.value else {
        panic!("expected schema record, got {:?}", res.value);
    };
    assert_eq!(rec.get(crate::schema::SCHEMA_MARKER_KEY), Some(&Value::Bool(true)));
    assert_eq!(rec.get("kind").and_then(Value::as_str), Some("record"));

    let Some(Value::Table(fields)) = rec.get("fields") else {
        panic!("expected fields table");
    };
    let find_row = |path: &str| -> usize {
        (0..fields.nrows())
            .find(|&i| fields.get_by_name(i, "path").and_then(Value::as_str) == Some(path))
            .unwrap_or_else(|| panic!("missing schema path {path}"))
    };
    let v_row = find_row(".package.version");
    assert_eq!(fields.get_by_name(v_row, "pattern").and_then(Value::as_str), Some("x.y.z"));
    let src_row = find_row(".package.source");
    assert_eq!(fields.get_by_name(src_row, "type").and_then(Value::as_str), Some("string?"));
    assert_eq!(fields.get_by_name(src_row, "present"), Some(&Value::Int(2)));
    assert_eq!(fields.get_by_name(src_row, "total"), Some(&Value::Int(4)));
    let sz_row = find_row(".package.size");
    assert!(
        fields
            .get_by_name(sz_row, "hist")
            .and_then(Value::as_str)
            .is_some_and(|h| h.starts_with("num:")),
        "numeric column must emit histogram"
    );

    // `describe` alias works identically via pipe.
    let res2 = host.run("$_ | describe | .kind", st.fork());
    assert_eq!(res2.exit_code, 0, "got {:?}", res2.value);
    assert_eq!(res2.value, Value::string("record", alloc()));
}

#[test]
fn builtin_conversions_reject_invalid_or_unrepresentable_values() {
    let mut host = FakeHost::new();
    for src in [
        "'2024-01-0é' | into datetime",
        "'2023-02-29' | into datetime",
        "'2024-01-01T00:00:00Zextra' | into datetime",
        "'9999-01-01' | into datetime",
        "'9223372036854775807kb' | into size",
        "'9223372036854775807s' | into duration",
        "'NaN' | into float | into int",
        "'1e30' | into float | math round",
        "[9223372036854775807 1] | math sum",
    ] {
        assert_ne!(host.run(src, base_state()).exit_code, 0, "{src}");
    }
    let date = host.run("'1970-01-01T01:00:00.25+01:00' | into datetime", base_state());
    assert_eq!(date.value, Value::Date(DateTime { utc_ns: 250_000_000, offset_secs: 3600 }));
}

#[test]
fn freq_and_sort_preserve_typed_values() {
    let mut host = FakeHost::new();
    let result = host.run("[1 '1' 1] | freq", base_state());
    let Value::Table(table) = result.value else { panic!("expected frequency table") };
    assert_eq!(table.nrows(), 2);
    assert_eq!(table.get_by_name(0, "count"), Some(&Value::Int(2)));
    assert_eq!(table.get_by_name(1, "value").and_then(Value::as_str), Some("1"));
    let sorted = host.run("[9007199254740993 9007199254740992.0] | sort | first", base_state());
    assert_eq!(sorted.value, Value::Float(9007199254740992.0));
}

#[test]
fn modern_data_shell_syntax_leading_pipe_brackets_projection_files_and_verbs() {
    use blaze_own::Share as _;
    let mut host = FakeHost::new();
    host.files.insert(
        "/work/Cargo.lock".into(),
        b"version = 4\n\n[[package]]\nname = \"adler2\"\nversion = \"2.0.1\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n\n[[package]]\nname = \"blaze-sh\"\nversion = \"0.0.0\"\ndependencies = [\"cfg-if\", \"once_cell\"]\n\n[[package]]\nname = \"blaze-core\"\nversion = \"0.0.0\"\ndependencies = [\"cfg-if\", \"libc\"]\n".to_vec(),
    );
    let mut st = EngineState::new("/work", &[], alloc());

    // 1. Bare structured data file + flatten+skip-nulls `[]` + `uniq` + `sort` + `count`!
    let deps = host.run("Cargo.lock.package.dependencies[] | uniq | sort", st.fork());
    assert_eq!(deps.exit_code, 0, "got {:?}", deps.value);
    match &deps.value {
        Value::List(l) => {
            assert_eq!(l.len(), 3);
            assert_eq!(l.get(0), Some(&Value::string("cfg-if", alloc())));
            assert_eq!(l.get(1), Some(&Value::string("libc", alloc())));
            assert_eq!(l.get(2), Some(&Value::string("once_cell", alloc())));
        }
        other => panic!("expected flattened deduped list, got {other:?}"),
    }

    // 2. Bare standalone data file (`Cargo.lock`, `(Cargo.toml)`) & chained `Cargo.toml.package.version`!
    let bare_lock = host.run("Cargo.lock", st.fork());
    assert_eq!(bare_lock.exit_code, 0, "got {:?}", bare_lock.value);
    assert!(matches!(bare_lock.value, Value::Record(_)), "expected Record, got {:?}", bare_lock.value);

    let bare_paren = host.run("(Cargo.toml).package.version", st.fork());
    assert_eq!(bare_paren.exit_code, 0, "got {:?}", bare_paren.value);
    assert_eq!(bare_paren.value, Value::string("0.1.0", alloc()));

    let ver = host.run("Cargo.toml.package.version", st.fork());
    assert_eq!(ver.exit_code, 0, "got {:?}", ver.value);
    assert_eq!(ver.value, Value::string("0.1.0", alloc()));

    // 3. Inline filter `[source == null]` + projection `.{name, v: .version}` + negative index `[-1]` + slice `[..2]`!
    let proj = host.run("Cargo.lock.package[source == null].{name, v: .version} | sort -name", st.fork());
    assert_eq!(proj.exit_code, 0, "got {:?}", proj.value);
    let Value::Table(tbl) = &proj.value else {
        panic!("expected projected table, got {:?}", proj.value);
    };
    assert_eq!(tbl.nrows(), 2);
    assert_eq!(tbl.get_by_name(0, "name").and_then(Value::as_str), Some("blaze-sh"));
    assert_eq!(tbl.get_by_name(0, "v").and_then(Value::as_str), Some("0.0.0"));
    assert_eq!(tbl.get_by_name(1, "name").and_then(Value::as_str), Some("blaze-core"));

    let last_pkg = host.run("Cargo.lock.package[-1].name", st.fork());
    assert_eq!(last_pkg.exit_code, 0, "got {:?}", last_pkg.value);
    assert_eq!(last_pkg.value, Value::string("blaze-core", alloc()));

    // `..` is inclusive (`0..=2` -> 3 items) and `..<` is exclusive (`0..2` -> 2 items).
    let first_two = host.run("Cargo.lock.package[..<2] | count", st.fork());
    assert_eq!(first_two.exit_code, 0, "got {:?}", first_two.value);
    assert_eq!(first_two.value, Value::Int(2));

    let first_three = host.run("Cargo.lock.package[..2] | count", st.fork());
    assert_eq!(first_three.exit_code, 0, "got {:?}", first_three.value);
    assert_eq!(first_three.value, Value::Int(3));

    // 4. Leading `|` continues from `$_`!
    st.set_var("_", proj.value.share(), false);
    let lead = host.run("| find \"core\" | count", st.fork());
    assert_eq!(lead.exit_code, 0, "got {:?}", lead.value);
    assert_eq!(lead.value, Value::Int(1));

    // 5. `freq`, `top`, and zero-param `map`!
    let freq = host.run("Cargo.lock.package.version | freq", st.fork());
    assert_eq!(freq.exit_code, 0, "got {:?}", freq.value);
    let Value::Table(ftbl) = &freq.value else {
        panic!("expected freq table, got {:?}", freq.value);
    };
    assert_eq!(ftbl.get_by_name(0, "value").and_then(Value::as_str), Some("0.0.0"));
    assert_eq!(ftbl.get_by_name(0, "count"), Some(&Value::Int(2)));

    let top = host.run("data.json | top 1 n | .0.name", st.fork());
    assert_eq!(top.exit_code, 0, "got {:?}", top.value);
    assert_eq!(top.value, Value::string("beta", alloc()));

    let mapped = host.run(r#"Cargo.lock.package | map $"(.name)@(.version)" | .0"#, st.fork());
    assert_eq!(mapped.exit_code, 0, "got {:?}", mapped.value);
    assert_eq!(mapped.value, Value::string("adler2@2.0.1", alloc()));
}

#[test]
fn parse_bounds_folded_expression_depth_but_allows_wide_lists() {
    for suffix in [" + 1", "[]"] {
        let mut src = StdString::from("1");
        for _ in 0..crate::parse::MAX_PARSE_DEPTH {
            src.push_str(suffix);
        }
        assert_eq!(err(crate::parse(&src, alloc())).kind, ErrorKind::Budget);
    }
    let mut wide = StdString::from("[");
    for _ in 0..crate::parse::MAX_PARSE_DEPTH {
        wide.push_str("1 + 1, ");
    }
    wide.push_str("1]");
    assert!(crate::parse(&wide, alloc()).is_ok());
}

#[test]
fn truncated_negative_match_patterns_report_parse_errors() {
    for src in ["match 1 { -", "match 1 { 0..-"] {
        assert_eq!(err(crate::parse(src, alloc())).kind, ErrorKind::Parse);
    }
}
