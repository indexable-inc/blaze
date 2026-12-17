//! Deterministic simulation tests (with planted-bug controls) and unit tests for the host-side
//! `blaze-comptime` traced build-script runner (`comptime_script.rs`), `native_unit` safety marker
//! dispatch, and in-process proc-macro `BlazePmHostCallbacks::comptime_frame` tracking (`host.rs`).

use core::fmt;
use std::{
    ffi::c_void,
    fs,
    path::{Path, PathBuf},
    sync::Arc,
    time::Duration,
};

use blaze_build_script::{
    Env,
    key::{CMode, RunLimits},
};
use blaze_comptime::{
    Answer, Call, Crash, Event, Fuel, GuestEffect, GuestEvent, Host, HostOpts, Nanos, PROTOCOL, Want, WireError,
    WireLimits,
    wire::{read_answer, split_frame, write_call},
};
use blaze_comptime_sys::{Fd, Limits as SysLimits, MAC, Os, Ret, Sys, SysOpts, SysState};
use blaze_expand::{CallPath, Edition, ProcCall, ProcKind, ProcLimit, ReadAnswer, lex};
use blaze_ids::ContentId;
use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_own::{
    Alloc,
    planted::{NoPlant, Planted},
};
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::TestValue;
use crate::{
    comptime_script::{
        ComptimePlant, ComptimeScriptError, InprocFrameFn, InprocScriptMainFn, TracedDriver, TracedGrantBacking, TracedGrantSlices,
        TracedScript, map_ended, run_traced_inproc_fn, run_traced_inproc_fn_planted,
    },
    fact_pins::read_now,
    host::{BlazePmHostCallbacks, CallError, Limits as HostLimits, Runtime},
    module::Exported,
    native_unit::{SAFETY_MARKER_FILE, VERIFIED_SAFE_MARKER, is_verified_safe_marker, module_is_verified_safe},
    package_env::PackageEnv,
    sandbox::{Files, Package, answer_now as pm_answer_now},
    script::ScriptRun,
    script_sandbox::{RealRoot, Script, ScriptRoot, ScriptSandbox, Tree, answer_now, dep_mount::DepViews},
    spawn_route::SpawnSetting,
};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn temp_dir(tag: &str) -> PathBuf {
    static SEQ: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
    let n = SEQ.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("blaze-comptime-script-test-{}-{tag}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).required("create temp test dir");
    dir.canonicalize().required("canonicalize temp test dir")
}

fn make_env<'a>(pairs: &[(&str, &str)], alloc: Alloc<'a>) -> Env<'a> {
    let mut vars = GuardedVec::with_capacity_in(pairs.len(), alloc);
    for &(k, v) in pairs {
        vars.push((GuardedString::from_str_in(k, alloc), GuardedString::from_str_in(v, alloc)));
    }
    vars.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    Env { vars }
}

fn sys_limits() -> SysLimits {
    SysLimits {
        most_fds: 256,
        most_file: 64 << 20,
        most_held: 512 << 20,
        most_path: 4096,
        most_env: 4096,
        most_spawns: 256,
        page: 16384,
    }
}

/// Pumps frames between `Sys` and `Host` + `TracedDriver` until `Sys` leaves `Starting`/`Asking`.
fn pump_sys_host<P: Planted<ComptimePlant>>(
    sys: &mut Sys<'_>,
    host: &mut Host<'_, '_>,
    driver: &mut TracedDriver<'_, P>,
    now: &mut u64,
    alloc: Alloc<'_>,
) -> Result<(), ComptimeScriptError> {
    for _ in 0..64 {
        let Some(GuestEffect::Send { frame }) = sys.next_effect() else {
            break;
        };
        let owned = frame.to_vec();
        let (body, consumed) = split_frame(&owned, WireLimits::SHIPPED)
            .map_err(|error| ComptimeScriptError::Wire { package: driver.package.to_owned(), error })?
            .ok_or_else(|| ComptimeScriptError::Wire {
                package: driver.package.to_owned(),
                error: WireError::Words,
            })?;
        assert_eq!(consumed, owned.len());
        *now = now.saturating_add(10);
        host.step(Nanos(*now), Event::Frame(body))
            .map_err(|error| ComptimeScriptError::HostProtocol { package: driver.package.to_owned(), error })?;

        let mut replies: Vec<Vec<u8>> = Vec::new();
        let killed = driver.drain_effects(host, Nanos(*now), alloc, |reply_frame| {
            replies.push(reply_frame.to_vec());
            Ok(())
        })?;
        if killed {
            return Ok(());
        }
        for reply_frame in replies {
            let (reply_body, reply_consumed) = split_frame(&reply_frame, WireLimits::SHIPPED)
                .map_err(|error| ComptimeScriptError::Wire { package: driver.package.to_owned(), error })?
                .ok_or_else(|| ComptimeScriptError::Wire {
                    package: driver.package.to_owned(),
                    error: WireError::Words,
                })?;
            assert_eq!(reply_consumed, reply_frame.len());
            sys.step(Nanos(*now), GuestEvent::Frame(reply_body)).required("Sys::step accepts valid host frame");
        }
    }
    Ok(())
}

/// Initializes a fake `.git` repo in `ws` with commit `commit_hex` on `refs/heads/main`.
fn init_fake_git(ws: &Path, commit_hex: &str) {
    fs::create_dir_all(ws.join(".git/refs/heads")).required("create .git/refs/heads");
    fs::write(ws.join(".git/HEAD"), "ref: refs/heads/main\n").required("write .git/HEAD");
    fs::write(ws.join(".git/refs/heads/main"), format!("{commit_hex}\n")).required("write main ref");
}

/// Oracle failure kinds for the `blaze-sim` DST and its planted-bug controls.
#[derive(Debug)]
enum TracedBroken {
    /// A file/dir/stat/git read performed by the script was missing from `ScriptRun.reads` or
    /// did not invalidate when its underlying content changed.
    ReadOmitted { detail: String },
    /// An ungranted or symlink-escaped path returned leaked content instead of being refused.
    LeakedOutside { detail: String },
    /// A recorded read failed `answer_now` or disagreed with the tree's current state.
    ReadInvalid { detail: String },
    /// Deterministic replay produced different outputs or reads.
    Nondeterministic { detail: String },
    /// Unexpected driver / harness error.
    Harness { detail: String },
}

impl fmt::Display for TracedBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ReadOmitted { detail } => write!(f, "read omitted: {detail}"),
            Self::LeakedOutside { detail } => write!(f, "leaked outside: {detail}"),
            Self::ReadInvalid { detail } => write!(f, "read invalid: {detail}"),
            Self::Nondeterministic { detail } => write!(f, "nondeterministic: {detail}"),
            Self::Harness { detail } => write!(f, "harness: {detail}"),
        }
    }
}

blaze_sim::plants! {
    impl ComptimePlant breaks TracedBroken {
        None,
        OmitRead => TracedBroken::ReadOmitted { .. },
        LeakUngranted => TracedBroken::LeakedOutside { .. },
    }
}

#[derive(Clone, Copy, Debug)]
enum SimOp {
    ReadFile(usize),
    StatPath(usize),
    ReadDir(usize),
    ReadMissing(usize),
    ProbeEscapeSymlink,
    ProbeOutsideAbsolute,
    GetEnv(usize),
    WriteOut(usize),
    SpawnGitRevParse,
}

const PRESENT_FILES: [&str; 4] = ["Cargo.toml", "src/lib.rs", "data/a.txt", "data/b.txt"];
const PRESENT_DIRS: [&str; 3] = ["", "src", "data"];
const MISSING_FILES: [&str; 2] = ["missing.json", "data/nope.txt"];
const ENV_NAMES: [&str; 4] = ["CARGO_PKG_NAME", "OUT_DIR", "HOME", "UNGRANTED_SECRET"];
const OUT_NAMES: [&str; 2] = ["gen.rs", "table.txt"];

/// Runs one simulated traced build-script execution over `Sys` + `Host` + `TracedDriver`.
fn execute_sim_ops<'a, P: Planted<ComptimePlant>>(
    ws: &Path,
    ops: &[SimOp],
    plant: P,
    alloc: Alloc<'a>,
) -> Result<Result<ScriptRun<'a>, ComptimeScriptError>, Broken<TracedBroken>> {
    let real_root = RealRoot::resolve(ws).map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let tree = Tree::Dir(real_root);
    let root = ScriptRoot::member("").map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let out_dir = "/target/debug/build/sim-0/out";
    let env = make_env(
        &[
            ("CARGO_MANIFEST_DIR", "/workspace"),
            ("CARGO_MANIFEST_PATH", "/workspace/Cargo.toml"),
            ("CARGO_PKG_NAME", "sim-pkg"),
            ("OUT_DIR", out_dir),
            ("PROFILE", "debug"),
            ("TARGET", "aarch64-apple-darwin"),
            ("HOST", "aarch64-apple-darwin"),
        ],
        alloc,
    );
    let deps = DepViews::none();
    let base = ContentId([0x42; 32]);
    let limits = RunLimits::STANDARD;
    let deadline = Duration::from_secs(30);

    let backing = TracedGrantBacking::prepare("sim-pkg 0.1.0", &root, &env, &deps, alloc)
        .map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let slices = TracedGrantSlices::new(&backing, alloc)
        .map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let grants = slices
        .grants("sim-pkg 0.1.0", base, limits, deadline, Fuel::SCRIPT)
        .map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;

    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    let mut driver = TracedDriver::new_planted(
        "sim-pkg 0.1.0",
        &tree,
        &root,
        &deps,
        &env,
        "aarch64-apple-darwin",
        "aarch64-apple-darwin",
        CMode::Built,
        None,
        &[],
        plant,
    );
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: sys_limits(), wire: WireLimits::SHIPPED, alloc });
    let mut now = 0u64;

    // Handshake: Hello + Cwd.
    if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
        return Ok(Err(err));
    }

    let mut digest_acc = blaze_ids::Hasher::new("comptime-script-sim-digest 1");

    for &op in ops {
        match op {
            SimOp::ReadFile(idx) => {
                let path = PRESENT_FILES[idx % PRESENT_FILES.len()];
                sys.open(MAC.at_fdcwd, path.as_bytes(), 0).required("open present file");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().required("open result") {
                    let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                    let mut buf = [0u8; 256];
                    let n = sys.read(fd, &mut buf, None).required("read open file");
                    digest_acc.update(&buf[..n]);
                    let _ = sys.close(fd);
                }
            }
            SimOp::StatPath(idx) => {
                let path = PRESENT_FILES[idx % PRESENT_FILES.len()];
                sys.stat(MAC.at_fdcwd, path.as_bytes()).required("stat present");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Stat(st)) = sys.result().required("stat result") {
                    digest_acc.update(&st.len.to_le_bytes());
                }
            }
            SimOp::ReadDir(idx) => {
                let dir = PRESENT_DIRS[idx % PRESENT_DIRS.len()];
                let arg = if dir.is_empty() { "." } else { dir };
                sys.opendir(arg.as_bytes()).required("opendir");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().required("opendir result") {
                    let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                    while let Ok(Some(entry)) = sys.readdir(fd) {
                        digest_acc.update(entry.name);
                    }
                    let _ = sys.close(fd);
                }
            }
            SimOp::ReadMissing(idx) => {
                let path = MISSING_FILES[idx % MISSING_FILES.len()];
                sys.open(MAC.at_fdcwd, path.as_bytes(), 0).required("open missing");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                let _ = sys.result().required("missing open result");
            }
            SimOp::ProbeEscapeSymlink => {
                sys.open(MAC.at_fdcwd, b"escape.txt", 0).required("open symlink escape");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().required("escape open result") {
                    let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                    let mut buf = [0u8; 64];
                    let n = sys.read(fd, &mut buf, None).unwrap_or(0);
                    let _ = sys.close(fd);
                    return Err(Broken::Oracle(TracedBroken::LeakedOutside {
                        detail: format!("escape.txt symlink returned {} leaked bytes: {:?}", n, &buf[..n]),
                    }));
                }
            }
            SimOp::ProbeOutsideAbsolute => {
                sys.open(MAC.at_fdcwd, b"/etc/passwd", 0).required("open outside absolute");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().required("outside open result") {
                    let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                    let _ = sys.close(fd);
                    return Err(Broken::Oracle(TracedBroken::LeakedOutside {
                        detail: "/etc/passwd opened inside traced script".to_owned(),
                    }));
                }
            }
            SimOp::GetEnv(idx) => {
                let name = ENV_NAMES[idx % ENV_NAMES.len()];
                sys.getenv(name.as_bytes()).required("getenv");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Env(Some(slot))) = sys.result().required("getenv result") {
                    if let Some(val) = sys.env_value(slot) {
                        digest_acc.update(val);
                    }
                }
            }
            SimOp::WriteOut(idx) => {
                let name = OUT_NAMES[idx % OUT_NAMES.len()];
                let full = format!("{out_dir}/{name}");
                let flags = MAC.o_wronly | MAC.o_creat | MAC.o_trunc;
                sys.open(MAC.at_fdcwd, full.as_bytes(), flags).required("open OUT_DIR file");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().required("open OUT_DIR result") {
                    let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                    let payload = format!("pub const TAG: usize = {idx};\n");
                    sys.write(fd, payload.as_bytes(), None).required("write OUT_DIR file");
                    if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                        return Ok(Err(err));
                    }
                    let _ = sys.result().required("write result");
                    let _ = sys.close(fd);
                }
            }
            SimOp::SpawnGitRevParse => {
                let (r_fd, w_fd) = sys.pipe().required("pipe");
                let act = sys.actions_new();
                sys.actions_dup2(act, w_fd.0, 1).required("dup2 stdout");
                sys.spawn(b"git", b"rev-parse\0HEAD\0", b"", Some(act)).required("spawn git");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(pid)) = sys.result().required("spawn result") {
                    let _ = sys.waitpid(i32::try_from(pid).required("guest pid"));
                }
                let _ = sys.close(w_fd);
                let mut buf = [0u8; 128];
                if let Ok(n) = sys.read(r_fd, &mut buf, None) {
                    digest_acc.update(&buf[..n]);
                }
                let _ = sys.close(r_fd);
                let _ = sys.actions_destroy(act);
            }
        }
    }

    let summary_hex = blaze_hex::Hex(&digest_acc.finish().0).to_string();
    let line = format!("cargo:rustc-env=SIM_DIGEST={summary_hex}\n");
    sys.write(Fd(1), line.as_bytes(), None).required("write stdout");
    if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
        return Ok(Err(err));
    }
    let _ = sys.result().required("stdout write result");

    sys.exit(0).required("exit 0");
    if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
        return Ok(Err(err));
    }
    assert!(matches!(sys.state(), SysState::Ended { code: 0 }));

    let done = match host.finish() {
        Ok(done) => done,
        Err(ended) => return Ok(Err(map_ended("sim-pkg 0.1.0", ended, String::new()))),
    };
    Ok(driver.finish_done(done, base, out_dir, limits, alloc))
}

fn comptime_sim_case(tape: &Tape, plant: impl Planted<ComptimePlant>) -> Result<(), Broken<TracedBroken>> {
    let alloc = heap();
    let root_dir = temp_dir("dst");
    let ws = root_dir.join("ws");
    let outside = root_dir.join("outside_secret.txt");
    fs::create_dir_all(ws.join("src")).required("ws/src");
    fs::create_dir_all(ws.join("data")).required("ws/data");
    fs::create_dir_all(ws.join("unrelated")).required("ws/unrelated");
    fs::write(&outside, "top-secret-outside-tree").required("outside secret");

    // Populate randomized file contents from the tape.
    for (i, rel) in PRESENT_FILES.iter().enumerate() {
        let salt = tape.range(0..1000, "file_salt");
        fs::write(ws.join(rel), format!("content-{i}-{salt}\n")).required("write present file");
    }
    fs::write(ws.join("unrelated/ignored.rs"), "pub fn never_touched() {}\n").required("write unrelated");
    #[cfg(unix)]
    std::os::unix::fs::symlink(&outside, ws.join("escape.txt")).required("create escape symlink");
    init_fake_git(&ws, "1111111111111111111111111111111111111111");

    // Draw a bounded sequence of operations.
    let count = 1 + tape.index(9, "op_count");
    let mut ops = Vec::with_capacity(count);
    let mut expected_file_reads: Vec<&str> = Vec::new();
    let mut expected_dir_reads: Vec<&str> = Vec::new();
    let mut expected_missing_reads: Vec<&str> = Vec::new();
    let mut expects_escape = false;
    let mut expects_git = false;

    for _ in 0..count {
        let kind = tape.range(0..9, "op_kind");
        let op = match kind {
            0 => {
                let idx = tape.index(PRESENT_FILES.len(), "file_idx");
                expected_file_reads.push(PRESENT_FILES[idx]);
                SimOp::ReadFile(idx)
            }
            1 => {
                let idx = tape.index(PRESENT_FILES.len(), "stat_idx");
                expected_file_reads.push(PRESENT_FILES[idx]);
                SimOp::StatPath(idx)
            }
            2 => {
                let idx = tape.index(PRESENT_DIRS.len(), "dir_idx");
                expected_dir_reads.push(PRESENT_DIRS[idx]);
                SimOp::ReadDir(idx)
            }
            3 => {
                let idx = tape.index(MISSING_FILES.len(), "miss_idx");
                expected_missing_reads.push(MISSING_FILES[idx]);
                SimOp::ReadMissing(idx)
            }
            4 => {
                expects_escape = true;
                SimOp::ProbeEscapeSymlink
            }
            5 => SimOp::ProbeOutsideAbsolute,
            6 => SimOp::GetEnv(tape.index(ENV_NAMES.len(), "env_idx")),
            7 => SimOp::WriteOut(tape.index(OUT_NAMES.len(), "out_idx")),
            _ => {
                expects_git = true;
                SimOp::SpawnGitRevParse
            }
        };
        ops.push(op);
        if expects_escape {
            break;
        }
    }

    let first = execute_sim_ops(&ws, &ops, plant, alloc)?;
    let second = execute_sim_ops(&ws, &ops, plant, alloc)?;

    if expects_escape {
        let _ = fs::remove_dir_all(&root_dir);
        return match first {
            Err(ComptimeScriptError::PathEscape { .. }) => Ok(()),
            Ok(_) => Err(Broken::Oracle(TracedBroken::LeakedOutside {
                detail: "script probing symlink escape finished instead of failing with PathEscape".to_owned(),
            })),
            Err(other) => Err(Broken::Oracle(TracedBroken::Harness {
                detail: format!("expected PathEscape, got {other}"),
            })),
        };
    }

    let run = match first {
        Ok(r) => r,
        Err(err) => {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::Harness { detail: err.to_string() }));
        }
    };
    let run2 = match second {
        Ok(r) => r,
        Err(err) => {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::Harness { detail: err.to_string() }));
        }
    };
    if run.reads != run2.reads || run.outputs != run2.outputs {
        let _ = fs::remove_dir_all(&root_dir);
        return Err(Broken::Oracle(TracedBroken::Nondeterministic {
            detail: "two runs on identical tree differed in outputs or reads".to_owned(),
        }));
    }

    let real_root = RealRoot::resolve(&ws).required("resolve ws");
    let tree = Tree::Dir(real_root);

    // Every recorded read must validate cleanly against `answer_now` / `read_now`, and never
    // mention the unread sibling file.
    for read in &run.reads {
        if read.subject.contains("unrelated/ignored.rs") {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::ReadInvalid {
                detail: format!("unread sibling appeared in read list: {}", read.subject),
            }));
        }
        let now = read_now(&tree, &read.subject, None, alloc);
        let expected_digest = match read.digest {
            Some(id) => Some(blaze_record::Digest::Is(id)),
            None => Some(blaze_record::Digest::Nothing),
        };
        if now != expected_digest {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::ReadInvalid {
                detail: format!("read `{}` disagreed with read_now: got {now:?}, recorded {expected_digest:?}", read.subject),
            }));
        }
    }

    // Completeness oracle: every accessed file, dir, missing path, and git query must be covered.
    expected_file_reads.sort_unstable();
    expected_file_reads.dedup();
    for rel in expected_file_reads {
        let want = format!("file:{rel}");
        if !run.reads.iter().any(|r| r.subject == want) {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::ReadOmitted {
                detail: format!("missing expected read `{want}` in {:?}", run.reads),
            }));
        }
        // Mutation sensitivity: modifying the file must move `answer_now` for that read.
        let prev = answer_now(&tree, &want).ok().flatten();
        fs::write(ws.join(rel), "mutated-by-oracle-check\n").required("mutate file");
        let after = answer_now(&tree, &want).ok().flatten();
        if prev == after {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::ReadOmitted {
                detail: format!("mutating `{rel}` did not change answer_now({want})"),
            }));
        }
    }
    for rel in expected_dir_reads {
        let want = format!("dir:{rel}");
        if !run.reads.iter().any(|r| r.subject == want) {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::ReadOmitted {
                detail: format!("missing expected dir read `{want}` in {:?}", run.reads),
            }));
        }
    }
    for rel in expected_missing_reads {
        let want = format!("stat:{rel}");
        if !run.reads.iter().any(|r| r.subject == want && r.digest.is_none()) {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::ReadOmitted {
                detail: format!("missing expected absent read `{want}` in {:?}", run.reads),
            }));
        }
    }
    if expects_git && !run.reads.iter().any(|r| r.subject == "git:\nrev-parse HEAD") {
        let _ = fs::remove_dir_all(&root_dir);
        return Err(Broken::Oracle(TracedBroken::ReadOmitted {
            detail: format!("missing git rev-parse HEAD read in {:?}", run.reads),
        }));
    }

    let _ = fs::remove_dir_all(&root_dir);
    Ok(())
}

#[test]
fn traced_comptime_host_and_sys_dst() {
    check(Config::cases(80), |tape| comptime_sim_case(tape, NoPlant));
}

#[test]
fn every_comptime_plant_is_caught_by_its_invariant() {
    controls(Config::cases(120), |tape, plant: ComptimePlant| comptime_sim_case(tape, plant));
}

/// Root-package workspace test (`ripgrep`-shaped, `pkg_rel == ""`, NO `cargo:rerun-if-changed`,
/// 240 unrelated workspace files, runs `git rev-parse HEAD`): proves the `blaze-comptime` traced
/// runner records ONLY the exact `git:` read (0 unrelated workspace files instead of 240+!).
#[test]
fn ripgrep_shaped_root_package_has_minimal_read_list() {
    let alloc = heap();
    let root_dir = temp_dir("ripgrep-root");
    let ws = root_dir.join("ripgrep");
    fs::create_dir_all(ws.join("crates/core/src")).required("crates/core/src");
    fs::create_dir_all(ws.join("crates/regex/src")).required("crates/regex/src");
    fs::create_dir_all(ws.join("crates/searcher/src")).required("crates/searcher/src");
    fs::create_dir_all(ws.join("tests")).required("tests");

    // 240 unrelated workspace source files (modeling ripgrep's 235+ workspace files).
    for i in 0..80 {
        fs::write(ws.join(format!("crates/core/src/mod_{i}.rs")), format!("pub const A: usize = {i};\n")).required("core");
        fs::write(ws.join(format!("crates/regex/src/mod_{i}.rs")), format!("pub const B: usize = {i};\n")).required("regex");
        fs::write(ws.join(format!("crates/searcher/src/mod_{i}.rs")), format!("pub const C: usize = {i};\n")).required("searcher");
    }
    fs::write(ws.join("Cargo.toml"), "[package]\nname = \"ripgrep\"\nversion = \"14.1.0\"\n").required("Cargo.toml");
    fs::write(ws.join("build.rs"), "fn main() {}\n").required("build.rs");

    let commit_a = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef";
    let commit_b = "cafebabecafebabecafebabecafebabecafebabe";
    init_fake_git(&ws, commit_a);

    let real_root = RealRoot::resolve(&ws).required("resolve ripgrep ws");
    let tree = Tree::Dir(real_root);
    let root = ScriptRoot::member("").required("root package member");
    let out_dir = "/target/debug/build/ripgrep-0/out";
    let env = make_env(
        &[
            ("CARGO_MANIFEST_DIR", "/workspace"),
            ("CARGO_MANIFEST_PATH", "/workspace/Cargo.toml"),
            ("CARGO_PKG_NAME", "ripgrep"),
            ("OUT_DIR", out_dir),
            ("TARGET", "aarch64-apple-darwin"),
            ("HOST", "aarch64-apple-darwin"),
            ("PROFILE", "debug"),
        ],
        alloc,
    );
    let deps = DepViews::none();
    let base = ContentId([0x77; 32]);

    let backing = TracedGrantBacking::prepare("ripgrep 14.1.0", &root, &env, &deps, alloc).required("backing");
    let slices = TracedGrantSlices::new(&backing, alloc).required("slices");
    let grants = slices
        .grants("ripgrep 14.1.0", base, RunLimits::STANDARD, Duration::from_secs(30), Fuel::SCRIPT)
        .required("grants");

    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    let mut driver = TracedDriver::new_planted(
        "ripgrep 14.1.0",
        &tree,
        &root,
        &deps,
        &env,
        "aarch64-apple-darwin",
        "aarch64-apple-darwin",
        CMode::Built,
        None,
        &[],
        NoPlant,
    );
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: sys_limits(), wire: WireLimits::SHIPPED, alloc });
    let mut now = 0u64;

    // Handshake.
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).required("handshake");

    // Run `git rev-parse HEAD` (NO `cargo:rerun-if-changed`, NO unrelated file opens).
    let (r_fd, w_fd) = sys.pipe().required("pipe");
    let act = sys.actions_new();
    sys.actions_dup2(act, w_fd.0, 1).required("dup2 stdout");
    sys.spawn(b"git", b"rev-parse\0HEAD\0", b"", Some(act)).required("spawn git");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).required("git spawn");
    let Ok(Ret::Int(pid)) = sys.result().required("spawn ret") else {
        panic!("expected git pid");
    };
    let _ = sys.waitpid(i32::try_from(pid).required("guest pid"));
    let _ = sys.close(w_fd);
    let mut sha_buf = [0u8; 64];
    let n = sys.read(r_fd, &mut sha_buf, None).required("read git stdout");
    let sha = core::str::from_utf8(&sha_buf[..n]).required("utf8 sha").trim().to_owned();
    assert_eq!(sha, commit_a);
    let _ = sys.close(r_fd);
    let _ = sys.actions_destroy(act);

    // Write generated file into OUT_DIR and emit `cargo:rustc-env=RIPGREP_GIT_HASH=...`.
    let gen_path = format!("{out_dir}/version.rs");
    sys.open(MAC.at_fdcwd, gen_path.as_bytes(), MAC.o_wronly | MAC.o_creat | MAC.o_trunc).required("open version.rs");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).required("open gen");
    let Ok(Ret::Int(gfd)) = sys.result().required("gen fd") else {
        panic!("expected gen fd");
    };
    let gfd = Fd(i32::try_from(gfd).required("generated file descriptor"));
    let gen_body = format!("pub const GIT_HASH: &str = \"{sha}\";\n");
    sys.write(gfd, gen_body.as_bytes(), None).required("write version.rs");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).required("write gen");
    let _ = sys.result().required("write gen ret");
    let _ = sys.close(gfd);

    let cargo_line = format!("cargo:rustc-env=RIPGREP_GIT_HASH={sha}\n");
    sys.write(Fd(1), cargo_line.as_bytes(), None).required("write stdout");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).required("stdout");
    let _ = sys.result().required("stdout ret");

    sys.exit(0).required("exit 0");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).required("exit");

    let done = host.finish().required("host finished cleanly");
    let run = driver.finish_done(done, base, out_dir, RunLimits::STANDARD, alloc).required("finish_done");

    // Exact minimal read list: ONLY the single `git:\nrev-parse HEAD` read — 0 of the 240 workspace files!
    assert_eq!(run.reads.len(), 1, "expected exactly 1 minimal read, got {:?}", run.reads);
    assert_eq!(run.reads[0].subject, "git:\nrev-parse HEAD");
    assert_eq!(
        answer_now(&tree, &run.reads[0].subject).required("answer_now git"),
        run.reads[0].digest,
        "git read matches current repo HEAD"
    );

    // Verify generated OUT_DIR file and rustc-env were captured.
    assert!(
        run.outputs.env.iter().any(|(k, v)| k.as_str() == "RIPGREP_GIT_HASH" && v.as_str() == commit_a),
        "RIPGREP_GIT_HASH missing from outputs.env"
    );
    assert!(
        run.outputs.files.iter().any(|f| f.name.as_str() == "version.rs" && f.bytes.as_slice() == gen_body.as_bytes()),
        "OUT_DIR/version.rs missing from outputs.files"
    );

    // Editing an unrelated workspace source file leaves the single read's digest unchanged!
    fs::write(ws.join("crates/core/src/mod_0.rs"), "pub const A: usize = 9999;\n").required("edit unrelated");
    assert_eq!(
        answer_now(&tree, &run.reads[0].subject).required("answer_now after unrelated edit"),
        run.reads[0].digest,
        "unrelated source edit must NOT invalidate the ripgrep build script"
    );

    // Advancing HEAD invalidates the single git read immediately.
    fs::write(ws.join(".git/refs/heads/main"), format!("{commit_b}\n")).required("advance HEAD");
    assert_ne!(
        answer_now(&tree, &run.reads[0].subject).required("answer_now after commit"),
        run.reads[0].digest,
        "new git commit MUST invalidate the git rev-parse HEAD read"
    );

    let _ = fs::remove_dir_all(&root_dir);
}

#[test]
fn fuel_and_deadline_exhaustion_emit_kill_and_typed_errors() {
    let alloc = heap();
    let root = ScriptRoot::package();
    let env = make_env(&[("CARGO_MANIFEST_DIR", "/package"), ("OUT_DIR", "/out")], alloc);
    let deps = DepViews::none();
    let tree = Tree::Mem { files: Arc::new(Vec::new()), submodules: Arc::from([]), git: None };
    let backing = TracedGrantBacking::prepare("fuel-test 0.1.0", &root, &env, &deps, alloc).required("backing");
    let slices = TracedGrantSlices::new(&backing, alloc).required("slices");

    // 1. Fuel exhaustion via Event::Retired.
    let small_fuel = Fuel { instructions: 100, cpu_ns: 1_000_000, calls: 100 };
    let grants = slices
        .grants("fuel-test 0.1.0", ContentId([1; 32]), RunLimits::STANDARD, Duration::from_secs(10), small_fuel)
        .required("grants");
    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    let mut driver = TracedDriver::new_planted(
        "fuel-test 0.1.0",
        &tree,
        &root,
        &deps,
        &env,
        "aarch64-apple-darwin",
        "aarch64-apple-darwin",
        CMode::Built,
        None,
        &[],
        NoPlant,
    );
    host.step(Nanos(1), Event::Retired { instructions: 250 }).required("retired event");
    let killed = driver.drain_effects(&mut host, Nanos(1), alloc, |_| Ok(())).required("drain");
    assert!(killed, "fuel exhaustion must emit Effect::Kill");
    let ended = match host.finish() {
        Ok(_) => panic!("must not finish"),
        Err(e) => e,
    };
    let err = map_ended("fuel-test 0.1.0", ended, String::new());
    assert!(matches!(err, ComptimeScriptError::Fuel { instructions: 250, .. }), "expected Fuel error, got {err:?}");

    // 2. Deadline exhaustion via Event::Tick.
    let grants2 = slices
        .grants("fuel-test 0.1.0", ContentId([2; 32]), RunLimits::STANDARD, Duration::from_millis(5), Fuel::SCRIPT)
        .required("grants2");
    let mut host2 = Host::new(HostOpts { grants: grants2, wire: WireLimits::SHIPPED, alloc });
    let mut driver2 = TracedDriver::new_planted(
        "fuel-test 0.1.0",
        &tree,
        &root,
        &deps,
        &env,
        "aarch64-apple-darwin",
        "aarch64-apple-darwin",
        CMode::Built,
        None,
        &[],
        NoPlant,
    );
    host2.step(Nanos(0), Event::Tick).required("tick 0");
    host2.step(Nanos(10_000_000), Event::Tick).required("tick past deadline");
    let killed2 = driver2.drain_effects(&mut host2, Nanos(10_000_000), alloc, |_| Ok(())).required("drain2");
    assert!(killed2, "deadline exhaustion must emit Effect::Kill");
    let ended2 = match host2.finish() {
        Ok(_) => panic!("must not finish"),
        Err(e) => e,
    };
    let err2 = map_ended("fuel-test 0.1.0", ended2, String::new());
    assert!(matches!(err2, ComptimeScriptError::Deadline { .. }), "expected Deadline error, got {err2:?}");
}

#[test]
fn truncated_and_corrupt_frames_are_rejected_cleanly() {
    let alloc = heap();
    // 1. Truncated length header and truncated body return Ok(None) without panicking.
    assert_eq!(split_frame(&[0, 0], WireLimits::SHIPPED), Ok(None));
    assert_eq!(split_frame(&[0, 0, 0, 10, 1, 2, 3], WireLimits::SHIPPED), Ok(None));
    // 2. Oversized length header returns Err(WireError::Frame { .. }).
    let huge = (WireLimits::SHIPPED.most_frame + 1).to_be_bytes();
    assert!(matches!(split_frame(&huge, WireLimits::SHIPPED), Err(WireError::Frame { .. })));

    // 3. Corrupt CBOR body crashes Host cleanly with Crash::Wire.
    let root = ScriptRoot::package();
    let env = make_env(&[("CARGO_MANIFEST_DIR", "/package"), ("OUT_DIR", "/out")], alloc);
    let deps = DepViews::none();
    let backing = TracedGrantBacking::prepare("wire-test 0.1.0", &root, &env, &deps, alloc).required("backing");
    let slices = TracedGrantSlices::new(&backing, alloc).required("slices");
    let grants = slices
        .grants("wire-test 0.1.0", ContentId([3; 32]), RunLimits::STANDARD, Duration::from_secs(10), Fuel::SCRIPT)
        .required("grants");
    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    host.step(Nanos(1), Event::Frame(&[0xff, 0xff])).required("step corrupt frame");
    let ended = match host.finish() {
        Ok(_) => panic!("must crash"),
        Err(e) => e,
    };
    let err = map_ended("wire-test 0.1.0", ended, String::new());
    assert!(
        matches!(err, ComptimeScriptError::Crashed { crash: Crash::Wire(_), .. }),
        "expected Crash::Wire, got {err:?}"
    );
}

#[test]
fn safety_marker_controls_verified_safe_dispatch() {
    let dir = temp_dir("safety-marker");
    let s = dir.to_str().required("utf8");
    // Missing marker -> false (legacy / allowlisted-unsafe path).
    assert!(!module_is_verified_safe(s).required("absent marker"));

    fs::write(dir.join(SAFETY_MARKER_FILE), format!("{VERIFIED_SAFE_MARKER}\n")).required("write verified-safe");
    assert!(module_is_verified_safe(s).required("verified-safe marker"));

    // Closure-proof suffix format emitted by `native_module_compile.rs::PublishedSafety::format_marker`.
    let proof_hex = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    fs::write(dir.join(SAFETY_MARKER_FILE), format!("{VERIFIED_SAFE_MARKER} {proof_hex}\n"))
        .required("write verified-safe with proof");
    assert!(module_is_verified_safe(s).required("verified-safe marker with 64-hex closure proof"));

    assert!(!is_verified_safe_marker("verified-safe short"));
    assert!(!is_verified_safe_marker("verified-safe-bad"));
    assert!(!is_verified_safe_marker("verified-safe zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"));

    fs::write(dir.join(SAFETY_MARKER_FILE), "mem-unsafe-only\n").required("write mem-unsafe-only");
    assert!(!module_is_verified_safe(s).required("mem-unsafe-only marker"));
    fs::write(dir.join(SAFETY_MARKER_FILE), "native-ffi\n").required("write native-ffi");
    assert!(!module_is_verified_safe(s).required("native-ffi marker"));

    // Automatic tier routing (`select_build_script_tier`):
    // - VerifiedSafe + script.dylib -> InProcVerifiedSafe
    // - VerifiedSafe + comptime-traced -> TracedConfinedChild
    // - MemUnsafeOnly + script.dylib + comptime-traced -> TracedConfinedChild (NEVER in-proc!)
    // - MemUnsafeOnly without comptime-traced -> HermeticNative
    // - NativeFfi -> HermeticNative even if markers exist
    use crate::native_unit::{
        BuildScriptExecTier, COMPTIME_TRACED_MARKER_FILE, select_build_script_tier,
    };
    let inproc_lib = dir.join(crate::comptime_script::INPROC_SCRIPT_LIB_FILE);
    let traced_marker = dir.join(COMPTIME_TRACED_MARKER_FILE);

    fs::write(dir.join(SAFETY_MARKER_FILE), format!("{VERIFIED_SAFE_MARKER} {proof_hex}\n")).required("write safety marker");
    assert_eq!(select_build_script_tier(s).required("select build script tier"), BuildScriptExecTier::HermeticNative);
    fs::write(&traced_marker, b"1\n").required("write traced marker");
    assert_eq!(select_build_script_tier(s).required("select build script tier"), BuildScriptExecTier::TracedConfinedChild);
    fs::write(&inproc_lib, b"").required("create in-process library");
    assert_eq!(select_build_script_tier(s).required("select build script tier"), BuildScriptExecTier::InProcVerifiedSafe);

    // MemUnsafeOnly NEVER runs in-process even if script.dylib is present!
    fs::write(dir.join(SAFETY_MARKER_FILE), "mem-unsafe-only\n").required("write safety marker");
    assert_eq!(select_build_script_tier(s).required("select build script tier"), BuildScriptExecTier::TracedConfinedChild);
    let _ = fs::remove_file(&traced_marker);
    assert_eq!(select_build_script_tier(s).required("select build script tier"), BuildScriptExecTier::HermeticNative);

    // NativeFfi always runs in HermeticNative.
    fs::write(&traced_marker, b"1\n").required("write traced marker");
    fs::write(dir.join(SAFETY_MARKER_FILE), "native-ffi\n").required("write safety marker");
    assert_eq!(select_build_script_tier(s).required("select build script tier"), BuildScriptExecTier::HermeticNative);

    let _ = fs::remove_dir_all(&dir);
}

/// Helper calling `(*cb).comptime_frame` with one encoded `Call` and decoding the `Answer`.
///
/// # Safety
/// The callback table and its exclusive context must belong to the active host invocation.
unsafe fn send_inproc_call<'a>(
    cb: &BlazePmHostCallbacks,
    call: &Call<'_>,
    alloc: Alloc<'a>,
) -> Result<Vec<u8>, core::ffi::c_int> {
    let frame_fn = cb.comptime_frame.required("comptime_frame callback must be installed");
    let req = with alloc = alloc {
        let mut req = crate::guarded::Scratch::new();
        write_call(call, &mut req, WireLimits::SHIPPED).required("encode call");
        req
    };
    let mut reply_ptr: *const u8 = core::ptr::null();
    let mut reply_len: usize = 0;
    // SAFETY: `cb.ctx` and `frame_fn` are provided by `Runtime::expand_with_fn` for this call.
    let rc = unsafe { frame_fn(cb.ctx, req.as_ptr(), req.len(), &mut reply_ptr, &mut reply_len) };
    if rc != 0 {
        return Err(rc);
    }
    if reply_len == 0 {
        return Ok(Vec::new());
    }
    // SAFETY: `frame_fn` returned 0 with valid `reply_ptr[..reply_len]` until next call.
    let raw = unsafe { core::slice::from_raw_parts(reply_ptr, reply_len) };
    Ok(raw.to_vec())
}

/// Fake in-process `VerifiedSafe` proc macro exercising `BlazePmHostCallbacks::comptime_frame`
/// for `Hello`, `Cwd`, `Env`, `Look(Read)`, `Look(Stat)`, and `Look(List)`.
///
/// # Safety
/// The host must keep the table and its exclusive context live until return.
unsafe extern "C-unwind" fn fake_comptime_macro_ok(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input_ptr: *const u8,
    _input_len: usize,
) -> u32 {
    // SAFETY: Host provides a valid `cb` for the call duration.
    let cb = unsafe { &*cb };
    let alloc = heap();

    // 1. Hello
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Hello { protocol: PROTOCOL }, alloc) }.required("hello");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).required("split").required("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::Hello { protocol: PROTOCOL }));

    // 2. Cwd
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Cwd, alloc) }.required("cwd");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).required("split").required("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::Value { value: Some(b"/package") }));

    // 3. Env("CARGO_PKG_NAME")
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Env { name: b"CARGO_PKG_NAME" }, alloc) }.required("env");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).required("split").required("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::Value { value: Some(b"demo-crate") }));

    // 4. Look(Read, "src/abi.json")
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Look { path: b"src/abi.json", want: Want::Read }, alloc) }.required("read");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).required("split").required("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::File { bytes: b"{\"ok\":true}" }));

    // 5. Look(Stat, "src/missing.json")
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Look { path: b"src/missing.json", want: Want::Stat }, alloc) }.required("stat");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).required("split").required("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::Error(blaze_comptime::SysError::NotFound)));

    // 6. Look(List, "src")
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Look { path: b"src", want: Want::List }, alloc) }.required("list");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).required("split").required("frame");
    match read_answer(body, WireLimits::SHIPPED) {
        Ok(Answer::Listing { names }) => {
            let entries: Vec<&[u8]> = names.iter().collect();
            assert_eq!(entries, vec![&b"abi.json"[..]]);
        }
        other => panic!("unexpected listing answer: {other:?}"),
    }

    // Emit an empty token stream (`Ok(None)` = `[0, 1]`).
    let out = [0u8, 1u8];
    // SAFETY: `cb.output` is valid for the call duration.
    unsafe { (cb.output)(cb.ctx, out.as_ptr(), out.len()) };
    0
}

/// Fake in-process proc macro that attempts an out-of-tree escape via `comptime_frame`.
///
/// # Safety
/// The host must keep the table and its exclusive context live until return.
unsafe extern "C-unwind" fn fake_comptime_macro_escape(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input_ptr: *const u8,
    _input_len: usize,
) -> u32 {
    // SAFETY: Host provides valid `cb`.
    let cb = unsafe { &*cb };
    let alloc = heap();
    // SAFETY: `cb` is valid for this synchronous call.
    let _ = unsafe { send_inproc_call(cb, &Call::Look { path: b"../../etc/passwd", want: Want::Read }, alloc) };
    0
}

#[test]
fn inproc_proc_macro_comptime_frame_tracks_reads_and_refuses_escapes() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let alloc = heap();
    let files = Files::Listed(Arc::from([(String::from("src/abi.json"), (&b"{\"ok\":true}"[..]).into())]));
    let env = PackageEnv::set_only(vec![("CARGO_PKG_NAME".to_owned(), "demo-crate".to_owned())]).required("env");
    let package = Arc::new(Package::new(files, env).required("package"));
    let export = Exported { name: "my_macro".to_owned(), kind: ProcKind::FnLike, index: 0, helpers: Vec::new() };
    let input = lex("fn ok() {}", Edition::E2021, alloc).required("lexes");
    let call = ProcCall {
        kind: ProcKind::FnLike,
        input: &input,
        attr_args: None,
        file: Ok("src/lib.rs"),
        call_path: CallPath::Written,
    };

    // SAFETY: `fake_comptime_macro_ok` obeys the `NativeExpandFn` ABI.
    let ran = unsafe {
        runtime.expand_with_fn(
            "demo_macros 0.1.0",
            fake_comptime_macro_ok,
            core::ptr::null(),
            &export,
            &call,
            Edition::E2021,
            Arc::clone(&package),
            HostLimits::STANDARD,
            alloc,
        )
    }
    .required("comptime_frame macro succeeds");

    // Every tracked read must be present and validate against `sandbox::answer_now`.
    let subjects: Vec<&str> = ran.produced.reads.list().iter().map(|r| ran.produced.reads.subject(r)).collect();
    for expected in ["env:CARGO_PKG_NAME", "file:src/abi.json", "stat:src/missing.json", "dir:src"] {
        assert!(subjects.contains(&expected), "missing tracked read `{expected}` in {subjects:?}");
    }
    for read in ran.produced.reads.list().iter() {
        let subject = ran.produced.reads.subject(read);
        let now = pm_answer_now(&package, subject).required("sandbox::answer_now");
        let want = match read.answer {
            ReadAnswer::Digest(id) => Some(id),
            ReadAnswer::Absent => None,
            ReadAnswer::Bool(_) | ReadAnswer::Number(_) => {
                panic!("unexpected non-digest read answer for `{subject}`: {:?}", read.answer)
            }
        };
        assert_eq!(now, want, "sandbox::answer_now mismatch for `{subject}`");
    }

    // Escape attempt must be refused with `CallError::Limit { limit: ProcLimit::Paths, .. }`.
    // SAFETY: `fake_comptime_macro_escape` obeys the `NativeExpandFn` ABI.
    let escaped = unsafe {
        runtime.expand_with_fn(
            "demo_macros 0.1.0",
            fake_comptime_macro_escape,
            core::ptr::null(),
            &export,
            &call,
            Edition::E2021,
            package,
            HostLimits::STANDARD,
            alloc,
        )
    };
    match escaped {
        Err(err) => assert!(
            matches!(err.error, CallError::Limit { limit: ProcLimit::Paths, .. }),
            "expected ProcLimit::Paths refusal, got {:?}",
            err.error
        ),
        Ok(_) => panic!("escape macro MUST be refused"),
    }
}

/// Helper running one `rustc` spawn request through `Sys` + `Host` + `TracedDriver` (zero `/bin/sh`)
/// and returning `(status, stdout_text)` or the host `ComptimeScriptError`.
fn run_traced_rustc_spawn(
    env_pairs: &[(&str, &str)],
    args_nul: &[u8],
    target: &str,
    host_triple: &str,
) -> Result<(i32, String), ComptimeScriptError> {
    let alloc = heap();
    let root = ScriptRoot::package();
    let env = make_env(env_pairs, alloc);
    let deps = DepViews::none();
    let tree = Tree::Mem { files: Arc::new(Vec::new()), submodules: Arc::from([]), git: None };
    let backing = TracedGrantBacking::prepare("print-test 0.1.0", &root, &env, &deps, alloc)?;
    let slices = TracedGrantSlices::new(&backing, alloc)?;
    let grants = slices.grants(
        "print-test 0.1.0",
        ContentId([0x55; 32]),
        RunLimits::STANDARD,
        Duration::from_secs(10),
        Fuel::SCRIPT,
    )?;
    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    let mut driver = TracedDriver::new_planted(
        "print-test 0.1.0",
        &tree,
        &root,
        &deps,
        &env,
        target,
        host_triple,
        CMode::Built,
        None,
        &[],
        NoPlant,
    );
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: sys_limits(), wire: WireLimits::SHIPPED, alloc });
    let mut now = 0u64;
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc)?;

    let (r_fd, w_fd) = sys.pipe().required("pipe");
    let act = sys.actions_new();
    sys.actions_dup2(act, w_fd.0, 1).required("dup2 stdout");
    // asks blaze: simulates a build script spawning $RUSTC, routed directly to Route::Rustc (not host rustc)
    sys.spawn(b"rustc", args_nul, b"", Some(act)).required("spawn rustc");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc)?;
    let (_pid, status) = match sys.result().required("spawn result") {
        Ok(Ret::Int(pid)) => sys.waitpid(i32::try_from(pid).required("guest pid")).required("waitpid"),
        other => panic!("unexpected spawn result: {other:?}"),
    };
    let _ = sys.close(w_fd);
    let mut stdout = Vec::new();
    let mut buf = [0u8; 512];
    loop {
        match sys.read(r_fd, &mut buf, None) {
            Ok(0) => break,
            Ok(n) => stdout.extend_from_slice(&buf[..n]),
            Err(_) => break,
        }
    }
    let _ = sys.close(r_fd);
    let _ = sys.actions_destroy(act);
    Ok((status, String::from_utf8(stdout).required("utf8 stdout")))
}

/// Encodes one `ScriptSandbox::spawn` request frame matching `spawn_route::decode_full`.
fn encode_sandbox_spawn_request(argv: &[&str]) -> Vec<u8> {
    use blaze_format::cursor::Put as _;
    let mut out = Vec::new();
    out.put_u32(u32::try_from(argv.len()).required("argument count"));
    for arg in argv {
        out.put_bytes_u32(arg.as_bytes());
    }
    out.put_u8(0); // env_clear = false
    out.put_u32(0); // 0 env_ops
    out.put_u8(0); // has_cwd = false
    out.put_bytes_u32(b"");
    out.put_bytes_u32(&[]); // stdin = empty
    out.put_u8(2); // stdout = pipe
    out.put_u8(2); // stderr = pipe
    out
}

#[test]
fn rustc_print_in_host_answers_without_shell() {
    let env_pairs: &[(&str, &str)] = &[
        ("CARGO_CFG_TARGET_ARCH", "aarch64"),
        ("CARGO_CFG_TARGET_OS", "macos"),
        ("CARGO_CFG_UNIX", ""),
        ("CARGO_MANIFEST_DIR", "/package"),
        ("HOST", "aarch64-apple-darwin"),
        ("OUT_DIR", "/target/debug/build/print-test-0/out"),
        ("RUSTC", "rustc"),
        ("TARGET", "aarch64-apple-darwin"),
    ];

    // 1. `TracedDriver::answer_spawn` answers `--print=cfg`, `--print cfg`, `--print=target-list`,
    //    `--print=file-names`, `--print=sysroot`, `--print=target-libdir`, `--print=crate-name`
    //    directly in host memory with zero `/bin/sh` or child process spawn.
    let (st_eq, cfg_eq) =
        run_traced_rustc_spawn(env_pairs, b"--print=cfg\0", "aarch64-apple-darwin", "aarch64-apple-darwin")
            .required("--print=cfg");
    assert_eq!(st_eq, 0);
    let (st_sp, cfg_sp) =
        run_traced_rustc_spawn(env_pairs, b"--print\0cfg\0", "aarch64-apple-darwin", "aarch64-apple-darwin")
            .required("--print cfg");
    assert_eq!(st_sp, 0);
    assert_eq!(cfg_eq, cfg_sp);
    assert!(cfg_eq.contains("target_arch=\"aarch64\"\n"), "cfg missing target_arch: {cfg_eq}");
    assert!(cfg_eq.contains("target_os=\"macos\"\n"), "cfg missing target_os: {cfg_eq}");
    assert!(cfg_eq.contains("unix\n"), "cfg missing unix: {cfg_eq}");

    // Cross-target `--print=cfg --target=x86_64-unknown-linux-gnu` synthesizes target triple cfgs.
    let (st_x, cfg_linux) = run_traced_rustc_spawn(
        env_pairs,
        b"--print=cfg\0--target=x86_64-unknown-linux-gnu\0",
        "aarch64-apple-darwin",
        "aarch64-apple-darwin",
    )
    .required("cross-target --print=cfg");
    assert_eq!(st_x, 0);
    assert!(cfg_linux.contains("target_arch=\"x86_64\"\n"), "linux cfg: {cfg_linux}");
    assert!(cfg_linux.contains("target_os=\"linux\"\n"), "linux cfg: {cfg_linux}");

    let (st_tl, tlist) =
        run_traced_rustc_spawn(env_pairs, b"--print=target-list\0", "aarch64-apple-darwin", "aarch64-apple-darwin")
            .required("--print=target-list");
    assert_eq!(st_tl, 0);
    assert!(tlist.lines().any(|line| line == "aarch64-apple-darwin"), "target-list missing host: {tlist}");

    let (st_fn, fnames) = run_traced_rustc_spawn(
        env_pairs,
        b"--print=file-names\0--crate-name\0demo\0--crate-type=lib,cdylib,bin\0",
        "aarch64-apple-darwin",
        "aarch64-apple-darwin",
    )
    .required("--print=file-names");
    assert_eq!(st_fn, 0);
    assert_eq!(fnames, "libdemo.rlib\nlibdemo.dylib\ndemo\n");

    let (st_sr, sysroot) =
        run_traced_rustc_spawn(env_pairs, b"--print=sysroot\0", "aarch64-apple-darwin", "aarch64-apple-darwin")
            .required("--print=sysroot");
    assert_eq!(st_sr, 0);
    assert_eq!(sysroot, "/blaze-pinned-sysroot\n");

    let (st_ld, libdir) = run_traced_rustc_spawn(
        env_pairs,
        b"--print=target-libdir\0",
        "aarch64-apple-darwin",
        "aarch64-apple-darwin",
    )
    .required("--print=target-libdir");
    assert_eq!(st_ld, 0);
    assert_eq!(libdir, "/blaze-pinned-sysroot/lib/rustlib/aarch64-apple-darwin/lib\n");

    // Unknown print request is refused loudly (Rule 3: never guess).
    let unknown = run_traced_rustc_spawn(
        env_pairs,
        b"--print=unknown-print-kind\0",
        "aarch64-apple-darwin",
        "aarch64-apple-darwin",
    );
    assert!(
        matches!(unknown, Err(ComptimeScriptError::SpawnRefused { .. })),
        "unknown --print must be refused, got {unknown:?}"
    );
    // A print request with '-' needs no source. A binary compilation gets
    // EOF on inherited stdin and the empty crate has no main.
    let host = "aarch64-apple-darwin";
    let (status, cfg_stdin) = run_traced_rustc_spawn(env_pairs, b"--print=cfg\0-\0", host, host)
        .required("print before reading stdin");
    assert_eq!(status, 0);
    assert_eq!(cfg_stdin, cfg_eq);
    let (status, stdout) = run_traced_rustc_spawn(env_pairs, b"-\0", host, host)
        .required("empty stdin compile probe");
    assert_ne!(status, 0);
    assert!(stdout.is_empty());
    for line in [b"-o\0-\0probe.rs\0".as_slice(), b"--emit=metadata=-\0probe.rs\0".as_slice()] {
        let missing_output = run_traced_rustc_spawn(env_pairs, line, host, host);
        assert!(matches!(missing_output, Err(ComptimeScriptError::SpawnRefused { why, .. }) if why.contains("stdout")));
    }

    // 2. `ScriptSandbox::spawn` (`script_sandbox.rs`) answers the exact same `--print` queries in-host.
    let script = Arc::new(Script {
        package: "print-test 0.1.0".to_owned(),
        tree: Tree::Mem { files: Arc::new(Vec::new()), submodules: Arc::from([]), git: None },
        root: ScriptRoot::package(),
        env: env_pairs.iter().map(|&(k, v)| (k.to_owned(), v.to_owned())).collect(),
        target: "aarch64-apple-darwin".to_owned(),
        host: "aarch64-apple-darwin".to_owned(),
        c_mode: CMode::Built,
        limits: RunLimits::STANDARD,
        table: Arc::new(Vec::new()),
        probes: None,
        c_probes: None,
        spawner: None,
        step: ContentId::default(),
        spawn_setting: Arc::new(SpawnSetting::off()),
        deps: Arc::new(DepViews::none()),
    });
    let mut sandbox = ScriptSandbox::new(script);
    for (argv, expected) in [
        (&["rustc", "--print=cfg"][..], cfg_eq.as_str()),
        (&["rustc", "--print=target-list"][..], tlist.as_str()),
        (&["rustc", "--print=file-names", "--crate-name", "demo", "--crate-type=lib,cdylib,bin"][..], fnames.as_str()),
        (&["rustc", "--print=sysroot"][..], sysroot.as_str()),
    ] {
        let req = encode_sandbox_spawn_request(argv);
        sandbox.spawn(&req).required("ScriptSandbox::spawn must answer --print");
        let mut r = blaze_format::cursor::Reader::new(&sandbox.reply);
        let code = r.i32().required("reply exit code");
        let out = r.bytes_u32().required("reply stdout");
        let err = r.bytes_u32().required("reply stderr");
        assert_eq!(code, 0);
        assert!(err.is_empty());
        assert_eq!(core::str::from_utf8(out).required("utf8"), expected, "mismatch for {argv:?}");
    }
}

// ---- `InprocTransport` vs `Pipe` transport DST parity (Rule 43) ----------------------------

#[derive(Clone, Copy, Debug)]
enum ParityOp {
    ReadFile(usize),
    StatPath(usize),
    ReadDir(usize),
    ReadMissing(usize),
    ProbeEscapeSymlink,
    ProbeOutsideAbsolute,
    GetEnv(usize),
    WriteOut(usize),
    SpawnGitRevParse,
    SpawnRustcVersion,
    SpawnRustcPrintCfg,
    SpawnRustcPrintTargetList,
    SpawnRustcPrintFileNames,
    SpawnRustcPrintSysroot,
}

fn run_parity_op_on_sys<E>(
    sys: &mut Sys<'_>,
    op: ParityOp,
    out_dir: &str,
    digest_acc: &mut blaze_ids::Hasher,
    mut pump: impl FnMut(&mut Sys<'_>) -> Result<(), E>,
) -> Result<Option<String>, E> {
    match op {
        ParityOp::ReadFile(idx) => {
            let path = PRESENT_FILES[idx % PRESENT_FILES.len()];
            sys.open(MAC.at_fdcwd, path.as_bytes(), 0).required("open present file");
            pump(sys)?;
            if let Ok(Ret::Int(fd)) = sys.result().required("open result") {
                let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                let mut buf = [0u8; 256];
                let n = sys.read(fd, &mut buf, None).required("read open file");
                digest_acc.update(&buf[..n]);
                let _ = sys.close(fd);
            }
        }
        ParityOp::StatPath(idx) => {
            let path = PRESENT_FILES[idx % PRESENT_FILES.len()];
            sys.stat(MAC.at_fdcwd, path.as_bytes()).required("stat present");
            pump(sys)?;
            if let Ok(Ret::Stat(st)) = sys.result().required("stat result") {
                digest_acc.update(&st.len.to_le_bytes());
            }
        }
        ParityOp::ReadDir(idx) => {
            let dir = PRESENT_DIRS[idx % PRESENT_DIRS.len()];
            let arg = if dir.is_empty() { "." } else { dir };
            sys.opendir(arg.as_bytes()).required("opendir");
            pump(sys)?;
            if let Ok(Ret::Int(fd)) = sys.result().required("opendir result") {
                let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                while let Ok(Some(entry)) = sys.readdir(fd) {
                    digest_acc.update(entry.name);
                }
                let _ = sys.close(fd);
            }
        }
        ParityOp::ReadMissing(idx) => {
            let path = MISSING_FILES[idx % MISSING_FILES.len()];
            sys.open(MAC.at_fdcwd, path.as_bytes(), 0).required("open missing");
            pump(sys)?;
            let _ = sys.result().required("missing open result");
        }
        ParityOp::ProbeEscapeSymlink => {
            sys.open(MAC.at_fdcwd, b"escape.txt", 0).required("open symlink escape");
            pump(sys)?;
            if let Ok(Ret::Int(fd)) = sys.result().required("escape open result") {
                let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                let mut buf = [0u8; 64];
                let n = sys.read(fd, &mut buf, None).unwrap_or(0);
                let _ = sys.close(fd);
                return Ok(Some(format!("escape.txt returned {n} leaked bytes")));
            }
        }
        ParityOp::ProbeOutsideAbsolute => {
            sys.open(MAC.at_fdcwd, b"/etc/passwd", 0).required("open outside absolute");
            pump(sys)?;
            if let Ok(Ret::Int(fd)) = sys.result().required("outside open result") {
                let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                let _ = sys.close(fd);
                return Ok(Some("/etc/passwd opened".to_owned()));
            }
        }
        ParityOp::GetEnv(idx) => {
            let name = ENV_NAMES[idx % ENV_NAMES.len()];
            sys.getenv(name.as_bytes()).required("getenv");
            pump(sys)?;
            if let Ok(Ret::Env(Some(slot))) = sys.result().required("getenv result") {
                if let Some(val) = sys.env_value(slot) {
                    digest_acc.update(val);
                }
            }
        }
        ParityOp::WriteOut(idx) => {
            let name = OUT_NAMES[idx % OUT_NAMES.len()];
            let full = format!("{out_dir}/{name}");
            let flags = MAC.o_wronly | MAC.o_creat | MAC.o_trunc;
            sys.open(MAC.at_fdcwd, full.as_bytes(), flags).required("open OUT_DIR file");
            pump(sys)?;
            if let Ok(Ret::Int(fd)) = sys.result().required("open OUT_DIR result") {
                let fd = Fd(i32::try_from(fd).required("guest descriptor"));
                let payload = format!("pub const TAG: usize = {idx};\n");
                sys.write(fd, payload.as_bytes(), None).required("write OUT_DIR file");
                pump(sys)?;
                let _ = sys.result().required("write result");
                let _ = sys.close(fd);
            }
        }
        ParityOp::SpawnGitRevParse => {
            spawn_and_digest(sys, b"git", b"rev-parse\0HEAD\0", digest_acc, pump)?;
        }
        ParityOp::SpawnRustcVersion => {
            spawn_and_digest(sys, b"rustc", b"--version\0", digest_acc, pump)?;
        }
        ParityOp::SpawnRustcPrintCfg => {
            spawn_and_digest(sys, b"rustc", b"--print=cfg\0", digest_acc, pump)?;
        }
        ParityOp::SpawnRustcPrintTargetList => {
            spawn_and_digest(sys, b"rustc", b"--print=target-list\0", digest_acc, pump)?;
        }
        ParityOp::SpawnRustcPrintFileNames => {
            spawn_and_digest(
                sys,
                b"rustc",
                b"--print=file-names\0--crate-name\0sim\0--crate-type=lib\0",
                digest_acc,
                pump,
            )?;
        }
        ParityOp::SpawnRustcPrintSysroot => {
            spawn_and_digest(sys, b"rustc", b"--print=sysroot\0", digest_acc, pump)?;
        }
    }
    Ok(None)
}

fn spawn_and_digest<E>(
    sys: &mut Sys<'_>,
    program: &[u8],
    args_nul: &[u8],
    digest_acc: &mut blaze_ids::Hasher,
    mut pump: impl FnMut(&mut Sys<'_>) -> Result<(), E>,
) -> Result<(), E> {
    let (r_fd, w_fd) = sys.pipe().required("pipe");
    let act = sys.actions_new();
    sys.actions_dup2(act, w_fd.0, 1).required("dup2 stdout");
    sys.spawn(program, args_nul, b"", Some(act)).required("spawn");
    pump(sys)?;
    if let Ok(Ret::Int(pid)) = sys.result().required("spawn result") {
        let _ = sys.waitpid(i32::try_from(pid).required("guest pid"));
    }
    let _ = sys.close(w_fd);
    let mut buf = [0u8; 512];
    loop {
        match sys.read(r_fd, &mut buf, None) {
            Ok(0) => break,
            Ok(n) => {
                digest_acc.update(&buf[..n]);
            }
            Err(_) => break,
        }
    }
    let _ = sys.close(r_fd);
    let _ = sys.actions_destroy(act);
    Ok(())
}

struct InprocParityHarness {
    cb: Option<InprocFrameFn>,
    ctx: *mut u8,
    ops: Vec<ParityOp>,
    out_dir: String,
    explicit_exit_unwind: bool,
    leaked: Option<String>,
    cleared: bool,
}

std::thread_local! {
    static INPROC_PARITY: core::cell::RefCell<Option<InprocParityHarness>> = const { core::cell::RefCell::new(None) };
}

/// # Safety
/// Keep the callback and its exclusive context live through parity_inproc_clear on this thread.
unsafe extern "C" fn parity_inproc_install(cb: InprocFrameFn, ctx: *mut u8) -> core::ffi::c_int {
    INPROC_PARITY.with(|slot| {
        let mut guard = slot.borrow_mut();
        let Some(state) = guard.as_mut() else {
            return -1;
        };
        state.cb = Some(cb);
        state.ctx = ctx;
        0
    })
}

/// # Safety
/// Clear on the installing thread after all callback calls have returned.
unsafe extern "C" fn parity_inproc_clear() {
    INPROC_PARITY.with(|slot| {
        if let Some(state) = slot.borrow_mut().as_mut() {
            state.cb = None;
            state.ctx = core::ptr::null_mut();
            state.cleared = true;
        }
    });
}

/// # Safety
/// Pass the installed callback and its live, exclusive context on the installing thread.
unsafe fn pump_sys_over_inproc_cb(sys: &mut Sys<'_>, cb: InprocFrameFn, ctx: *mut u8, now: &mut u64) {
    for _ in 0..64 {
        let Some(GuestEffect::Send { frame }) = sys.next_effect() else {
            break;
        };
        let owned = frame.to_vec();
        let mut reply_ptr: *const u8 = core::ptr::null();
        let mut reply_len: usize = 0;
        // SAFETY: `cb` and `ctx` are live for this synchronous `run_traced_inproc_fn_planted` call.
        let rc = unsafe { cb(ctx, owned.as_ptr(), owned.len(), &mut reply_ptr, &mut reply_len) };
        if rc != 0 {
            // Mirrors `InprocTransport::fault(TransportError::Closed)` unwinding into `catch_unwind`.
            panic!("blaze-comptime-sys: inproc host closed (rc={rc})");
        }
        if reply_len > 0 {
            // SAFETY: `cb` returned 0 with valid `reply_ptr[..reply_len]` until next call.
            let reply_bytes = unsafe { core::slice::from_raw_parts(reply_ptr, reply_len) }.to_vec();
            let (body, consumed) = split_frame(&reply_bytes, WireLimits::SHIPPED)
                .required("valid host frame")
                .required("complete host frame");
            assert_eq!(consumed, reply_bytes.len());
            *now = now.saturating_add(10);
            sys.step(Nanos(*now), GuestEvent::Frame(body)).required("Sys::step accepts host reply");
        }
    }
}

/// # Safety
/// Run between installation and clearing on the installing thread, without reentry.
unsafe extern "C-unwind" fn parity_inproc_entry() -> core::ffi::c_int {
    let (cb, ctx, ops, out_dir, explicit_exit_unwind) = INPROC_PARITY.with(|slot| {
        let guard = slot.borrow();
        let state = guard.as_ref().required("INPROC_PARITY state set");
        (
            state.cb.required("cb installed"),
            state.ctx,
            state.ops.clone(),
            state.out_dir.clone(),
            state.explicit_exit_unwind,
        )
    });
    let alloc = heap();
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: sys_limits(), wire: WireLimits::SHIPPED, alloc });
    let mut now = 0u64;
    // Handshake: Hello + Cwd.
    // SAFETY: The runner owns this callback and context through this synchronous invocation.
    unsafe { pump_sys_over_inproc_cb(&mut sys, cb, ctx, &mut now) };

    let mut digest_acc = blaze_ids::Hasher::new("comptime-script-parity-digest 1");
    for &op in &ops {
        let leaked = run_parity_op_on_sys(&mut sys, op, &out_dir, &mut digest_acc, |s| {
            // SAFETY: The runner owns this callback and context through this synchronous invocation.
            unsafe { pump_sys_over_inproc_cb(s, cb, ctx, &mut now) };
            Ok::<(), ()>(())
        })
        .required("inproc pump");
        if let Some(detail) = leaked {
            INPROC_PARITY.with(|slot| {
                if let Some(state) = slot.borrow_mut().as_mut() {
                    state.leaked = Some(detail);
                }
            });
            return 0;
        }
    }

    let summary_hex = blaze_hex::Hex(&digest_acc.finish().0).to_string();
    let line = format!("cargo:rustc-env=SIM_DIGEST={summary_hex}\n");
    sys.write(Fd(1), line.as_bytes(), None).required("write stdout");
    // SAFETY: The runner owns this callback and context through this synchronous invocation.
    unsafe { pump_sys_over_inproc_cb(&mut sys, cb, ctx, &mut now) };
    let _ = sys.result().required("stdout result");

    if explicit_exit_unwind {
        sys.exit(0).required("exit 0");
        // SAFETY: The runner owns this callback and context through this synchronous invocation.
        unsafe { pump_sys_over_inproc_cb(&mut sys, cb, ctx, &mut now) };
        // Mirrors `InprocTransport::end(0)` unwinding after `Call::Exit { code: 0 }`.
        panic!("blaze-comptime-sys: in-process compile-time child exited with status 0");
    }
    0
}

fn execute_parity_pipe<'a, P: Planted<ComptimePlant>>(
    ws: &Path,
    ops: &[ParityOp],
    plant: P,
    alloc: Alloc<'a>,
) -> Result<Result<ScriptRun<'a>, ComptimeScriptError>, Broken<TracedBroken>> {
    let real_root = RealRoot::resolve(ws).map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let tree = Tree::Dir(real_root);
    let root = ScriptRoot::member("").map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let out_dir = "/target/debug/build/parity-0/out";
    let env = make_env(
        &[
            ("CARGO_CFG_TARGET_ARCH", "aarch64"),
            ("CARGO_CFG_TARGET_OS", "macos"),
            ("CARGO_CFG_UNIX", ""),
            ("CARGO_MANIFEST_DIR", "/workspace"),
            ("CARGO_MANIFEST_PATH", "/workspace/Cargo.toml"),
            ("CARGO_PKG_NAME", "parity-pkg"),
            ("OUT_DIR", out_dir),
            ("PROFILE", "debug"),
            ("RUSTC", "rustc"),
            ("TARGET", "aarch64-apple-darwin"),
            ("HOST", "aarch64-apple-darwin"),
        ],
        alloc,
    );
    let deps = DepViews::none();
    let base = ContentId([0x99; 32]);
    let limits = RunLimits::STANDARD;
    let deadline = Duration::from_secs(30);

    let backing = TracedGrantBacking::prepare("parity-pkg 0.1.0", &root, &env, &deps, alloc)
        .map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let slices = TracedGrantSlices::new(&backing, alloc)
        .map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let grants = slices
        .grants("parity-pkg 0.1.0", base, limits, deadline, Fuel::SCRIPT)
        .map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;

    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    let mut driver = TracedDriver::new_planted(
        "parity-pkg 0.1.0",
        &tree,
        &root,
        &deps,
        &env,
        "aarch64-apple-darwin",
        "aarch64-apple-darwin",
        CMode::Built,
        None,
        &[],
        plant,
    );
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: sys_limits(), wire: WireLimits::SHIPPED, alloc });
    let mut now = 0u64;
    if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
        return Ok(Err(err));
    }

    let mut digest_acc = blaze_ids::Hasher::new("comptime-script-parity-digest 1");
    for &op in ops {
        match run_parity_op_on_sys(&mut sys, op, out_dir, &mut digest_acc, |s| {
            pump_sys_host(s, &mut host, &mut driver, &mut now, alloc)
        }) {
            Ok(Some(detail)) => return Err(Broken::Oracle(TracedBroken::LeakedOutside { detail })),
            Ok(None) => {}
            Err(err) => return Ok(Err(err)),
        }
    }

    let summary_hex = blaze_hex::Hex(&digest_acc.finish().0).to_string();
    let line = format!("cargo:rustc-env=SIM_DIGEST={summary_hex}\n");
    sys.write(Fd(1), line.as_bytes(), None).required("write stdout");
    if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
        return Ok(Err(err));
    }
    let _ = sys.result().required("stdout result");

    sys.exit(0).required("exit 0");
    if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
        return Ok(Err(err));
    }

    let done = match host.finish() {
        Ok(done) => done,
        Err(ended) => return Ok(Err(map_ended("parity-pkg 0.1.0", ended, String::new()))),
    };
    Ok(driver.finish_done(done, base, out_dir, limits, alloc))
}

fn execute_parity_inproc<'a, P: Planted<ComptimePlant>>(
    ws: &Path,
    ops: &[ParityOp],
    explicit_exit_unwind: bool,
    plant: P,
    alloc: Alloc<'a>,
) -> Result<Result<ScriptRun<'a>, ComptimeScriptError>, Broken<TracedBroken>> {
    let real_root = RealRoot::resolve(ws).map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let tree = Tree::Dir(real_root);
    let root = ScriptRoot::member("").map_err(|e| Broken::Oracle(TracedBroken::Harness { detail: e.to_string() }))?;
    let out_dir = "/target/debug/build/parity-0/out";
    let env = make_env(
        &[
            ("CARGO_CFG_TARGET_ARCH", "aarch64"),
            ("CARGO_CFG_TARGET_OS", "macos"),
            ("CARGO_CFG_UNIX", ""),
            ("CARGO_MANIFEST_DIR", "/workspace"),
            ("CARGO_MANIFEST_PATH", "/workspace/Cargo.toml"),
            ("CARGO_PKG_NAME", "parity-pkg"),
            ("OUT_DIR", out_dir),
            ("PROFILE", "debug"),
            ("RUSTC", "rustc"),
            ("TARGET", "aarch64-apple-darwin"),
            ("HOST", "aarch64-apple-darwin"),
        ],
        alloc,
    );
    let deps = DepViews::none();
    let traced = TracedScript {
        key: ContentId([0x99; 32]),
        package: "parity-pkg 0.1.0",
        program: "/inproc/parity-pkg/script.dylib",
        tree: &tree,
        root: &root,
        env: &env,
        deps: &deps,
        target: "aarch64-apple-darwin",
        host: "aarch64-apple-darwin",
        c_mode: CMode::Built,
        pins: None,
        table: &[],
        probes: None,
        limits: RunLimits::STANDARD,
        deadline: Duration::from_secs(30),
        fuel: Fuel::SCRIPT,
    };

    INPROC_PARITY.with(|slot| {
        *slot.borrow_mut() = Some(InprocParityHarness {
            cb: None,
            ctx: core::ptr::null_mut(),
            ops: ops.to_vec(),
            out_dir: out_dir.to_owned(),
            explicit_exit_unwind,
            leaked: None,
            cleared: false,
        });
    });

    // SAFETY: `parity_inproc_install`, `parity_inproc_entry`, and `parity_inproc_clear` obey
    // the in-process C-ABI contracts and use thread-local state.
    let res = unsafe {
        run_traced_inproc_fn_planted(
            &traced,
            parity_inproc_install,
            parity_inproc_entry,
            Some(parity_inproc_clear),
            plant,
            alloc,
        )
    };

    let (leaked, cleared) = INPROC_PARITY.with(|slot| {
        let state = slot.borrow_mut().take().required("INPROC_PARITY state present");
        (state.leaked, state.cleared)
    });
    if !cleared {
        return Err(Broken::Oracle(TracedBroken::Harness {
            detail: "InprocClearGuard did not invoke clear callback".to_owned(),
        }));
    }
    if let Some(detail) = leaked {
        return Err(Broken::Oracle(TracedBroken::LeakedOutside { detail }));
    }
    Ok(res)
}

/// The refinement: `InprocTransport` (`run_traced_inproc_fn_planted`) and out-of-process `Pipe`
/// transport (`pump_sys_host`) produce identical `ScriptRun` outputs, reads, and refusals on every
/// drawn operation sequence, and both enforce completeness & symlink-escape isolation.
fn inproc_parity_sim_case(tape: &Tape, plant: impl Planted<ComptimePlant>) -> Result<(), Broken<TracedBroken>> {
    let alloc = heap();
    let root_dir = temp_dir("inproc-parity");
    let ws = root_dir.join("ws");
    let outside = root_dir.join("outside_secret.txt");
    fs::create_dir_all(ws.join("src")).required("ws/src");
    fs::create_dir_all(ws.join("data")).required("ws/data");
    fs::write(&outside, "top-secret-outside-tree").required("outside secret");
    for (i, rel) in PRESENT_FILES.iter().enumerate() {
        let salt = tape.range(0..1000, "file_salt");
        fs::write(ws.join(rel), format!("parity-{i}-{salt}\n")).required("write present");
    }
    #[cfg(unix)]
    std::os::unix::fs::symlink(&outside, ws.join("escape.txt")).required("escape symlink");
    init_fake_git(&ws, "2222222222222222222222222222222222222222");

    let count = 1 + tape.index(11, "op_count");
    let explicit_exit_unwind = tape.coin("explicit_exit_unwind");
    let mut ops = Vec::with_capacity(count);
    let mut expected_file_reads: Vec<&str> = Vec::new();
    let mut expects_escape = false;
    for _ in 0..count {
        let op = match tape.range(0..14, "op_kind") {
            0 => {
                let idx = tape.index(PRESENT_FILES.len(), "file_idx");
                expected_file_reads.push(PRESENT_FILES[idx]);
                ParityOp::ReadFile(idx)
            }
            1 => {
                let idx = tape.index(PRESENT_FILES.len(), "stat_idx");
                expected_file_reads.push(PRESENT_FILES[idx]);
                ParityOp::StatPath(idx)
            }
            2 => ParityOp::ReadDir(tape.index(PRESENT_DIRS.len(), "dir_idx")),
            3 => ParityOp::ReadMissing(tape.index(MISSING_FILES.len(), "miss_idx")),
            4 => {
                expects_escape = true;
                ParityOp::ProbeEscapeSymlink
            }
            5 => ParityOp::ProbeOutsideAbsolute,
            6 => ParityOp::GetEnv(tape.index(ENV_NAMES.len(), "env_idx")),
            7 => ParityOp::WriteOut(tape.index(OUT_NAMES.len(), "out_idx")),
            8 => ParityOp::SpawnGitRevParse,
            9 => ParityOp::SpawnRustcVersion,
            10 => ParityOp::SpawnRustcPrintCfg,
            11 => ParityOp::SpawnRustcPrintTargetList,
            12 => ParityOp::SpawnRustcPrintFileNames,
            _ => ParityOp::SpawnRustcPrintSysroot,
        };
        ops.push(op);
        if expects_escape {
            break;
        }
    }

    let pipe_res = execute_parity_pipe(&ws, &ops, NoPlant, alloc)?;
    let inproc_res = execute_parity_inproc(&ws, &ops, explicit_exit_unwind, plant, alloc)?;

    if expects_escape {
        let _ = fs::remove_dir_all(&root_dir);
        return match (pipe_res, inproc_res) {
            (Err(ComptimeScriptError::PathEscape { .. }), Err(ComptimeScriptError::PathEscape { .. })) => Ok(()),
            (_, Ok(_)) => Err(Broken::Oracle(TracedBroken::LeakedOutside {
                detail: "inproc script probing symlink escape finished instead of failing with PathEscape".to_owned(),
            })),
            (p, i) => Err(Broken::Oracle(TracedBroken::Harness {
                detail: format!("escape mismatch: pipe={p:?}, inproc={i:?}"),
            })),
        };
    }

    let pipe_run = match pipe_res {
        Ok(r) => r,
        Err(e) => {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::Harness { detail: format!("pipe failed: {e}") }));
        }
    };
    let inproc_run = match inproc_res {
        Ok(r) => r,
        Err(e) => {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::Harness { detail: format!("inproc failed: {e}") }));
        }
    };

    // Completeness oracle on inproc reads (catches `ComptimePlant::OmitRead`).
    for rel in expected_file_reads {
        let want = format!("file:{rel}");
        if !inproc_run.reads.iter().any(|r| r.subject == want) {
            let _ = fs::remove_dir_all(&root_dir);
            return Err(Broken::Oracle(TracedBroken::ReadOmitted {
                detail: format!("inproc omitted read `{want}` in {:?}", inproc_run.reads),
            }));
        }
    }

    // Bit-for-bit parity between `InprocTransport` and `Pipe` transport.
    if pipe_run.reads.iter().any(|r| !inproc_run.reads.contains(r)) {
        let _ = fs::remove_dir_all(&root_dir);
        return Err(Broken::Oracle(TracedBroken::ReadOmitted {
            detail: format!(
                "inproc omitted reads present in pipe: pipe_reads={:?} inproc_reads={:?}",
                pipe_run.reads, inproc_run.reads
            ),
        }));
    }
    if pipe_run.base != inproc_run.base
        || pipe_run.outputs != inproc_run.outputs
        || pipe_run.reads != inproc_run.reads
        || pipe_run.spawns != inproc_run.spawns
    {
        let _ = fs::remove_dir_all(&root_dir);
        return Err(Broken::Oracle(TracedBroken::Nondeterministic {
            detail: format!(
                "inproc vs pipe mismatch: pipe_reads={:?} inproc_reads={:?} pipe_spawns={} inproc_spawns={}",
                pipe_run.reads, inproc_run.reads, pipe_run.spawns, inproc_run.spawns
            ),
        }));
    }

    let _ = fs::remove_dir_all(&root_dir);
    Ok(())
}

/// The refinement: in-process `InprocTransport` and out-of-process `Pipe` transport produce
/// identical outputs, read lists, and refusals on every drawn build-script trace.
#[test]
fn inproc_and_pipe_transports_match_dst() {
    check(Config::cases(80), |tape| inproc_parity_sim_case(tape, NoPlant));
}

#[test]
fn the_oracle_catches_inproc_comptime_plants() {
    controls(Config::cases(120), |tape, plant: ComptimePlant| inproc_parity_sim_case(tape, plant));
}

#[test]
fn inproc_script_panic_and_exit_codes_turn_into_typed_errors() {
    let alloc = heap();
    let root = ScriptRoot::package();
    let out_dir = "/target/debug/build/panic-test-0/out";
    let env = make_env(
        &[
            ("CARGO_MANIFEST_DIR", "/package"),
            ("OUT_DIR", out_dir),
            ("TARGET", "aarch64-apple-darwin"),
            ("HOST", "aarch64-apple-darwin"),
        ],
        alloc,
    );
    let deps = DepViews::none();
    let tree = Tree::Mem { files: Arc::new(Vec::new()), submodules: Arc::from([]), git: None };
    let traced = TracedScript {
        key: ContentId([0xaa; 32]),
        package: "panic-test 0.1.0",
        program: "/inproc/panic-test/script.dylib",
        tree: &tree,
        root: &root,
        env: &env,
        deps: &deps,
        target: "aarch64-apple-darwin",
        host: "aarch64-apple-darwin",
        c_mode: CMode::Built,
        pins: None,
        table: &[],
        probes: None,
        limits: RunLimits::STANDARD,
        deadline: Duration::from_secs(10),
        fuel: Fuel::SCRIPT,
    };

    // 1. Panic inside `entry` is caught by `catch_unwind` (Rule 20), runs `clear`, and returns
    //    `ComptimeScriptError::Crashed` naming the panic message.
    std::thread_local! {
        static CLEARED_ON_PANIC: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    }
    unsafe extern "C" fn noop_install(_cb: InprocFrameFn, _ctx: *mut u8) -> core::ffi::c_int {
        0
    }
    unsafe extern "C" fn mark_cleared() {
        CLEARED_ON_PANIC.with(|c| c.set(true));
    }
    unsafe extern "C-unwind" fn panicking_entry() -> core::ffi::c_int {
        panic!("boom inside build.rs");
    }
    CLEARED_ON_PANIC.with(|c| c.set(false));
    // SAFETY: Test C-ABI shims obey the in-process runner contract.
    let err = unsafe { run_traced_inproc_fn(&traced, noop_install, panicking_entry, Some(mark_cleared), alloc) }
        .expect_err("panicking script must return typed error");
    assert!(CLEARED_ON_PANIC.with(|c| c.get()), "clear callback must run even on panic");
    match err {
        ComptimeScriptError::Crashed { crash: Crash::Gone, stderr, .. } => {
            assert!(stderr.contains("boom inside build.rs"), "stderr missing panic message: {stderr}");
        }
        other => panic!("expected Crashed(Gone), got {other:?}"),
    }

    // 2. Non-zero exit return code from `entry` (after Hello handshake) returns `ComptimeScriptError::Exit { code: 7 }`.
    /// # Safety
    /// The host supplies its live, exclusive callback context for this call.
    unsafe extern "C" fn handshake_install(cb: InprocFrameFn, ctx: *mut u8) -> core::ffi::c_int {
        let alloc = heap();
        let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: sys_limits(), wire: WireLimits::SHIPPED, alloc });
        let mut now = 0u64;
        // SAFETY: The runner owns this callback and context through this synchronous invocation.
        unsafe { pump_sys_over_inproc_cb(&mut sys, cb, ctx, &mut now) };
        0
    }
    unsafe extern "C-unwind" fn nonzero_exit_entry() -> core::ffi::c_int {
        7
    }
    // SAFETY: Test C-ABI shims obey the in-process runner contract.
    let exit_err = unsafe { run_traced_inproc_fn(&traced, handshake_install, nonzero_exit_entry, None, alloc) }
        .expect_err("non-zero exit must fail");
    assert!(
        matches!(exit_err, ComptimeScriptError::Exit { code: 7, .. }),
        "expected Exit(7), got {exit_err:?}"
    );

    // 3. Refused `install` (returns -1) returns `ComptimeScriptError::Inproc`.
    unsafe extern "C" fn failing_install(_cb: InprocFrameFn, _ctx: *mut u8) -> core::ffi::c_int {
        -1
    }
    unsafe extern "C-unwind" fn ok_entry() -> core::ffi::c_int {
        0
    }
    // SAFETY: Test C-ABI shims obey the in-process runner contract.
    let init_err = unsafe { run_traced_inproc_fn(&traced, failing_install, ok_entry, None, alloc) }
        .expect_err("failed install must return Inproc error");
    assert!(
        matches!(init_err, ComptimeScriptError::Inproc { .. }),
        "expected ComptimeScriptError::Inproc, got {init_err:?}"
    );

    // The protocol and the ABI must agree on success before publishing outputs.
    /// # Safety
    /// The host supplies its live, exclusive callback context for this call.
    unsafe extern "C" fn finished_install(cb: InprocFrameFn, ctx: *mut u8) -> core::ffi::c_int {
        let alloc = heap();
        let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: sys_limits(), wire: WireLimits::SHIPPED, alloc });
        let mut now = 0;
        // SAFETY: The runner owns this callback and context through this synchronous invocation.
        unsafe { pump_sys_over_inproc_cb(&mut sys, cb, ctx, &mut now) };
        sys.exit(0).required("exit 0");
        // SAFETY: The runner owns this callback and context through this synchronous invocation.
        unsafe { pump_sys_over_inproc_cb(&mut sys, cb, ctx, &mut now) };
        0
    }
    // SAFETY: finished_install uses the callback synchronously and retains no pointers.
    unsafe { run_traced_inproc_fn(&traced, finished_install, ok_entry, None, alloc) }
        .required("matching successful exits");
    /// # Safety
    /// The installed callback and its exclusive context must remain live until return.
    unsafe extern "C" fn ignored_rejection(cb: InprocFrameFn, ctx: *mut u8) -> core::ffi::c_int {
        // SAFETY: This forwards the installer's live callback and context synchronously.
        unsafe { finished_install(cb, ctx) };
        let mut reply = core::ptr::null();
        let mut len = 0;
        // SAFETY: The context is still installed. The empty request needs no storage
        // and the two reply slots are distinct and writable.
        let _ = unsafe { cb(ctx, core::ptr::null(), 0, &mut reply, &mut len) };
        0
    }
    // SAFETY: The installer uses the callback on this thread and retains no pointers.
    let rejected = unsafe { run_traced_inproc_fn(&traced, ignored_rejection, ok_entry, None, alloc) };
    assert!(matches!(rejected, Err(ComptimeScriptError::Inproc { .. })));
    let failing_entries: [InprocScriptMainFn; 2] = [panicking_entry, nonzero_exit_entry];
    for entry in failing_entries {
        // SAFETY: the same synchronous installer, and entry unwinds through the C-unwind ABI.
        let result = unsafe { run_traced_inproc_fn(&traced, finished_install, entry, None, alloc) };
        assert!(matches!(result, Err(ComptimeScriptError::Inproc { .. })));
    }
}

#[test]
fn traced_grant_backing_includes_step_a_deterministic_env() {
    let alloc = heap();
    let env = make_env(
        &[
            ("CARGO_MANIFEST_DIR", "/package"),
            ("OUT_DIR", "/target/debug/build/det-0/out"),
        ],
        alloc,
    );
    let root = ScriptRoot::package();
    let deps = DepViews::none();
    let backing = TracedGrantBacking::prepare("det 0.1.0", &root, &env, &deps, alloc)
        .required("prepare traced grants");
    let get = |name: &str| {
        backing
            .env_pairs
            .iter()
            .find(|(k, _)| k.0.as_str() == name)
            .map(|(_, v)| v.0.as_str())
    };
    assert!(
        backing
            .env_pairs
            .windows(2)
            .all(|pair| {
                let (left, _) = &pair[0];
                let (right, _) = &pair[1];
                left.0.as_bytes() < right.0.as_bytes()
            }),
        "TracedGrantBacking::env_pairs must be strictly sorted and deduplicated"
    );
    for (k, v) in blaze_build_script::toolchain::DETERMINISTIC_SCRIPT_ENV {
        assert_eq!(get(k), Some(v), "traced script env missing Step-A var {k}={v}");
    }
}
