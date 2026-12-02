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
use blaze_own::{
    AString, AVec, Alloc, String as OwnString, Vec as OwnVec,
    planted::{NoPlant, Planted},
};
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::{
    comptime_script::{
        ComptimePlant, ComptimeScriptError, TracedDriver, TracedGrantBacking, TracedGrantSlices, map_ended,
    },
    fact_pins::read_now,
    host::{BlazePmHostCallbacks, CallError, Limits as HostLimits, Runtime},
    module::Exported,
    native_unit::{SAFETY_MARKER_FILE, VERIFIED_SAFE_MARKER, module_is_verified_safe},
    package_env::PackageEnv,
    sandbox::{Files, Package, answer_now as pm_answer_now},
    script::ScriptRun,
    script_sandbox::{RealRoot, ScriptRoot, Tree, answer_now, dep_mount::DepViews},
};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn temp_dir(tag: &str) -> PathBuf {
    static SEQ: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
    let n = SEQ.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("blaze-comptime-script-test-{}-{tag}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir.canonicalize().expect("canonicalize temp test dir")
}

fn make_env<'a>(pairs: &[(&str, &str)], alloc: Alloc<'a>) -> Env<'a> {
    let mut vars: AVec<'a, (AString<'a>, AString<'a>)> = OwnVec::new_in(alloc);
    for &(k, v) in pairs {
        vars.push((OwnString::from_str_in(k, alloc), OwnString::from_str_in(v, alloc)));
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
            sys.step(Nanos(*now), GuestEvent::Frame(reply_body)).expect("Sys::step accepts valid host frame");
        }
    }
    Ok(())
}

/// Initializes a fake `.git` repo in `ws` with commit `commit_hex` on `refs/heads/main`.
fn init_fake_git(ws: &Path, commit_hex: &str) {
    fs::create_dir_all(ws.join(".git/refs/heads")).expect("create .git/refs/heads");
    fs::write(ws.join(".git/HEAD"), "ref: refs/heads/main\n").expect("write .git/HEAD");
    fs::write(ws.join(".git/refs/heads/main"), format!("{commit_hex}\n")).expect("write main ref");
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
                sys.open(MAC.at_fdcwd, path.as_bytes(), 0).expect("open present file");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().expect("open result") {
                    let mut buf = [0u8; 256];
                    let n = sys.read(Fd(fd as i32), &mut buf, None).expect("read open file");
                    digest_acc.update(&buf[..n]);
                    let _ = sys.close(Fd(fd as i32));
                }
            }
            SimOp::StatPath(idx) => {
                let path = PRESENT_FILES[idx % PRESENT_FILES.len()];
                sys.stat(MAC.at_fdcwd, path.as_bytes()).expect("stat present");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Stat(st)) = sys.result().expect("stat result") {
                    digest_acc.update(&st.len.to_le_bytes());
                }
            }
            SimOp::ReadDir(idx) => {
                let dir = PRESENT_DIRS[idx % PRESENT_DIRS.len()];
                let arg = if dir.is_empty() { "." } else { dir };
                sys.opendir(arg.as_bytes()).expect("opendir");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().expect("opendir result") {
                    while let Ok(Some(entry)) = sys.readdir(Fd(fd as i32)) {
                        digest_acc.update(entry.name);
                    }
                    let _ = sys.close(Fd(fd as i32));
                }
            }
            SimOp::ReadMissing(idx) => {
                let path = MISSING_FILES[idx % MISSING_FILES.len()];
                sys.open(MAC.at_fdcwd, path.as_bytes(), 0).expect("open missing");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                let _ = sys.result().expect("missing open result");
            }
            SimOp::ProbeEscapeSymlink => {
                sys.open(MAC.at_fdcwd, b"escape.txt", 0).expect("open symlink escape");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().expect("escape open result") {
                    let mut buf = [0u8; 64];
                    let n = sys.read(Fd(fd as i32), &mut buf, None).unwrap_or(0);
                    let _ = sys.close(Fd(fd as i32));
                    return Err(Broken::Oracle(TracedBroken::LeakedOutside {
                        detail: format!("escape.txt symlink returned {} leaked bytes: {:?}", n, &buf[..n]),
                    }));
                }
            }
            SimOp::ProbeOutsideAbsolute => {
                sys.open(MAC.at_fdcwd, b"/etc/passwd", 0).expect("open outside absolute");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().expect("outside open result") {
                    let _ = sys.close(Fd(fd as i32));
                    return Err(Broken::Oracle(TracedBroken::LeakedOutside {
                        detail: "/etc/passwd opened inside traced script".to_owned(),
                    }));
                }
            }
            SimOp::GetEnv(idx) => {
                let name = ENV_NAMES[idx % ENV_NAMES.len()];
                sys.getenv(name.as_bytes()).expect("getenv");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Env(Some(slot))) = sys.result().expect("getenv result") {
                    if let Some(val) = sys.env_value(slot) {
                        digest_acc.update(val);
                    }
                }
            }
            SimOp::WriteOut(idx) => {
                let name = OUT_NAMES[idx % OUT_NAMES.len()];
                let full = format!("{out_dir}/{name}");
                let flags = MAC.o_wronly | MAC.o_creat | MAC.o_trunc;
                sys.open(MAC.at_fdcwd, full.as_bytes(), flags).expect("open OUT_DIR file");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(fd)) = sys.result().expect("open OUT_DIR result") {
                    let payload = format!("pub const TAG: usize = {idx};\n");
                    sys.write(Fd(fd as i32), payload.as_bytes(), None).expect("write OUT_DIR file");
                    if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                        return Ok(Err(err));
                    }
                    let _ = sys.result().expect("write result");
                    let _ = sys.close(Fd(fd as i32));
                }
            }
            SimOp::SpawnGitRevParse => {
                let (r_fd, w_fd) = sys.pipe().expect("pipe");
                let act = sys.actions_new();
                sys.actions_dup2(act, w_fd.0, 1).expect("dup2 stdout");
                sys.spawn(b"git", b"rev-parse\0HEAD\0", b"", Some(act)).expect("spawn git");
                if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
                    return Ok(Err(err));
                }
                if let Ok(Ret::Int(pid)) = sys.result().expect("spawn result") {
                    let _ = sys.waitpid(pid as i32);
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
    sys.write(Fd(1), line.as_bytes(), None).expect("write stdout");
    if let Err(err) = pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc) {
        return Ok(Err(err));
    }
    let _ = sys.result().expect("stdout write result");

    sys.exit(0).expect("exit 0");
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
    fs::create_dir_all(ws.join("src")).expect("ws/src");
    fs::create_dir_all(ws.join("data")).expect("ws/data");
    fs::create_dir_all(ws.join("unrelated")).expect("ws/unrelated");
    fs::write(&outside, "top-secret-outside-tree").expect("outside secret");

    // Populate randomized file contents from the tape.
    for (i, rel) in PRESENT_FILES.iter().enumerate() {
        let salt = tape.range(0..1000, "file_salt");
        fs::write(ws.join(rel), format!("content-{i}-{salt}\n")).expect("write present file");
    }
    fs::write(ws.join("unrelated/ignored.rs"), "pub fn never_touched() {}\n").expect("write unrelated");
    #[cfg(unix)]
    std::os::unix::fs::symlink(&outside, ws.join("escape.txt")).expect("create escape symlink");
    init_fake_git(&ws, "1111111111111111111111111111111111111111");

    // Draw a bounded sequence of operations.
    let count = tape.range(1..10, "op_count") as usize;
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
                let idx = tape.range(0..PRESENT_FILES.len() as u64, "file_idx") as usize;
                expected_file_reads.push(PRESENT_FILES[idx]);
                SimOp::ReadFile(idx)
            }
            1 => {
                let idx = tape.range(0..PRESENT_FILES.len() as u64, "stat_idx") as usize;
                expected_file_reads.push(PRESENT_FILES[idx]);
                SimOp::StatPath(idx)
            }
            2 => {
                let idx = tape.range(0..PRESENT_DIRS.len() as u64, "dir_idx") as usize;
                expected_dir_reads.push(PRESENT_DIRS[idx]);
                SimOp::ReadDir(idx)
            }
            3 => {
                let idx = tape.range(0..MISSING_FILES.len() as u64, "miss_idx") as usize;
                expected_missing_reads.push(MISSING_FILES[idx]);
                SimOp::ReadMissing(idx)
            }
            4 => {
                expects_escape = true;
                SimOp::ProbeEscapeSymlink
            }
            5 => SimOp::ProbeOutsideAbsolute,
            6 => SimOp::GetEnv(tape.range(0..ENV_NAMES.len() as u64, "env_idx") as usize),
            7 => SimOp::WriteOut(tape.range(0..OUT_NAMES.len() as u64, "out_idx") as usize),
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

    let real_root = RealRoot::resolve(&ws).expect("resolve ws");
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
        fs::write(ws.join(rel), "mutated-by-oracle-check\n").expect("mutate file");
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
    fs::create_dir_all(ws.join("crates/core/src")).expect("crates/core/src");
    fs::create_dir_all(ws.join("crates/regex/src")).expect("crates/regex/src");
    fs::create_dir_all(ws.join("crates/searcher/src")).expect("crates/searcher/src");
    fs::create_dir_all(ws.join("tests")).expect("tests");

    // 240 unrelated workspace source files (modeling ripgrep's 235+ workspace files).
    for i in 0..80 {
        fs::write(ws.join(format!("crates/core/src/mod_{i}.rs")), format!("pub const A: usize = {i};\n")).expect("core");
        fs::write(ws.join(format!("crates/regex/src/mod_{i}.rs")), format!("pub const B: usize = {i};\n")).expect("regex");
        fs::write(ws.join(format!("crates/searcher/src/mod_{i}.rs")), format!("pub const C: usize = {i};\n")).expect("searcher");
    }
    fs::write(ws.join("Cargo.toml"), "[package]\nname = \"ripgrep\"\nversion = \"14.1.0\"\n").expect("Cargo.toml");
    fs::write(ws.join("build.rs"), "fn main() {}\n").expect("build.rs");

    let commit_a = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef";
    let commit_b = "cafebabecafebabecafebabecafebabecafebabe";
    init_fake_git(&ws, commit_a);

    let real_root = RealRoot::resolve(&ws).expect("resolve ripgrep ws");
    let tree = Tree::Dir(real_root);
    let root = ScriptRoot::member("").expect("root package member");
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

    let backing = TracedGrantBacking::prepare("ripgrep 14.1.0", &root, &env, &deps, alloc).expect("backing");
    let slices = TracedGrantSlices::new(&backing, alloc).expect("slices");
    let grants = slices
        .grants("ripgrep 14.1.0", base, RunLimits::STANDARD, Duration::from_secs(30), Fuel::SCRIPT)
        .expect("grants");

    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    let mut driver = TracedDriver::new_planted(
        "ripgrep 14.1.0",
        &tree,
        &root,
        &deps,
        "aarch64-apple-darwin",
        CMode::Built,
        None,
        &[],
        NoPlant,
    );
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: sys_limits(), wire: WireLimits::SHIPPED, alloc });
    let mut now = 0u64;

    // Handshake.
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).expect("handshake");

    // Run `git rev-parse HEAD` (NO `cargo:rerun-if-changed`, NO unrelated file opens).
    let (r_fd, w_fd) = sys.pipe().expect("pipe");
    let act = sys.actions_new();
    sys.actions_dup2(act, w_fd.0, 1).expect("dup2 stdout");
    sys.spawn(b"git", b"rev-parse\0HEAD\0", b"", Some(act)).expect("spawn git");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).expect("git spawn");
    let Ok(Ret::Int(pid)) = sys.result().expect("spawn ret") else {
        panic!("expected git pid");
    };
    let _ = sys.waitpid(pid as i32);
    let _ = sys.close(w_fd);
    let mut sha_buf = [0u8; 64];
    let n = sys.read(r_fd, &mut sha_buf, None).expect("read git stdout");
    let sha = core::str::from_utf8(&sha_buf[..n]).expect("utf8 sha").trim().to_owned();
    assert_eq!(sha, commit_a);
    let _ = sys.close(r_fd);
    let _ = sys.actions_destroy(act);

    // Write generated file into OUT_DIR and emit `cargo:rustc-env=RIPGREP_GIT_HASH=...`.
    let gen_path = format!("{out_dir}/version.rs");
    sys.open(MAC.at_fdcwd, gen_path.as_bytes(), MAC.o_wronly | MAC.o_creat | MAC.o_trunc).expect("open version.rs");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).expect("open gen");
    let Ok(Ret::Int(gfd)) = sys.result().expect("gen fd") else {
        panic!("expected gen fd");
    };
    let gen_body = format!("pub const GIT_HASH: &str = \"{sha}\";\n");
    sys.write(Fd(gfd as i32), gen_body.as_bytes(), None).expect("write version.rs");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).expect("write gen");
    let _ = sys.result().expect("write gen ret");
    let _ = sys.close(Fd(gfd as i32));

    let cargo_line = format!("cargo:rustc-env=RIPGREP_GIT_HASH={sha}\n");
    sys.write(Fd(1), cargo_line.as_bytes(), None).expect("write stdout");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).expect("stdout");
    let _ = sys.result().expect("stdout ret");

    sys.exit(0).expect("exit 0");
    pump_sys_host(&mut sys, &mut host, &mut driver, &mut now, alloc).expect("exit");

    let done = host.finish().expect("host finished cleanly");
    let run = driver.finish_done(done, base, out_dir, RunLimits::STANDARD, alloc).expect("finish_done");

    // Exact minimal read list: ONLY the single `git:\nrev-parse HEAD` read — 0 of the 240 workspace files!
    assert_eq!(run.reads.len(), 1, "expected exactly 1 minimal read, got {:?}", run.reads);
    assert_eq!(run.reads[0].subject, "git:\nrev-parse HEAD");
    assert_eq!(
        answer_now(&tree, &run.reads[0].subject).expect("answer_now git"),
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
    fs::write(ws.join("crates/core/src/mod_0.rs"), "pub const A: usize = 9999;\n").expect("edit unrelated");
    assert_eq!(
        answer_now(&tree, &run.reads[0].subject).expect("answer_now after unrelated edit"),
        run.reads[0].digest,
        "unrelated source edit must NOT invalidate the ripgrep build script"
    );

    // Advancing HEAD invalidates the single git read immediately.
    fs::write(ws.join(".git/refs/heads/main"), format!("{commit_b}\n")).expect("advance HEAD");
    assert_ne!(
        answer_now(&tree, &run.reads[0].subject).expect("answer_now after commit"),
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
    let backing = TracedGrantBacking::prepare("fuel-test 0.1.0", &root, &env, &deps, alloc).expect("backing");
    let slices = TracedGrantSlices::new(&backing, alloc).expect("slices");

    // 1. Fuel exhaustion via Event::Retired.
    let small_fuel = Fuel { instructions: 100, cpu_ns: 1_000_000, calls: 100 };
    let grants = slices
        .grants("fuel-test 0.1.0", ContentId([1; 32]), RunLimits::STANDARD, Duration::from_secs(10), small_fuel)
        .expect("grants");
    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    let mut driver = TracedDriver::new_planted(
        "fuel-test 0.1.0",
        &tree,
        &root,
        &deps,
        "aarch64-apple-darwin",
        CMode::Built,
        None,
        &[],
        NoPlant,
    );
    host.step(Nanos(1), Event::Retired { instructions: 250 }).expect("retired event");
    let killed = driver.drain_effects(&mut host, Nanos(1), alloc, |_| Ok(())).expect("drain");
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
        .expect("grants2");
    let mut host2 = Host::new(HostOpts { grants: grants2, wire: WireLimits::SHIPPED, alloc });
    let mut driver2 = TracedDriver::new_planted(
        "fuel-test 0.1.0",
        &tree,
        &root,
        &deps,
        "aarch64-apple-darwin",
        CMode::Built,
        None,
        &[],
        NoPlant,
    );
    host2.step(Nanos(0), Event::Tick).expect("tick 0");
    host2.step(Nanos(10_000_000), Event::Tick).expect("tick past deadline");
    let killed2 = driver2.drain_effects(&mut host2, Nanos(10_000_000), alloc, |_| Ok(())).expect("drain2");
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
    let backing = TracedGrantBacking::prepare("wire-test 0.1.0", &root, &env, &deps, alloc).expect("backing");
    let slices = TracedGrantSlices::new(&backing, alloc).expect("slices");
    let grants = slices
        .grants("wire-test 0.1.0", ContentId([3; 32]), RunLimits::STANDARD, Duration::from_secs(10), Fuel::SCRIPT)
        .expect("grants");
    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    host.step(Nanos(1), Event::Frame(&[0xff, 0xff])).expect("step corrupt frame");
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
    let s = dir.to_str().expect("utf8");
    // Missing marker -> false (legacy / allowlisted-unsafe path).
    assert!(!module_is_verified_safe(s).expect("absent marker"));

    fs::write(dir.join(SAFETY_MARKER_FILE), format!("{VERIFIED_SAFE_MARKER}\n")).expect("write verified-safe");
    assert!(module_is_verified_safe(s).expect("verified-safe marker"));

    fs::write(dir.join(SAFETY_MARKER_FILE), "allowlisted-unsafe\n").expect("write allowlisted-unsafe");
    assert!(!module_is_verified_safe(s).expect("allowlisted-unsafe marker"));

    let _ = fs::remove_dir_all(&dir);
}

/// Helper calling `(*cb).comptime_frame` with one encoded `Call` and decoding the `Answer`.
unsafe fn send_inproc_call<'a>(
    cb: &BlazePmHostCallbacks,
    call: &Call<'_>,
    alloc: Alloc<'a>,
) -> Result<Vec<u8>, core::ffi::c_int> {
    let frame_fn = cb.comptime_frame.expect("comptime_frame callback must be installed");
    let mut req = OwnVec::new_in(alloc);
    write_call(call, &mut req, WireLimits::SHIPPED).expect("encode call");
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
    let raw = unsafe { send_inproc_call(cb, &Call::Hello { protocol: PROTOCOL }, alloc) }.expect("hello");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).expect("split").expect("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::Hello { protocol: PROTOCOL }));

    // 2. Cwd
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Cwd, alloc) }.expect("cwd");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).expect("split").expect("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::Value { value: Some(b"/package") }));

    // 3. Env("CARGO_PKG_NAME")
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Env { name: b"CARGO_PKG_NAME" }, alloc) }.expect("env");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).expect("split").expect("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::Value { value: Some(b"demo-crate") }));

    // 4. Look(Read, "src/abi.json")
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Look { path: b"src/abi.json", want: Want::Read }, alloc) }.expect("read");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).expect("split").expect("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::File { bytes: b"{\"ok\":true}" }));

    // 5. Look(Stat, "src/missing.json")
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Look { path: b"src/missing.json", want: Want::Stat }, alloc) }.expect("stat");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).expect("split").expect("frame");
    assert_eq!(read_answer(body, WireLimits::SHIPPED), Ok(Answer::Error(blaze_comptime::SysError::NotFound)));

    // 6. Look(List, "src")
    // SAFETY: `cb` is valid for this synchronous call.
    let raw = unsafe { send_inproc_call(cb, &Call::Look { path: b"src", want: Want::List }, alloc) }.expect("list");
    let (body, _) = split_frame(&raw, WireLimits::SHIPPED).expect("split").expect("frame");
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
    let runtime = Runtime::new(blaze_own::testing::heap()).expect("runtime");
    let alloc = heap();
    let files = Files::Listed(Arc::from([(String::from("src/abi.json"), (&b"{\"ok\":true}"[..]).into())]));
    let env = PackageEnv::set_only(vec![("CARGO_PKG_NAME".to_owned(), "demo-crate".to_owned())]).expect("env");
    let package = Arc::new(Package::new(files, env).expect("package"));
    let export = Exported { name: "my_macro".to_owned(), kind: ProcKind::FnLike, index: 0, helpers: Vec::new() };
    let input = lex("fn ok() {}", Edition::E2021, alloc).expect("lexes");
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
    .expect("comptime_frame macro succeeds");

    // Every tracked read must be present and validate against `sandbox::answer_now`.
    let subjects: Vec<&str> = ran.produced.reads.list().iter().map(|r| ran.produced.reads.subject(r)).collect();
    for expected in ["env:CARGO_PKG_NAME", "file:src/abi.json", "stat:src/missing.json", "dir:src"] {
        assert!(subjects.contains(&expected), "missing tracked read `{expected}` in {subjects:?}");
    }
    for read in ran.produced.reads.list().iter() {
        let subject = ran.produced.reads.subject(read);
        let now = pm_answer_now(&package, subject).expect("sandbox::answer_now");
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
