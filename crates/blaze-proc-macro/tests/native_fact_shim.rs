//! D112 interim, brief N7 (main's ruling): a NATIVE build script that runs
//! `sw_vers -productVersion` (libusb1-sys 0.7.0's build.rs:27) gets the pinned version from the
//! fact shim, and the run's read list holds that question; with no pins the shim exits 127 and
//! names the question, never reaching the machine's `/usr/bin/sw_vers`.
//!
//! This test binary (harness = false) plays three parts by how it is started, as
//! native_sandbox's hostile child does: run as `sw_vers` (a link in the run's `bin/`) it IS the
//! fact shim (`native_facts::shim_main`); run with `CHILD` set it is the build script, which
//! spawns `sw_vers -productVersion` found by `PATH` and writes what it got to `OUT_DIR/answer`;
//! run plainly it is the test, which runs itself confined through `native_script::run_script`.
//! Prints "native fact shim: sw_vers -productVersion answered 27.0.1 from the pins, read
//! listed; without pins exit 127, refused by name".

use core::sync::atomic::{AtomicU32, Ordering};
use core::time::Duration;
use std::{path::Path, sync::Arc};

use blaze_build_script::{
    Env,
    fact_shim::{PROGRAMS, program_name},
    guarded::{GuardedString, GuardedVec},
    key::RunLimits,
    probe::Table,
    probe_check::{Cause, CheckerId, Checked, ProbeAnswer, ProbeChecker, Question},
    toolchain::{CInputs, Shelf},
};
use blaze_ids::ContentId;
use blaze_own::{Alloc, Heap};
use blaze_proc_macro::{
    native_facts::{self, IMAGE_SUBJECT, ProbeRpcServer, ShimRun},
    native_script::{NativeScript, run_script},
    script_probes::{MemProbeStore, ScriptProbes},
    spawn_route::FactPins,
};

const CHILD: &str = "BLAZE_N7_CHILD";
const PROBE_CHILD: &str = "BLAZE_ANYHOW_PROBE_CHILD";
const PROBE_HOST: &str = "aarch64-apple-darwin";
const ANYHOW_NIGHTLY_SNIPPET: &[u8] = b"#![feature(error_generic_member_access)]\npub fn probe_nightly() {}\n";
const UNKNOWN_PROBE_SNIPPET: &[u8] = b"pub fn unknown_incomplete_probe() {}\n";

fn main() {
    let argv0 = std::env::args().next().unwrap_or_default();
    if PROGRAMS.contains(&program_name(&argv0)) {
        std::process::exit(native_facts::shim_main(Heap::process()));
    }
    if std::env::var_os(PROBE_CHILD).is_some() {
        probe_child();
        return;
    }
    if std::env::var_os(CHILD).is_some() {
        child();
        return;
    }
    the_native_script_gets_the_pinned_version();
    the_hermetic_native_script_answers_anyhow_probes_via_rpc();
}

/// The build script: libusb1-sys's `Command::new("sw_vers").args(["-productVersion"])`.
fn child() {
    let out_dir = std::env::var("OUT_DIR").unwrap_or_else(|e| panic!("OUT_DIR: {e:?}"));
    let said = match std::process::Command::new("sw_vers").args(["-productVersion"]).output() {
        Ok(out) => format!(
            "code={:?}\nstdout={}\nstderr={}",
            out.status.code(),
            std::string::String::from_utf8_lossy(&out.stdout).trim_end(),
            std::string::String::from_utf8_lossy(&out.stderr).trim_end()
        ),
        Err(e) => format!("spawn failed: {e}"),
    };
    std::fs::write(format!("{out_dir}/answer"), said).unwrap_or_else(|e| panic!("OUT_DIR/answer: {e:?}"));
    // What the confined script was shown of cargo's variables (the hermetic spec's env is exact
    // pairs: one dropped is a script that cannot find its output folder or its target).
    let seen: std::vec::Vec<std::string::String> =
        SEEN_VARS.iter().map(|name| format!("{name}={}", std::env::var(name).unwrap_or_else(|_| "unset".to_owned()))).collect();
    std::fs::write(format!("{out_dir}/env"), seen.join("\n")).unwrap_or_else(|e| panic!("OUT_DIR/env: {e:?}"));
}

/// The variables the script reports back, as cargo and Step-A determinism set them for a build script.
const SEEN_VARS: [&str; 11] = [
    "OUT_DIR",
    "CARGO_MANIFEST_DIR",
    "TARGET",
    "HOST",
    "PROFILE",
    "NUM_JOBS",
    "LANG",
    "LC_ALL",
    "SOURCE_DATE_EPOCH",
    "TZ",
    "ZERO_AR_DATE",
];

struct Run {
    answer: std::string::String,
    reads: std::vec::Vec<(std::string::String, bool)>,
}

fn run_once(name: &str, pins: Option<&FactPins>) -> Run {
    let alloc = blaze_own::testing::heap().alloc();
    let root = std::env::temp_dir().join(format!("blaze-n7-{}-{name}", std::process::id()));
    _ = std::fs::remove_dir_all(&root);
    for dir in ["package", "out", "shelf", "sdk/include", "work", "files"] {
        std::fs::create_dir_all(root.join(dir)).unwrap_or_else(|e| panic!("a test folder: {e:?}"));
    }
    let root = root.canonicalize().unwrap_or_else(|e| panic!("the folder's real path: {e:?}"));
    let text = |dir: &str| root.join(dir).to_str().unwrap_or_else(|| panic!("a UTF-8 temp path")).to_owned();
    let (package, out, shelf, sdk, work, files) = (text("package"), text("out"), text("shelf"), text("sdk"), text("work"), text("files"));
    let exe = std::env::current_exe()
        .unwrap_or_else(|e| panic!("the test binary: {e:?}"))
        .canonicalize()
        .unwrap_or_else(|e| panic!("its real path: {e:?}"));
    let exe = exe.to_str().unwrap_or_else(|| panic!("a UTF-8 path")).to_owned();

    // The command's edge, then the run: the shim (this binary) placed, a facts folder made.
    let shim = native_facts::place_shim(&work, &exe).unwrap_or_else(|e| panic!("{e}"));
    let facts: ShimRun = native_facts::prepare(&shim, &work, "k", pins, alloc).unwrap_or_else(|e| panic!("{e}"));

    let mut vars = GuardedVec::new_in(alloc);
    let pair = |n: &str, v: &str| (GuardedString::from_str_in(n, alloc), GuardedString::from_str_in(v, alloc));
    vars.push(pair("CARGO_MANIFEST_DIR", "/package"));
    vars.push(pair("OUT_DIR", "/target/debug/build/n7-0/out"));
    vars.push(pair(CHILD, "1"));
    vars.push(pair("TARGET", "aarch64-apple-darwin"));
    vars.push(pair("HOST", "aarch64-apple-darwin"));
    vars.push(pair("PROFILE", "debug"));
    // `Env` is sorted by name (its `get` searches it): unsorted, `BLAZE_N7_CHILD` after
    // `OUT_DIR` hid `OUT_DIR` from the search, and the run was refused as `MissingVar`.
    vars.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    let env = Env { vars };
    let c = CInputs {
        shelf: Shelf { dir: &shelf, clang_major: "23" },
        sysroot_kind: if cfg!(target_os = "macos") {
            blaze_build_script::toolchain::Sysroot::MacosSdk
        } else {
            blaze_build_script::toolchain::Sysroot::LinuxHost
        },
        sysroot: &sdk,
        sysroot_extra_reads: &[],
        linux_clang_cfg: None,
        out_dir: &out,
        package: &package,
        seen: blaze_expand::seen::SeenRoot::Package,
        macos_min: "11.0",
    };
    let io = bstd::io::Io::native(bstd::io::NativeWorld {
        root: Path::new("/"),
        threads: 1,
        env: bstd::env::Vars::given(Default::default()),
        args: bstd::args::ArgList::given(Default::default()),
        host_name: Default::default(),
        seed: Some(0),
        above: 0,
        limits: bstd::io::Limits::USUAL,
    })
    .unwrap_or_else(|e| panic!("native root world: {e:?}"));
    let fs_root = io.need_fs().unwrap_or_else(|e| panic!("fs: {e:?}")).root();
    let script = NativeScript {
        // A test's run: no record is kept, so any key names its trees.
        key: blaze_ids::ContentId([7; 32]),
        program: &exe,
        c,
        env: &env,
        reads: &[],
        shown: &[],
        host_tools: &[],
        facts: Some(&facts),
        jobs: None,
        confined: None,
        limits: RunLimits::STANDARD,
        deadline: Duration::from_secs(60),
        files: &files,
        fs_root: &fs_root,
    };
    let ran = run_script(&script, alloc).unwrap_or_else(|e| panic!("{e}"));
    // A stored file of the record: its bytes in the file area under its digest.
    let stored = ran.outputs.stored_file("answer").unwrap_or_else(|| panic!("the script's OUT_DIR/answer"));
    let name = blaze_hex::Hex(&stored.sha256);
    let answer = std::string::String::from_utf8_lossy(&std::fs::read(format!("{files}/{name}"))
        .unwrap_or_else(|e| panic!("the stored answer in the area: {e:?}")))
        .into_owned();
    let stored = ran.outputs.stored_file("env").unwrap_or_else(|| panic!("the script's OUT_DIR/env"));
    let name = blaze_hex::Hex(&stored.sha256);
    let seen = std::string::String::from_utf8_lossy(&std::fs::read(format!("{files}/{name}"))
        .unwrap_or_else(|e| panic!("the stored env in the area: {e:?}")))
        .into_owned();
    // The folders are the real ones (the script writes there); cargo's others as given; one job;
    // Step-A deterministic locale/clock/tz/ar vars always set.
    let expected = format!(
        "OUT_DIR={out}\nCARGO_MANIFEST_DIR={package}\nTARGET=aarch64-apple-darwin\nHOST=aarch64-apple-darwin\nPROFILE=debug\nNUM_JOBS=1\nLANG=C\nLC_ALL=C\nSOURCE_DATE_EPOCH=0\nTZ=UTC0\nZERO_AR_DATE=1"
    );
    assert_eq!(seen, expected, "what the confined script saw of cargo's variables");
    let asked = native_facts::reads(&facts, pins, alloc).unwrap_or_else(|e| panic!("{e}"));
    let reads = asked.reads.iter().map(|r| (r.subject.clone(), r.digest.is_some())).collect();
    _ = std::fs::remove_dir_all(&root);
    Run { answer, reads }
}

fn the_native_script_gets_the_pinned_version() {
    let pins = FactPins {
        clang_version_text: "clang version 23.1.4\nTarget: arm64-apple-darwin\n".to_owned(),
        macos_product_version: "27.0.1".to_owned(),
        macos_build_version: "26A434".to_owned(),
    };
    let pinned = run_once("pinned", Some(&pins));
    assert!(pinned.answer.starts_with("code=Some(0)\nstdout=27.0.1\n"), "{}", pinned.answer);
    assert_eq!(pinned.reads, [("sw_vers\n-productVersion".to_owned(), true)]);

    // Control: the pin gone: exit 127, the question named, no answer; the read still listed.
    let unpinned = run_once("unpinned", None);
    assert!(unpinned.answer.starts_with("code=Some(127)\nstdout=\n"), "{}", unpinned.answer);
    assert!(unpinned.answer.contains("`sw_vers -productVersion` refused"), "{}", unpinned.answer);
    assert_eq!(unpinned.reads, [("sw_vers\n-productVersion".to_owned(), false)]);
    println!("native fact shim: sw_vers -productVersion answered 27.0.1 from the pins, read listed; without pins exit 127, refused by name");
}

/// Real `anyhow`-style build script child running inside Seatbelt/Landlock confinement.
fn probe_child() {
    let out_dir = std::env::var("OUT_DIR").unwrap_or_else(|e| panic!("OUT_DIR: {e:?}"));
    let pkg_dir = std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|e| panic!("CARGO_MANIFEST_DIR: {e:?}"));
    // asks blaze: probe_child spawns blaze-fact-shim via $RUSTC, not rustc
    let rustc = std::env::var("RUSTC").unwrap_or_else(|e| panic!("RUSTC: {e:?}"));
    let mode = std::env::var(PROBE_CHILD).unwrap_or_else(|e| panic!("PROBE_CHILD: {e:?}"));

    let run_rustc = |args: &[&str], bootstrap: Option<&str>| -> std::string::String {
        // asks blaze: probe_child spawns blaze-fact-shim via $RUSTC, not rustc
        let mut cmd = std::process::Command::new(&rustc);
        cmd.args(args);
        match bootstrap {
            Some(v) => {
                cmd.env("RUSTC_BOOTSTRAP", v);
            }
            None => {
                cmd.env_remove("RUSTC_BOOTSTRAP");
            }
        }
        let out = cmd.output().unwrap_or_else(|e| panic!("spawn rustc shim: {e:?}"));
        format!(
            "code={:?}|stdout={}|stderr={}",
            out.status.code(),
            std::string::String::from_utf8_lossy(&out.stdout).trim_end().replace('\n', ";"),
            std::string::String::from_utf8_lossy(&out.stderr).trim_end().replace('\n', ";")
        )
    };

    let nightly_path = format!("{pkg_dir}/src/probe/nightly.rs");
    let unknown_path = format!("{pkg_dir}/src/probe/unknown.rs");
    let anyhow_args = [
        "--cfg=anyhow_build_probe",
        "--edition=2018",
        "--crate-name=anyhow",
        "--crate-type=lib",
        "--cap-lints=allow",
        "--emit=dep-info,metadata",
        "--out-dir",
        out_dir.as_str(),
        nightly_path.as_str(),
        "--target",
        PROBE_HOST,
    ];
    let unknown_args = [
        "--cfg=anyhow_build_probe",
        "--edition=2018",
        "--crate-name=anyhow",
        "--crate-type=lib",
        "--cap-lints=allow",
        "--emit=dep-info,metadata",
        "--out-dir",
        out_dir.as_str(),
        unknown_path.as_str(),
        "--target",
        PROBE_HOST,
    ];

    let report = match mode.as_str() {
        "answered" => {
            let p1 = run_rustc(&anyhow_args, None);
            let p2 = run_rustc(&anyhow_args, None);
            let p3 = run_rustc(&anyhow_args, Some("-1"));
            let p4 = run_rustc(&["--print", "cfg", "--target", PROBE_HOST], None);
            format!("{p1}\n{p2}\n{p3}\n{p4}")
        }
        "unknown" => run_rustc(&unknown_args, None),
        "no-checker" => run_rustc(&anyhow_args, None),
        other => panic!("unexpected probe child mode {other}"),
    };
    std::fs::write(format!("{out_dir}/probe_report"), report)
        .unwrap_or_else(|e| panic!("OUT_DIR/probe_report: {e:?}"));
}

struct TestProbeChecker {
    id: CheckerId,
    calls: AtomicU32,
}

impl ProbeChecker for TestProbeChecker {
    fn id(&self) -> CheckerId {
        self.id
    }

    fn check<'a>(&self, question: &Question<'_, '_>, alloc: Alloc<'a>) -> ProbeAnswer<'a> {
        self.calls.fetch_add(1, Ordering::Relaxed);
        match question {
            Question::Compile(c) => {
                assert_eq!(c.target, PROBE_HOST);
                assert!(c.line.cfgs.iter().any(|cfg| *cfg == "anyhow_build_probe"), "missing --cfg=anyhow_build_probe: {:?}", c.line.cfgs);
                if c.source == ANYHOW_NIGHTLY_SNIPPET {
                    if c.bootstrap == Some("-1") {
                        ProbeAnswer::Checked(Checked {
                            errors: 1,
                            first: Some(GuardedString::from_str_in(
                                "error[E0554]: `#![feature]` may not be used on the stable release channel",
                                alloc,
                            )),
                            env_read: GuardedVec::new_in(alloc),
                        })
                    } else {
                        ProbeAnswer::Checked(Checked {
                            errors: 0,
                            first: None,
                            env_read: GuardedVec::new_in(alloc),
                        })
                    }
                } else {
                    ProbeAnswer::Unknown(Cause::Incomplete {
                        item: GuardedString::from_str_in("unknown_incomplete_probe", alloc),
                        why: GuardedString::from_str_in("planted unknown probe", alloc),
                    })
                }
            }
            Question::Print(_) => ProbeAnswer::Printed(GuardedString::from_str_in("target_arch=\"aarch64\"\nunix\n", alloc)),
        }
    }
}

fn run_probe_case(
    name: &str,
    mode: &str,
    probes: Option<ScriptProbes>,
) -> (std::string::String, native_facts::Asked) {
    let alloc = blaze_own::testing::heap().alloc();
    let root = std::env::temp_dir().join(format!("blaze-anyhow-rpc-{}-{name}", std::process::id()));
    _ = std::fs::remove_dir_all(&root);
    for dir in ["package/src/probe", "out", "shelf", "sdk/include", "work", "files"] {
        std::fs::create_dir_all(root.join(dir)).unwrap_or_else(|e| panic!("test dir: {e:?}"));
    }
    std::fs::write(root.join("package/src/probe/nightly.rs"), ANYHOW_NIGHTLY_SNIPPET)
        .unwrap_or_else(|e| panic!("nightly.rs: {e:?}"));
    std::fs::write(root.join("package/src/probe/unknown.rs"), UNKNOWN_PROBE_SNIPPET)
        .unwrap_or_else(|e| panic!("unknown.rs: {e:?}"));
    let root = root.canonicalize().unwrap_or_else(|e| panic!("real root: {e:?}"));
    let text = |dir: &str| root.join(dir).to_str().unwrap_or_else(|| panic!("utf8")).to_owned();
    let (package, out, shelf, sdk, work, files) = (text("package"), text("out"), text("shelf"), text("sdk"), text("work"), text("files"));
    let exe = std::env::current_exe()
        .unwrap_or_else(|e| panic!("exe: {e:?}"))
        .canonicalize()
        .unwrap_or_else(|e| panic!("real exe: {e:?}"));
    let exe = exe.to_str().unwrap_or_else(|| panic!("utf8")).to_owned();

    let shim = native_facts::place_shim(&work, &exe).unwrap_or_else(|e| panic!("{e}"));
    let facts: ShimRun = native_facts::prepare_with_probes(&shim, &work, "anyhow-k", None, PROBE_HOST, &Table::EMPTY, alloc)
        .unwrap_or_else(|e| panic!("{e}"));
    let rpc_server = probes.map(|p| {
        ProbeRpcServer::start(&facts, PROBE_HOST, p, Duration::from_secs(30)).unwrap_or_else(|e| panic!("{e}"))
    });

    let mut vars = GuardedVec::new_in(alloc);
    let pair = |n: &str, v: &str| (GuardedString::from_str_in(n, alloc), GuardedString::from_str_in(v, alloc));
    vars.push(pair("CARGO_MANIFEST_DIR", "/package"));
    vars.push(pair("OUT_DIR", "/target/debug/build/anyhow-0/out"));
    vars.push(pair(PROBE_CHILD, mode));
    vars.push(pair("TARGET", PROBE_HOST));
    vars.push(pair("HOST", PROBE_HOST));
    vars.push(pair("PROFILE", "debug"));
    vars.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    let env = Env { vars };
    let c = CInputs {
        shelf: Shelf { dir: &shelf, clang_major: "23" },
        sysroot_kind: if cfg!(target_os = "macos") {
            blaze_build_script::toolchain::Sysroot::MacosSdk
        } else {
            blaze_build_script::toolchain::Sysroot::LinuxHost
        },
        sysroot: &sdk,
        sysroot_extra_reads: &[],
        linux_clang_cfg: None,
        out_dir: &out,
        package: &package,
        seen: blaze_expand::seen::SeenRoot::Package,
        macos_min: "11.0",
    };
    let io = bstd::io::Io::native(bstd::io::NativeWorld {
        root: Path::new("/"),
        threads: 1,
        env: bstd::env::Vars::given(Default::default()),
        args: bstd::args::ArgList::given(Default::default()),
        host_name: Default::default(),
        seed: Some(0),
        above: 0,
        limits: bstd::io::Limits::USUAL,
    })
    .unwrap_or_else(|e| panic!("native root world: {e:?}"));
    let fs_root = io.need_fs().unwrap_or_else(|e| panic!("fs: {e:?}")).root();
    let script = NativeScript {
        key: ContentId([9; 32]),
        program: &exe,
        c,
        env: &env,
        reads: &[],
        shown: &[],
        host_tools: &[],
        facts: Some(&facts),
        jobs: None,
        confined: None,
        limits: RunLimits::STANDARD,
        deadline: Duration::from_secs(60),
        files: &files,
        fs_root: &fs_root,
    };
    let ran = run_script(&script, alloc).unwrap_or_else(|e| panic!("{e}"));
    let rpc_report = rpc_server.map(|s| s.finish().unwrap_or_else(|e| panic!("{e}")));
    let stored = ran.outputs.stored_file("probe_report").unwrap_or_else(|| panic!("OUT_DIR/probe_report"));
    let report = std::string::String::from_utf8_lossy(
        &std::fs::read(format!("{files}/{}", blaze_hex::Hex(&stored.sha256)))
            .unwrap_or_else(|e| panic!("stored probe_report: {e:?}")),
    )
    .into_owned();
    let asked = native_facts::reads_with_rpc(&facts, None, rpc_report.as_ref(), alloc).unwrap_or_else(|e| panic!("{e}"));
    _ = std::fs::remove_dir_all(&root);
    (report, asked)
}

fn the_hermetic_native_script_answers_anyhow_probes_via_rpc() {
    let checker = Arc::new(TestProbeChecker {
        id: CheckerId(ContentId([0x77; 32])),
        calls: AtomicU32::new(0),
    });
    let store = Arc::new(MemProbeStore::default());
    let probes = ScriptProbes {
        checker: Arc::clone(&checker) as _,
        records: Arc::clone(&store) as _,
    };

    // 1. Real HermeticNative build script runs anyhow's exact rustc probe twice (2nd hits CAS),
    //    then once with RUSTC_BOOTSTRAP=-1 (rejected exit 1, still answered!), plus `--print cfg`.
    let (report, asked) = run_probe_case("answered", "answered", Some(probes.clone()));
    let lines: std::vec::Vec<&str> = report.lines().collect();
    assert_eq!(lines.len(), 4, "expected 4 probe outputs, got:\n{report}");
    assert_eq!(lines[0], "code=Some(0)|stdout=|stderr=", "1st anyhow probe must exit 0");
    assert_eq!(lines[1], "code=Some(0)|stdout=|stderr=", "2nd identical anyhow probe must exit 0 (CAS hit)");
    assert!(lines[2].starts_with("code=Some(1)|stdout=|stderr=error[E0554]:"), "RUSTC_BOOTSTRAP=-1 must exit 1 with E0554: {}", lines[2]);
    assert!(lines[3].starts_with("code=Some(0)|stdout=target_arch=\"aarch64\";unix"), "--print cfg must exit 0: {}", lines[3]);
    assert_eq!(checker.calls.load(Ordering::Relaxed), 3, "2nd identical anyhow probe must hit CAS (3 checker calls for 4 probes)");
    assert_eq!(store.len(), 3, "3 distinct probe keys cached in CAS");
    assert!(asked.refused.is_empty(), "no probe should be refused: {:?}", asked.refused);
    assert_eq!(asked.probes.len(), 4, "all 4 parent-answered probes recorded in authoritative ledger");
    assert_eq!(asked.probes.iter().map(|p| p.code).collect::<std::vec::Vec<_>>(), [0, 0, 1, 0]);
    assert_eq!(asked.probes[0].key, asked.probes[1].key, "identical anyhow probe produces identical key");
    assert_eq!(asked.probes[0].digest, asked.probes[1].digest, "identical anyhow probe produces identical reply digest");
    assert_eq!(asked.reads.len(), 1, "reads contains shim image witness: {:?}", asked.reads);
    assert_eq!(asked.reads[0].subject, IMAGE_SUBJECT);
    assert!(asked.reads[0].digest.is_some(), "shim image witness must have digest");

    // 2. CONTROL (Rule 3): ProbeAnswer::Unknown exits 127 and records refused + digest: None even
    //    though the build script exited 0.
    let (unk_report, unk_asked) = run_probe_case("unknown", "unknown", Some(probes));
    assert!(unk_report.starts_with("code=Some(127)|"), "Unknown probe must exit 127: {unk_report}");
    assert!(!unk_asked.refused.is_empty(), "Unknown probe must be recorded in asked.refused");
    assert!(
        unk_asked.reads.iter().any(|r| r.subject.starts_with("rustc\n--cfg=anyhow_build_probe") && r.digest.is_none()),
        "Unknown probe must record unobserved digest: None read: {:?}",
        unk_asked.reads
    );

    // 3. CONTROL (Rule 23): Without ProbeRpcServer (no ProbeChecker), the same anyhow probe exits 127
    //    and records refused + digest: None.
    let (no_chk_report, no_chk_asked) = run_probe_case("no-checker", "no-checker", None);
    assert!(no_chk_report.starts_with("code=Some(127)|"), "Without checker, anyhow probe must exit 127: {no_chk_report}");
    assert!(!no_chk_asked.refused.is_empty(), "Without checker, probe must be refused");
    assert!(
        no_chk_asked.reads.iter().any(|r| r.subject.starts_with("rustc\n--cfg=anyhow_build_probe") && r.digest.is_none()),
        "Without checker, probe must record unobserved read: {:?}",
        no_chk_asked.reads
    );
    println!("native probe RPC: anyhow probe answered via Seatbelt/Landlock FIFO RPC + CAS; Unknown & no-checker controls refused");
}
