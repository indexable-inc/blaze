//! The probe checker's seam (script_probes.rs) driven through `ScriptSandbox::spawn`, the one
//! host call a wasm build script's spawn makes, with the core's fake checker: the real line of
//! bigdecimal's autocfg probe that stopped turso's scripts on 2026-11-21 (`CannotAnswerYet`,
//! reports/turso/c1647) answered by the checker and kept once; a rejection is exit 1 with its
//! first error; a checker that cannot say stops the script by name and keeps nothing.

use core::cell::Cell;
use std::sync::{Arc, Mutex};

use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_build_script::key::CMode;
use blaze_build_script::probe_check::fake::{FakeChecker, FakeRow, FakeVerdict};
use blaze_build_script::probe_check::{CheckerId, ProbeAnswer, ProbeChecker, ProbeKey, Question};
use blaze_comptime::{Call, Effect, Event, Fuel, Host, HostOpts, Nanos, WireLimits, Words};
use blaze_ids::ContentId;
use blaze_mem::{Frame, Tag};
use blaze_own::{Alloc, Erased};

use crate::TestValue;
use crate::comptime_script::{ComptimeScriptError, TracedDriver, TracedGrantBacking, TracedGrantSlices};
use crate::script_probes::{MemProbeStore, ProbeReply, ScriptProbes, answer_probe};
use crate::script_sandbox::{Refusal, Script, ScriptRoot, ScriptSandbox, SpawnRefusal, Tree, dep_mount::DepViews};
use crate::spawn_route::SpawnSetting;
use crate::spawn_route_tests::{script, shim};

const HOST: &str = "aarch64-apple-darwin";

/// bigdecimal's autocfg `probe_expression("0i64.unsigned_abs()")`, as turso's check printed it.
const BIGDECIMAL: &[&str] = &[
    "rustc",
    "--crate-name",
    "autocfg_dca8b2ac880013e3_1",
    "--crate-type=lib",
    "--out-dir",
    "/out",
    "--emit=llvm-ir",
    "--target",
    "aarch64-apple-darwin",
    "-",
];
const BIGDECIMAL_SNIPPET: &[u8] = b"pub fn probe() { let _ = 0i64.unsigned_abs(); }";
const REMOVED_SNIPPET: &[u8] = b"#![feature(box_syntax)]";
const REMOVED_ERROR: &str = "error[E0557]: feature has been removed";
/// A snippet no row answers: the fake's `Incomplete`.
const UNKNOWN_SNIPPET: &[u8] = b"pub fn probe() { let _ = 0i64.isqrt(); }";

static ROWS: [FakeRow<'static>; 2] = [
    FakeRow { source: BIGDECIMAL_SNIPPET, target: HOST, verdict: FakeVerdict::Accepted },
    FakeRow { source: REMOVED_SNIPPET, target: HOST, verdict: FakeVerdict::Rejected(REMOVED_ERROR) },
];

/// The core's fake behind a lock: a command's checker is shared by its runs (`Sync`).
struct Shared(Mutex<FakeChecker<'static>>);

impl Shared {
    fn calls(&self) -> u32 {
        crate::host::lock(&self.0).calls.get()
    }
}

impl ProbeChecker for Shared {
    fn id(&self) -> CheckerId {
        crate::host::lock(&self.0).id
    }

    fn check<'a>(&self, question: &Question<'_, '_>, alloc: Alloc<'a>) -> ProbeAnswer<'a> {
        crate::host::lock(&self.0).check(question, alloc)
    }
}

/// A script whose probes go to `checker` and `store` (`None`: the checker is off).
fn probing(probes: Option<(&Arc<Shared>, &Arc<MemProbeStore>)>) -> Arc<Script> {
    let base = script(CMode::Deferred, None, SpawnSetting::off());
    let probes = probes.map(|(checker, store)| ScriptProbes { checker: Arc::clone(checker) as _, records: Arc::clone(store) as _ });
    Arc::new(Script { probes, ..Script::clone(&base) })
}

/// The spawn of `argv` with `stdin`: its exit code and standard error, or the script's stop.
fn spawn(script: &Arc<Script>, argv: &[&str], stdin: &[u8]) -> Result<(i32, String), (String, Option<Refusal>)> {
    let mut sandbox = ScriptSandbox::new(Arc::clone(script));
    match sandbox.spawn(&shim(argv, false, &[], None, stdin, [2, 2])) {
        Ok(()) => {
            let reply = &sandbox.reply;
            let code = i32::from_le_bytes(reply[..4].try_into().required("the reply's code"));
            let out_len = usize::try_from(u32::from_le_bytes(reply[4..8].try_into().required("stdout's length")))
                .required("stdout length fits usize");
            let err_at = 8 + out_len;
            let err_len = usize::try_from(u32::from_le_bytes(reply[err_at..err_at + 4].try_into().required("stderr's length")))
                .required("stderr length fits usize");
            Ok((code, String::from_utf8_lossy(&reply[err_at + 4..err_at + 4 + err_len]).into_owned()))
        }
        Err(stop) => Err((stop.0, sandbox.refused.take())),
    }
}

/// The real case: bigdecimal's probe, with the checker on, is answered by it (exit 0) and its
/// answer kept once: a second script asking it reads the record, and the checker is not asked
/// again (rule 77). A removed feature's probe is exit 1 with the checker's first error. The
/// twin: a snippet the checker cannot take to its end stops the script naming the probe
/// (`ProbeUnknown`), and nothing is kept. CONTROL (rule 23): the same probe with the checker
/// off is the pinned table's, which (empty here) cannot answer it: the checker is what answered.
#[test]
fn a_probe_with_the_checker_on_is_answered_by_it_and_kept_once() {
    let checker = Arc::new(Shared(Mutex::new(FakeChecker { id: CheckerId(ContentId([9; 32])), rows: &ROWS, calls: Cell::new(0) })));
    let store = Arc::new(MemProbeStore::default());
    let on = probing(Some((&checker, &store)));

    assert_eq!(spawn(&on, BIGDECIMAL, BIGDECIMAL_SNIPPET).map(|(code, _)| code), Ok(0), "accepted: exit 0");
    assert_eq!((checker.calls(), store.len()), (1, 1), "asked once, kept once");
    assert_eq!(spawn(&on, BIGDECIMAL, BIGDECIMAL_SNIPPET).map(|(code, _)| code), Ok(0), "the next script reads the record");
    assert_eq!((checker.calls(), store.len()), (1, 1), "the record answered: the checker was not asked again");

    let rejected = spawn(&on, BIGDECIMAL, REMOVED_SNIPPET);
    assert!(rejected.as_ref().is_ok_and(|(code, stderr)| *code == 1 && stderr.contains("E0557")), "{rejected:?}");

    let kept = store.len();
    match spawn(&on, BIGDECIMAL, UNKNOWN_SNIPPET) {
        Err((words, Some(Refusal::Spawn(SpawnRefusal::ProbeUnknown { .. })))) => assert!(words.contains("cannot answer"), "{words}"),
        other => panic!("a probe the checker cannot say stops the script by name: {other:?}"),
    }
    assert_eq!(store.len(), kept, "an unknown is never kept");

    let off = probing(None);
    match spawn(&off, BIGDECIMAL, BIGDECIMAL_SNIPPET) {
        Err((_, Some(Refusal::Spawn(SpawnRefusal::CannotAnswerYet { .. })))) => {}
        other => panic!("CONTROL: with the checker off the empty table cannot answer: {other:?}"),
    }
}

/// A line the checker does not model is refused naming its argument, before any question is
/// asked: `-Z` other than `unstable-options` (`probe_check::Why::Unstable`).
#[test]
fn a_rustc_line_the_checker_does_not_model_is_refused_by_its_argument() {
    let checker = Arc::new(Shared(Mutex::new(FakeChecker { id: CheckerId(ContentId([9; 32])), rows: &ROWS, calls: Cell::new(0) })));
    let store = Arc::new(MemProbeStore::default());
    let on = probing(Some((&checker, &store)));
    let mut argv = BIGDECIMAL.to_vec();
    argv.insert(1, "-Zthreads=8");
    match spawn(&on, &argv, BIGDECIMAL_SNIPPET) {
        Err((words, Some(Refusal::Spawn(SpawnRefusal::ProbeLine { why: blaze_build_script::probe_check::Why::Unstable, .. })))) => assert!(words.contains("-Zthreads=8"), "{words}"),
        other => panic!("{other:?}"),
    }
    assert_eq!(checker.calls(), 0, "no question was asked");
}

/// `TracedDriver` (`comptime_script.rs`) delegates probes not answered by the fast static table
fn encode_probe_args_words<'a>(probe_file: &str, alloc: Alloc<'a>) -> crate::guarded::Scratch<'a, u8> {
    with alloc = alloc {
        let mut args_buf = crate::guarded::Scratch::new();
        for a in ["--crate-name", "autocfg_0", "--crate-type=lib", "--out-dir", "/out", "--emit=llvm-ir", "--target", HOST, probe_file] {
            args_buf.extend_from_slice(a.as_bytes());
            args_buf.push(0);
        }
        args_buf
    }
}

/// to `ScriptProbes` (`script_probes::answer_probe`), caches the verdict in `ProbeStore`, and
/// propagates `ProbeAnswer::Unknown` loudly rather than swallowing it (Issue #2909, Rule 3).
#[test]
fn traced_driver_answers_unpinned_probe_via_script_probes_and_caches_it() {
    let checker = Arc::new(Shared(Mutex::new(FakeChecker {
        id: CheckerId(ContentId([0x42; 32])),
        rows: &ROWS,
        calls: Cell::new(0),
    })));
    let store = Arc::new(MemProbeStore::default());
    let probes = ScriptProbes {
        checker: Arc::clone(&checker) as _,
        records: Arc::clone(&store) as _,
    };

    // Direct `answer_probe` check (shared driver seam): accepted probe hits checker once, then
    // hits `MemProbeStore` deterministically on second identical ask (even with renamed crate).
    let args1 = &BIGDECIMAL[1..];
    let reply1 = answer_probe(&probes, args1, BIGDECIMAL_SNIPPET, HOST, &[], false).required("accepted");
    assert_eq!(reply1, ProbeReply { code: 0, stdout: Vec::new(), stderr: Vec::new() });
    assert_eq!((checker.calls(), store.len()), (1, 1));

    let renamed = [
        "--crate-name", "autocfg_renamed_99",
        "--crate-type=lib",
        "--out-dir", "/other_out",
        "--emit=llvm-ir",
        "--target", HOST,
        "-",
    ];
    let reply2 = answer_probe(&probes, &renamed, BIGDECIMAL_SNIPPET, HOST, &[], false).required("cached");
    assert_eq!(reply2, reply1);
    assert_eq!((checker.calls(), store.len()), (1, 1), "renamed autocfg crate hits same CAS key");

    // Drive `TracedDriver` through `Effect::Spawn` with a file-based probe not in the empty table.
    let frame = Frame::new(Tag::Other).required("frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let files = Arc::new(vec![
        ("probe_ok.rs".to_owned(), BIGDECIMAL_SNIPPET.to_vec()),
        ("probe_unknown.rs".to_owned(), UNKNOWN_SNIPPET.to_vec()),
    ]);
    let tree = Tree::Mem { files, submodules: Arc::from([]), git: None };
    let root = ScriptRoot::package();
    let deps = DepViews::none();
    let env = blaze_build_script::Env {
        vars: with alloc = alloc {
            let mut v = GuardedVec::new();
            for (k, val) in [
                ("CARGO_MANIFEST_DIR", "/package"),
                ("OUT_DIR", "/target/debug/build/p-0/out"),
                ("RUSTC", "rustc"),
                ("TARGET", HOST),
                ("HOST", HOST),
            ] {
                v.push((GuardedString::from_str(k), GuardedString::from_str(val)));
            }
            v
        },
    };

    let run_one_spawn = |probe_file: &str, with_probes: Option<&ScriptProbes>| -> Result<i32, ComptimeScriptError> {
        let backing = TracedGrantBacking::prepare("p 0.1.0", &root, &env, &deps, alloc)?;
        let slices = TracedGrantSlices::new(&backing, alloc)?;
        let grants = slices.grants(
            "p 0.1.0",
            ContentId([7; 32]),
            blaze_build_script::key::RunLimits::STANDARD,
            core::time::Duration::from_secs(10),
            Fuel::SCRIPT,
        )?;
        let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
        let mut driver = TracedDriver::new_planted(
            "p 0.1.0",
            &tree,
            &root,
            &deps,
            &env,
            HOST,
            HOST,
            CMode::Deferred,
            None,
            &[],
            blaze_own::planted::NoPlant,
        )
        .with_probes(with_probes);
        // Handshake (`Call::Hello`) before sending `Call::Spawn`.
        let hello_buf = with alloc = alloc {
            let mut hello_buf = crate::guarded::Scratch::new();
            blaze_comptime::wire::write_call(
                &Call::Hello { protocol: blaze_comptime::PROTOCOL },
                &mut hello_buf,
                WireLimits::SHIPPED,
            )
            .required("encode hello");
            hello_buf
        };
        let (hello_body, _) = blaze_comptime::wire::split_frame(&hello_buf, WireLimits::SHIPPED)
            .required("split hello")
            .required("hello body");
        host.step(Nanos(1), Event::Frame(hello_body)).required("step hello");
        driver.drain_effects(&mut host, Nanos(2), alloc, |_| Ok(()))?;

        let args_buf = encode_probe_args_words(probe_file, alloc);
        let frame_buf = with alloc = alloc {
            let mut frame_buf = crate::guarded::Scratch::new();
            blaze_comptime::wire::write_call(
                &Call::Spawn {
                    program: b"rustc",
                    args: Words::new(args_buf.as_slice()).required("args words"),
                    env: Words::EMPTY,
                    cwd: b"/package",
                },
                &mut frame_buf,
                WireLimits::SHIPPED,
            )
            .required("encode spawn");
            frame_buf
        };
        let (spawn_body, _) = blaze_comptime::wire::split_frame(&frame_buf, WireLimits::SHIPPED)
            .required("split spawn")
            .required("spawn body");
        host.step(Nanos(3), Event::Frame(spawn_body)).required("step frame");
        let mut reply_status = None;
        driver.drain_effects(&mut host, Nanos(4), alloc, |sent| {
            if let Ok(Some((body, _))) = blaze_comptime::wire::split_frame(sent, WireLimits::SHIPPED) {
                if let Ok(blaze_comptime::Answer::Spawned { status, .. }) = blaze_comptime::wire::read_answer(body, WireLimits::SHIPPED) {
                    reply_status = Some(status);
                }
            }
            Ok(())
        })?;
        Ok(reply_status.required("spawn reply status"))
    };

    // With `probes: Some(&probes)`: file probe hits the CAS cache populated above (0 extra calls).
    assert_eq!(run_one_spawn("probe_ok.rs", Some(&probes)).required("ok"), 0);
    assert_eq!(checker.calls(), 1, "file probe reused CAS record from stdin probe of same snippet");

    // Unknown probe stops cleanly with `SpawnRefused` (Rule 3) and does not write a cache entry.
    let before = store.len();
    match run_one_spawn("probe_unknown.rs", Some(&probes)) {
        Err(ComptimeScriptError::SpawnRefused { why, .. }) => assert!(why.contains("cannot answer"), "{why}"),
        other => panic!("expected SpawnRefused for unknown probe, got {other:?}"),
    }
    assert_eq!(store.len(), before, "unknown probe is never stored");

    // CONTROL: with `probes: None`, unpinned probe fails with not in pinned probe table.
    match run_one_spawn("probe_ok.rs", None) {
        Err(ComptimeScriptError::SpawnRefused { why, .. }) => assert!(why.contains("not in the pinned probe table"), "{why}"),
        other => panic!("expected SpawnRefused when probes disabled, got {other:?}"),
    }

    // Verify `DirStore::probes` writes and reads sealed CAS records under `<store>/probes/`.
    let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
    let dir_store = crate::record::DirStore::probes(io.spawner(), io.boot().ok(), &io.need_fs().required("fs").root());
    let key = ProbeKey(ContentId([0x55; 32]));
    assert!(crate::script_probes::ProbeStore::get(&dir_store, &key, alloc).required("get empty").is_none());
    crate::script_probes::ProbeStore::put(&dir_store, &key, &[0]).required("put once");
    assert_eq!(
        crate::script_probes::ProbeStore::get(&dir_store, &key, alloc).required("get hit").as_deref(),
        Some(&[0u8][..])
    );
    // Putting identical bytes is idempotent; differing bytes under same key is refused (Rule 21).
    crate::script_probes::ProbeStore::put(&dir_store, &key, &[0]).required("put idempotent");
    assert!(
        crate::script_probes::ProbeStore::put(&dir_store, &key, &[1, 0, 0, 0, 0]).is_err(),
        "differing bytes under one ProbeKey must be refused (Rule 21)"
    );
}
