//! End-to-end integration test for `HermeticNative` dynamic `rustc` probe RPC:
//! exercises `native_facts::prepare_with_probes`, `ProbeRpcServer` (FIFO doorbell + per-request
//! reply FIFO + `blaze_core::wait::readable` bounded waits + `ScriptProbes` CAS), `rpc_ask_rustc_probe`,
//! and `native_facts::reads_with_rpc` on `anyhow`'s exact probe invocation:
//! `rustc --cfg=anyhow_build_probe --edition=2018 --crate-name=anyhow --crate-type=lib
//!  --cap-lints=allow --emit=dep-info,metadata --out-dir <out> <snippet.rs> --target <host>`.

#![cfg(unix)]

use core::sync::atomic::{AtomicU32, Ordering};
use core::time::Duration;
use std::path::Path;
use std::sync::Arc;

use blaze_build_script::{
    fact_shim::{self, LOG_FILE, REFUSED_CODE, RUSTC_PROBE_PREFIX},
    guarded::{GuardedString, GuardedVec},
    probe::Table,
    probe_check::{Cause, CheckerId, Checked, ProbeAnswer, ProbeChecker, Question},
};
use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_proc_macro::{
    native_facts::{
        self, IMAGE_SUBJECT, ProbeRpcServer, load_rpc_ready, prepare_with_probes, reads_with_rpc,
        rpc_ask_rustc_probe,
    },
    script_probes::{MemProbeStore, ScriptProbes},
};

const HOST: &str = "aarch64-apple-darwin";
const ANYHOW_NIGHTLY: &[u8] =
    b"#![feature(error_generic_member_access)]\npub fn probe_nightly() {}\n";
const REJECTED_SNIPPET: &[u8] = b"pub fn probe_rejected() { let _: u32 = \"bad\"; }\n";
const UNKNOWN_SNIPPET: &[u8] = b"pub fn probe_unknown() {}\n";

struct AnyhowTestChecker {
    id: CheckerId,
    calls: AtomicU32,
}

impl ProbeChecker for AnyhowTestChecker {
    fn id(&self) -> CheckerId {
        self.id
    }

    fn check<'a>(&self, question: &Question<'_, '_>, alloc: Alloc<'a>) -> ProbeAnswer<'a> {
        self.calls.fetch_add(1, Ordering::Relaxed);
        match question {
            Question::Compile(c) => {
                assert_eq!(c.target, HOST);
                assert!(
                    c.line.cfgs.iter().any(|cfg| *cfg == "anyhow_build_probe"),
                    "missing --cfg=anyhow_build_probe in {:?}",
                    c.line.cfgs
                );
                if c.source == ANYHOW_NIGHTLY {
                    ProbeAnswer::Checked(Checked {
                        errors: 0,
                        first: None,
                        env_read: GuardedVec::new_in(alloc),
                    })
                } else if c.source == REJECTED_SNIPPET {
                    ProbeAnswer::Checked(Checked {
                        errors: 1,
                        first: Some(GuardedString::from_str_in("error[E0308]: mismatched types", alloc)),
                        env_read: GuardedVec::new_in(alloc),
                    })
                } else {
                    ProbeAnswer::Unknown(Cause::Incomplete {
                        item: GuardedString::from_str_in("probe_unknown", alloc),
                        why: GuardedString::from_str_in("planted unknown probe", alloc),
                    })
                }
            }
            Question::Print(_) => {
                ProbeAnswer::Printed(GuardedString::from_str_in("target_arch=\"aarch64\"\nunix\n", alloc))
            }
        }
    }
}

#[test]
fn hermetic_native_anyhow_probe_rpc_answers_caches_and_refuses_unknown() {
    let alloc = blaze_own::testing::heap().alloc();
    let root = std::env::temp_dir().join(format!("blaze-int-probe-rpc-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap_or_else(|e| panic!("temp dir: {e:?}"));
    let fake_shim = root.join("blaze-fact-shim");
    std::fs::write(&fake_shim, b"#!/bin/sh\n").unwrap_or_else(|e| panic!("fake shim: {e:?}"));
    let work = root.join("work");
    std::fs::create_dir_all(&work).unwrap_or_else(|e| panic!("work: {e:?}"));

    let run = prepare_with_probes(
        fake_shim.to_str().unwrap_or_else(|| panic!("utf8")),
        work.to_str().unwrap_or_else(|| panic!("utf8")),
        "anyhow-e2e",
        None,
        HOST,
        &Table::EMPTY,
        alloc,
    )
    .unwrap_or_else(|e| panic!("prepare_with_probes: {e:?}"));

    let checker = Arc::new(AnyhowTestChecker {
        id: CheckerId(ContentId([0x44; 32])),
        calls: AtomicU32::new(0),
    });
    let store = Arc::new(MemProbeStore::default());
    let probes = ScriptProbes {
        checker: Arc::clone(&checker) as _,
        records: Arc::clone(&store) as _,
    };

    let server = ProbeRpcServer::start(&run, HOST, probes, Duration::from_secs(30))
        .unwrap_or_else(|e| panic!("start ProbeRpcServer: {e:?}"));
    let folder = Path::new(&run.folder);
    let ready = load_rpc_ready(folder)
        .unwrap_or_else(|e| panic!("load ready: {e:?}"))
        .unwrap_or_else(|| panic!("rpc/ready present"));

    let anyhow_args = [
        "--cfg=anyhow_build_probe",
        "--edition=2018",
        "--crate-name=anyhow",
        "--crate-type=lib",
        "--cap-lints=allow",
        "--emit=dep-info,metadata",
        "--out-dir",
        "/tmp/out",
        "probe/nightly.rs",
        "--target",
        HOST,
    ];

    // 1. First anyhow probe: answered via ProbeChecker (exit 0, answered = true).
    let r1 = rpc_ask_rustc_probe(folder, &ready, &anyhow_args, ANYHOW_NIGHTLY, alloc);
    assert_eq!((r1.code, r1.answered), (0, true), "stderr={}", r1.stderr.as_str());
    assert!(r1.subject.as_str().starts_with(RUSTC_PROBE_PREFIX));
    assert_eq!(checker.calls.load(Ordering::Relaxed), 1);
    assert_eq!(store.len(), 1);

    // 2. Identical anyhow probe: hits ProbeStore CAS (0 extra checker calls).
    let r2 = rpc_ask_rustc_probe(folder, &ready, &anyhow_args, ANYHOW_NIGHTLY, alloc);
    assert_eq!((r2.code, r2.answered), (0, true));
    assert_eq!(r2.subject.as_str(), r1.subject.as_str());
    assert_eq!(checker.calls.load(Ordering::Relaxed), 1, "2nd probe must hit CAS");

    // 3. Compile-rejected probe: exit 1, answered = true, E0308 on stderr.
    let r3 = rpc_ask_rustc_probe(folder, &ready, &anyhow_args, REJECTED_SNIPPET, alloc);
    assert_eq!((r3.code, r3.answered), (1, true));
    assert!(r3.stderr.as_str().contains("E0308"), "{}", r3.stderr.as_str());

    // 4. `--print cfg`: exit 0, answered = true, stdout matches checker.
    let r4 = rpc_ask_rustc_probe(folder, &ready, &["--print", "cfg", "--target", HOST], b"", alloc);
    assert_eq!(
        (r4.code, r4.answered, r4.stdout.as_str()),
        (0, true, "target_arch=\"aarch64\"\nunix\n")
    );

    // Log all 4 answered replies and verify `reads_with_rpc` produces clean image witness + receipts.
    let mut log_bytes = GuardedVec::new_in(alloc);
    for reply in [&r1, &r2, &r3, &r4] {
        fact_shim::log_entry(reply, &mut log_bytes);
    }
    std::fs::write(format!("{}/{LOG_FILE}", run.log_dir), log_bytes.as_slice())
        .unwrap_or_else(|e| panic!("write log: {e:?}"));

    let report = server.finish().unwrap_or_else(|e| panic!("finish server: {e:?}"));
    assert!(report.refused.is_empty(), "unexpected refusals: {:?}", report.refused);
    assert_eq!(report.answered.len(), 4);
    assert_eq!(report.answered.iter().map(|p| p.code).collect::<std::vec::Vec<_>>(), [0, 0, 1, 0]);
    assert_eq!(report.answered[0].key, report.answered[1].key);
    assert_eq!(report.answered[0].digest, report.answered[1].digest);

    let asked = reads_with_rpc(&run, None, Some(&report), alloc)
        .unwrap_or_else(|e| panic!("reads_with_rpc: {e:?}"));
    assert!(asked.refused.is_empty());
    assert_eq!(asked.probes.len(), 4);
    assert_eq!(asked.reads.len(), 1);
    assert_eq!(asked.reads[0].subject, IMAGE_SUBJECT);
    assert!(asked.reads[0].digest.is_some());

    // 5. CONTROL (Rule 3): ProbeAnswer::Unknown exits 127 and records refused + digest: None even
    //    if the build script cleared/ignored the log file.
    let run2 = prepare_with_probes(
        fake_shim.to_str().unwrap_or_else(|| panic!("utf8")),
        work.to_str().unwrap_or_else(|| panic!("utf8")),
        "anyhow-e2e-unk",
        None,
        HOST,
        &Table::EMPTY,
        alloc,
    )
    .unwrap_or_else(|e| panic!("prepare_with_probes unk: {e:?}"));
    let probes2 = ScriptProbes {
        checker: Arc::clone(&checker) as _,
        records: Arc::clone(&store) as _,
    };
    let server2 = ProbeRpcServer::start(&run2, HOST, probes2, Duration::from_secs(30))
        .unwrap_or_else(|e| panic!("start server2: {e:?}"));
    let folder2 = Path::new(&run2.folder);
    let ready2 = load_rpc_ready(folder2)
        .unwrap_or_else(|e| panic!("load ready2: {e:?}"))
        .unwrap_or_else(|| panic!("ready2"));
    let r_unk = rpc_ask_rustc_probe(folder2, &ready2, &anyhow_args, UNKNOWN_SNIPPET, alloc);
    assert_eq!((r_unk.code, r_unk.answered), (REFUSED_CODE, false));
    let report2 = server2.finish().unwrap_or_else(|e| panic!("finish server2: {e:?}"));
    assert_eq!(report2.refused.len(), 1);
    let asked2 = reads_with_rpc(&run2, None, Some(&report2), alloc)
        .unwrap_or_else(|e| panic!("reads_with_rpc unk: {e:?}"));
    assert!(!asked2.refused.is_empty());
    assert!(
        asked2
            .reads
            .iter()
            .any(|r| r.subject.starts_with("rustc\n--cfg=anyhow_build_probe") && r.digest.is_none()),
        "Unknown probe must record unobserved digest: None read: {:?}",
        asked2.reads
    );

    // 6. Verify `native_facts::reads` (without RPC) stays backward-clean for empty logs.
    let empty_asked = native_facts::reads(&run2, None, alloc).unwrap_or_else(|e| panic!("reads empty: {e:?}"));
    assert_eq!(empty_asked.reads.len(), 1);
    assert_eq!(empty_asked.reads[0].subject, IMAGE_SUBJECT);

    let _ = std::fs::remove_dir_all(&root);
}
